/-
The `log(1 + t)` of the binary32 `log1pexp` and `logit`, for `t > 0` (`log1pFn`): the main path of
`mathri_log_p1` on `X = RN(1 + t)` (`Mathri.Log2.F64.P1`), plus `T/X`, where `X + T = 1 + t`
exactly (Fast2Sum); below `2^-30`, `t(1 - t/2)`, chosen with a select. There are no range tests,
and the program comes with FMA (`f`) and without. It keeps a relative error of `5.2u` on
`[2^-901, 2^1000]` (`log1pFn_rel`).
-/
module

public import Mathri.Special.Logistic.F64.Kernel
public import Mathri.Log2.F64.P1.Data
public import Mathri.Log2.F64.P1.NoFma.Fn
import Mathri.Log2.F64.P1.Core
import Mathri.Log2.F64.P1.NoFma.Core
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.IR.Mode64
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

def wOneL : Nat := 0x3ff0000000000000
def wHalfL : Nat := 0x3fe0000000000000
/-- `2^-30`. -/
def wP30 : Nat := 0x3e10000000000000

/-- `log X` by the main path of `mathri_log_p1`, for a normal `X > 0`. -/
def lnF (f : Bool) (X : Binary64) : Binary64 :=
  if f then Mathri.Log2.lq64Fast Mathri.Log2.F64.P1.Data.PE X
  else Mathri.Log2.lq64nFast Mathri.Log2.F64.P1.Data.PE (d64 Mathri.Log2.w1024) X

/-- The larger of `1` and `t`. -/
def l1pBg (t : Binary64) : Binary64 := if decide (t < f64w wOneL) then f64w wOneL else t
/-- The smaller. -/
def l1pSm (t : Binary64) : Binary64 := if decide (t < f64w wOneL) then t else f64w wOneL

/-- `log(1 + t)`. -/
def l1pF (f : Bool) (t : Binary64) : Binary64 :=
  let X := l1pBg t + l1pSm t
  let c := (l1pSm t - (X - l1pBg t)) / X
  let small := t * (f64w wOneL - f64w wHalfL * t)
  let s := lnF f X + c
  if decide (t < f64w wP30) then small else s

/-- `lnF`, in the context `[X, …]`. -/
def lnIR (f : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  match f with
  | true => Mathri.Log2.lq64FastIR Mathri.Log2.F64.P1.Data.PE
  | false => .let_ "a" (.f64 Mathri.Log2.w1024)
      (.let_ "x" (v# 1) (Mathri.Log2.lq64nFastIR Mathri.Log2.F64.P1.Data.PE))

/-- `l1pF`, in the context `[t]`. -/
def l1pIR (f : Bool) : Exp [.f64] .f64 :=
  .note (.rem "log(1 + t) for t > 0: t(1 - t/2) below 2^-30; else log X + T/X, where") <|
  .note (.rem "X + T = 1 + t exactly. The choice is a select.") <|
  -- bg: [bg, t]; sm: [sm, bg, t]; X: [X, sm, bg, t]
  .let_ "bg" (.ite (.lt64 (v# 0) (.f64 wOneL)) (.f64 wOneL) (v# 0))
  (.let_ "sm" (.ite (.lt64 (v# 1) (.f64 wOneL)) (v# 1) (.f64 wOneL))
  (.let_ "X" (.add64 (v# 1) (v# 0))
  -- c: [c, X, sm, bg, t]
  (.let_ "c" (.div64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (v# 0))
  -- small: [small, c, X, sm, bg, t]
  (.let_ "small" (.mul64 (v# 4) (.sub64 (.f64 wOneL) (.mul64 (.f64 wHalfL) (v# 4))))
  -- l: [l, small, c, X, sm, bg, t]
  (.let_ "l" (.let_ "x" (v# 2) (lnIR f))
  -- s: [s, l, small, c, X, sm, bg, t]
  (.let_ "s" (.add64 (v# 0) (v# 2))
  (.ite (.lt64 (v# 7) (.f64 wP30)) (v# 2) (v# 0))))))))

/-- The C function. -/
def log1pFn (f : Bool) : Fn1D := ⟨if f then "logisticf_log1p" else "logisticf_log1p_nofma", l1pIR f⟩

-- For any words `P`: with the data in place, `rfl` would unfold the tables.
private theorem fma_eval (P : Mathri.Log2.LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    (Mathri.Log2.lq64FastIR P).evalP pool (.cons x ρ) = Mathri.Log2.lq64Fast P x := by
  simp only [Mathri.Log2.lq64FastIR, Mathri.Log2.l64TabIR, Exp.evalP, Env.get]
  rfl

set_option maxRecDepth 4000 in
private theorem nofma_eval (P : Mathri.Log2.LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (x a : Binary64) (ρ : Env Γ) :
    (Mathri.Log2.lq64nFastIR P).evalP pool (.cons x (.cons a ρ)) = Mathri.Log2.lq64nFast P a x := by
  simp only [Mathri.Log2.lq64nFastIR, Mathri.NoFma.hiIR, Mathri.Log2.l64TabIR, Exp.evalP, Env.get]
  rfl

private theorem lnIR_eval (f : Bool) (pool : Nat → Binary32) {Γ : List Ty} (X : Binary64)
    (ρ : Env Γ) : (lnIR f).evalP pool (.cons X ρ) = lnF f X := by
  cases f
  · simp only [lnIR, lnF, Exp.evalP, Env.get, nofma_eval, Bool.false_eq_true, ite_false]
  · simp only [lnIR, lnF, fma_eval, ite_true]

private theorem run_eq (f : Bool) (t : Binary64) : (log1pFn f).run t = l1pF f t := by
  rw [← Fn1D.runM_nearest]
  unfold Fn1D.runM log1pFn
  rw [Exp.evalM_nearest]
  simp only [l1pIR, Exp.evalP, Env.get, lnIR_eval, decide_eq_true_eq]
  rfl

private theorem lnF_spec (f : Bool) {X : Binary64} (hX : Fin64 X) (h1 : 1 ≤ val X) :
    Fin64 (lnF f X) ∧ |val (lnF f X) - Real.log (val X)| ≤ 2 * ulp (Real.log (val X)) := by
  have hn : 2 ^ (-1022 : ℤ) ≤ val X :=
    le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) h1
  have hL : Mathri.Log2.baseL false = 1 := by simp [Mathri.Log2.baseL]
  cases f
  · obtain ⟨fa, va⟩ := Mathri.F64.of_decodes (w := Mathri.Log2.w1024) (q := 1024) (by decide +kernel)
    have h := Mathri.Log2.lq64nFast_spec Mathri.Log2.F64.P1.Data.instE hX hn
      (a := d64 Mathri.Log2.w1024) fa (e := 0) (Or.inl rfl) (by
        have : val (d64 Mathri.Log2.w1024) = ((1024 : ℚ) : ℝ) := va
        rw [this]; norm_num)
    rw [hL, div_one, show val X * 2 ^ (-((0 : ℕ) : ℤ)) = val X by simp] at h
    exact h
  · have h := Mathri.Log2.lq64Fast_spec Mathri.Log2.F64.P1.Data.instE hX hn
    rw [hL, div_one] at h
    exact h

/-- Below `2^-30`. -/
private theorem small_rel {t : Binary64} (ht : Fin64 t) (h0 : 1 / 2 ^ 901 ≤ val t)
    (h1 : val t < 1 / 2 ^ 30) :
    Fin64 (t * (f64w wOneL - f64w wHalfL * t)) ∧
      |val (t * (f64w wOneL - f64w wHalfL * t)) - Real.log (1 + val t)| ≤
        52 / 10 / 2 ^ 53 * Real.log (1 + val t) := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨c1, c2⟩ := half_spec
  have t0 : 0 < val t := lt_of_lt_of_le (by positivity) h0
  have o1' : Fin64 (f64w wOneL) := o1
  have o2' : val (f64w wOneL) = 1 := o2
  have c1' : Fin64 (f64w wHalfL) := c1
  have c2' : val (f64w wHalfL) = 1 / 2 := c2
  have t30 : val t ≤ 1 / 2 ^ 30 := h1.le
  have t1 : val t ≤ 1 := t30.trans (by norm_num)
  obtain ⟨fa, va⟩ := mul_ok c1' ht (by rw [c2', abs_of_pos (by positivity)]; linarith only [t1])
  rw [c2'] at va
  have ea := rn_err (1 / 2 * val t)
  rw [← va, abs_of_pos (by positivity : 0 < 1 / 2 * val t)] at ea
  set a := f64w wHalfL * t
  have tiny : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨e1, e2⟩ := abs_le.1 ea
  have a0 : 0 ≤ val a := by
    rw [va]; exact rn_ge (by simpa using onGrid_int 0 (by norm_num)) (by positivity)
  have a1 : val a ≤ 1 / 2 ^ 30 := by linarith only [e2, t30, tiny]
  have gap : |1 - val a - (1 - val t / 2)| ≤ 1 / 2 ^ 80 := by
    rw [abs_le]
    have k1 : 1 / 2 * val t / 2 ^ 53 ≤ 1 / 2 ^ 83 := by
      have e : (1 : ℝ) / 2 ^ 83 = 1 / 2 ^ 30 / 2 ^ 53 := by norm_num
      rw [e]; exact div_le_div_of_nonneg_right (by linarith only [t30, t0]) (by positivity)
    have k2 : (1 : ℝ) / 2 ^ 83 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 80 := by norm_num
    constructor <;> linarith only [e1, e2, k1, k2]
  have s0 : 1 / 2 ≤ 1 - val a := by
    have : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 := by norm_num
    linarith only [a1, this]
  obtain ⟨fs, vs⟩ := sub_rel o1' fa (by
      rw [o2', abs_of_nonneg (le_trans (by norm_num) s0)]
      exact le_trans (by
        apply one_div_le_one_div_of_le (by norm_num)
        exact le_self_pow₀ (by norm_num) (by norm_num)) s0) (by
      rw [o2', abs_of_nonneg (le_trans (by norm_num) s0)]
      exact le_trans (by linarith only [a0]) (one_le_pow₀ (by norm_num)))
  rw [o2', abs_of_nonneg (le_trans (by norm_num) s0)] at vs
  set s := f64w wOneL - a
  -- `s` against `1 - t/2`
  set w := 1 - val t / 2 with hw
  have w0 : 1 / 2 ≤ w := by rw [hw]; linarith only [t1]
  have w1 : w ≤ 1 := by rw [hw]; linarith only [t0]
  have hs : |val s - w| ≤ 102 / 100 / 2 ^ 53 := by
    have k : 101 / 100 / 2 ^ 53 * (1 - val a) ≤ 101 / 100 / 2 ^ 53 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [a0]) (by positivity)
    have k2 : (101 : ℝ) / 100 / 2 ^ 53 * 1 + 1 / 2 ^ 80 ≤ 102 / 100 / 2 ^ 53 := by norm_num
    have := abs_sub_le (val s) (1 - val a) w
    linarith only [this, vs, gap, k, k2]
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have q : (102 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 4 := by norm_num
  have sl : 1 / 4 ≤ val s := by linarith only [s1, w0, q]
  have su : val s ≤ 2 := by linarith only [s2, w1, q]
  have pl : 1 / 2 ^ 1000 ≤ val t * val s := by
    have := mul_le_mul h0 sl (by norm_num) t0.le
    have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 901 * (1 / 4) := by
      rw [div_mul_div_comm, one_mul]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact e.trans this
  have pu : val t * val s ≤ 2 ^ 64 := by
    have := mul_le_mul t1 su (le_trans (by norm_num) sl) (by norm_num : (0 : ℝ) ≤ 1)
    exact this.trans (by norm_num)
  have p0 : 0 ≤ val t * val s := le_trans (by positivity) pl
  obtain ⟨fp, vp⟩ := mul_ok ht fs (le_of_eq_of_le (abs_of_nonneg p0) pu)
  have ep := round_rel (z := val t * val s) (le_of_le_of_eq pl (abs_of_nonneg p0).symm)
  rw [← vp, abs_of_nonneg p0] at ep
  refine ⟨fp, ?_⟩
  -- `log(1 + t)` against `t·w`
  have hl := Real.abs_log_sub_add_sum_range_le (x := -val t) (by
    rw [abs_neg, abs_of_pos t0]; linarith only [t30, show (1 : ℝ) / 2 ^ 30 < 1 by norm_num]) 2
  rw [abs_neg, abs_of_pos t0] at hl
  norm_num [Finset.sum_range_succ] at hl
  have hr : val t ^ 3 / (1 - val t) ≤ val t * (1 / 2 ^ 58) := by
    rw [div_le_iff₀ (by linarith only [t30, show (1 : ℝ) / 2 ^ 30 < 1 by norm_num])]
    have k : val t ^ 2 ≤ 1 / 2 ^ 60 := by
      have := mul_le_mul t30 t30 t0.le (by positivity)
      rw [sq]; exact this.trans (by norm_num)
    have k2 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 58 * (1 - val t) := by
      have : (1 : ℝ) / 2 ≤ 1 - val t := by
        linarith only [t30, show (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 by norm_num]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left this (by positivity))
    have := mul_le_mul_of_nonneg_left (k.trans k2) t0.le
    calc val t ^ 3 = val t * val t ^ 2 := by ring
      _ ≤ val t * (1 / 2 ^ 58 * (1 - val t)) := this
      _ = val t * (1 / 2 ^ 58) * (1 - val t) := by ring
  have hF : |Real.log (1 + val t) - val t * w| ≤ val t * (1 / 2 ^ 58) := by
    refine le_trans (le_of_eq ?_) (hl.trans hr)
    rw [hw]; congr 1; ring
  obtain ⟨g1, g2⟩ := abs_le.1 hF
  set F := Real.log (1 + val t)
  have tw : val t * (1 / 2) ≤ val t * w := mul_le_mul_of_nonneg_left w0 t0.le
  have Fl : val t * (49 / 100) ≤ F := by
    have k : (1 : ℝ) / 2 ^ 58 ≤ 1 / 100 := by norm_num
    have := mul_le_mul_of_nonneg_left k t0.le
    linarith only [g1, tw, this]
  have twF : val t * w ≤ F * (1 + 1 / 2 ^ 50) := by
    have k : (1 : ℝ) / 2 ^ 58 ≤ 49 / 100 * (1 / 2 ^ 56) := by norm_num
    have k1 := mul_le_mul_of_nonneg_left k t0.le
    have k2 := mul_le_mul_of_nonneg_right Fl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 56)
    have k3 : F * (1 / 2 ^ 56) ≤ F * (1 / 2 ^ 50) :=
      mul_le_mul_of_nonneg_left (by norm_num) (le_trans (by positivity) Fl)
    linarith only [g1, k1, k2, k3]
  have hts : |val t * val s - val t * w| ≤ val t * w * (204 / 100 / 2 ^ 53) := by
    rw [← mul_sub, abs_mul, abs_of_pos t0, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hs.trans ?_) t0.le
    have := mul_le_mul_of_nonneg_right w0 (by positivity : (0 : ℝ) ≤ 204 / 100 / 2 ^ 53)
    exact le_trans (by norm_num) this
  obtain ⟨h3, h4⟩ := abs_le.1 hts
  obtain ⟨e3, e4⟩ := abs_le.1 ep
  have tw0 : 0 ≤ val t * w := le_trans (mul_nonneg t0.le (by norm_num)) tw
  have m1 : val t * val s ≤ val t * w * (1 + 1 / 2 ^ 50) := by
    have := mul_le_mul_of_nonneg_left (show (204 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 2 ^ 50 by norm_num) tw0
    linarith only [h4, this]
  have m2 : val t * w ≤ F * (1 + 1 / 2 ^ 50) := twF
  have F0 : 0 ≤ F := le_trans (mul_nonneg t0.le (by norm_num)) Fl
  have m3 : val t * val s ≤ F * ((1 + 1 / 2 ^ 50) * (1 + 1 / 2 ^ 50)) := by
    have := mul_le_mul_of_nonneg_right m2 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 50)
    linarith only [m1, this]
  have n1 := mul_le_mul_of_nonneg_left m3 (by positivity : (0 : ℝ) ≤ 101 / 100 / 2 ^ 53)
  have n2 := mul_le_mul_of_nonneg_right m2 (by positivity : (0 : ℝ) ≤ 204 / 100 / 2 ^ 53)
  have n3 : F * (101 / 100 / 2 ^ 53 * ((1 + 1 / 2 ^ 50) * (1 + 1 / 2 ^ 50)) +
      (1 + 1 / 2 ^ 50) * (204 / 100 / 2 ^ 53) + 1 / 2 ^ 58 * (100 / 49)) ≤
      F * (52 / 10 / 2 ^ 53) := mul_le_mul_of_nonneg_left (by norm_num) F0
  have n4 : val t * (1 / 2 ^ 58) ≤ F * (1 / 2 ^ 58 * (100 / 49)) := by
    have := mul_le_mul_of_nonneg_right Fl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 58 * (100 / 49))
    linarith only [this]
  rw [abs_le]
  constructor <;> linarith only [e3, e4, h3, h4, g1, g2, n1, n2, n3, n4]

/-- From `2^-30` on. -/
private theorem main_rel (f : Bool) {t : Binary64} (ht : Fin64 t) (h0 : 1 / 2 ^ 30 ≤ val t)
    (h1 : val t ≤ 2 ^ 1000) :
    Fin64 (lnF f (l1pBg t + l1pSm t) +
        (l1pSm t - (l1pBg t + l1pSm t - l1pBg t)) / (l1pBg t + l1pSm t)) ∧
      |val (lnF f (l1pBg t + l1pSm t) +
        (l1pSm t - (l1pBg t + l1pSm t - l1pBg t)) / (l1pBg t + l1pSm t)) - Real.log (1 + val t)| ≤
        52 / 10 / 2 ^ 53 * Real.log (1 + val t) := by
  obtain ⟨o1, o2⟩ := one_spec
  have o1' : Fin64 (f64w wOneL) := o1
  have o2' : val (f64w wOneL) = 1 := o2
  have t0 : 0 < val t := lt_of_lt_of_le (by positivity) h0
  have cmp := Mathri.F64.lt_iff ht o1'
  rw [o2'] at cmp
  -- the two addends
  have hbs : Fin64 (l1pBg t) ∧ Fin64 (l1pSm t) ∧ val (l1pBg t) + val (l1pSm t) = 1 + val t ∧
      0 ≤ val (l1pSm t) ∧ val (l1pSm t) ≤ val (l1pBg t) ∧ val (l1pBg t) ≤ 2 ^ 1000 ∧
      val (l1pSm t) ≤ 1 ∧ 1 ≤ val (l1pBg t) := by
    have p : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    unfold l1pBg l1pSm
    by_cases hlt : val t < 1
    · simp only [cmp.2 hlt, decide_true, ite_true]
      exact ⟨o1', ht, by rw [o2'], t0.le, by rw [o2']; exact hlt.le, by rw [o2']; exact p,
        hlt.le, o2'.ge⟩
    · have : ¬ t < f64w wOneL := fun h => hlt (cmp.1 h)
      simp only [this, decide_false, Bool.false_eq_true, ite_false]
      exact ⟨ht, o1', by rw [o2', add_comm], by rw [o2']; norm_num,
        by rw [o2']; exact not_lt.1 hlt, h1, o2'.le, not_lt.1 hlt⟩
  obtain ⟨fb, fsm, hsum, sm0, smle, bgu, sm1, bg1⟩ := hbs
  set bg := l1pBg t
  set sm := l1pSm t
  have p1 : (2 : ℝ) ^ 1000 + 1 ≤ 2 ^ 1001 := by
    rw [pow_succ 2 1000]
    have : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    linarith only [this]
  have p2 : (2 : ℝ) ^ 1001 ≤ 2 ^ (1023 : ℤ) := by
    rw [two_1023]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hz : 0 ≤ val bg + val sm := by linarith only [hsum, t0]
  have fX : Fin64 (bg + sm) := add_fin fb fsm (by
    rw [abs_of_nonneg hz]; linarith only [hsum, h1, p1, p2])
  have vX := add_val fX
  set X := bg + sm
  have X1 : 1 ≤ val X := by
    rw [vX]; exact rn_ge onGrid_one (by linarith only [hsum, t0])
  have z1000 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_cast
  obtain ⟨fT, vT⟩ := f2s fb fsm fX vX sm0 (Or.inl smle) (by rw [z1000]; exact bgu)
    (by rw [z1000]; exact sm1.trans (one_le_pow₀ (by norm_num)))
  set T := sm - (X - bg)
  have XT : val X + val T = 1 + val t := by rw [vT, ← hsum]; ring
  -- `T` is small against `X`
  have eT := rn_err (val bg + val sm)
  rw [← vX, abs_of_nonneg hz] at eT
  have aT : |val T| ≤ 102 / 100 / 2 ^ 53 * val X := by
    have e0 : |val T| = |val X - (val bg + val sm)| := by rw [vT, abs_sub_comm]
    rw [e0]
    refine eT.trans ?_
    obtain ⟨_, k2⟩ := abs_le.1 eT
    have tiny : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have k3 := abs_le.1 eT
    have hzX : val bg + val sm ≤ val X * (1 + 1 / 2 ^ 40) := by
      have q1 : (val bg + val sm) / 2 ^ 53 = (val bg + val sm) * (1 / 2 ^ 53) := by ring
      have q2 : (val bg + val sm) * (1 / 2 ^ 53) ≤ (val bg + val sm) * (1 / 2 ^ 42) :=
        mul_le_mul_of_nonneg_left (by norm_num) hz
      have q3 : (1 : ℝ) / 2 ^ 100 ≤ val X * (1 / 2 ^ 100) := by
        have := mul_le_mul_of_nonneg_right X1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
        linarith only [this]
      have q4 : val X * (1 / 2 ^ 100) ≤ val X * (1 / 2 ^ 42) :=
        mul_le_mul_of_nonneg_left (by norm_num) (le_trans zero_le_one X1)
      have q5 : val X * (1 / 2 ^ 41) ≤ val X * (1 / 2 ^ 40) * (1 - 1 / 2 ^ 42) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by norm_num) (le_trans zero_le_one X1)
      have q6 : (val bg + val sm) * (1 - 1 / 2 ^ 42) ≤ val X * (1 + 1 / 2 ^ 41) := by
        linarith only [k3.1, q1, q2, tiny, q3, q4]
      have q7 : val X * (1 + 1 / 2 ^ 41) ≤ val X * (1 + 1 / 2 ^ 40) * (1 - 1 / 2 ^ 42) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by norm_num) (le_trans zero_le_one X1)
      exact le_of_mul_le_mul_right (q6.trans q7) (by norm_num)
    have r1 := div_le_div_of_nonneg_right hzX (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    have r2 : val X * (1 + 1 / 2 ^ 40) / 2 ^ 53 = val X * ((1 + 1 / 2 ^ 40) / 2 ^ 53) := by ring
    have r3 : (1 : ℝ) / 2 ^ 200 ≤ val X * (1 / 2 ^ 100) := by
      have := mul_le_mul_of_nonneg_right X1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
      linarith only [this, tiny]
    have r4 : val X * ((1 + 1 / 2 ^ 40) / 2 ^ 53 + 1 / 2 ^ 100) ≤ val X * (102 / 100 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left (by norm_num) (le_trans zero_le_one X1)
    linarith only [r1, r2, r3, r4]
  have X0 : 0 < val X := lt_of_lt_of_le zero_lt_one X1
  set d := val T / val X with hd
  have ad : |d| ≤ 102 / 100 / 2 ^ 53 := by
    rw [hd, abs_div, abs_of_pos X0, div_le_iff₀ X0]; exact aT
  have ad1 : |d| ≤ 1 := ad.trans (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.1 ad
  have fc : Fin64 (T / X) := div_fin fT fX X0.ne' (by
    rw [← hd, two_1023]; exact ad1.trans (one_le_pow₀ (by norm_num)))
  have vc := div_val fX fc
  rw [← hd] at vc
  have ec := rn_err d
  rw [← vc] at ec
  set c := T / X
  have cd : |val c - d| ≤ 1 / 2 ^ 100 := by
    have k : |d| / 2 ^ 53 ≤ 102 / 100 / 2 ^ 53 / 2 ^ 53 :=
      div_le_div_of_nonneg_right ad (by positivity)
    have k2 : (102 : ℝ) / 100 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [ec, k, k2]
  -- `log(1 + t) = log X + log(1 + d)`
  have hsplit : Real.log (1 + val t) = Real.log (val X) + Real.log (1 + d) := by
    have h1d : 0 < 1 + d := by
      linarith only [d1, show (102 : ℝ) / 100 / 2 ^ 53 < 1 by norm_num]
    have e : val X * (1 + d) = 1 + val t := by
      rw [← XT, hd, mul_add, mul_one, mul_div_cancel₀ _ X0.ne']
    rw [← Real.log_mul X0.ne' h1d.ne', e]
  have hld : |Real.log (1 + d) - d| ≤ 1 / 2 ^ 100 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -d) (by
      rw [abs_neg]; exact ad.trans_lt (by norm_num)) 1
    rw [abs_neg] at h
    norm_num at h
    have e : -d + Real.log (1 + d) = Real.log (1 + d) - d := by ring
    rw [e] at h
    refine h.trans ?_
    have k : d ^ 2 ≤ (102 / 100 / 2 ^ 53) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ad 2
    have k2 : (1 : ℝ) / 2 ≤ 1 - |d| := by
      linarith only [ad, show (102 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 2 by norm_num]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) k2)]
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    have k4 : (102 / 100 / 2 ^ 53 : ℝ) ^ 2 ≤ 1 / 2 ^ 100 * (1 / 2) := by norm_num
    linarith only [k, k3, k4]
  -- `log(1 + t)` and `log X` are at least `2^-31`
  set F := Real.log (1 + val t) with hF
  have Fl : 1 / 2 ^ 31 ≤ F := by
    have h30 : Real.log (1 + 1 / 2 ^ 30) ≤ F :=
      Real.log_le_log (by positivity) (by linarith only [h0])
    have := log1p_ge (a := 1 / 2 ^ 30) (by positivity) (by norm_num)
    exact le_trans (le_trans (by norm_num) this) h30
  have FU : F ≤ 1000 := by
    have h2 : F ≤ Real.log (2 ^ 1001) :=
      Real.log_le_log (by linarith only [t0]) (by linarith only [h1, p1])
    rw [Real.log_pow] at h2
    have hl := Real.log_two_lt_d9
    have hl2 := mul_le_mul_of_nonneg_left hl.le (by positivity : (0 : ℝ) ≤ 1001)
    push_cast at h2
    exact h2.trans (hl2.trans (by norm_num))
  obtain ⟨l1, l2⟩ := abs_le.1 hld
  set G := Real.log (val X) with hG
  have F0 : 0 ≤ F := le_trans (by positivity) Fl
  have G0 : 0 ≤ G := Real.log_nonneg X1
  have GF : G ≤ F * (1 + 1 / 2 ^ 20) := by
    have k : (102 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 31 * (1 / 2 ^ 20) := by norm_num
    have k2 := mul_le_mul_of_nonneg_right Fl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 20)
    linarith only [hsplit, l1, d1, k, k2]
  obtain ⟨fl, vl⟩ := lnF_spec f fX X1
  rw [← hG] at vl
  have Gbig : 1 / 2 ^ 1000 ≤ |G| := by
    rw [abs_of_nonneg G0]
    have k : (102 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 100 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 31 := by norm_num
    linarith only [hsplit, l2, d2, Fl, k]
  have hu := ulp_rel Gbig
  rw [abs_of_nonneg G0] at hu
  set l := lnF f X
  have el : |val l - G| ≤ 401 / 100 / 2 ^ 53 * F := by
    have k : 2 * (1 / 2 ^ 52 * G) ≤ 2 * (1 / 2 ^ 52 * (F * (1 + 1 / 2 ^ 20))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left GF (by positivity)) (by norm_num)
    have k2 : F * (2 * (1 / 2 ^ 52 * (1 + 1 / 2 ^ 20))) ≤ F * (401 / 100 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left (by norm_num) F0
    linarith only [vl, hu, k, k2]
  -- the last sum
  have small : (1 : ℝ) / 2 ^ 100 ≤ F * (1 / 2 ^ 69) := by
    have k := mul_le_mul_of_nonneg_right Fl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 69)
    exact le_trans (by norm_num) k
  have esum : |val l + val c - F| ≤ 402 / 100 / 2 ^ 53 * F := by
    obtain ⟨c3, c4⟩ := abs_le.1 cd
    obtain ⟨l3, l4⟩ := abs_le.1 el
    have k : F * (401 / 100 / 2 ^ 53 + 1 / 2 ^ 69 + 1 / 2 ^ 69) ≤ F * (402 / 100 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left (by norm_num) F0
    rw [abs_le]
    constructor <;> linarith only [c3, c4, l3, l4, l1, l2, hsplit, small, k]
  obtain ⟨s3, s4⟩ := abs_le.1 esum
  have Fm : F * (402 / 100 / 2 ^ 53) ≤ F * (1 / 2 ^ 40) :=
    mul_le_mul_of_nonneg_left (by norm_num) F0
  have F1 : F * (1 / 2 ^ 40) ≤ F * (1 / 2) := mul_le_mul_of_nonneg_left (by norm_num) F0
  have s0 : 0 ≤ val l + val c := by linarith only [s3, Fm, F1, F0]
  have su : val l + val c ≤ F * (1 + 1 / 2 ^ 40) := by linarith only [s4, Fm]
  have sbig : 1 / 2 ^ 1000 ≤ |val l + val c| := by
    rw [abs_of_nonneg s0]
    have k : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 31 * (1 / 2) := by
      rw [div_mul_div_comm, one_mul]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show (2 : ℝ) ^ 31 * 2 = 2 ^ 32 by rw [← pow_succ]]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [k, s3, Fm, F1, Fl]
  have fs : Fin64 (l + c) := add_fin fl fc (by
    rw [abs_of_nonneg s0, two_1023]
    have k : F * (1 + 1 / 2 ^ 40) ≤ 1000 * 2 :=
      mul_le_mul FU (by norm_num) (by positivity) (by norm_num)
    exact (su.trans k).trans (le_trans (by norm_num : (1000 : ℝ) * 2 ≤ 2 ^ 11)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have vs := add_val fs
  have er := round_rel sbig
  rw [← vs, abs_of_nonneg s0] at er
  refine ⟨fs, ?_⟩
  have n1 := mul_le_mul_of_nonneg_left su (by positivity : (0 : ℝ) ≤ 101 / 100 / 2 ^ 53)
  have n2 : F * (101 / 100 / 2 ^ 53 * (1 + 1 / 2 ^ 40) + 402 / 100 / 2 ^ 53) ≤
      F * (52 / 10 / 2 ^ 53) := mul_le_mul_of_nonneg_left (by norm_num) F0
  obtain ⟨r1, r2⟩ := abs_le.1 er
  rw [abs_le]
  constructor <;> linarith only [r1, r2, s3, s4, n1, n2]

/-- **The program keeps `5.2u`** on `[2^-901, 2^1000]`. -/
theorem log1pFn_rel (f : Bool) : L1pRel (log1pFn f).run (2 ^ 1000) := by
  intro t ht h0 h1
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨c1, c2⟩ := Mathri.F64.of_decodes (w := wP30) (q := 1 / 2 ^ 30) (by decide +kernel)
  have cmp := Mathri.F64.lt_iff ht c1
  rw [show val (f64w wP30) = 1 / 2 ^ 30 by
    change val (d64 wP30) = _
    rw [c2]; norm_num] at cmp
  rw [run_eq]
  unfold l1pF
  by_cases hs : val t < 1 / 2 ^ 30
  · have : t < f64w wP30 := cmp.2 hs
    simp only [this, decide_true, ite_true]
    exact small_rel ht h0 hs
  · have : ¬ t < f64w wP30 := fun h => hs (cmp.1 h)
    simp only [this, decide_false, Bool.false_eq_true, ite_false]
    exact main_rel f ht (not_lt.1 hs) h1

end Mathri.Special.Logistic
