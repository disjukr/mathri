/-
`mathri_rel_entrf_p0_any` and `mathri_kl_divf_p0_any`: `rel_entrf` and `kl_divf` within an ulp in every
rounding mode, with no axiom, which the `_p0` run outside round-to-nearest, in binary64 in the caller's
mode. `rel_entrf` is `x·log(x/y)`: the logarithm of the rounded quotient is close enough, as that of
two different binary32 numbers is `2^-25` at least. `kl_divf` is `x·log(x/y) - d`, `d = x - y`, where
`1024·|d| > x`, else `d·w·(1/2 + w/3 + w²/4)`, `w = d/x`.
-/
module

public import Mathri.Special.RelEntr.F32.P0.Gen
public import Mathri.Special.RelEntr.Promise
public import Mathri.Special.KlDiv.Promise
public import Mathri.Special.KlDiv.F32.P0.Gen
public import Mathri.Special.F32.XLogAny32
public import Mathri.Special.F32.LogNear
public import Mathri.Promise.Alt2
import Mathri.Special.RelEntr.Real
import Mathri.F32.Decode
import Mathri.F32.Grid
import Mathri.F64.Abs
import Mathri.F64.TwoSum
import Mathri.F64.Word
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Special.RelEntr.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Special.F32 Mathri.Special.RelEntr Mathri.Special.RelEntr.F32
  FloatLib.Floats
open Mathri.F32 (Fin32 val)

set_option exponentiation.threshold 2000

/-- `log` of the caller's mode. -/
def anyLog : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "log_any_nf"

/-- `x·L - d` (`sub`), or `x·L`, `L = log(X/Y)`, on `[Y, X, …]`. -/
def logIR {Γ : List Ty} (X Y : Exp Γ .f64) : Exp Γ .f64 :=
  .mul64 X (.call (ps := [.f64]) "log_any_nf" .hot anyLog.body (.tcons (.div64 X Y) .tnil))

/-- The kernel of `rel_entrf` on `[y, x]`. -/
def relIR : Exp [.f32, .f32] .f32 :=
  .let_ "X" (.ext (v# 1))
  (.let_ "Y" (.ext (v# 1))
  (.let_ "" (logIR (v# 1) (v# 0)) (rsignWIR .zero)))

/-- The kernel of `kl_divf` on `[y, x]`. -/
def klIR : Exp [.f32, .f32] .f32 :=
  .let_ "X" (.ext (v# 1))
  (.let_ "Y" (.ext (v# 1))
  -- [d, Y, X, y, x]
  (.let_ "d" (.sub64 (v# 1) (v# 0))
    (.ite (.lt64 (v# 2) (.mul64 (.f64 0x4090000000000000)
        (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))))
      (.let_ "" (.sub64 (logIR (v# 2) (v# 1)) (v# 0)) (rsignWIR .zero))
      -- [w, d, Y, X, y, x]
      (.let_ "w" (.div64 (v# 0) (v# 2))
      -- [q, w, d, Y, X, y, x]
      (.let_ "q" (.add64 (.f64 0x3fe0000000000000) (.mul64 (v# 0)
          (.add64 (.f64 0x3fd5555555555555) (.mul64 (v# 0) (.f64 0x3fd0000000000000)))))
      (.let_ "" (.mul64 (.mul64 (v# 2) (v# 1)) (v# 0)) (rsignWIR .zero)))))))

def relAnyIR : Exp [.f32, .f32] .f32 :=
  .note (.rem "x log(x/y) in binary64 in the current mode, rounded to float on its bits.") <|
  shellIR "rel_entrf_any" false relIR

def klAnyIR : Exp [.f32, .f32] .f32 :=
  .note (.rem "x log(x/y) - x + y in binary64 in the current mode, rounded to float on its bits.") <|
  shellIR "kl_divf_any" true klIR

def relFn : Fn2 := ⟨"mathri_rel_entrf_p0_any", relAnyIR⟩
def klFn : Fn2 := ⟨"mathri_kl_divf_p0_any", klAnyIR⟩

/-! ## The models -/

/-- `x·log(X/Y)` in the mode `m`. -/
noncomputable def logM (m : IR.Mode) (X Y : Binary64) : Binary64 :=
  mul64M m X (anyLog.runM m (ExecFloat.Binary.div X Y m))

noncomputable def relM (m : IR.Mode) (x y : Binary32) : Binary32 :=
  rsignW (logM m (extM m x) (extM m y))

/-- The series near `x = y`. -/
noncomputable def qM (m : IR.Mode) (w : Binary64) : Binary64 :=
  add64M m (d64 0x3fe0000000000000) (mul64M m w
    (add64M m (d64 0x3fd5555555555555) (mul64M m w (d64 0x3fd0000000000000))))

noncomputable def klM (m : IR.Mode) (x y : Binary32) : Binary32 :=
  let X := extM m x
  let Y := extM m y
  let D := sub64M m X Y
  if decide (X < mul64M m (d64 0x4090000000000000) (absF D)) then
    rsignW (sub64M m (logM m X Y) D)
  else
    let w := ExecFloat.Binary.div D X m
    rsignW (mul64M m (mul64M m D w) (qM m w))

private theorem ite_evalM (m : IR.Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) {c' : Bool} {a' b' : t.denote}
    (hc : c.evalM m pool ρ = c') (ha : a.evalM m pool ρ = a') (hb : b.evalM m pool ρ = b') :
    (Exp.ite c a b).evalM m pool ρ = if c' then a' else b' := by
  subst hc ha hb; rfl

private theorem shell_evalM (m : IR.Mode) (nm : String) (k : Bool) (kr : Exp [.f32, .f32] .f32)
    (x y : Binary32) :
    (shellIR nm k kr).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      shell k (fun x y => kr.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil))) x y := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hp
  have nr : ∀ {t : Ty} (e : Exp [.f32, .f32] t) (v : t.denote), e.noRnd = true →
      e.evalP pool (.cons y (.cons x .nil)) = v → e.evalM m pool (.cons y (.cons x .nil)) = v :=
    fun e v h he => by rw [Exp.evalM_of_noRnd m _ _ h]; exact he
  have hc : ∀ s, (Exp.note s (Exp.call (ps := [.f32, .f32]) (nm ++ "_cold") .cold (coldIR k)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))).evalM m pool (.cons y (.cons x .nil)) = cold k x y := by
    intro s
    refine nr _ _ (by cases k <;> rfl) ?_
    exact coldIR_eval k pool x y
  have c1 : (Exp.expect (.ult (.isub (.bits (v# 1)) (.word 1#32)) (.word 0x7f7fffff#32))
      true : Exp [.f32, .f32] .bool).evalM m pool (.cons y (.cons x .nil)) = decide (FinPos x) :=
    nr _ _ rfl rfl
  have c2 : (Exp.expect (.ult (.isub (.bits (v# 0)) (.word 1#32)) (.word 0x7f7fffff#32))
      true : Exp [.f32, .f32] .bool).evalM m pool (.cons y (.cons x .nil)) = decide (FinPos y) :=
    nr _ _ rfl rfl
  unfold shellIR shell
  dsimp only
  refine (ite_evalM m pool _ _ _ _ c1 (ite_evalM m pool _ _ _ _ c2 rfl (hc _)) (hc _)).trans ?_
  simp only [decide_eq_true_eq]

theorem relFn_runM (m : IR.Mode) (x y : Binary32) : relFn.runM m x y = shell false (relM m) x y := by
  have h : (fun x y => relIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil))) = relM m := by
    funext x y
    unfold relIR relM logM logIR
    simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, rsignWIR_evalM]
    rfl
  rw [← h]
  exact shell_evalM m "rel_entrf_any" false relIR x y

theorem klFn_runM (m : IR.Mode) (x y : Binary32) : klFn.runM m x y = shell true (klM m) x y := by
  have h : (fun x y => klIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil))) = klM m := by
    funext x y
    unfold klIR klM qM logM logIR
    simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, rsignWIR_evalM, decide_eq_true_eq]
    rfl
  rw [← h]
  exact shell_evalM m "kl_divf_any" true klIR x y

/-! ## The quotient and its logarithm -/

private theorem big900 : (2 : ℝ) ^ 600 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) from (zpow_natCast 2 600).symm]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem hu : 2 * F64.u = 1 / 2 ^ 52 := by unfold F64.u; norm_num

private theorem hη : 2 * F64.η ≤ 1 / 2 ^ 1000 := by
  have e : (2 : ℝ) * F64.η = 2 ^ (-1074 : ℤ) := by
    unfold F64.η
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  rw [e, show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `log(X/Y)` in the mode, on the arguments of a binary32 program. -/
theorem lq_spec (m : IR.Mode) {X Y : Binary64} {x y : ℝ} (fX : Fin64 X) (fY : Fin64 Y)
    (vX : F64.val X = x) (vY : F64.val Y = y) (hx1 : 1 / 2 ^ 149 ≤ x) (hx2 : x ≤ 2 ^ 128)
    (hy1 : 1 / 2 ^ 149 ≤ y) (hy2 : y ≤ 2 ^ 128) :
    Fin64 (anyLog.runM m (ExecFloat.Binary.div X Y m)) ∧ |Real.log (x / y)| ≤ 2 ^ 10 ∧
      |F64.val (anyLog.runM m (ExecFloat.Binary.div X Y m)) - Real.log (x / y)| ≤
        1 / 2 ^ 51 + 1 / 2 ^ 48 * (|Real.log (x / y)| + 1 / 2 ^ 51) + 1 / 2 ^ 1000 ∧
      (x = y → |F64.val (anyLog.runM m (ExecFloat.Binary.div X Y m))| ≤ 1 / 2 ^ 1000) := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have r1 : 1 / 2 ^ 300 ≤ x / y := by
    rw [le_div_iff₀ hy]
    refine le_trans (mul_le_mul_of_nonneg_left hy2 (by positivity)) (le_trans ?_ hx1); norm_num
  have r2 : x / y ≤ 2 ^ 300 := by
    rw [div_le_iff₀ hy]
    refine hx2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hy1 (by positivity))); norm_num
  have r0 : 0 < x / y := div_pos hx hy
  have size : |Real.log (x / y)| ≤ 2 ^ 10 := by
    have p : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
    have a := Real.log_le_log p r1
    have b := Real.log_le_log r0 r2
    rw [one_div, Real.log_inv, Real.log_pow] at a
    rw [Real.log_pow] at b
    have L := Real.log_two_lt_d9
    push_cast at a b
    rw [abs_le]; constructor <;> linarith only [a, b, L]
  obtain ⟨fq, eq⟩ := divM_err m fX fY (by rw [vY]; exact hy.ne') (by
    rw [vX, vY, abs_of_pos r0]
    exact (r2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 300 ≤ 600))).trans big900)
  rw [vX, vY, abs_of_pos r0, hu] at eq
  have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (x / y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r1 (by positivity)); norm_num
  have t := hη
  set Q := ExecFloat.Binary.div X Y m with hQ
  obtain ⟨eq1, eq2⟩ := abs_le.1 eq
  have q0 : 0 < F64.val Q := by linarith only [eq1, n2, t, r0]
  have qlo : 1 / 2 ^ 1000 ≤ F64.val Q := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 * (1 / 2 ^ 300) := by norm_num
    linarith only [this, eq1, n2, t, r1, r0]
  obtain ⟨fl, el⟩ := log_any_norm "log_any_nf" m Q fq qlo
  change Fin64 (anyLog.runM m Q) at fl
  change |F64.val (anyLog.runM m Q) - _| ≤ _ at el
  have el' := log_rel el
  have hlq : |Real.log (F64.val Q) - Real.log (x / y)| ≤ 1 / 2 ^ 51 := by
    have hs : |F64.val Q / (x / y) - 1| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 60 := by
      rw [div_sub_one r0.ne', abs_div, abs_of_pos r0, div_le_iff₀ r0, abs_le]
      constructor <;> linarith only [eq1, eq2, n2, t, r0]
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    have p : 0 < F64.val Q / (x / y) := div_pos q0 r0
    rw [← Real.log_div q0.ne' r0.ne']
    have a := Real.log_le_sub_one_of_pos p
    have b := Real.one_sub_inv_le_log_of_pos p
    have c : (F64.val Q / (x / y))⁻¹ ≤ 1 + 1 / 2 ^ 51 := by
      rw [inv_le_comm₀ p (by norm_num)]
      refine le_trans ?_ (by linarith only [s1] : (1 : ℝ) - (1 / 2 ^ 52 + 1 / 2 ^ 60) ≤ _); norm_num
    rw [abs_le]; constructor
    · linarith only [b, c]
    · refine a.trans (s2.trans (by norm_num))
  have aq : |Real.log (F64.val Q)| ≤ |Real.log (x / y)| + 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub (Real.log (F64.val Q)) (Real.log (x / y))
    linarith only [this, hlq]
  refine ⟨fl, size, ?_, fun e => ?_⟩
  · have tri := abs_sub_le (F64.val (anyLog.runM m Q)) (Real.log (F64.val Q)) (Real.log (x / y))
    have h3 := mul_le_mul_of_nonneg_left aq (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
    linarith only [tri, el', h3, hlq]
  · have one : F64.val Q = 1 := by
      have v := (divM_spec m fX fY (by rw [vY]; exact hy.ne') (by
        rw [vX, vY, abs_of_pos r0]
        exact (r2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 300 ≤ 600))).trans big900)).2
      rw [vX, vY, e, div_self hy.ne'] at v
      rw [← hQ] at v
      rw [v]
      exact roundAtM_of_onGrid m ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    rw [one, Real.log_one, abs_zero, mul_zero, zero_add, sub_zero] at el'
    exact el'

/-- Two different binary32 numbers have a quotient that is `2^-25` from `1` in the logarithm. -/
private theorem gap_of_lt {x y : Binary32} (fx : Fin32 x) (fy : Fin32 y) (hy : 0 < val y)
    (h : val y < val x) : 1 / 2 ^ 25 ≤ Real.log (val x / val y) := by
  have hx : 0 < val x := hy.trans h
  have key : val y ≤ 2 ^ 24 * (val x - val y) := by
    obtain ⟨n, e, hn, hn1, -⟩ := F32.onGrid_val fx
    obtain ⟨k, f, hk, hk1, -⟩ := F32.onGrid_val fy
    have big : ∀ {j : ℤ} {c : ℤ}, |j| < 2 ^ 24 → (j : ℝ) * 2 ^ c ≤ 2 ^ 24 * 2 ^ c := fun hj => by
      refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (by norm_num) _)
      exact_mod_cast ((le_abs_self _).trans hj.le)
    have int : ∀ {j : ℤ} {c : ℤ}, 0 < (j : ℝ) * 2 ^ c → (2 : ℝ) ^ c ≤ (j : ℝ) * 2 ^ c := by
      intro j c hj
      have p : (0 : ℝ) < 2 ^ c := zpow_pos (by norm_num) c
      have j0 : (0 : ℝ) < j := pos_of_mul_pos_left hj p.le
      have j1 : (1 : ℝ) ≤ j := by
        have : 0 < j := by exact_mod_cast j0
        exact_mod_cast this
      exact le_mul_of_one_le_left p.le j1
    rcases le_total f e with c | c
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, e = f + d := ⟨(e - f).toNat, by omega⟩
      have eq : val x - val y = ((n * 2 ^ d - k : ℤ) : ℝ) * 2 ^ f := by
        rw [hn, hk, hd, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
      have := int (eq ▸ sub_pos.2 h)
      rw [← eq] at this
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
      rw [hk]; exact big hk1
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, f = e + d := ⟨(f - e).toNat, by omega⟩
      have eq : val x - val y = ((n - k * 2 ^ d : ℤ) : ℝ) * 2 ^ e := by
        rw [hn, hk, hd, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
      have := int (eq ▸ sub_pos.2 h)
      rw [← eq] at this
      refine h.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity)))
      rw [hn]; exact big hn1
  have a := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  rw [inv_div] at a
  refine le_trans ?_ a
  rw [one_sub_div hx.ne', div_le_div_iff₀ (by positivity) hx]
  have d0 : 0 ≤ val x - val y := by linarith only [h]
  have big : val x - val y ≤ 2 ^ 24 * (val x - val y) :=
    le_mul_of_one_le_left d0 (one_le_pow₀ (by norm_num))
  have e : (2 : ℝ) ^ 25 = 2 * 2 ^ 24 := by norm_num
  have m : (val x - val y) * 2 ^ 25 = 2 * (2 ^ 24 * (val x - val y)) := by rw [e]; ring
  rw [one_mul, m]
  linarith only [key, big]

theorem gap {x y : Binary32} (fx : Fin32 x) (fy : Fin32 y) (hx : 0 < val x) (hy : 0 < val y)
    (h : val x ≠ val y) : 1 / 2 ^ 25 ≤ |Real.log (val x / val y)| := by
  rcases lt_or_gt_of_ne h with c | c
  · have := gap_of_lt fy fx hx c
    rw [← inv_div (val x), Real.log_inv] at this
    exact this.trans (neg_le_abs _)
  · exact (gap_of_lt fx fy hy c).trans (le_abs_self _)

/-! ## `rel_entrf` -/

theorem relM_spec (m : IR.Mode) {x y : Binary32} (fx : Fin32 x) (fy : Fin32 y) (hx : 0 < val x)
    (hy : 0 < val y) : Pow.Close32 (relM m x y) (F false (val x) (val y)) 0 := by
  obtain ⟨fX, vX⟩ := extM_spec m fx
  obtain ⟨fY, vY⟩ := extM_spec m fy
  obtain ⟨x1, x2⟩ := pos32_bounds fx hx
  obtain ⟨y1, y2⟩ := pos32_bounds fy hy
  obtain ⟨fL, hG, hL, h1⟩ := lq_spec m fX fY vX vY x1 x2 y1 y2
  have hL' : |F64.val (anyLog.runM m (ExecFloat.Binary.div (extM m x) (extM m y) m)) -
      Real.log (val x / val y)| ≤
      (1 / 2 ^ 26 + 1 / 2 ^ 40) * |Real.log (val x / val y)| + 1 / 2 ^ 999 := by
    have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 999 := by norm_num
    by_cases e : val x = val y
    · rw [e, div_self hy.ne', Real.log_one, sub_zero, abs_zero, mul_zero, zero_add]
      rw [e] at h1
      exact (h1 rfl).trans n1
    · have g := gap fx fy hx hy e
      have a := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 26)
      have b := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 41)
      have c : (1 : ℝ) / 2 ^ 48 * |Real.log (val x / val y)| +
          1 / 2 ^ 41 * |Real.log (val x / val y)| ≤ 1 / 2 ^ 40 * |Real.log (val x / val y)| := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      have d : (1 : ℝ) / 2 ^ 51 = 1 / 2 ^ 26 * (1 / 2 ^ 25) := by norm_num
      have d' : (1 : ℝ) / 2 ^ 48 * (1 / 2 ^ 51) ≤ 1 / 2 ^ 41 * (1 / 2 ^ 25) := by norm_num
      linarith only [hL, a, b, c, d, d', n1]
  obtain ⟨f, e⟩ := prodW m fX fL (by rw [vX, abs_of_pos hx]; exact x2) hG hL'
  rw [vX] at e
  rw [F_false]
  unfold relM logM
  refine rsignW_pow f (e.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    (by norm_num)))

/-! ## `kl_divf` -/

/-- One operation on arguments of at most `1`: within `2^-51`. -/
private theorem small_op {z w : ℝ} (hz : |z| ≤ 1) (h : |w - z| ≤ 1 / 2 ^ 52 * |z| + 2 * F64.η) :
    |w - z| ≤ 1 / 2 ^ 51 := by
  have a := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have b : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 52 * 1 ≤ 1 / 2 ^ 51 := by norm_num
  linarith only [h, a, b, hη]

private theorem qM_spec (m : IR.Mode) {w : Binary64} {W : ℝ} (fw : Fin64 w) (hW : |W| ≤ 1 / 1000)
    (e : |F64.val w - W| ≤ 1 / 2 ^ 49) :
    Fin64 (qM m w) ∧ |F64.val (qM m w) - (1 / 2 + W / 3 + W ^ 2 / 4)| ≤ 1 / 2 ^ 44 ∧
      |F64.val (qM m w)| ≤ 1 := by
  have le1 : ∀ {z : ℝ}, |z| ≤ 1 → |z| ≤ 2 ^ (1023 : ℤ) := fun h =>
    h.trans (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) big900)
  have h2 : F64.Fin64 (d64 0x3fe0000000000000) ∧ F64.val (d64 0x3fe0000000000000) = 1 / 2 := by
    have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have h4 : F64.Fin64 (d64 0x3fd0000000000000) ∧ F64.val (d64 0x3fd0000000000000) = 1 / 4 := by
    have := F64.of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have h3 : F64.Fin64 (d64 0x3fd5555555555555) ∧
      F64.val (d64 0x3fd5555555555555) = 6004799503160661 / 18014398509481984 := by
    have := F64.of_decodes (w := 0x3fd5555555555555) (q := 6004799503160661 / 18014398509481984)
      (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  set c3 := F64.val (d64 0x3fd5555555555555) with hc3
  have c3e : |c3 - 1 / 3| ≤ 1 / 2 ^ 54 := by rw [h3.2, abs_le]; norm_num
  have c3b : |c3| ≤ 1 := by rw [h3.2, abs_le]; norm_num
  have wb : |F64.val w| ≤ 1 / 500 := by
    have := abs_sub_abs_le_abs_sub (F64.val w) W
    have : (1 : ℝ) / 1000 + 1 / 2 ^ 49 ≤ 1 / 500 := by norm_num
    linarith only [‹|F64.val w| - |W| ≤ _›, this, e, hW]
  have wb1 : |F64.val w| ≤ 1 := wb.trans (by norm_num)
  -- `w/4`
  have z1 : |F64.val w * (1 / 4)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith only [wb1]
  obtain ⟨f1, e1⟩ := mulM_err m fw h4.1 (by rw [h4.2]; exact le1 z1)
  rw [h4.2, hu] at e1
  change Fin64 (mul64M m w (d64 0x3fd0000000000000)) at f1
  change |F64.val (mul64M m w (d64 0x3fd0000000000000)) - _| ≤ _ at e1
  have e1' := small_op z1 e1
  set t1 := mul64M m w (d64 0x3fd0000000000000)
  have t1b : |F64.val t1| ≤ 1 / 100 := by
    have h := abs_sub_abs_le_abs_sub (F64.val t1) (F64.val w * (1 / 4))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
    have : (1 : ℝ) / 500 + 1 / 2 ^ 51 ≤ 1 / 100 := by norm_num
    linarith only [h, e1', wb, this, abs_nonneg (F64.val w)]
  -- `1/3 + w/4`
  have z2 : |c3 + F64.val t1| ≤ 1 := by
    have := abs_add_le c3 (F64.val t1)
    have c : |c3| ≤ 1 / 2 := by rw [h3.2, abs_le]; norm_num
    linarith only [this, c, t1b]
  obtain ⟨f2, e2⟩ := addM_err m h3.1 f1 (le1 z2)
  rw [← hc3, hu] at e2
  change Fin64 (add64M m (d64 0x3fd5555555555555) t1) at f2
  change |F64.val (add64M m (d64 0x3fd5555555555555) t1) - _| ≤ _ at e2
  have e2' := small_op z2 e2
  set t2 := add64M m (d64 0x3fd5555555555555) t1
  have t2b : |F64.val t2| ≤ 1 / 2 := by
    have h := abs_sub_abs_le_abs_sub (F64.val t2) (c3 + F64.val t1)
    have h' := abs_add_le c3 (F64.val t1)
    have c : |c3| ≤ 34 / 100 := by rw [h3.2, abs_le]; norm_num
    have : (34 : ℝ) / 100 + 1 / 100 + 1 / 2 ^ 51 ≤ 1 / 2 := by norm_num
    linarith only [h, h', c, t1b, e2', this]
  -- `w·(…)`
  have z3 : |F64.val w * F64.val t2| ≤ 1 / 1000 := by
    rw [abs_mul]
    exact (mul_le_mul wb t2b (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f3, e3⟩ := mulM_err m fw f2 (le1 (z3.trans (by norm_num)))
  rw [hu] at e3
  change Fin64 (mul64M m w t2) at f3
  change |F64.val (mul64M m w t2) - _| ≤ _ at e3
  have e3' := small_op (z3.trans (by norm_num)) e3
  set t3 := mul64M m w t2
  have t3b : |F64.val t3| ≤ 1 / 100 := by
    have h := abs_sub_abs_le_abs_sub (F64.val t3) (F64.val w * F64.val t2)
    have : (1 : ℝ) / 1000 + 1 / 2 ^ 51 ≤ 1 / 100 := by norm_num
    linarith only [h, z3, e3', this]
  have z4 : |1 / 2 + F64.val t3| ≤ 1 := by
    have h := abs_add_le (1 / 2 : ℝ) (F64.val t3)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    linarith only [h, t3b]
  obtain ⟨f4, e4⟩ := addM_err m h2.1 f3 (by rw [h2.2]; exact le1 z4)
  rw [h2.2, hu] at e4
  change Fin64 (add64M m (d64 0x3fe0000000000000) t3) at f4
  change |F64.val (add64M m (d64 0x3fe0000000000000) t3) - _| ≤ _ at e4
  have e4' := small_op z4 e4
  have v : qM m w = add64M m (d64 0x3fe0000000000000) t3 := rfl
  rw [v]
  set r := add64M m (d64 0x3fe0000000000000) t3
  refine ⟨f4, ?_, ?_⟩
  · have a2 : |F64.val t2 - (1 / 3 + W / 4)| ≤ 1 / 2 ^ 48 := by
      have h1 : |c3 + F64.val t1 - (1 / 3 + W / 4)| ≤ 1 / 2 ^ 49 := by
        rw [show c3 + F64.val t1 - (1 / 3 + W / 4) = (c3 - 1 / 3) +
          (F64.val t1 - F64.val w * (1 / 4)) + (F64.val w - W) * (1 / 4) by ring]
        refine (abs_add_le _ _).trans ?_
        have h2' := abs_add_le (c3 - 1 / 3) (F64.val t1 - F64.val w * (1 / 4))
        rw [abs_mul (F64.val w - W), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have : (1 : ℝ) / 2 ^ 54 + 1 / 2 ^ 51 + 1 / 2 ^ 49 * (1 / 4) ≤ 1 / 2 ^ 49 := by norm_num
        linarith only [h2', c3e, e1', e, this]
      have tri := abs_sub_le (F64.val t2) (c3 + F64.val t1) (1 / 3 + W / 4)
      have : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 49 ≤ 1 / 2 ^ 48 := by norm_num
      linarith only [tri, e2', h1, this]
    have a3 : |F64.val t3 - W * (1 / 3 + W / 4)| ≤ 1 / 2 ^ 47 := by
      have h1 : |F64.val w * F64.val t2 - W * (1 / 3 + W / 4)| ≤ 1 / 2 ^ 48 := by
        rw [show F64.val w * F64.val t2 - W * (1 / 3 + W / 4) =
          F64.val w * (F64.val t2 - (1 / 3 + W / 4)) + (F64.val w - W) * (1 / 3 + W / 4) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have s : |1 / 3 + W / 4| ≤ 1 / 2 := by
          obtain ⟨u1, u2⟩ := abs_le.1 hW
          rw [abs_le]; constructor <;> linarith only [u1, u2]
        have p := mul_le_mul wb a2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 500)
        have q := mul_le_mul e s (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 49)
        have : (1 : ℝ) / 500 * (1 / 2 ^ 48) + 1 / 2 ^ 49 * (1 / 2) ≤ 1 / 2 ^ 48 := by norm_num
        linarith only [p, q, this]
      have tri := abs_sub_le (F64.val t3) (F64.val w * F64.val t2) (W * (1 / 3 + W / 4))
      have : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 48 ≤ 1 / 2 ^ 47 := by norm_num
      linarith only [tri, e3', h1, this]
    have tri := abs_sub_le (F64.val r) (1 / 2 + F64.val t3) (1 / 2 + W / 3 + W ^ 2 / 4)
    rw [show 1 / 2 + F64.val t3 - (1 / 2 + W / 3 + W ^ 2 / 4) =
      F64.val t3 - W * (1 / 3 + W / 4) by ring] at tri
    have : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 47 ≤ 1 / 2 ^ 44 := by norm_num
    linarith only [tri, e4', a3, this]
  · have h := abs_sub_abs_le_abs_sub (F64.val r) (1 / 2 + F64.val t3)
    have h' := abs_add_le (1 / 2 : ℝ) (F64.val t3)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h'
    have : (1 : ℝ) / 2 + 1 / 100 + 1 / 2 ^ 51 ≤ 1 := by norm_num
    linarith only [h, h', t3b, e4', this]

/-- **Away from `x = y`.** -/
private theorem kl_far (m : IR.Mode) {X Y D : Binary64} {x y : ℝ} (fX : Fin64 X) (fY : Fin64 Y)
    (fD : Fin64 D) (vX : F64.val X = x) (vY : F64.val Y = y) (hx1 : 1 / 2 ^ 149 ≤ x)
    (hx2 : x ≤ 2 ^ 128) (hy1 : 1 / 2 ^ 149 ≤ y) (hy2 : y ≤ 2 ^ 128)
    (eD : |F64.val D - (x - y)| ≤ 1 / 2 ^ 52 * |x - y| + 1 / 2 ^ 1000) (hd : x ≤ 1025 * |x - y|) :
    Pow.Close32 (rsignW (sub64M m (logM m X Y) D)) (F true x y) 0 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hy1
  obtain ⟨fL, hG, hL, -⟩ := lq_spec m fX fY vX vY hx1 hx2 hy1 hy2
  unfold logM
  set L := anyLog.runM m (ExecFloat.Binary.div X Y m)
  set G := Real.log (x / y) with hGd
  have hk := far_kl hx hy (by norm_num : (0 : ℝ) < 1025) hd
  rw [← hGd] at hk
  have e : F true x y = x * G - (x - y) := by rw [F_true, hGd]; ring
  rw [e]
  set K := x * G - (x - y) with hK
  have xg0 : 0 ≤ x * |G| := mul_nonneg hx.le (abs_nonneg _)
  have K0 : 0 ≤ K := by linarith only [hk, xg0]
  have hk' : x * |G| ≤ 2051 * K := by linarith only [hk]
  have axg : |x * G| = x * |G| := by rw [abs_mul, abs_of_pos hx]
  have hd2 : |x - y| ≤ 2052 * K := by
    have h := abs_sub (x * G) K
    rw [show x * G - K = x - y by rw [hK]; ring, axg, abs_of_nonneg K0] at h
    linarith only [h, hk']
  have xK : x ≤ 2 ^ 22 * K := by
    have : (1025 : ℝ) * 2052 ≤ 2 ^ 22 := by norm_num
    have := mul_le_mul_of_nonneg_right this K0
    linarith only [this, hd, hd2]
  have eL : |F64.val L - G| ≤ 1 / 2 ^ 50 + 1 / 2 ^ 48 * |G| := by
    have : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 48 * (1 / 2 ^ 51) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 50 := by norm_num
    linarith only [hL, this]
  have eX : |x * F64.val L - x * G| ≤ 1 / 2 ^ 27 * K := by
    rw [← mul_sub, abs_mul, abs_of_pos hx]
    have h := mul_le_mul_of_nonneg_left eL hx.le
    have a := mul_le_mul_of_nonneg_left xK (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
    have b := mul_le_mul_of_nonneg_left hk' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
    have c : (1 : ℝ) / 2 ^ 50 * (2 ^ 22 * K) + 1 / 2 ^ 48 * (2051 * K) ≤ 1 / 2 ^ 27 * K := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) K0
    linarith only [h, a, b, c]
  have big : x * |G| ≤ 2 ^ 138 := (mul_le_mul hx2 hG (abs_nonneg _) (by positivity)).trans (by norm_num)
  have bK : K ≤ 2 ^ 140 := by
    have h1 := le_abs_self (x * G)
    rw [axg] at h1
    have h2 : -(x - y) ≤ 2 ^ 128 := by linarith only [hx, hy2]
    have : (2 : ℝ) ^ 138 + 2 ^ 128 ≤ 2 ^ 140 := by norm_num
    rw [hK]; linarith only [h1, h2, big, this]
  have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have axl : |x * F64.val L| ≤ 2 ^ 141 := by
    have h := abs_sub_abs_le_abs_sub (x * F64.val L) (x * G)
    rw [axg] at h
    have a : 1 / 2 ^ 27 * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by norm_num) K0
    have : (2 : ℝ) ^ 138 + 2 ^ 140 ≤ 2 ^ 141 := by norm_num
    linarith only [h, eX, a, bK, big, this]
  have to600 : (2 : ℝ) ^ 150 ≤ 2 ^ (1023 : ℤ) :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 150 ≤ 600)).trans big900
  obtain ⟨fA, eA⟩ := mulM_err m fX fL (by
    rw [vX]; exact axl.trans ((pow_le_pow_right₀ (by norm_num) (by norm_num : 141 ≤ 150)).trans to600))
  rw [vX, hu] at eA
  change Fin64 (mul64M m X L) at fA
  change |F64.val (mul64M m X L) - _| ≤ _ at eA
  have t := hη
  have eA' : |F64.val (mul64M m X L) - x * G| ≤ 1 / 2 ^ 27 * K + 1 / 2 ^ 40 * K +
      2 / 2 ^ 1000 := by
    have tri := abs_sub_le (F64.val (mul64M m X L)) (x * F64.val L) (x * G)
    have a : |x * F64.val L| ≤ 2052 * K := by
      have h := abs_sub_abs_le_abs_sub (x * F64.val L) (x * G)
      rw [axg] at h
      have b : 1 / 2 ^ 27 * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by norm_num) K0
      linarith only [h, eX, b, hk']
    have b := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have c : (1 : ℝ) / 2 ^ 52 * (2052 * K) ≤ 1 / 2 ^ 40 * K := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) K0
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 2 / 2 ^ 1000 := by norm_num
    linarith only [tri, eA, eX, b, c, t, n]
  set A := F64.val (mul64M m X L) with hA
  have eS : |A - F64.val D - K| ≤ 1 / 2 ^ 27 * K + 1 / 2 ^ 39 * K + 3 / 2 ^ 1000 := by
    have h := abs_sub (A - x * G) (F64.val D - (x - y))
    rw [show A - x * G - (F64.val D - (x - y)) = A - F64.val D - K by rw [hK]; ring] at h
    have a := mul_le_mul_of_nonneg_left hd2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have b : (1 : ℝ) / 2 ^ 52 * (2052 * K) + 1 / 2 ^ 40 * K ≤ 1 / 2 ^ 39 * K := by
      rw [← mul_assoc, ← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) K0
    have n : (2 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 1000 ≤ 3 / 2 ^ 1000 := by norm_num
    linarith only [h, eA', eD, a, b, n]
  have aS : |A - F64.val D| ≤ 2 * K + 3 / 2 ^ 1000 := by
    have h := abs_sub_abs_le_abs_sub (A - F64.val D) K
    rw [abs_of_nonneg K0] at h
    have b : 1 / 2 ^ 27 * K + 1 / 2 ^ 39 * K ≤ 1 * K := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) K0
    linarith only [h, eS, b]
  obtain ⟨fS, eP⟩ := subM_err m fA fD (by
    rw [← hA]
    refine aS.trans (le_trans ?_ ((pow_le_pow_right₀ (by norm_num) (by norm_num : 142 ≤ 150)).trans to600))
    have : (3 : ℝ) / 2 ^ 1000 ≤ 2 ^ 141 := le_trans (by norm_num) (one_le_pow₀ (by norm_num))
    have e2 : (2 : ℝ) * 2 ^ 140 + 2 ^ 141 = 2 ^ 142 := by norm_num
    linarith only [this, e2, bK])
  rw [← hA, hu] at eP
  change Fin64 (sub64M m (mul64M m X L) D) at fS
  change |F64.val (sub64M m (mul64M m X L) D) - _| ≤ _ at eP
  refine rsignW_pow fS ?_
  rw [abs_of_nonneg K0]
  have tri := abs_sub_le (F64.val (sub64M m (mul64M m X L) D)) (A - F64.val D) K
  have a := mul_le_mul_of_nonneg_left aS (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have b : 1 / 2 ^ 52 * (2 * K) + 1 / 2 ^ 27 * K + 1 / 2 ^ 39 * K ≤ (1 / 2 ^ 26 + 1 / 2 ^ 38) * K := by
    rw [← mul_assoc, ← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) K0
  have n : (1 : ℝ) / 2 ^ 52 * (3 / 2 ^ 1000) + 1 / 2 ^ 1000 + 3 / 2 ^ 1000 ≤ 1 / 2 ^ 800 := by
    norm_num
  linarith only [tri, eP, eS, a, b, n, t]

/-- **Near `x = y`.** -/
private theorem kl_near (m : IR.Mode) {X D : Binary64} {x y : ℝ} (fX : Fin64 X) (fD : Fin64 D)
    (vX : F64.val X = x) (hx1 : 1 / 2 ^ 149 ≤ x) (hx2 : x ≤ 2 ^ 128)
    (eD : |F64.val D - (x - y)| ≤ 1 / 2 ^ 52 * |x - y| + 1 / 2 ^ 1000) (hd : 1023 * |x - y| ≤ x)
    (hy : 0 < y) (hg : x ≠ y → 1 / 2 ^ 25 ≤ |Real.log (x / y)|) :
    Pow.Close32 (rsignW (mul64M m (mul64M m D (ExecFloat.Binary.div D X m))
      (qM m (ExecFloat.Binary.div D X m)))) (F true x y) 0 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hW : |(x - y) / x| ≤ 1 / 1023 := by
    rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]; linarith only [hd]
  have ser3 := ser_kl hx (hW.trans (by norm_num)) 3
  have sz := near_kl hx (hW.trans (by norm_num))
  have e : F true x y = x * Real.log (x / y) - (x - y) := by rw [F_true]; ring
  rw [e]
  set d := x - y with hdd
  set K := x * Real.log (x / y) - d with hK
  set W := d / x with hWd
  have eW : RelEntr.ser 3 W = 1 / 2 + W / 3 + W ^ 2 / 4 := by
    simp only [RelEntr.ser, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  rw [eW] at ser3
  have dW : d * W = |d| * |W| := by
    rw [← abs_mul, abs_of_nonneg]
    rw [hWd, show d * (d / x) = d * d / x by ring]
    exact div_nonneg (mul_self_nonneg _) hx.le
  set P := d * W with hP
  have P0 : 0 ≤ P := dW ▸ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hd2 : |d| ≤ 2 ^ 128 := by
    have := abs_nonneg d
    linarith only [hd, hx2, this]
  have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have to600 : (2 : ℝ) ^ 150 ≤ 2 ^ (1023 : ℤ) :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 150 ≤ 600)).trans big900
  have aD : |F64.val D| ≤ 2 * |d| + 1 / 2 ^ 1000 := by
    have h := abs_sub_abs_le_abs_sub (F64.val D) d
    have b : 1 / 2 ^ 52 * |d| ≤ 1 * |d| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h, eD, b]
  have xinv : 1 / x ≤ 2 ^ 149 := by
    rw [div_le_iff₀ hx]
    have h := mul_le_mul_of_nonneg_left hx1 (by positivity : (0 : ℝ) ≤ 2 ^ 149)
    rwa [mul_one_div, div_self (by positivity)] at h
  have eDx : |F64.val D / x - W| ≤ 1 / 2 ^ 52 * |W| + 1 / 2 ^ 800 := by
    rw [hWd, div_sub_div_same, abs_div, abs_div, abs_of_pos hx]
    refine (div_le_div_of_nonneg_right eD hx.le).trans ?_
    rw [add_div, mul_div_assoc]
    refine add_le_add le_rfl ?_
    have h := mul_le_mul_of_nonneg_left xinv (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
    rw [mul_one_div] at h
    exact h.trans (by norm_num)
  have aDx : |F64.val D / x| ≤ 1 / 1000 := by
    have h := abs_sub_abs_le_abs_sub (F64.val D / x) W
    have b : 1 / 2 ^ 52 * |W| ≤ 1 / 2 ^ 52 * (1 / 1023) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    have c : (1 : ℝ) / 1023 + 1 / 2 ^ 52 * (1 / 1023) + 1 / 2 ^ 800 ≤ 1 / 1000 := by norm_num
    linarith only [h, b, c, eDx, hW]
  obtain ⟨fw, ew⟩ := divM_err m fD fX (by rw [vX]; exact hx.ne') (by
    rw [vX]; exact aDx.trans ((by norm_num : (1 : ℝ) / 1000 ≤ 1).trans
      ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans big900)))
  rw [vX, hu] at ew
  set w := ExecFloat.Binary.div D X m
  have t := hη
  have ew' : |F64.val w - W| ≤ 1 / 2 ^ 50 * |W| + 1 / 2 ^ 799 := by
    have tri := abs_sub_le (F64.val w) (F64.val D / x) W
    have a : |F64.val D / x| ≤ 2 * |W| + 1 / 2 ^ 800 := by
      have h := abs_sub_abs_le_abs_sub (F64.val D / x) W
      have b : 1 / 2 ^ 52 * |W| ≤ 1 * |W| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      linarith only [h, eDx, b]
    have b := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have c : 1 / 2 ^ 52 * (2 * |W|) + 1 / 2 ^ 52 * |W| ≤ 1 / 2 ^ 50 * |W| := by
      rw [← mul_assoc, ← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 800) + 1 / 2 ^ 1000 + 1 / 2 ^ 800 ≤ 1 / 2 ^ 799 := by norm_num
    linarith only [tri, ew, eDx, b, c, n, t]
  have W1 : |W| ≤ 1 / 1000 := hW.trans (by norm_num)
  obtain ⟨fq, eq, aq⟩ := qM_spec m fw W1 (by
    refine ew'.trans ?_
    have b := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
    have c : (1 : ℝ) / 2 ^ 50 * (1 / 1023) + 1 / 2 ^ 799 ≤ 1 / 2 ^ 49 := by norm_num
    linarith only [b, c])
  -- the product `d·w`
  have aw : |F64.val w| ≤ 1 / 500 := by
    have h := abs_sub_abs_le_abs_sub (F64.val w) W
    have b : 1 / 2 ^ 50 * |W| ≤ 1 / 2 ^ 50 * (1 / 1023) := mul_le_mul_of_nonneg_left hW (by positivity)
    have c : (1 : ℝ) / 1023 + 1 / 2 ^ 50 * (1 / 1023) + 1 / 2 ^ 799 ≤ 1 / 500 := by norm_num
    linarith only [h, b, c, ew', hW]
  have aDw : |F64.val D * F64.val w| ≤ 2 ^ 128 := by
    rw [abs_mul]
    have h := mul_le_mul aD aw (abs_nonneg _) (by positivity)
    refine h.trans ?_
    have a : (2 * |d| + 1 / 2 ^ 1000) * (1 / 500) ≤ (2 * 2 ^ 128 + 1) * (1 / 500) :=
      mul_le_mul_of_nonneg_right (by linarith only [hd2, small]) (by norm_num)
    exact a.trans (by norm_num)
  obtain ⟨fp, ep⟩ := mulM_err m fD fw (aDw.trans
    ((pow_le_pow_right₀ (by norm_num) (by norm_num : 128 ≤ 150)).trans to600))
  rw [hu] at ep
  change Fin64 (mul64M m D w) at fp
  change |F64.val (mul64M m D w) - _| ≤ _ at ep
  have eDw : |F64.val D * F64.val w - P| ≤ 1 / 2 ^ 49 * P + 1 / 2 ^ 600 := by
    rw [hP, show F64.val D * F64.val w - d * W =
      (F64.val D - d) * F64.val w + d * (F64.val w - W) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, ← hP, dW]
    have awW : |F64.val w| ≤ 2 * |W| + 1 / 2 ^ 799 := by
      have h := abs_sub_abs_le_abs_sub (F64.val w) W
      have b : 1 / 2 ^ 50 * |W| ≤ 1 * |W| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      linarith only [h, ew', b]
    have a := mul_le_mul eD awW (abs_nonneg _) (by positivity)
    have b := mul_le_mul_of_nonneg_left ew' (abs_nonneg d)
    have n1 : (1 : ℝ) / 2 ^ 52 * |d| * (1 / 2 ^ 799) ≤ 1 / 2 ^ 700 := by
      have h := mul_le_mul_of_nonneg_left hd2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52 * (1 / 2 ^ 799))
      have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 799) * 2 ^ 128 ≤ 1 / 2 ^ 700 := by norm_num
      linarith only [h, this]
    have n2 : (1 : ℝ) / 2 ^ 1000 * (2 * |W| + 1 / 2 ^ 799) ≤ 1 / 2 ^ 999 := by
      have : (2 : ℝ) * |W| + 1 / 2 ^ 799 ≤ 2 := by
        have : (2 : ℝ) * (1 / 1023) + 1 / 2 ^ 799 ≤ 2 := by norm_num
        linarith only [hW, this]
      have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
      exact h.trans (by norm_num)
    have n3 : |d| * (1 / 2 ^ 799) ≤ 1 / 2 ^ 650 := by
      have h := mul_le_mul_of_nonneg_right hd2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 799)
      exact h.trans (by norm_num)
    have c : 1 / 2 ^ 51 * (|d| * |W|) + |d| * |W| * (1 / 2 ^ 50) ≤ 1 / 2 ^ 49 * (|d| * |W|) := by
      rw [mul_comm (|d| * |W|), ← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have n4 : (1 : ℝ) / 2 ^ 700 + 1 / 2 ^ 999 + 1 / 2 ^ 650 ≤ 1 / 2 ^ 600 := by norm_num
    linarith only [a, b, n1, n2, n3, c, n4]
  have bP : P ≤ 2 ^ 128 := by
    rw [dW]
    exact (mul_le_mul hd2 (hW.trans (by norm_num : (1 : ℝ) / 1023 ≤ 1)) (abs_nonneg _)
      (by positivity)).trans (by norm_num)
  have ep' : |F64.val (mul64M m D w) - P| ≤ 1 / 2 ^ 48 * P + 1 / 2 ^ 500 := by
    have tri := abs_sub_le (F64.val (mul64M m D w)) (F64.val D * F64.val w) P
    have a : |F64.val D * F64.val w| ≤ 2 * P + 1 / 2 ^ 600 := by
      have h := abs_sub_abs_le_abs_sub (F64.val D * F64.val w) P
      rw [abs_of_nonneg P0] at h
      have b : 1 / 2 ^ 49 * P ≤ 1 * P := mul_le_mul_of_nonneg_right (by norm_num) P0
      linarith only [h, eDw, b]
    have b := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have c : 1 / 2 ^ 52 * (2 * P) + 1 / 2 ^ 49 * P ≤ 1 / 2 ^ 48 * P := by
      rw [← mul_assoc, ← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) P0
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 600) + 1 / 2 ^ 1000 + 1 / 2 ^ 600 ≤ 1 / 2 ^ 500 := by norm_num
    linarith only [tri, ep, eDw, b, c, n, t]
  set p := F64.val (mul64M m D w) with hp
  set Q := F64.val (qM m w) with hQ
  have ap : |p| ≤ 2 * P + 1 / 2 ^ 500 := by
    have h := abs_sub_abs_le_abs_sub p P
    rw [abs_of_nonneg P0] at h
    have b : 1 / 2 ^ 48 * P ≤ 1 * P := mul_le_mul_of_nonneg_right (by norm_num) P0
    linarith only [h, ep', b]
  have apq : |p * Q| ≤ 2 * P + 1 / 2 ^ 500 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) aq).trans ap
  obtain ⟨fr, er⟩ := mulM_err m fp fq (by
    rw [← hp, ← hQ]
    refine apq.trans (le_trans ?_ ((pow_le_pow_right₀ (by norm_num) (by norm_num : 130 ≤ 150)).trans to600))
    have : (1 : ℝ) / 2 ^ 500 ≤ 2 ^ 129 := le_trans (by norm_num) (one_le_pow₀ (by norm_num))
    have e2 : (2 : ℝ) * 2 ^ 128 + 2 ^ 129 = 2 ^ 130 := by norm_num
    linarith only [this, e2, bP])
  rw [← hp, ← hQ, hu] at er
  change Fin64 (mul64M m (mul64M m D w) (qM m w)) at fr
  change |F64.val (mul64M m (mul64M m D w) (qM m w)) - _| ≤ _ at er
  set S := 1 / 2 + W / 3 + W ^ 2 / 4 with hS
  have epq : |p * Q - P * S| ≤ 1 / 2 ^ 43 * P + 1 / 2 ^ 499 := by
    rw [show p * Q - P * S = (p - P) * Q + P * (Q - S) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul P, abs_of_nonneg P0]
    have a := mul_le_mul ep' aq (abs_nonneg _) (by positivity)
    have b := mul_le_mul_of_nonneg_left eq P0
    have c : 1 / 2 ^ 48 * P + P * (1 / 2 ^ 44) ≤ 1 / 2 ^ 43 * P := by
      rw [mul_comm P, ← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) P0
    have n : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 499 := by norm_num
    linarith only [a, b, c, n]
  have W3 : |W| ^ 3 * (15 / 14) ≤ 1 / 2 ^ 29 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hW 3
    have c : ((1 : ℝ) / 1023) ^ 3 * (15 / 14) ≤ 1 / 2 ^ 29 := by norm_num
    exact (mul_le_mul_of_nonneg_right h (by norm_num)).trans c
  have eS : |K - P * S| ≤ 1 / 2 ^ 29 * P := by
    refine ser3.trans ?_
    rw [mul_comm (1 / 2 ^ 29) P]
    exact mul_le_mul_of_nonneg_left W3 P0
  have KP : P ≤ 3 * K := by linarith only [sz.1, P0]
  have K0 : 0 ≤ K := by linarith only [sz.1, P0]
  refine rsignW_pow fr ?_
  rw [abs_of_nonneg K0]
  have tri := abs_sub_le (F64.val (mul64M m (mul64M m D w) (qM m w))) (p * Q) K
  have tri2 := abs_sub_le (p * Q) (P * S) K
  rw [abs_sub_comm (P * S) K] at tri2
  have a := mul_le_mul_of_nonneg_left apq (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have c : 1 / 2 ^ 52 * (2 * P) + 1 / 2 ^ 43 * P + 1 / 2 ^ 29 * P ≤ 1 / 2 ^ 28 * P := by
    rw [← mul_assoc, ← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) P0
  have d' := mul_le_mul_of_nonneg_left KP (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 28)
  have f : 1 / 2 ^ 28 * (3 * K) ≤ 1 / 2 ^ 27 * (2 * K) := by
    rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) K0
  by_cases d0 : d = 0
  · have D0 : |F64.val D| ≤ 1 / 2 ^ 1000 := by
      have h := eD
      rw [d0, abs_zero, mul_zero, zero_add, sub_zero] at h
      exact h
    have Dw : |F64.val D * F64.val w| ≤ 1 / 2 ^ 1000 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (aw.trans (by norm_num))).trans D0
    have p0' : |p| ≤ 1 / 2 ^ 998 := by
      have h := abs_sub_abs_le_abs_sub p (F64.val D * F64.val w)
      have b := mul_le_mul_of_nonneg_left Dw (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 998 := by
        norm_num
      linarith only [h, ep, b, n, t, Dw]
    have pq0 : |p * Q| ≤ 1 / 2 ^ 998 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) aq).trans p0'
    have Kz : K = 0 := by
      have h : x = y := sub_eq_zero.1 (hdd ▸ d0)
      rw [hK, d0, sub_zero, ← h, div_self hx.ne', Real.log_one, mul_zero]
    rw [Kz, mul_zero, zero_add, sub_zero]
    have h := abs_sub_abs_le_abs_sub (F64.val (mul64M m (mul64M m D w) (qM m w))) (p * Q)
    have b := mul_le_mul_of_nonneg_left pq0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 998) + 1 / 2 ^ 1000 + 1 / 2 ^ 998 ≤ 1 / 2 ^ 800 := by
      norm_num
    linarith only [h, er, b, n, t, pq0]
  · have Wlo : 1 / 2 ^ 26 ≤ |W| := by
      have g := hg (fun h => d0 (by rw [hdd, h, sub_self]))
      have hy2 : x ≤ 2 * y := by
        have := le_abs_self d
        rw [hdd] at this hd
        linarith only [this, hd, abs_nonneg (x - y)]
      have up : |Real.log (x / y)| ≤ 2 * |W| := by
        rw [hWd, abs_div, abs_of_pos hx]
        have a := Real.log_le_sub_one_of_pos (div_pos hx hy)
        have b := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
        rw [inv_div] at b
        rw [div_sub_one hy.ne', ← hdd] at a
        rw [one_sub_div hx.ne', ← hdd] at b
        have u : d / y ≤ 2 * (|d| / x) := by
          rw [show 2 * (|d| / x) = |d| / (x / 2) by ring]
          exact (div_le_div_of_nonneg_right (le_abs_self _) hy.le).trans
            (div_le_div_of_nonneg_left (abs_nonneg _) (by linarith only [hx])
              (by linarith only [hy2]))
        have l : -(2 * (|d| / x)) ≤ d / x := by
          have h1 : -(|d| / x) ≤ d / x := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) hx.le
          have h2 : 0 ≤ |d| / x := div_nonneg (abs_nonneg _) hx.le
          linarith only [h1, h2]
        exact abs_le.2 ⟨l.trans b, a.trans u⟩
      have : (1 : ℝ) / 2 ^ 25 = 2 * (1 / 2 ^ 26) := by norm_num
      linarith only [g, up, this]
    have Plo : 1 / 2 ^ 201 ≤ P := by
      have e1 : P = x * (|W| * |W|) := by
        rw [abs_mul_abs_self, hP, hWd]
        rw [show x * (d / x * (d / x)) = d * (d / x) * (x / x) by ring, div_self hx.ne', mul_one]
      rw [e1]
      refine le_trans ?_ (mul_le_mul hx1 (mul_le_mul Wlo Wlo (by positivity) (abs_nonneg _))
        (by positivity) hx.le)
      norm_num
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 500) + 1 / 2 ^ 1000 + 1 / 2 ^ 499 ≤ 1 / 2 ^ 30 * (1 / 2 ^ 201) := by
      norm_num
    have n' := mul_le_mul_of_nonneg_left Plo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 30)
    have c' : 1 / 2 ^ 52 * (2 * P) + 1 / 2 ^ 43 * P + 1 / 2 ^ 29 * P + 1 / 2 ^ 30 * P ≤ 1 / 2 ^ 28 * P := by
      rw [← mul_assoc, ← add_mul, ← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) P0
    have g : 1 / 2 ^ 27 * (2 * K) ≤ (1 / 2 ^ 26 + 1 / 2 ^ 38) * K := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) K0
    have z : (0 : ℝ) ≤ 1 / 2 ^ 800 := by positivity
    linarith only [tri, tri2, er, a, epq, eS, t, n, n', c', d', f, g, z]

theorem klM_spec (m : IR.Mode) {x y : Binary32} (fx : Fin32 x) (fy : Fin32 y) (hx : 0 < val x)
    (hy : 0 < val y) : Pow.Close32 (klM m x y) (F true (val x) (val y)) 0 := by
  obtain ⟨fX, vX⟩ := extM_spec m fx
  obtain ⟨fY, vY⟩ := extM_spec m fy
  obtain ⟨x1, x2⟩ := pos32_bounds fx hx
  obtain ⟨y1, y2⟩ := pos32_bounds fy hy
  unfold klM
  dsimp only
  set X := extM m x
  set Y := extM m y
  set x' := val x
  set y' := val y
  have bd : |x' - y'| ≤ 2 ^ 128 := by rw [abs_le]; constructor <;> linarith only [hx, hy, x2, y2]
  have to600 : ∀ n : ℕ, n ≤ 600 → (2 : ℝ) ^ n ≤ 2 ^ (1023 : ℤ) := fun n h =>
    (pow_le_pow_right₀ (by norm_num) h).trans big900
  have t := hη
  obtain ⟨fD, eD⟩ := subM_err m fX fY (by rw [vX, vY]; exact bd.trans (to600 128 (by norm_num)))
  rw [vX, vY, hu] at eD
  replace eD : |F64.val (sub64M m X Y) - (x' - y')| ≤ 1 / 2 ^ 52 * |x' - y'| + 1 / 2 ^ 1000 :=
    eD.trans (add_le_add le_rfl t)
  change Fin64 (sub64M m X Y) at fD
  set D := sub64M m X Y
  obtain ⟨fA, vA⟩ : Fin64 (absF D) ∧ F64.val (absF D) = |F64.val D| := by
    have e : absF D = ExecFloat.Binary.abs D := by
      unfold absF d64; rw [abs_eq_word, Mathri.F64.sp64_absW]
    rw [e]; exact ⟨abs_fin fD, val_abs fD⟩
  have h16 : F64.Fin64 (d64 0x4090000000000000) ∧ F64.val (d64 0x4090000000000000) = 1024 := by
    have := F64.of_decodes (w := 0x4090000000000000) (q := 1024) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have aD : |F64.val D| ≤ 2 * |x' - y'| + 1 / 2 ^ 1000 := by
    have h := abs_sub_abs_le_abs_sub (F64.val D) (x' - y')
    have b : 1 / 2 ^ 52 * |x' - y'| ≤ 1 * |x' - y'| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h, eD, b]
  have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  obtain ⟨fM, eM⟩ := mulM_err m h16.1 fA (by
    rw [vA, h16.2, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    refine le_trans ?_ (to600 140 (by norm_num))
    have e : (1024 : ℝ) * (2 * 2 ^ 128 + 1) ≤ 2 ^ 140 := by norm_num
    linarith only [aD, bd, small, e])
  rw [vA, h16.2, hu, abs_of_nonneg (mul_nonneg (by norm_num) (abs_nonneg _) :
    (0 : ℝ) ≤ 1024 * |F64.val D|)] at eM
  change Fin64 (mul64M m (d64 0x4090000000000000) (absF D)) at fM
  change |F64.val (mul64M m (d64 0x4090000000000000) (absF D)) - _| ≤ _ at eM
  obtain ⟨m1, m2⟩ := abs_le.1 eM
  have aD1 := abs_sub_abs_le_abs_sub (F64.val D) (x' - y')
  have aD2 := abs_sub_abs_le_abs_sub (x' - y') (F64.val D)
  rw [abs_sub_comm (x' - y')] at aD2
  have d0 := abs_nonneg (x' - y')
  have tiny : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 149) := by norm_num
  have n1000 : (2000 : ℝ) * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 980 := by norm_num
  have n980 : (1 : ℝ) / 2 ^ 980 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 149) := by norm_num
  have e52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 100000 := by norm_num
  have p1 := mul_le_mul_of_nonneg_right e52 (abs_nonneg (F64.val D))
  have p2 := mul_le_mul_of_nonneg_right e52 d0
  split_ifs with h
  · have h' := (F64.lt_iff fX fM).1 (of_decide_eq_true h)
    rw [vX] at h'
    refine kl_far m fX fY fD vX vY x1 x2 y1 y2 eD ?_
    linarith only [h', m2, aD1, eD, p1, p2, d0, t, x1, n1000, n980]
  · have h' := not_lt.1 (fun h' => h (decide_eq_true ((F64.lt_iff fX fM).2 h')))
    rw [vX] at h'
    refine kl_near m fX fD vX x1 x2 eD ?_ hy (gap fx fy hx hy)
    linarith only [h', m1, aD2, eD, p1, p2, d0, t, x1, n1000, n980]

/-! ## The specs and the registrations -/

/-- **`rel_entrf` within an ulp** in every mode. -/
theorem relFn_spec (m : IR.Mode) : Spec32 false (relFn.runM m) 0 := by
  rw [show relFn.runM m = shell false (relM m) from funext₂ (relFn_runM m)]
  exact ⟨fun x y fx fy hx hy => by
    rw [shell_main _ _ fx fy hx hy]; exact relM_spec m fx fy hx hy, shell_ends _ _⟩

/-- **`kl_divf` within an ulp** in every mode. -/
theorem klFn_spec (m : IR.Mode) : Spec32 true (klFn.runM m) 0 := by
  rw [show klFn.runM m = shell true (klM m) from funext₂ (klFn_runM m)]
  exact ⟨fun x y fx fy hx hy => by
    rw [shell_main _ _ fx fy hx hy]; exact klM_spec m fx fy hx hy, shell_ends _ _⟩

def relCertified : Certified32 false :=
  ⟨relFn, 0, "Mathri.Special.RelEntr.F32.P0.Any.relCertified",
    (funext₂ relFn.runM_nearest : relFn.runM .nearest = relFn.run) ▸ relFn_spec .nearest⟩

def klCertified : Certified32 true :=
  ⟨klFn, 0, "Mathri.Special.RelEntr.F32.P0.Any.klCertified",
    (funext₂ klFn.runM_nearest : klFn.runM .nearest = klFn.run) ▸ klFn_spec .nearest⟩

def relAlt : AnyMode32Of2 where
  F := rel_entrf
  onRun f a := match a with
    | .cr => Spec32CR false f
    | .p n => Spec32 false f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofRel_entrf relCertified
  anyMode := relFn_spec
  theorem_ := "Mathri.Special.RelEntr.F32.P0.Any.relFn_spec"

def klAlt : AnyMode32Of2 where
  F := Mathri.Special.KlDiv.kl_divf
  onRun f a := match a with
    | .cr => Spec32CR true f
    | .p n => Spec32 true f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Mathri.Special.KlDiv.ofKl_divf klCertified
  anyMode := klFn_spec
  theorem_ := "Mathri.Special.RelEntr.F32.P0.Any.klFn_spec"

def relAltP0 : AltMode32Of2 :=
  relAlt.alt (ofRel_entrf RelEntr.F32.P0.Gen.certified) rfl "Mathri.Special.RelEntr.F32.P0.Any.relAltP0"

def relAltP0NoFma : AltMode32Of2 :=
  relAlt.alt (ofRel_entrf RelEntr.F32.P0.Gen.noFma) rfl
    "Mathri.Special.RelEntr.F32.P0.Any.relAltP0NoFma"

def klAltP0 : AltMode32Of2 :=
  klAlt.alt (Mathri.Special.KlDiv.ofKl_divf Mathri.Special.KlDiv.F32.P0.Gen.certified) rfl
    "Mathri.Special.RelEntr.F32.P0.Any.klAltP0"

def klAltP0NoFma : AltMode32Of2 :=
  klAlt.alt (Mathri.Special.KlDiv.ofKl_divf Mathri.Special.KlDiv.F32.P0.Gen.noFma) rfl
    "Mathri.Special.RelEntr.F32.P0.Any.klAltP0NoFma"

end Mathri.Special.RelEntr.F32.P0.Any
