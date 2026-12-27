/-
`mathri_rgammaf_p0_any` (`anyFn`): `rgammaf` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_rgammaf_p0` runs outside round-to-nearest: `1/(y p)` in binary64 in the
caller's mode, with `y` the binary64 kernel of the FMA-free `mathri_tgammaf_p0`
(`Mathri.Tgamma.coreM`, within `2^-26` of `Γ`), rounded to nearest on its words. From `0x1.18522p5`
to `44`, `y` is the kernel at `x - 9` and `p = (x - 1)...(x - 9)`; else `p = 1`. Below `2^-40` the
result is `x`, from `44` on `+0`.
-/
module

public import Mathri.Special.Rgamma.Promise
public import Mathri.Special.Rgamma.F32.P0.Gen
public import Mathri.Registry.Base
public import Mathri.Tgamma.F32.P0.Gen
public import Mathri.F32.RndW
import Mathri.Special.Rgamma.Real
import Mathri.Tgamma.F32.Core
import Mathri.Tgamma.F32.Ends
import Mathri.Tgamma.F32.Path
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F32.EFT
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Tgamma Mathri.Special.Rgamma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- `44` in binary32. -/
def w44 : Nat := 0x42300000
/-- The largest finite binary32 in binary64, and its negative. -/
def wMax : Nat := 0x47efffffe0000000
def wMMax : Nat := 0xc7efffffe0000000

abbrev words : TgWords := Mathri.Tgamma.F32.P0.Data.words

/-- The factor `X - j`, `X` at variable 0. -/
def facIR {Γ : List Ty} (j : Nat) : Exp (.f64 :: Γ) .f64 := .sub64 (v# 0) (.f64 (wInt j))

/-- `(X - 1)...(X - 9)`, `X` at variable 0. -/
def prodIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .mul64 (.mul64
    (.mul64 (.mul64 (facIR 1) (facIR 2)) (.mul64 (facIR 3) (facIR 4)))
    (.mul64 (.mul64 (facIR 5) (facIR 6)) (.mul64 (facIR 7) (facIR 8)))) (facIR 9)

/-- Whether `x` is positive and from `0x1.18522p5` on, `ux` at variable `i`. -/
def bigIR {Γ : List Ty} (i : Var Γ .u32) : Exp Γ .bool :=
  .ite (.ult (.var i) (.word 0x80000000#32)) (.ult (.word (BitVec.ofNat 32 (wXHI - 1))) (.var i))
    (.bconst false)

/-- The finite inputs past the specials, in `[ux, x]`. -/
def coreRIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "Gamma(x) = Gamma(t) p, with t = x and p = 1, or t = x - 9 from 0x1.18522p5 on.") <|
  .let_ "t" (.ite (bigIR .zero) (.sub (v# 1) (.f32 0x41100000)) (v# 1))
  (.let_ "p" (.ite (bigIR (.succ .zero))
      (.let_ "X" (.ext (v# 2)) prodIR) (.f64 wOne))
  (.let_ "y" (.let_ "uy" (.bits (v# 1))
      (.let_ "ay" (.and (v# 0) (.word 0x7fffffff#32)) (coreIR words)))
  (.let_ "q" (.div64 (.f64 wOne) (.mul64 (v# 0) (v# 1)))
  (.ite (.lt64 (.f64 wMax) (v# 0))
    (.flag .overflow (v# 5) (.ofBits (.word 0x7f800000#32)))
  (.ite (.lt64 (v# 0) (.f64 wMMax))
    (.flag .overflow (v# 5) (.ofBits (.word 0xff800000#32)))
    (F32.rndWIR (v# 0)))))))

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .note (.rem "1/Gamma(x) in binary64 in the current mode, rounded to nearest on its words.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wPow2)))
      (.note (.rem "|x| < 2^-40: x (1 + Euler's constant x ...).") <| v# 1)
    (.ite (.ite (.ult (.word 0x7fffffff#32) (v# 0))
        (Mathri.Pow.yIntIR (.and (v# 0) (.word 0x7fffffff#32))) (.bconst false))
      (.ofBits (.word 0#32))
    (.ite (.ite (.ult (v# 0) (.word 0x80000000#32))
        (.ult (.word (BitVec.ofNat 32 (w44 - 1))) (v# 0)) (.bconst false))
      (.ofBits (.word 0#32))
      coreRIR)))
  (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0#32))
  (.ite (.eq (v# 0) (.word 0xff800000#32))
    (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))
    (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_rgammaf_p0_any", anyIR⟩

def facM' (m : Mode) (X : Binary64) (j : Nat) : Binary64 := sub64M m X (f64w (wInt j))

def prodM (m : Mode) (X : Binary64) : Binary64 :=
  mul64M m (mul64M m
    (mul64M m (mul64M m (facM' m X 1) (facM' m X 2)) (mul64M m (facM' m X 3) (facM' m X 4)))
    (mul64M m (mul64M m (facM' m X 5) (facM' m X 6)) (mul64M m (facM' m X 7) (facM' m X 8))))
    (facM' m X 9)

def bigW (ux : BitVec 32) : Bool :=
  if ux.toNat < (0x80000000#32).toNat then decide ((BitVec.ofNat 32 (wXHI - 1)).toNat < ux.toNat)
  else false

/-- `x - 9` in binary32 in the mode `m`. -/
def sub9M (m : Mode) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.sub x (ExecFloat.Binary.ofNatBits 0x41100000) m

/-- The last step: the quotient rounded. -/
noncomputable def lastM (q : Binary64) : Binary32 :=
  if decide (f64w wMax < q) then ExecFloat.Binary.ofNatBits 0x7f800000
  else if decide (q < f64w wMMax) then ExecFloat.Binary.ofNatBits 0xff800000
  else F32.rndWF q

/-- The quotient. -/
noncomputable def quotM (m : Mode) (x : Binary32) : Binary64 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let t := if bigW ux then sub9M m x else x
  let p := if bigW ux then prodM m (extM m x) else f64w wOne
  div64M m (f64w wOne)
    (mul64M m (coreM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t))) p)

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wPow2).toNat then x
    else if (if (0x7fffffff#32).toNat < ux.toNat then Mathri.Pow.yIntW (ux &&& 0x7fffffff#32)
        else false) then ExecFloat.Binary.ofNatBits 0
    else if (if ux.toNat < (0x80000000#32).toNat then
        decide ((BitVec.ofNat 32 (w44 - 1)).toNat < ux.toNat) else false) then
      ExecFloat.Binary.ofNatBits 0
    else lastM (quotM m x)
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits 0
  else ExecFloat.Binary.ofNatBits 0x7fc00000

private theorem yIntIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ay : Exp Γ .u32)
    (ρ : Env Γ) : (Mathri.Pow.yIntIR ay).evalM m pool ρ = Mathri.Pow.yIntW (ay.evalM m pool ρ) := by
  simp only [Mathri.Pow.yIntIR, Mathri.Pow.yIntW, Mathri.Pow.yFracZeroIR, Mathri.Pow.yFracZero,
    Mathri.Pow.yShift, Exp.evalM, Env.get]
  rfl

private theorem core_eval (m : Mode) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (coreIR words).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) = coreM m words ux :=
  coreIR_evalM m words ux ρ

private theorem coreRIR_evalM (m : Mode) (x : Binary32) :
    coreRIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      lastM (quotM m x) := by
  unfold coreRIR lastM quotM bigW sub9M prodM facM'
  simp only [bigIR, prodIR, facIR, Exp.evalM, Env.get, F32.rndWIR_evalM, core_eval,
    decide_eq_true_eq]
  rfl

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF
  simp only [Exp.evalM, Env.get, coreRIR_evalM, yIntIR_evalM, decide_eq_true_eq,
    show (0#32).toNat = 0 from rfl, show (2143289344#32).toNat = 2143289344 from rfl, ite_self]

/-! ## The kernel's quotient -/

private theorem big : (2 : ℝ) ^ 700 ≤ 2 ^ (1023 : ℤ) :=
  le_trans (by norm_num : (2 : ℝ) ^ 700 ≤ 2 ^ (700 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

private theorem eta_le : 2 * η ≤ 1 / 2 ^ 900 := by
  unfold η
  have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-901 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / 2 ^ 900 = 2 * 2 ^ (-901 : ℤ) by norm_num]
  linarith only [this]

/-- One rounding: a relative error of `2^-51`, for a result from `2^-700` on. -/
private theorem rel_step {v z : ℝ} (hv : |v - z| ≤ 2 * u * |z| + 2 * η) (hz : 1 / 2 ^ 700 ≤ |z|) :
    |v - z| ≤ 1 / 2 ^ 51 * |z| := by
  have hη := eta_le
  have h1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 52 * |z| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
    norm_num
  rw [u2] at hv
  linarith only [hv, hη, h1]

/-- `v` is `V` within the relative error `e`, and `V` is in `[2^-300, 2^300]`. -/
private structure Rel (v : Binary64) (V e : ℝ) : Prop where
  fin : Fin64 v
  err : |val v - V| ≤ e * |V|

private theorem rel_bounds {v : Binary64} {V e : ℝ} (h : Rel v V e) (he : e ≤ 1 / 2) :
    |V| / 2 ≤ |val v| ∧ |val v| ≤ 2 * |V| := by
  have h1 := abs_sub_abs_le_abs_sub (val v) V
  have h2 := abs_sub_abs_le_abs_sub V (val v)
  rw [abs_sub_comm] at h2
  have h3 := h.err.trans (mul_le_mul_of_nonneg_right he (abs_nonneg V))
  have h4 := abs_nonneg V
  exact ⟨by linarith only [h2, h3], by linarith only [h1, h3, h4]⟩

private theorem rel_mul (m : Mode) {a b : Binary64} {A B e1 e2 : ℝ} (ha : Rel a A e1)
    (hb : Rel b B e2) (h1 : 0 ≤ e1) (h2 : 0 ≤ e2) (h1' : e1 ≤ 1 / 2 ^ 20) (h2' : e2 ≤ 1 / 2 ^ 20)
    (lo : 1 / 2 ^ 600 ≤ |A * B|) (hi : |A * B| ≤ 2 ^ 600) :
    Rel (mul64M m a b) (A * B) (e1 + e2 + 1 / 2 ^ 19 * e1 + 1 / 2 ^ 50) := by
  have ae := abs_nonneg A
  have be := abs_nonneg B
  have hp : |val a * val b - A * B| ≤ (e1 + e2 + e1 * e2) * |A * B| := by
    have av : |val a| ≤ (1 + e1) * |A| := by
      have := abs_sub_abs_le_abs_sub (val a) A
      linarith only [this, ha.err]
    rw [show val a * val b - A * B = val a * (val b - B) + (val a - A) * B by ring, abs_mul A B]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 := mul_le_mul av hb.err (abs_nonneg _) (by positivity)
    have t2 := mul_le_mul_of_nonneg_right ha.err be
    linarith only [t1, t2]
  have P0 := abs_nonneg (A * B)
  have small : e1 + e2 + e1 * e2 ≤ 1 / 2 ^ 18 := by
    have := mul_le_mul h1' h2' h2 (by positivity)
    have n : (1 : ℝ) / 2 ^ 20 + 1 / 2 ^ 20 + 1 / 2 ^ 20 * (1 / 2 ^ 20) ≤ 1 / 2 ^ 18 := by norm_num
    linarith only [this, h1', h2', n]
  have hp' := hp.trans (mul_le_mul_of_nonneg_right small P0)
  have l1 := abs_sub_abs_le_abs_sub (A * B) (val a * val b)
  rw [abs_sub_comm] at l1
  have l2 := abs_sub_abs_le_abs_sub (val a * val b) (A * B)
  have c : (1 : ℝ) / 2 ^ 18 * |A * B| ≤ 1 / 2 * |A * B| :=
    mul_le_mul_of_nonneg_right (by norm_num) P0
  have zlo : 1 / 2 ^ 700 ≤ |val a * val b| := by
    have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 * (1 / 2 ^ 600) := by norm_num
    linarith only [l1, hp', c, lo, this]
  have zhi : |val a * val b| ≤ 2 * |A * B| := by linarith only [l2, hp', c, P0]
  obtain ⟨f, v⟩ := mulM_err m ha.fin hb.fin (zhi.trans
    ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans (le_trans (by norm_num) big)))
  change Fin64 (mul64M m a b) at f
  change |val (mul64M m a b) - val a * val b| ≤ _ at v
  have v' := rel_step v zlo
  refine ⟨f, ?_⟩
  have g := abs_sub_le (val (mul64M m a b)) (val a * val b) (A * B)
  have v'' := v'.trans (mul_le_mul_of_nonneg_left zhi (by positivity))
  have e12 : e1 * e2 ≤ 1 / 2 ^ 19 * e1 := by
    have := mul_le_mul_of_nonneg_left (h2'.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 19)) h1
    linarith only [this]
  have e12' := mul_le_mul_of_nonneg_right e12 P0
  linarith only [g, v'', hp, e12', P0]

private theorem rel_fac (m : Mode) {X : Binary64} (hX : Fin64 X) (h1 : 35 ≤ val X)
    (h2 : val X ≤ 44) (j : ℕ) (hj : j < 10) (hw : Fin64 (f64w (wInt j)) ∧ val (f64w (wInt j)) = j) :
    Rel (facM' m X j) (val X - j) (1 / 2 ^ 51) ∧ 26 ≤ val X - j ∧ val X - j ≤ 44 := by
  have j9 : (j : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.1 hj
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have lo : 26 ≤ val X - j := by linarith only [h1, j9]
  have hi : val X - j ≤ 44 := by linarith only [h2, j0]
  have a : |val X - j| = val X - j := abs_of_nonneg (by linarith only [lo])
  obtain ⟨f, v⟩ := subM_err m hX hw.1 (by
    rw [hw.2, a]; exact hi.trans (le_trans (by norm_num) big))
  change Fin64 (facM' m X j) at f
  change |val (facM' m X j) - (val X - val (f64w (wInt j)))| ≤ _ at v
  rw [hw.2] at v
  exact ⟨⟨f, rel_step v (by rw [a]; exact le_trans (by norm_num) lo)⟩, lo, hi⟩

private theorem wInts : ∀ j : Fin 10, decodes (wInt j.1) (j.1 : ℚ) = true := by decide +kernel

private theorem wInt_spec (j : ℕ) (hj : j < 10) :
    Fin64 (f64w (wInt j)) ∧ val (f64w (wInt j)) = j := by
  obtain ⟨f, v⟩ := of_decodes (wInts ⟨j, hj⟩)
  exact ⟨f, v.trans (by push_cast; rfl)⟩

/-- A product of two factors' products. -/
private theorem rel_two (m : Mode) {a b : Binary64} {A B e e' : ℝ} (ha : Rel a A e) (hb : Rel b B e)
    (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2 ^ 20) (lo : 1 ≤ A * B) (hi : A * B ≤ 2 ^ 60)
    (he : e + e + 1 / 2 ^ 19 * e + 1 / 2 ^ 50 ≤ e') : Rel (mul64M m a b) (A * B) e' := by
  have p : |A * B| = A * B := abs_of_nonneg (le_trans zero_le_one lo)
  have r := rel_mul m ha hb h0 h0 h1 h1
    (by rw [p]; exact le_trans (by norm_num) lo) (by rw [p]; exact hi.trans (by norm_num))
  exact ⟨r.fin, r.err.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))⟩

/-- The product of the nine factors. -/
private theorem prod_spec (m : Mode) {X : Binary64} (hX : Fin64 X) (h1 : 35 ≤ val X)
    (h2 : val X ≤ 44) :
    Rel (prodM m X) ((val X - 1) * (val X - 2) * (val X - 3) * (val X - 4) * (val X - 5) *
        (val X - 6) * (val X - 7) * (val X - 8) * (val X - 9)) (1 / 2 ^ 42) ∧
      1 ≤ (val X - 1) * (val X - 2) * (val X - 3) * (val X - 4) * (val X - 5) *
        (val X - 6) * (val X - 7) * (val X - 8) * (val X - 9) ∧
      (val X - 1) * (val X - 2) * (val X - 3) * (val X - 4) * (val X - 5) *
        (val X - 6) * (val X - 7) * (val X - 8) * (val X - 9) ≤ 2 ^ 50 := by
  have f : ∀ j : ℕ, j < 10 → Rel (facM' m X j) (val X - j) (1 / 2 ^ 51) ∧ 26 ≤ val X - j ∧
      val X - j ≤ 44 := fun j hj => rel_fac m hX h1 h2 j hj (wInt_spec j hj)
  have g : ∀ j : ℕ, j < 10 → Rel (facM' m X j) (val X - j) (1 / 2 ^ 51) ∧ 1 ≤ val X - j ∧
      val X - j ≤ 44 := fun j hj => ⟨(f j hj).1, le_trans (by norm_num) (f j hj).2.1, (f j hj).2.2⟩
  obtain ⟨r1, a1, b1⟩ := g 1 (by norm_num)
  obtain ⟨r2, a2, b2⟩ := g 2 (by norm_num)
  obtain ⟨r3, a3, b3⟩ := g 3 (by norm_num)
  obtain ⟨r4, a4, b4⟩ := g 4 (by norm_num)
  obtain ⟨r5, a5, b5⟩ := g 5 (by norm_num)
  obtain ⟨r6, a6, b6⟩ := g 6 (by norm_num)
  obtain ⟨r7, a7, b7⟩ := g 7 (by norm_num)
  obtain ⟨r8, a8, b8⟩ := g 8 (by norm_num)
  obtain ⟨r9, a9, b9⟩ := g 9 (by norm_num)
  push_cast at r1 r2 r3 r4 r5 r6 r7 r8 r9 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9
  -- bounds of the partial products
  have bnd : ∀ {p q P Q : ℝ}, 1 ≤ p → p ≤ P → 1 ≤ q → q ≤ Q → 1 ≤ p * q ∧ p * q ≤ P * Q :=
    fun hp hP hq hQ => ⟨one_le_mul_of_one_le_of_one_le hp hq,
      mul_le_mul hP hQ (le_trans zero_le_one hq) (le_trans zero_le_one (hp.trans hP))⟩
  have c12 := bnd a1 b1 a2 b2
  have c34 := bnd a3 b3 a4 b4
  have c56 := bnd a5 b5 a6 b6
  have c78 := bnd a7 b7 a8 b8
  have c14 := bnd c12.1 c12.2 c34.1 c34.2
  have c58 := bnd c56.1 c56.2 c78.1 c78.2
  have c18 := bnd c14.1 c14.2 c58.1 c58.2
  have c19 := bnd c18.1 c18.2 a9 b9
  have r12 := rel_two (e' := 1 / 2 ^ 48) m r1 r2 (by positivity) (by norm_num) c12.1
    (c12.2.trans (by norm_num)) (by norm_num)
  have r34 := rel_two (e' := 1 / 2 ^ 48) m r3 r4 (by positivity) (by norm_num) c34.1
    (c34.2.trans (by norm_num)) (by norm_num)
  have r56 := rel_two (e' := 1 / 2 ^ 48) m r5 r6 (by positivity) (by norm_num) c56.1
    (c56.2.trans (by norm_num)) (by norm_num)
  have r78 := rel_two (e' := 1 / 2 ^ 48) m r7 r8 (by positivity) (by norm_num) c78.1
    (c78.2.trans (by norm_num)) (by norm_num)
  have r14 := rel_two (e' := 1 / 2 ^ 46) m r12 r34 (by positivity) (by norm_num) c14.1
    (c14.2.trans (by norm_num)) (by norm_num)
  have r58 := rel_two (e' := 1 / 2 ^ 46) m r56 r78 (by positivity) (by norm_num) c58.1
    (c58.2.trans (by norm_num)) (by norm_num)
  have r18 := rel_two (e' := 1 / 2 ^ 44) m r14 r58 (by positivity) (by norm_num) c18.1
    (c18.2.trans (by norm_num)) (by norm_num)
  have p9 : |val X - 9| = val X - 9 := abs_of_nonneg (le_trans zero_le_one a9)
  have p18 := abs_of_nonneg (le_trans zero_le_one c18.1)
  have p19 := abs_of_nonneg (le_trans zero_le_one c19.1)
  have r19 := rel_mul m r18 r9 (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by rw [p19]; exact le_trans (by norm_num) c19.1)
    (by rw [p19]; exact c19.2.trans (by norm_num))
  have e : (val X - 1) * (val X - 2) * (val X - 3) * (val X - 4) * (val X - 5) *
        (val X - 6) * (val X - 7) * (val X - 8) * (val X - 9) =
      (val X - 1) * (val X - 2) * ((val X - 3) * (val X - 4)) *
        ((val X - 5) * (val X - 6) * ((val X - 7) * (val X - 8))) * (val X - 9) := by ring
  rw [e]
  refine ⟨⟨r19.fin, r19.err.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩,
    c19.1, c19.2.trans (by norm_num)⟩

/-- `1/w` of a `w` within `2^-25.9` of `W`. -/
private theorem quot_spec (m : Mode) {y p : Binary64} {G P : ℝ}
    (hy : Rel y G (1 / 2 ^ 26 + 1 / 2 ^ 45)) (hp : Rel p P (1 / 2 ^ 42)) (hG : 1 / 2 ^ 300 ≤ |G|)
    (hG' : |G| ≤ 2 ^ 128) (hP : 1 ≤ P) (hP' : P ≤ 2 ^ 50) :
    Fin64 (div64M m (f64w wOne) (mul64M m y p)) ∧
      |val (div64M m (f64w wOne) (mul64M m y p)) - (G * P)⁻¹| ≤ 1 / 2 ^ 25 * |(G * P)⁻¹| := by
  have pP : |P| = P := abs_of_nonneg (le_trans zero_le_one hP)
  have G0 := abs_nonneg G
  have lo : 1 / 2 ^ 300 ≤ |G * P| := by
    rw [abs_mul, pP]
    exact hG.trans (le_mul_of_one_le_right G0 hP)
  have hi : |G * P| ≤ 2 ^ 178 := by
    rw [abs_mul, pP]
    exact (mul_le_mul hG' hP' (le_trans zero_le_one hP) (by positivity)).trans (by norm_num)
  set W := G * P with hW
  have r := rel_mul m hy hp (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by rw [← hW]; exact le_trans (by norm_num) lo)
    (by rw [← hW]; exact hi.trans (by norm_num))
  rw [← hW] at r
  set w := mul64M m y p
  have e : |val w - W| ≤ (1 / 2 ^ 26 + 1 / 2 ^ 41) * |W| :=
    r.err.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have r' : Rel w W (1 / 2 ^ 26 + 1 / 2 ^ 41) := ⟨r.fin, e⟩
  obtain ⟨b1, b2⟩ := rel_bounds r' (by norm_num)
  have Wp : 0 < |W| := lt_of_lt_of_le (by positivity) lo
  have wp : 0 < |val w| := lt_of_lt_of_le (by positivity) b1
  have w0 : val w ≠ 0 := abs_pos.1 wp
  have W0 : W ≠ 0 := abs_pos.1 Wp
  obtain ⟨o1, o2⟩ := Mathri.F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at o2
  -- `|1/w - 1/W| ≤ (2^-26 + 2^-42) |1/W|`
  have inv1 : |(val w)⁻¹ - W⁻¹| ≤ (1 / 2 ^ 26 + 1 / 2 ^ 40) * |W⁻¹| := by
    have e1 : (val w)⁻¹ - W⁻¹ = (W - val w) / val w * W⁻¹ := by field_simp
    rw [e1, abs_mul, abs_div, abs_sub_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_iff₀ wp]
    have h1 := abs_sub_abs_le_abs_sub W (val w)
    rw [abs_sub_comm] at h1
    have h2 : (1 - (1 / 2 ^ 26 + 1 / 2 ^ 41)) * |W| ≤ |val w| := by linarith only [h1, e]
    refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have Wi : |W⁻¹| ≤ 2 ^ 300 := by
    rw [abs_inv]; exact (inv_le_comm₀ Wp (by positivity)).2 (by rwa [one_div] at lo)
  have Wl : 1 / 2 ^ 178 ≤ |W⁻¹| := by
    rw [abs_inv, one_div]; exact inv_anti₀ Wp hi
  have qb : |(val w)⁻¹| ≤ 2 * |W⁻¹| := by
    have h1 := abs_sub_abs_le_abs_sub (val w)⁻¹ W⁻¹
    have h2 := inv1.trans (mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 26 + 1 / 2 ^ 40 ≤ 1 by norm_num) (abs_nonneg _))
    linarith only [h1, h2]
  have qe : val (f64w wOne) / val w = (val w)⁻¹ := by rw [o2, one_div]
  obtain ⟨f, v⟩ := divM_err m o1 r.fin w0 (by
    rw [qe]; exact qb.trans ((mul_le_mul_of_nonneg_left Wi (by norm_num)).trans
      (le_trans (by norm_num) big)))
  change Fin64 (div64M m (f64w wOne) w) at f
  change |val (div64M m (f64w wOne) w) - val (f64w wOne) / val w| ≤ _ at v
  rw [qe] at v
  have ql : 1 / 2 ^ 700 ≤ |(val w)⁻¹| := by
    have h1 := abs_sub_abs_le_abs_sub W⁻¹ (val w)⁻¹
    rw [abs_sub_comm] at h1
    have h2 := inv1.trans (mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 26 + 1 / 2 ^ 40 ≤ 1 / 2 by norm_num) (abs_nonneg _))
    have h3 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 * (1 / 2 ^ 178) := by norm_num
    linarith only [h1, h2, h3, Wl]
  have v' := (rel_step v ql).trans (mul_le_mul_of_nonneg_left qb (by positivity))
  refine ⟨f, ?_⟩
  have g := abs_sub_le (val (div64M m (f64w wOne) w)) (val w)⁻¹ W⁻¹
  have h4 := abs_nonneg W⁻¹
  linarith only [g, v', inv1, h4]

/-! ## The last step -/

private theorem wMax_spec : Fin64 (f64w wMax) ∧ val (f64w wMax) = 2 ^ 128 - 2 ^ 104 := by
  obtain ⟨f, v⟩ := Mathri.F64.of_decodes (w := wMax) (q := 2 ^ 128 - 2 ^ 104) (by decide +kernel)
  exact ⟨f, v.trans (by push_cast; ring)⟩

private theorem wMMax_spec : Fin64 (f64w wMMax) ∧ val (f64w wMMax) = -(2 ^ 128 - 2 ^ 104) := by
  obtain ⟨f, v⟩ := Mathri.F64.of_decodes (w := wMMax) (q := -(2 ^ 128 - 2 ^ 104))
    (by decide +kernel)
  exact ⟨f, v.trans (by push_cast; ring)⟩

/-- `±∞` where the quotient passes the largest finite binary32 and `F` has its sign and is within
an ulp of it. -/
private theorem over {F : ℝ} (h : 2 ^ 128 - 2 ^ 104 < |F| + F32.ulp F) (z : Binary32)
    (hz : z = Pow.infOf32 F) : Pow.Close32 z F 0 := by
  refine Or.inr ⟨hz, ?_⟩
  rw [Pow.max32_def, zpow_zero, one_mul]; exact h

private theorem last_spec {q : Binary64} {F : ℝ} (hq : Fin64 q) (h : |val q - F| ≤ 1 / 2 ^ 25 * |F|) :
    Pow.Close32 (lastM q) F 0 := by
  obtain ⟨M1, M2⟩ := wMax_spec
  obtain ⟨N1, N2⟩ := wMMax_spec
  have F0 := abs_nonneg F
  have hu : 1 / 2 ^ 24 * |F| ≤ F32.ulp F := by
    obtain ⟨c, -, e, h', -⟩ := F32.ulp_spec F
    rw [e]
    rw [zpow_add₀ (by norm_num)] at h'
    norm_num at h' ⊢; linarith only [h']
  obtain ⟨a, b⟩ := abs_le.1 h
  have lim : ∀ s : ℝ, s = val q → 2 ^ 128 - 2 ^ 104 < |s| → 2 ^ 128 - 2 ^ 104 < |F| + F32.ulp F := by
    intro s hs hb
    have h1 := abs_sub_abs_le_abs_sub (val q) F
    rw [← hs] at h1 h
    have h2 : |s| ≤ |F| + F32.ulp F := by
      have : 1 / 2 ^ 25 * |F| ≤ 1 / 2 ^ 24 * |F| :=
        mul_le_mul_of_nonneg_right (by norm_num) F0
      linarith only [h1, h, this, hu]
    linarith only [h2, hb]
  have pos : (0 : ℝ) < 2 ^ 128 - 2 ^ 104 := by norm_num
  unfold lastM
  by_cases c1 : f64w wMax < q
  · rw [decide_eq_true c1, ite_eq_left rfl]
    rw [lt_iff M1 hq, M2] at c1
    have q0 : 0 < val q := lt_trans pos c1
    have F1 : 0 ≤ F := by
      by_contra hc
      push Not at hc
      rw [abs_of_neg hc] at b
      have : val q < 0 := by
        have : (1 : ℝ) / 2 ^ 25 * -F ≤ 1 / 2 * -F :=
          mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hc])
        linarith only [b, this, hc]
      linarith only [this, q0]
    refine over (lim _ rfl (by rwa [abs_of_pos q0])) _ ?_
    unfold Pow.infOf32; rw [ite_eq_right (not_lt.2 F1)]
  rw [decide_eq_false c1, ite_eq_right (by simp)]
  by_cases c2 : q < f64w wMMax
  · rw [decide_eq_true c2, ite_eq_left rfl]
    rw [lt_iff hq N1, N2] at c2
    have q0 : val q < 0 := lt_trans c2 (by linarith only [pos])
    have F1 : F < 0 := by
      by_contra hc
      push Not at hc
      rw [abs_of_nonneg hc] at a
      have : 0 ≤ val q := by
        have : (1 : ℝ) / 2 ^ 25 * F ≤ 1 * F := mul_le_mul_of_nonneg_right (by norm_num) hc
        linarith only [a, this]
      linarith only [this, q0]
    refine over (lim _ rfl (by rw [abs_of_neg q0]; linarith only [c2])) _ ?_
    unfold Pow.infOf32; rw [ite_eq_left F1]
  rw [decide_eq_false c2, ite_eq_right (by simp)]
  rw [lt_iff M1 hq, M2, not_lt] at c1
  rw [lt_iff hq N1, N2, not_lt] at c2
  have qb : |val q| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]
    refine (abs_le.2 ⟨c2, c1⟩).trans (le_of_eq (by norm_num))
  obtain ⟨f, hw⟩ := F32.rndWF_spec hq qb
  refine Or.inl ⟨f, ?_⟩
  rw [zpow_zero, one_mul]
  refine F32.faithful_of_le hw (le_trans ?_ (F32.half_ulp_rel F))
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
  exact h

/-- `x - 9` is exact from `35` to `44`. -/
theorem sub9 (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 35 ≤ F32.val x)
    (hhi : F32.val x < 44) : F32.Fin32 (sub9M m x) ∧ F32.val (sub9M m x) = F32.val x - 9 := by
  obtain ⟨fh, vh⟩ := F32.of_decodes (w := 0x41100000) (q := 9) (by decide +kernel)
  push_cast at vh
  obtain ⟨n, e, hv, hn, -⟩ := F32.onGrid_val hx
  have he' : -18 ≤ e := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-19 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(n : ℝ)| ≤ 2 ^ 24 := by exact_mod_cast hn.le
    have h3 : |F32.val x| ≤ 2 ^ 24 * 2 ^ (-19 : ℤ) := by
      rw [hv, abs_mul, abs_of_pos (F32.two_zpow_pos e)]
      exact mul_le_mul h2 h1 (F32.two_zpow_pos e).le (by positivity)
    rw [abs_of_nonneg (le_trans (by norm_num) hlo)] at h3
    norm_num at h3
    linarith only [h3, hlo]
  have hg : F32.OnGrid (F32.val x - 9) := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, e = (d : ℤ) - 18 := ⟨(e + 18).toNat, by omega⟩
    set k : ℤ := n * 2 ^ d - 9 * 2 ^ 18 with hk
    have ek : F32.val x - 9 = (k : ℝ) * 2 ^ (-18 : ℤ) := by
      rw [hv, hd, zpow_sub₀ (by norm_num), zpow_natCast, hk]; push_cast; ring
    have kb : |(k : ℝ)| < 2 ^ 24 := by
      have e2 : (k : ℝ) = (F32.val x - 9) * 2 ^ 18 := by
        rw [ek, mul_assoc]; norm_num
      rw [e2, abs_of_nonneg (mul_nonneg (by linarith only [hlo]) (by positivity))]
      have := mul_lt_mul_of_pos_right (show F32.val x - 9 < 35 by linarith only [hhi])
        (show (0 : ℝ) < 2 ^ 18 by positivity)
      exact this.trans_le (by norm_num)
    rw [ek]
    exact F32.onGrid_of_int k (-18) (by exact_mod_cast kb) (by norm_num)
  have hr : |F32.val x - F32.val (ExecFloat.Binary.ofNatBits 0x41100000)| ≤
      (Model.posMaxFinite F32.fmt).toReal := by
    rw [vh, F32.posMax_eq, abs_of_nonneg (by linarith only [hlo])]
    have : (35 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [this, hhi]
  have key : F32.Fin32 (sub9M m x) ∧ F32.val (sub9M m x) =
      Model.roundAt F32.fmt (F32.val x - F32.val (ExecFloat.Binary.ofNatBits 0x41100000)) m := by
    unfold sub9M F32.Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_sub]
    exact Model.sub_finite_roundAt F32.fmt_ieee hx fh hr
  refine ⟨key.1, ?_⟩
  rw [key.2, vh, Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m]

/-! ## The finite inputs past the specials -/

private theorem rel_one : Rel (f64w wOne) 1 (1 / 2 ^ 42) := by
  obtain ⟨o1, o2⟩ := Mathri.F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at o2
  exact ⟨o1, by rw [o2, sub_self, abs_zero]; positivity⟩

/-- The kernel on a `t` of its path. -/
private theorem ker_rel (m : Mode) {t : Binary32} (ht : F32.Fin32 t)
    (hreg : ∀ n : ℕ, F32.val t ≠ -(n : ℝ))
    (hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t)) = true)
    (h64 : -64 ≤ F32.val t) :
    Rel (coreM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t))) (Real.Gamma (F32.val t))
      (1 / 2 ^ 26 + 1 / 2 ^ 45) ∧ 1 / 2 ^ 300 ≤ |Real.Gamma (F32.val t)| ∧
      |Real.Gamma (F32.val t)| ≤ 2 ^ 128 := by
  have h := Mathri.Tgamma.F32.P0.Gen.ok
  have hep : (Mathri.Tgamma.F32.P0.Data.ep : ℝ) ≤ 1 / 2 ^ 27 := by
    have h0 := (Rat.cast_le (K := ℝ)).2 h.small; push_cast at h0; exact h0
  obtain ⟨-, yf, ye, ydom⟩ := ker_spec_gen m words h.poly (by linarith only [hep]) h.tiny h.ends ht
    hreg hk
  have hb : kerBe Mathri.Tgamma.F32.P0.Data.ep (F32.val t) ≤ 1 / 2 ^ 26 + 1 / 2 ^ 45 := by
    unfold kerBe kerB
    split_ifs <;> linarith only [hep]
  exact ⟨⟨yf, ye.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))⟩, gamma_lb h64 hreg,
    ydom.trans (by norm_num)⟩

/-- Below `44`, a finite non-pole from `2^-40` on. -/
private theorem core_close (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (ha : wPow2 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h44 : ExecFloat.Binary.toNatBits x < 2 ^ 31 → ExecFloat.Binary.toNatBits x < w44) :
    Pow.Close32 (lastM (quotM m x)) (rgammaR (F32.val x)) 0 := by
  have hw := F32.bits32_lt x
  set n := ExecFloat.Binary.toNatBits x with hn
  have hs : (BitVec.ofNat 32 n).toNat = n := F32.word32_toNat x
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
  have hbig : bigW (BitVec.ofNat 32 n) = true ↔ n < 2 ^ 31 ∧ wXHI ≤ n := by
    unfold bigW
    rw [hs, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
      show (BitVec.ofNat 32 (wXHI - 1)).toNat = wXHI - 1 from rfl]
    unfold wXHI
    split_ifs with h
    · rw [decide_eq_true_eq]; omega
    · simp only [false_iff]; omega
  have hR : rgammaR (F32.val x) = (Real.Gamma (F32.val x))⁻¹ := rfl
  rw [hR]
  unfold quotM
  dsimp only
  rw [← hn]
  cases hb : bigW (BitVec.ofNat 32 n)
  · have hnb : ¬ (n < 2 ^ 31 ∧ wXHI ≤ n) := fun h => by
      rw [hbig.2 h] at hb; exact Bool.noConfusion hb
    simp only [Bool.false_eq_true, ite_false]
    rw [← hn]
    by_cases hneg : 2 ^ 31 ≤ n ∧ wNeg < n % 2 ^ 31
    · -- below `-42.5`: `±2^-160`
      have hK : ¬ KerW (BitVec.ofNat 32 n).toNat (BitVec.ofNat 32 n &&& 0x7fffffff#32).toNat := by
        intro hK
        have ha' := F32.word_abs_toNat _ hw
        rw [ha', hs] at hK
        exact hK.2.1 hneg
      rw [core_other m words _ hK, other_negTiny m _ (by rw [hs]; exact hneg.1) (by
        have ha' := F32.word_abs_toNat _ hw
        rw [ha']; exact hneg.2)]
      have c := negTiny_cell hx hreg hneg.1 hneg.2
      set y := negTinyM (BitVec.ofNat 32 n &&& 0x7fffffff#32)
      set G := Real.Gamma (F32.val x)
      have G0 : G ≠ 0 := _root_.Real.Gamma_ne_zero hreg
      have g1 : F32.g25 1 = 2 ^ (-150 : ℤ) := by unfold F32.g25; norm_num
      have yv : |val y| = 1 / 2 ^ 160 := by
        obtain ⟨-, t2⟩ := Mathri.F64.of_decodes (w := wTiny) (q := 1 / 2 ^ 160)
          (by decide +kernel)
        obtain ⟨-, t4⟩ := Mathri.F64.of_decodes (w := wMTiny) (q := -(1 / 2 ^ 160))
          (by decide +kernel)
        show |val (negTinyM _)| = _
        unfold negTinyM
        split_ifs
        · rw [t2]; push_cast; rw [abs_of_pos (by positivity)]
        · rw [t4]; push_cast; rw [abs_neg, abs_of_pos (by positivity)]
      obtain ⟨o1, o2⟩ := Mathri.F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
      rw [Rat.cast_one] at o2
      have m1 : Rel (mul64M m y (f64w wOne)) (val y) 0 := by
        obtain ⟨f, v⟩ := mulM_spec m c.fin o1 (by
          rw [o2, mul_one, yv]; exact le_trans (by norm_num) big)
        refine ⟨f, ?_⟩
        rw [show val (mul64M m y (f64w wOne)) = Model.roundAt fmt (val y * val (f64w wOne)) m from v,
          o2, mul_one, roundAtM_of_onGrid m (onGrid_val c.fin), sub_self, abs_zero, zero_mul]
      have wv : val (mul64M m y (f64w wOne)) = val y := by
        have := m1.err; rw [zero_mul] at this
        exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
      have w0 : val (mul64M m y (f64w wOne)) ≠ 0 := by rw [wv]; exact c.ne
      have qa : |val (f64w wOne) / val (mul64M m y (f64w wOne))| = 2 ^ 160 := by
        rw [wv, o2, abs_div, abs_one, yv, one_div_one_div]
      obtain ⟨f, v⟩ := divM_err m o1 m1.fin w0 (by rw [qa]; exact le_trans (by norm_num) big)
      change Fin64 (div64M m (f64w wOne) (mul64M m y (f64w wOne))) at f
      change |val (div64M m (f64w wOne) (mul64M m y (f64w wOne))) -
        val (f64w wOne) / val (mul64M m y (f64w wOne))| ≤ _ at v
      set q := div64M m (f64w wOne) (mul64M m y (f64w wOne))
      have v' := rel_step v (by rw [qa]; norm_num)
      rw [qa, wv, o2] at v'
      -- the signs
      have Gs : |G| < 2 ^ (-150 : ℤ) := g1 ▸ c.v2
      have Gp : 0 < |G| := abs_pos.2 G0
      have Fb : 2 ^ 150 ≤ |G⁻¹| := by
        rw [abs_inv, le_inv_comm₀ (by positivity) Gp]
        exact Gs.le.trans (le_of_eq (by norm_num))
      have Fo : (2 : ℝ) ^ 128 - 2 ^ 104 < |G⁻¹| + F32.ulp G⁻¹ := by
        have h1 : 0 ≤ F32.ulp G⁻¹ := le_trans (by positivity) (F32.ulp_ge _)
        have h2 : (2 : ℝ) ^ 128 - 2 ^ 104 < 2 ^ 150 := by norm_num
        linarith only [h1, h2, Fb]
      have big160 : (2 : ℝ) ^ 128 - 2 ^ 104 < 2 ^ 160 - 1 / 2 ^ 51 * 2 ^ 160 := by norm_num
      obtain ⟨M1, M2⟩ := wMax_spec
      obtain ⟨N1, N2⟩ := wMMax_spec
      unfold lastM
      rcases lt_or_gt_of_ne c.ne with hy | hy
      · have hG : G < 0 := c.sgn.1 hy
        have yv' : val y = -(1 / 2 ^ 160) := by
          rw [abs_of_neg hy] at yv; linarith only [yv]
        have e : (1 : ℝ) / val y = -2 ^ 160 := by rw [yv']; norm_num
        rw [e] at v'
        obtain ⟨p1, p2⟩ := abs_le.1 v'
        have qn : val q < -(2 ^ 128 - 2 ^ 104) := by linarith only [p2, big160]
        have c1 : ¬ f64w wMax < q := by
          rw [lt_iff M1 f, M2, not_lt]
          have : (0 : ℝ) ≤ 2 ^ 128 - 2 ^ 104 := by norm_num
          linarith only [qn, this]
        have c2 : q < f64w wMMax := by rw [lt_iff f N1, N2]; exact qn
        rw [decide_eq_false c1, ite_eq_right (by simp), decide_eq_true c2, ite_eq_left rfl]
        refine over Fo _ ?_
        unfold Pow.infOf32; rw [ite_eq_left (inv_lt_zero.2 hG)]
      · have hG : 0 < G := by
          rcases lt_or_gt_of_ne G0 with h | h
          · exact absurd (c.sgn.2 h) (not_lt.2 hy.le)
          · exact h
        have yv' : val y = 1 / 2 ^ 160 := by rwa [abs_of_pos hy] at yv
        have e : (1 : ℝ) / val y = 2 ^ 160 := by rw [yv', one_div_one_div]
        rw [e] at v'
        obtain ⟨p1, p2⟩ := abs_le.1 v'
        have c1 : f64w wMax < q := by rw [lt_iff M1 f, M2]; linarith only [p1, big160]
        rw [decide_eq_true c1, ite_eq_left rfl]
        refine over Fo _ ?_
        unfold Pow.infOf32; rw [ite_eq_right (not_lt.2 (inv_pos.2 hG).le)]
    · -- the kernel's path
      have hK : KerW (BitVec.ofNat 32 n).toNat (BitVec.ofNat 32 n &&& 0x7fffffff#32).toNat := by
        have ha' := F32.word_abs_toNat _ hw
        rw [ha', hs]
        refine ⟨fun h => hnb ⟨h.1, ?_⟩, hneg, fun h => absurd h.1 (not_lt.2 ha)⟩
        have h1 := h.1
        have h2 := h.2
        rwa [Nat.mod_eq_of_lt h1] at h2
      have h64 : -64 ≤ F32.val x := by
        by_cases h0 : n < 2 ^ 31
        · exact le_trans (by norm_num) (hs1 h0)
        · have hle : n % 2 ^ 31 ≤ wNeg := not_lt.1 fun h => hneg ⟨by omega, h⟩
          have h2 := (F32.word_cmp32 hx (c := wNeg + 1) (by unfold wNeg; norm_num)).1
            (by rw [← hn]; omega)
          have e : F32.wordAbs32 (wNeg + 1) ≤ 64 := by
            unfold F32.wordAbs32 wNeg; norm_num
          have := (abs_lt.1 (h2.trans_le e)).1
          linarith only [this]
      obtain ⟨y, Gl, Gh⟩ := ker_rel m hx hreg (by rw [← hn]; exact (onKer_iff _).2 hK) h64
      rw [← hn] at y
      obtain ⟨f, e⟩ := quot_spec m y rel_one Gl Gh le_rfl (one_le_pow₀ (by norm_num))
      rw [mul_one] at e
      exact last_spec f e
  · -- from `0x1.18522p5` to `44`
    obtain ⟨hp31, hxhi⟩ := hbig.1 hb
    simp only [ite_true]
    have h2 := h44 hp31
    have hv0 : 0 ≤ F32.val x := hs1 hp31
    have hlo : 35 ≤ F32.val x := by
      have h := cmp_ge hx (c := wXHI) (by unfold wXHI; norm_num) (by
        rw [← hn, Nat.mod_eq_of_lt hp31]; exact hxhi)
      rw [vXHI, abs_of_nonneg hv0] at h
      exact le_trans (by norm_num) h
    have hhi : F32.val x < 44 := by
      have h := (F32.word_cmp32 hx (c := w44) (by unfold w44; norm_num)).1 (by
        rw [← hn, Nat.mod_eq_of_lt hp31]; exact h2)
      have e : F32.wordAbs32 w44 = 44 := by unfold F32.wordAbs32 w44; norm_num
      rwa [e, abs_of_nonneg hv0] at h
    obtain ⟨tf, tv⟩ := sub9 m hx hlo hhi
    set t := sub9M m x with ht
    set nt := ExecFloat.Binary.toNatBits t with hnt
    have treg : ∀ k : ℕ, F32.val t ≠ -(k : ℝ) := fun k h => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [tv] at h; linarith only [h, hlo, this]
    have htw := F32.bits32_lt t
    obtain ⟨ts1, ts2, -, -⟩ := F32.val_word_sign t tf
    rw [← hnt] at ts2 htw
    have tp : nt < 2 ^ 31 := by
      by_contra hc
      have := ts2 (by omega)
      rw [tv] at this; linarith only [this, hlo]
    have tabs : |F32.val t| = F32.val x - 9 := by
      rw [tv, abs_of_nonneg (by linarith only [hlo])]
    have tlt : nt < wXHI := by
      by_contra hc
      have h := cmp_ge tf (c := wXHI) (by unfold wXHI; norm_num) (by
        rw [← hnt, Nat.mod_eq_of_lt tp]; omega)
      rw [vXHI, tabs] at h
      have : (574097 : ℝ) / 16384 ≥ 35 := by norm_num
      linarith only [h, hhi, this]
    have tge : wPow2 ≤ nt := by
      by_contra hc
      have h := (F32.word_cmp32 tf (c := wPow2) (by unfold wPow2; norm_num)).1 (by
        rw [← hnt, Nat.mod_eq_of_lt tp]; omega)
      have e : F32.wordAbs32 wPow2 ≤ 1 := by unfold F32.wordAbs32 wPow2; norm_num
      rw [tabs] at h
      linarith only [h, e, hlo]
    have hK : KerW (BitVec.ofNat 32 nt).toNat (BitVec.ofNat 32 nt &&& 0x7fffffff#32).toNat := by
      have ha' := F32.word_abs_toNat _ htw
      rw [ha', F32.word32_toNat t, ← hnt]
      refine ⟨fun h => ?_, fun h => absurd h.1 (by omega), fun h => ?_⟩
      · have := h.2; rw [Nat.mod_eq_of_lt tp] at this; omega
      · have := h.1; rw [Nat.mod_eq_of_lt tp] at this; omega
    obtain ⟨y, Gl, Gh⟩ := ker_rel m tf treg (by rw [← hnt]; exact (onKer_iff _).2 hK)
      (by rw [tv]; linarith only [hlo])
    rw [← hnt] at y
    obtain ⟨Xf, Xv⟩ := extM_spec m hx
    obtain ⟨pr, P1, P2⟩ := prod_spec m Xf (by rw [Xv]; exact hlo) (by rw [Xv]; exact hhi.le)
    rw [Xv] at pr P1 P2
    obtain ⟨f, e⟩ := quot_spec m y pr Gl Gh P1 P2
    have rec9 : Real.Gamma (F32.val t) * ((F32.val x - 1) * (F32.val x - 2) * (F32.val x - 3) *
        (F32.val x - 4) * (F32.val x - 5) * (F32.val x - 6) * (F32.val x - 7) * (F32.val x - 8) *
        (F32.val x - 9)) = Real.Gamma (F32.val x) := by
      have step : ∀ j : ℝ, j ≤ 9 → Real.Gamma (F32.val x - j + 1) =
          (F32.val x - j) * Real.Gamma (F32.val x - j) := fun j hj =>
        _root_.Real.Gamma_add_one (by
          have : 26 ≤ F32.val x - j := by linarith only [hj, hlo]
          intro h; rw [h] at this; exact absurd this (by norm_num))
      have s : ∀ a b : ℝ, b = a - 1 → a ≤ 9 → Real.Gamma (F32.val x - b) =
          (F32.val x - a) * Real.Gamma (F32.val x - a) := fun a b hab ha => by
        rw [show F32.val x - b = F32.val x - a + 1 by rw [hab]; ring]
        exact step a ha
      have s0 := s 1 0 (by norm_num) (by norm_num)
      rw [sub_zero] at s0
      rw [tv, s0, s 2 1 (by norm_num) (by norm_num), s 3 2 (by norm_num) (by norm_num),
        s 4 3 (by norm_num) (by norm_num), s 5 4 (by norm_num) (by norm_num),
        s 6 5 (by norm_num) (by norm_num), s 7 6 (by norm_num) (by norm_num),
        s 8 7 (by norm_num) (by norm_num), s 9 8 (by norm_num) (by norm_num)]
      ring
    rw [rec9] at e
    exact last_spec f e

/-- **`rgammaf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : RgammaSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  -- the negative integers are the negative words with the integer test
  have int : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
      (negInt (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true ↔
        ∃ n : ℕ, F32.val x = -(n : ℝ)) := by
    intro x hx h0
    have hw := F32.bits32_lt x
    have z := F32.zero32
    by_cases h : ∃ n : ℕ, F32.val x = -(n : ℝ)
    · obtain ⟨n, hn⟩ := h
      refine ⟨fun _ => ⟨n, hn⟩, fun _ => ?_⟩
      have n0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact absurd (by rw [hn, h]; simp) h0
        · exact h
      have p := endsF_pole hx n0 hn F32.zero32
      by_contra hc
      unfold Mathri.Tgamma.endsF at p
      have ha := F32.word_abs_toNat _ hw
      have fa := F32.fin_ax hx
      rw [F32.ax_toNat] at fa
      rw [ite_eq_left (by rw [ha]; exact fa), ite_eq_right (by
        intro h'
        have := congrArg BitVec.toNat h'
        rw [ha] at this
        exact h0 ((F32.val_word_sign x hx).2.2.2 this)), ite_eq_right hc] at p
      exact absurd p (by decide)
    · refine ⟨fun hc => ?_, fun h' => absurd h' h⟩
      have hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ) := fun n hn => h ⟨n, hn⟩
      have r := endsF_reg hx hreg F32.zero32
      unfold Mathri.Tgamma.endsF at r
      have ha := F32.word_abs_toNat _ hw
      have fa := F32.fin_ax hx
      rw [F32.ax_toNat] at fa
      rw [ite_eq_left (by rw [ha]; exact fa), ite_eq_right (by
        intro h'
        have := congrArg BitVec.toNat h'
        rw [ha] at this
        exact h0 ((F32.val_word_sign x hx).2.2.2 this)), ite_eq_left hc] at r
      exact absurd r (by decide)
  -- the value on a finite input
  have main : ∀ x : Binary32, F32.Fin32 x → ∀ F : ℝ, F = rgammaR (F32.val x) →
      Pow.Close32 (anyF m x) F 0 ∧
      (∀ n : ℕ, 0 < n → F32.val x = -(n : ℝ) → anyF m x = F32.zero32) := by
    intro x hx F hF
    have hw := F32.bits32_lt x
    set k := ExecFloat.Binary.toNatBits x with hk
    have hs : (BitVec.ofNat 32 k).toNat = k := F32.word32_toNat x
    have ha := F32.word_abs_toNat _ hw
    have fa := F32.fin_ax hx
    rw [F32.ax_toNat, ← hk] at fa
    obtain ⟨hs1, hs2, -, hs4⟩ := F32.val_word_sign x hx
    have v2 : anyF m x = if k % 2 ^ 31 < wPow2 then x
        else if (if 2 ^ 31 ≤ k then Mathri.Pow.yIntW (BitVec.ofNat 32 k &&& 0x7fffffff#32)
          else false) then ExecFloat.Binary.ofNatBits 0
        else if (if k < 2 ^ 31 then decide (w44 ≤ k) else false) then ExecFloat.Binary.ofNatBits 0
        else lastM (quotM m x) := by
      unfold anyF
      dsimp only
      rw [← hk, ha, hs, ite_eq_left (show k % 2 ^ 31 < (0x7f800000#32).toNat from fa),
        show (BitVec.ofNat 32 wPow2).toNat = wPow2 from rfl,
        show (0x80000000#32).toNat = 2 ^ 31 from rfl,
        show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
        show (BitVec.ofNat 32 (w44 - 1)).toNat = w44 - 1 from rfl]
      have e1 : (2 ^ 31 - 1 < k) = (2 ^ 31 ≤ k) := by
        apply propext; omega
      have e2 : (w44 - 1 < k) = (w44 ≤ k) := by
        apply propext; unfold w44; omega
      simp only [e1, e2]
    by_cases ht : k % 2 ^ 31 < wPow2
    · rw [v2, ite_eq_left ht]
      have small : |F32.val x| < 1 / 2 ^ 40 := by
        have h := (F32.word_cmp32 hx (c := wPow2) (by unfold wPow2; norm_num)).1 (by rw [← hk]; exact ht)
        have e : F32.wordAbs32 wPow2 = 1 / 2 ^ 40 := by unfold F32.wordAbs32 wPow2; norm_num
        rwa [e] at h
      refine ⟨Or.inl ⟨hx, ?_⟩, fun n n0 hn => ?_⟩
      · rw [zpow_zero, one_mul]
        have hu : 1 / 2 ^ 24 * |F| ≤ F32.ulp F := by
          obtain ⟨c, -, e, h', -⟩ := F32.ulp_spec F
          rw [e]
          rw [zpow_add₀ (by norm_num)] at h'
          norm_num at h' ⊢; linarith only [h']
        refine le_trans ?_ hu
        by_cases h0 : F32.val x = 0
        · have : F = 0 := by
            rw [hF, h0]
            have := rgammaR_pole 0
            rwa [Nat.cast_zero, neg_zero] at this
          rw [this, h0, sub_zero, abs_zero, mul_zero]
        -- `1/Γ(x) = x (1 + O(x))`
        set X := F32.val x with hX
        have hq : |X| ≤ 1 / 4 := small.le.trans (by norm_num)
        have G : |Real.Gamma X - 1 / X| ≤ 2 := by
          rcases lt_or_gt_of_ne h0 with h | h
          · rw [abs_of_neg h] at hq
            obtain ⟨g1, g2⟩ := Mathri.Real.gamma_small_neg h (by linarith only [hq])
            rw [div_neg, neg_neg] at g2
            rw [div_neg] at g1
            rw [abs_le]; constructor <;> linarith only [g1, g2]
          · rw [abs_of_pos h] at hq
            obtain ⟨g1, g2⟩ := Mathri.Real.gamma_small_pos h hq
            rw [abs_le]; constructor <;> linarith only [g1, g2]
        have G0 : Real.Gamma X ≠ 0 := by
          intro h
          rw [h, zero_sub, abs_neg, abs_div, abs_one, div_le_iff₀ (abs_pos.2 h0)] at G
          linarith only [G, small, show (1 : ℝ) / 2 ^ 40 < 1 / 2 by norm_num]
        have hFG : F = (Real.Gamma X)⁻¹ := hF
        have e : X - F = F * (X * (Real.Gamma X - 1 / X)) := by
          rw [hFG]; field_simp
        rw [e, abs_mul, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (mul_le_mul small.le G (abs_nonneg _) (by positivity)).trans (by norm_num)
      · exfalso
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
        rw [hn, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at small
        linarith only [small, h1, show (1 : ℝ) / 2 ^ 40 < 1 by norm_num]
    rw [v2, ite_eq_right ht]
    have h0 : F32.val x ≠ 0 := by
      intro h
      have hz := F32.word_zero hx h
      exact ht (by unfold wPow2; omega)
    have hint : (if 2 ^ 31 ≤ k then Mathri.Pow.yIntW (BitVec.ofNat 32 k &&& 0x7fffffff#32)
        else false) = negInt (BitVec.ofNat 32 k) := by
      unfold negInt
      rw [show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, hs]
      have e1 : (2 ^ 31 - 1 < k) = (2 ^ 31 ≤ k) := by
        apply propext; omega
      simp only [e1]
    rw [hint]
    have iff := int x hx h0
    rw [← hk] at iff
    by_cases hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)
    swap
    · push Not at hreg
      rw [iff.2 hreg, ite_eq_left rfl]
      obtain ⟨n, hn⟩ := hreg
      obtain ⟨f0, e0⟩ := F32.zero_of_magword (x := ExecFloat.Binary.ofNatBits 0) (by decide)
      refine ⟨Or.inl ⟨f0, ?_⟩, fun _ _ _ => rfl⟩
      rw [zpow_zero, one_mul, hF, hn, rgammaR_pole, e0, sub_zero, abs_zero]
      exact le_trans (by positivity) (F32.ulp_ge 0)
    have ni : negInt (BitVec.ofNat 32 k) = false := by
      cases h : negInt (BitVec.ofNat 32 k)
      · rfl
      · obtain ⟨n, hn⟩ := iff.1 h
        exact absurd hn (hreg n)
    rw [ni, ite_eq_right (by simp)]
    refine ⟨?_, fun n _ hn => absurd hn (hreg n)⟩
    by_cases h44 : k < 2 ^ 31 ∧ w44 ≤ k
    · rw [ite_eq_left (by rw [ite_eq_left h44.1, decide_eq_true_eq]; exact h44.2)]
      have hv : 44 ≤ F32.val x := by
        have h := cmp_ge hx (c := w44) (by unfold w44; norm_num) (by
          rw [← hk, Nat.mod_eq_of_lt h44.1]; exact h44.2)
        have e : F32.wordAbs32 w44 = 44 := by unfold F32.wordAbs32 w44; norm_num
        rwa [e, abs_of_nonneg (hs1 h44.1)] at h
      obtain ⟨f0, e0⟩ := F32.zero_of_magword (x := ExecFloat.Binary.ofNatBits 0) (by decide)
      refine Or.inl ⟨f0, ?_⟩
      rw [zpow_zero, one_mul, e0, zero_sub, abs_neg]
      have G : (2 : ℝ) ^ 149 ≤ Real.Gamma (F32.val x) := by
        have h1 : Real.Gamma 44 ≤ Real.Gamma (F32.val x) :=
          _root_.Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by norm_num))
            (Set.mem_Ici.2 (le_trans (by norm_num) hv)) hv
        have h2 : Real.Gamma 44 = (Nat.factorial 43 : ℝ) := by
          rw [show (44 : ℝ) = (43 : ℕ) + 1 by norm_num]
          exact _root_.Real.Gamma_nat_eq_factorial 43
        refine le_trans ?_ (h2 ▸ h1)
        have : 2 ^ 149 ≤ Nat.factorial 43 := by decide
        exact_mod_cast this
      have Fs : |F| ≤ 2 ^ (-149 : ℤ) := by
        have Gp : 0 < Real.Gamma (F32.val x) := lt_of_lt_of_le (by positivity) G
        rw [hF, rgammaR, abs_inv, abs_of_pos Gp]
        exact (inv_anti₀ (by positivity) G).trans (le_of_eq (by norm_num))
      refine Fs.trans ?_
      obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec F
      rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
    rw [ite_eq_right (by
      split_ifs with h
      · rw [decide_eq_true_eq]; exact fun h' => h44 ⟨h, h'⟩
      · simp)]
    rw [hF]
    have c := core_close m hx hreg (by rw [← hk]; exact not_lt.1 ht) (by
      rw [← hk]; intro h; exact not_le.1 fun h' => h44 ⟨h, h'⟩)
    exact c
  refine ⟨fun x hx => (main x hx _ rfl).1, ?_, ?_, ?_, ?_,
    fun x hx n n0 hn => (main x hx _ rfl).2 n n0 hn, fun x hx => ?_⟩
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.zero32) = 0#32 := by decide +kernel
    unfold anyF; dsimp only; rw [e]; rfl
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits nzero32) = 0x80000000#32 := by
      decide +kernel
    unfold anyF; dsimp only; rw [e]; rfl
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.inf32) = 0x7f800000#32 := by
      decide +kernel
    unfold anyF; dsimp only; rw [e]; rfl
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.ninf32) = 0xff800000#32 := by
      decide +kernel
    unfold anyF; dsimp only; rw [e, ite_eq_right (by decide), ite_eq_right (by decide)]; decide
  · have h := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    have hw := F32.bits32_lt x
    have ha := F32.word_abs_toNat _ hw
    unfold anyF
    dsimp only
    rw [ha, ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (by
        intro h'; have := congrArg BitVec.toNat h'
        rw [F32.word32_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
    decide

/-! ## The registrations -/

def certified : CertifiedRgamma32 where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Rgamma.F32.P0.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := rgammaf
  onRun f a := match a with
    | .cr => False
    | .p n => RgammaSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofRgammaf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Rgamma.F32.P0.Any.anyFn_spec"

theorem rgammaf_alt_any (p : CertifiedRgamma32) (hp : (0 : ℤ) = p.p) (m : Mode) :
    RgammaSpec32 (p.fn.runAlt anyFn m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact anyFn_spec m

/-- The program of both ladders. -/
def altP0 : AltMode32 where
  F := rgammaf
  onRun := alt.onRun
  promise_iff := alt.promise_iff
  impl := ofRgammaf Rgamma.F32.P0.Gen.certified
  alt := alt
  anyMode := rgammaf_alt_any Rgamma.F32.P0.Gen.certified rfl
  theorem_ := "Mathri.Special.Rgamma.F32.P0.Any.rgammaf_alt_any"

end Mathri.Special.Rgamma.F32.P0.Any
