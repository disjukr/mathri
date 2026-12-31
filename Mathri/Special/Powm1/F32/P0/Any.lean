/-
`mathri_powm1f_p0_any` (`anyFn`): `powm1f` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_powm1f_p0` runs outside round-to-nearest, in binary64 in the caller's
mode and rounded to nearest on its words. With `T = y·log|x|` (the logarithm of every mode),
clamped to `[-200, 200]`, `M ≈ e^T - 1` is `T + T²/2` for `T² < 2^-40` and `E - 1` otherwise, `E`
from `exp`'s table and polynomial of every mode (`Mathri.Exp.expE`); off the domain of `pow`, its
special value less 1.
-/
module

public import Mathri.Special.Powm1.Promise
public import Mathri.Special.Powm1.F32.P0.Gen
public import Mathri.Registry.Base
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data
public import Mathri.Special.F32.LogNear
public import Mathri.Special.F32.AnyRel
public import Mathri.F32.RndW
import Mathri.IR.LinMode
import Mathri.Special.Powm1.F32.P0.Spec
import Mathri.Special.Powm1.F32.P0.AnyReal
import Mathri.Special.Powm1.Real
import Mathri.Pow.F32.Shell
import Mathri.Special.F32.Via64
import Mathri.Special.F32.RoundClose
import Mathri.Special.F64.UlpRel
import Mathri.F32.EFT
import Mathri.F32.Ops
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Powm1.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.F32 Mathri.F32.Pair Mathri.Special Mathri.Special.AnyRel
open FloatLib.Floats Mathri.Pow Mathri.Special.Powm1 Mathri.Special.Powm1.F32
open Mathri.F64 (extF rndF d64 Fin64 val)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

/-- `log`, the FMA-free program of every mode. -/
def logF : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "powm1f_log_any"

/-- The words of `2^-40`, `200`, `-200`, `1/2`, `1`, `-2` and `±max32` in binary64. -/
def wSm : Nat := 0x3d70000000000000
def w200 : Nat := 0x4069000000000000
def wm200 : Nat := 0xc069000000000000
def wHalf : Nat := 0x3fe0000000000000
def wMax : Nat := 0x47efffffe0000000
def wmMax : Nat := 0xc7efffffe0000000

/-- `M ≈ (a^y - 1)` on `[y, a]`. -/
def kerIR : Exp [.f32, .f32] .f64 :=
  .note (.rem "e^T - 1 for T = y*log(a), clamped to [-200, 200], in binary64 in the current mode.") <|
  .let_ "T" (.mul64 (.ext (v# 0)) (call1 "powm1f_log_any" logF (.ext (v# 1))))
  -- c: [c, T, y, a]
  (.let_ "c" (.ite (.lt64 (.f64 w200) (v# 0)) (.f64 w200) (v# 0))
  (.let_ "cp" (.ite (.lt64 (v# 0) (.f64 wm200)) (.f64 wm200) (v# 0))
  -- c2: [c2, cp, c, T, y, a]
  (.let_ "c2" (.mul64 (v# 0) (v# 0))
  (.ite (.lt64 (v# 0) (.f64 wSm))
    (.add64 (v# 1) (.mul64 (v# 0) (.f64 wHalf)))
    (.let_ "E" (.let_ "" (v# 1) (Exp.expEIR T512))
      (.sub64 (v# 0) (.f64 F64.wOne64)))))))

/-- The rounding to binary32, `±∞` beyond its range, of the binary64 at variable 0. -/
def outIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .ite (.lt64 (.f64 wMax) (v# 0)) (.ofBits (.word 0x7f800000#32))
    (.ite (.lt64 (v# 0) (.f64 wmMax)) (.ofBits (.word 0xff800000#32)) (F32.rndWIR (v# 0)))

/-- Off the domain, on `[y, x]`: `pow`'s special value, less 1. -/
def coldIR : Exp [.f32, .f32] .f32 :=
  .note (.rem "Off the domain of pow: its special value, less 1 (+0 for 1 - 1 in every mode).") <|
  .let_ "g" (.call (ps := [.f32, .f32]) "powm1f_pow" .cold (powfIR fun _ _ => .word 0#32)
    (.tcons (v# 1) (.tcons (v# 0) .tnil)))
  -- the values are 1, NaN, +-0 and +-inf: only 1 and +-0 change
  (.ite (.eq (.bits (v# 0)) (.word 0x3f800000#32)) (.ofBits (.word 0#32))
    (.ite (.eq (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0#32))
      (.ofBits (.word 0xbf800000#32)) (v# 0)))

def coldC {Γ : List Ty} (x y : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32, .f32]) "powm1f_cold_any" .cold coldIR (.tcons x (.tcons y .tnil))

def kerC {Γ : List Ty} (a y : Exp Γ .f32) : Exp Γ .f64 :=
  .call (ps := [.f32, .f32]) "powm1f_ker_any" .hot kerIR (.tcons a (.tcons y .tnil))

/-- A negative `x`, on `[y, x]`. -/
def negIR : Exp [.f32, .f32] .f32 :=
  .note (.rem "x < 0: |x|^y - 1 for an even integer y, -|x|^y - 1 for an odd one") <|
  .let_ "ay" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (yNotIntIR (v# 0)) (coldC (v# 2) (v# 1))
  (.let_ "E" (kerC (.neg (v# 2)) (v# 1))
  (.let_ "r" (.ite (yOddIR (v# 1)) (.sub64 (.f64 Powm1.F32.wm2) (v# 0)) (v# 0)) outIR)))

/-- The program, `[y, x]`. -/
def anyIR : Exp [.f32, .f32] .f32 :=
  .note (.rem "x^y - 1 = expm1(y log|x|) in binary64 in the current mode, rounded once") <|
  .let_ "ay" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.ult (.isub (.bits (v# 2)) (.word 1#32)) (.word 0x7f7fffff#32))
      (.let_ "r" (kerC (v# 2) (v# 1)) outIR)
      (.ite (.ult (.isub (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32))
        (.call (ps := [.f32, .f32]) "powm1f_neg_any" .dontCare negIR
          (.tcons (v# 2) (.tcons (v# 1) .tnil)))
        (coldC (v# 2) (v# 1))))
    (coldC (v# 2) (v# 1)))

def anyFn : Fn2 := ⟨"mathri_powm1f_p0_any", anyIR⟩

/-! ## The model -/

/-- `c` of `T`. -/
def clampM (T : Binary64) : Binary64 :=
  let c := if decide (d64 w200 < T) then d64 w200 else T
  if decide (c < d64 wm200) then d64 wm200 else c

/-- `M ≈ e^c - 1`. -/
noncomputable def emM (m : IR.Mode) (c : Binary64) : Binary64 :=
  if decide (mul64M m c c < d64 wSm) then add64M m c (mul64M m (mul64M m c c) (d64 wHalf))
  else sub64M m (Exp.expE T512 m c) (d64 F64.wOne64)

noncomputable def kerM (m : IR.Mode) (a y : Binary32) : Binary64 :=
  emM m (clampM (mul64M m (extM m y) (logF.runM m (extM m a))))

noncomputable def outM (v : Binary64) : Binary32 :=
  if decide (d64 wMax < v) then ExecFloat.Binary.ofNatBits 0x7f800000
  else if decide (v < d64 wmMax) then ExecFloat.Binary.ofNatBits 0xff800000
  else F32.rndWF v

noncomputable def coldM (x y : Binary32) : Binary32 :=
  if wordOf (powfG noMag x y) = 0x3f800000#32 then ExecFloat.Binary.ofNatBits 0
  else if wordOf (powfG noMag x y) &&& 0x7fffffff#32 = 0#32 then
    ExecFloat.Binary.ofNatBits 0xbf800000
  else powfG noMag x y

noncomputable def negM (m : IR.Mode) (x y : Binary32) : Binary32 :=
  if yNotIntW (wAbs y) then coldM x y
  else
    let M := kerM m (-x) y
    outM (if yOddW (wAbs y) then sub64M m (d64 Powm1.F32.wm2) M else M)

noncomputable def anyF (m : IR.Mode) (x y : Binary32) : Binary32 :=
  if decide ((wAbs y - 1#32).toNat < (0x7f7fffff#32).toNat) then
    if decide ((wd x - 1#32).toNat < (0x7f7fffff#32).toNat) then outM (kerM m x y)
    else if decide ((wAbs x - 1#32).toNat < (0x7f7fffff#32).toNat) then negM m x y
    else coldM x y
  else coldM x y

private theorem kerIR_evalM (m : IR.Mode) (a y : Binary32) :
    kerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons a .nil)) = kerM m a y := by
  simp only [kerIR, kerM, emM, clampM, Exp.evalM, Env.get, call1_evalM,
    Exp.expEIR_evalM, decide_eq_true_eq, d64]
  rfl

private theorem outIR_evalM (m : IR.Mode) {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (outIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = outM v := by
  simp only [outIR, outM, Exp.evalM, Env.get, F32.rndWIR_evalM, decide_eq_true_eq, d64]
  rfl

private theorem coldIR_evalM (m : IR.Mode) (x y : Binary32) :
    coldIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      coldM x y := by
  have e : (powfIR fun _ _ => .word 0#32).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil)) = powfG noMag x y := by
    rw [Exp.evalM_of_noRnd m _ _ (by decide +kernel)]
    exact powfIR_eval (mag := fun _ _ => .word 0#32) (magF := noMag) (fun _ _ _ => rfl) x y
  simp only [coldIR, coldM, Exp.evalM, Env.get, Env.pushT, List.reverseAux, e, decide_eq_true_eq]
  rfl

private theorem negIR_evalM (m : IR.Mode) (x y : Binary32) :
    negIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = negM m x y := by
  have hc := coldIR_evalM m x y
  have hk := kerIR_evalM m (-x) y
  unfold negIR negM coldC kerC
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, outIR_evalM]
  rw [hc, hk]
  rfl

theorem anyFn_runM (m : IR.Mode) (x y : Binary32) : anyFn.runM m x y = anyF m x y := by
  have hc := coldIR_evalM m x y
  have hk := kerIR_evalM m x y
  have hn := negIR_evalM m x y
  unfold anyFn Fn2.runM anyIR anyF coldC kerC
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, outIR_evalM]
  rw [hc, hk, hn]
  rfl

/-! ## Off the domain -/

/-- The values of `pow`'s shell around `noMag`. -/
private abbrev W : List ℕ := [0x3f800000, 0x7fc00000, 0, 0x80000000, 0x7f800000, 0xff800000]

private def P (g : Binary32) : Prop := ∃ w ∈ W, g = ExecFloat.Binary.ofNatBits w

private theorem powfG_range (x y : Binary32) : P (powfG noMag x y) := by
  have o : ∀ w : BitVec 32, w.toNat ∈ W → P (ofW32 w) := fun w h => ⟨w.toNat, h, rfl⟩
  have z : (F32.wordOf x &&& 0x7fffffff#32).toNat < (1#32).toNat →
      x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := fun h => by
    rw [F32.ax_toNat, show (1#32).toNat = 1 from rfl] at h
    have := F32.bits32_lt x
    have e := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
    have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
    rcases this with a | a <;> rw [a] at e
    exacts [Or.inl e, Or.inr e]
  have sg : ∀ u : BitVec 32, (u &&& 0x80000000#32) ||| 0x7f800000#32 = 0x7f800000#32 ∨
      (u &&& 0x80000000#32) ||| 0x7f800000#32 = 0xff800000#32 := fun u => by
    rw [show (0x80000000#32) = BitVec.twoPow 32 31 by decide, BitVec.and_twoPow]
    split_ifs
    exacts [Or.inr (by decide), Or.inl (by decide)]
  unfold powfG
  extract_lets
  have I : ∀ (c : Prop) [Decidable c] (a b : Binary32), (c → P a) → P b → P (if c then a else b) :=
    fun c _ a b ha hb => by
      split_ifs with h
      exacts [ha h, hb]
  have k : ∀ w : BitVec 32, w.toNat ∈ W → P (ofW32 w) := o
  have one : P (ofW32 0x3f800000#32) := k _ (by decide)
  have nan : P (ofW32 0x7fc00000#32) := k _ (by decide)
  have zero : P (ofW32 0#32) := k _ (by decide)
  have nzero : P (ofW32 0x80000000#32) := k _ (by decide)
  have inf : P (ofW32 0x7f800000#32) := k _ (by decide)
  have ninf : P (ofW32 0xff800000#32) := k _ (by decide)
  have sinf : ∀ u : BitVec 32, P (ofW32 ((u &&& 0x80000000#32) ||| 0x7f800000#32)) := fun u => by
    rcases sg u with a | a <;> rw [a]
    exacts [inf, ninf]
  have mg : ∀ (c : Prop) [Decidable c] (ax : BitVec 32) (yd : Binary64),
      P (ofW32 (noMag ax yd ||| if c then 0x80000000#32 else 0#32)) := fun c _ ax yd => by
    refine k _ ?_
    unfold noMag
    split_ifs <;> decide
  refine I _ _ _ (fun _ => one) (I _ _ _ (fun _ => one) (I _ _ _ (fun _ => nan)
    (I _ _ _ (fun _ => nan) (I _ _ _ (fun h => ?_) (I _ _ _ (fun _ => ?_) (I _ _ _ (fun _ => ?_)
    (I _ _ _ (fun _ => one) (I _ _ _ (fun _ => inf) zero))))))))
  · have x0 : P x := by
      rcases z (of_decide_eq_true h) with a | a
      exacts [⟨0, by decide, a⟩, ⟨0x80000000, by decide, a⟩]
    exact I _ _ _ (fun _ => I _ _ _ (fun _ => sinf _) inf) (I _ _ _ (fun _ => x0) zero)
  · exact I _ _ _ (fun _ => I _ _ _ (fun _ => nzero) ninf) (I _ _ _ (fun _ => zero) inf)
  · exact I _ _ _ (fun _ => nan) (mg _ _ _)

private theorem coldM_eq (x y : Binary32) :
    coldM x y = powfG noMag x y - Powm1.one32 := by
  obtain ⟨w, hw, e⟩ := powfG_range x y
  unfold W at hw
  unfold coldM
  rw [e]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## The logarithm and the exponential -/

private theorem eta_le : 2 * F64.η ≤ 1 / 2 ^ 1000 := by
  unfold F64.η
  have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-1001 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 * 2 ^ (-1001 : ℤ) by norm_num]
  linarith only [this]

private theorem u2 : 2 * F64.u = 1 / 2 ^ 52 := by unfold F64.u; norm_num

private theorem big : (2 : ℝ) ^ 500 ≤ 2 ^ (1023 : ℤ) :=
  le_trans (by norm_num : (2 : ℝ) ^ 500 ≤ 2 ^ (500 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- `T = y·l(a)` against `t = y·log a`. -/
private theorem arg_close (m : IR.Mode) {a y : Binary32} (fa : Fin32 a) (fy : Fin32 y)
    (ha : 0 < F32.val a) :
    Fin64 (mul64M m (extM m y) (logF.runM m (extM m a))) ∧
      |val (mul64M m (extM m y) (logF.runM m (extM m a))) - F32.val y * Real.log (F32.val a)| ≤
        1 / 2 ^ 47 * |F32.val y * Real.log (F32.val a)| + 1 / 2 ^ 350 := by
  obtain ⟨fA, vA⟩ := extM_spec m fa
  obtain ⟨fY, vY⟩ := extM_spec m fy
  obtain ⟨b1, b2⟩ := abs_bounds32 fa ha.ne'
  rw [abs_of_pos ha] at b1 b2
  have hg : |Real.log (F32.val a)| ≤ 128 := by
    have l1 := Real.log_two_lt_d9
    have u := Real.log_le_log ha b2
    have d := Real.log_le_log (by positivity) b1
    rw [Real.log_pow] at u
    rw [one_div, Real.log_inv, Real.log_pow] at d
    push_cast at u d
    rw [abs_le]; constructor <;> linarith only [u, d, l1]
  obtain ⟨fL, eL⟩ := Mathri.Special.F32.logAt_any "powm1f_log_any" m (extM m a) fA
    (by rw [vA]; exact b1)
  change Fin64 (logF.runM m (extM m a)) at fL
  change |val (logF.runM m (extM m a)) - _| ≤ _ at eL
  rw [vA] at eL
  have hu := Mathri.F64.ulp_le_add (Real.log (F32.val a))
  have hy : |F32.val y| ≤ 2 ^ 128 := by have := abs_le_128 fy; exact_mod_cast this
  set g := Real.log (F32.val a)
  set Y := F32.val y
  set L := val (logF.runM m (extM m a))
  have eL' : |L - g| ≤ 1 / 2 ^ 48 * |g| + 1 / 2 ^ 496 := by
    refine eL.trans ?_
    rw [show (1 : ℝ) / 2 ^ 48 = 2 ^ 4 * (1 / 2 ^ 52) by norm_num,
      show (1 : ℝ) / 2 ^ 496 = 2 ^ 4 * (1 / 2 ^ 500) by norm_num]
    have := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 ^ 4 by positivity)
    rw [mul_add] at this
    rw [mul_assoc]; exact this
  have a0 := abs_nonneg Y
  have e1 : |Y * L - Y * g| ≤ 1 / 2 ^ 48 * |Y * g| + 1 / 2 ^ 368 := by
    rw [← mul_sub, abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left eL' a0
    have h2 := mul_le_mul_of_nonneg_right hy (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 496)
    have h3 : (2 : ℝ) ^ 128 * (1 / 2 ^ 496) = 1 / 2 ^ 368 := by norm_num
    linarith only [h1, h2, h3]
  have sz : |Y * g| ≤ 2 ^ 135 := by
    rw [abs_mul]
    exact (mul_le_mul hy hg (abs_nonneg _) (by positivity)).trans (by norm_num)
  have bm : |Y * L| ≤ 2 ^ 136 := by
    have k := abs_sub_abs_le_abs_sub (Y * L) (Y * g)
    have c1 : (1 : ℝ) / 2 ^ 48 * |Y * g| ≤ |Y * g| := mul_le_of_le_one_left (abs_nonneg _)
      (by norm_num)
    have c2 : (1 : ℝ) / 2 ^ 368 ≤ 1 := by norm_num
    have c3 : (2 : ℝ) ^ 136 = 2 * 2 ^ 135 := by norm_num
    have c4 : (1 : ℝ) ≤ 2 ^ 134 := by norm_num
    have c5 : (2 : ℝ) ^ 135 = 2 * 2 ^ 134 := by norm_num
    linarith only [k, e1, sz, c1, c2, c3, c4, c5]
  obtain ⟨fT, eT⟩ := mulM_err m fY fL (show |val (extM m y) * val (logF.runM m (extM m a))| ≤
    2 ^ (1023 : ℤ) by rw [vY]; exact bm.trans (le_trans (by norm_num) big))
  change Fin64 (mul64M m (extM m y) (logF.runM m (extM m a))) at fT
  change |val (mul64M m (extM m y) (logF.runM m (extM m a))) - _| ≤ _ at eT
  rw [vY, u2] at eT
  refine ⟨fT, ?_⟩
  have hη := eta_le
  replace eT : |val (mul64M m (extM m y) (logF.runM m (extM m a))) - Y * L| ≤
      1 / 2 ^ 52 * |Y * L| + 2 * F64.η := eT
  have t1 := abs_sub_le (val (mul64M m (extM m y) (logF.runM m (extM m a)))) (Y * L) (Y * g)
  have t2 : |Y * L| ≤ |Y * g| + |Y * L - Y * g| := by
    have := abs_sub_abs_le_abs_sub (Y * L) (Y * g)
    linarith only [this]
  have q1 : (1 : ℝ) / 2 ^ 368 + 1 / 2 ^ 368 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 350 := by norm_num
  have v0 := abs_nonneg (Y * g)
  have q0 : (0 : ℝ) ≤ 1 / 2 ^ 368 := by positivity
  generalize (1 : ℝ) / 2 ^ 350 = q at *
  generalize (1 : ℝ) / 2 ^ 368 = q' at *
  generalize (1 : ℝ) / 2 ^ 1000 = q'' at *
  have s1 := t1.trans (add_le_add (eT.trans (add_le_add (mul_le_mul_of_nonneg_left
    (t2.trans (add_le_add le_rfl e1)) (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)) hη)) e1)
  linarith only [s1, q1, v0, q0]

/-- `M` against `e^c - 1`. -/
private theorem emM_spec (m : IR.Mode) {c : Binary64} (fc : Fin64 c) (hc : |val c| ≤ 200) :
    Fin64 (emM m c) ∧ |val (emM m c) - (Real.exp (val c) - 1)| ≤
      1 / 2 ^ 29 * |Real.exp (val c) - 1| + 1 / 2 ^ 900 := by
  have hη := eta_le
  have q920 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 920 := by norm_num
  have η0 : (0 : ℝ) ≤ 2 * F64.η := by unfold F64.η; positivity
  have n1 := hη.trans q920
  have B : ∀ w : ℝ, |w| ≤ 2 ^ 500 → |w| ≤ 2 ^ (1023 : ℤ) := fun w h => h.trans big
  have L : ∀ w : ℝ, w ≤ 2 ^ 20 → w ≤ 2 ^ 500 := fun w h => h.trans (pow_le_pow_right₀
    (by norm_num) (by norm_num))
  have cc : |val c * val c| ≤ 40000 := by
    rw [abs_mul]; exact (mul_le_mul hc hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f2, e2⟩ := mulM_err m fc fc (B _ ((cc.trans (by norm_num)).trans (L _ le_rfl)))
  change Fin64 (mul64M m c c) at f2
  change |val (mul64M m c c) - _| ≤ _ at e2
  rw [u2] at e2
  obtain ⟨fs, vs⟩ := of_decodes (w := wSm) (q := 1 / 2 ^ 40) (by decide +kernel)
  obtain ⟨fh, vh⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f1, v1⟩ := wOne64_spec
  push_cast at vs vh
  have sq : |val c * val c| = |val c| * |val c| := abs_mul _ _
  have X0 := abs_nonneg (val c)
  have c2e : |val (mul64M m c c) - val c * val c| ≤
      1 / 2 ^ 52 * (|val c| * |val c|) + 2 * F64.η := by rw [← sq]; exact e2
  have k3 : (1 : ℝ) / 2 ^ 52 * (|val c| * |val c|) ≤ 1 / 2 * (|val c| * |val c|) :=
    mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg X0 X0)
  have esq : val c * val c = |val c| * |val c| := (abs_mul_abs_self _).symm
  have k4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 50 := by norm_num
  unfold emM
  split_ifs with h
  · have h' := (F64.lt_iff f2 fs).1 (of_decide_eq_true h)
    rw [show val (d64 wSm) = 1 / 2 ^ 40 from vs] at h'
    have hs : |val c| ≤ 1 / 2 ^ 19 := by
      by_contra hn
      have hn := not_le.1 hn
      have k := mul_le_mul hn.le hn.le (by positivity) X0
      have e2' := (abs_le.1 c2e).1
      have k2 : (1 : ℝ) / 2 ^ 19 * (1 / 2 ^ 19) = 4 * (1 / 2 ^ 40) := by norm_num
      have k5 : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 40 := by norm_num
      have k6 : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
      linarith only [e2', h', k, k2, k3, k4, k5, k6, hη, esq]
    have X1 : |val c| ≤ 1 := hs.trans (by norm_num)
    have XX1 : |val c| * |val c| ≤ 1 := (mul_le_mul X1 X1 X0 zero_le_one).trans (by norm_num)
    have c2m : |val (mul64M m c c)| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (val (mul64M m c c)) (val c * val c)
      have o : (1 : ℝ) / 2 ^ 50 ≤ 1 := by norm_num
      linarith only [this, c2e, sq, XX1, k3, k4, o, hη]
    have hm : |val (mul64M m c c) * val (d64 wHalf)| ≤ 2 := by
      rw [show val (d64 wHalf) = 1 / 2 from vh, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [c2m]
    obtain ⟨f3, e3⟩ := mulM_err m f2 fh (B _ ((hm.trans (by norm_num)).trans (L _ le_rfl)))
    change Fin64 (mul64M m (mul64M m c c) (d64 wHalf)) at f3
    change |val (mul64M m (mul64M m c c) (d64 wHalf)) - _| ≤ _ at e3
    rw [u2, show val (d64 wHalf) = 1 / 2 from vh] at e3
    have Hm : |val (mul64M m (mul64M m c c) (d64 wHalf))| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (val (mul64M m (mul64M m c c) (d64 wHalf)))
        (val (mul64M m c c) * (1 / 2))
      rw [show val (d64 wHalf) = 1 / 2 from vh] at hm
      have o := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 by norm_num)
        (abs_nonneg (val (mul64M m c c) * (1 / 2)))
      have o2 : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 := by norm_num
      linarith only [this, e3, hm, o, o2, k4, hη]
    have s8 : |val c + val (mul64M m (mul64M m c c) (d64 wHalf))| ≤ 8 := by
      have := abs_add_le (val c) (val (mul64M m (mul64M m c c) (d64 wHalf)))
      linarith only [this, Hm, X1]
    obtain ⟨f4, e4⟩ := addM_err m fc f3 (B _ ((s8.trans (by norm_num)).trans (L _ le_rfl)))
    change Fin64 (add64M m c (mul64M m (mul64M m c c) (d64 wHalf))) at f4
    change |val (add64M m c (mul64M m (mul64M m c c) (d64 wHalf))) - _| ≤ _ at e4
    rw [u2] at e4
    exact ⟨f4, small_real hs η0 n1 e2 e3 e4⟩
  · have h' : 1 / 2 ^ 40 ≤ val (mul64M m c c) := by
      have := not_lt.1 (fun a => h (decide_eq_true ((F64.lt_iff f2 fs).2 a)))
      rwa [show val (d64 wSm) = 1 / 2 ^ 40 from vs] at this
    have hs : 1 / 2 ^ 21 ≤ |val c| := by
      by_contra hn
      have hn := not_le.1 hn
      have k := mul_le_mul hn.le hn.le X0 (by positivity)
      have e2' := (abs_le.1 c2e).2
      have k2 : (1 : ℝ) / 2 ^ 21 * (1 / 2 ^ 21) = 1 / 4 * (1 / 2 ^ 40) := by norm_num
      have k5 : (1 : ℝ) / 2 ^ 50 ≤ 1 / 4 * (1 / 2 ^ 40) := by norm_num
      have k6 : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
      linarith only [e2', h', k, k2, k3, k4, k5, k6, hη, esq]
    obtain ⟨fE, hE, -⟩ := Exp.expE_spec tab512OK m fc (hc.trans_lt (by norm_num))
    have p := Real.exp_pos (val c)
    have e200 : Real.exp (val c) ≤ 2 ^ 400 := by
      have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le h4 200
      rw [← Real.exp_nat_mul, mul_one, show (4 : ℝ) ^ 200 = 2 ^ 400 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]] at h
      exact (Real.exp_le_exp.2 ((le_abs_self _).trans hc)).trans h
    have Em : |val (Exp.expE T512 m c) - val (d64 F64.wOne64)| ≤ 2 ^ 500 := by
      rw [v1]
      have a := abs_sub_abs_le_abs_sub (val (Exp.expE T512 m c)) (Real.exp (val c))
      have o := mul_le_mul_of_nonneg_right (show (5 : ℝ) / 2 ^ 54 ≤ 1 by norm_num) p.le
      have b := abs_sub (val (Exp.expE T512 m c)) 1
      rw [abs_of_pos p] at a
      rw [abs_one] at b
      have z : (2 : ℝ) ^ 500 = 2 ^ 100 * 2 ^ 400 := by rw [← pow_add]
      have z2 : (4 : ℝ) * 2 ^ 400 ≤ 2 ^ 100 * 2 ^ 400 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have z3 : (1 : ℝ) ≤ 2 ^ 400 := one_le_pow₀ (by norm_num)
      linarith only [a, b, hE, o, e200, z, z2, z3]
    obtain ⟨f4, e4⟩ := subM_err m fE f1 (B _ Em)
    change Fin64 (sub64M m (Exp.expE T512 m c) (d64 F64.wOne64)) at f4
    change |val (sub64M m (Exp.expE T512 m c) (d64 F64.wOne64)) - _| ≤ _ at e4
    rw [u2, v1] at e4
    exact ⟨f4, big_real hs n1 hE e4⟩

/-! ## The kernel -/

private theorem max_val : Fin64 (d64 wMax) ∧ val (d64 wMax) = 16777215 * 2 ^ 104 := by
  obtain ⟨f, v⟩ := of_decodes (w := wMax) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  push_cast at v
  exact ⟨f, v⟩

private theorem mmax_val : Fin64 (d64 wmMax) ∧ val (d64 wmMax) = -(16777215 * 2 ^ 104) := by
  obtain ⟨f, v⟩ := of_decodes (w := wmMax) (q := -(16777215 * 2 ^ 104)) (by decide +kernel)
  push_cast at v
  exact ⟨f, v⟩

private theorem clamp_cases {T : Binary64} (fT : Fin64 T) :
    (200 < val T ∧ Fin64 (clampM T) ∧ val (clampM T) = 200) ∨
    (val T < -200 ∧ Fin64 (clampM T) ∧ val (clampM T) = -200) ∨
    (|val T| ≤ 200 ∧ clampM T = T) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := w200) (q := 200) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wm200) (q := -200) (by decide +kernel)
  push_cast at v1 v2
  have v1' : val (d64 w200) = 200 := v1
  have v2' : val (d64 wm200) = -200 := v2
  unfold clampM
  by_cases h1 : d64 w200 < T
  · have h1' := (F64.lt_iff f1 fT).1 h1
    rw [v1'] at h1'
    have h2 : ¬ d64 w200 < d64 wm200 := fun h => by
      have := (F64.lt_iff f1 f2).1 h
      rw [v1', v2'] at this; norm_num at this
    left
    simp only [h1, h2, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
    exact ⟨h1', f1, v1'⟩
  · have h1' : val T ≤ 200 := by
      have := not_lt.1 (fun h => h1 ((F64.lt_iff f1 fT).2 h)); rwa [v1'] at this
    simp only [h1, decide_false, Bool.false_eq_true, ite_false]
    by_cases h2 : T < d64 wm200
    · have h2' := (F64.lt_iff fT f2).1 h2
      rw [v2'] at h2'
      right; left
      simp only [h2, decide_true, ite_true]
      exact ⟨h2', f2, v2'⟩
    · have h2' : -200 ≤ val T := by
        have := not_lt.1 (fun h => h2 ((F64.lt_iff fT f2).2 h)); rwa [v2'] at this
      right; right
      simp only [h2, decide_false, Bool.false_eq_true, ite_false, and_true]
      exact abs_le.2 ⟨h2', h1'⟩

/-- `e^x ≥ 2^n` from `n` up. -/
private theorem exp_big {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) : (2 : ℝ) ^ n ≤ Real.exp x := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith only [this]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h1 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp x := Real.exp_le_exp.2 h

/-- What `M` is to `r = a^y - 1`. -/
private structure Good (M : Binary64) (r : ℝ) : Prop where
  fin : Fin64 M
  le : |val M| ≤ 2 ^ 500
  ge : -1 ≤ r
  near : |val M - r| ≤ 1 / 2 ^ 27 * |r| + 1 / 2 ^ 300 ∨
    (2 ^ 150 ≤ val M ∧ 2 ^ 129 ≤ r)

private theorem ker_good (m : IR.Mode) {a y : Binary32} (fa : Fin32 a) (fy : Fin32 y)
    (ha : 0 < F32.val a) : Good (kerM m a y) (F32.val a ^ F32.val y - 1) := by
  obtain ⟨fT, eT⟩ := arg_close m fa fy ha
  rw [Real.rpow_def_of_pos ha, mul_comm (Real.log (F32.val a))]
  unfold kerM
  set T := mul64M m (extM m y) (logF.runM m (extM m a))
  set t := F32.val y * Real.log (F32.val a) with ht
  have pt := Real.exp_pos t
  have r1 : -1 ≤ Real.exp t - 1 := by linarith only [pt]
  have q1 : (1 : ℝ) / 2 ^ 350 ≤ 1 / 2 ^ 2 := by norm_num
  have q0 : (0 : ℝ) ≤ 1 / 2 ^ 350 := by positivity
  have d47 : (1 : ℝ) / 2 ^ 47 ≤ 1 / 2 ^ 10 := by norm_num
  have e200 : Real.exp 200 ≤ 2 ^ 400 := by
    have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le h4 200
    rw [← Real.exp_nat_mul, mul_one, show (4 : ℝ) ^ 200 = 2 ^ 400 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]] at h
    exact h
  have mb : ∀ c : Binary64, Fin64 c → |val c| ≤ 200 → Fin64 (emM m c) ∧
      |val (emM m c) - (Real.exp (val c) - 1)| ≤
        1 / 2 ^ 29 * |Real.exp (val c) - 1| + 1 / 2 ^ 900 ∧ |val (emM m c)| ≤ 2 ^ 500 := by
    intro c fc hc
    obtain ⟨f, e⟩ := emM_spec m fc hc
    refine ⟨f, e, ?_⟩
    have p := Real.exp_pos (val c)
    have h := (Real.exp_le_exp.2 ((le_abs_self _).trans hc)).trans e200
    have z3 : (1 : ℝ) ≤ 2 ^ 400 := one_le_pow₀ (by norm_num)
    have ab : |Real.exp (val c) - 1| ≤ 2 * 2 ^ 400 := by
      rw [abs_le]; constructor <;> linarith only [p, h, z3]
    have a := abs_sub_abs_le_abs_sub (val (emM m c)) (Real.exp (val c) - 1)
    have o := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 29 ≤ 1 by norm_num)
      (abs_nonneg (Real.exp (val c) - 1))
    have w : (1 : ℝ) / 2 ^ 900 ≤ 1 := by norm_num
    have z : (2 : ℝ) ^ 500 = 2 ^ 100 * 2 ^ 400 := by rw [← pow_add]
    have z2 : (5 : ℝ) * 2 ^ 400 ≤ 2 ^ 100 * 2 ^ 400 :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    generalize (1 : ℝ) / 2 ^ 900 = w' at *
    linarith only [a, e, o, ab, w, z, z2, z3]
  rcases clamp_cases fT with ⟨h, fc, vc⟩ | ⟨h, fc, vc⟩ | ⟨h, ec⟩
  · -- beyond the range: both are above the binary32 numbers
    obtain ⟨f, e, b⟩ := mb _ fc (by rw [vc]; norm_num)
    have t199 : 199 ≤ t := by
      have a := (abs_le.1 eT).2
      by_contra hn
      have hn := not_le.1 hn
      rcases le_total 0 t with s | s
      · rw [abs_of_nonneg s] at a
        have := mul_le_mul_of_nonneg_right d47 s
        linarith only [a, this, h, hn, q1, s]
      · rw [abs_of_nonpos s] at a
        have := mul_le_mul_of_nonneg_right d47 (neg_nonneg.2 s)
        linarith only [a, this, h, q1, s]
    refine ⟨f, b, r1, .inr ⟨?_, ?_⟩⟩
    · rw [vc] at e
      have big200 := exp_big (x := (200 : ℝ)) (n := 200) (by norm_num)
      have o := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 29 ≤ 1 / 2 by norm_num)
        (abs_nonneg (Real.exp 200 - 1))
      have w : (1 : ℝ) / 2 ^ 900 ≤ 1 := by norm_num
      have z : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ Real.exp 200 - 1 by linarith only [big200, z])] at e o
      have z2 : (2 : ℝ) ^ 150 * 4 ≤ 2 ^ 200 := by norm_num
      have a := (abs_le.1 e).1
      generalize (1 : ℝ) / 2 ^ 900 = w' at *
      linarith only [a, o, w, z, z2, big200]
    · have x := exp_big (x := t) (n := 130) (by push_cast; linarith only [t199])
      have z : (1 : ℝ) ≤ 2 ^ 129 := one_le_pow₀ (by norm_num)
      rw [pow_succ] at x
      linarith only [x, z]
  · -- far below: both are `-1`
    obtain ⟨f, e, b⟩ := mb _ fc (by rw [vc]; norm_num)
    have t199 : t ≤ -199 := by
      have a := (abs_le.1 eT).1
      by_contra hn
      have hn := not_le.1 hn
      rcases le_total 0 t with s | s
      · rw [abs_of_nonneg s] at a
        have := mul_le_mul_of_nonneg_right d47 s
        linarith only [a, this, h, q1, s]
      · rw [abs_of_nonpos s] at a
        have := mul_le_mul_of_nonneg_right d47 (neg_nonneg.2 s)
        linarith only [a, this, h, hn, q1, s]
    refine ⟨f, b, r1, .inl ?_⟩
    have sm : ∀ x : ℝ, x ≤ -199 → Real.exp x ≤ 1 / 2 ^ 100 := fun x hx => by
      have h1 := exp_big (x := -x) (n := 100) (by push_cast; linarith only [hx])
      rw [Real.exp_neg] at h1
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      rwa [mul_inv_cancel₀ (Real.exp_pos x).ne'] at this
    have s1 := sm (-200) (by norm_num)
    have s2 := sm t t199
    have p2 := Real.exp_pos (-200)
    have s100 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 40 := by norm_num
    have w : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 40 := by norm_num
    have s40 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 ^ 32 * (1 / 4) := by norm_num
    have s32 : (1 : ℝ) / 2 ^ 32 ≤ 1 / 2 := by norm_num
    rw [vc] at e
    have ab : |Real.exp (-200) - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [p2, s1, s100, s40, s32]
    have o := mul_le_mul_of_nonneg_left ab (show (0 : ℝ) ≤ 1 / 2 ^ 29 by positivity)
    have aT : 1 / 2 ≤ |Real.exp t - 1| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith only [s2, s100, s40, s32]) (le_abs_self _)
    have o2 := mul_le_mul_of_nonneg_left aT (show (0 : ℝ) ≤ 1 / 2 ^ 27 by positivity)
    have dd : |(Real.exp (-200) - 1) - (Real.exp t - 1)| ≤ 1 / 2 ^ 100 := by
      rw [abs_le]; constructor <;> linarith only [s1, s2, p2, pt]
    have tri := abs_sub_le (val (emM m (clampM T))) (Real.exp (-200) - 1) (Real.exp t - 1)
    have k : (1 : ℝ) / 2 ^ 29 * 1 + 1 / 2 ^ 900 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 27 * (1 / 2) := by
      norm_num
    have k0 : (0 : ℝ) ≤ 1 / 2 ^ 300 := by positivity
    generalize (1 : ℝ) / 2 ^ 900 = w' at *
    generalize (1 : ℝ) / 2 ^ 300 = z at *
    generalize (1 : ℝ) / 2 ^ 100 = v at *
    linarith only [tri, e, o, dd, k, o2, k0]
  · rw [ec]
    obtain ⟨f, e, b⟩ := mb _ fT h
    refine ⟨f, b, r1, .inl ?_⟩
    have tb : |t| ≤ 210 := by
      have a := abs_sub_abs_le_abs_sub t (val T)
      rw [abs_sub_comm] at a
      have o := mul_le_mul_of_nonneg_right d47 (abs_nonneg t)
      linarith only [a, o, eT, h, q1]
    have dT : |val T - t| ≤ 1 := by
      have o := mul_le_mul_of_nonneg_right d47 (abs_nonneg t)
      linarith only [eT, o, tb, q1]
    have k := Mathri.Special.Powm1.expm1_arg (by positivity) q0 eT dT
    have v0 := abs_nonneg (Real.exp t - 1)
    have k1 := mul_le_mul_of_nonneg_right (by linarith only [tb] : 1 + |t| ≤ 211) v0
    have k2 := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 2 * (1 / 2 ^ 47) by positivity)
    have q60 : (1 : ℝ) / 2 ^ 350 ≤ 1 / 2 ^ 320 := by norm_num
    have k3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 350 ≤ 1 / 2 ^ 60 by norm_num) v0
    have d : |(Real.exp (val T) - 1) - (Real.exp t - 1)| ≤
        1 / 2 ^ 38 * |Real.exp t - 1| + 1 / 2 ^ 310 := by
      have c : (2 : ℝ) * (1 / 2 ^ 47) * 211 + 2 * (1 / 2 ^ 60) ≤ 1 / 2 ^ 38 := by norm_num
      have c' := mul_le_mul_of_nonneg_right c v0
      have c2 : (2 : ℝ) * (1 / 2 ^ 320) ≤ 1 / 2 ^ 310 := by norm_num
      generalize (1 : ℝ) / 2 ^ 350 = q at *
      generalize (1 : ℝ) / 2 ^ 310 = q' at *
      linarith only [k, k2, k3, q60, c', c2]
    have s := abs_sub_abs_le_abs_sub (Real.exp (val T) - 1) (Real.exp t - 1)
    have o := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 38 ≤ 1 by norm_num) v0
    have w : (1 : ℝ) / 2 ^ 310 ≤ 1 / 2 ^ 301 := by norm_num
    have w2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 301 := by norm_num
    have w3 : (1 : ℝ) / 2 ^ 301 * 3 ≤ 1 / 2 ^ 299 := by norm_num
    have ab : |Real.exp (val T) - 1| ≤ 2 * |Real.exp t - 1| + 1 / 2 ^ 301 := by
      linarith only [s, d, o, w]
    have o2 := mul_le_mul_of_nonneg_left ab (show (0 : ℝ) ≤ 1 / 2 ^ 29 by positivity)
    have tri := abs_sub_le (val (emM m T)) (Real.exp (val T) - 1) (Real.exp t - 1)
    have c : (1 : ℝ) / 2 ^ 29 * 2 + 1 / 2 ^ 38 ≤ 1 / 2 ^ 27 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c v0
    have w4 : (1 : ℝ) / 2 ^ 29 * (1 / 2 ^ 301) + 1 / 2 ^ 900 + 1 / 2 ^ 310 ≤ 1 / 2 ^ 300 := by
      norm_num
    generalize (1 : ℝ) / 2 ^ 900 = a1 at *
    generalize (1 : ℝ) / 2 ^ 310 = a2 at *
    generalize (1 : ℝ) / 2 ^ 301 = a3 at *
    generalize (1 : ℝ) / 2 ^ 300 = a4 at *
    linarith only [tri, e, d, o2, c', w4]

/-! ## The last rounding -/

private theorem out_close {v : Binary64} {r : ℝ} (fv : Fin64 v)
    (h : |val v - r| ≤ 1 / 2 ^ 26 * |r| + 1 / 2 ^ 152 ∨
      (16777215 * 2 ^ 104 < val v ∧ 16777215 * 2 ^ 104 < r) ∨
      (val v < -(16777215 * 2 ^ 104) ∧ r < -(16777215 * 2 ^ 104))) :
    Close32 (outM v) r 0 := by
  obtain ⟨f1, v1⟩ := max_val
  obtain ⟨f2, v2⟩ := mmax_val
  have emax : max32 = 16777215 * 2 ^ 104 := by rw [max32]; norm_num
  have ovf : ∀ s : ℝ, 16777215 * 2 ^ 104 - (1 / 2 ^ 26 * |s| + 1 / 2 ^ 152) < |s| →
      max32 < |s| + 2 ^ (0 : ℤ) * F32.ulp s := by
    intro s hs
    have u := F32.ulp_ge s
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u
    have s1 : 1 ≤ |s| := by
      by_contra hn
      have hn := not_le.1 hn
      have o := mul_le_mul_of_nonneg_left hn.le (show (0 : ℝ) ≤ 1 / 2 ^ 26 by positivity)
      have c : (1 : ℝ) + (1 / 2 ^ 26 * 1 + 1 / 2 ^ 152) < 16777215 * 2 ^ 104 := by norm_num
      linarith only [hs, hn, o, c]
    have c : (1 : ℝ) / 2 ^ 26 + 1 / 2 ^ 152 ≤ 1 / 2 ^ 24 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c (abs_nonneg s)
    have o := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ 1 / 2 ^ 152 by positivity)
    rw [zpow_zero, one_mul, emax]
    generalize (1 : ℝ) / 2 ^ 152 = a at *
    linarith only [hs, u, c', o]
  have bigm : (1 : ℝ) / 2 ^ 26 * 1 + 1 / 2 ^ 152 < 16777215 * 2 ^ 104 := by norm_num
  have sm : (1 : ℝ) / 2 ^ 26 ≤ 1 / 2 := by norm_num
  unfold outM
  split_ifs with h1 h2
  · have h1' := (F64.lt_iff f1 fv).1 (of_decide_eq_true h1)
    rw [v1] at h1'
    refine Or.inr ?_
    have key : 0 < r ∧ 16777215 * 2 ^ 104 - (1 / 2 ^ 26 * |r| + 1 / 2 ^ 152) < |r| := by
      rcases h with h | ⟨-, h⟩ | ⟨h, -⟩
      · have a := abs_le.1 h
        have r0 : 0 < r := by
          by_contra hn
          have hn := not_lt.1 hn
          rw [abs_of_nonpos hn] at a
          have o := mul_le_mul_of_nonneg_right sm (neg_nonneg.2 hn)
          have c : (1 : ℝ) / 2 ^ 152 < 16777215 * 2 ^ 104 := by norm_num
          linarith only [a.2, o, h1', hn, c]
        rw [abs_of_pos r0] at a ⊢
        exact ⟨r0, by linarith only [a.2, h1']⟩
      · have r0 : (0 : ℝ) < r := lt_trans (by positivity) h
        refine ⟨r0, ?_⟩
        rw [abs_of_pos r0]
        have : (0 : ℝ) ≤ 1 / 2 ^ 26 * r + 1 / 2 ^ 152 := by positivity
        linarith only [h, this]
      · have c : (0 : ℝ) < 16777215 * 2 ^ 104 := by positivity
        linarith only [h, h1', c]
    refine ⟨?_, ovf r key.2⟩
    rw [infOf32, ite_eq_right (not_lt.2 key.1.le)]
  · have h2' := (F64.lt_iff fv f2).1 (of_decide_eq_true h2)
    rw [v2] at h2'
    refine Or.inr ?_
    have key : r < 0 ∧ 16777215 * 2 ^ 104 - (1 / 2 ^ 26 * |r| + 1 / 2 ^ 152) < |r| := by
      rcases h with h | ⟨h, -⟩ | ⟨-, h⟩
      · have a := abs_le.1 h
        have r0 : r < 0 := by
          by_contra hn
          have hn := not_lt.1 hn
          rw [abs_of_nonneg hn] at a
          have o := mul_le_mul_of_nonneg_right sm hn
          have c : (1 : ℝ) / 2 ^ 152 < 16777215 * 2 ^ 104 := by norm_num
          linarith only [a.1, o, h2', hn, c]
        rw [abs_of_neg r0] at a ⊢
        exact ⟨r0, by linarith only [a.1, h2']⟩
      · have c : (0 : ℝ) < 16777215 * 2 ^ 104 := by positivity
        linarith only [h, h2', c]
      · have c : (0 : ℝ) < 16777215 * 2 ^ 104 := by positivity
        have r0 : r < 0 := by linarith only [h, c]
        refine ⟨r0, ?_⟩
        rw [abs_of_neg r0]
        have : (0 : ℝ) ≤ 1 / 2 ^ 26 * -r + 1 / 2 ^ 152 := add_nonneg
          (mul_nonneg (by positivity) (neg_nonneg.2 r0.le)) (by positivity)
        linarith only [h, this]
    refine ⟨?_, ovf r key.2⟩
    rw [infOf32, ite_eq_left key.1]
  · have a1 : val v ≤ 16777215 * 2 ^ 104 := by
      have := not_lt.1 (fun a => h1 (decide_eq_true ((F64.lt_iff f1 fv).2 a))); rwa [v1] at this
    have a2 : -(16777215 * 2 ^ 104) ≤ val v := by
      have := not_lt.1 (fun a => h2 (decide_eq_true ((F64.lt_iff fv f2).2 a))); rwa [v2] at this
    have h' : |val v - r| ≤ 1 / 2 ^ 26 * |r| + 1 / 2 ^ 152 := by
      rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h (not_lt.2 a1)
      · exact absurd h (not_lt.2 a2)
    obtain ⟨f, near⟩ := F32.rndWF_spec fv (by rw [F32.posMax_eq]; exact abs_le.2 ⟨a2, a1⟩)
    refine Or.inl ⟨f, ?_⟩
    rw [zpow_zero, one_mul]
    exact F32.faithful_of_le near (F32.half_ulp_of_close h')

private theorem good_close {M : Binary64} {r : ℝ} (g : Good M r) : Close32 (outM M) r 0 := by
  refine out_close g.fin ?_
  rcases g.near with h | ⟨h1, h2⟩
  · have c : (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 ^ 26 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c (abs_nonneg r)
    have w : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 152 := by norm_num
    exact .inl (by linarith only [h, c', w])
  · have c : (16777215 : ℝ) * 2 ^ 104 < 2 ^ 129 := by norm_num
    have c' : (16777215 : ℝ) * 2 ^ 104 < 2 ^ 150 := by norm_num
    exact .inr (.inl ⟨lt_of_lt_of_le c' h1, lt_of_lt_of_le c h2⟩)

private theorem odd_close (m : IR.Mode) {M : Binary64} {r : ℝ} (g : Good M r) :
    Close32 (outM (sub64M m (d64 Powm1.F32.wm2) M)) (-2 - r) 0 := by
  obtain ⟨f2, v2⟩ := of_decodes (w := Powm1.F32.wm2) (q := -2) (by decide +kernel)
  push_cast at v2
  have v2' : val (d64 Powm1.F32.wm2) = -2 := v2
  have bd : |val (d64 Powm1.F32.wm2) - val M| ≤ 2 ^ (1023 : ℤ) := by
    rw [v2']
    have a := abs_sub (-2 : ℝ) (val M)
    rw [abs_neg, abs_two] at a
    have c : (2 : ℝ) + 2 ^ 500 ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num : (2 : ℝ) + 2 ^ 500 ≤
      2 ^ (501 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    linarith only [a, g.le, c]
  obtain ⟨fv, ev⟩ := subM_err m f2 g.fin bd
  change Fin64 (sub64M m (d64 Powm1.F32.wm2) M) at fv
  change |val (sub64M m (d64 Powm1.F32.wm2) M) - _| ≤ _ at ev
  rw [u2, v2'] at ev
  have hη := eta_le
  refine out_close fv ?_
  set V := val (sub64M m (d64 Powm1.F32.wm2) M)
  have r1 := g.ge
  have p : |-2 - r| = 2 + r := by
    rw [abs_of_neg (by linarith only [r1])]; ring
  rcases g.near with h | ⟨h1, h2⟩
  · have rr : |r| ≤ 2 + r := by rw [abs_le]; constructor <;> linarith only [r1]
    have c27 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 by norm_num)
      (abs_nonneg r)
    have w : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 := by norm_num
    have w' : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 := by norm_num
    have a2 : |-2 - val M| ≤ 2 * (2 + r) := by
      have a := abs_sub_abs_le_abs_sub (-2 - val M) (-2 - r)
      rw [show -2 - val M - (-2 - r) = -(val M - r) by ring, abs_neg, p] at a
      linarith only [a, h, c27, rr, w, w', r1]
    have o := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have tri := abs_sub_le V (-2 - val M) (-2 - r)
    rw [show -2 - val M - (-2 - r) = -(val M - r) by ring, abs_neg] at tri
    have k : (1 : ℝ) / 2 ^ 52 * 2 + 1 / 2 ^ 27 ≤ 1 / 2 ^ 26 := by norm_num
    have k' := mul_le_mul_of_nonneg_right k (show 0 ≤ 2 + r by linarith only [r1])
    have c27' := mul_le_mul_of_nonneg_left rr (show (0 : ℝ) ≤ 1 / 2 ^ 27 by positivity)
    have w2 : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 300 ≤ 1 / 2 ^ 152 := by norm_num
    refine .inl ?_
    rw [p]
    generalize (1 : ℝ) / 2 ^ 1000 = a3 at *
    generalize (1 : ℝ) / 2 ^ 300 = a4 at *
    generalize (1 : ℝ) / 2 ^ 152 = a5 at *
    have s1 := tri.trans (add_le_add (ev.trans (add_le_add o hη)) (h.trans (add_le_add c27' le_rfl)))
    linarith only [s1, k', w2]
  · have c : (16777215 : ℝ) * 2 ^ 104 < 2 ^ 129 := by norm_num
    have rbig := lt_of_lt_of_le c h2
    refine .inr (.inr ⟨?_, by linarith only [rbig]⟩)
    have M0 : (0 : ℝ) ≤ val M := le_trans (by positivity) h1
    rw [abs_of_neg (by linarith only [M0] : -2 - val M < 0)] at ev
    have o := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 2 + val M by linarith only [M0])
    have a := (abs_le.1 ev).2
    have w : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
    have c2 : (16777215 : ℝ) * 2 ^ 104 * 4 ≤ 2 ^ 150 := by norm_num
    have c3 : (8 : ℝ) ≤ 2 ^ 150 := by norm_num
    generalize (1 : ℝ) / 2 ^ 1000 = a3 at *
    generalize (2 : ℝ) ^ 150 = a4 at *
    linarith only [a, o, hη, w, c2, c3, h1]

/-! ## The spec -/

private theorem anyF_spec (m : IR.Mode) : Powm1Spec32 (anyF m) 0 := by
  classical
  have hE := powfG_ends noMag
  have cold : ∀ x y, coldM x y = powfG noMag x y - Powm1.one32 := coldM_eq
  constructor
  · intro x y hd
    have hs := powR_sign hd.2.2.1 hd.2.2.2
    obtain ⟨fx, fy, hx0, hdom⟩ := hd
    unfold anyF
    by_cases hy : F32.val y = 0
    · rw [ite_eq_right (fun h => ((wAbs_range y).1 (of_decide_eq_true h)).2 hy)]
      rw [cold, hE.1 x y ⟨fy, hy⟩, powm1R, hy, powR, Real.rpow_zero, sub_self]
      have : (ExecFloat.Binary.ofNatBits pw32.one : Binary32) - Powm1.one32 = F32.zero32 := by
        decide
      rw [this]
      left
      obtain ⟨f0, v0⟩ := of_toRat32' (v := F32.zero32) (q := 0) (by decide +kernel)
      refine ⟨f0, ?_⟩
      rw [v0, Rat.cast_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity)
        ((mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge 0))
    rw [ite_eq_left (decide_eq_true ((wAbs_range y).2 ⟨fy, hy⟩))]
    by_cases hx : 0 < F32.val x
    · rw [ite_eq_left (decide_eq_true ((wd_range x).2 ⟨fx, hx⟩))]
      exact good_close (ker_good m fx fy hx)
    · have hn : F32.val x < 0 := lt_of_le_of_ne (not_lt.1 hx) hx0
      have hi := hdom.resolve_left hx
      rw [ite_eq_right (fun h => hx ((wd_range x).1 (of_decide_eq_true h)).2),
        ite_eq_left (decide_eq_true ((wAbs_range x).2 ⟨fx, hx0⟩))]
      unfold negM
      have hw := wAbs_toNat y
      rw [yNotIntW_eq, (isInt_val_iff fy hy _ hw).2 hi, ite_eq_left rfl, ite_eq_right (by decide)]
      have ha : F32.val (-x) = |F32.val x| := by rw [F32.val_neg fx, abs_of_neg hn]
      have hp : 0 < F32.val (-x) := by rw [F32.val_neg fx]; linarith only [hn]
      have g := ker_good m (F32.neg_fin fx) fy hp
      rw [powm1R, hs]
      dsimp only
      by_cases ho : IsOddInt (F32.val y)
      · rw [ite_eq_left ((isOddInt_val_iff fy hy _ hw).2 ho),
          ite_eq_left (show F32.val x < 0 ∧ IsOddInt (F32.val y) from ⟨hn, ho⟩), neg_one_mul, ← ha]
        have e : -(F32.val (-x) ^ F32.val y) - 1 = -2 - (F32.val (-x) ^ F32.val y - 1) := by ring
        rw [e]
        exact odd_close m g
      · rw [ite_eq_right (fun h => ho ((isOddInt_val_iff fy hy _ hw).1 h)),
          ite_eq_right (fun h : F32.val x < 0 ∧ IsOddInt (F32.val y) => ho h.2), one_mul, ← ha]
        exact good_close g
  · refine ⟨powfG noMag, hE, fun x y hd => ?_⟩
    unfold anyF
    split_ifs with h1 h2 h3
    · exfalso
      obtain ⟨fy, -⟩ := (wAbs_range y).1 (of_decide_eq_true h1)
      obtain ⟨fx, hx⟩ := (wd_range x).1 (of_decide_eq_true h2)
      exact hd ⟨fx, fy, hx.ne', .inl hx⟩
    · obtain ⟨fy, hy⟩ := (wAbs_range y).1 (of_decide_eq_true h1)
      obtain ⟨fx, hx⟩ := (wAbs_range x).1 (of_decide_eq_true h3)
      have hi : ¬ yIntW (wAbs y) = true := fun h =>
        hd ⟨fx, fy, hx, .inr ((isInt_val_iff fy hy _ (wAbs_toNat y)).1 h)⟩
      unfold negM
      rw [yNotIntW_eq, ite_eq_right hi, ite_eq_left rfl]; exact cold x y
    · exact cold x y
    · exact cold x y

/-- **`powm1f` within an ulp** in every mode. -/
theorem anyFn_spec (m : IR.Mode) : Powm1Spec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext₂ fun x y => anyFn_runM m x y]
  exact anyF_spec m

/-! ## The registrations -/

open Mathri.Registry

def certified : CertifiedPowm1f :=
  ⟨anyFn, 0, "Mathri.Special.Powm1.F32.P0.Any.certified",
    (funext₂ anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest⟩

def alt : AnyMode32Of2 where
  F := Powm1.powm1f
  onRun f a := match a with
    | .cr => False
    | .p n => Powm1Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Powm1.ofPowm1f certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Powm1.F32.P0.Any.anyFn_spec"

/-- `mathri_powm1f_p0`, `alt` outside round-to-nearest. -/
def altP0 : AltMode32Of2 :=
  alt.alt (Powm1.ofPowm1f Gen.p0) rfl "Mathri.Special.Powm1.F32.P0.Any.altP0"

/-- The same without FMA. -/
def altP0NoFma : AltMode32Of2 :=
  alt.alt (Powm1.ofPowm1f Gen.p0NoFma) rfl "Mathri.Special.Powm1.F32.P0.Any.altP0NoFma"

end Mathri.Special.Powm1.F32.P0.Any
