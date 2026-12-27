/-
The last step to binary32 in a directed mode. A directed rounding of a value next to a binary32 may land
one step off, farther than an ulp from the exact value, so the binary64 result `w` is first moved by
`|w|·2^-45` against the direction of the rounding: what is then rounded lies between the exact value and
`2^-43` of it on the side that the rounding returns to.
-/
module

public import Mathri.Complex.RealsM
public import Mathri.Complex.AnyModeArith
public import Mathri.Complex.Basic
public import Mathri.Complex.Word
public import Mathri.Complex.Err
public import Mathri.IR.Mode
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F32.CellIn
import Mathri.F32.Class
import Mathri.F64.Abs
import Mathri.Complex.Sinh.Special
import Mathri.Expm1.F64.AnyMode.Spec

@[expose] public section

namespace Mathri.Complex

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val zero64)
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-- `±2^-52` in the modes up and down, `±0` toward zero: `(1 + 2^-60) + (-1 - 2^-60)`. -/
def dirE {Γ : List Ty} : Exp Γ .f64 :=
  .add64 (.add64 (.opq64 (.f64 0x3ff0000000000000)) (.f64 0x3c30000000000000))
    (.sub64 (.neg64 (.opq64 (.f64 0x3ff0000000000000))) (.f64 0x3c30000000000000))

/-- The body of the rounding: `w = v# 0`, `d = v# 1` (`dirE`). -/
def near32B : Exp [.f64, .f64] .f32 :=
  .let_ "aw" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) <|
  .note (.rem "Move w by 2^-45 of itself, up for rounding down, down for up, away for zero.") <|
  .let_ "s" (.ite (.lt64 (v# 2) (.f64 0)) (v# 0)
      (.ite (.lt64 (.f64 0) (v# 2)) (.neg64 (v# 0)) (v# 1))) <|
  .ite (.ult (.word 0x47efffffdfff8000#64)
      (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64)))
    (.note (.rem "Beyond binary32 in every mode: an infinity.") <|
      .flag .overflow (.f32 0x7f7fffff)
        (.ofBits (.or (.and (.trunc (.shr (.bits64 (v# 2)) 32)) (.word 0x80000000#32))
          (.word 0x7f800000#32))))
    (.rnd (.add64 (v# 2) (.mul64 (v# 0) (.f64 0x3d20000000000000))))

/-- `near32B` on `d = dirE` and `w`. -/
def near32E {Γ : List Ty} (d w : Exp Γ .f64) : Exp Γ .f32 :=
  .call (ps := [.f64, .f64]) "mathri_c_near32" .dontCare near32B (.tcons d (.tcons w .tnil))
    (params := ["d", "w"])

/-- The value of `near32B`. -/
def near32M (m : Mode) (d w : Binary64) : Binary32 :=
  near32B.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons d .nil))

/-- The value of `dirE`. -/
def dirM (m : Mode) : Binary64 :=
  (dirE (Γ := [])).evalM m (fun w => ExecFloat.Binary.ofNatBits w) .nil

theorem dirE_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) :
    (dirE (Γ := Γ)).evalM m pool ρ = dirM m := by
  unfold dirM dirE
  simp only [Exp.evalM]

theorem near32E_evalM (m : Mode) (pool : Nat → Binary32) (hpool : pool = fun w =>
    ExecFloat.Binary.ofNatBits w) {Γ : List Ty} (d w : Exp Γ .f64) (ρ : Env Γ) :
    (near32E d w).evalM m pool ρ = near32M m (d.evalM m pool ρ) (w.evalM m pool ρ) := by
  subst hpool
  unfold near32E near32M
  simp only [Exp.evalM]
  rfl

/-! ## The values -/

private def c45 : Binary64 := ExecFloat.Binary.ofNatBits 0x3d20000000000000
private def cT : Binary64 := ExecFloat.Binary.ofNatBits 0x47efffffdfff8000

private theorem c45_spec : Fin64 c45 ∧ val c45 = 2 ^ (-45 : ℤ) := by
  have := F64.of_decodes (w := 0x3d20000000000000) (q := 1 / 2 ^ 45) (by decide +kernel)
  exact ⟨this.1, by rw [c45, this.2]; norm_num⟩

private def absW (w : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits w) &&& 0x7fffffffffffffff#64).toNat

private theorem absW_eq (w : Binary64) : absW w = ExecFloat.Binary.abs w := by
  unfold absW
  rw [F64.word64_abs_toNat, ← F64.toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]

private def nudge (_m : Mode) (d w : Binary64) : Binary64 :=
  if d < ExecFloat.Binary.ofNatBits 0 then absW w
  else if (ExecFloat.Binary.ofNatBits 0 : Binary64) < d then -(absW w) else w

private theorem near32M_eq (m : Mode) (d w : Binary64) : near32M m d w =
    if (0x47efffffdfff8000#64).toNat <
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits w) &&& 0x7fffffffffffffff#64).toNat then
      (ExecFloat.Binary.ofNatBits
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits w) >>> 32).setWidth 32 &&& 0x80000000#32 |||
          0x7f800000#32).toNat : Binary32)
    else F64.rndM m (ExecFloat.Binary.add w (ExecFloat.Binary.mul (nudge m d w) c45 m) m) := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]
  rfl

private theorem dir_sign : (dirM .down < ExecFloat.Binary.ofNatBits 0) ∧
    ¬ (dirM .up < ExecFloat.Binary.ofNatBits 0) ∧
    ((ExecFloat.Binary.ofNatBits 0 : Binary64) < dirM .up) ∧
    ¬ (dirM .towardZero < ExecFloat.Binary.ofNatBits 0) ∧
    ¬ ((ExecFloat.Binary.ofNatBits 0 : Binary64) < dirM .towardZero) := by
  decide +kernel

private theorem nudge_down (w : Binary64) : nudge .down (dirM .down) w = absW w :=
  ite_eq_left dir_sign.1

private theorem nudge_up (w : Binary64) : nudge .up (dirM .up) w = -(absW w) :=
  (ite_eq_right dir_sign.2.1).trans (ite_eq_left dir_sign.2.2.1)

private theorem nudge_tz (w : Binary64) : nudge .towardZero (dirM .towardZero) w = w :=
  (ite_eq_right dir_sign.2.2.2.1).trans (ite_eq_right dir_sign.2.2.2.2)

/-- Zeros keep their signs. -/
theorem near32_zero {m : Mode} (hm : m.Dir) :
    near32M m (dirM m) (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
    near32M m (dirM m) (ExecFloat.Binary.ofNatBits 0x8000000000000000) =
      ExecFloat.Binary.ofNatBits 0x80000000 := by
  rcases hm with rfl | rfl | rfl <;> decide +kernel

/-! ## The bound -/

private theorem ulp32_abs (m : Mode) (v : ℝ) :
    |Model.roundAt F32.fmt v m - v| ≤ F32.ulp v := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) _ v

/-- Rounding down what lies between `v` and `v + δ`. -/
private theorem close_down {v z : ℝ} (h1 : v ≤ z) (h2 : z - v ≤ 2 ^ (-43 : ℤ) * |v|) :
    |Model.roundAt F32.fmt z .down - v| ≤ F32.ulp v := by
  have hle : Model.roundAt F32.fmt z .down ≤ z := by
    rw [Model.roundAt_eq_round]; exact round_floor_le _
  have hge := Model.roundAt_mono F32.fmt h1 .down
  have he := (abs_le.1 (ulp32_abs .down v)).1
  have hu := ulp32_ge_rel v
  have hs : (2 : ℝ) ^ (-43 : ℤ) * |v| ≤ 2 ^ (-24 : ℤ) * |v| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [hle, hge, he, hu, hs, h2]

private theorem close_up {v z : ℝ} (h1 : z ≤ v) (h2 : v - z ≤ 2 ^ (-43 : ℤ) * |v|) :
    |Model.roundAt F32.fmt z .up - v| ≤ F32.ulp v := by
  have hle : z ≤ Model.roundAt F32.fmt z .up := by
    rw [Model.roundAt_eq_round]; exact le_round_ceil _
  have hge := Model.roundAt_mono F32.fmt h1 .up
  have he := (abs_le.1 (ulp32_abs .up v)).2
  have hu := ulp32_ge_rel v
  have hs : (2 : ℝ) ^ (-43 : ℤ) * |v| ≤ 2 ^ (-24 : ℤ) * |v| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [hle, hge, he, hu, hs, h2]

private theorem tz_down {z : ℝ} (h : 0 ≤ z) :
    Model.roundAt F32.fmt z .towardZero = Model.roundAt F32.fmt z .down := by
  have hs : 0 ≤ scaledMantissa binaryRadix (Model.fexpOf F32.fmt) z := by
    unfold scaledMantissa
    exact mul_nonneg h (bpow.nonneg _ _)
  rw [Model.roundAt_eq_round, Model.roundAt_eq_round]
  refine le_antisymm (round_le_round_of_le ?_) (round_le_round_of_le ?_) <;>
    simp only [roundingFunction, truncRound, floorRound, not_lt.2 hs, ite_false, le_refl]

private theorem tz_up {z : ℝ} (h : z ≤ 0) :
    Model.roundAt F32.fmt z .towardZero = Model.roundAt F32.fmt z .up := by
  have h1 := tz_down (z := -z) (by linarith only [h])
  have a := Model.roundAt_neg F32.fmt (-z) .towardZero
  have b := Model.roundAt_neg F32.fmt (-z) .up
  rw [neg_neg] at a b
  rw [a, b]
  exact congrArg Neg.neg h1

/-- The moved value, `z = w + p` rounded: between `v` and `v ± 2^-43|v|`. -/
private theorem moved {m : Mode} {w s : Binary64} {v : ℝ} (hw : Fin64 w) (hs : Fin64 s)
    (hsw : |val s| = |val w|) (hrel : |val w - v| ≤ 2 ^ (-47 : ℤ) * |v|)
    (hv : (2 : ℝ) ^ (-500 : ℤ) ≤ |v|) (hbig : |val w| ≤ 2 ^ (128 : ℤ)) :
    let z := ExecFloat.Binary.add w (ExecFloat.Binary.mul s c45 m) m
    Fin64 z ∧ |val z - (val w + val s * 2 ^ (-45 : ℤ))| ≤ 2 ^ (-50 : ℤ) * |v| ∧
      |val z| ≤ 2 ^ (129 : ℤ) := by
  intro z
  have hwv : |val w| ≤ 2 * |v| := by
    have := abs_sub_abs_le_abs_sub (val w) v
    have h2 : (2 : ℝ) ^ (-47 : ℤ) * |v| ≤ |v| :=
      mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
    linarith only [this, h2, hrel]
  have hsc : |val s * val c45| = |val w| * 2 ^ (-45 : ℤ) := by
    rw [abs_mul, hsw, c45_spec.2, abs_of_pos (a := (2 : ℝ) ^ (-45 : ℤ)) (by positivity)]
  have hsc1 : |val s * val c45| ≤ 2 ^ (83 : ℤ) := by
    rw [hsc]
    calc |val w| * 2 ^ (-45 : ℤ) ≤ 2 ^ (128 : ℤ) * 2 ^ (-45 : ℤ) :=
          mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = _ := by rw [← zpow_add₀ (by norm_num)]; norm_num
  obtain ⟨pf, pe⟩ := F64.mulM_err m hs c45_spec.1 (hsc1.trans (by
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  set p := ExecFloat.Binary.mul s c45 m
  have eta : (2 : ℝ) * F64.η ≤ 2 ^ (-700 : ℤ) := by
    unfold F64.η
    rw [show (-700 : ℤ) = 374 + -1074 by norm_num, zpow_add₀ (by norm_num),
      show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub_one₀ (by norm_num)]
    have h1 : (1 : ℝ) ≤ 2 ^ (374 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) by positivity)
    linarith only [h2]
  have eta1 : (2 : ℝ) ^ (-700 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have htiny : (2 : ℝ) ^ (-700 : ℤ) ≤ 2 ^ (-200 : ℤ) * |v| := by
    rw [show (-700 : ℤ) = -200 + -500 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hu : (2 : ℝ) * F64.u = 2 ^ (-52 : ℤ) := by unfold F64.u; norm_num
  rw [hu] at pe
  have hsc2 : |val s * val c45| ≤ 2 ^ (-44 : ℤ) * |v| := by
    rw [hsc, show (2 : ℝ) ^ (-44 : ℤ) = 2 * 2 ^ (-45 : ℤ) by norm_num]
    have := mul_le_mul_of_nonneg_right hwv (show (0 : ℝ) ≤ 2 ^ (-45 : ℤ) by positivity)
    linarith only [this]
  have pe' : |val p - val s * val c45| ≤ 2 ^ (-95 : ℤ) * |v| := by
    refine pe.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hsc2 (show (0 : ℝ) ≤ 2 ^ (-52 : ℤ) by positivity)
    have h2 := abs_nonneg v
    have e1 : (2 : ℝ) ^ (-52 : ℤ) * (2 ^ (-44 : ℤ) * |v|) = 2 ^ (-96 : ℤ) * |v| := by
      rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
    have e2 : (2 : ℝ) ^ (-95 : ℤ) = 2 ^ (-96 : ℤ) + 2 ^ (-96 : ℤ) := by norm_num
    have e3 : (2 : ℝ) ^ (-200 : ℤ) * |v| ≤ 2 ^ (-96 : ℤ) * |v| :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h2
    rw [e2, add_mul]
    linarith only [h1, e1, e3, eta, htiny]
  have hp : |val p| ≤ 2 ^ (-43 : ℤ) * |v| := by
    have h1 := abs_sub_abs_le_abs_sub (val p) (val s * val c45)
    have h2 : (2 : ℝ) ^ (-95 : ℤ) * |v| ≤ 2 ^ (-44 : ℤ) * |v| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have e : (2 : ℝ) ^ (-43 : ℤ) = 2 ^ (-44 : ℤ) + 2 ^ (-44 : ℤ) := by norm_num
    rw [e, add_mul]
    linarith only [h1, h2, hsc2, pe']
  have hwp : |val w + val p| ≤ 3 * |v| := by
    have h2 : (2 : ℝ) ^ (-43 : ℤ) * |v| ≤ |v| :=
      mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
    linarith only [abs_add_le (val w) (val p), hwv, hp, h2]
  have hwp1 : |val w + val p| ≤ 2 ^ (128 : ℤ) + 2 ^ (100 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (val p) (val s * val c45)
    have h2 : |val p - val s * val c45| ≤ 2 ^ (90 : ℤ) := by
      refine pe.trans ?_
      have h3 := mul_le_mul_of_nonneg_left hsc1 (show (0 : ℝ) ≤ 2 ^ (-52 : ℤ) by positivity)
      have h4 : (2 : ℝ) ^ (-52 : ℤ) * 2 ^ (83 : ℤ) = 2 ^ (31 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; norm_num
      have h5 : (2 : ℝ) ^ (31 : ℤ) + 1 ≤ 2 ^ (90 : ℤ) := by norm_num
      linarith only [h3, h4, h5, eta.trans eta1]
    have h6 : (2 : ℝ) ^ (90 : ℤ) + 2 ^ (83 : ℤ) ≤ 2 ^ (100 : ℤ) := by norm_num
    linarith only [abs_add_le (val w) (val p), hbig, h1, h2, h6, hsc1]
  have h129 : (2 : ℝ) ^ (128 : ℤ) + 2 ^ (100 : ℤ) ≤ 2 ^ (129 : ℤ) := by norm_num
  obtain ⟨zf, ze⟩ := F64.addM_err m hw pf (hwp1.trans (h129.trans
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  rw [hu] at ze
  have h3 : 2 * F64.η ≤ 2 ^ (-200 : ℤ) * |v| := eta.trans htiny
  have h4 : (2 : ℝ) ^ (-200 : ℤ) * |v| ≤ 2 ^ (-96 : ℤ) * |v| :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (abs_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hwp (show (0 : ℝ) ≤ 2 ^ (-52 : ℤ) by positivity)
  have e : (2 : ℝ) ^ (-50 : ℤ) =
      2 ^ (-52 : ℤ) * 3 + 2 ^ (-95 : ℤ) + 2 ^ (-96 : ℤ) +
        (2 ^ (-50 : ℤ) - 2 ^ (-52 : ℤ) * 3 - 2 ^ (-95 : ℤ) - 2 ^ (-96 : ℤ)) := by ring
  have h6 : (0 : ℝ) ≤ (2 ^ (-50 : ℤ) - 2 ^ (-52 : ℤ) * 3 - 2 ^ (-95 : ℤ) - 2 ^ (-96 : ℤ)) * |v| :=
    mul_nonneg (by norm_num) (abs_nonneg _)
  have he : |val z - (val w + val s * 2 ^ (-45 : ℤ))| ≤ 2 ^ (-50 : ℤ) * |v| := by
    rw [← c45_spec.2]
    have t := abs_sub_le (val z) (val w + val p) (val w + val s * val c45)
    rw [show val w + val p - (val w + val s * val c45) = val p - val s * val c45 by ring] at t
    rw [e]
    simp only [add_mul]
    linarith only [t, ze, pe', h3, h4, h5, h6]
  refine ⟨zf, he, ?_⟩
  have t1 := abs_sub_abs_le_abs_sub (val z) (val w + val p)
  have t2 := abs_add_le (val w) (val p)
  have hp1 : |val p| ≤ 2 ^ (90 : ℤ) := by
    have t3 := abs_sub_abs_le_abs_sub (val p) (val s * val c45)
    have h2 : |val p - val s * val c45| ≤ 2 ^ (80 : ℤ) := by
      refine pe.trans ?_
      have h7 := mul_le_mul_of_nonneg_left hsc1 (show (0 : ℝ) ≤ 2 ^ (-52 : ℤ) by positivity)
      have h8 : (2 : ℝ) ^ (-52 : ℤ) * 2 ^ (83 : ℤ) + 1 ≤ 2 ^ (80 : ℤ) := by norm_num
      linarith only [h7, h8, eta.trans eta1]
    have h9 : (2 : ℝ) ^ (80 : ℤ) + 2 ^ (83 : ℤ) ≤ 2 ^ (90 : ℤ) := by norm_num
    linarith only [t3, h2, h9, hsc1]
  have h10 : |val z - (val w + val p)| ≤ 2 ^ (100 : ℤ) := by
    refine ze.trans ?_
    have h7 := mul_le_mul_of_nonneg_left hwp1 (show (0 : ℝ) ≤ 2 ^ (-52 : ℤ) by positivity)
    have h8 : (2 : ℝ) ^ (-52 : ℤ) * (2 ^ (128 : ℤ) + 2 ^ (100 : ℤ)) + 1 ≤
        2 ^ (100 : ℤ) := by norm_num
    linarith only [h7, h8, eta.trans eta1]
  have h11 : (2 : ℝ) ^ (128 : ℤ) + 2 ^ (90 : ℤ) + 2 ^ (100 : ℤ) ≤ 2 ^ (129 : ℤ) := by norm_num
  linarith only [t1, t2, hp1, h10, hbig, h11]

private def wT : ℕ := 0x47efffffdfff8000

private theorem wT_val : F64.wordAbs wT = 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) - 2 ^ (90 : ℤ) := by
  unfold F64.wordAbs wT; norm_num

private theorem wT1_val : F64.wordAbs (wT + 1) =
    2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) - 2 ^ (90 : ℤ) + 2 ^ (75 : ℤ) := by
  unfold F64.wordAbs wT; norm_num

private theorem signWord (n : ℕ) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n >>> 32).setWidth 32 &&& 0x80000000#32 ||| 0x7f800000#32).toNat =
      if 2 ^ 63 ≤ n then 0xff800000 else 0x7f800000 := by
  have h : (BitVec.ofNat 64 n >>> 32).setWidth 32 &&& 0x80000000#32 =
      if 2 ^ 63 ≤ n then 0x80000000#32 else 0#32 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow,
      show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow]
    have ht : ((n / 2 ^ 32) % 2 ^ 32).testBit 31 = decide (2 ^ 63 ≤ n) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      exact decide_eq_decide.2 (by omega)
    rw [ht]
    by_cases c : 2 ^ 63 ≤ n
    · rw [ite_eq_left c, decide_eq_true c]; rfl
    · rw [ite_eq_right c, decide_eq_false c]; rfl
  rw [h]
  split_ifs <;> rfl

private theorem fin32_zero : ∀ b : Bool, Close32 (ExecFloat.Binary.ofNatBits
    (if b then 0x80000000 else 0)) 0 0 := by
  intro b
  refine .inl ?_
  have h : F32.Fin32 (ExecFloat.Binary.ofNatBits (if b then 0x80000000 else 0)) ∧
      F32.val (ExecFloat.Binary.ofNatBits (if b then 0x80000000 else 0)) = 0 := by
    have f : F32.Fin32 (ExecFloat.Binary.ofNatBits (if b then 0x80000000 else 0)) := by
      cases b <;> decide
    exact ⟨f, (F32.val_word_sign _ f).2.2.2 (by cases b <;> decide)⟩
  refine ⟨h.1, ?_⟩
  rw [h.2, sub_zero, abs_zero, zpow_zero, one_mul]
  exact ulp32_nonneg 0

/-- **The rounding is faithful** in binary32: `w` within `2^-47` of `v`, relatively. -/
theorem near32_close {m : Mode} (hm : m.Dir) {w : Binary64} {v : ℝ}
    (hw : Rel w v (2 ^ (-47 : ℤ))) (hv : v = 0 ∨ (2 : ℝ) ^ (-500 : ℤ) ≤ |v|) :
    Close32 (near32M m (dirM m) w) v 0 := by
  obtain ⟨hf, hrel⟩ := hw
  rcases hv with rfl | hv
  · have h0 : val w = 0 := by simpa using hrel
    have z := near32_zero hm
    rcases eq_zero64 hf h0 with rfl | rfl
    · rw [show (zero64 : Binary64) = ExecFloat.Binary.ofNatBits 0 from rfl, z.1]
      exact fin32_zero false
    · rw [show (nzero64 : Binary64) = ExecFloat.Binary.ofNatBits 0x8000000000000000 from rfl, z.2]
      exact fin32_zero true
  have hv0 : 0 < |v| := lt_of_lt_of_le (by positivity) hv
  have h47 : (2 : ℝ) ^ (-47 : ℤ) = 1 / 140737488355328 := by norm_num
  rw [h47] at hrel
  have hcmp := Mathri.Expm1.abs_cmp hf (c := wT) (by unfold wT; norm_num) wT_val
  have hcmp1 := Mathri.Expm1.abs_cmp hf (c := wT + 1) (by unfold wT; norm_num) wT1_val
  have hsub := abs_sub_abs_le_abs_sub (val w) v
  have hsub' := abs_sub_abs_le_abs_sub v (val w)
  rw [abs_sub_comm] at hsub'
  have e128 : (2 : ℝ) ^ (128 : ℤ) = 340282366920938463463374607431768211456 := by norm_num
  have e104 : (2 : ℝ) ^ (104 : ℤ) = 20282409603651670423947251286016 := by norm_num
  have e90 : (2 : ℝ) ^ (90 : ℤ) = 1237940039285380274899124224 := by norm_num
  have e75 : (2 : ℝ) ^ (75 : ℤ) = 37778931862957161709568 := by norm_num
  rw [near32M_eq, F64.word64_abs_toNat, show (0x47efffffdfff8000#64).toNat = wT from rfl]
  split_ifs with c
  · have hlo := hcmp.2 (by omega)
    rw [e128, e104, e90] at hlo
    have hvbig : 340282345000000000000000000000000000000 ≤ |v| := by
      linarith only [hsub, hrel, hlo]
    have hul : (2 : ℝ) ^ (104 : ℤ) ≤ F32.ulp v :=
      F32.ulp_ge_pow (E := 127) (le_trans (by norm_num) hvbig)
    rw [e104] at hul
    refine .inr ⟨?_, ?_⟩
    · have hsg := F64.val_word_sign w hf
      have hw0 : val w ≠ 0 := by
        intro h; rw [h, abs_zero] at hlo; norm_num at hlo
      unfold infOf32
      congr 1
      rw [signWord _ (F64.toNatBits_lt64 w)]
      have hr := (abs_le.1 hrel)
      rcases lt_or_gt_of_ne (abs_pos.1 hv0) with h | h
      · have hneg : val w < 0 := by
          rw [abs_of_neg h] at hr; linarith only [hr.2, h]
        rw [ite_eq_left h, ite_eq_left]
        by_contra d
        exact absurd (hsg.1 (by omega)) (not_le.2 hneg)
      · have hpos : 0 < val w := by
          rw [abs_of_pos h] at hr; linarith only [hr.1, h]
        rw [ite_eq_right (not_lt.2 h.le), ite_eq_right]
        intro d
        exact absurd (hsg.2.1 d) (not_le.2 hpos)
    · rw [zpow_zero, one_mul]
      unfold max32
      linarith only [hvbig, hul]
  have hhi := hcmp1.1 (by omega)
  rw [e128, e104, e90, e75] at hhi
  have hwb : |val w| ≤ 2 ^ (128 : ℤ) := by rw [e128]; linarith only [hhi]
  have hs : Fin64 (nudge m (dirM m) w) ∧ |val (nudge m (dirM m) w)| = |val w| := by
    have a : Fin64 (absW w) ∧ |val (absW w)| = |val w| := by
      rw [absW_eq]
      exact ⟨F64.abs_fin hf, by rw [F64.val_abs hf, abs_abs]⟩
    rcases hm with rfl | rfl | rfl
    · rw [nudge_down]; exact a
    · rw [nudge_up]
      exact ⟨F64.neg_fin a.1, by rw [F64.val_neg a.1, abs_neg, a.2]⟩
    · rw [nudge_tz]; exact ⟨hf, rfl⟩
  have hrel47 : |val w - v| ≤ 2 ^ (-47 : ℤ) * |v| := by rw [h47]; exact hrel
  obtain ⟨zf, ze, -⟩ := moved (m := m) hf hs.1 hs.2 hrel47 hv hwb
  set z := ExecFloat.Binary.add w (ExecFloat.Binary.mul (nudge m (dirM m) w) c45 m) m
  have h45 : (2 : ℝ) ^ (-45 : ℤ) = 1 / 35184372088832 := by norm_num
  have h50 : (2 : ℝ) ^ (-50 : ℤ) = 1 / 1125899906842624 := by norm_num
  rw [h45, h50] at ze
  have hz := abs_le.1 ze
  have hr := abs_le.1 hrel
  have hsw := hs.2
  have hwlo : |v| * (1 - 1 / 140737488355328) ≤ |val w| := by linarith only [hsub', hrel]
  have hwhi : |val w| ≤ |v| * (1 + 1 / 140737488355328) := by linarith only [hsub, hrel]
  have hzmax : |val z| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]
    have t1 := abs_sub_abs_le_abs_sub (val z)
      (val w + val (nudge m (dirM m) w) * (1 / 35184372088832))
    have t2 := abs_add_le (val w) (val (nudge m (dirM m) w) * (1 / 35184372088832))
    rw [abs_mul, hsw, abs_of_pos (a := (1 : ℝ) / 35184372088832) (by norm_num)] at t2
    have : |v| ≤ 2 * |val w| := by linarith only [hwlo, hv0]
    refine le_trans (b := 340282346638528859811704183484516925440 - 1) ?_ (by norm_num)
    linarith only [t1, t2, ze, hhi, this]
  obtain ⟨rf, rv⟩ := F32.rndM_roundAt m zf hzmax
  refine .inl ⟨rf, ?_⟩
  rw [rv, zpow_zero, one_mul]
  have e43 : (2 : ℝ) ^ (-43 : ℤ) = 1 / 8796093022208 := by norm_num
  have down : val (nudge m (dirM m) w) = |val w| → v ≤ val z ∧
      val z - v ≤ 2 ^ (-43 : ℤ) * |v| := by
    intro e
    rw [e] at hz
    rw [e43]
    constructor <;> linarith only [hz.1, hz.2, hr.1, hr.2, hwlo, hwhi, hv0]
  have up : val (nudge m (dirM m) w) = -|val w| → val z ≤ v ∧
      v - val z ≤ 2 ^ (-43 : ℤ) * |v| := by
    intro e
    rw [e] at hz
    rw [e43]
    constructor <;> linarith only [hz.1, hz.2, hr.1, hr.2, hwlo, hwhi, hv0]
  have a : val (absW w) = |val w| := by rw [absW_eq, F64.val_abs hf]
  have af : Fin64 (absW w) := by rw [absW_eq]; exact F64.abs_fin hf
  rcases hm with rfl | rfl | rfl
  · obtain ⟨d1, d2⟩ := down (by rw [nudge_down, a])
    exact close_down d1 d2
  · obtain ⟨d1, d2⟩ := up (by rw [nudge_up, F64.val_neg af, a])
    exact close_up d1 d2
  · rcases lt_or_gt_of_ne (abs_pos.1 hv0) with h | h
    · have hneg : val w < 0 := by
        rw [abs_of_neg h] at hr; linarith only [hr.2, h]
      obtain ⟨d1, d2⟩ := up (by rw [nudge_tz, abs_of_neg hneg, neg_neg])
      rw [tz_up (d1.trans h.le)]
      exact close_up d1 d2
    · have hpos : 0 < val w := by
        rw [abs_of_pos h] at hr; linarith only [hr.1, h]
      obtain ⟨d1, d2⟩ := down (by rw [nudge_tz, abs_of_pos hpos])
      rw [tz_down (h.le.trans d1)]
      exact close_down d1 d2

/-- A result beyond binary32, from a value `v` beyond it and the exact `r` beyond `v`. -/
theorem near32_big {m : Mode} {w : Binary64} {v r : ℝ} (hw : Rel w v (1 / 4))
    (hv : (2 : ℝ) ^ 130 ≤ |v|) (hr : |v| ≤ |r|) (hs : 0 < v * r) :
    Close32 (near32M m (dirM m) w) r 0 := by
  obtain ⟨hf, hrel⟩ := hw
  have h130 : (2 : ℝ) ^ 130 = 1361129467683753853853498429727072845824 := by norm_num
  rw [h130] at hv
  have hsub := abs_sub_abs_le_abs_sub v (val w)
  rw [abs_sub_comm] at hsub
  have hbig : 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) - 2 ^ (90 : ℤ) + 2 ^ (75 : ℤ) ≤ |val w| := by
    have e : (2 : ℝ) ^ (128 : ℤ) - 2 ^ (104 : ℤ) - 2 ^ (90 : ℤ) + 2 ^ (75 : ℤ) ≤
        1000000000000000000000000000000000000000 := by norm_num
    linarith only [e, hsub, hrel, hv]
  have hcmp1 := Mathri.Expm1.abs_cmp hf (c := wT + 1) (by unfold wT; norm_num) wT1_val
  have c : wT < ExecFloat.Binary.toNatBits w % 2 ^ 63 := by
    by_contra c
    have := hcmp1.1 (by omega)
    linarith only [this, hbig]
  rw [near32M_eq, F64.word64_abs_toNat, show (0x47efffffdfff8000#64).toNat = wT from rfl,
    ite_eq_left c]
  have hu := ulp32_nonneg r
  refine .inr ⟨?_, by rw [zpow_zero, one_mul]; unfold max32; linarith only [hv, hr, hu]⟩
  have hsg := F64.val_word_sign w hf
  have hw0 : val w ≠ 0 := by
    intro h; rw [h, abs_zero] at hbig; norm_num at hbig
  have hr' := abs_le.1 hrel
  unfold infOf32
  congr 1
  rw [signWord _ (F64.toNatBits_lt64 w)]
  rcases le_or_gt 0 r with h0 | h0
  · have hv0 : 0 < v := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h0
      linarith only [this, hs]
    have hpos : 0 < val w := by
      rw [abs_of_pos hv0] at hr'; linarith only [hr'.1, hv0]
    rw [ite_eq_right (not_lt.2 h0), ite_eq_right]
    intro d
    exact absurd (hsg.2.1 d) (not_le.2 hpos)
  · have hv0 : v < 0 := by
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hc) h0.le
      linarith only [this, hs]
    have hneg : val w < 0 := by
      rw [abs_of_neg hv0] at hr'; linarith only [hr'.2, hv0]
    rw [ite_eq_left h0, ite_eq_left]
    by_contra d
    exact absurd (hsg.1 (by omega)) (not_le.2 hneg)

/-- A product of two faithful values, in the mode. -/
theorem relM_mul (m : Mode) {a b : Binary64} {v w : ℝ} (ha : Rel a v ud) (hb : Rel b w ud)
    (h : v * w = 0 ∨ ((2 : ℝ) ^ (-600 : ℤ) ≤ |v * w| ∧ |v * w| ≤ 2 ^ (400 : ℤ))) :
    Rel (ExecFloat.Binary.mul a b m) (v * w) (2 ^ (-47 : ℤ)) := by
  obtain ⟨fa, ea⟩ := ha
  obtain ⟨fb, eb⟩ := hb
  rcases h with h | ⟨h1, h2⟩
  · have h0 : val a * val b = 0 := by
      rcases mul_eq_zero.1 h with h | h <;> subst h
      · rw [abs_zero, mul_zero, sub_zero] at ea
        rw [abs_nonpos_iff.1 ea, zero_mul]
      · rw [abs_zero, mul_zero, sub_zero] at eb
        rw [abs_nonpos_iff.1 eb, mul_zero]
    obtain ⟨f, e⟩ := F64.mulM_exact m fa fb (by rw [h0, abs_zero]; positivity)
      (by rw [h0]; exact F64.onGrid_zero)
    refine ⟨f, ?_⟩
    rw [e, h0, h, sub_zero, abs_zero, mul_zero]
  have e1 : val a * val b - v * w = (val a - v) * w + v * (val b - w) + (val a - v) * (val b - w) := by
    ring
  have t : |val a * val b - v * w| ≤ (2 * ud + ud * ud) * |v * w| := by
    rw [e1, abs_mul v w]
    have p1 : |(val a - v) * w| ≤ ud * |v| * |w| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right ea (abs_nonneg _)
    have p2 : |v * (val b - w)| ≤ |v| * (ud * |w|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left eb (abs_nonneg _)
    have p3 : |(val a - v) * (val b - w)| ≤ ud * |v| * (ud * |w|) := by
      rw [abs_mul]; exact mul_le_mul ea eb (abs_nonneg _) (by positivity)
    have q := abs_add_le ((val a - v) * w + v * (val b - w)) ((val a - v) * (val b - w))
    have q' := abs_add_le ((val a - v) * w) (v * (val b - w))
    have e2 : (2 * ud + ud * ud) * (|v| * |w|) =
        ud * |v| * |w| + |v| * (ud * |w|) + ud * |v| * (ud * |w|) := by ring
    rw [e2]
    linarith only [q, q', p1, p2, p3]
  have hbnd : |val a * val b| ≤ 2 * |v * w| := by
    have h3 := abs_sub_abs_le_abs_sub (val a * val b) (v * w)
    have h4 : (2 * ud + ud * ud) * |v * w| ≤ 1 * |v * w| :=
      mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _)
    linarith only [h3, h4, t]
  obtain ⟨f, e⟩ := F64.mulM_err m fa fb (hbnd.trans (by
    calc 2 * |v * w| ≤ 2 * 2 ^ (400 : ℤ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ _ := by rw [← zpow_one_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  have hu : (2 : ℝ) * F64.u = ud := by unfold F64.u ud; norm_num
  rw [hu] at e
  have eta : 2 * F64.η ≤ ud * |v * w| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ud by positivity))
    unfold F64.η ud
    rw [← zpow_add₀ (by norm_num), ← zpow_one_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e' : ud * |val a * val b| ≤ ud * (2 * |v * w|) :=
    mul_le_mul_of_nonneg_left hbnd (by positivity)
  have k : (2 * ud + ud + 2 * ud + ud * ud) * |v * w| ≤ 2 ^ (-47 : ℤ) * |v * w| :=
    mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _)
  have tri := abs_sub_le (val (ExecFloat.Binary.mul a b m)) (val a * val b) (v * w)
  have e3 : (2 * ud + ud + 2 * ud + ud * ud) * |v * w| =
      ud * (2 * |v * w|) + ud * |v * w| + (2 * ud + ud * ud) * |v * w| := by ring
  linarith only [tri, e, t, e', eta, k, e3]

end Mathri.Complex
