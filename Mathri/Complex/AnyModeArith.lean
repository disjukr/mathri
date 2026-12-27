/-
What the complex programs of the directed modes share. The real functions of `RealsM` behind a test for
tiny arguments, where the argument or `1` is the value to a relative `2^-55`: the results are then within
`2^-52` of the exact values, relatively, at every finite argument, and exact at zero.
-/
module

public import Mathri.Complex.RealsM
public import Mathri.Complex.Basic
public import Mathri.Complex.Word
public import Mathri.Complex.Err
public import Mathri.IR.Mode
import Mathri.Complex.Sinh.Rel
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.Real.HypTiny

@[expose] public section

namespace Mathri.Complex

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val ulp)

/-- `2^-52`: what a faithful result and a directed rounding err by, relatively. -/
noncomputable abbrev ud : ℝ := 2 ^ (-52 : ℤ)

theorem ud_eq : ud = 1 / 4503599627370496 := by unfold ud; norm_num

/-! ## The guards -/

/-- `|a| < 2^-27`, by the word. -/
def tinyE {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .bool :=
  .ult (mag64 a) (.word 0x3e40000000000000#64)

/-- An odd real function `f`, with `x` itself for tiny `x`. -/
def gOdd (f : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (tinyE (v# 0)) (v# 0) (call1 f (v# 0))⟩

/-- An even real function `f` of value `1` at `0`, with `1` for tiny `x`. -/
def gEven (f : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (tinyE (v# 0)) (.f64 0x3ff0000000000000) (call1 f (v# 0))⟩

def Tiny (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
    0x3e40000000000000

instance (x : Binary64) : Decidable (Tiny x) := by unfold Tiny; infer_instance

theorem gOdd_runM (f : Fn1D) (n : String) (m : Mode) (x : Binary64) :
    (gOdd f n).runM m x = if Tiny x then x else f.runM m x := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]
  rfl

theorem gEven_runM (f : Fn1D) (n : String) (m : Mode) (x : Binary64) :
    (gEven f n).runM m x =
      if Tiny x then (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)
      else f.runM m x := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]
  rfl

theorem tiny_iff {x : Binary64} (hx : Fin64 x) :
    (Tiny x → |val x| < 2 ^ (-27 : ℤ)) ∧ (¬ Tiny x → 2 ^ (-27 : ℤ) ≤ |val x|) := by
  have h := Mathri.Expm1.abs_cmp hx (c := 0x3e40000000000000) (by norm_num)
    (show F64.wordAbs 0x3e40000000000000 = 2 ^ (-27 : ℤ) by unfold F64.wordAbs; norm_num)
  unfold Tiny
  rw [F64.word64_abs_toNat]
  exact h

/-- An ulp of a normal value is at most `2^-52` of it. -/
theorem ulp_le_rel {v : ℝ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) : ulp v ≤ ud * |v| := by
  have hv : v ≠ 0 := by
    rintro rfl; rw [abs_zero] at h; exact absurd h (not_le.2 (by positivity))
  obtain ⟨E, h1, h2⟩ := F64.exists_binade hv
  have hE : -1022 ≤ E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt h2)
    omega
  refine (F64.ulp_le_of_lt hv (E := E + 1) (by omega) h2).trans ?_
  unfold ud
  rw [show E + 1 - 53 = -52 + E by ring, zpow_add₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem Faith.rel {w : Binary64} {v : ℝ} (h : Faith w v) (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) :
    Rel w v ud := ⟨h.1, h.2.trans (ulp_le_rel hv)⟩

private theorem nml61 {v : ℝ} (h : (2 : ℝ) ^ (-61 : ℤ) ≤ |v|) : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h

private theorem sq_tiny {t : ℝ} (h1 : |t| < 2 ^ (-27 : ℤ)) : |t| ^ 2 ≤ 1 / 2 ^ 54 := by
  have h : |t| ≤ 1 / 2 ^ 27 := h1.le.trans (by norm_num)
  calc |t| ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by norm_num

private theorem one_spec : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem cube {t : ℝ} (h1 : |t| < 2 ^ (-27 : ℤ)) : |t| ^ 3 ≤ 1 / 2 ^ 54 * |t| := by
  rw [show |t| ^ 3 = |t| ^ 2 * |t| by ring]
  exact mul_le_mul_of_nonneg_right (sq_tiny h1) (abs_nonneg _)

section

variable {f : Fn1D} {n : String} {m : Mode} {x : Binary64} (hx : Fin64 x)
include hx

theorem rel_gsin_of (h : Faith (f.runM m x) (Real.sin (val x))) :
    Rel ((gOdd f n).runM m x) (Real.sin (val x)) ud := by
  rw [gOdd_runM]
  split_ifs with c
  · have ht := (tiny_iff hx).1 c
    refine ⟨hx, ?_⟩
    by_cases h0 : val x = 0
    · rw [h0]; simp
    have h3 := sin_tiny h0
    have h4 := cube ht
    have := abs_nonneg (val x)
    rw [ud_eq]
    linarith only [h3.1, h3.2, h4, this]
  · have ht := (tiny_iff hx).2 c
    refine h.rel (nml61 ?_)
    have h60 : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| :=
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ht
    have := sin_lower64 hx (e := -60) le_rfl h60
    rwa [show (-60 : ℤ) - 1 = -61 by norm_num] at this

theorem rel_gcos_of (h : Faith (f.runM m x) (Real.cos (val x))) :
    Rel ((gEven f n).runM m x) (Real.cos (val x)) ud := by
  rw [gEven_runM]
  split_ifs with c
  · have ht := (tiny_iff hx).1 c
    refine ⟨one_spec.1, ?_⟩
    rw [one_spec.2]
    have h2 := sq_tiny ht
    rw [sq_abs] at h2
    have h3 := Real.one_sub_sq_div_two_le_cos (x := val x)
    have h4 := Real.cos_le_one (val x)
    rw [abs_of_nonneg (by linarith only [h4]), abs_of_nonneg (by linarith only [h3, h2]), ud_eq]
    linarith only [h2, h3, h4]
  · exact h.rel (nml61 (cos_lower64 hx))

theorem rel_gsinh_of (h : Faith (f.runM m x) (Real.sinh (val x))) :
    Rel ((gOdd f n).runM m x) (Real.sinh (val x)) ud := by
  rw [gOdd_runM]
  have hge := abs_le_abs_sinh (val x)
  split_ifs with c
  · have ht := (tiny_iff hx).1 c
    refine ⟨hx, ?_⟩
    by_cases h0 : val x = 0
    · rw [h0]; simp
    have hs : |val x - Real.sinh (val x)| ≤ |val x| ^ 3 / 2 := by
      have key : ∀ a : ℝ, 0 < a → a < 2 ^ (-27 : ℤ) → a ≤ Real.sinh a ∧
          Real.sinh a ≤ a + a ^ 3 / 2 := fun a ha hb => by
        have := Mathri.Real.sinh_tiny ha (lt_of_lt_of_le hb (by norm_num))
        exact ⟨this.1.le, this.2⟩
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [abs_of_neg h] at ht ⊢
        obtain ⟨k1, k2⟩ := key (-val x) (by linarith only [h]) ht
        rw [Real.sinh_neg] at k1 k2
        rw [abs_le]; constructor <;> linarith only [k1, k2]
      · rw [abs_of_pos h] at ht ⊢
        obtain ⟨k1, k2⟩ := key (val x) h ht
        rw [abs_le]; constructor <;> linarith only [k1, k2]
    have h4 := cube ht
    have := abs_nonneg (val x)
    rw [ud_eq]
    linarith only [hs, h4, hge, this]
  · have ht := (tiny_iff hx).2 c
    refine h.rel (nml61 ?_)
    exact ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ht).trans hge

end

section

variable {f : Fn1D} {n : String} {m : Mode} (hm : m.Dir) {x : Binary64} (hx : Fin64 x)
include hm hx

theorem rel_gsin (h : FaithM f Real.sin fun _ => True) :
    Rel ((gOdd f n).runM m x) (Real.sin (val x)) ud := rel_gsin_of hx (h m hm x hx trivial)

theorem rel_gcos (h : FaithM f Real.cos fun _ => True) :
    Rel ((gEven f n).runM m x) (Real.cos (val x)) ud := rel_gcos_of hx (h m hm x hx trivial)

theorem rel_gsinh (h : FaithM f Real.sinh fun t => |Real.sinh t| < 2 ^ 1024)
    (hr : |Real.sinh (val x)| < 2 ^ 1024) :
    Rel ((gOdd f n).runM m x) (Real.sinh (val x)) ud := rel_gsinh_of hx (h m hm x hx hr)

theorem rel_gcosh (h : FaithM f Real.cosh fun t => Real.cosh t < 2 ^ 1024)
    (hr : Real.cosh (val x) < 2 ^ 1024) :
    Rel ((gEven f n).runM m x) (Real.cosh (val x)) ud := by
  rw [gEven_runM]
  split_ifs with c
  · have ht := (tiny_iff hx).1 c
    refine ⟨one_spec.1, ?_⟩
    rw [one_spec.2]
    have h2 := sq_tiny ht
    rw [sq_abs] at h2
    have h3 := Real.one_le_cosh (val x)
    have h4 : Real.cosh (val x) ≤ 1 + val x ^ 2 := by
      have hx1 : |val x| ≤ 1 := ht.le.trans (by norm_num)
      have p := Real.abs_exp_sub_one_sub_id_le hx1
      have q := Real.abs_exp_sub_one_sub_id_le (x := -val x) (by rwa [abs_neg])
      rw [neg_sq] at q
      rw [Real.cosh_eq]
      linarith only [(abs_le.1 p).2, (abs_le.1 q).2]
    rw [abs_of_nonpos (by linarith only [h3]), abs_of_pos (Real.cosh_pos _), ud_eq]
    linarith only [h2, h3, h4]
  · refine (h m hm x hx hr).rel (nml61 ?_)
    rw [abs_of_pos (Real.cosh_pos _)]
    have h1 : (2 : ℝ) ^ (-61 : ℤ) ≤ 1 := by norm_num
    exact h1.trans (Real.one_le_cosh _)

end

/-- At zero the guards give `x` and `1`. -/
theorem gOdd_zero (f : Fn1D) (n : String) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : val x = 0) : (gOdd f n).runM m x = x := by
  rw [gOdd_runM, ite_eq_left]
  by_contra c
  have := (tiny_iff hx).2 c
  rw [h0, abs_zero] at this
  exact absurd this (not_le.2 (by positivity))

theorem gEven_zero (f : Fn1D) (n : String) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : val x = 0) : Fin64 ((gEven f n).runM m x) ∧ val ((gEven f n).runM m x) = 1 := by
  rw [gEven_runM, ite_eq_left]
  · exact one_spec
  by_contra c
  have := (tiny_iff hx).2 c
  rw [h0, abs_zero] at this
  exact absurd this (not_le.2 (by positivity))

end Mathri.Complex

namespace Mathri.Complex.Sinh

open Mathri.IR

/- The real functions of `csinh`, `ccosh` and their kin, behind the guards. -/
def gsin (R : RealsM) : Fn1D := gOdd R.sin "mathri_c_gsin"
def gcos (R : RealsM) : Fn1D := gEven R.cos "mathri_c_gcos"
def gsinh (R : RealsM) : Fn1D := gOdd R.sinh "mathri_c_gsinh"
def gcosh (R : RealsM) : Fn1D := gEven R.cosh "mathri_c_gcosh"

end Mathri.Complex.Sinh
