/-
The cores of the binary64 `asind` and `acosd` around the kernel `Mathri.Special.ArcDeg.F64.akD`, in degrees: within
one ulp (`asinD_ok`, `quickAcosD_spec`). The arms are those of `Mathri.Atanpi.asinpiArcW_ok`; the last rounding is of
`180·v`, `v` near `f = arcsin(x)/π` (`fin_real`):

    asind, a < 1/2; acosd, x ≥ 1/2:   |v - f| ≤ 3.142·(0.69·2^-56 + 2^-58)·f
    the others, f ≥ 1/6:              |v - f| ≤ 0.69·2^-56 + 2^-95, 180·f ≥ 30 has an ulp of 2^-48 at least
-/
module

public import Mathri.Atanpi.F64.QuickShell
public import Mathri.Special.ArcDeg.F64.AsinKer
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F64.P0.SqRed
import Mathri.Atan.F64.PnShell
import Mathri.Atan.F64.SpecWord
import Mathri.Atanpi.F64.P0.NoFma.ArcKer
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.ArcDeg.F64

open Mathri.Atan hiding wHalf64
open Mathri.F64 Mathri.Atanpi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The last rounding.** -/
private theorem fin_real {v f : ℝ} (hs : 1 / 2 ^ 84 ≤ f)
    (h : (1 / 6 ≤ f ∧ |v - f| ≤ 69 / 100 / 2 ^ 56 + 1 / 2 ^ 95) ∨
      |v - f| ≤ (3142 / 1000 * (69 / 100 / 2 ^ 56 + 1001 / 1000 / 2 ^ 58) + 1 / 2 ^ 60) * f) :
    |Model.roundAt fmt (180 * v) - 180 * f| ≤ ulp (180 * f) := by
  have hf : 0 < f := lt_of_lt_of_le (by positivity) hs
  refine faithful ?_
  have e : |180 * v - 180 * f| = 180 * |v - f| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 180)]
  rw [e]
  have hr := ulp_ge (180 * f)
  rw [abs_of_pos (by linarith only [hf]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hr
  rcases h with ⟨h6, h⟩ | h
  · have := ulp_ge_pow (v := 180 * f) (E := 4) (by
      rw [abs_of_pos (by linarith only [hf])]; norm_num; linarith only [h6])
    rw [show (2 : ℝ) ^ ((4 : ℤ) - 52) = 1 / 2 ^ 48 by norm_num] at this
    linarith only [this, h]
  · linarith only [hr, h, hf]

/-- `w` below `1/2`. -/
private theorem near_lo {a : Binary64} (fa : Fin64 a) (h0 : 0 < val a) (h1 : val a < 1 / 2) :
    ArcNear (arcW a) (val a) 1 := by
  have hlo := (arc_lo_iff fa).2 h1
  obtain ⟨fw, w0, w1, ew, -⟩ := sq_wA fa h0.le h1
  have e : arcW a = a * a := by unfold arcW; rw [hlo]; rfl
  rw [e]
  refine ⟨fw, h0, h1.le, by norm_num, le_rfl, ew.trans ?_, w0, w1⟩
  have := mul_le_mul h1.le h1.le h0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [abs_of_nonneg (mul_self_nonneg _)]
  linarith only [this]

/-- `w` from `1/2` up: exact. -/
private theorem near_hi {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    ArcNear (arcW a) √((1 - val a) / 2) 0 := by
  have hlo : rkLo a = false := Bool.eq_false_iff.2 fun h => absurd ((arc_lo_iff fa).1 h) (not_lt.2 h0)
  obtain ⟨fw, ew, -⟩ := sq_wB fa h0 h1
  replace ew : val ((d64 wOne64 - a) * d64 wHalf64) = (1 - val a) / 2 := ew
  obtain ⟨z0, z1, zz, -⟩ := arc_hi_z h0 h1
  have e : arcW a = (d64 wOne64 - a) * d64 wHalf64 := by unfold arcW; rw [hlo]; rfl
  rw [e]
  refine ⟨fw, z0, z1, le_rfl, by norm_num, ?_, by rw [ew]; linarith only [h1], ?_⟩
  · rw [ew, zz]; norm_num [div_eq_mul_inv]
  · rw [ew]; linarith only [h0]

section
variable {ker : ArcKer} (hk : ArcKerD ker)
include hk

/-- The arms with `C = 0`: `|M| ≤ 3.142·f`. -/
private theorem arm_rel {w m ml C : Binary64} {z ω M f : ℝ}
    (hw : ArcNear w z ω) (fm : Fin64 m) (fml : Fin64 ml) (fC : Fin64 C) (hM1 : |M| ≤ 1)
    (hm : |val m + val ml - M| ≤ |M| * (1 / 2 ^ 73) + 1 / 2 ^ 190)
    (hml : |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) (hm0 : 1 / 2 ^ 60 ≤ |val m|) (vC : val C = 0)
    (hfe : M * arcS z = f) (h0 : 1 / 2 ^ 32 ≤ f) (hMf : |M| ≤ 3142 / 1000 * f) :
    Fin64 (ker w m ml C) ∧ |val (ker w m ml C) - 180 * f| ≤ ulp (180 * f) := by
  obtain ⟨fy, v, vy, hv⟩ := hk w m ml C z ω M hw fm fml fC hM1 hm hml hm0 (Or.inl vC)
  refine ⟨fy, ?_⟩
  rw [vy]
  have hu : (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 58 := by positivity
  rw [vC, zero_add, hfe] at hv
  have hω := mul_le_mul_of_nonneg_right hw.ω1 hu
  have hω0 := mul_nonneg hw.ω0 hu
  have k1 := mul_le_mul hMf (show 69 / 100 / 2 ^ 56 + ω * (1001 / 1000 / 2 ^ 58) ≤
    69 / 100 / 2 ^ 56 + 1001 / 1000 / 2 ^ 58 by linarith only [hω])
    (by linarith only [hω0]) (by linarith only [h0])
  exact fin_real (le_trans (by norm_num) h0) (Or.inr (by linarith only [hv, k1, h0]))

/-- The arms with `C ≥ 1/2`: `f ≥ 1/6`. -/
private theorem arm_abs {w m ml C : Binary64} {z ω M f : ℝ}
    (hw : ArcNear w z ω) (fm : Fin64 m) (fml : Fin64 ml) (fC : Fin64 C) (hM1 : |M| ≤ 1)
    (hm : |val m + val ml - M| ≤ |M| * (1 / 2 ^ 73) + 1 / 2 ^ 190)
    (hml : |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) (hm0 : 1 / 2 ^ 60 ≤ |val m|)
    (hC : val C = 1 / 2 ∨ val C = 1)
    (hfe : val C + M * arcS z = f) (h0 : 1 / 6 ≤ f)
    (hM : |M| * (69 / 100 / 2 ^ 56 + ω * (1001 / 1000 / 2 ^ 58)) ≤ 69 / 100 / 2 ^ 56) :
    Fin64 (ker w m ml C) ∧ |val (ker w m ml C) - 180 * f| ≤ ulp (180 * f) := by
  obtain ⟨fy, v, vy, hv⟩ := hk w m ml C z ω M hw fm fml fC hM1 hm hml hm0 (Or.inr hC)
  refine ⟨fy, ?_⟩
  rw [vy]
  rw [hfe] at hv
  exact fin_real (le_trans (by norm_num) h0) (Or.inl ⟨h0, by linarith only [hv, hM]⟩)

end

/-- The square root and its correction, with FMA or without. -/
private theorem sqOK (b : Bool) : SqOK (rkMlD b) (1 / 2 ^ 73) := by
  cases b
  · exact sqOK_nofma
  · intro a fa h0 h1
    obtain ⟨g1, g2, g3, g4⟩ := sqOK_fma a fa h0 h1
    refine ⟨g1, g2, g3.trans ?_, g4⟩
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 73 by norm_num)
      (Real.sqrt_nonneg (2 * (1 - val a)))
    linarith only [this]

/-- The square root and its correction against `M = ±2z`. -/
private theorem sqrt_M {mlF : Binary64 → Binary64} (hq : SqOK mlF (1 / 2 ^ 73)) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) {σ : ℝ}
    (hσ : |σ| = 1) {m ml : Binary64} (vm : val m = σ * val (rkM a)) (vl : val ml = σ * val (mlF a)) :
    |σ * (2 * √((1 - val a) / 2))| ≤ 1 ∧
      |val m + val ml - σ * (2 * √((1 - val a) / 2))| ≤
        |σ * (2 * √((1 - val a) / 2))| * (1 / 2 ^ 73) + 1 / 2 ^ 190 ∧
      |val ml| ≤ |σ * (2 * √((1 - val a) / 2))| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190 ∧
      1 / 2 ^ 60 ≤ |val m| := by
  obtain ⟨z0, z1, -, z2⟩ := arc_hi_z h0 h1
  obtain ⟨-, -, g4, g5⟩ := hq a fa h0 h1
  rw [z2] at g4 g5
  have e : |σ * (2 * √((1 - val a) / 2))| = 2 * √((1 - val a) / 2) := by
    rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith only [z0])]
  rw [e, vm, vl]
  refine ⟨by linarith only [z1], ?_, ?_, ?_⟩
  · rw [show σ * val (rkM a) + σ * val (mlF a) - σ * (2 * √((1 - val a) / 2)) =
      σ * (val (rkM a) + val (mlF a) - 2 * √((1 - val a) / 2)) by ring, abs_mul, hσ, one_mul]
    exact g4
  · rw [abs_mul, hσ, one_mul]; exact g5
  · rw [abs_mul, hσ, one_mul]
    obtain ⟨-, -, h54⟩ := sq_wB fa h0 h1
    have hzl : 1 / 2 ^ 27 ≤ √((1 - val a) / 2) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) h54)
    have k1 := (abs_le.1 g4).1
    have k2 := (abs_le.1 g5).2
    refine le_trans ?_ (le_abs_self _)
    linarith only [k1, k2, hzl]

/-- `m = ±a`, without a correction. -/
private theorem lo_M (m : Binary64) :
    |val m + val (d64 wZero64) - val m| ≤ |val m| * (1 / 2 ^ 73) + 1 / 2 ^ 190 ∧
      |val (d64 wZero64)| ≤ |val m| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190 := by
  rw [sp64_zero64.2, add_zero, sub_self, abs_zero]
  constructor <;> positivity

/-- `M·S(z)` is `arcsin(z)/π` times `M/z`. -/
private theorem mul_arcS {z c : ℝ} (hz : 0 < z) : c * z * arcS z = c * (Real.arcsin z / Real.pi) := by
  unfold arcS; field_simp

/-- `arcsin` in degrees, as the kernels have it. -/
noncomputable def asindR (x : ℝ) : ℝ := 180 * asinpiR x

/-- `arccos` in degrees. -/
noncomputable def acosdR (x : ℝ) : ℝ := 180 * acospiR x

private theorem half_v : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := sq_half

/-- **`asind`** on `2^-26 ≤ a < 1`. -/
theorem asinD_ok (b : Bool) :
    QuickCoreOK asindR 0x3e50000000000000#64 0x01a0000000000000#64 (asinpiArcW (rkMlD b) (akD b)) 0 := by
  have hk := akD_ok b
  have hq := sqOK b
  intro a w fa ta h0 h1 va
  rw [zpow_zero, one_mul]
  unfold asindR
  have h0' : 0x3e50000000000000 ≤ w := h0
  have h1' : w < 0x3ff0000000000000 := h1
  have ha0 : 1 / 2 ^ 26 ≤ val a := by
    rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) h0'
  have ha1 : val a < 1 := by rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) h1'
  have hap : 0 < val a := lt_of_lt_of_le (by positivity) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := half_v
  unfold asinpiArcW
  by_cases hlo : val a < 1 / 2
  · rw [(arc_lo_iff fa).2 hlo]
    simp only [↓reduceIte]
    have hm1 : |val a| ≤ 1 := by rw [abs_of_pos hap]; exact ha1.le
    obtain ⟨m1, m2⟩ := lo_M a
    have hl := arc_le_arc hap.le ha1.le
    refine arm_rel hk (near_lo fa hap hlo) fa fz fz hm1 m1 m2
      (by rw [abs_of_pos hap]; linarith only [ha0]) vz (f := asinpiR (val a)) ?_
      ?_ (by rw [abs_of_pos hap]; exact hl)
    · have := mul_arcS (c := 1) hap; rw [one_mul, one_mul] at this; exact this
    · change _ ≤ Real.arcsin (val a) / Real.pi; linarith only [hl, ha0]
  · have h12 := not_lt.1 hlo
    have hf' : rkLo a = false := Bool.eq_false_iff.2 fun h => hlo ((arc_lo_iff fa).1 h)
    rw [hf']
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨g1, g2, -, -⟩ := hq a fa h12 ha1
    obtain ⟨z0, z1, -, -⟩ := arc_hi_z h12 ha1
    obtain ⟨M1, M2, M3, M4⟩ := sqrt_M hq fa h12 ha1 (σ := -1) (by norm_num)
      (m := -rkM a) (ml := -rkMlD b a) (by rw [val_neg g1]; ring) (by rw [val_neg g2]; ring)
    have t := arc_third z1
    have ef : asinpiR (val a) = 1 / 2 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold asinpiR; rw [sq_halve h12 ha1.le]; field_simp
    refine arm_abs hk (near_hi fa h12 ha1) (neg_fin g1) (neg_fin g2) fh M1 M2 M3 M4
      (Or.inl vh) (f := asinpiR (val a)) ?_ (by rw [ef]; linarith only [t]) ?_
    · rw [show -1 * (2 * √((1 - val a) / 2)) = -2 * √((1 - val a) / 2) by ring, mul_arcS z0, vh, ef]; ring
    · rw [zero_mul, add_zero]
      exact mul_le_of_le_one_left (by positivity) M1

/-- **The core of `acosd`** on `2^-55 ≤ |x| < 1`, `a = |x|`. -/
theorem acosD_core (b : Bool) {x a : Binary64} (hx : Fin64 x) (fa : Fin64 a) (hxa : |val x| = val a)
    (ha0 : 1 / 2 ^ 55 ≤ val a) (ha1 : val a < 1) :
    Fin64 (acospiArcW (rkMlD b) (akD b) a x) ∧
      |val (acospiArcW (rkMlD b) (akD b) a x) - acosdR (val x)| ≤ ulp (acosdR (val x)) := by
  have hk := akD_ok b
  have hq := sqOK b
  unfold acosdR
  have hap : 0 < val a := lt_of_lt_of_le (by positivity) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := half_v
  obtain ⟨fo, vo⟩ := Mathri.F64.wOne64_spec
  unfold acospiArcW
  by_cases hlo : val a < 1 / 2
  · rw [(arc_lo_iff fa).2 hlo]
    simp only [↓reduceIte]
    have em : |val (-x)| = val a := by rw [val_neg hx, abs_neg, hxa]
    obtain ⟨m1, m2⟩ := lo_M (-x)
    have t := arc_third hlo.le
    have t0 := arc_nonneg hap.le
    have hodd : val (-x) * arcS (val a) = -(Real.arcsin (val x) / Real.pi) := by
      rw [val_neg hx]
      rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hxa
        rw [hxa, show -val a = -1 * val a by ring, mul_arcS hap]; ring
      · rw [h] at hxa
        rw [show val x = -val a by linarith only [hxa], neg_neg, Real.arcsin_neg]
        have := mul_arcS (c := 1) hap
        rw [one_mul, one_mul] at this
        rw [this]; ring
    have e : val (d64 wHalf64) + val (-x) * arcS (val a) = acospiR (val x) := by
      rw [hodd, vh]; unfold acospiR
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp; ring
    have hb : |Real.arcsin (val x) / Real.pi| ≤ 1 / 6 := by
      rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hxa; rw [hxa, abs_of_nonneg t0]; exact t
      · rw [h] at hxa
        rw [show val x = -val a by linarith only [hxa], Real.arcsin_neg, neg_div, abs_neg,
          abs_of_nonneg t0]; exact t
    have hb' := abs_le.1 hb
    refine arm_abs hk (near_lo fa hap hlo) (neg_fin hx) fz fh (by rw [em]; exact ha1.le) m1 m2
      (by rw [em]; linarith only [ha0]) (Or.inl vh) e (by rw [← e, hodd, vh]; linarith only [hb'.2]) ?_
    rw [em, one_mul]
    have := mul_le_mul_of_nonneg_right hlo.le
      (by positivity : (0 : ℝ) ≤ 69 / 100 / 2 ^ 56 + 1001 / 1000 / 2 ^ 58)
    linarith only [this]
  have h12 := not_lt.1 hlo
  have hf' : rkLo a = false := Bool.eq_false_iff.2 fun h => hlo ((arc_lo_iff fa).1 h)
  rw [hf']
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨g1, g2, -, -⟩ := hq a fa h12 ha1
  obtain ⟨z0, z1, zz, -⟩ := arc_hi_z h12 ha1
  have t := arc_third z1
  have hneg : decide (x < d64 wZero64) = true ↔ val x < 0 := by
    rw [decide_eq_true_iff, lt_iff hx fz, vz]
  by_cases hs : val x < 0
  · rw [hneg.2 hs]
    simp only [↓reduceIte]
    have hxv : val x = -val a := by rw [abs_of_neg hs] at hxa; linarith only [hxa]
    obtain ⟨M1, M2, M3, M4⟩ := sqrt_M hq fa h12 ha1 (σ := -1) (by norm_num)
      (m := -rkM a) (ml := -rkMlD b a) (by rw [val_neg g1]; ring) (by rw [val_neg g2]; ring)
    have ef : acospiR (val x) = 1 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold acospiR
      rw [hxv, Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h12 ha1.le]
      field_simp; ring
    refine arm_abs hk (near_hi fa h12 ha1) (neg_fin g1) (neg_fin g2) fo M1 M2 M3 M4
      (Or.inr vo) (f := acospiR (val x)) ?_ (by rw [ef]; linarith only [t]) ?_
    · rw [show -1 * (2 * √((1 - val a) / 2)) = -2 * √((1 - val a) / 2) by ring, mul_arcS z0, vo, ef]
      ring
    · rw [zero_mul, add_zero]; exact mul_le_of_le_one_left (by positivity) M1
  · rw [Bool.eq_false_iff.2 fun h => hs (hneg.1 h)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hxv : val x = val a := by rw [abs_of_nonneg (not_lt.1 hs)] at hxa; exact hxa
    obtain ⟨M1, M2, M3, M4⟩ := sqrt_M hq fa h12 ha1 (σ := 1) (by norm_num)
      (m := rkM a) (ml := rkMlD b a) (one_mul _).symm (one_mul _).symm
    have ef : acospiR (val x) = 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold acospiR
      rw [hxv, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h12 ha1.le]
      field_simp; ring
    obtain ⟨-, -, h54⟩ := sq_wB fa h12 ha1
    have hzl : 1 / 2 ^ 27 ≤ √((1 - val a) / 2) :=
      Real.le_sqrt_of_sq_le (le_trans (by norm_num) h54)
    have hl := arc_le_arc z0.le (by linarith only [z1])
    refine arm_rel hk (near_hi fa h12 ha1) g1 g2 fz M1 M2 M3 M4 vz (f := acospiR (val x)) ?_
      (by rw [ef]; linarith only [hl, hzl]) ?_
    · rw [one_mul, mul_arcS z0, ef]
    · rw [one_mul, abs_of_pos (by linarith only [z0]), ef]; linarith only [hl]

end Mathri.Special.ArcDeg.F64
