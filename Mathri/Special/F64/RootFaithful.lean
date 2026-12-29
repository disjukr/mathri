/-
`RN(√w)` is faithful to `√S` for `w = RN(v)` with `v` within `S/2^100` of `S ≥ 2^-902`
(`cathetus`, `hypot3`): the argument of `Mathri.Hypot.F64.p0Ker_spec`, free of its two squares.
-/
module

public import Mathri.F64.EFT
public import Mathri.F64.Scale
public import Mathri.F64.Next
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Special.RootFaithful

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Half-ulp rounding error bound from `ulp_spec` / `round_nearest`. -/
theorem roundAt_sub_le_half_ulp {z : ℝ} (hz : z ≠ 0) {E : ℤ} (hE : -1021 ≤ E)
    (h : |z| < 2 ^ E) : |Model.roundAt fmt z - z| ≤ 2 ^ (E - 54) := by
  have hu := ulp_le_of_lt hz hE h
  have hle : |Model.roundAt fmt z - z| ≤ ulp z / 2 := by
    obtain ⟨c, hc, huc, hlt, -⟩ := ulp_spec z
    -- nearest integer multiple of `2^c`
    set k : ℤ := round (z / 2 ^ c)
    have hk : |z / 2 ^ c - k| ≤ 1 / 2 := abs_sub_round _
    have hmul : |((k : ℝ) * 2 ^ c) - z| ≤ 2 ^ c / 2 := by
      have hp : (0 : ℝ) < 2 ^ c := two_zpow_pos c
      have : ((k : ℝ) * 2 ^ c) - z = -(z / 2 ^ c - k) * 2 ^ c := by field_simp; ring
      rw [this, abs_mul, abs_neg, abs_of_pos hp]
      have := mul_le_mul_of_nonneg_right hk hp.le
      linarith only [this]
    have hkb : |k| ≤ 2 ^ 53 := by
      have hp : (0 : ℝ) < 2 ^ c := two_zpow_pos c
      have hdiv : |z / 2 ^ c| < 2 ^ 53 := by
        rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
        have : (2 : ℝ) ^ (c + 53) = 2 ^ 53 * 2 ^ c := by
          rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
        linarith only [hlt, this]
      have h1 : |(k : ℝ)| < 2 ^ 53 + 1 := by
        have := abs_sub_abs_le_abs_sub (k : ℝ) (z / 2 ^ c)
        rw [abs_sub_comm] at this
        linarith only [this, hk, hdiv]
      have h1' : |k| < 2 ^ 53 + 1 := by exact_mod_cast h1
      omega
    have hg : OnGrid ((k : ℝ) * 2 ^ c) := onGrid_of_int_le k c hkb hc
    have := (round_nearest hg z).trans hmul
    rwa [huc]
  have : (2 : ℝ) ^ (E - 54) = 2 ^ (E - 53) / 2 := by
    rw [show (E - 53 : ℤ) = (E - 54) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  linarith only [hle, hu, this]

/-- `√s` is not far below `h`. -/
private theorem p0_low {S h sv : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S) (hs0 : 0 ≤ sv)
    (hsv_lo : S * (1 - 2 / 2 ^ 53) ≤ sv) : 199 / 100 * h ≤ Real.sqrt sv + h := by
  have hsv_s_lo : h * (1 - 2 / 2 ^ 53) ≤ Real.sqrt sv := by
    by_contra hlt3; push Not at hlt3
    have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt3
    rw [Real.mul_self_sqrt hs0] at h1
    have h2 : (h * (1 - 2 / 2 ^ 53)) * (h * (1 - 2 / 2 ^ 53)) ≤ S * (1 - 2 / 2 ^ 53) := by
      rw [← hhS, sq]; nlinarith only [mul_pos hh0 hh0]
    linarith only [h1, h2, hsv_lo]
  linarith only [hsv_s_lo, hh0]

/-- A distance of squares as one of the roots. -/
private theorem p0_diff {S h sv D : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S) (hs0 : 0 ≤ sv)
    (hsum_lo : 199 / 100 * h ≤ Real.sqrt sv + h) (hdiff : |sv - S| ≤ D) :
    |Real.sqrt sv - h| * (199 / 100 * h) ≤ D := by
  have hid : (Real.sqrt sv - h) * (Real.sqrt sv + h) = sv - S := by
    have hsq := Real.sq_sqrt hs0; linear_combination hsq - hhS
  calc |Real.sqrt sv - h| * (199 / 100 * h)
      ≤ |Real.sqrt sv - h| * (Real.sqrt sv + h) := mul_le_mul_of_nonneg_left hsum_lo (abs_nonneg _)
    _ = |sv - S| := by rw [← hid, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hh0.le)]
    _ ≤ D := hdiff

/-- The binade of `h`: `2^52·P ≤ h < 2^53·P` for the unit `P = 2^c`. -/
private theorem p0_unit {h : ℝ} (hh0 : 0 < h) (hhlo : (2 : ℝ) ^ (-460 : ℤ) < h) :
    ∃ c : ℤ, -512 ≤ c ∧ ulp h = 2 ^ c ∧ h < 2 ^ 53 * 2 ^ c := by
  obtain ⟨c, hc, huc, hlt, hE⟩ := ulp_spec h
  rw [abs_of_pos hh0] at hlt
  refine ⟨c, ?_, huc, ?_⟩
  · have := hE (-460) (by rw [abs_of_pos hh0]; exact hhlo.le); omega
  · rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), add_comm]; exact hlt

/-- Case 1: `h` is not near the top of its binade. -/
private theorem p0_case1 {S h sv P : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S) (hP : 0 < P)
    (hmid : h ≤ 19 / 10 * (2 ^ 52 * P))
    (hmul : |Real.sqrt sv - h| * (199 / 100 * h) ≤ 101 / 100 / 2 ^ 53 * S) :
    |Real.sqrt sv - h| ≤ P / 2 := by
  by_contra hgt; push Not at hgt
  have h1 := mul_lt_mul_of_pos_right hgt (show 0 < 199 / 100 * h by positivity)
  have h2 : 101 / 100 / 2 ^ 53 * h ≤ 199 / 100 * (P / 2) := by linarith only [hmid, hP]
  have h3 := mul_le_mul_of_nonneg_right h2 hh0.le
  rw [← hhS, sq] at hmul
  linarith only [h1, h3, hmul]

/-- Case 2: near the top, but `s` in the binade below `2^106·P²`. -/
private theorem p0_case2 {h sv P : ℝ} (hh0 : 0 < h) (hP : 0 < P) (hmid : 19 / 10 * (2 ^ 52 * P) < h)
    (hmul : |Real.sqrt sv - h| * (199 / 100 * h) ≤ 101 / 100 * (2 ^ 52 * (P * P))) :
    |Real.sqrt sv - h| ≤ P / 2 := by
  by_contra hgt; push Not at hgt
  have h1 := mul_lt_mul_of_pos_right hgt (show 0 < 199 / 100 * h by positivity)
  have h2 : P / 2 * (199 / 100 * (19 / 10 * (2 ^ 52 * P))) < P / 2 * (199 / 100 * h) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hmid (by norm_num)) (by positivity)
  linarith only [h1, h2, hmul, mul_pos hP hP]

/-- Case 3: `r + e` just above a power of four rounds to it. -/
private theorem p0_pow {z sv : ℝ} {c : ℤ} (hc_lo : -512 ≤ c) (vs : sv = Model.roundAt fmt z)
    (hzlt : (2 : ℝ) ^ (2 * c + 106) ≤ z) (hz_ub : z ≤ (2 : ℝ) ^ (2 * c + 106) * (1 + 1 / 2 ^ 100)) :
    sv = 2 ^ (2 * c + 106) := by
  have hz_pos : 0 < z := (two_zpow_pos _).trans_le hzlt
  have hclose : |z - 2 ^ (2 * c + 106)| ≤ 2 ^ (2 * c + 106) / 2 ^ 100 := by
    rw [abs_of_nonneg (by linarith only [hzlt])]; linarith only [hz_ub]
  have hge_s : (2 : ℝ) ^ (2 * c + 106) ≤ sv := by
    have hg : OnGrid ((2 : ℝ) ^ (2 * c + 106)) := by
      simpa using onGrid_of_int 1 (2 * c + 106) (by norm_num) (by omega)
    rw [vs, ← roundAt_of_onGrid hg]
    exact Model.roundAt_mono fmt hzlt
  have hrs := roundAt_sub_le_half_ulp hz_pos.ne' (E := 2 * c + 107) (by omega) (by
    rw [abs_of_pos hz_pos]
    have : (2 : ℝ) ^ (2 * c + 107) = 2 * 2 ^ (2 * c + 106) := by
      rw [show (2 * c + 107 : ℤ) = (2 * c + 106) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
    linarith only [hz_ub, this, two_zpow_pos (2 * c + 106)])
  rw [← vs, show (2 * c + 107 - 54 : ℤ) = 2 * c + 53 by ring] at hrs
  have hge := hge_s
  have hgrid := onGrid_roundAt z
  rw [← vs] at hgrid
  obtain ⟨k, hk⟩ := exists_int_of_le hgrid (2 * c + 106) (by
    rw [abs_of_pos (lt_of_lt_of_le (two_zpow_pos _) hge)]; exact hge)
  have hk_ge : (2 ^ 52 : ℤ) ≤ k := by
    have h1 : (2 : ℝ) ^ (2 * c + 106) = (2 ^ 52 : ℝ) * 2 ^ (2 * c + 106 - 52) := by
      rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [hk, h1] at hge
    have : (2 ^ 52 : ℝ) ≤ (k : ℝ) := le_of_mul_le_mul_right hge (two_zpow_pos _)
    exact_mod_cast this
  have hk_le : k ≤ 2 ^ 52 := by
    have h1 : sv < 2 ^ (2 * c + 106) + 2 ^ (2 * c + 54) := by
      have hrs' := abs_le.1 hrs
      have ha : (2 : ℝ) ^ (2 * c + 53) = 2 ^ (2 * c + 54) / 2 := by
        rw [show (2 * c + 54 : ℤ) = (2 * c + 53) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
      have hb : (2 : ℝ) ^ (2 * c + 106) / 2 ^ 100 = 2 ^ (2 * c + 6) := by
        rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num, ← zpow_sub₀ (by norm_num)]; congr 1; ring
      have hc' : (2 : ℝ) ^ (2 * c + 6) < 2 ^ (2 * c + 53) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
      linarith only [hrs'.2, hclose, abs_le.1 hclose, ha, hb, hc']
    have h2 : (2 : ℝ) ^ (2 * c + 106) + 2 ^ (2 * c + 54) = ((2 ^ 52 + 1 : ℤ) : ℝ) * 2 ^ (2 * c + 106 - 52) := by
      have h52 : ((2 ^ 52 + 1 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) + 1 := by norm_num
      rw [h52, show (2 * c + 106 - 52 : ℤ) = 2 * c + 54 by ring,
        add_mul, ← zpow_add₀ (by norm_num), one_mul]
      congr 2; ring
    rw [hk, h2] at h1
    have : (k : ℝ) < (2 ^ 52 + 1 : ℤ) := lt_of_mul_lt_mul_right h1 (two_zpow_pos _).le
    have : k < 2 ^ 52 + 1 := by exact_mod_cast this
    omega
  have hkeq : k = 2 ^ 52 := by omega
  rw [hk, hkeq, show ((2 ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

/-- Case 3: `h` is within half a unit of the power of two. -/
private theorem p0_case3 {S h P : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S) (hP : 0 < P)
    (hS_ge : 2 ^ 106 * (P * P) ≤ S * (1 + 1 / 2 ^ 100)) : 2 ^ 53 * P - P / 2 ≤ h := by
  by_contra hlt4; push Not at hlt4
  have h1 := mul_self_lt_mul_self hh0.le hlt4
  rw [← sq h, hhS] at h1
  have := mul_pos hP hP
  linarith only [h1, hS_ge, this]

set_option maxRecDepth 8000 in
/-- **`√w` is faithful.** -/
theorem faithful_sqrt {w : Binary64} {v S : ℝ} (fw : Fin64 w) (vw : val w = Model.roundAt fmt v)
    (bre : |v - S| ≤ S / 2 ^ 100) (hS0 : (2 : ℝ) ^ (-902 : ℤ) ≤ S) :
    Fin64 (ExecFloat.Binary.sqrt w) ∧
      val (ExecFloat.Binary.sqrt w) = Model.roundAt fmt (Real.sqrt (val w)) ∧ 0 ≤ val w ∧
      |val (ExecFloat.Binary.sqrt w) - Real.sqrt S| ≤ ulp (Real.sqrt S) := by
  have hSp : 0 < S := lt_of_lt_of_le (two_zpow_pos _) hS0
  obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt S := ⟨_, rfl⟩
  rw [← hh]
  have hh0 : 0 < h := hh ▸ Real.sqrt_pos.2 hSp
  have hhS : h ^ 2 = S := hh ▸ Real.sq_sqrt hSp.le
  have hhlo : (2 : ℝ) ^ (-460 : ℤ) < h := by
    rw [hh]
    refine Real.lt_sqrt_of_sq_lt (lt_of_lt_of_le ?_ hS0)
    rw [← zpow_natCast, ← zpow_mul]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have hηS : η ≤ S / 2 ^ 110 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hS0 (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 110 = 2 ^ (110 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have bre' := abs_le.1 bre
  have hv0 : 0 < v := by linarith only [bre'.1, hSp]
  have rs := round_err v
  rw [← vw, abs_of_pos hv0, show u = 1 / 2 ^ 53 by norm_num [u]] at rs
  have hdiff : |val w - S| ≤ 101 / 100 / 2 ^ 53 * S := by
    have := abs_sub_le (val w) v S
    linarith only [this, rs, bre, bre'.2, hηS, hSp]
  have hsv_lo : S * (1 - 2 / 2 ^ 53) ≤ val w := by linarith only [(abs_le.1 hdiff).1, hSp]
  have hs0 : 0 ≤ val w := by linarith only [hsv_lo, hSp]
  have fsq := sqrt_fin fw hs0
  have vsq := sqrt_val fw hs0
  refine ⟨fsq, vsq, hs0, ?_⟩
  rw [vsq]
  have hsum_lo := p0_low hh0 hhS hs0 hsv_lo
  obtain ⟨c, hc_lo, huc, hlt⟩ := p0_unit hh0 hhlo
  have hP := two_zpow_pos c
  have e106 : (2 : ℝ) ^ (2 * c + 106) = 2 ^ 106 * (2 ^ c * 2 ^ c) := by
    rw [show (2 : ℝ) ^ 106 = 2 ^ (106 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hS_ub : S < 2 ^ 106 * (2 ^ c * 2 ^ c) := by
    have := mul_lt_mul'' hlt hlt hh0.le hh0.le
    rw [← hhS, sq]; linarith only [this]
  by_cases hmid : h ≤ 19 / 10 * (2 ^ 52 * 2 ^ c)
  · refine faithful ?_
    rw [huc]
    exact p0_case1 hh0 hhS hP hmid (p0_diff hh0 hhS hs0 hsum_lo hdiff)
  push Not at hmid
  by_cases hzlt : v < 2 ^ (2 * c + 106)
  · refine faithful ?_
    rw [huc]
    have hrs := roundAt_sub_le_half_ulp hv0.ne' (E := 2 * c + 106) (by omega)
      (by rw [abs_of_pos hv0]; exact hzlt)
    rw [← vw, show (2 : ℝ) ^ (2 * c + 106 - 54) = 2 ^ 52 * (2 ^ c * 2 ^ c) by
      rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num)]; congr 1; ring] at hrs
    refine p0_case2 hh0 hP hmid (p0_diff hh0 hhS hs0 hsum_lo ?_)
    have := abs_sub_le (val w) v S
    linarith only [this, hrs, bre, hS_ub, mul_pos hP hP]
  push Not at hzlt
  rw [p0_pow hc_lo vw hzlt (by rw [e106]; linarith only [bre'.2, hS_ub]),
    show (2 : ℝ) ^ (2 * c + 106) = (2 ^ (c + 53)) ^ 2 by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring,
    Real.sqrt_sq (two_zpow_pos _).le,
    roundAt_of_onGrid (by simpa using onGrid_of_int 1 (c + 53) (by norm_num) (by omega)), huc,
    show (2 : ℝ) ^ (c + 53) = 2 ^ 53 * 2 ^ c by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), add_comm],
    abs_of_pos (by linarith only [hlt])]
  have := p0_case3 hh0 hhS hP (by rw [← e106]; linarith only [hzlt, bre'.2])
  linarith only [this, hP]

end Mathri.Special.RootFaithful
