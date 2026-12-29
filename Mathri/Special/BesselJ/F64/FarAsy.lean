/-
The far path of the binary64 `j0`, `j1`, `y0`, `y1` on its asymptotic form: `√(2/π)` as a pair, and `farX` within one ulp of the
function where the certificate `asyD` bounds the form.
-/
module

public import Mathri.Special.BesselJ.F64.FarX
public import Mathri.Special.BesselJ.F64.FarData
public import Mathri.Special.BesselJ.Asym64
public import Mathri.Special.BesselJ.F64.Cert.AsyF
import Mathri.Real.PiBounds
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.Poly Mathri.Special.BesselJ Mathri.Special.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 FloatLib.Floats

/-- `√(2/π)`. -/
def cH : Binary64 := ExecFloat.Binary.ofNatBits 0x3fe9884533d43651
def cL : Binary64 := ExecFloat.Binary.ofNatBits 0xbc8cbc0d30ebfd15

theorem cH_ok : Fin64 cH ∧ Fin64 cL ∧ |val cH + val cL - √(2 / Real.pi)| ≤ 1 / 2 ^ 90 ∧ |val cL| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f0, v0⟩ := of_decodes (w := 0x3fe9884533d43651) (q := (0x19884533d43651 / 2 ^ 53 : ℚ)) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbc8cbc0d30ebfd15) (q := (-0x1cbc0d30ebfd15 / 2 ^ 107 : ℚ)) (by decide +kernel)
  obtain ⟨p0, p1⟩ := Mathri.Real.pi_mem96
  have hπ := Real.pi_pos
  unfold cH cL
  rw [v0, v1]
  refine ⟨f0, f1, ?_, by norm_num⟩
  rw [abs_le]
  constructor
  · have h : √(2 / Real.pi) ≤ 0x19884533d43651 / 2 ^ 53 - 0x1cbc0d30ebfd15 / 2 ^ 107 + 1 / 2 ^ 90 := by
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ hπ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left p0 (by positivity))
      norm_num
    push_cast; linarith only [h]
  · have h : 0x19884533d43651 / 2 ^ 53 - 0x1cbc0d30ebfd15 / 2 ^ 107 - 1 / 2 ^ 90 ≤ √(2 / Real.pi) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hπ]
      refine le_trans (mul_le_mul_of_nonneg_left p1 (by positivity)) ?_
      norm_num
    push_cast; linarith only [h]

/-- **`farX` on a form** of the amplitude `β/2^Db` and the phase `ψ`: `T` is `sin` or `cos` up to the shift `off·π/128`. -/
theorem farX_asy (b : Bool) {D : FarC} {A : ℝ} (O : FarCOK D √(2 / Real.pi) A) {off : ℕ} {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x)
    (hk : farI off x % 128 ≠ 0) {G S0 E1 E2 : ℝ} (e1 : E1 ≤ 1 / 2 ^ 69) (e2 : E2 ≤ 1 / 2 ^ 73)
    (hS : S0 = Real.sin (val x + phi D.p0 D.pl D.ph (32 / val x) + off * Real.pi / 128)) (hβ : 1 / 2 ≤ amp D.bt (32 / val x))
    (h : |G - √(2 / (Real.pi * val x)) * (amp D.bt (32 / val x) * S0)| ≤ √(2 / (Real.pi * val x)) * (E1 * |S0| + E2)) :
    Fin64 (farX b D off x) ∧ |val (farX b D off x) - G| ≤ ulp G := by
  have x0 : 0 < val x := by linarith only [hx]
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_le_four
  refine farX_spec b O (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_le_one.2 ?_) fx hx hk fun S eS hS7 => ?_
  · rw [le_div_iff₀ Real.pi_pos]; linarith only [hπ']
  · rw [div_le_one Real.pi_pos]; linarith only [hπ]
  rw [← hS] at eS
  subst eS
  rw [← div_div, Real.sqrt_div' _ x0.le] at h
  set q := √(2 / Real.pi) / √(val x)
  have q0 : 0 ≤ q := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [mul_assoc]
  refine h.trans ?_
  rw [show 1 / 2 ^ 63 * (q * amp D.bt (32 / val x) * |S|) = q * (1 / 2 ^ 63 * (amp D.bt (32 / val x) * |S|)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ q0
  have a1 := mul_le_mul_of_nonneg_right e1 (abs_nonneg S)
  have a2 := mul_le_mul_of_nonneg_right hβ (abs_nonneg S)
  linarith only [a1, a2, e2, hS7]

/-- The amplitude is about `1`. -/
theorem amp_ge {D : FarC} {C A : ℝ} (O : FarCOK D C A) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 8 / 11) : 1 / 2 ≤ amp D.bt t := by
  have tt0 := mul_nonneg t0.le t0.le
  have tt : t * t ≤ (8 / 11) ^ 2 := by rw [pow_two]; exact mul_le_mul t1 t1 t0.le (by norm_num)
  have q := (abs_pvF_le (h := t * t) (by rw [abs_of_nonneg tt0]; exact tt.trans (by norm_num)) (fls D.bt)).trans O.hA
  have m := mul_le_mul tt q (abs_nonneg _) (by norm_num)
  have n := O.hA2
  rw [← abs_of_nonneg tt0, ← abs_mul, abs_of_nonneg tt0] at m
  have := (abs_le.1 (m.trans n)).1
  unfold amp; linarith only [this]

/-- The constants of `j0`, `y0` and of `j1`, `y1`. -/
def far0 : FarC := ⟨cH, cL, ExecFloat.Binary.ofNatBits FarData.c00, ExecFloat.Binary.ofNatBits FarData.cl0, FarData.ph0, FarData.bt0⟩
def far1 : FarC := ⟨cH, cL, ExecFloat.Binary.ofNatBits FarData.c01, ExecFloat.Binary.ofNatBits FarData.cl1, FarData.ph1, FarData.bt1⟩

theorem far0_ok : FarCOK far0 √(2 / Real.pi) (15 / 2 ^ 16) := by
  obtain ⟨f0, f1, h0, h1⟩ := cH_ok
  obtain ⟨-, v0⟩ := of_decodes (w := FarData.c00) (q := (-1 / 256 : ℚ)) (by decide +kernel)
  obtain ⟨g, -, l⟩ := wordsOK_spec FarData.bt0_ok
  have h : l1 FarData.bt0Z * 2 ^ 16 ≤ 15 * 2 ^ 101 := by decide +kernel
  refine ⟨f0, f1, h0, h1, FarData.phOK0, ?_, by decide, g, ?_, by norm_num, by norm_num⟩
  · show |val (ExecFloat.Binary.ofNatBits FarData.c00 : Binary64)| ≤ _
    rw [v0]; norm_num
  · have h' : (l1 FarData.bt0Z : ℝ) * 2 ^ 16 ≤ 15 * 2 ^ 101 := by exact_mod_cast h
    show absF (fls FarData.bt0) ≤ _
    rw [le_div_iff₀ (by norm_num)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 101)
    rw [← mul_assoc, l, mul_comm _ (15 : ℝ)]; exact h'

/-- The phase and the amplitude are those of the certificate. -/
theorem far0_form (x : ℝ) : phi far0.p0 far0.pl far0.ph (32 / x) = ph 56 Cert.AsyF.p0 x ∧
    amp far0.bt (32 / x) = ev Cert.AsyF.b0 ((1 / x) ^ 2) / 2 ^ 55 := by
  obtain ⟨-, v0⟩ := of_decodes (w := FarData.c00) (q := (-1 / 256 : ℚ)) (by decide +kernel)
  obtain ⟨-, v1⟩ := of_decodes (w := FarData.cl0) (q := (0 / 1 : ℚ)) (by decide +kernel)
  have p := (wordsOK_spec FarData.ph0_ok).2.1 (32 / x * (32 / x))
  have b := (wordsOK_spec FarData.bt0_ok).2.1 (32 / x * (32 / x))
  rw [show 32 / x = 32 * (1 / x) by ring] at p b ⊢
  constructor
  · show 32 * (1 / x) * (val (ExecFloat.Binary.ofNatBits FarData.c00 : Binary64) + val (ExecFloat.Binary.ofNatBits FarData.cl0 : Binary64)) +
      32 * (1 / x) * (32 * (1 / x) * (32 * (1 / x))) * pvF (fls FarData.ph0) (32 * (1 / x) * (32 * (1 / x))) = odd Cert.AsyF.p0 (1 / x) / 2 ^ 56
    rw [v0, v1, odd]
    simp only [FarData.ph0Z, Cert.AsyF.p0, ev] at p ⊢
    push_cast at p ⊢
    linear_combination (32 * (1 / x) * (32 * (1 / x) * (32 * (1 / x))) / 2 ^ 104) * p
  · show 1 + 32 * (1 / x) * (32 * (1 / x)) * pvF (fls FarData.bt0) (32 * (1 / x) * (32 * (1 / x))) = _
    simp only [FarData.bt0Z, Cert.AsyF.b0, ev] at b ⊢
    push_cast at b ⊢
    linear_combination (32 * (1 / x) * (32 * (1 / x)) / 2 ^ 101) * b

theorem far1_ok : FarCOK far1 √(2 / Real.pi) (15 / 2 ^ 16) := by
  obtain ⟨f0, f1, h0, h1⟩ := cH_ok
  obtain ⟨-, v0⟩ := of_decodes (w := FarData.c01) (q := (3 / 256 : ℚ)) (by decide +kernel)
  obtain ⟨g, -, l⟩ := wordsOK_spec FarData.bt1_ok
  have h : l1 FarData.bt1Z * 2 ^ 16 ≤ 15 * 2 ^ 100 := by decide +kernel
  refine ⟨f0, f1, h0, h1, FarData.phOK1, ?_, by decide, g, ?_, by norm_num, by norm_num⟩
  · show |val (ExecFloat.Binary.ofNatBits FarData.c01 : Binary64)| ≤ _
    rw [v0]; norm_num
  · have h' : (l1 FarData.bt1Z : ℝ) * 2 ^ 16 ≤ 15 * 2 ^ 100 := by exact_mod_cast h
    show absF (fls FarData.bt1) ≤ _
    rw [le_div_iff₀ (by norm_num)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 100)
    rw [← mul_assoc, l, mul_comm _ (15 : ℝ)]; exact h'

/-- The phase and the amplitude are those of the certificate. -/
theorem far1_form (x : ℝ) : phi far1.p0 far1.pl far1.ph (32 / x) = ph 52 Cert.AsyF.p1 x ∧
    amp far1.bt (32 / x) = ev Cert.AsyF.b1 ((1 / x) ^ 2) / 2 ^ 55 := by
  obtain ⟨-, v0⟩ := of_decodes (w := FarData.c01) (q := (3 / 256 : ℚ)) (by decide +kernel)
  obtain ⟨-, v1⟩ := of_decodes (w := FarData.cl1) (q := (0 / 1 : ℚ)) (by decide +kernel)
  have p := (wordsOK_spec FarData.ph1_ok).2.1 (32 / x * (32 / x))
  have b := (wordsOK_spec FarData.bt1_ok).2.1 (32 / x * (32 / x))
  rw [show 32 / x = 32 * (1 / x) by ring] at p b ⊢
  constructor
  · show 32 * (1 / x) * (val (ExecFloat.Binary.ofNatBits FarData.c01 : Binary64) + val (ExecFloat.Binary.ofNatBits FarData.cl1 : Binary64)) +
      32 * (1 / x) * (32 * (1 / x) * (32 * (1 / x))) * pvF (fls FarData.ph1) (32 * (1 / x) * (32 * (1 / x))) = odd Cert.AsyF.p1 (1 / x) / 2 ^ 52
    rw [v0, v1, odd]
    simp only [FarData.ph1Z, Cert.AsyF.p1, ev] at p ⊢
    push_cast at p ⊢
    linear_combination (32 * (1 / x) * (32 * (1 / x) * (32 * (1 / x))) / 2 ^ 108) * p
  · show 1 + 32 * (1 / x) * (32 * (1 / x)) * pvF (fls FarData.bt1) (32 * (1 / x) * (32 * (1 / x))) = _
    simp only [FarData.bt1Z, Cert.AsyF.b1, ev] at b ⊢
    push_cast at b ⊢
    linear_combination (32 * (1 / x) * (32 * (1 / x)) / 2 ^ 100) * b

/-- **The fast path of `j0`.** -/
theorem j0_far (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI 32 x % 128 ≠ 0) :
    Fin64 (farX b far0 32 x) ∧ |val (farX b far0 32 x) - jR 0 (val x)| ≤ ulp (jR 0 (val x)) := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨e1, e2⟩ := far0_form (val x)
  have hx' : 1 / val x ≤ 2 * (13101380734168716 : ℕ) / 2 ^ 60 := by
    refine (one_div_le_one_div_of_le (by norm_num) hx).trans ?_; norm_num
  have h := (asyD_spec Cert.AsyF.ok0 (by norm_num) x0 hx').1
  rw [← e1, ← e2] at h
  have H := amp_ge far0_ok (t := 32 / val x) (by positivity) (by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx])
  refine farX_asy b far0_ok fx hx hk (S0 := Real.cos (val x + phi far0.p0 far0.pl far0.ph (32 / val x) - (2 * (0 : ℕ) + 1) * Real.pi / 4))
    (E1 := 1 / 2 ^ 69) (E2 := 1 / 2 ^ 73) le_rfl le_rfl ?_ H (by push_cast at h ⊢; exact h)
  rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring

/-- **The fast path of `j1`.** -/
theorem j1_far (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI 224 x % 128 ≠ 0) :
    Fin64 (farX b far1 224 x) ∧ |val (farX b far1 224 x) - jR 1 (val x)| ≤ ulp (jR 1 (val x)) := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨e1, e2⟩ := far1_form (val x)
  have hx' : 1 / val x ≤ 2 * (13101380734168716 : ℕ) / 2 ^ 60 := by
    refine (one_div_le_one_div_of_le (by norm_num) hx).trans ?_; norm_num
  have h := (asyD_spec Cert.AsyF.ok1 (by norm_num) x0 hx').1
  rw [← e1, ← e2] at h
  have H := amp_ge far1_ok (t := 32 / val x) (by positivity) (by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx])
  refine farX_asy b far1_ok fx hx hk (S0 := Real.cos (val x + phi far1.p0 far1.pl far1.ph (32 / val x) - (2 * (1 : ℕ) + 1) * Real.pi / 4))
    (E1 := 1 / 2 ^ 69) (E2 := 1 / 2 ^ 73) le_rfl le_rfl ?_ H (by push_cast at h ⊢; exact h)
  rw [← Real.sin_add_pi_div_two, ← Real.sin_add_two_pi]; congr 1; push_cast; ring

/-- **The fast path of `y0`.** -/
theorem y0_far (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI 224 x % 128 ≠ 0) :
    Fin64 (farX b far0 224 x) ∧ |val (farX b far0 224 x) - yR 0 (val x)| ≤ ulp (yR 0 (val x)) := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨e1, e2⟩ := far0_form (val x)
  have hx' : 1 / val x ≤ 2 * (13101380734168716 : ℕ) / 2 ^ 60 := by
    refine (one_div_le_one_div_of_le (by norm_num) hx).trans ?_; norm_num
  have h := (asyD_spec Cert.AsyF.ok0 (by norm_num) x0 hx').2
  rw [← e1, ← e2] at h
  have H := amp_ge far0_ok (t := 32 / val x) (by positivity) (by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx])
  refine farX_asy b far0_ok fx hx hk (S0 := Real.sin (val x + phi far0.p0 far0.pl far0.ph (32 / val x) - (2 * (0 : ℕ) + 1) * Real.pi / 4))
    (E1 := 1 / 2 ^ 69) (E2 := 1 / 2 ^ 73) le_rfl le_rfl ?_ H (by push_cast at h ⊢; exact h)
  rw [← Real.sin_add_two_pi]; congr 1; push_cast; ring

/-- **The fast path of `y1`.** -/
theorem y1_far (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI 160 x % 128 ≠ 0) :
    Fin64 (farX b far1 160 x) ∧ |val (farX b far1 160 x) - yR 1 (val x)| ≤ ulp (yR 1 (val x)) := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨e1, e2⟩ := far1_form (val x)
  have hx' : 1 / val x ≤ 2 * (13101380734168716 : ℕ) / 2 ^ 60 := by
    refine (one_div_le_one_div_of_le (by norm_num) hx).trans ?_; norm_num
  have h := (asyD_spec Cert.AsyF.ok1 (by norm_num) x0 hx').2
  rw [← e1, ← e2] at h
  have H := amp_ge far1_ok (t := 32 / val x) (by positivity) (by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx])
  refine farX_asy b far1_ok fx hx hk (S0 := Real.sin (val x + phi far1.p0 far1.pl far1.ph (32 / val x) - (2 * (1 : ℕ) + 1) * Real.pi / 4))
    (E1 := 1 / 2 ^ 69) (E2 := 1 / 2 ^ 73) le_rfl le_rfl ?_ H (by push_cast at h ⊢; exact h)
  rw [← Real.sin_add_two_pi]; congr 1; push_cast; ring

end Mathri.Special.BesselJ.F64
