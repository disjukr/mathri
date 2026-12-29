/-
`cjK` of `Mathri.Special.CompEllint3.F64.Step`: `(π/2)/agm(a, b)` for `a ≤ (1 + δ) b`, `δ ≤ 1/20`, within
`(4/10 δ·2^-53 + 2^-62)` relatively (`cjK_ok`).
-/
module

public import Mathri.Special.CompEllint3.F64.EndD
import Mathri.Special.CompEllint3.F64.EndKNd
import Mathri.Special.Real.EllGaussEnd
import Mathri.Real.PiBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {κ δ a b x ε M : ℝ} {pa pb pX : Pair}

/-- **`(π/2)/agm(a, b)`.** -/
theorem cjK_ok (fma : Bool) (ha : Wq κ (5 / 4) pa a) (hb : Wq κ (7 / 2) pb b) (hx : Wq κ (5 / 4) pX ((a + b) / 2)) (k0 : 0 ≤ κ) (hk : κ ≤ 2 ^ 34)
    (ba : b ≤ a) (Mb : Mid 40 b) (hδ : a ≤ (1 + δ) * b) (d1 : δ ≤ 1 / 20) :
    Wp ((4 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 62) * 2 ^ 100) (9 / 8) 42 (cjK fma pa pb pX) (gaussI a b) := by
  have b0 := Mb.pos
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  obtain ⟨ε, hε⟩ : ∃ ε, a = b * (1 + ε) := ⟨a / b - 1, by field_simp; ring⟩
  have e0 : 0 ≤ ε := by
    by_contra c
    have := mul_neg_of_pos_of_neg b0 (not_le.1 c); linarith only [this, hε, ba]
  have e1 : ε ≤ δ := by
    by_contra c
    have := mul_lt_mul_of_pos_left (not_le.1 c) b0; linarith only [this, hε, hδ]
  have δ0 := e0.trans e1
  have lo : 1 / 2 ^ 150 ≤ b := le_trans (by norm_num) Mb.1
  have hi : b ≤ 2 ^ 150 := Mb.2.trans (by norm_num)
  have b200 : 1 / 2 ^ 200 ≤ b := le_trans (by norm_num) lo
  have b200' : b ≤ 2 ^ 200 := hi.trans (by norm_num)
  have i1 : 1 / 2 ^ 200 ≤ 1 / b := one_div_le_one_div_of_le b0 b200'
  have i2 : 1 / b ≤ 2 ^ 200 := by rw [div_le_iff₀ b0]; linarith only [b200, (by norm_num : (1 : ℝ) = 2 ^ 200 * (1 / 2 ^ 200))]
  have E := endE_nd (ρ := δ) (hw := Wp.mono ha le_rfl (by norm_num : (5 / 4 : ℝ) ≤ 5) le_rfl)
    (hq := Wp.mono hb (by linarith only [k0, (by positivity : (0 : ℝ) ≤ 2 ^ 15)] : κ ≤ 2 * κ + 2 ^ 15) (by norm_num : (7 / 2 : ℝ) ≤ 4) (by norm_num : 40 ≤ 80))
    b0 b200 b200' hk hε (abs_le.2 ⟨by linarith only [e0, δ0], e1⟩) (by linarith only [d1])
  have f := nd_half.mul E (A := 1 / 2) (B := δ) (w := b) (e := 16 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 64) (by norm_num) (abs_le.2 ⟨by linarith only [e0, δ0], e1⟩) (one_mul b) b200 b200'
    (by norm_num; linarith only [d1, δ0]) (by norm_num; linarith only [d1, δ0])
  rw [one_div_mul_eq_div] at f
  have hg : (a + b) / 2 = b * (1 + ε / 2) := by rw [hε]; ring
  have E0 : 0 < 1 + ε / 2 := by linarith only [e0]
  have R := pPio2_wp.div fma hx (by norm_num) (hk.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by rw [hg]; positivity)
  have S := gaussI_series b0 ba (by have := mul_le_mul_of_nonneg_right d1 b0.le; linarith only [hδ, this, b0])
  rw [show (a - b) / (a + b) = ε / (2 + ε) by rw [hε]; have : 0 < 2 + ε := by linarith only [e0]
                                              field_simp; ring, hg, ellP_p0T] at S
  rw [hg, show Real.pi / 2 / (b * (1 + ε / 2)) = 1 / b * (Real.pi / 2 / (1 + ε / 2)) by field_simp] at R
  have Rd : pDiv fma pPio2 pX = ((pDiv fma pPio2 pX).1, (pDiv fma pPio2 pX).2) := rfl
  show Wp _ _ _ (pF2 (pDiv fma pPio2 pX).1 (pFm fma (pDiv fma pPio2 pX).1 (_ * p0F fma _) (pDiv fma pPio2 pX).2)) _
  generalize pDiv fma pPio2 pX = rp at *
  have L := fun h1 h2 => endK_nd fma b0 f e0 e1 d1 (r₁ := rp.1) (r₂ := rp.2) h1 R.fl h2
  -- everything times b
  have r1 : 15 / 10 / (1 + ε / 2) ≤ Real.pi / 2 / (1 + ε / 2) := div_le_div_of_nonneg_right (by linarith only [p3]) E0.le
  have r1' : 146 / 100 ≤ 15 / 10 / (1 + ε / 2) := by rw [le_div_iff₀ E0]; linarith only [e1, d1]
  have r2 : Real.pi / 2 / (1 + ε / 2) ≤ 15708 / 10000 := by
    rw [div_le_iff₀ E0]; linarith only [Real.pi_lt_d4.trans_eq (by norm_num : _ = (31416 / 10000 : ℝ)), e0]
  have hq0 : 0 ≤ (ε / (2 + ε)) ^ 2 := by positivity
  have hq1 : (ε / (2 + ε)) ^ 2 ≤ 1 / 1600 := by
    have : ε / (2 + ε) ≤ 1 / 40 := by rw [div_le_iff₀ (by linarith only [e0])]; linarith only [e1, d1, e0]
    exact (pow_le_pow_left₀ (by positivity) this 2).trans (by norm_num)
  have S' : |b * gaussI a b - Real.pi / 2 / (1 + ε / 2) * (1 + (ε / (2 + ε)) ^ 2 * p0T ((ε / (2 + ε)) ^ 2))| ≤ 1 / 2 ^ 66 := by
    have k : b * gaussI a b - Real.pi / 2 / (1 + ε / 2) * (1 + (ε / (2 + ε)) ^ 2 * p0T ((ε / (2 + ε)) ^ 2)) =
        (b * (1 + ε / 2) * gaussI a b - Real.pi / 2 * (1 + (ε / (2 + ε)) ^ 2 * p0T ((ε / (2 + ε)) ^ 2))) / (1 + ε / 2) := by field_simp
    rw [k, abs_div, abs_of_pos E0, div_le_iff₀ E0]
    refine S.trans ?_
    have := pow_le_pow_left₀ hq0 hq1 6
    have := mul_le_mul this (by linarith only [p4] : Real.pi / 2 ≤ 2) (by positivity) (by norm_num)
    norm_num at this ⊢; linarith only [this, e0]
  have pT : |(ε / (2 + ε)) ^ 2 * p0T ((ε / (2 + ε)) ^ 2)| ≤ 1 / 5000 := by
    generalize (ε / (2 + ε)) ^ 2 = μ at *
    have a2 := pow_le_pow_left₀ hq0 hq1 2
    have a3 := pow_le_pow_left₀ hq0 hq1 3
    have a4 := pow_le_pow_left₀ hq0 hq1 4
    have : p0T μ ≤ 251 / 1000 := by unfold p0T; norm_num at a2 a3 a4 ⊢; linarith only [hq1, a2, a3, a4]
    have q : 0 ≤ p0T μ := by unfold p0T; positivity
    rw [abs_of_nonneg (mul_nonneg hq0 q)]
    exact (mul_le_mul hq1 this q (by norm_num)).trans (by norm_num)
  have ub : ∀ z : ℝ, |b * z| = b * |z| := fun z => by rw [abs_mul, abs_of_pos b0]
  have rl := R.ln
  have re := R.err
  have r0 : 0 < Real.pi / 2 / (1 + ε / 2) := by positivity
  generalize (ε / (2 + ε)) ^ 2 * p0T ((ε / (2 + ε)) ^ 2) = q at *
  generalize Real.pi / 2 / (1 + ε / 2) = R0 at *
  rw [abs_of_pos (by positivity : 0 < 1 / b * R0)] at rl re
  have rl' : |b * val rp.2| ≤ 102 / 10 / 2 ^ 53 := by
    rw [ub]; have := mul_le_mul_of_nonneg_left rl b0.le
    rw [show b * ((9 / 8 + 5 / 4 + 4) / 2 ^ 53 * (1 / b * R0)) = (9 / 8 + 5 / 4 + 4) / 2 ^ 53 * R0 by field_simp] at this
    refine this.trans ?_; norm_num; linarith only [r2]
  have re' : |b * (val rp.1 + val rp.2) - R0| ≤ 1 / 2 ^ 65 := by
    rw [show b * (val rp.1 + val rp.2) - R0 = b * (val rp.1 + val rp.2 - 1 / b * R0) by field_simp, ub]
    have := mul_le_mul_of_nonneg_left re b0.le
    rw [show b * ((1 + κ + 2 ^ 17) / 2 ^ 100 * (1 / b * R0)) = (1 + κ + 2 ^ 17) * (R0 / 2 ^ 100) by field_simp] at this
    refine this.trans ?_
    have h1 := mul_le_mul_of_nonneg_right (by norm_num at hk ⊢; linarith only [hk] : 1 + κ + 2 ^ 17 ≤ 11 / 10 * 2 ^ 34) (by positivity : 0 ≤ R0 / 2 ^ 100)
    refine h1.trans ?_; norm_num; linarith only [r2]
  have h1 : Nd rp.1 (1 / b) R0 (11 / 2 ^ 53) := by
    refine ⟨R.fh, i1, i2, ?_⟩
    rw [mul_one_div, le_div_iff₀ b0, mul_comm, ← ub, show b * (val rp.1 - 1 / b * R0) = (b * (val rp.1 + val rp.2) - R0) - b * val rp.2 by field_simp; ring]
    refine (abs_sub _ _).trans ((add_le_add re' rl').trans (by norm_num))
  refine (?_ : ∀ l, Nd l (1 / b) (R0 * q + b * val rp.2) (4 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 64) → Wp _ _ _ (pF2 rp.1 l) _) _ (L h1 (rl'.trans (by norm_num)))
  clear L f E
  intro l L
  have le := L.err
  have le' : |b * val l - (R0 * q + b * val rp.2)| ≤ 4 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 64 := by
    have := mul_le_mul_of_nonneg_left le b0.le
    rw [← ub, show b * (val l - 1 / b * (R0 * q + b * val rp.2)) = b * val l - (R0 * q + b * val rp.2) by field_simp,
      show b * ((4 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 64) * (1 / b)) = 4 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 64 by field_simp] at this
    exact this
  have Rq : |R0 * q| ≤ 1 / 3000 := by
    rw [abs_mul, abs_of_pos r0]; exact (mul_le_mul r2 pT (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have a1 := abs_le.1 S'
  have a2 := abs_le.1 rl'
  have a3 := abs_le.1 re'
  have a4 := abs_le.1 le'
  have a5 := abs_le.1 Rq
  norm_num at a1 a2 a3 a4 a5
  have K1 : 145 / 100 ≤ b * gaussI a b := by linarith only [a1.1, a5.1, r1, r1']
  have K2 : b * gaussI a b ≤ 158 / 100 := by linarith only [a1.2, a5.2, r2]
  have K0 : 0 < gaussI a b := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos b0.le (not_lt.1 c); linarith only [this, K1]
  have ll : |val l| ≤ 1 / 8 * gaussI a b := by
    refine le_of_mul_le_mul_left ?_ b0
    rw [← ub]
    have : |b * val l| ≤ 1 / 10 := abs_le.2 ⟨by norm_num; linarith only [a4.1, a5.1, a2.1, d1], by norm_num; linarith only [a4.2, a5.2, a2.2, d1]⟩
    linarith only [this, K1]
  refine wp_wide R.fh L.fin K0 ?_ ?_ (by norm_num) ll ?_ ?_
  · refine le_of_mul_le_mul_left ?_ b0
    linarith only [K1, Mb.2]
  · refine le_of_mul_le_mul_left ?_ b0
    linarith only [K2, Mb.1]
  · refine le_of_mul_le_mul_left ?_ b0
    rw [← ub, show b * ((4 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 62) * 2 ^ 100 / 2 ^ 100 * gaussI a b) = (4 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 62) * (b * gaussI a b) by field_simp]
    have := mul_le_mul_of_nonneg_left K1 (by positivity : 0 ≤ 4 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 62)
    refine le_trans ?_ this
    rw [abs_le]
    constructor <;> norm_num <;> linarith only [a1.1, a1.2, a3.1, a3.2, a4.1, a4.2, δ0]
  · norm_num; linarith only [d1]


end Mathri.Special.CompEllint3.F64
