/-
Polynomials against Lambert's `W` to the precision of the binary64 functions.

For a positive polynomial `P` and `S = log P + σ·P + A` (`σ = ±1`), whose zero is the branch sought, `S' = D/(P·M)`
with the polynomial `D` of `Mathri.Special.Lambertw0.dPoly` where `A' = N/M`. `supQ` bounds `D` closely (in Chebyshev's
basis), so `S` stays near its value at the center (`core`). A small `S` puts `P` near the branch: `near_add` for
`log w + w`, `near_lo` and `near_hi` for `log w - w` below and above its maximum at `w = 1`.
-/
module

public import Mathri.Special.Lambertw0.Check
public import Mathri.Special.Real.PolyIv
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.Real Mathri.Poly Mathri.Special.Lambertw0 Mathri.Special.Erfinv

/-! ## The bound of a polynomial -/

/-- `|D| ≤ E/2^G` for `|v| ≤ rn/2^40`. -/
def supQ (G : ℕ) (D : List ℚ) (rn E : ℕ) : Bool :=
  D.all (fun q => Nat.beq (q * 2 ^ G).den 1) && force (D.map fun q => (q * 2 ^ G).num) fun A => supIv 40 0 rn A E

private theorem pv_num (G : ℕ) (x : ℝ) : ∀ l : List ℚ, l.all (fun q => Nat.beq (q * 2 ^ G).den 1) = true →
    ev (l.map fun q => (q * 2 ^ G).num) x = 2 ^ G * pv l x
  | [], _ => by simp [ev]
  | q :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have hd : (q * 2 ^ G).den = 1 := Nat.eq_of_beq_eq_true h.1
    have e : (((q * 2 ^ G).num : ℤ) : ℝ) = q * 2 ^ G := by
      have : ((q * 2 ^ G).num : ℚ) = q * 2 ^ G := by
        conv_rhs => rw [← Rat.num_div_den (q * 2 ^ G), hd]
        simp
      have := congrArg (Rat.cast (K := ℝ)) this
      rw [Rat.cast_intCast] at this
      rw [this]; push_cast; ring
    rw [List.map_cons, ev, e, pv_num G x l h.2, pv_cons]; ring

theorem supQ_spec {G : ℕ} {D : List ℚ} {rn E : ℕ} (h : supQ G D rn E = true) {v : ℝ} (hv : |v| ≤ (rn : ℝ) / 2 ^ 40) :
    |pv D v| ≤ E / 2 ^ G := by
  simp only [supQ, force_eq, Bool.and_eq_true] at h
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have k := supIv_spec h.2 (t := v) (by push_cast; rw [zero_sub, neg_div]; exact v1) (by push_cast; rw [zero_add]; exact v2)
  rw [pv_num G v D h.1, abs_mul, abs_of_pos (by positivity)] at k
  rw [le_div_iff₀ (by positivity), mul_comm]; exact k

/-! ## The sum near its center -/

theorem pv_zero (p : List ℚ) : pv p 0 = p.headD 0 := by cases p <;> simp

theorem core {σ : ℚ} {P N M : List ℚ} {A : ℝ → ℝ} {r L : ℝ} (hP : ∀ x : ℝ, |x| ≤ r → 0 < pv P x)
    (hM : ∀ x : ℝ, |x| ≤ r → 0 < pv M x) (hA : ∀ x : ℝ, |x| ≤ r → HasDerivAt A (pv N x / pv M x) x)
    (hD : ∀ x : ℝ, |x| ≤ r → |pv (dPoly σ P N M) x| ≤ L * (pv P x * pv M x)) {v : ℝ} (hv : |v| ≤ r) :
    |Real.log (pv P v) + σ * pv P v + A v - (Real.log (pv P 0) + σ * pv P 0 + A 0)| ≤ L * |v| := by
  refine near_zero (S := fun v => Real.log (pv P v) + σ * pv P v + A v)
    (S' := fun x => pv (dPoly σ P N M) x / (pv P x * pv M x)) (fun x hx => ?_) (fun x hx => ?_) hv
  · have a := hP x hx
    have b := hM x hx
    have d := hasDerivAt_pv x P
    refine (((d.log a.ne').add (d.const_mul (σ : ℝ))).add (hA x hx)).congr_deriv ?_
    simp only [dPoly, pv_padd, pv_pmul, pv_psmul, pv_cons, pv_nil]
    push_cast
    field_simp
    ring
  · have a := mul_pos (hP x hx) (hM x hx)
    rw [abs_div, abs_of_pos a, div_le_iff₀ a]; exact hD x hx

/-! ## A value from its equation -/

private theorem lsub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log a - Real.log b ≤ (a - b) / b := by
  rw [← Real.log_div ha.ne' hb.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans (le_of_eq ?_)
  field_simp

/-- `log w + w`. -/
theorem near_add {p w S B m η : ℝ} (hp : 0 < p) (hw : 0 < w) (h : Real.log p + p = Real.log w + w + S) (hS : |S| ≤ B)
    (hη : 0 ≤ η) (hm : p + η ≤ m) (hB : B * m ≤ η * (1 + m)) : |p - w| ≤ η := by
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have hm0 : 0 < m := by linarith only [hp, hη, hm]
  by_contra hc
  rw [not_le] at hc
  rcases le_total p w with k | k
  · -- from `p` to `p + η`
    rw [abs_of_nonpos (sub_nonpos.2 k)] at hc
    have hq : 0 < p + η := by linarith only [hp, hη]
    have a := lsub hp hq
    have b := Real.log_lt_log hq (by linarith only [hc] : p + η < w)
    have c : (p - (p + η)) / (p + η) ≤ -η / m := by
      rw [show p - (p + η) = -η by ring, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hη hq hm
    have d : B ≤ η / m + η := by
      rw [← sub_nonneg, show η / m + η - B = (η * (1 + m) - B * m) / m by field_simp]
      exact div_nonneg (by linarith only [hB]) hm0.le
    rw [neg_div] at c
    linarith only [a, b, c, d, h, s1, hc]
  · rw [abs_of_nonneg (sub_nonneg.2 k)] at hc
    have a := lsub hw hp
    have c : (w - p) / p ≤ -η / m := by
      rw [div_le_div_iff₀ hp hm0]
      have : η * p ≤ η * m := mul_le_mul_of_nonneg_left (by linarith only [hm, hη]) hη
      have : (p - w - η) * m ≥ 0 := mul_nonneg (by linarith only [hc]) hm0.le
      nlinarith only [this, ‹η * p ≤ η * m›]
    have d : B ≤ η / m + η := by
      rw [← sub_nonneg, show η / m + η - B = (η * (1 + m) - B * m) / m by field_simp]
      exact div_nonneg (by linarith only [hB]) hm0.le
    rw [neg_div] at c
    linarith only [a, c, d, h, s2, hc]

/-- `log w - w` below `1`. -/
theorem near_lo {p w S B m η : ℝ} (hp : 0 < p) (hw : 0 < w) (hw1 : w ≤ 1) (h : Real.log p - p = Real.log w - w + S)
    (hS : |S| ≤ B) (hη : 0 ≤ η) (hm : p + η ≤ m) (hm1 : m < 1) (hB : B * m ≤ η * (1 - m)) : |p - w| ≤ η := by
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have hm0 : 0 < m := by linarith only [hp, hη, hm]
  have d : B ≤ η / m - η := by
    rw [← sub_nonneg, show η / m - η - B = (η * (1 - m) - B * m) / m by field_simp]
    exact div_nonneg (by linarith only [hB]) hm0.le
  by_contra hc
  rw [not_le] at hc
  rcases le_total p w with k | k
  · rw [abs_of_nonpos (sub_nonpos.2 k)] at hc
    have hq : 0 < p + η := by linarith only [hp, hη]
    have a := lsub hp hq
    have b := lsub hq hw
    have c : (p - (p + η)) / (p + η) ≤ -η / m := by
      rw [show p - (p + η) = -η by ring, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hη hq hm
    have e : (p + η - w) / w ≤ p + η - w := by
      rw [div_le_iff₀ hw]
      nlinarith only [mul_nonneg (by linarith only [hc] : 0 ≤ w - (p + η)) (by linarith only [hw1] : 0 ≤ 1 - w)]
    -- strict in `log`: `w ≠ p + η`
    have f : Real.log (p + η) < Real.log w := Real.log_lt_log hq (by linarith only [hc])
    rw [neg_div] at c
    rcases eq_or_lt_of_le hw1 with w1 | w1
    · have g := Real.add_one_lt_exp (x := Real.log (p + η)) (Real.log_ne_zero_of_pos_of_ne_one hq (by linarith only [hc, w1]))
      rw [Real.exp_log hq] at g
      rw [w1, Real.log_one] at h
      linarith only [a, c, d, h, s1, g]
    · have e' : (p + η - w) / w < p + η - w := by
        rw [div_lt_iff₀ hw]
        nlinarith only [mul_pos (by linarith only [hc] : 0 < w - (p + η)) (by linarith only [w1] : 0 < 1 - w)]
      linarith only [a, b, c, d, e', h, s1]
  · rw [abs_of_nonneg (sub_nonneg.2 k)] at hc
    have a := lsub hw hp
    have hpm : p ≤ m := by linarith only [hm, hη]
    -- `(p - w)·(1/p - 1) > η·(1/m - 1)`
    have c : (w - p) / p + (p - w) ≤ -(p - w) * (1 / m - 1) := by
      have : 1 / m ≤ 1 / p := one_div_le_one_div_of_le hp hpm
      have e := mul_le_mul_of_nonneg_left this (sub_nonneg.2 k)
      rw [show (w - p) / p = -((p - w) * (1 / p)) by field_simp; ring]
      linarith only [e]
    have g : 0 < 1 / m - 1 := by rw [sub_pos, lt_div_iff₀ hm0]; linarith only [hm1]
    have e := mul_lt_mul_of_pos_right hc g
    rw [show η / m - η = η * (1 / m - 1) by ring] at d
    linarith only [a, c, d, e, h, s2]

/-- `log w - w` above `1`. -/
theorem near_hi {p w S B m η : ℝ} (hw1 : 1 ≤ w) (h : Real.log p - p = Real.log w - w + S)
    (hS : |S| ≤ B) (hη : 0 ≤ η) (hm : m ≤ p - η) (hm1 : 1 < m) (hB : B * m ≤ η * (m - 1)) : |p - w| ≤ η := by
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have hm0 : 0 < m := by linarith only [hm1]
  have hp : 0 < p := by linarith only [hm0, hm, hη]
  have hw : 0 < w := by linarith only [hw1]
  have d : B ≤ η - η / m := by
    rw [← sub_nonneg, show η - η / m - B = (η * (m - 1) - B * m) / m by field_simp]
    exact div_nonneg (by linarith only [hB]) hm0.le
  have g : 0 < 1 - 1 / m := by rw [sub_pos, div_lt_iff₀ hm0]; linarith only [hm1]
  by_contra hc
  rw [not_le] at hc
  rcases le_total p w with k | k
  · rw [abs_of_nonpos (sub_nonpos.2 k)] at hc
    have a := lsub hw hp
    have c : (w - p) / p ≤ (w - p) * (1 / m) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hm0 (by linarith only [hm, hη])) (sub_nonneg.2 k)
    have e := mul_lt_mul_of_pos_right (by linarith only [hc] : η < w - p) g
    rw [show η - η / m = η * (1 - 1 / m) by ring] at d
    linarith only [a, c, d, e, h, s2]
  · rw [abs_of_nonneg (sub_nonneg.2 k)] at hc
    have hq : 0 < p - η := by linarith only [hm0, hm]
    have a := lsub hp hq
    have b := lsub hq hw
    have c : (p - (p - η)) / (p - η) ≤ η / m := by
      rw [show p - (p - η) = η by ring]; exact div_le_div_of_nonneg_left hη hm0 hm
    have e : (p - η - w) / w ≤ p - η - w := by
      rw [div_le_iff₀ hw]
      nlinarith only [mul_nonneg (by linarith only [hc] : 0 ≤ p - η - w) (by linarith only [hw1] : 0 ≤ w - 1)]
    rcases eq_or_lt_of_le hw1 with w1 | w1
    · have hq1 : p - η ≠ 1 := by linarith only [hc, w1]
      have f := Real.log_lt_sub_one_of_pos hq hq1
      rw [← w1, Real.log_one] at h
      linarith only [a, c, d, h, s1, f]
    · have e' : (p - η - w) / w < p - η - w := by
        rw [div_lt_iff₀ hw]
        nlinarith only [mul_pos (by linarith only [hc] : 0 < p - η - w) (by linarith only [w1] : 0 < w - 1)]
      linarith only [a, b, c, d, e', h, s1]

end Mathri.Special.Lambertw0.F64
