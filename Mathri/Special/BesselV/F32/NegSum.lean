/-
`I_a + σ·K_a` for `v < 0` from the computed parts, over the reals: the error `E` of the last sum goes in part to each term, so that
`neg_err3` applies (`sum_I`, `sum_K`).
-/
module

public import Mathri.Special.BesselV.Neg
public import Mathri.Special.BesselV.F32.Bd

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.Special.BesselV

set_option exponentiation.threshold 2000

theorem split2 {E p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (h : |E| ≤ p + q) : ∃ u v, E = u + v ∧ |u| ≤ p ∧ |v| ≤ q := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total |E| p with c | c
  · exact ⟨E, 0, by ring, c, by rw [abs_zero]; exact q0⟩
  · rcases le_total 0 E with s | s
    · rw [abs_of_nonneg s] at c
      exact ⟨p, E - p, by ring, (abs_of_nonneg p0).le, abs_le.2 ⟨by linarith only [c, q0], by linarith only [h2]⟩⟩
    · rw [abs_of_nonpos s] at c
      exact ⟨-p, E + p, by ring, by rw [abs_neg, abs_of_nonneg p0], abs_le.2 ⟨by linarith only [h1], by linarith only [c, q0]⟩⟩

/-- What the relative error of a term may be. -/
def Good (κ R : ℝ) : Prop := (R ≤ 158 / 100 * 2 ^ 23 → κ ≤ 1 / 2 ^ 26 - 1 / 2 ^ 32) ∧ (157 / 100 * 2 ^ 23 ≤ R → κ ≤ 1 / 2 ^ 26 + 1 / 2 ^ 29 * R)

variable {a x : ℝ}

/-- **The sum**, with a little more error in each term. -/
private theorem fin_err (ha : 0 < a) (a1 : a ≤ 2 ^ 23) (hx : 0 < x) {I' σ' K' κ₁ κ₂ : ℝ} (g1 : Good κ₁ (aR a x)) (g2 : Good κ₂ (aR a x))
    (hI : |I' - iV a x| ≤ (κ₁ + 1 / 2 ^ 50 * (1 + κ₁)) * iV a x)
    (hs : |σ' - 2 / Real.pi * Real.sin (Real.pi * a)| ≤ 5 / 10 ^ 11 * |2 / Real.pi * Real.sin (Real.pi * a)|)
    (hK : |K' - kV a x| ≤ (κ₂ + 1 / 2 ^ 50 * (1 + κ₂)) * kV a x) :
    |I' + σ' * K' - iV (-a) x| ≤ 1 / 2 ^ 26 * |iV (-a) x| + 1 / 2 ^ 25 * |iD (-a) x| := by
  have I0 := (iV_pos (by linarith only [ha] : -1 < a) hx).le
  have K0 := (kV_pos a hx).le
  have r1 := aR_le (a := a) (x := x)
  have r2 : √(x ^ 2 + a ^ 2) ≤ aR a x := by unfold aR; exact Real.sqrt_le_sqrt (by linarith only [ha])
  rcases le_or_gt √(x ^ 2 + a ^ 2) (157 / 100 * 2 ^ 23) with c | c
  · have b1 := g1.1 (by linarith only [r1, c])
    have b2 := g2.1 (by linarith only [r1, c])
    refine neg_err3 (ε := 1 / 2 ^ 26) (δ := 0) (η := 5 / 10 ^ 11) ha hx le_rfl (by norm_num) (fun _ => a1) (fun _ => by rw [zero_mul, add_zero])
      (hI.trans (mul_le_mul_of_nonneg_right ?_ I0)) (by norm_num) hs hK ?_
    · linarith only [b1]
    · linarith only [b2]
  · have b1 := g1.2 (by linarith only [r2, c])
    have b2 := g2.2 (by linarith only [r2, c])
    refine neg_err3 (ε := 1 / 2 ^ 26) (δ := 1 / 2 ^ 28) (η := 5 / 10 ^ 11) ha hx le_rfl le_rfl (fun _ => a1) (fun h => absurd h (not_le.2 c))
      (hI.trans (mul_le_mul_of_nonneg_right ?_ I0)) (by norm_num) hs hK ?_
    · linarith only [b1, r1, c]
    · linarith only [b2, r1, c]

variable {I' σ' K' E κ₁ κ₂ : ℝ}

/-- The error of the last sum, by parts. -/
private theorem parts (hE : |E| ≤ 1 / 2 ^ 51 * (|I'| + |σ' * K'|) + 1 / 2 ^ 199) :
    ∃ u v w, E = u + v * (σ' * K') + w ∧ |u| ≤ 1 / 2 ^ 51 * |I'| ∧ |v| ≤ 1 / 2 ^ 51 ∧ |w| ≤ 1 / 2 ^ 199 := by
  obtain ⟨e, w, h1, h2, h3⟩ := split2 (by positivity) (by positivity) hE
  rw [mul_add] at h2
  obtain ⟨u, v, h4, h5, h6⟩ := split2 (by positivity) (by positivity) h2
  rcases eq_or_ne (σ' * K') 0 with z | z
  · rw [z, abs_zero, mul_zero] at h6
    exact ⟨u, 0, w, by rw [h1, h4, abs_eq_zero.1 (le_antisymm h6 (abs_nonneg _))]; ring, h5, by rw [abs_zero]; positivity, h3⟩
  · exact ⟨u, v / (σ' * K'), w, by rw [h1, h4, div_mul_cancel₀ _ z], h5, by rwa [abs_div, div_le_iff₀ (abs_pos.2 z)], h3⟩

private theorem sg {σ v : ℝ} (hv : |v| ≤ 1 / 2 ^ 51) (hs : |σ' - σ| ≤ 4 / 10 ^ 11 * |σ|) : |σ' * (1 + v) - σ| ≤ 5 / 10 ^ 11 * |σ| := by
  have t := abs_add_le (σ' - σ) (σ' * v)
  rw [show σ' - σ + σ' * v = σ' * (1 + v) - σ by ring, abs_mul] at t
  have s := abs_sub_abs_le_abs_sub σ' σ
  have m := mul_le_mul (by linarith only [s, hs, abs_nonneg σ] : |σ'| ≤ 2 * |σ|) hv (abs_nonneg _) (by positivity)
  linarith only [t, m, hs, abs_nonneg σ]

private theorem abI {V : ℝ} (V0 : 0 < V) (hI : |I' - V| ≤ κ₁ * V) : |I'| ≤ (1 + κ₁) * V := by
  have := abs_sub_abs_le_abs_sub I' V
  rw [abs_of_pos V0] at this; linarith only [this, hI]

/-- `I_a` not small: its error takes the rest, and that of a small `K_a`. -/
theorem sum_I (ha : 0 < a) (a1 : a ≤ 2 ^ 23) (hx : 0 < x) (hI0 : 1 / 2 ^ 75 ≤ iV a x) (g1 : Good κ₁ (aR a x)) (k1 : 0 ≤ κ₁) (hI : |I' - iV a x| ≤ κ₁ * iV a x)
    (hs : |σ' - 2 / Real.pi * Real.sin (Real.pi * a)| ≤ 4 / 10 ^ 11 * |2 / Real.pi * Real.sin (Real.pi * a)|)
    (hK : (Good κ₂ (aR a x) ∧ 0 ≤ κ₂ ∧ |K' - kV a x| ≤ κ₂ * kV a x) ∨ (|K'| ≤ 1 / 2 ^ 300 ∧ kV a x ≤ 1 / 2 ^ 300))
    (hE : |E| ≤ 1 / 2 ^ 51 * (|I'| + |σ' * K'|) + 1 / 2 ^ 199) :
    |I' + σ' * K' + E - iV (-a) x| ≤ 1 / 2 ^ 26 * |iV (-a) x| + 1 / 2 ^ 25 * |iD (-a) x| := by
  have I0 := iV_pos (by linarith only [ha] : -1 < a) hx
  have K0 := kV_pos a hx
  obtain ⟨u, v, w, rfl, hu, hv, hw⟩ := parts hE
  have b := abI I0 hI
  have i1 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 75) := by rw [div_mul_div_comm, one_mul, ← pow_add]; exact i2_le (by norm_num)
  have i2 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 75) := by rw [div_mul_div_comm, one_mul, ← pow_add]; exact i2_le (by norm_num)
  have ki := mul_nonneg k1 I0.le
  rcases hK with ⟨g2, k2, hK⟩ | ⟨h1, h2⟩
  · have := fin_err ha a1 hx (I' := I' + u + w) (σ' := σ' * (1 + v)) (K' := K') g1 g2 (by
      have t := abs_add_three (I' - iV a x) u w
      rw [show I' - iV a x + u + w = I' + u + w - iV a x by ring] at t
      linarith only [t, hI, hu, hw, b, i1, hI0, ki]) (sg hv hs) (hK.trans (mul_le_mul_of_nonneg_right (by linarith only [k2]) K0.le))
    rw [show I' + σ' * K' + (u + v * (σ' * K') + w) = I' + u + w + σ' * (1 + v) * K' by ring]; exact this
  · have s1 : |2 / Real.pi * Real.sin (Real.pi * a)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (Real.abs_sin_le_one _)
      rw [div_le_one Real.pi_pos]; linarith only [Real.pi_gt_three]
    have s2 := sg hv hs
    set σ := 2 / Real.pi * Real.sin (Real.pi * a)
    have s3 : |σ' * (1 + v)| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (σ' * (1 + v)) σ
      linarith only [this, s1, s2]
    have m1 := mul_le_mul s3 h1 (abs_nonneg _) zero_le_two
    have m2 := mul_le_mul s1 h2 K0.le zero_le_one
    rw [← abs_mul] at m1
    rw [← abs_of_pos K0, ← abs_mul] at m2
    have := fin_err ha a1 hx (I' := I' + u + w + (σ' * (1 + v) * K' - σ * kV a x)) (σ' := σ) (K' := kV a x) (κ₂ := 0) g1
      ⟨fun _ => by norm_num, fun h => by linarith only [h]⟩ (by
      have t := abs_add_three (I' - iV a x) u w
      have t2 := abs_add_three (I' - iV a x + u + w) (σ' * (1 + v) * K') (-(σ * kV a x))
      rw [abs_neg, show I' - iV a x + u + w + σ' * (1 + v) * K' + -(σ * kV a x) = I' + u + w + (σ' * (1 + v) * K' - σ * kV a x) - iV a x by ring] at t2
      linarith only [t, t2, m1, m2, hI, hu, hw, b, i1, i2, hI0, ki]) (by rw [sub_self, abs_zero]; positivity) (by
      rw [sub_self, abs_zero]; positivity)
    rw [show I' + σ' * K' + (u + v * (σ' * K') + w) = I' + u + w + (σ' * (1 + v) * K' - σ * kV a x) + σ * kV a x by ring]; exact this

/-- `K_a` and the sine not small. -/
theorem sum_K (ha : 0 < a) (a1 : a ≤ 2 ^ 23) (hx : 0 < x) (hK0 : 1 / 2 ^ 75 ≤ kV a x) (h0 : 1 / 2 ^ 43 ≤ |2 / Real.pi * Real.sin (Real.pi * a)|)
    (g2 : Good κ₂ (aR a x)) (k2 : 0 ≤ κ₂) (hK : |K' - kV a x| ≤ κ₂ * kV a x)
    (hs : |σ' - 2 / Real.pi * Real.sin (Real.pi * a)| ≤ 4 / 10 ^ 11 * |2 / Real.pi * Real.sin (Real.pi * a)|)
    (hI : (Good κ₁ (aR a x) ∧ 0 ≤ κ₁ ∧ |I' - iV a x| ≤ κ₁ * iV a x) ∨ (|I'| ≤ 1 / 2 ^ 300 ∧ iV a x ≤ 1 / 2 ^ 300))
    (hE : |E| ≤ 1 / 2 ^ 51 * (|I'| + |σ' * K'|) + 1 / 2 ^ 199) :
    |I' + σ' * K' + E - iV (-a) x| ≤ 1 / 2 ^ 26 * |iV (-a) x| + 1 / 2 ^ 25 * |iD (-a) x| := by
  have I0 := iV_pos (by linarith only [ha] : -1 < a) hx
  have K0 := kV_pos a hx
  obtain ⟨u, v, w, rfl, hu, hv, hw⟩ := parts hE
  have s2 := sg hv hs
  set σ := 2 / Real.pi * Real.sin (Real.pi * a)
  have s3 : 1 / 2 ^ 44 ≤ |σ' * (1 + v)| := by
    have := abs_sub_abs_le_abs_sub σ (σ' * (1 + v))
    rw [abs_sub_comm] at this; linarith only [this, s2, h0]
  have sp : 0 < |σ' * (1 + v)| := lt_of_lt_of_le (by positivity) s3
  have i1 : (1 : ℝ) / 2 ^ 198 ≤ 1 / 2 ^ 51 * (1 / 2 ^ 75 * (1 / 2 ^ 44)) := by
    rw [div_mul_div_comm, one_mul, ← pow_add, div_mul_div_comm, one_mul, ← pow_add]; exact i2_le (by norm_num)
  have i2 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 202 := i2_le (by norm_num)
  have i3 : (1 : ℝ) / 2 ^ 199 = 1 / 2 * (1 / 2 ^ 198) := by rw [div_mul_div_comm, one_mul, ← pow_succ']
  have i4 : (1 : ℝ) / 2 ^ 202 = 1 / 16 * (1 / 2 ^ 198) := by rw [show 202 = 4 + 198 by rfl, pow_add]; norm_num
  have z : (0 : ℝ) < 1 / 2 ^ 198 := by positivity
  -- an absolute error, in `K_a`
  have kk : ∀ q : ℝ, |q| ≤ 1 / 2 ^ 198 → |K' + q / (σ' * (1 + v)) - kV a x| ≤ (κ₂ + 1 / 2 ^ 50 * (1 + κ₂)) * kV a x := fun q hq => by
    have t := abs_add_le (K' - kV a x) (q / (σ' * (1 + v)))
    rw [show K' - kV a x + q / (σ' * (1 + v)) = K' + q / (σ' * (1 + v)) - kV a x by ring, abs_div] at t
    have : |q| / |σ' * (1 + v)| ≤ 1 / 2 ^ 51 * kV a x := by
      rw [div_le_iff₀ sp, mul_assoc]
      refine (hq.trans i1).trans (mul_le_mul_of_nonneg_left (mul_le_mul hK0 s3 (by positivity) K0.le) (by positivity))
    linarith only [t, this, hK, K0, mul_nonneg k2 K0.le]
  rcases hI with ⟨g1, k1, hI⟩ | ⟨h1, h2⟩
  · have b := abI I0 hI
    have := fin_err ha a1 hx (I' := I' + u) (σ' := σ' * (1 + v)) (K' := K' + w / (σ' * (1 + v))) g1 g2 (by
      have t := abs_add_le (I' - iV a x) u
      rw [show I' - iV a x + u = I' + u - iV a x by ring] at t
      linarith only [t, hI, hu, b, I0, mul_nonneg k1 I0.le]) s2 (kk w (by linarith only [hw, i3, z]))
    rw [mul_add (σ' * (1 + v)), mul_div_cancel₀ _ (abs_pos.1 sp)] at this
    rw [show I' + σ' * K' + (u + v * (σ' * K') + w) = I' + u + (σ' * (1 + v) * K' + w) by ring]; exact this
  · have := fin_err ha a1 hx (I' := iV a x) (σ' := σ' * (1 + v)) (K' := K' + (w + (I' + u - iV a x)) / (σ' * (1 + v))) (κ₁ := 0)
      ⟨fun _ => by norm_num, fun h => by linarith only [h]⟩ g2 (by rw [sub_self, abs_zero]; positivity) s2 (kk _ (by
        have t := abs_add_three w (I' + u) (-iV a x)
        have t2 := abs_add_le I' u
        rw [abs_neg, abs_of_pos I0, show w + (I' + u) + -iV a x = w + (I' + u - iV a x) by ring] at t
        linarith only [t, t2, hw, hu, h1, h2, i2, i3, i4, z]))
    rw [mul_add (σ' * (1 + v)), mul_div_cancel₀ _ (abs_pos.1 sp)] at this
    rw [show I' + σ' * K' + (u + v * (σ' * K') + w) = iV a x + (σ' * (1 + v) * K' + (w + (I' + u - iV a x))) by ring]; exact this

end Mathri.Special.BesselV.F32
