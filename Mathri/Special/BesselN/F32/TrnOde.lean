/-
The transition region in real numbers: what a small error of `S` does to a solution of Bessel's equation (`ode_near`), and the sum of the
errors (`trn_real`).
-/
module

public import Mathri.Special.BesselN.TransPol
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Special.BesselN

private theorem mv {f f' : ℝ → ℝ} {l h K : ℝ} (hf : ∀ t ∈ Set.Icc l h, HasDerivAt f (f' t) t) (hK : ∀ t ∈ Set.Icc l h, |f' t| ≤ K) {a b η : ℝ}
    (ha : a ∈ Set.Icc l h) (hb : b ∈ Set.Icc l h) (hd : |b - a| ≤ η) : |f b - f a| ≤ K * η := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc l h) (f := f) (f' := f') (C := K)
    (fun x hx => (hf x hx).hasDerivWithinAt) (fun x hx => hK x hx) (convex_Icc _ _) ha hb
  exact this.trans (mul_le_mul_of_nonneg_left hd ((abs_nonneg _).trans (hK a ha)))

/-- A solution at `S'` near `S`. -/
theorem ode_near {q : ℝ} {Φ V : ℝ → ℝ} (h : TSol q Φ V) (hq : 0 < q) (hq1 : q ≤ 4 / 25) {S S' η : ℝ} (hS : S ∈ Set.Icc (-1584 / 625 : ℝ) (2916 / 625))
    (hS' : S' ∈ Set.Icc (-1584 / 625 : ℝ) (2916 / 625)) (hd : |S' - S| ≤ η) (hη : η ≤ 1 / 1000) :
    |Φ S' - Φ S| ≤ 101 / 100 * η * (|V S| + 5 * η * |Φ S|) ∧ |V S' - V S| ≤ 51 / 10 * η * (|Φ S| + η * |V S|) := by
  have η0 : 0 ≤ η := (abs_nonneg _).trans hd
  set l := min S S' with hl
  set u := max S S' with hu
  have sl : ∀ t ∈ Set.Icc l u, t ∈ Set.Icc (-1584 / 625 : ℝ) (2916 / 625) := fun t ht =>
    ⟨(le_min hS.1 hS'.1).trans ht.1, ht.2.trans (max_le hS.2 hS'.2)⟩
  have z : ∀ t ∈ Set.Icc l u, 1 / 2 ≤ 1 + q * t := fun t ht => by
    have := mul_le_mul_of_nonneg_left (sl t ht).1 hq.le
    linarith only [this, hq1]
  have a5 : ∀ t ∈ Set.Icc l u, |t| ≤ 5 := fun t ht => abs_le.2 ⟨by linarith only [(sl t ht).1], by linarith only [(sl t ht).2]⟩
  have d1 := fun t ht => (h t (by linarith only [z t ht])).1
  have d2 := fun t ht => (h t (by linarith only [z t ht])).2
  have mS : S ∈ Set.Icc l u := ⟨min_le_left _ _, le_max_left _ _⟩
  have mS' : S' ∈ Set.Icc l u := ⟨min_le_right _ _, le_max_right _ _⟩
  have dist : ∀ t ∈ Set.Icc l u, |t - S| ≤ η := fun t ht => by
    have a := abs_le.1 hd
    rcases le_total S S' with k | k
    · rw [hl, hu, min_eq_left k, max_eq_right k] at ht
      exact abs_le.2 ⟨by linarith only [ht.1, η0], by linarith only [ht.2, a.2]⟩
    · rw [hl, hu, min_eq_right k, max_eq_left k] at ht
      exact abs_le.2 ⟨by linarith only [ht.1, a.1], by linarith only [ht.2, η0]⟩
  obtain ⟨tM, hM, M⟩ := isCompact_Icc.exists_isMaxOn ⟨S, mS⟩ (f := fun t => |Φ t|) fun t ht => (d1 t ht).continuousAt.abs.continuousWithinAt
  obtain ⟨tW, hW, W⟩ := isCompact_Icc.exists_isMaxOn ⟨S, mS⟩ (f := fun t => |V t|) fun t ht => (d2 t ht).continuousAt.abs.continuousWithinAt
  have M := fun t ht => M (a := t) ht
  have W := fun t ht => W (a := t) ht
  simp only [Set.mem_ofPred_eq] at M W
  have k1 : ∀ t ∈ Set.Icc l u, |V t / (2 * (1 + q * t))| ≤ |V tW| := fun t ht => by
    rw [abs_div, abs_of_pos (by linarith only [z t ht] : 0 < 2 * (1 + q * t))]
    exact (div_le_self (abs_nonneg _) (by linarith only [z t ht])).trans (W t ht)
  have k2 : ∀ t ∈ Set.Icc l u, |-(t * Φ t) / (2 * (1 + q * t))| ≤ 5 * |Φ tM| := fun t ht => by
    rw [abs_div, abs_of_pos (by linarith only [z t ht] : 0 < 2 * (1 + q * t)), abs_neg, abs_mul]
    exact (div_le_self (by positivity) (by linarith only [z t ht])).trans (mul_le_mul (a5 t ht) (M t ht) (abs_nonneg _) (by norm_num))
  have r1 := fun t ht => mv d1 k1 mS ht (dist t ht)
  have r2 := fun t ht => mv d2 k2 mS ht (dist t ht)
  have e1 := (abs_sub_abs_le_abs_sub _ _).trans (r1 tM hM)
  have e2 := (abs_sub_abs_le_abs_sub _ _).trans (r2 tW hW)
  have f1 := r1 S' mS'
  have f2 := r2 S' mS'
  have m0 := abs_nonneg (Φ tM)
  have w0 := abs_nonneg (V tW)
  have p0 := abs_nonneg (Φ S)
  have v0 := abs_nonneg (V S)
  generalize |Φ tM| = m at *
  generalize |V tW| = w at *
  generalize |Φ S| = φ at *
  generalize |V S| = v at *
  have η2 : η * η ≤ 1 / 1000 * (1 / 1000) := mul_le_mul hη hη η0 (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left e1 η0
  have h2 := mul_le_mul_of_nonneg_left e2 η0
  have g1 := mul_le_mul_of_nonneg_right η2 w0
  have g2 := mul_le_mul_of_nonneg_right η2 m0
  have t1 := mul_nonneg η0 p0
  have t2 := mul_nonneg η0 v0
  have W1 : w ≤ 101 / 100 * (v + 5 * η * φ) := by linarith only [e2, h1, g1, v0, t1]
  have M1 : m ≤ 102 / 100 * (φ + η * v) := by linarith only [e1, h2, g2, p0, t2]
  constructor
  · refine f1.trans ?_
    have := mul_le_mul_of_nonneg_left W1 η0; linarith only [this]
  · refine f2.trans ?_
    have := mul_le_mul_of_nonneg_left M1 η0; linarith only [this]

/-- The sum of the errors. `φ`, `v` are the solution at `S` and `φ'`, `v'` at `S'`; `p`, `w` the polynomials there; `t` the value of the
program's polynomial, `P` as computed; `C·φ` is the function and `R` the result. -/
theorem trn_real {q φ v φ' v' p w t P j C R : ℝ} (hq : 0 < q) (q1 : q ≤ 4 / 25) (q0 : 1 / 2700000 ≤ q)
    (d1 : |φ' - φ| ≤ 101 / 100 * (4 / 10 ^ 10) * (|v| + 5 * (4 / 10 ^ 10) * |φ|)) (d2 : |v' - v| ≤ 51 / 10 * (4 / 10 ^ 10) * (|φ| + 4 / 10 ^ 10 * |v|))
    (a1 : |φ' - p| ≤ 1 / 2 ^ 28 * (|φ'| + 2 * |v' / q|)) (a2 : |v' - w| ≤ 1 / 2 ^ 24) (j0 : 0 ≤ j) (j1 : j ≤ 100) (j2 : j ≤ 2 / q)
    (c : |t - p| + 3 / 2 ^ 41 ≤ 5000 / 2 ^ 40 * (|p| + j * |w|)) (r : |P - t| ≤ 1 / 2 ^ 41) (C0 : 0 < C) (hR : |R - C * P| ≤ C * (|P| / 2 ^ 35 + 1 / 2 ^ 100)) :
    |R - C * φ| ≤ 9 / 10 ^ 9 * (|C * φ| + 2 * |C * v / q|) := by
  have x : ∀ y, |y / q| = |y| / q := fun y => by rw [abs_div, abs_of_pos hq]
  rw [x] at a1
  rw [mul_div_assoc, abs_mul, abs_mul, abs_of_pos C0, x]
  set i := 1 / q with hi
  have iq : i * q = 1 := by rw [hi]; field_simp
  have i0 : 0 < i := by positivity
  have i1 : i ≤ 2700000 := by rw [hi, div_le_iff₀ hq]; linarith only [q0]
  have xi : ∀ y, y / q = i * y := fun y => by rw [hi]; ring
  rw [xi] at a1 j2 ⊢
  have b1 := abs_sub_abs_le_abs_sub φ' φ
  have b2 := abs_sub_abs_le_abs_sub v' v
  have b3 := abs_sub_abs_le_abs_sub p φ'
  have b4 := abs_sub_abs_le_abs_sub w v'
  rw [abs_sub_comm] at b3 b4
  have h1 := mul_le_mul_of_nonneg_left (b4.trans a2) j0
  have h2 := mul_le_mul_of_nonneg_right j2 (abs_nonneg v')
  have h3 := mul_le_mul_of_nonneg_left (b2.trans d2) i0.le
  have h4 := mul_le_mul_of_nonneg_right i1 (abs_nonneg φ)
  have v1 : |v| = q * (i * |v|) := by rw [← mul_assoc, mul_comm q, iq, one_mul]
  have y0 : 0 ≤ i * |v| := by positivity
  have v2 : |v| ≤ 4 / 25 * (i * |v|) := v1.le.trans (mul_le_mul_of_nonneg_right q1 y0)
  have p0 := abs_nonneg φ
  have y' : i * |v'| ≤ 1001 / 1000 * (i * |v|) + 6 / 1000 * |φ| := by norm_num at h3; linarith only [h3, h4, y0, p0]
  have e1 : |P - φ| ≤ |P - t| + |t - p| + |φ' - p| + |φ' - φ| := by
    rw [show P - φ = (P - t) + (t - p) + -(φ' - p) + (φ' - φ) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_neg _).le)) le_rfl)
  have e2 : |P - φ| + 1 / 2 ^ 41 ≤ 88 / 10 ^ 10 * (|φ| + 2 * (i * |v|)) := by
    norm_num at r c a1 d1 h1 y'
    linarith only [e1, r, c, a1, d1, b1, b3, h1, h2, y', v2, y0, p0, j1]
  have e3 := abs_sub_abs_le_abs_sub P φ
  have e4 : |R - C * φ| ≤ C * (|P| / 2 ^ 35 + 1 / 2 ^ 100 + |P - φ|) := by
    rw [show R - C * φ = (R - C * P) + C * (P - φ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos C0]; linarith only [hR]
  refine e4.trans ?_
  rw [show 9 / 10 ^ 9 * (C * |φ| + 2 * (C * (i * |v|))) = C * (9 / 10 ^ 9 * (|φ| + 2 * (i * |v|))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ C0.le
  norm_num at e2 ⊢
  linarith only [e2, e3, y0, p0]

end Mathri.Special.BesselN.F32
