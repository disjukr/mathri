/-
The fraction of the program where a parameter is at most 1: `T_k = c_k + v1_k/(d_k + v2_k/T_(k+1))` in `V = x/((1-x)A)`, all terms positive.
Its value from 21 steps is `1/T_1 = A(1-x)·p₂₁/q₂₁` (`fr1T_eq`), and a step halves an error (`step_err`).
-/
module

public import Mathri.Special.BetaincReg.F64.FracBack
public import Mathri.Special.BetaincReg.F64.Mid
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.BetaincReg

noncomputable def f1c (A : ℝ) (k : ℕ) : ℝ := 1 + (2 * k - 2) / A
noncomputable def f1d (A : ℝ) (k : ℕ) : ℝ := 1 + (2 * k - 1) / A
noncomputable def f1v (A B V : ℝ) (k : ℕ) : ℝ := (k - B) * (1 + (k - 1) / A) * V
noncomputable def f1w (A B V : ℝ) (k : ℕ) : ℝ := k * (1 + (k - 1 + B) / A) * V

/-- `T_(21-i)`. -/
noncomputable def f1T (A B V : ℝ) : ℕ → ℝ
  | 0 => f1c A 21 + f1v A B V 21 / f1d A 21
  | i + 1 => f1c A (20 - i) + f1v A B V (20 - i) / (f1d A (20 - i) + f1w A B V (20 - i) / f1T A B V i)

variable {A B V x : ℝ}

theorem f1c_ge (hA : 0 < A) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ f1c A k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold f1c; have := div_nonneg (show 0 ≤ 2 * (k : ℝ) - 2 by linarith) hA.le; linarith

theorem f1d_ge (hA : 0 < A) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ f1d A k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold f1d; have := div_nonneg (show 0 ≤ 2 * (k : ℝ) - 1 by linarith) hA.le; linarith

theorem f1v_nn (hA : 0 < A) (hB : 0 < B) (hB1 : B ≤ 1) (hV : 0 ≤ V) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ f1v A B V k ∧ f1v A B V k ≤ f1w A B V k := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : 0 ≤ (k - 1 : ℝ) / A := div_nonneg (by linarith) hA.le
  have e2 : (k - 1 : ℝ) / A ≤ (k - 1 + B) / A := div_le_div_of_nonneg_right (by linarith) hA.le
  unfold f1v f1w
  refine ⟨mul_nonneg (mul_nonneg (by linarith) (by linarith)) hV, mul_le_mul_of_nonneg_right ?_ hV⟩
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

theorem f1T_ge (hA : 0 < A) (hB : 0 < B) (hB1 : B ≤ 1) (hV : 0 ≤ V) : ∀ i ≤ 20, 1 ≤ f1T A B V i
  | 0, _ => by
    rw [f1T]
    have := f1c_ge hA (k := 21) (by norm_num)
    have := div_nonneg (f1v_nn hA hB hB1 hV (k := 21) (by norm_num)).1 (zero_le_one.trans (f1d_ge hA (k := 21) (by norm_num)))
    linarith
  | i + 1, hi => by
    have ih := f1T_ge hA hB hB1 hV i (by omega)
    rw [f1T]
    have hk : 1 ≤ 20 - i := by omega
    obtain ⟨v0, v1⟩ := f1v_nn hA hB hB1 hV hk
    have := f1c_ge hA hk
    have d := f1d_ge hA hk
    have := div_nonneg (v0.trans v1) (zero_le_one.trans ih)
    have := div_nonneg v0 (show 0 ≤ f1d A (20 - i) + f1w A B V (20 - i) / f1T A B V i by linarith)
    linarith

/-- `β` as the terms of the fraction in `V`. -/
private theorem alg0 {m : ℝ} (hA : 0 < A) (q1 : A + 2 * m + 1 ≠ 0) (q2 : A + 2 * m - 1 ≠ 0) (eV : A * (1 - x) * V = x) :
    A * (1 - x) * (1 + 2 * m / A) + A * (1 - x) * ((m + 1 - B) * (1 + m / A) * V) / (1 + (2 * m + 1) / A) + m * (A + B + m - 1) * x / (A + 2 * m - 1) =
      bt A B x m := by
  rw [show A * (1 - x) * ((m + 1 - B) * (1 + m / A) * V) = (m + 1 - B) * (1 + m / A) * (A * (1 - x) * V) by ring, eV]
  have e : 1 + (2 * m + 1) / A = (A + 2 * m + 1) / A := by field_simp; ring
  rw [e]
  unfold bt
  field_simp
  ring

/-- A step in terms of the next `S`. -/
private theorem alg1 {m t : ℝ} (hA : 0 < A) (y0 : 1 - x ≠ 0) (eV : A * (1 - x) * V = x) (d0 : 0 < 1 + (2 * m + 1) / A)
    (h : 1 + (2 * m + 1) / A + (m + 1) * (1 + (m + B) / A) * V / t ≠ 0) (t0 : t ≠ 0) :
    A * (1 - x) * (((m + 1 - B) * (1 + m / A) * V) / (1 + (2 * m + 1) / A + (m + 1) * (1 + (m + B) / A) * V / t)) =
      A * (1 - x) * ((m + 1 - B) * (1 + m / A) * V) / (1 + (2 * m + 1) / A) +
        al A B x (m + 1) / (A * (1 - x) * t + (m + 1) * (A + B + m) * x / (A + 2 * m + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + (2 * m + 1) / A := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (m + 1) * (1 + (m + B) / A) * V := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (m + 1 - B) * (1 + m / A) * V := ⟨_, rfl⟩
  have e1 : d = (A + 2 * m + 1) / A := by rw [hd]; field_simp; ring
  have eS : A * (1 - x) * t + (m + 1) * (A + B + m) * x / (A + 2 * m + 1) = A * (1 - x) * (d * t + w) / d := by
    have : (m + 1) * (A + B + m) * x / (A + 2 * m + 1) = A * (1 - x) * w / d := by
      rw [hw, e1, show A * (1 - x) * ((m + 1) * (1 + (m + B) / A) * V) = (m + 1) * (1 + (m + B) / A) * (A * (1 - x) * V) by ring, eV]; field_simp; ring
    have d1 : d ≠ 0 := by rw [hd]; exact d0.ne'
    rw [this]; field_simp
  have eal : al A B x (m + 1) = -((A * (1 - x)) ^ 2 * v * w / d ^ 2) := by
    rw [show (A * (1 - x)) ^ 2 * v * w = (m + 1 - B) * (1 + m / A) * ((m + 1) * (1 + (m + B) / A)) * (A * (1 - x) * V) ^ 2 by rw [hv, hw]; ring, eV, e1]
    unfold al
    rw [show A + 2 * (m + 1) - 1 = A + 2 * m + 1 by ring]
    field_simp; ring
  rw [eS, eal, ← hd, ← hw, ← hv]
  rw [← hd] at d0 h
  rw [← hw] at h
  have h' : d * t + w ≠ 0 := by
    intro c; apply h
    rw [show d + w / t = (d * t + w) / t by field_simp, c, zero_div]
  have d1 := d0.ne'
  rw [show d + w / t = (d * t + w) / t by field_simp]
  field_simp
  ring

/-- **The value.** -/
theorem fr1T_eq (hA : 8 ≤ A) (hB : 0 < B) (hB1 : B ≤ 1) (h0 : 0 < x) (h1 : x < 1) :
    qn A B x 21 = A * (1 - x) * f1T A B (x / ((1 - x) * A)) 20 * pn A B x 21 := by
  have A0 : 0 < A := by linarith only [hA]
  have y0 : 0 < 1 - x := by linarith only [h1]
  obtain ⟨V, hV⟩ : ∃ V, V = x / ((1 - x) * A) := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; positivity
  have eV : A * (1 - x) * V = x := by rw [hV]; field_simp
  rw [← hV]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun k => A * (1 - x) * f1T A B V (20 - k) + k * (A + B + k - 1) * x / (A + 2 * k - 1) := ⟨_, rfl⟩
  have pos : ∀ k ≤ 20, 0 < S k := fun k hk => by
    have t := f1T_ge A0 hB hB1 V0 (20 - k) (by omega)
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have t1 : 0 < A * (1 - x) * f1T A B V (20 - k) := mul_pos (mul_pos A0 y0) (by linarith)
    have t2 : 0 ≤ k * (A + B + k - 1) * x / (A + 2 * k - 1) := div_nonneg (mul_nonneg (mul_nonneg k0 (by linarith)) h0.le) (by linarith)
    rw [hS]; dsimp only; linarith
  have fb := frac_back (a := A) (b := B) (x := x) (S := S) (n := 19) ?_ (fun k hk => ?_) fun k _ hk => (pos k hk).ne'
  · rw [show (19 + 2 : ℕ) = 21 by norm_num] at fb
    rw [fb, hS]; norm_num
  · rw [hS]; dsimp only
    rw [Nat.sub_self, f1T]
    have g := alg0 (A := A) (B := B) (m := 20) A0 (by linarith) (by linarith) eV
    rw [show (19 + 1 : ℕ) = 20 by norm_num]
    push_cast
    rw [← g]
    unfold f1c f1v f1d
    push_cast
    norm_num
    ring
  · -- one step
    have p := pos (k + 1) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, t = f1T A B V (20 - (k + 1)) := ⟨_, rfl⟩
    have t1 : 1 ≤ t := ht ▸ f1T_ge A0 hB hB1 V0 _ (by omega)
    have e1 : 20 - k = (20 - (k + 1)) + 1 := by omega
    have e2 : 20 - (20 - (k + 1)) = k + 1 := by omega
    have hSk : S (k + 1) = A * (1 - x) * t + ((k + 1 : ℕ) : ℝ) * (A + B + ((k + 1 : ℕ) : ℝ) - 1) * x / (A + 2 * ((k + 1 : ℕ) : ℝ) - 1) := by rw [hS, ht]
    have hSk0 : S k = A * (1 - x) * (f1c A (k + 1) + f1v A B V (k + 1) / (f1d A (k + 1) + f1w A B V (k + 1) / t)) + k * (A + B + k - 1) * x / (A + 2 * k - 1) := by
      rw [hS]; dsimp only; rw [e1, f1T, e2, ← ht]
    rw [hSk] at p ⊢
    rw [hSk0]
    clear hSk hSk0 hS pos ht e1 e2 hk
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = k := ⟨_, rfl⟩
    have q1 : 0 < A + 2 * m + 1 := by linarith
    have q2 : 0 < A + 2 * m - 1 := by linarith
    have d0 : 0 < 1 + (2 * m + 1) / A := by have := div_nonneg (show 0 ≤ 2 * m + 1 by linarith) A0.le; linarith
    have w0 : 0 ≤ (m + 1) * (1 + (m + B) / A) * V / t :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by have := div_nonneg (show 0 ≤ m + B by linarith) A0.le; linarith)) V0) (by linarith)
    have g0 := alg0 (B := B) (V := V) A0 q1.ne' q2.ne' eV
    have g1 := alg1 (B := B) (V := V) (t := t) A0 y0.ne' eV d0 (by linarith) (by linarith)
    unfold f1c f1v f1d f1w
    push_cast
    rw [← hm, ← g0]
    rw [show (2 * (m + 1) - 2) = 2 * m by ring, show m + 1 - 1 = m by ring, show 2 * (m + 1) - 1 = 2 * m + 1 by ring, show A + B + (m + 1) - 1 = A + B + m by ring,
      show A + 2 * (m + 1) - 1 = A + 2 * m + 1 by ring, mul_add (A * (1 - x)), g1]
    ring

/-! The step on errors. -/

/-- A step halves the relative error: `|v1·v2| ≤ (c·D + v1)(d·T + v2)/2`. -/
private theorem half {v w t : ℝ} (v0 : 0 ≤ v) (vw : v ≤ w) (w7 : w ≤ 7) (t1 : 1 ≤ t) : 2 * (v * w) ≤ (1 + w / t + v) * (t + w) := by
  have t0 : 0 < t := by linarith
  have w0 : 0 ≤ w := v0.trans vw
  have e : (1 + w / t + v) * (t + w) = t + 2 * w + v * t + v * w + w ^ 2 / t := by field_simp; ring
  rw [e]
  have k : v * w ≤ t + 2 * w + v * t + w ^ 2 / t := by
    rcases le_total v 2 with z2 | z2
    · have := mul_le_mul_of_nonneg_right z2 w0
      have : 0 ≤ v * t + w ^ 2 / t := by positivity
      linarith
    · have z : 0 < v := by linarith
      have s := sq_nonneg (2 * v * t - (v - 2) * w)
      have d : 0 ≤ (4 * v - (v - 2) ^ 2) * w ^ 2 := mul_nonneg (by nlinarith only [z2, vw, w7]) (sq_nonneg w)
      have q : 0 ≤ 4 * v * (t * (v * t + w ^ 2 / t + 2 * w - v * w)) := by
        have : 4 * v * (t * (v * t + w ^ 2 / t + 2 * w - v * w)) = (2 * v * t - (v - 2) * w) ^ 2 + (4 * v - (v - 2) ^ 2) * w ^ 2 := by field_simp; ring
        rw [this]; linarith only [s, d]
      have := (mul_nonneg_iff_of_pos_left (show 0 < 4 * v by linarith)).1 q
      have := (mul_nonneg_iff_of_pos_left t0).1 this
      linarith
  linarith only [k]

/-- `D = d + w/T`: the error of `T` enters by its share. -/
theorem err_D {d w t s e η : ℝ} (d1 : 1 ≤ d) (w0 : 0 ≤ w) (t1 : 1 ≤ t) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 40) (hs : |s - t| ≤ e * t) {r : ℝ}
    (hη : 0 ≤ η) (h1 : η ≤ 1 / 2 ^ 40) (hr : |r - (d + w / s)| ≤ η * (d + w / s)) :
    0 < s ∧ |r - (d + w / t)| ≤ (η * (1 + 1 / 2 ^ 38)) * (d + w / t) + e * (1 + 1 / 2 ^ 38) * (w / t) := by
  have t0 : 0 < t := by linarith
  have a := abs_le.1 hs
  have et := mul_le_mul_of_nonneg_right e1 t0.le
  have s0 : 0 < s := by norm_num at et; linarith only [a.1, et, t0]
  refine ⟨s0, ?_⟩
  have q : |w / s - w / t| ≤ e * (1 + 1 / 2 ^ 39) * (w / t) := by
    rw [show w / s - w / t = w / t * ((t - s) / s) by field_simp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w / t), abs_div, abs_of_pos s0, abs_sub_comm, mul_comm (w
        / t)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ s0]
    refine hs.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ e0
    norm_num at et ⊢; linarith only [a.1, et, t0]
  have wt : 0 ≤ w / t := by positivity
  have q' := abs_le.1 q
  have t2 := (abs_sub_le r (d + w / s) (d + w / t)).trans (add_le_add hr (le_of_eq (by rw [add_sub_add_left_eq_sub])))
  refine (t2.trans (add_le_add_right q _)).trans ?_
  have k := mul_le_mul_of_nonneg_left (show d + w / s ≤ d + w / t + e * (1 + 1 / 2 ^ 39) * (w / t) by linarith only [q'.2]) hη
  have e2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ e * (1 + 1 / 2 ^ 39) * (w / t) by positivity)
  have ew : 0 ≤ e * (w / t) := by positivity
  have hd : 0 ≤ η * (d + w / t) := by positivity
  rw [show e * (1 + 1 / 2 ^ 38) * (w / t) = (1 + 1 / 2 ^ 38) * (e * (w / t)) by ring, show η * (1 + 1 / 2 ^ 38) * (d + w / t) = (1 + 1 / 2 ^ 38) * (η *
      (d + w / t)) by ring]
  rw [show e * (1 + 1 / 2 ^ 39) * (w / t) = (1 + 1 / 2 ^ 39) * (e * (w / t)) by ring] at k e2 ⊢
  rw [mul_add] at k
  norm_num at k e2 ⊢
  linarith only [k, e2, ew, hd]

/-- **A step of the fraction on the errors.** -/
theorem err_T {c d v w t s e η : ℝ} (c1 : 1 ≤ c) (d1 : 1 ≤ d) (v0 : 0 ≤ v) (vw : v ≤ w) (w7 : w ≤ 7) (t1 : 1 ≤ t) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 41)
    (hs : |s - t| ≤ e * t) {r r' : ℝ} (hη : 0 ≤ η) (h1 : η ≤ 1 / 2 ^ 42) (hr : |r - (d + w / s)| ≤ η * (d + w / s)) (hr' : |r' - (c + v / r)| ≤ η * (c + v / r)) :
    0 < r ∧ |r' - (c + v / (d + w / t))| ≤ (2 * η + e / 2) * (1 + 1 / 2 ^ 35) * (c + v / (d + w / t)) := by
  have t0 : 0 < t := by linarith
  have w0 : 0 ≤ w := v0.trans vw
  obtain ⟨s0, hD⟩ := err_D d1 w0 t1 e0 (e1.trans (by norm_num)) hs hη (h1.trans (by norm_num)) hr
  obtain ⟨D, hD'⟩ : ∃ D, D = d + w / t := ⟨_, rfl⟩
  have wt : 0 ≤ w / t := by positivity
  have D1 : 1 ≤ D := by rw [hD']; linarith
  have D0 : 0 < D := by linarith
  rw [← hD'] at hD ⊢
  have wD : w / t ≤ D := by rw [hD']; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = η * (1 + 1 / 2 ^ 38) + e * (1 + 1 / 2 ^ 38) * (w / t / D) := ⟨_, rfl⟩
  have sh0 : 0 ≤ w / t / D := by positivity
  have sh1 : w / t / D ≤ 1 := (div_le_one D0).2 wD
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have esh := mul_le_mul_of_nonneg_left sh1 e0
  have δ1 : δ ≤ 1 / 2 ^ 40 := by
    rw [hδ, show η * (1 + 1 / 2 ^ 38) + e * (1 + 1 / 2 ^ 38) * (w / t / D) = (1 + 1 / 2 ^ 38) * (η + e * (w / t / D)) by ring]
    norm_num at h1 e1 ⊢; linarith only [h1, e1, esh, hη, e0]
  have hD2 : |r - D| ≤ δ * D := by
    refine hD.trans (le_of_eq ?_)
    rw [hδ]; field_simp
  obtain ⟨r0, hT⟩ := err_D (d := c) (w := v) (t := D) (s := r) c1 v0 D1 δ0 δ1 hD2 hη (h1.trans (by norm_num)) hr'
  refine ⟨r0, hT.trans ?_⟩
  -- the share of `δ`
  obtain ⟨T', hT'⟩ : ∃ T', T' = c + v / D := ⟨_, rfl⟩
  have vD : 0 ≤ v / D := by positivity
  have T1 : 1 ≤ T' := by rw [hT']; linarith
  rw [← hT']
  have sv : v / D ≤ T' := by rw [hT']; linarith
  -- `(v/D)(w/t/D) ≤ T'/2`
  have key : v / D * (w / t / D) ≤ 1 / 2 * T' := by
    have h := half v0 vw w7 t1
    have m : (1 + w / t + v) * (t + w) ≤ (c * D + v) * (D * t) := by
      have a1 : 1 + w / t ≤ D := by rw [hD']; linarith
      have a2 : t + w ≤ D * t := by rw [hD', add_mul, div_mul_cancel₀ _ t0.ne']; nlinarith only [d1, t0]
      have a3 : D ≤ c * D := by nlinarith only [c1, D0]
      exact mul_le_mul (by linarith) a2 (by positivity) (by positivity)
    have e : v / D * (w / t / D) = v * w / (D * t * D) := by field_simp
    have e' : 1 / 2 * T' = (c * D + v) * (D * t) / 2 / (D * t * D) := by rw [hT']; field_simp
    rw [e, e']
    exact div_le_div_of_nonneg_right (by linarith only [h, m]) (by positivity)
  have k1 := mul_le_mul_of_nonneg_left key e0
  have k2 := mul_le_mul_of_nonneg_left sv hη
  have ηT : 0 ≤ η * T' := by positivity
  have eT : 0 ≤ e * T' := by positivity
  rw [hδ, show (η * (1 + 1 / 2 ^ 38) + e * (1 + 1 / 2 ^ 38) * (w / t / D)) * (1 + 1 / 2 ^ 38) * (v / D) =
    (1 + 1 / 2 ^ 38) ^ 2 * (η * (v / D)) + (1 + 1 / 2 ^ 38) ^ 2 * (e * (v / D * (w / t / D))) by ring,
    show (2 * η + e / 2) * (1 + 1 / 2 ^ 35) * T' = (1 + 1 / 2 ^ 35) * (2 * (η * T') + e * T' / 2) by ring,
    show η * (1 + 1 / 2 ^ 38) * T' = (1 + 1 / 2 ^ 38) * (η * T') by ring]
  rw [show e * (1 / 2 * T') = e * T' / 2 by ring] at k1
  norm_num; linarith only [k1, k2, ηT, eT]

end Mathri.Special.BetaincReg.F64
