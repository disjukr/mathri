/-
`J_n(x)`, `Y_n(x)` and `x·f'(x)` near `x = n` as the program sums them: with `Y = n^(-1/3)`, `ι = 2^(1/3)/(κ'·√π)`, `R = ι·Q(t)` and `D = ι·Q'(t)`,
* `f = Y·κ'·√S·(R·(1 + α) - β·D + E)` (`val_eq`);
* `x·f' = Y·κ'·√S·(θ/S)·(D + c'·R + …)`, `c' = cφ·S/θ` (`der_eq`),
and the bounds of the small terms (`al_le`, `a1_le`, `b1_le`).
-/
module

public import Mathri.Special.BesselN.F64.Rel
public import Mathri.Special.BesselN.F64.TurnTab
import Mathri.Special.BesselN.F64.Cert.TransZ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64.TurnErr

open TransForm (TF)
open TransErr (θn θn_cube θn_ge tE tV range)

/-- The small terms at `t = θ·σ`. -/
noncomputable def al (n : ℕ) (σ : ℝ) : ℝ := tf 100 TransData.mA (512 / θn n ^ 3) σ - 1
noncomputable def be (n : ℕ) (σ : ℝ) : ℝ := -(tf 100 TransData.mB (512 / θn n ^ 3) σ / θn n ^ 2)
noncomputable def a1 (n : ℕ) (σ : ℝ) : ℝ := (tf₁ 100 TransData.mA (512 / θn n ^ 3) σ - σ * tf 100 TransData.mB (512 / θn n ^ 3) σ) / θn n
noncomputable def b1 (n : ℕ) (σ : ℝ) : ℝ := al n σ + tf₁ 100 TransData.mB (512 / θn n ^ 3) σ / θn n ^ 3

theorem tf_eq (n : ℕ) (Q Q₁ : ℝ → ℝ) (t : ℝ) : TF.f (θn n) Q Q₁ t = Q t * (1 + al n (t / θn n)) - be n (t / θn n) * Q₁ t := by
  rw [TPol.f, al, be]; show tf 100 TransData.mA _ _ * _ + tf 100 TransData.mB _ _ * _ / _ = _; ring

theorem tf₁_eq (n : ℕ) (Q Q₁ : ℝ → ℝ) (t : ℝ) : TF.f₁ (θn n) Q Q₁ t = Q₁ t + a1 n (t / θn n) * Q t + b1 n (t / θn n) * Q₁ t := by
  rw [TPol.f₁, a1, b1, al]
  show (tf₁ 100 TransData.mA _ _ - _ * tf 100 TransData.mB _ _) * _ / _ + (tf 100 TransData.mA _ _ + tf₁ 100 TransData.mB _ _ / _) * _ = _; ring

/-- The scale: `√(2/π)/√θ = Y·κ·/√π`. -/
theorem scale {n : ℕ} (hn : 16 ≤ n) {Y ι : ℝ} (Y0 : 0 < Y) (hY : Y ^ 3 * n = 1) (i0 : 0 < ι) (hι : (ι * κ') ^ 3 * √Real.pi ^ 3 = 2) :
    √(2 / Real.pi) / √(θn n) = Y * κ' * ι := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have k0 : 0 < κ' := lt_of_lt_of_le (by norm_num) κ'_ge
  have hp := Real.pi_pos
  have s0 : 0 < √Real.pi := Real.sqrt_pos.2 hp
  have n0 : (0 : ℝ) < n := by have : (16 : ℝ) ≤ n := by exact_mod_cast hn
                              linarith only [this]
  have hs := Real.sq_sqrt hp.le
  have ht := Real.sq_sqrt p.le
  have h2 := Real.sq_sqrt (show 0 ≤ 2 / Real.pi by positivity)
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (6 : ℕ) ≠ 0)).1 ?_
  have e1 : (√(2 / Real.pi) / √(θn n)) ^ 6 = 4 / (Real.pi ^ 3 * n ^ 2) := by
    rw [div_pow, show √(2 / Real.pi) ^ 6 = (√(2 / Real.pi) ^ 2) ^ 3 by ring, show √(θn n) ^ 6 = (√(θn n) ^ 2) ^ 3 by ring, h2, ht, θn_cube]
    field_simp; norm_num
  have e2 : (ι * κ') ^ 6 * Real.pi ^ 3 = 4 := by
    have : (ι * κ') ^ 6 * (√Real.pi ^ 2) ^ 3 = ((ι * κ') ^ 3 * √Real.pi ^ 3) ^ 2 := by ring
    rw [hs, hι] at this; rw [this]; norm_num
  have e3 : Y ^ 6 * (n : ℝ) ^ 2 = 1 := by
    have : Y ^ 6 * (n : ℝ) ^ 2 = (Y ^ 3 * n) ^ 2 := by ring
    rw [this, hY]; norm_num
  rw [e1, div_eq_iff (by positivity)]
  linear_combination (-(1 : ℝ)) * e2 * (Y ^ 6 * (n : ℝ) ^ 2) - 4 * e3

/-- The value. -/
theorem val_eq (f₀ f₁ : ℝ → ℝ) (a : List ℤ) {n : ℕ} (hn : 16 ≤ n) {t Y ι : ℝ} (t0 : -(129 / 25) ≤ t) (t1 : t ≤ 133 / 200 * θn n) (hs : √(2 / Real.pi) / √(θn n) = Y * κ' * ι) :
    sN f₀ f₁ n (TF.x n (t / θn n)) = Y * (κ' * √(TF.S (t / θn n))) *
      (ι * aQ 100 a t * (1 + al n (t / θn n)) - be n (t / θn n) * (ι * aQ₁ 100 a t) + ι * tE f₀ f₁ a n t) := by
  have p : 0 < √(θn n) := Real.sqrt_pos.2 (by linarith only [θn_ge hn])
  have v := Trans.value f₀ f₁ a hn t0 t1
  rw [tf_eq] at v
  rw [← mul_right_inj' p.ne', v, (div_eq_iff p.ne').1 hs]; ring

/-- `x·f'`. -/
theorem der_eq (f₀ f₁ : ℝ → ℝ) (a : List ℤ) {n : ℕ} (hn : 16 ≤ n) {t Y ι : ℝ} (S0 : 0 < TF.S (t / θn n)) (hs : √(2 / Real.pi) / √(θn n) = Y * κ' * ι) :
    dN f₀ f₁ n (TF.x n (t / θn n)) = Y * (κ' * √(TF.S (t / θn n))) * (θn n / TF.S (t / θn n) *
      (ι * aQ₁ 100 a t + cφ (t / θn n) * TF.S (t / θn n) / θn n * (ι * aQ 100 a t) + (a1 n (t / θn n) * (ι * aQ 100 a t) + b1 n (t / θn n) * (ι * aQ₁ 100 a t) +
        ι * tV f₀ f₁ a n t + cφ (t / θn n) * TF.S (t / θn n) / θn n * (al n (t / θn n) * (ι * aQ 100 a t) - be n (t / θn n) * (ι * aQ₁ 100 a t) +
          ι * tE f₀ f₁ a n t)))) := by
  have hθ : 0 < θn n := by linarith only [θn_ge hn]
  have p : 0 < √(θn n) := Real.sqrt_pos.2 hθ
  have q : 0 < √(2 / Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have r0 : 0 < √(TF.S (t / θn n)) := Real.sqrt_pos.2 S0
  have hr := Real.sq_sqrt S0.le
  have e : tE f₀ f₁ a n t = √(θn n) / √(2 / Real.pi) * (sN f₀ f₁ n (TF.x n (t / θn n)) / √(TF.S (t / θn n))) - TF.f (θn n) (aQ 100 a) (aQ₁ 100 a) t := rfl
  have v : tV f₀ f₁ a n t = √(θn n) / √(2 / Real.pi) / θn n * (√(TF.S (t / θn n)) * dN f₀ f₁ n (TF.x n (t / θn n)) -
      TF.L (t / θn n) / 2 * (sN f₀ f₁ n (TF.x n (t / θn n)) / √(TF.S (t / θn n)))) - TF.f₁ (θn n) (aQ 100 a) (aQ₁ 100 a) t := rfl
  rw [tf_eq] at e
  rw [tf₁_eq] at v
  rw [cφ]
  generalize tE f₀ f₁ a n t = E at *
  generalize tV f₀ f₁ a n t = V at *
  generalize a1 n (t / θn n) = A at *
  generalize b1 n (t / θn n) = B at *
  generalize al n (t / θn n) = α at *
  generalize be n (t / θn n) = β at *
  generalize dN f₀ f₁ n (TF.x n (t / θn n)) = d at *
  generalize sN f₀ f₁ n (TF.x n (t / θn n)) = y at *
  generalize TF.L (t / θn n) = L at *
  generalize aQ 100 a t = Q at *
  generalize aQ₁ 100 a t = Q₁ at *
  generalize TF.S (t / θn n) = S at *
  have ht := Real.sq_sqrt hθ.le
  generalize √S = r at *
  generalize √(θn n) = s at *
  generalize √(2 / Real.pi) = c at *
  generalize θn n = θ at *
  have h1 : Y * κ' * ι ≠ 0 := by rw [← hs]; positivity
  have hs : c = Y * κ' * ι * s := (div_eq_iff p.ne').1 hs
  -- `Q(1 + α) - βQ₁ + E` and `f₁ + V` in `y` and `d`
  have E' : Q * (1 + α) - β * Q₁ + E = s / c * (y / r) := by linear_combination e
  have V' : Q₁ + A * Q + B * Q₁ + V = s / c / θ * (r * d - L / 2 * (y / r)) := by linear_combination v
  have z : Y * (κ' * r) * (θ / S * (ι * Q₁ + L / (2 * S) * S / θ * (ι * Q) + (A * (ι * Q) + B * (ι * Q₁) + ι * V + L / (2 * S) * S / θ * (α * (ι * Q) - β * (ι * Q₁) + ι * E)))) =
      Y * κ' * ι * r / S * (θ * (Q₁ + A * Q + B * Q₁ + V) + L / 2 * (Q * (1 + α) - β * Q₁ + E)) := by
    field_simp; ring
  rw [z, E', V', show Y * κ' * ι = c / s from (eq_div_iff p.ne').2 hs.symm]
  rw [← hr]; field_simp; ring

/-! ## The small terms -/

def nrm2 : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => Mathri.Poly.l1 r + nrm2 M

theorem ev2_le {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) : ∀ M : List (List ℤ), |ev2 a b M| ≤ nrm2 M
  | [] => by simp [ev2, nrm2]
  | r :: M => by
    have h := ev2_le a0 a1 b0 b1 M
    have k := nrm_spec b0 b1 r
    rw [ev2, nrm2]; push_cast
    have t := abs_add_le (ev1 b r) (a * ev2 a b M)
    rw [abs_mul, abs_of_nonneg a0] at t
    linarith only [t, k, mul_le_of_le_one_left (abs_nonneg (ev2 a b M)) a1, h]

private theorem dA_n : nrm2 (dM TransData.mA) * 100 * 10 ^ 5 ≤ 33 * 131 * 2 ^ 100 := by decide +kernel
private theorem dB_n : nrm2 (dM TransData.mB) * 100 * 1000 ≤ 95 * 131 * 2 ^ 100 := by decide +kernel

private theorem small {M : List (List ℤ)} {u v : ℕ} (h : nrm2 (dM M) * 100 * v ≤ u * 131 * 2 ^ 100) (v0 : 0 < v) {a b σ : ℝ} (ha : a = ta σ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b)
    (b1 : b ≤ 1) : |tf₁ 100 M b σ| ≤ u / v := by
  have k := ev2_le a0 a1 b0 b1 (dM M)
  have h : ((nrm2 (dM M) : ℕ) : ℝ) * 100 * v ≤ u * 131 * 2 ^ 100 := by exact_mod_cast h
  have v0 : (0 : ℝ) < v := by exact_mod_cast v0
  rw [tf₁, tf, ← ha, ← mul_div_assoc, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 100 / 131 by norm_num), abs_of_pos (show (0 : ℝ) < 2 ^ 100 by positivity),
    div_le_div_iff₀ (by positivity) v0]
  have := mul_le_mul_of_nonneg_right k v0.le
  linarith only [this, h]

private theorem dom {n : ℕ} (hn : 16 ≤ n) {σ : ℝ} (h0 : -129 / 200 ≤ σ) (h1 : σ ≤ 133 / 200) :
    0 ≤ ta σ ∧ ta σ ≤ 1 ∧ 0 ≤ 512 / θn n ^ 3 ∧ 512 / θn n ^ 3 ≤ 1 ∧ 512 ≤ θn n ^ 3 := by
  have h : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have := pow_le_pow_left₀ (by norm_num) h 2
  have k : 512 ≤ θn n ^ 3 := by rw [θn_cube]; linarith only [this]
  refine ⟨by rw [ta]; linarith only [h0], by rw [ta]; linarith only [h1], by positivity, ?_, k⟩
  rw [div_le_one (by linarith only [k])]; exact k

/-- `A₁` is `t·β` but for a small rest. -/
theorem a1_le {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (h0 : -129 / 200 ≤ t / θn n) (h1 : t / θn n ≤ 133 / 200) :
    |a1 n (t / θn n)| ≤ |t| * |be n (t / θn n)| + 42 / 10 ^ 6 := by
  obtain ⟨a, b, c, d, _⟩ := dom hn h0 h1
  have k := small dA_n (by norm_num) rfl a b c d
  have g := θn_ge hn
  have p : 0 < θn n := by linarith only [g]
  have e : a1 n (t / θn n) = tf₁ 100 TransData.mA (512 / θn n ^ 3) (t / θn n) / θn n + t * be n (t / θn n) := by rw [a1, be]; field_simp; ring
  rw [e, ← abs_mul]
  refine (abs_add_le _ _).trans ?_
  have : |tf₁ 100 TransData.mA (512 / θn n ^ 3) (t / θn n) / θn n| ≤ 42 / 10 ^ 6 := by
    rw [abs_div, abs_of_pos p, div_le_iff₀ p]; push_cast at k; linarith only [k, g]
  linarith only [this]

theorem b1_le {n : ℕ} (hn : 16 ≤ n) {σ : ℝ} (h0 : -129 / 200 ≤ σ) (h1 : σ ≤ 133 / 200) : |b1 n σ| ≤ |al n σ| + 19 / 10 ^ 5 := by
  obtain ⟨a, b, c, d, g⟩ := dom hn h0 h1
  have k := small dB_n (by norm_num) rfl a b c d
  rw [b1]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  have p : 0 < θn n ^ 3 := by linarith only [g]
  rw [abs_div, abs_of_pos p, div_le_iff₀ p]; push_cast at k; linarith only [k, g]

end Mathri.Special.BesselN.F64.TurnErr
