/-
The right end `S = -s²`, `s = 5043/3200`, of the region below the transition: there `r = s/q`, `g = 1/s³`, `ω = s²·q` and `η = etT q`
(`edgeE`), which is near a polynomial `τ` for which `(1 - s²q)·(3τ + 2qτ')` is near `s³` (`eta_near`); `e^(σ·τ)` is near a polynomial `X` with
`X' ≈ σ·τ'·X` (`exp_near`).
-/
module

public import Mathri.Special.BesselN.Exp
public import Mathri.Special.BesselN.Trans
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

/-- `5043/3200`. -/
noncomputable def sE : ℝ := 5043 / 3200

/-- `n·ln((n + r)/x) - r` at `S = -s²`. -/
noncomputable def etT (q : ℝ) : ℝ := ((Real.log (1 + sE * √q) - Real.log (1 - sE * √q)) / 2 - sE * √q) / √q ^ 3

theorem s_lt {t : ℝ} (h : t ^ 2 ≤ 4 / 25) : sE * t ≤ 2 / 3 := by
  have : t ≤ 2 / 5 := by by_contra c; have := pow_lt_pow_left₀ (not_le.1 c) (by norm_num) (by norm_num : 2 ≠ 0); linarith only [this, h]
  rw [sE]; linarith only [this]

theorem edgeE {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) :
    (0 < xT n q (-sE ^ 2) ∧ xT n q (-sE ^ 2) < n) ∧ rE n (xT n q (-sE ^ 2)) = sE / q ∧ gE n (xT n q (-sE ^ 2)) = 1 / sE ^ 3 ∧
      wE n (xT n q (-sE ^ 2)) = sE ^ 2 * q ∧ etaE n (xT n q (-sE ^ 2)) = etT q := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have t0 := Real.sqrt_pos.2 hq
  have t2 := Real.sq_sqrt hq.le
  have s0 : 0 < sE := by rw [sE]; norm_num
  have st := s_lt (t2.trans_le hq1)
  have st0 := mul_pos s0 t0
  have z : 1 + q * -sE ^ 2 = (1 + sE * √q) * (1 - sE * √q) := by linear_combination -sE ^ 2 * t2.symm
  have z0 : 0 < 1 + q * -sE ^ 2 := by rw [z]; exact mul_pos (by linarith only [st0]) (by linarith only [st])
  have x0 := xT_pos hn z0
  have xs := xT_sq (n := n) z0
  have nt : (n : ℝ) * √q ^ 3 = 1 := by
    refine (sq_eq_sq₀ (by positivity) zero_le_one).1 ?_
    have : (√q ^ 3) ^ 2 = q ^ 3 := by rw [← pow_mul, mul_comm 3 2, pow_mul, t2]
    rw [mul_pow, this]; linarith only [h3]
  have r : rE n (xT n q (-sE ^ 2)) = sE / q := by
    have : (n : ℝ) ^ 2 - xT n q (-sE ^ 2) ^ 2 = (sE / q) ^ 2 := by
      rw [xs]; field_simp; linear_combination sE ^ 2 * h3
    rw [rE, this, Real.sqrt_sq (by positivity)]
  refine ⟨⟨x0, ?_⟩, r, ?_, ?_, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 n0.le ?_
    rw [xs]
    have : 0 < (n : ℝ) ^ 2 * (q * sE ^ 2) := by positivity
    linarith only [this]
  · rw [gE, r]; field_simp; linear_combination h3
  · rw [wE, xs]; field_simp; ring
  · have rn : sE / q = n * (sE * √q) := by
      rw [div_eq_iff hq.ne']
      calc sE = sE * (n * √q ^ 3) := by rw [nt, mul_one]
        _ = n * (sE * √q) * √q ^ 2 := by ring
        _ = _ := by rw [t2]
    have e3 : (n : ℝ) = 1 / √q ^ 3 := by rw [eq_div_iff (by positivity)]; exact nt
    have p1 : 0 < 1 + sE * √q := by linarith only [st0]
    have p2 : 0 < 1 - sE * √q := by linarith only [st]
    have l : Real.log (xT n q (-sE ^ 2)) = Real.log n + (Real.log (1 + sE * √q) + Real.log (1 - sE * √q)) / 2 := by
      rw [xT, z, Real.log_mul n0.ne' (Real.sqrt_pos.2 (mul_pos p1 p2)).ne', Real.log_sqrt (mul_pos p1 p2).le, Real.log_mul p1.ne' p2.ne']
    rw [etaE, r, rn, show (n : ℝ) + n * (sE * √q) = n * (1 + sE * √q) by ring, Real.log_mul n0.ne' p1.ne', l, etT, e3]
    ring

theorem eta_near {f f' : ℝ → ℝ} {ε : ℝ} (hf : ∀ q, HasDerivAt f (f' q) q)
    (h : ∀ q, 0 ≤ q → q ≤ 4 / 25 → |(1 - sE ^ 2 * q) * (3 * f q + 2 * q * f' q) - sE ^ 3| ≤ ε) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) :
    |f q - etT q| ≤ ε := by
  have t0 := Real.sqrt_pos.2 hq
  have t2 := Real.sq_sqrt hq.le
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h q hq.le hq1)
  have s0 : 0 < sE := by rw [sE]; norm_num
  have q1 : ∀ t, 0 ≤ t → t ≤ √q → t ^ 2 ≤ 4 / 25 := fun t a b => ((pow_le_pow_left₀ a b 2).trans_eq t2).trans hq1
  have := abs_sub_le_of (l := 0) (r := √q)
    (f := fun t => t ^ 3 * f (t ^ 2) - ((Real.log (1 + sE * t) - Real.log (1 - sE * t)) / 2 - sE * t))
    (f' := fun t => t ^ 2 * ((1 - sE ^ 2 * t ^ 2) * (3 * f (t ^ 2) + 2 * t ^ 2 * f' (t ^ 2)) - sE ^ 3) / (1 - sE ^ 2 * t ^ 2))
    (B := fun t => ε * t ^ 3) (B' := fun t => ε * (3 * t ^ 2)) (fun t a b => by
      have st := s_lt (q1 t a b)
      have st0 := mul_nonneg s0.le a
      have p1 : 1 + sE * t ≠ 0 := by linarith only [st0]
      have p2 : 1 - sE * t ≠ 0 := by linarith only [st]
      have m := (hasDerivAt_id t).const_mul sE
      have b := ((hasDerivAt_pow 3 t).mul ((hf (t ^ 2)).comp t (hasDerivAt_pow 2 t))).sub
        ((((m.const_add 1).log p1).sub ((m.const_sub 1).log p2)).div_const 2 |>.sub m)
      refine b.congr_deriv ?_
      have p3 : 1 - sE ^ 2 * t ^ 2 = (1 + sE * t) * (1 - sE * t) := by ring
      have p4 : 1 - sE ^ 2 * t ^ 2 ≠ 0 := by rw [p3]; exact mul_ne_zero p1 p2
      simp only [id, Function.comp]
      have i1 : 1 / (1 + sE * t) * (1 + sE * t) = 1 := one_div_mul_cancel p1
      have i2 : 1 / (1 - sE * t) * (1 - sE * t) = 1 := one_div_mul_cancel p2
      rw [eq_div_iff p4, show sE * 1 / (1 + sE * t) = sE * (1 / (1 + sE * t)) by ring, show -(sE * 1) / (1 - sE * t) = -sE * (1 / (1 - sE * t)) by ring]
      generalize 1 / (1 + sE * t) = I₁ at *
      generalize 1 / (1 - sE * t) = I₂ at *
      push_cast
      linear_combination -(sE / 2 * (1 - sE * t)) * i1 - sE / 2 * (1 + sE * t) * i2)
    (fun t _ _ => ((hasDerivAt_pow 3 t).const_mul ε).congr_deriv (by push_cast; ring)) (fun t a b => by
      have st := s_lt (q1 t a b)
      have st0 := mul_nonneg s0.le a
      have z : 1 / 3 ≤ 1 - sE ^ 2 * t ^ 2 := by
        have := mul_le_mul st st st0 (by norm_num); linarith only [this]
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (by linarith only [z] : 0 < 1 - sE ^ 2 * t ^ 2),
        div_le_iff₀ (by linarith only [z])]
      have a1 := mul_le_mul_of_nonneg_left (h (t ^ 2) (sq_nonneg t) (q1 t a b)) (sq_nonneg t)
      have a2 := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ ε * (3 * t ^ 2))
      linarith only [a1, a2]) (t := 0) le_rfl t0.le
  have z : (0 : ℝ) ^ 3 * f (0 ^ 2) - ((Real.log (1 + sE * 0) - Real.log (1 - sE * 0)) / 2 - sE * 0) = 0 := by simp
  rw [z, zero_sub, abs_neg, t2] at this
  have t3 : 0 < √q ^ 3 := by positivity
  have e : f q - etT q = (√q ^ 3 * f q - ((Real.log (1 + sE * √q) - Real.log (1 - sE * √q)) / 2 - sE * √q)) / √q ^ 3 := by
    rw [etT]; field_simp
  rw [e, abs_div, abs_of_pos t3, div_le_iff₀ t3]
  linarith only [this]

theorem exp_near {τ τ' X X' : ℝ → ℝ} {σ ε ε₀ : ℝ} (hσ : |σ| = 1) (hτ : ∀ b, HasDerivAt τ (τ' b) b) (hX : ∀ b, HasDerivAt X (X' b) b)
    (h : ∀ b, 0 ≤ b → b ≤ 1 → |X' b - σ * τ' b * X b| ≤ ε) (h0 : |X 0 - Real.exp (σ * τ 0)| ≤ ε₀)
    (hd : ∀ b, 0 ≤ b → b ≤ 1 → 1 ≤ τ b ∧ τ b ≤ 2) {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) : |X b - Real.exp (σ * τ b)| ≤ 3 * (ε + ε₀) := by
  have ε1 : 0 ≤ ε := (abs_nonneg _).trans (h 0 le_rfl zero_le_one)
  have ε2 : 0 ≤ ε₀ := (abs_nonneg _).trans h0
  have E : ∀ s, 0 ≤ s → s ≤ 1 → Real.exp (σ * τ b) * Real.exp (-(σ * τ s)) ≤ 3 := fun s a c => by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have t : |τ b - τ s| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hd b b0 b1, hd s a c]
    calc σ * τ b + -(σ * τ s) = σ * (τ b - τ s) := by ring
      _ ≤ |σ * (τ b - τ s)| := le_abs_self _
      _ ≤ 1 := by rw [abs_mul, hσ, one_mul]; exact t
  have D : ∀ s, HasDerivAt (fun s => Real.exp (σ * τ b) * (X s * Real.exp (-(σ * τ s))))
      (Real.exp (σ * τ b) * Real.exp (-(σ * τ s)) * (X' s - σ * τ' s * X s)) s := fun s =>
    (((hX s).mul (((hτ s).const_mul σ).neg.exp)).const_mul _).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have v := abs_sub_le_of (l := 0) (r := b) (fun s _ _ => (D s).neg.congr_deriv rfl) (B := fun s => 3 * ε * s) (B' := fun _ => 3 * ε)
    (fun s _ _ => ((hasDerivAt_id s).const_mul (3 * ε)).congr_deriv (by ring)) (fun s a c => by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul (E s a (c.trans b1)) (h s a (c.trans b1)) (abs_nonneg _) (by norm_num)) le_rfl b0
  have e1 : Real.exp (σ * τ b) * (X b * Real.exp (-(σ * τ b))) = X b := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have e2 : Real.exp (σ * τ b) * (X 0 * Real.exp (-(σ * τ 0))) - Real.exp (σ * τ b) =
      Real.exp (σ * τ b) * Real.exp (-(σ * τ 0)) * (X 0 - Real.exp (σ * τ 0)) := by
    have : Real.exp (-(σ * τ 0)) * Real.exp (σ * τ 0) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination Real.exp (σ * τ b) * this
  have w : |Real.exp (σ * τ b) * Real.exp (-(σ * τ 0)) * (X 0 - Real.exp (σ * τ 0))| ≤ 3 * ε₀ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul (E 0 le_rfl zero_le_one) h0 (abs_nonneg _) (by norm_num)
  rw [← e2] at w
  simp only [Pi.neg_apply] at v
  rw [e1] at v
  have b2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 3 * ε)
  rw [abs_le] at v w ⊢
  constructor <;> linarith only [v.1, v.2, w.1, w.2, b2]

end Mathri.Special.BesselN
