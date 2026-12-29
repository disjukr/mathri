/-
The dominant solution below the transition where `g = n²/r³` is not small: `dom_z`, `dom_step` of `Mathri.Special.BesselN.ExpY` ask `β + 6·G ≤ 2`.
With `κ + 1 = 1/ω = g·r`, `a²·κ` falls at the rate `2·r - 3·g·r + 1 ≥ (2 - 3·G)·r` (`fall`), and the residual is at most `G·r·a²·κ`: `β + 3·G ≤ 2`
is enough (`wide_z`), for a cell with `g ≥ G₀ > 0` (`wide_step`).
-/
module

public import Mathri.Special.BesselN.ExpY
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN

variable {n x e K l G G₀ β : ℝ} {y d W W₁ W₂ : ℝ → ℝ}

private theorem fall (hx : 0 < x) (h : x < n) : HasDerivAt (fun t => aE 1 n t ^ 2 * kE n t)
    (-(aE 1 n x ^ 2 * kE n x * (2 * rE n x - 3 * (gE n x * rE n x) + 1)) / x) x := by
  refine (((aE_has 1 hx h).fun_pow 2).mul (kE_has hx h)).congr_deriv ?_
  obtain ⟨e1, e2⟩ := k_r hx h
  have e3 : wE n x * (gE n x * rE n x) = 1 := by rw [← e2]; exact mul_one_div_cancel (wE_pos hx h).ne'
  have e4 : kE n x = gE n x * rE n x - 1 := by rw [e1]; linear_combination -e3
  have e5 : (wE n x)⁻¹ = gE n x * rE n x := by rw [← e2, one_div]
  push_cast; rw [div_eq_mul_inv (2 * kE n x) (wE n x), e5, e4]; ring

private theorem i_has (hx : 0 < x) (h : x < n) : HasDerivAt (fun t => 1 / aE 1 n t ^ 2) ((2 * rE n x - kE n x) / aE 1 n x ^ 2 / x) x := by
  have := (aE_pos 1 hx h).ne'
  refine ((hasDerivAt_const x (1 : ℝ)).div ((aE_has 1 hx h).fun_pow 2) (by positivity)).congr_deriv ?_
  push_cast; field_simp; ring

private theorem k_le (hx : 0 < x) (h : x < n) (hG : gE n x ≤ G) : kE n x ≤ G * rE n x := by
  rw [(k_r hx h).1]
  have g0 := gE_pos hx h
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left g0.le (by linarith only [wE_pos hx h])).trans hG) (rE_pos hx h).le

theorem wide_z (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) {M M' : ℝ} (β0 : 0 < β) (hG : gE n e ≤ G) (hβ : β + 3 * G ≤ 2)
    (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M') (hM : ∀ t, l ≤ t → t ≤ e → |y t / (aE 1 n t * W t)| ≤ M) {t : ℝ} (h1 : l ≤ t) (h2 : t ≤ e) :
    |zE 1 n y d W W₁ t| ≤ |zE 1 n y d W W₁ e| + M * K * M' * G / β * (aE 1 n t ^ 2 * kE n t) := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.hR t h1 h2)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM t h1 h2)
  have M1 : 0 < M' := (h.hW t h1 h2).trans_le (hM' t h1 h2)
  have G0 : 0 < G := (gE_pos (h.l0 e (h1.trans h2)) h.en).trans_le hG
  have c : 0 ≤ M * K * M' * G / β := by positivity
  have := abs_sub_le_of (f := zE 1 n y d W W₁) (B := fun s => -(M * K * M' * G / β) * (aE 1 n s ^ 2 * kE n s)) (fun s a b => h.z_has a b)
    (fun s a b => (fall (h.l0 s a) (b.trans_lt h.en)).const_mul _) (fun s a b => by
      have s0 := h.l0 s a; have sn := b.trans_lt h.en
      have a0 := aE_pos 1 s0 sn; have k0 := kE_pos s0 sn; have r0 := rE_pos s0 sn
      have W0 := h.hW s a b
      have hy := hM s a b
      have f0 : 0 < aE 1 n s * W s := by positivity
      rw [abs_div, abs_of_pos f0, div_le_iff₀ f0] at hy
      refine (h.z_le a b hy).trans ?_
      rw [← mul_div_assoc (-(M * K * M' * G / β))]
      refine div_le_div_of_nonneg_right ?_ s0.le
      have gG := (gE_mono s0 b h.en).1.trans hG
      have q1 := mul_le_mul_of_nonneg_right gG r0.le
      have c1 : β * rE n s ≤ 2 * rE n s - 3 * (gE n s * rE n s) + 1 := by linarith only [q1, mul_le_mul_of_nonneg_right hβ r0.le]
      have c2 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ M * K * M' * G / β * (aE 1 n s ^ 2 * kE n s))
      have c3 : M * K * M' * G / β * (aE 1 n s ^ 2 * kE n s) * (β * rE n s) = M * K * aE 1 n s ^ 2 * kE n s * M' * (G * rE n s) := by field_simp
      have c4 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ M * K * aE 1 n s ^ 2 * kE n s * M')
      have c5 := mul_le_mul_of_nonneg_left (hM' s a b) (by have := gE_pos s0 sn; positivity : 0 ≤ M * K * aE 1 n s ^ 2 * kE n s * (gE n s * rE n s))
      rw [show kE n s / wE n s = kE n s * (1 / wE n s) by ring, (k_r s0 sn).2]
      linarith only [c2, c3, c4, c5]) h1 h2
  have p2 := mul_nonneg c (mul_pos (pow_pos (aE_pos 1 (h.l0 e (h1.trans h2)) h.en) 2) (kE_pos (h.l0 e (h1.trans h2)) h.en)).le
  have := abs_sub_abs_le_abs_sub (zE 1 n y d W W₁ t) (zE 1 n y d W W₁ e)
  linarith only [this, ‹|_ - _| ≤ _›, p2]

/-- One cell with `g ≥ G₀`, from `e` to `l`. -/
theorem wide_step (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) (hl : l ≤ e) {m M' : ℝ} (m0 : 0 < m) (β0 : 0 < β) (hG : gE n e ≤ G) (hβ : β + 3 * G ≤ 2)
    (g0 : 0 < G₀) (hg : ∀ t, l ≤ t → t ≤ e → G₀ ≤ gE n t)
    (hm : ∀ t, l ≤ t → t ≤ e → m ≤ W t) (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M') {c E ζ p q : ℝ} (hE : |y e / (aE 1 n e * W e) - c| ≤ E)
    (hζ : |zE 1 n y d W W₁ e| ≤ ζ * (aE 1 n e ^ 2 * rE n e)) (hp : ζ / (m ^ 2 * (2 - G)) * (1 - aE 1 n e ^ 2 / aE 1 n l ^ 2) ≤ p) (hq : K * M' * G / (β * m ^ 2) * (G / (3 * G₀)) ≤ q) (q1 : q < 1) :
    |y l / (aE 1 n l * W l) - c| ≤ E + p + (|c| + E + p) / (1 - q) * q ∧
      |zE 1 n y d W W₁ l| ≤ (ζ * (aE 1 n e ^ 2 / aE 1 n l ^ 2) + (|c| + E + p) / (1 - q) * K * M' * G / β * G) * (aE 1 n l ^ 2 * rE n l) := by
  have l0 := h.l0 l le_rfl
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.hR l le_rfl hl)
  have M1 : 0 < M' := m0.trans_le ((hm l le_rfl hl).trans (hM' l le_rfl hl))
  have e0 := l0.trans_le hl
  have re := rE_pos e0 h.en
  have ae := aE_pos 1 e0 h.en
  have G0 : 0 < G := (gE_pos e0 h.en).trans_le hG
  have G2 : 0 < 2 - G := by linarith only [β0, hβ, G0]
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hζ) (by positivity)
  have kr : ∀ t, l ≤ t → t ≤ e → kE n t ≤ G * rE n t := fun t a b =>
    k_le (h.l0 t a) (b.trans_lt h.en) ((gE_mono (h.l0 t a) b h.en).1.trans hG)
  obtain ⟨A, B⟩ := quot_var (f := fun x => y x / (aE 1 n x * W x)) (P := fun x => ζ * aE 1 n e ^ 2 / (m ^ 2 * (2 - G)) * (1 / aE 1 n x ^ 2))
    (P' := fun x => ζ * aE 1 n e ^ 2 / (m ^ 2 * (2 - G)) * ((2 * rE n x - kE n x) / aE 1 n x ^ 2 / x)) (Q := fun x => K * M' * G / (3 * β * m ^ 2 * G₀) * gE n x)
    (Q' := fun x => K * M' * G / (3 * β * m ^ 2 * G₀) * (kE n x * (3 * gE n x) / x)) hl (fun t a b => h.q_has a b)
    (fun t a b => (i_has (h.l0 t a) (b.trans_lt h.en)).const_mul _) (fun t a b => (gE_has (h.l0 t a) (b.trans_lt h.en)).const_mul _)
    (fun t a b => by
      have t0 := h.l0 t a; have tn := b.trans_lt h.en
      have r0 := rE_pos t0 tn; have a0 := aE_pos 1 t0 tn
      have k := kr t a b
      have : 0 ≤ 2 * rE n t - kE n t := by linarith only [k, mul_pos G2 r0]
      positivity)
    (fun t a b => by
      have t0 := h.l0 t a; have tn := b.trans_lt h.en
      have := kE_pos t0 tn; have := gE_pos t0 tn; positivity)
    (fun M hM t a b => by
      have t0 := h.l0 t a; have tn := b.trans_lt h.en
      have r0 := rE_pos t0 tn; have a0 := aE_pos 1 t0 tn; have k0 := kE_pos t0 tn
      have W0 := h.hW t a b
      have M0 : 0 ≤ M := (abs_nonneg _).trans (hM t a b)
      have z := (wide_z h β0 hG hβ hM' hM a b).trans (add_le_add_left hζ _)
      rw [abs_div, abs_div, abs_of_pos t0, abs_of_pos (by positivity : 0 < (aE 1 n t * W t) ^ 2)]
      rw [show ζ * aE 1 n e ^ 2 / (m ^ 2 * (2 - G)) * ((2 * rE n t - kE n t) / aE 1 n t ^ 2 / t) + M * (K * M' * G / (3 * β * m ^ 2 * G₀) * (kE n t * (3 * gE n t) / t)) =
        (ζ * aE 1 n e ^ 2 * ((2 * rE n t - kE n t) / (2 - G)) + M * K * M' * G / β * (aE 1 n t ^ 2 * kE n t) * (gE n t / G₀)) / (aE 1 n t * m) ^ 2 / t by
          field_simp]
      refine div_le_div_of_nonneg_right ?_ t0.le
      have v : rE n e ≤ (2 * rE n t - kE n t) / (2 - G) := by
        rw [le_div_iff₀ G2]
        linarith only [kr t a b, mul_le_mul_of_nonneg_right (gE_mono t0 b h.en).2 G2.le]
      have v := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ ζ * aE 1 n e ^ 2)
      have u : M * K * M' * G / β * (aE 1 n t ^ 2 * kE n t) ≤ M * K * M' * G / β * (aE 1 n t ^ 2 * kE n t) * (gE n t / G₀) :=
        le_mul_of_one_le_right (by have := M1; positivity) ((one_le_div g0).2 (hg t a b))
      refine div_le_div₀ ?_ (by linarith only [z, v, u]) (by positivity)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hm t a b) a0.le) 2)
      have : 0 ≤ ζ * aE 1 n e ^ 2 * rE n e := by positivity
      have w : 0 ≤ ζ * aE 1 n e ^ 2 * ((2 * rE n t - kE n t) / (2 - G)) := this.trans v
      have : 0 ≤ M * K * M' * G / β * (aE 1 n t ^ 2 * kE n t) := by positivity
      linarith only [w, u, this])
    (p := p) (by
      have := aE_pos 1 l0 (hl.trans_lt h.en)
      refine (le_of_eq ?_).trans hp
      field_simp) (q := q) (by
      have := gE_pos l0 (hl.trans_lt h.en)
      have a : 0 ≤ K * M' * G / (3 * β * m ^ 2 * G₀) * gE n l := by positivity
      have b := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ K * M' * G / (3 * β * m ^ 2 * G₀))
      have c : K * M' * G / (3 * β * m ^ 2 * G₀) * G = K * M' * G / (β * m ^ 2) * (G / (3 * G₀)) := by field_simp
      linarith only [a, b, c, hq]) q1 hE
  refine ⟨A, (wide_z h β0 hG hβ hM' B le_rfl hl).trans ?_⟩
  have ln := hl.trans_lt h.en
  have H0 : 0 ≤ (|c| + E + p) / (1 - q) := (abs_nonneg _).trans (B l le_rfl hl)
  have a0 := aE_pos 1 l0 ln; have r0 := rE_pos l0 ln
  have s1 := hζ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gE_mono l0 hl h.en).2 (sq_nonneg (aE 1 n e))) ζ0)
  have s4 : ζ * (aE 1 n e ^ 2 / aE 1 n l ^ 2) * (aE 1 n l ^ 2 * rE n l) = ζ * (aE 1 n e ^ 2 * rE n l) := by field_simp
  have s2 := kr l le_rfl hl
  have s3 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ (|c| + E + p) / (1 - q) * K * M' * G / β * aE 1 n l ^ 2)
  linarith only [s1, s3, s4]

/-- One cell for `Ψ ≥ E + ζ/(m²(2 - G))`: what the derivative adds to the quotient it loses itself, so `Ψ` grows by the residual only. -/
theorem wide_psi (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) (hl : l ≤ e) {m M' : ℝ} (m0 : 0 < m) (β0 : 0 < β) (hG : gE n e ≤ G) (hβ : β + 3 * G ≤ 2)
    (g0 : 0 < G₀) (hg : ∀ t, l ≤ t → t ≤ e → G₀ ≤ gE n t)
    (hm : ∀ t, l ≤ t → t ≤ e → m ≤ W t) (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M') {c E ζ Ψ q q' : ℝ} (hE : |y e / (aE 1 n e * W e) - c| ≤ E)
    (hζ : |zE 1 n y d W W₁ e| ≤ ζ * (aE 1 n e ^ 2 * rE n e)) (hΨ : E + ζ / (m ^ 2 * (2 - G)) ≤ Ψ)
    (hq : K * M' * G / (β * m ^ 2) * (G / (3 * G₀)) ≤ q) (hq' : K * M' * G / β * G / (m ^ 2 * (2 - G)) ≤ q') (q1 : q < 1) :
    ∃ E' ζ' : ℝ, |y l / (aE 1 n l * W l) - c| ≤ E' ∧ |zE 1 n y d W W₁ l| ≤ ζ' * (aE 1 n l ^ 2 * rE n l) ∧
      E' + ζ' / (m ^ 2 * (2 - G)) ≤ Ψ + (|c| + Ψ) / (1 - q) * (q + q') := by
  have l0 := h.l0 l le_rfl
  have e0 := l0.trans_le hl
  have ln := hl.trans_lt h.en
  have ae := aE_pos 1 e0 h.en
  have al := aE_pos 1 l0 ln
  have re := rE_pos e0 h.en
  have G0 : 0 < G := (gE_pos e0 h.en).trans_le hG
  have G2 : 0 < 2 - G := by linarith only [β0, hβ, G0]
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.hR l le_rfl hl)
  have M1 : 0 < M' := m0.trans_le ((hm l le_rfl hl).trans (hM' l le_rfl hl))
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hζ) (by positivity)
  have q0 : 0 ≤ q := le_trans (by positivity) hq
  have q1' : 0 < 1 - q := sub_pos.2 q1
  have E0 := (abs_nonneg _).trans hE
  obtain ⟨A, B⟩ := wide_step h hl m0 β0 hG hβ g0 hg hm hM' hE hζ le_rfl hq q1
  refine ⟨_, _, A, B, ?_⟩
  have ρ0 : 0 ≤ aE 1 n e ^ 2 / aE 1 n l ^ 2 := by positivity
  have μ0 : 0 < m ^ 2 * (2 - G) := by positivity
  clear A B hE hζ hq h hm hM' hg
  generalize aE 1 n e ^ 2 / aE 1 n l ^ 2 = ρ at *
  generalize m ^ 2 * (2 - G) = μ at *
  have z0 : 0 ≤ ζ / μ := by positivity
  have p1 : E + ζ / μ * (1 - ρ) ≤ Ψ := by linarith only [hΨ, mul_nonneg z0 ρ0]
  have H1 : (|c| + E + ζ / μ * (1 - ρ)) / (1 - q) ≤ (|c| + Ψ) / (1 - q) := div_le_div_of_nonneg_right (by linarith only [p1]) q1'.le
  have Ψ0 : 0 ≤ Ψ := by linarith only [E0, z0, hΨ]
  have H0 : 0 ≤ (|c| + Ψ) / (1 - q) := by positivity
  generalize (|c| + E + ζ / μ * (1 - ρ)) / (1 - q) = H at *
  generalize (|c| + Ψ) / (1 - q) = H' at *
  have k0 : 0 ≤ K * M' * G / β * G / μ := by positivity
  have e1 : (ζ * ρ + H * K * M' * G / β * G) / μ = ζ / μ * ρ + H * (K * M' * G / β * G / μ) := by field_simp
  rw [e1]
  have a := mul_le_mul_of_nonneg_right H1 q0
  have b := (mul_le_mul_of_nonneg_right H1 k0).trans (mul_le_mul_of_nonneg_left hq' H0)
  linarith only [a, b, hΨ]

end Mathri.Special.BesselJV
