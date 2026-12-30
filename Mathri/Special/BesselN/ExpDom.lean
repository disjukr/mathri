/-
One cell of the dominant solution as in `Mathri.Special.BesselN.dom_step`, with the part of the cross term that is left at its end: what the quotient
gains, the cross term loses (`dom_part`).
-/
module

public import Mathri.Special.BesselN.ExpY
public import Mathri.Special.BesselN.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

variable {n x l e K G β : ℝ} {y d W W₁ W₂ : ℝ → ℝ}

private theorem ia_has (hx : 0 < x) (h : x < n) : HasDerivAt (fun t => 1 / aE 1 n t ^ 2) ((2 * rE n x - kE n x) / aE 1 n x ^ 2 / x) x := by
  have := (aE_pos 1 hx h).ne'
  refine ((hasDerivAt_const x (1 : ℝ)).div ((aE_has 1 hx h).fun_pow 2) (by positivity)).congr_deriv ?_
  push_cast; field_simp; ring

private theorem kE_le (hx : 0 < x) (h : x < n) (hG : gE n x ≤ G) : kE n x ≤ G * rE n x := by
  rw [(k_r hx h).1]
  have g0 := gE_pos hx h
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left g0.le (by linarith only [wE_pos hx h])).trans hG) (rE_pos hx h).le

theorem dom_part (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) (hl : l ≤ e) {m M' : ℝ} (m0 : 0 < m) (β0 : 0 < β) (hG : gE n e ≤ G) (hβ : β + 6 * G ≤ 2)
    (hm : ∀ t, l ≤ t → t ≤ e → m ≤ W t) (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M') {E ζ q ν : ℝ} (hE : |y e / (aE 1 n e * W e) - 1| ≤ E)
    (hζ : |zE 1 n y d W W₁ e| ≤ ζ * (aE 1 n e ^ 2 * rE n e)) (hν : 1 / (m ^ 2 * (2 - G)) ≤ ν) (hq : K * M' / (β * m ^ 2) * (G / 3) ≤ q) (q1 : q < 1) :
    ∃ ζ₁, 0 ≤ ζ₁ ∧ ζ₁ ≤ ζ ∧ |y l / (aE 1 n l * W l) - 1| ≤ E + ν * (ζ - ζ₁) + (1 + E + ν * ζ) / (1 - q) * q ∧
      |zE 1 n y d W W₁ l| ≤ (ζ₁ + (1 + E + ν * ζ) / (1 - q) * K * M' / β * G ^ 2) * (aE 1 n l ^ 2 * rE n l) := by
  have l0 := h.l0 l le_rfl
  have ln := hl.trans_lt h.en
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.hR l le_rfl hl)
  have M1 : 0 < M' := m0.trans_le ((hm l le_rfl hl).trans (hM' l le_rfl hl))
  have e0 := l0.trans_le hl
  have re := rE_pos e0 h.en
  have ae := aE_pos 1 e0 h.en
  have al := aE_pos 1 l0 ln
  have rl := rE_pos l0 ln
  have G0 : 0 < G := (gE_pos e0 h.en).trans_le hG
  have G2 : 0 < 2 - G := by linarith only [β0, hβ, G0]
  have ν0 : 0 < ν := lt_of_lt_of_le (by positivity) hν
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hζ) (by positivity)
  have q0 : 0 ≤ q := le_trans (by positivity) hq
  have kr : ∀ t, l ≤ t → t ≤ e → kE n t ≤ G * rE n t := fun t a b =>
    kE_le (h.l0 t a) (b.trans_lt h.en) ((gE_mono (h.l0 t a) b h.en).1.trans hG)
  have pd : ∀ t, l ≤ t → t ≤ e → 0 ≤ (2 * rE n t - kE n t) / aE 1 n t ^ 2 / t := fun t a b => by
    have t0 := h.l0 t a; have r0 := rE_pos t0 (b.trans_lt h.en)
    have : 0 ≤ 2 * rE n t - kE n t := by linarith only [kr t a b, mul_pos G2 r0]
    positivity
  have am : 1 / aE 1 n l ^ 2 ≤ 1 / aE 1 n e ^ 2 := by
    have D : ∀ t, l ≤ t → t ≤ e → HasDerivAt (fun t => 1 / aE 1 n t ^ 2) ((2 * rE n t - kE n t) / aE 1 n t ^ 2 / t) t := fun t a b =>
      ia_has (h.l0 t a) (b.trans_lt h.en)
    have := (abs_nonneg _).trans (abs_sub_le_of D D (fun t a b => by rw [abs_of_nonneg (pd t a b)]) le_rfl hl)
    linarith only [this]
  have v1 : ζ * aE 1 n e ^ 2 * (1 / aE 1 n l ^ 2) ≤ ζ := by
    have := mul_le_mul_of_nonneg_left am (by positivity : 0 ≤ ζ * aE 1 n e ^ 2)
    rwa [show ζ * aE 1 n e ^ 2 * (1 / aE 1 n e ^ 2) = ζ by field_simp] at this
  refine ⟨ζ * aE 1 n e ^ 2 * (1 / aE 1 n l ^ 2), by positivity, v1, ?_⟩
  set ζ₁ := ζ * aE 1 n e ^ 2 * (1 / aE 1 n l ^ 2) with hζ₁
  have ζ1 : 0 ≤ ζ₁ := by positivity
  obtain ⟨A, B⟩ := quot_var (f := fun x => y x / (aE 1 n x * W x)) (P := fun x => ν * ζ * aE 1 n e ^ 2 * (1 / aE 1 n x ^ 2))
    (P' := fun x => ν * ζ * aE 1 n e ^ 2 * ((2 * rE n x - kE n x) / aE 1 n x ^ 2 / x)) (Q := fun x => K * M' / (3 * β * m ^ 2) * gE n x)
    (Q' := fun x => K * M' / (3 * β * m ^ 2) * (kE n x * (3 * gE n x) / x)) hl (fun t a b => h.q_has a b)
    (fun t a b => (ia_has (h.l0 t a) (b.trans_lt h.en)).const_mul _) (fun t a b => (gE_has (h.l0 t a) (b.trans_lt h.en)).const_mul _)
    (fun t a b => mul_nonneg (by positivity) (pd t a b))
    (fun t a b => by
      have t0 := h.l0 t a; have tn := b.trans_lt h.en
      have := kE_pos t0 tn; have := gE_pos t0 tn; positivity)
    (fun M hM t a b => by
      have t0 := h.l0 t a; have tn := b.trans_lt h.en
      have r0 := rE_pos t0 tn; have a0 := aE_pos 1 t0 tn; have k0 := kE_pos t0 tn; have g0 := gE_pos t0 tn
      have W0 := h.hW t a b
      have M0 : 0 ≤ M := (abs_nonneg _).trans (hM t a b)
      have z := (dom_z h β0 hG hβ hM' hM a b).trans (add_le_add_left hζ _)
      rw [abs_div, abs_div, abs_of_pos t0, abs_of_pos (by positivity : 0 < (aE 1 n t * W t) ^ 2)]
      have v : rE n e ≤ (2 * rE n t - kE n t) / (2 - G) := by
        rw [le_div_iff₀ G2]
        linarith only [kr t a b, mul_le_mul_of_nonneg_right (gE_mono t0 b h.en).2 G2.le]
      have v := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ ζ * aE 1 n e ^ 2)
      have p0 : 0 ≤ ζ * aE 1 n e ^ 2 * rE n e := by positivity
      have w : ζ * aE 1 n e ^ 2 / (m ^ 2 * (2 - G)) * ((2 * rE n t - kE n t) / aE 1 n t ^ 2 / t) ≤ ν * ζ * aE 1 n e ^ 2 * ((2 * rE n t - kE n t) / aE 1 n t ^ 2 / t) := by
        refine mul_le_mul_of_nonneg_right ?_ (pd t a b)
        have := mul_le_mul_of_nonneg_right hν (by positivity : 0 ≤ ζ * aE 1 n e ^ 2)
        rw [div_eq_mul_one_div]; linarith only [this]
      refine le_trans ?_ (add_le_add_left w _)
      rw [show ζ * aE 1 n e ^ 2 / (m ^ 2 * (2 - G)) * ((2 * rE n t - kE n t) / aE 1 n t ^ 2 / t) + M * (K * M' / (3 * β * m ^ 2) * (kE n t * (3 * gE n t) / t)) =
        (ζ * aE 1 n e ^ 2 * ((2 * rE n t - kE n t) / (2 - G)) + M * K * M' / β * (aE 1 n t ^ 2 * kE n t * gE n t)) / (aE 1 n t * m) ^ 2 / t by
          field_simp]
      refine div_le_div_of_nonneg_right ?_ t0.le
      refine div_le_div₀ ?_ (by linarith only [z, v]) (by positivity)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hm t a b) a0.le) 2)
      have := p0.trans v
      positivity)
    (p := ν * (ζ - ζ₁)) (by
      rw [hζ₁]
      refine le_of_eq ?_
      field_simp) (q := q) (by
      have := gE_pos l0 ln
      have a : 0 ≤ K * M' / (3 * β * m ^ 2) * gE n l := by positivity
      have b := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ K * M' / (3 * β * m ^ 2))
      have c : K * M' / (3 * β * m ^ 2) * G = K * M' / (β * m ^ 2) * (G / 3) := by field_simp
      linarith only [a, b, c, hq]) q1 hE
  rw [abs_one] at A B
  have q2 : 0 < 1 - q := by linarith only [q1]
  have νν : ν * (ζ - ζ₁) ≤ ν * ζ := mul_le_mul_of_nonneg_left (by linarith only [ζ1]) ν0.le
  have H : (1 + E + ν * (ζ - ζ₁)) / (1 - q) ≤ (1 + E + ν * ζ) / (1 - q) := div_le_div_of_nonneg_right (by linarith only [νν]) q2.le
  have B := fun t a b => (B t a b).trans H
  refine ⟨A.trans (by linarith only [mul_le_mul_of_nonneg_right H q0]), (dom_z h β0 hG hβ hM' B le_rfl hl).trans ?_⟩
  have H0 : 0 ≤ (1 + E + ν * ζ) / (1 - q) := (abs_nonneg _).trans (B l le_rfl hl)
  have g0 := gE_pos l0 ln
  have s1 : |zE 1 n y d W W₁ e| ≤ ζ₁ * (aE 1 n l ^ 2 * rE n l) := by
    refine hζ.trans ?_
    rw [hζ₁, show ζ * aE 1 n e ^ 2 * (1 / aE 1 n l ^ 2) * (aE 1 n l ^ 2 * rE n l) = ζ * (aE 1 n e ^ 2 * rE n l) by field_simp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gE_mono l0 hl h.en).2 (by positivity)) ζ0
  have s2 := mul_le_mul (kr l le_rfl hl) ((gE_mono l0 hl h.en).1.trans hG) g0.le (by positivity)
  have s3 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ (1 + E + ν * ζ) / (1 - q) * K * M' / β * aE 1 n l ^ 2)
  linarith only [s1, s3]

end Mathri.Special.BesselN
