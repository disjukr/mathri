/-
The dominant solution below the transition, from the right to the left (`dom_step`): with `a = √u·e^η`, the error of the quotient `y/(a·W)` and
the cross term `zE`, relative to `a²·r`, at `l` from their bounds at `e ≥ l`.
-/
module

public import Mathri.Special.BesselN.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

variable {n x e K l G β : ℝ} {y d W W₁ W₂ : ℝ → ℝ}

theorem gE_mono (hx : 0 < x) (h : x ≤ e) (he : e < n) : gE n x ≤ gE n e ∧ rE n e ≤ rE n x := by
  have a : rE n e ≤ rE n x := Real.sqrt_le_sqrt (by have := pow_le_pow_left₀ hx.le h 2; linarith only [this])
  have := rE_pos (hx.trans_le h) he
  exact ⟨div_le_div_of_nonneg_left (sq_nonneg n) (by positivity) (pow_le_pow_left₀ this.le a 3), a⟩

/-- `κ/r = (1 - ω)·g` and `1/ω = g·r`. -/
theorem k_r (hx : 0 < x) (h : x < n) : kE n x = (1 - wE n x) * gE n x * rE n x ∧ 1 / wE n x = gE n x * rE n x := by
  have w := wgr hx h
  have w0 := (wE_pos hx h).ne'
  constructor
  · rw [kE, div_eq_iff w0]; linear_combination -(1 - wE n x) * w
  · rw [div_eq_iff w0]; linear_combination -w

private theorem b_has (hx : 0 < x) (h : x < n) : HasDerivAt (fun t => aE 1 n t ^ 2 * kE n t * gE n t)
    (aE 1 n x ^ 2 * kE n x * gE n x * (4 * kE n x - 2 * rE n x + 2 / wE n x) / x) x := by
  refine ((((aE_has 1 hx h).fun_pow 2).mul (kE_has hx h)).mul (gE_has hx h)).congr_deriv ?_
  simp only [Pi.mul_apply]; push_cast; ring

private theorem i_has (hx : 0 < x) (h : x < n) : HasDerivAt (fun t => 1 / aE 1 n t ^ 2) ((2 * rE n x - kE n x) / aE 1 n x ^ 2 / x) x := by
  have := (aE_pos 1 hx h).ne'
  refine ((hasDerivAt_const x (1 : ℝ)).div ((aE_has 1 hx h).fun_pow 2) (by positivity)).congr_deriv ?_
  push_cast; field_simp; ring

theorem dom_z (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) {M M' : ℝ} (β0 : 0 < β) (hG : gE n e ≤ G) (hβ : β + 6 * G ≤ 2)
    (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M') (hM : ∀ t, l ≤ t → t ≤ e → |y t / (aE 1 n t * W t)| ≤ M) {t : ℝ} (h1 : l ≤ t) (h2 : t ≤ e) :
    |zE 1 n y d W W₁ t| ≤ |zE 1 n y d W W₁ e| + M * K * M' / β * (aE 1 n t ^ 2 * kE n t * gE n t) := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.hR t h1 h2)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM t h1 h2)
  have M1 : 0 < M' := (h.hW t h1 h2).trans_le (hM' t h1 h2)
  have pos : ∀ s, l ≤ s → s ≤ e → 0 < aE 1 n s ^ 2 * kE n s * gE n s := fun s a b => by
    have s0 := h.l0 s a; have sn := b.trans_lt h.en
    have := aE_pos 1 s0 sn; have := kE_pos s0 sn; have := gE_pos s0 sn; positivity
  have := abs_sub_le_of (f := zE 1 n y d W W₁) (B := fun s => -(M * K * M' / β) * (aE 1 n s ^ 2 * kE n s * gE n s)) (fun s a b => h.z_has a b)
    (fun s a b => (b_has (h.l0 s a) (b.trans_lt h.en)).const_mul _) (fun s a b => by
      have s0 := h.l0 s a; have sn := b.trans_lt h.en
      have a0 := aE_pos 1 s0 sn; have k0 := kE_pos s0 sn; have g0 := gE_pos s0 sn; have w0 := wE_pos s0 sn; have r0 := rE_pos s0 sn
      have w1 := wE_lt s0 sn; have W0 := h.hW s a b
      obtain ⟨e1, e2⟩ := k_r s0 sn
      have hy := hM s a b
      have f0 : 0 < aE 1 n s * W s := by positivity
      rw [abs_div, abs_of_pos f0, div_le_iff₀ f0] at hy
      refine (h.z_le a b hy).trans ?_
      rw [← mul_div_assoc (-(M * K * M' / β))]
      refine div_le_div_of_nonneg_right ?_ s0.le
      have gG := (gE_mono s0 b h.en).1.trans hG
      have c1 : β * rE n s ≤ 2 * rE n s - 4 * kE n s - 2 / wE n s := by
        have q1 := mul_le_mul_of_nonneg_right gG r0.le
        have q2 := mul_le_mul_of_nonneg_right (show (1 - wE n s) * gE n s ≤ G from
          (mul_le_of_le_one_left g0.le (by linarith only [w0])).trans gG) r0.le
        have q3 := mul_le_mul_of_nonneg_right hβ r0.le
        rw [show 2 / wE n s = 2 * (1 / wE n s) by ring, e2]
        rw [← e1] at q2
        linarith only [q1, q2, q3]
      have c2 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ M * K * M' / β * (aE 1 n s ^ 2 * kE n s * gE n s))
      have c3 : M * K * M' / β * (aE 1 n s ^ 2 * kE n s * gE n s) * (β * rE n s) = M * K * aE 1 n s ^ 2 * (kE n s / wE n s) * M' := by
        rw [show kE n s / wE n s = kE n s * (1 / wE n s) by ring, e2]; field_simp
      have c4 := mul_le_mul_of_nonneg_left (hM' s a b) (by positivity : 0 ≤ M * K * aE 1 n s ^ 2 * (kE n s / wE n s))
      linarith only [c2, c3, c4]) h1 h2
  have p1 := pos e (h1.trans h2) le_rfl
  have c : 0 ≤ M * K * M' / β := by positivity
  have p2 := mul_nonneg c p1.le
  have := abs_sub_abs_le_abs_sub (zE 1 n y d W W₁ t) (zE 1 n y d W W₁ e)
  linarith only [this, ‹|_ - _| ≤ _›, p2]

private theorem k_le (hx : 0 < x) (h : x < n) (hG : gE n x ≤ G) : kE n x ≤ G * rE n x := by
  rw [(k_r hx h).1]
  have g0 := gE_pos hx h
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left g0.le (by linarith only [wE_pos hx h])).trans hG) (rE_pos hx h).le

private theorem ar_mono (hl : 0 < l) (h : l ≤ e) (he : e < n) : aE 1 n e ^ 2 * rE n e ≤ aE 1 n l ^ 2 * rE n l := by
  have D : ∀ t, l ≤ t → t ≤ e → HasDerivAt (fun t => -(aE 1 n t ^ 2 * rE n t)) (2 * rE n t * (aE 1 n t ^ 2 * rE n t) / t) t := fun t a b => by
    have t0 := hl.trans_le a; have tn := b.trans_lt he
    refine (((aE_has 1 t0 tn).fun_pow 2).mul (rE_has t0 tn)).neg.congr_deriv ?_
    push_cast; ring
  have := (abs_nonneg _).trans (abs_sub_le_of D D (fun t a b => by
    have t0 := hl.trans_le a; have := rE_pos t0 (b.trans_lt he)
    rw [abs_of_nonneg (by positivity)]) le_rfl h)
  linarith only [this]

/-- One cell, from `e` to `l`. -/
theorem dom_step (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) (hl : l ≤ e) {m M' : ℝ} (m0 : 0 < m) (β0 : 0 < β) (hG : gE n e ≤ G) (hβ : β + 6 * G ≤ 2)
    (hm : ∀ t, l ≤ t → t ≤ e → m ≤ W t) (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M') {c E ζ p q : ℝ} (hE : |y e / (aE 1 n e * W e) - c| ≤ E)
    (hζ : |zE 1 n y d W W₁ e| ≤ ζ * (aE 1 n e ^ 2 * rE n e)) (hp : ζ / (m ^ 2 * (2 - G)) ≤ p) (hq : K * M' / (β * m ^ 2) * (G / 3) ≤ q) (q1 : q < 1) :
    |y l / (aE 1 n l * W l) - c| ≤ E + p + (|c| + E + p) / (1 - q) * q ∧
      |zE 1 n y d W W₁ l| ≤ (ζ + (|c| + E + p) / (1 - q) * K * M' / β * G ^ 2) * (aE 1 n l ^ 2 * rE n l) := by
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
    (P' := fun x => ζ * aE 1 n e ^ 2 / (m ^ 2 * (2 - G)) * ((2 * rE n x - kE n x) / aE 1 n x ^ 2 / x)) (Q := fun x => K * M' / (3 * β * m ^ 2) * gE n x)
    (Q' := fun x => K * M' / (3 * β * m ^ 2) * (kE n x * (3 * gE n x) / x)) hl (fun t a b => h.q_has a b)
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
      have r0 := rE_pos t0 tn; have a0 := aE_pos 1 t0 tn; have k0 := kE_pos t0 tn; have g0 := gE_pos t0 tn
      have W0 := h.hW t a b
      have M0 : 0 ≤ M := (abs_nonneg _).trans (hM t a b)
      have z := (dom_z h β0 hG hβ hM' hM a b).trans (add_le_add_left hζ _)
      rw [abs_div, abs_div, abs_of_pos t0, abs_of_pos (by positivity : 0 < (aE 1 n t * W t) ^ 2)]
      rw [show ζ * aE 1 n e ^ 2 / (m ^ 2 * (2 - G)) * ((2 * rE n t - kE n t) / aE 1 n t ^ 2 / t) + M * (K * M' / (3 * β * m ^ 2) * (kE n t * (3 * gE n t) / t)) =
        (ζ * aE 1 n e ^ 2 * ((2 * rE n t - kE n t) / (2 - G)) + M * K * M' / β * (aE 1 n t ^ 2 * kE n t * gE n t)) / (aE 1 n t * m) ^ 2 / t by
          field_simp]
      refine div_le_div_of_nonneg_right ?_ t0.le
      have v : rE n e ≤ (2 * rE n t - kE n t) / (2 - G) := by
        rw [le_div_iff₀ G2]
        linarith only [kr t a b, mul_le_mul_of_nonneg_right (gE_mono t0 b h.en).2 G2.le]
      have v := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ ζ * aE 1 n e ^ 2)
      refine div_le_div₀ ?_ (by linarith only [z, v]) (by positivity)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hm t a b) a0.le) 2)
      have : 0 ≤ ζ * aE 1 n e ^ 2 * rE n e := by positivity
      have : 0 ≤ ζ * aE 1 n e ^ 2 * ((2 * rE n t - kE n t) / (2 - G)) := this.trans v
      positivity)
    (p := p) (by
      have := aE_pos 1 l0 (hl.trans_lt h.en)
      have a : 0 ≤ ζ * aE 1 n e ^ 2 / (m ^ 2 * (2 - G)) * (1 / aE 1 n l ^ 2) := by positivity
      have b : ζ * aE 1 n e ^ 2 / (m ^ 2 * (2 - G)) * (1 / aE 1 n e ^ 2) = ζ / (m ^ 2 * (2 - G)) := by field_simp
      linarith only [a, b, hp]) (q := q) (by
      have := gE_pos l0 (hl.trans_lt h.en)
      have a : 0 ≤ K * M' / (3 * β * m ^ 2) * gE n l := by positivity
      have b := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ K * M' / (3 * β * m ^ 2))
      have c : K * M' / (3 * β * m ^ 2) * G = K * M' / (β * m ^ 2) * (G / 3) := by field_simp
      linarith only [a, b, c, hq]) q1 hE
  refine ⟨A, (dom_z h β0 hG hβ hM' B le_rfl hl).trans ?_⟩
  have ln := hl.trans_lt h.en
  have H0 : 0 ≤ (|c| + E + p) / (1 - q) := (abs_nonneg _).trans (B l le_rfl hl)
  have a0 := aE_pos 1 l0 ln; have g0 := gE_pos l0 ln; have r0 := rE_pos l0 ln
  have s1 := hζ.trans (mul_le_mul_of_nonneg_left (ar_mono l0 hl h.en) ζ0)
  have s2 := mul_le_mul (kr l le_rfl hl) ((gE_mono l0 hl h.en).1.trans hG) g0.le (by positivity)
  have s3 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ (|c| + E + p) / (1 - q) * K * M' / β * aE 1 n l ^ 2)
  linarith only [s1, s3]

end Mathri.Special.BesselN
