/-
The state of the dominant solution below the transition as one number: `Ψ ≥ |y/(a·W) - 1| + |Z|/(μ·a²·r)`. It grows by the residuals of the
cells (`Ps.low` for the cell from `g = 0`, `Ps.wide` for the others) and by the jumps between them (`Ps.join`), never by `Ψ` itself.
-/
module

public import Mathri.Special.BesselJV.ExpWide
public import Mathri.Special.BesselN.ExpFin
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN

variable {n x e K l G G₀ β : ℝ} {y d W W₁ W₂ : ℝ → ℝ}

private theorem k_le (hx : 0 < x) (h : x < n) (hG : gE n x ≤ G) : kE n x ≤ G * rE n x := by
  rw [(k_r hx h).1]
  have g0 := gE_pos hx h
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left g0.le (by linarith only [wE_pos hx h])).trans hG) (rE_pos hx h).le

private theorem i_has (hx : 0 < x) (h : x < n) : HasDerivAt (fun t => 1 / aE 1 n t ^ 2) ((2 * rE n x - kE n x) / aE 1 n x ^ 2 / x) x := by
  have := (aE_pos 1 hx h).ne'
  refine ((hasDerivAt_const x (1 : ℝ)).div ((aE_has 1 hx h).fun_pow 2) (by positivity)).congr_deriv ?_
  push_cast; field_simp; ring

/-- `dom_step`, with what `a` grows by kept: the cell from `g = 0`. -/
theorem low_step (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) (hl : l ≤ e) {m M' : ℝ} (m0 : 0 < m) (β0 : 0 < β) (hG : gE n e ≤ G) (hβ : β + 6 * G ≤ 2)
    (hm : ∀ t, l ≤ t → t ≤ e → m ≤ W t) (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M') {c E ζ p q : ℝ} (hE : |y e / (aE 1 n e * W e) - c| ≤ E)
    (hζ : |zE 1 n y d W W₁ e| ≤ ζ * (aE 1 n e ^ 2 * rE n e)) (hp : ζ / (m ^ 2 * (2 - G)) * (1 - aE 1 n e ^ 2 / aE 1 n l ^ 2) ≤ p) (hq : K * M' / (β * m ^ 2) * (G / 3) ≤ q) (q1 : q < 1) :
    |y l / (aE 1 n l * W l) - c| ≤ E + p + (|c| + E + p) / (1 - q) * q ∧
      |zE 1 n y d W W₁ l| ≤ (ζ * (aE 1 n e ^ 2 / aE 1 n l ^ 2) + (|c| + E + p) / (1 - q) * K * M' / β * G ^ 2) * (aE 1 n l ^ 2 * rE n l) := by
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
      refine (le_of_eq ?_).trans hp
      field_simp) (q := q) (by
      have := gE_pos l0 (hl.trans_lt h.en)
      have a : 0 ≤ K * M' / (3 * β * m ^ 2) * gE n l := by positivity
      have b := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ K * M' / (3 * β * m ^ 2))
      have c : K * M' / (3 * β * m ^ 2) * G = K * M' / (β * m ^ 2) * (G / 3) := by field_simp
      linarith only [a, b, c, hq]) q1 hE
  refine ⟨A, (dom_z h β0 hG hβ hM' B le_rfl hl).trans ?_⟩
  have ln := hl.trans_lt h.en
  have H0 : 0 ≤ (|c| + E + p) / (1 - q) := (abs_nonneg _).trans (B l le_rfl hl)
  have a0 := aE_pos 1 l0 ln; have g0 := gE_pos l0 ln; have r0 := rE_pos l0 ln
  have s1 := hζ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gE_mono l0 hl h.en).2 (sq_nonneg (aE 1 n e))) ζ0)
  have s4 : ζ * (aE 1 n e ^ 2 / aE 1 n l ^ 2) * (aE 1 n l ^ 2 * rE n l) = ζ * (aE 1 n e ^ 2 * rE n l) := by field_simp
  have s2 := mul_le_mul (kr l le_rfl hl) ((gE_mono l0 hl h.en).1.trans hG) g0.le (by positivity)
  have s3 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ (|c| + E + p) / (1 - q) * K * M' / β * aE 1 n l ^ 2)
  linarith only [s1, s3, s4]

/-- `|y/(a·W) - 1| + |Z|/(μ·a²·r) ≤ Ψ`, by a bound of either part. -/
def Ps (Ψ μ n : ℝ) (y d W W₁ : ℝ → ℝ) (x : ℝ) : Prop := ∃ E ζ, St E ζ n y d W W₁ x ∧ E + ζ / μ ≤ Ψ

theorem Ps.nn {Ψ μ n x : ℝ} {y d W W₁ : ℝ → ℝ} (h : Ps Ψ μ n y d W W₁ x) (hx : 0 < x) (hn : x < n) (μ0 : 0 < μ) :
    0 ≤ Ψ ∧ |y x / (aE 1 n x * W x) - 1| ≤ Ψ := by
  obtain ⟨E, ζ, ⟨a, b⟩, c⟩ := h
  have := aE_pos 1 hx hn; have := rE_pos hx hn
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans b) (by positivity)
  have z : 0 ≤ ζ / μ := by positivity
  have := (abs_nonneg _).trans a
  exact ⟨by linarith only [this, z, c], by linarith only [a, z, c]⟩

section
variable {Ψ Ψ' m M' q q' : ℝ}

/-- The cell from `g = 0`. -/
theorem Ps.low (hs : Ps Ψ (m ^ 2 * (2 - G)) n y d W W₁ e) (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) (hl : l ≤ e) (m0 : 0 < m) (β0 : 0 < β)
    (hG : gE n e ≤ G) (hβ : β + 6 * G ≤ 2) (hm : ∀ t, l ≤ t → t ≤ e → m ≤ W t) (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M')
    (hq : K * M' / (β * m ^ 2) * (G / 3) ≤ q) (hq' : K * M' / β * G ^ 2 / (m ^ 2 * (2 - G)) ≤ q') (q1 : q < 1)
    (hΨ : Ψ + (1 + Ψ) / (1 - q) * (q + q') ≤ Ψ') : Ps Ψ' (m ^ 2 * (2 - G)) n y d W W₁ l := by
  obtain ⟨E, ζ, ⟨hE, hζ⟩, c⟩ := hs
  have l0 := h.l0 l le_rfl
  have e0 := l0.trans_le hl
  have ae := aE_pos 1 e0 h.en
  have al := aE_pos 1 l0 (hl.trans_lt h.en)
  have re := rE_pos e0 h.en
  have G0 : 0 < G := (gE_pos e0 h.en).trans_le hG
  have G2 : 0 < 2 - G := by linarith only [β0, hβ, G0]
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.hR l le_rfl hl)
  have M1 : 0 < M' := m0.trans_le ((hm l le_rfl hl).trans (hM' l le_rfl hl))
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hζ) (by positivity)
  have q0 : 0 ≤ q := le_trans (by positivity) hq
  have q1' : 0 < 1 - q := sub_pos.2 q1
  have E0 := (abs_nonneg _).trans hE
  have B := low_step h hl m0 β0 hG hβ hm hM' hE hζ le_rfl hq q1
  rw [abs_one] at B
  refine ⟨_, _, B, le_trans ?_ hΨ⟩
  have ρ0 : 0 ≤ aE 1 n e ^ 2 / aE 1 n l ^ 2 := by positivity
  have μ0 : 0 < m ^ 2 * (2 - G) := by positivity
  clear B hE hζ hq hΨ h hm hM' hG
  generalize aE 1 n e ^ 2 / aE 1 n l ^ 2 = ρ at *
  generalize m ^ 2 * (2 - G) = μ at *
  have z0 : 0 ≤ ζ / μ := by positivity
  have p1 : E + ζ / μ * (1 - ρ) ≤ Ψ := by linarith only [c, mul_nonneg z0 ρ0]
  have H1 : (1 + E + ζ / μ * (1 - ρ)) / (1 - q) ≤ (1 + Ψ) / (1 - q) := div_le_div_of_nonneg_right (by linarith only [p1]) q1'.le
  have Ψ0 : 0 ≤ Ψ := by linarith only [E0, z0, c]
  have H0 : 0 ≤ (1 + Ψ) / (1 - q) := by positivity
  generalize (1 + E + ζ / μ * (1 - ρ)) / (1 - q) = H at *
  generalize (1 + Ψ) / (1 - q) = H' at *
  have k0 : 0 ≤ K * M' / β * G ^ 2 / μ := by positivity
  have e1 : (ζ * ρ + H * K * M' / β * G ^ 2) / μ = ζ / μ * ρ + H * (K * M' / β * G ^ 2 / μ) := by field_simp
  rw [e1]
  have a := mul_le_mul_of_nonneg_right H1 q0
  have b := (mul_le_mul_of_nonneg_right H1 k0).trans (mul_le_mul_of_nonneg_left hq' H0)
  linarith only [a, b, c]

/-- A cell with `g ≥ G₀`. -/
theorem Ps.wide {G₀ : ℝ} (hs : Ps Ψ (m ^ 2 * (2 - G)) n y d W W₁ e) (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) (hl : l ≤ e) (m0 : 0 < m) (β0 : 0 < β)
    (hG : gE n e ≤ G) (hβ : β + 3 * G ≤ 2) (g0 : 0 < G₀) (hg : ∀ t, l ≤ t → t ≤ e → G₀ ≤ gE n t) (hm : ∀ t, l ≤ t → t ≤ e → m ≤ W t)
    (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M') (hq : K * M' * G / (β * m ^ 2) * (G / (3 * G₀)) ≤ q) (hq' : K * M' * G / β * G / (m ^ 2 * (2 - G)) ≤ q')
    (q1 : q < 1) (hΨ : Ψ + (1 + Ψ) / (1 - q) * (q + q') ≤ Ψ') : Ps Ψ' (m ^ 2 * (2 - G)) n y d W W₁ l := by
  obtain ⟨E, ζ, ⟨hE, hζ⟩, c⟩ := hs
  obtain ⟨E', ζ', a, b, c'⟩ := wide_psi h hl m0 β0 hG hβ g0 hg hm hM' hE hζ c hq hq' q1
  rw [abs_one] at c'
  exact ⟨E', ζ', ⟨a, b⟩, c'.trans hΨ⟩
end

/-- From a cell to the next. -/
theorem Ps.join {Ψ Ψ' μ μ' n x : ℝ} {y d W W₁ W' W₁' : ℝ → ℝ} (h : Ps Ψ μ n y d W W₁ x) (hx : 0 < x) (hn : x < n) {m M' M₁ κ₀ κ₁ G : ℝ} (m0 : 0 < m)
    (w0 : m ≤ W x) (w1 : W x ≤ M') (w' : m ≤ W' x) (w₁ : |W₁ x| ≤ M₁) (k0 : |W' x - W x| ≤ κ₀) (k1 : |W₁' x - W₁ x| ≤ κ₁) (hG : gE n x ≤ G)
    (μ0 : 0 < μ) (hμ : μ ≤ μ') (e : Ψ + (1 + Ψ) * (κ₀ / m + G * (M' * κ₁ + M₁ * κ₀) / μ) ≤ Ψ') : Ps Ψ' μ' n y d W' W₁' x := by
  obtain ⟨E, ζ, hs, c⟩ := h
  have a0 := aE_pos 1 hx hn; have r0 := rE_pos hx hn
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs.2) (by positivity)
  have E0 := (abs_nonneg _).trans hs.1
  have c0 := (abs_nonneg _).trans k0
  have c1 := (abs_nonneg _).trans k1
  have M0 := (m0.trans_le w0).trans_le w1
  have M10 := (abs_nonneg _).trans w₁
  have G0 := (gE_pos hx hn).trans_le hG
  refine ⟨_, _, hs.join hx hn m0 w0 w1 w' w₁ k0 k1 hG le_rfl le_rfl, le_trans ?_ e⟩
  have z0 : 0 ≤ ζ / μ := by positivity
  have s := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 + κ₀ / m) * ζ + (1 + E) * G * (M' * κ₁ + M₁ * κ₀)) μ0 hμ
  have k : 0 ≤ κ₀ / m := by positivity
  have k' : 0 ≤ G * (M' * κ₁ + M₁ * κ₀) / μ := by positivity
  have t : ((1 + κ₀ / m) * ζ + (1 + E) * G * (M' * κ₁ + M₁ * κ₀)) / μ = (1 + κ₀ / m) * (ζ / μ) + (1 + E) * (G * (M' * κ₁ + M₁ * κ₀) / μ) := by field_simp
  rw [t] at s
  have u := mul_le_mul_of_nonneg_right c k
  have v := mul_le_mul_of_nonneg_right (by linarith only [c, z0] : E ≤ Ψ) k'
  linarith only [s, u, v, c]

end Mathri.Special.BesselJV
