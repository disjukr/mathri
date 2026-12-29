/-
`J` on the intervals of `a`, from the last, which reaches `∞` (`j_last`), to the first (`j_step`): each hands its error on to the interval
before, where it decays.
-/
module

public import Mathri.Special.GammaInc.EndCell
import Mathri.Real.Exp2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology Cheb

/-- `J` within `m` of the row `p` over `2^86` for `1/a = (A + B·t)/2^i`, `t ≤ 2`, and `t ≥ -2` unless the interval reaches `∞`. -/
def JOn (κ : ℝ) (A B : Int) (i : ℕ) (p : Row) (m : ℝ) : Prop :=
  ∀ a t : ℝ, 0 < a → |t| ≤ 2 → 1 / a = (A + B * t) / 2 ^ i → |jj κ a - rv p t / 2 ^ 86| ≤ m

private theorem t_of {A B : Int} {i : ℕ} {y : ℝ} (_y0 : 0 < y) (hB : (0 : ℝ) < B) {t : ℝ} (h : 1 / y = (A + B * t) / 2 ^ i) :
    (2 ^ i / y - A) / B = t := by
  have : (2 : ℝ) ^ i / y = A + B * t := by
    rw [show (2 : ℝ) ^ i / y = 2 ^ i * (1 / y) by ring, h]; field_simp
  rw [this]; field_simp; ring

private theorem t_mono {A B : Int} {i : ℕ} {a y : ℝ} (a0 : 0 < a) (hB : (0 : ℝ) < B) (h : a ≤ y) :
    (2 ^ i / y - A) / B ≤ (2 ^ i / a - A) / B :=
  div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_left (by positivity) a0 h) _) hB.le

/-- What the kernel checks of an interval, `κ ≈ k/2^n`, `√(κ/2) ≈ s/2^n`: the residual and the size of the row. -/
def okJ (A B k s : Int) (i n : ℕ) (p : Row) (R : ℕ) : Bool :=
  decide (0 < B ∧ rmag (rE (jres A B k s i n 86 p)) ≤ R ∧ rmag (rE p) ≤ 2 ^ 87)

/-- The interval that reaches `∞`: `A = 2B`. -/
theorem j_last {κ d ρ : ℝ} {A B k s : Int} {i n R : ℕ} {p : Row} (hκ : 0 < κ) (hK : |κ - k / 2 ^ n| ≤ d)
    (hs : |√(κ / 2) - s / 2 ^ n| ≤ d) (H : okJ A B k s i n p R = true) (hA : A = 2 * B)
    (hρ : R / (B * 2 ^ (n + i + 1 + 86)) + 3 * d ≤ ρ * κ) : JOn κ A B i p ρ := by
  obtain ⟨hB, h1, h2⟩ := of_decide_eq_true H
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hA' : (A : ℝ) = 2 * B := by exact_mod_cast hA
  have d0 : 0 ≤ d := (abs_nonneg _).trans hK
  intro a t a0 ht hu
  have et := t_of a0 B0 hu
  set M := √(1 / (2 * κ)) + 2
  have one : ∀ b, a ≤ b → |jj κ a - rv p t / 2 ^ 86| ≤ ρ + Real.exp (-(κ * (b - a))) * M := fun b hb => by
    have rng : ∀ y ∈ Icc a b, |(2 ^ i / y - A) / B| ≤ 2 := fun y hy => by
      have y0 := a0.trans_le hy.1
      have u := t_mono (A := A) (i := i) a0 B0 hy.1
      rw [et] at u
      rw [abs_le]
      refine ⟨?_, u.trans (abs_le.1 ht).2⟩
      rw [le_div_iff₀ B0, hA']
      have : 0 < (2 : ℝ) ^ i / y := by positivity
      linarith only [this]
    have b0 := a0.trans_le hb
    have h := jcell hB hκ a0 hb rng hK hs h1 h2 (M := M) (by
      obtain ⟨j1, j2⟩ := jj_le hκ b0
      have q := (abs_rv_le (rng b ⟨hb, le_rfl⟩) p).trans (by exact_mod_cast h2 : _ ≤ ((2 ^ 87 : ℕ) : ℝ))
      have q' : |rv p ((2 ^ i / b - A) / B) / 2 ^ 86| ≤ 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86), div_le_iff₀ (by positivity)]
        refine q.trans ?_
        push_cast; norm_num
      refine (abs_sub _ _).trans (add_le_add ?_ q')
      rwa [abs_of_nonneg j1])
    rw [et] at h
    refine h.trans (add_le_add ?_ (le_refl _))
    rw [div_le_iff₀ hκ]
    refine le_trans (le_of_eq ?_) hρ
    push_cast
    ring
  have lim : Tendsto (fun b : ℝ => ρ + Real.exp (-(κ * (b - a))) * M) atTop (𝓝 (ρ + 0 * M)) := by
    refine tendsto_const_nhds.add (Tendsto.mul_const M (Real.tendsto_exp_neg_atTop_nhds_zero.comp (f := fun b : ℝ => κ * (b - a)) ?_))
    exact (tendsto_atTop_add_const_right (atTop : Filter ℝ) (-a) (f := fun b : ℝ => b) tendsto_id).const_mul_atTop hκ
  have := ge_of_tendsto lim (eventually_atTop.2 ⟨a, one⟩)
  rwa [zero_mul, add_zero] at this

/-- The interval before one on which `J` is known: they meet at `b`, `t = -2` here and `t = 2` there. -/
theorem j_step {κ d ρ m b : ℝ} {A B k s A' B' : Int} {i n R i' : ℕ} {p p' : Row} (hκ : 0 < κ) (hK : |κ - k / 2 ^ n| ≤ d)
    (hs : |√(κ / 2) - s / 2 ^ n| ≤ d) (H : okJ A B k s i n p R = true) (b0 : 0 < b) (e1 : 1 / b = (A - 2 * B) / 2 ^ i)
    (e2 : 1 / b = (A' + 2 * B') / 2 ^ i') (N : JOn κ A' B' i' p' m)
    (J : ((rat (-2) p - rat 2 p' : Int) : ℝ) / 2 ^ 86 ∈ Icc (-(1 / 2 ^ 80) : ℝ) (1 / 2 ^ 80))
    (hρ : R / (B * 2 ^ (n + i + 1 + 86)) + 3 * d ≤ ρ * κ) : JOn κ A B i p (ρ + (m + 1 / 2 ^ 80)) := by
  obtain ⟨hB, h1, h2⟩ := of_decide_eq_true H
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  have d0 : 0 ≤ d := (abs_nonneg _).trans hK
  intro a t a0 ht hu
  have et := t_of a0 B0 hu
  have eb : (2 ^ i / b - A) / B = -2 := t_of b0 B0 (by rw [e1]; ring)
  have hb : a ≤ b := by
    have h : 1 / b ≤ 1 / a := by
      rw [e1, hu]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left (abs_le.1 ht).1 B0.le
      linarith only [this]
    exact (one_div_le_one_div b0 a0).1 h
  have rng : ∀ y ∈ Icc a b, |(2 ^ i / y - A) / B| ≤ 2 := fun y hy => by
    have u := t_mono (A := A) (i := i) a0 B0 hy.1
    have v := t_mono (A := A) (i := i) (a0.trans_le hy.1) B0 hy.2
    rw [et] at u
    rw [eb] at v
    rw [abs_le]; exact ⟨v, u.trans (abs_le.1 ht).2⟩
  have nb := N b 2 b0 (by rw [abs_two]) (by rw [e2]; ring)
  have r1 := rv_rat (-2) p
  have r2 := rv_rat 2 p'
  push_cast at r1 r2
  have hM : |jj κ b - rv p ((2 ^ i / b - A) / B) / 2 ^ 86| ≤ m + 1 / 2 ^ 80 := by
    rw [eb, r1]
    rw [r2] at nb
    have e : jj κ b - (rat (-2) p : ℝ) / 2 ^ 86 = (jj κ b - (rat 2 p' : ℝ) / 2 ^ 86) - ((rat (-2) p - rat 2 p' : Int) : ℝ) / 2 ^ 86 := by
      push_cast; ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add nb (abs_le.2 ⟨J.1, J.2⟩))
  have h := jcell hB hκ a0 hb rng hK hs h1 h2 hM
  rw [et] at h
  refine h.trans (add_le_add ?_ ?_)
  · rw [div_le_iff₀ hκ]
    refine le_trans (le_of_eq ?_) hρ
    push_cast
    ring
  · refine mul_le_of_le_one_left ((abs_nonneg _).trans hM) ?_
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hκ.le (sub_nonneg.2 hb)
    linarith only [this]

/-! ## The constants -/

theorem sqrt_near {x y d : ℝ} (hx : 0 ≤ x) (hy : 1 / 4 ≤ y) (h : |x - y ^ 2| ≤ d / 4) : |√x - y| ≤ d := by
  have q := Real.sq_sqrt hx
  have q0 := Real.sqrt_nonneg x
  rw [← q, show √x ^ 2 - y ^ 2 = (√x - y) * (√x + y) by ring, abs_mul, abs_of_pos (by linarith only [q0, hy] : 0 < √x + y)] at h
  have := mul_le_mul_of_nonneg_left (by linarith only [q0, hy] : 1 / 4 ≤ √x + y) (abs_nonneg (√x - y))
  linarith only [this, h]

theorem phi_four : phi 4 = 3 - 2 * Real.log 2 := by
  unfold phi; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
theorem phi_half : phi (1 / 2) = Real.log 2 - 1 / 2 := by
  unfold phi; rw [one_div, Real.log_inv]; ring
theorem phi_quarter : phi (1 / 4) = 2 * Real.log 2 - 3 / 4 := by
  unfold phi; rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

end Mathri.Special.GammaInc
