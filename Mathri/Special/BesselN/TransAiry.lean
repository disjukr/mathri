/-
A polynomial `a` in `t/8` that solves `Q'' = -tQ + e` with a small `e` (`airy_pol`), bounds of it on an interval (`aB`), and the step that carries
a bound of `(μE)² + V²` through an interval (`tStep`).
-/
module

public import Mathri.Special.BesselN.TransRun
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (deriv l1)

noncomputable def aQ (P : ℕ) (a : List ℤ) (t : ℝ) : ℝ := zf P a (t / 8)

noncomputable def aQ₁ (P : ℕ) (a : List ℤ) (t : ℝ) : ℝ := zf P (deriv a) (t / 8) / 8

/-- `64·2^P·(Q'' + tQ)`. -/
def aR (a : List ℤ) : List ℤ := Mathri.Poly.add (deriv (deriv a)) (Mathri.Poly.smul 512 (0 :: a))

theorem airy_pol {P e : ℕ} {a : List ℤ} (h : l1 (aR a) ≤ e) {t : ℝ} (ht : |t| ≤ 8) :
    HasDerivAt (aQ P a) (aQ₁ P a t) t ∧ ∃ r : ℝ, |r| ≤ e / (64 * 2 ^ P) ∧ HasDerivAt (aQ₁ P a) (-t * aQ P a t + r) t := by
  have hs : HasDerivAt (fun t : ℝ => t / 8) (1 / 8) t := (hasDerivAt_id t).div_const 8
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have e1 : ∀ (b : ℝ) (p : List ℤ), ev1 b p = Mathri.Poly.ev p b := fun b p => by
    induction p with
    | nil => rfl
    | cons c p ih => rw [ev1, Mathri.Poly.ev, ih]
  have c1 : HasDerivAt (aQ P a) _ t := (zf_has P a (t / 8)).comp t hs
  have c3 : HasDerivAt (fun t => zf P (deriv a) (t / 8)) (zf P (deriv (deriv a)) (t / 8) * (1 / 8)) t :=
    HasDerivAt.comp (h := fun t : ℝ => t / 8) (h₂ := zf P (deriv a)) t (zf_has P (deriv a) (t / 8)) hs
  have c2 : HasDerivAt (aQ₁ P a) _ t := c3.div_const 8
  refine ⟨c1.congr_deriv (by rw [aQ₁]; ring), ev1 (t / 8) (aR a) / (64 * 2 ^ P), ?_, c2.congr_deriv ?_⟩
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 64 * 2 ^ P)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [e1]
    refine (Mathri.Poly.ev_le_l1 _ ?_).trans (by exact_mod_cast h)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [ht]
  · rw [aR, adL_ev, smL_ev, ev1, zf, aQ, zf]; push_cast; field_simp; ring

/-- `k (Ta.ev P N T p)`, each step evaluated once. -/
def Ta.evK {α : Type} (P N : ℕ) (T : Ta) : List ℤ → (Ta → α) → α
  | [], k => k ⟨[], 0⟩
  | c :: p, k => Ta.evK P N T p fun S => (Ta.add ⟨[c], 0⟩ (Ta.mul P N T S)).frc k

theorem Ta.evK_eq {α : Type} (P N : ℕ) (T : Ta) : ∀ (p : List ℤ) (k : Ta → α), Ta.evK P N T p k = k (Ta.ev P N T p)
  | [], k => rfl
  | c :: p, k => by rw [Ta.evK, Ta.evK_eq P N T p, Ta.frc_eq, Ta.ev, Mathri.Poly.force_eq, Mathri.Poly.forceN_eq]

/-- `|Q| ≤ m` and `|Q'| ≤ m₁` on `8[s₀, s₀ + s₁]/2^P`. -/
def aB (P N : ℕ) (a : List ℤ) (s₀ s₁ : ℤ) (m m₁ : ℕ) : Bool :=
  Mathri.Poly.forceZ s₀ fun s₀ => Mathri.Poly.forceZ s₁ fun s₁ =>
    Ta.evK P N ⟨[s₀, s₁], 0⟩ a (fun S => S.leOK m) && Mathri.Poly.force (deriv a) fun d => Ta.evK P N ⟨[s₀, s₁], 0⟩ d fun S => S.leOK (8 * m₁)

theorem aB_ok {P N : ℕ} {a : List ℤ} {s₀ s₁ : ℤ} {m m₁ : ℕ} (H : aB P N a s₀ s₁ m m₁ = true) (hs : 0 < s₁) {t : ℝ}
    (t0 : 8 * s₀ / 2 ^ P ≤ t) (t1 : t ≤ 8 * (s₀ + s₁) / 2 ^ P) : |aQ P a t| ≤ m / 2 ^ P ∧ |aQ₁ P a t| ≤ m₁ / 2 ^ P := by
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have s0 : (0 : ℝ) < s₁ := by exact_mod_cast hs
  rw [aB, Mathri.Poly.forceZ_eq, Mathri.Poly.forceZ_eq, Mathri.Poly.force_eq, Ta.evK_eq, Ta.evK_eq, Bool.and_eq_true] at H
  rw [div_le_iff₀ k0] at t0
  rw [le_div_iff₀ k0] at t1
  have q : t / 8 = (s₀ + s₁ * ((t * 2 ^ P / 8 - s₀) / s₁)) / 2 ^ P := by field_simp; ring
  have h := TIn.pt P s₀ s₁ ((t * 2 ^ P / 8 - s₀) / s₁)
  have y0 : 0 ≤ (t * 2 ^ P / 8 - s₀) / s₁ := div_nonneg (by linarith only [t0]) s0.le
  have y1 : (t * 2 ^ P / 8 - s₀) / s₁ ≤ 1 := (div_le_one s0).2 (by linarith only [t1])
  rw [← q] at h
  refine ⟨(h.ev N y0 y1 a).le y0 y1 H.1, ?_⟩
  have := (h.ev N y0 y1 (deriv a)).le y0 y1 H.2
  rw [aQ₁, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
  refine this.trans (le_of_eq ?_)
  push_cast; ring

/-- `(μE)² + V² ≤ s`. -/
def TSt (E V : ℝ → ℝ) (μ s t : ℝ) : Prop := (μ * E t) ^ 2 + V t ^ 2 ≤ s

theorem TSt.up {E V : ℝ → ℝ} {μ μ' s s' t : ℝ} (h : TSt E V μ s t) (h0 : 0 < μ) (h1 : 0 ≤ μ') (k : μ' ≤ μ ∧ s ≤ s' ∨ μ ≤ μ' ∧ s * μ' ^ 2 ≤ s' * μ ^ 2) :
    TSt E V μ' s' t := by
  rw [TSt] at h ⊢
  have e := sq_nonneg (E t)
  have v := sq_nonneg (V t)
  rcases k with ⟨a, b⟩ | ⟨a, b⟩
  · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 a 2) e
    rw [mul_pow] at h ⊢; linarith only [this, h, b]
  · have m := pow_le_pow_left₀ h0.le a 2
    refine le_of_mul_le_mul_right ?_ (pow_pos h0 2)
    have c := mul_le_mul_of_nonneg_right h (sq_nonneg μ')
    have d := mul_le_mul_of_nonneg_right m v
    rw [mul_pow] at c ⊢
    linarith only [b, c, d]

private theorem exp_le {x G : ℝ} (h0 : x < 8) (h : 8 ^ 8 ≤ G * (8 - x) ^ 8) : Real.exp x ≤ G := by
  have p : 0 < 8 - x := sub_pos.2 h0
  have a : 1 - x / 8 ≤ Real.exp (-(x / 8)) := by linarith only [Real.add_one_le_exp (-(x / 8))]
  have b := pow_le_pow_left₀ (by linarith only [p] : 0 ≤ 1 - x / 8) a 8
  rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * -(x / 8) = -x by push_cast; ring, Real.exp_neg] at b
  have c : (1 - x / 8) ^ 8 * 8 ^ 8 = (8 - x) ^ 8 := by ring
  have e := Real.exp_pos x
  have d := mul_le_mul_of_nonneg_right b e.le
  rw [inv_mul_cancel₀ e.ne'] at d
  have g : 0 < (8 - x) ^ 8 := by positivity
  have := mul_le_mul_of_nonneg_right d (by positivity : (0 : ℝ) ≤ 8 ^ 8)
  rw [mul_right_comm, c] at this
  refine le_of_mul_le_mul_right ?_ g
  linarith only [this, h]

/-- One interval `[l, h]` from the state at `a`: `ω` bounds `|v - t|`. -/
theorem tStep {l h a μ κ η ρ G s s' ω : ℝ} {E V v r₀ r : ℝ → ℝ} (hη : 0 < η) (hκ0 : 0 ≤ κ) (hμ : 0 < μ) (a1 : l ≤ a) (a2 : a ≤ h)
    (H : ∀ t, l ≤ t → t ≤ h → HasDerivAt E (V t + r₀ t) t ∧ HasDerivAt V (-(v t * E t) + r t) t ∧ |v t - t| ≤ ω ∧ (μ * r₀ t) ^ 2 + r t ^ 2 ≤ ρ ^ 2)
    (k1 : μ ^ 2 - l + ω ≤ κ * μ) (k2 : h - μ ^ 2 + ω ≤ κ * μ) (g0 : (κ + η) * (h - l) < 8) (g1 : 8 ^ 8 ≤ G * (8 - (κ + η) * (h - l)) ^ 8)
    (hs : (s + ρ ^ 2 / (η * (κ + η))) * G ≤ s') (S : TSt E V μ s a) : ∀ t, l ≤ t → t ≤ h → TSt E V μ s' t := by
  intro t t1 t2
  have q := osc_growth hη hκ0 hμ (fun t x y => (H t x y).1) (fun t x y => (H t x y).2.1) (fun t x y => by
    have := abs_le.1 (H t x y).2.2.1
    exact abs_le.2 ⟨by linarith only [this.2, k2, y], by linarith only [this.1, k1, x]⟩) (fun t x y => (H t x y).2.2.2) a1 a2 t1 t2
  have c0 : 0 ≤ ρ ^ 2 / (η * (κ + η)) := by positivity
  have e : Real.exp ((κ + η) * |t - a|) ≤ G := (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (abs_le.2 ⟨by linarith only [t1, a2], by linarith only [t2, a1]⟩ : |t - a| ≤ h - l) (by positivity))).trans (exp_le g0 g1)
  have G0 := (Real.exp_pos _).trans_le e
  rw [TSt] at S ⊢
  have A : 0 ≤ (μ * E a) ^ 2 + V a ^ 2 + ρ ^ 2 / (η * (κ + η)) := by positivity
  have p1 := mul_le_mul_of_nonneg_right e A
  have p2 := mul_le_mul_of_nonneg_left (add_le_add_left S (ρ ^ 2 / (η * (κ + η)))) G0.le
  linarith only [q, p1, p2, hs, c0]

end Mathri.Special.BesselN
