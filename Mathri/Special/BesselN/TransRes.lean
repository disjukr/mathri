/-
The residuals of `A·P + B·P'/θ²` (`Mathri.Special.BesselN.airy_form`) for `A` and `B` from integer coefficients over `2^P`, in `a = (200σ + 129)/262` and
`b = 256/n² = 512/θ³` (`tf`): `r₁ = A'' - B - 2σB' - fA` and `r₂ = 2A' + (B'' - fB)/θ³`, `f` near `ψ`, are `2^-e₁` and `2^-e₂` at most (`resT₁_ok`, `resT₂_ok`).
-/
module

public import Mathri.Special.BesselN.BoxAbs
public import Mathri.Special.BesselN.Tay
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (force force_eq)

/-- The sum. This module has its own operations: those of `Mathri.Special.BesselN.OscRes` cost its certificates 2 GB of imports. -/
def adM : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], N => N
  | r :: M, [] => r :: M
  | r :: M, s :: N => Mathri.Poly.add r s :: adM M N

theorem adM_ev (a b : ℝ) : ∀ M N : List (List ℤ), ev2 a b (adM M N) = ev2 a b M + ev2 a b N
  | [], N => by simp [adM, ev2]
  | r :: M, [] => by simp [adM, ev2]
  | r :: M, s :: N => by rw [adM, ev2, ev2, ev2, adM_ev a b M N, adL_ev]; ring

theorem shM_ev (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (M.map (0 :: ·)) = b * ev2 a b M
  | [] => by simp [ev2]
  | r :: M => by rw [List.map_cons, ev2, ev2, shM_ev a b M, ev1]; push_cast; ring

/-- `r` with zeros up to the length `m`. -/
def padL (m : ℕ) (r : List ℤ) : List ℤ := r ++ List.replicate (m - r.length) 0

theorem padL_ev (m : ℕ) (b : ℝ) (r : List ℤ) : ev1 b (padL m r) = ev1 b r := by
  have z : ∀ n : ℕ, ev1 b (List.replicate n 0) = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, ev1, ih]; simp
  rw [padL]
  generalize m - r.length = n
  induction r with
  | nil => rw [List.nil_append, z, ev1]
  | cons c r ih => rw [List.cons_append, ev1, ih, ev1]

theorem padM_ev (m : ℕ) (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (M.map (padL m)) = ev2 a b M
  | [] => rfl
  | r :: M => by rw [List.map_cons, ev2, padL_ev, padM_ev m a b M, ev2]

/-- The derivative in `a`. -/
def dM : List (List ℤ) → List (List ℤ)
  | [] => []
  | _ :: M => adM ([] :: dM M) M

theorem dM_has (b : ℝ) : ∀ (M : List (List ℤ)) (a : ℝ), HasDerivAt (fun a => ev2 a b M) (ev2 a b (dM M)) a
  | [], a => by simpa [ev2, dM] using hasDerivAt_const a (0 : ℝ)
  | r :: M, a => by
    have := ((hasDerivAt_id a).mul (dM_has b M a)).const_add (ev1 b r)
    refine this.congr_deriv ?_
    rw [dM, adM_ev, ev2, ev1]; simp only [id]; ring

noncomputable def ta (σ : ℝ) : ℝ := (200 * σ + 129) / 262

/-- The polynomial `M/2^P`. -/
noncomputable def tf (P : ℕ) (M : List (List ℤ)) (b σ : ℝ) : ℝ := ev2 (ta σ) b M / 2 ^ P

/-- Its derivative in `σ`. -/
noncomputable def tf₁ (P : ℕ) (M : List (List ℤ)) (b σ : ℝ) : ℝ := 100 / 131 * tf P (dM M) b σ

noncomputable def tf₂ (P : ℕ) (M : List (List ℤ)) (b σ : ℝ) : ℝ := 100 / 131 * tf₁ P (dM M) b σ

theorem tf_has (P : ℕ) (M : List (List ℤ)) (b σ : ℝ) : HasDerivAt (tf P M b) (tf₁ P M b σ) σ := by
  have a : HasDerivAt ta (100 / 131) σ := ((((hasDerivAt_id σ).const_mul 200).add_const 129).div_const 262).congr_deriv (by norm_num)
  refine (((dM_has b M (ta σ)).comp σ a).div_const (2 ^ P)).congr_deriv ?_
  rw [tf₁, tf]; ring

theorem tf₁_has (P : ℕ) (M : List (List ℤ)) (b σ : ℝ) : HasDerivAt (tf₁ P M b) (tf₂ P M b σ) σ := (tf_has P (dM M) b σ).const_mul _

/-- `c·M`. -/
def smM (c : ℤ) (M : List (List ℤ)) : List (List ℤ) := M.map (Mathri.Poly.smul c)

theorem smM_ev (c : ℤ) (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (smM c M) = c * ev2 a b M
  | [] => by simp [smM, ev2]
  | r :: M => by
    have := smM_ev c a b M
    rw [smM] at this ⊢
    rw [List.map_cons, ev2, ev2, this, smL_ev]; ring

/-- `p(a)·M`. -/
def mulA : List ℤ → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | c :: p, M => force2 (mulA p M) fun R => adM (smM c M) ([] :: R)

theorem mulA_ev (a b : ℝ) : ∀ (p : List ℤ) (M : List (List ℤ)), ev2 a b (mulA p M) = ev1 a p * ev2 a b M
  | [], M => by simp [mulA, ev1, ev2]
  | c :: p, M => by rw [mulA, force2_eq, adM_ev, smM_ev, ev2, mulA_ev a b p M, ev1, ev1]; ring

/-- `131²·2^(2P)·r₁`. -/
def r₁M (P : ℕ) (h : List ℤ) (A B : List (List ℤ)) : List (List ℤ) :=
  force2 (mulA h A) fun X => force2 (mulA [-129, 262] (dM B)) fun Y => force2 (adM (smM (10000 * 2 ^ P) (dM (dM A))) (smM (-17161 * 2 ^ P) B)) fun S =>
    force2 (adM S (smM (-131 * 2 ^ P) Y)) fun S => adM S (smM (-17161) X)

/-- `512·131²·2^(2P)·r₂`. -/
def r₂M (P : ℕ) (h : List ℤ) (A B : List (List ℤ)) : List (List ℤ) :=
  force2 (mulA h B) fun X => force2 (adM (smM (10000 * 2 ^ P) (dM (dM B))) (smM (-17161) X)) fun S =>
    adM (smM (13414400 * 2 ^ P) (dM A)) (S.map (0 :: ·))

/-- The checks, `a` in `[l, u]/D`, one strip in `b`. -/
def resT₁ (P m : ℕ) (D l u : ℤ) (E h : List ℤ) (A B : List (List ℤ)) (K : ℤ) (e : ℕ) : Bool :=
  decide (K * 2 ^ e ≤ 17161 * 2 ^ (2 * P)) && force2 (r₁M P h A B) fun R => absT m D l u E (padL m [K]) (R.map (padL m)) 0 D

def resT₂ (P m : ℕ) (D l u : ℤ) (E h : List ℤ) (A B : List (List ℤ)) (K : ℤ) (e : ℕ) : Bool :=
  decide (K * 2 ^ e ≤ 8786432 * 2 ^ (2 * P)) && force2 (r₂M P h A B) fun R => absT m D l u E (padL m [K]) (R.map (padL m)) 0 D

theorem r₁M_ev (P : ℕ) (h : List ℤ) (A B : List (List ℤ)) (b σ : ℝ) : ev2 (ta σ) b (r₁M P h A B) =
    17161 * 2 ^ (2 * P) * (tf₂ P A b σ - tf P B b σ - 2 * σ * tf₁ P B b σ - zf P h (ta σ) * tf P A b σ) := by
  simp only [r₁M, force2_eq, adM_ev, smM_ev, mulA_ev]
  have e : ev1 (ta σ) [-129, 262] = 200 * σ := by simp only [ev1, ta]; push_cast; ring
  rw [e, tf₂, tf₁, tf₁, tf, tf, tf, tf, zf, two_mul P, pow_add]
  field_simp; push_cast; ring

theorem r₂M_ev (P : ℕ) (h : List ℤ) (A B : List (List ℤ)) (b σ : ℝ) : ev2 (ta σ) b (r₂M P h A B) =
    8786432 * 2 ^ (2 * P) * (2 * tf₁ P A b σ + (tf₂ P B b σ - zf P h (ta σ) * tf P B b σ) * (b / 512)) := by
  simp only [r₂M, force2_eq, adM_ev, smM_ev, shM_ev, mulA_ev]
  rw [tf₂, tf₁, tf₁, tf, tf, tf, zf, two_mul P, pow_add]
  field_simp; push_cast; ring

private theorem of_K {K : ℤ} {e : ℕ} {c x X : ℝ} (hc : 0 < c) (hX : X = c * x) (h : |X| ≤ K) (k : (K : ℝ) * 2 ^ e ≤ c) : |x| ≤ 1 / 2 ^ e := by
  rw [hX, abs_mul, abs_of_pos hc] at h
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hc
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ e)
  linarith only [this, k]

private theorem strip {m : ℕ} {D l u K : ℤ} {E : List ℤ} {M : List (List ℤ)} (h : absT m D l u E (padL m [K]) (M.map (padL m)) 0 D = true) {b σ : ℝ}
    (b0 : 0 ≤ b) (b1 : b ≤ 1) (s0 : (l : ℝ) ≤ D * ta σ) (s1 : (D : ℝ) * ta σ ≤ u) : |ev2 (ta σ) b M| ≤ K := by
  have D0 : (0 : ℝ) ≤ D := by
    have := h
    simp only [absT, force2_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1.2.le
  have c := absT_spec h s0 s1
    (by push_cast; positivity) (mul_le_of_le_one_right D0 b1)
  rw [padM_ev, padL_ev] at c
  simpa only [ev1, mul_zero, add_zero] using c

theorem resT₁_ok {P m : ℕ} {D l u : ℤ} {E h : List ℤ} {A B : List (List ℤ)} {K : ℤ} {e : ℕ} (H : resT₁ P m D l u E h A B K e = true) {b σ : ℝ}
    (b0 : 0 ≤ b) (b1 : b ≤ 1) (s0 : (l : ℝ) ≤ D * ta σ) (s1 : (D : ℝ) * ta σ ≤ u) :
    |tf₂ P A b σ - tf P B b σ - 2 * σ * tf₁ P B b σ - zf P h (ta σ) * tf P A b σ| ≤ 1 / 2 ^ e := by
  simp only [resT₁, force2_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  exact of_K (by positivity) (r₁M_ev P h A B b σ) (strip H.2 b0 b1 s0 s1) (by exact_mod_cast H.1)

theorem resT₂_ok {P m : ℕ} {D l u : ℤ} {E h : List ℤ} {A B : List (List ℤ)} {K : ℤ} {e : ℕ} (H : resT₂ P m D l u E h A B K e = true) {b σ : ℝ}
    (b0 : 0 ≤ b) (b1 : b ≤ 1) (s0 : (l : ℝ) ≤ D * ta σ) (s1 : (D : ℝ) * ta σ ≤ u) :
    |2 * tf₁ P A b σ + (tf₂ P B b σ - zf P h (ta σ) * tf P B b σ) * (b / 512)| ≤ 1 / 2 ^ e := by
  simp only [resT₂, force2_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  exact of_K (by positivity) (r₂M_ev P h A B b σ) (strip H.2 b0 b1 s0 s1) (by exact_mod_cast H.1)

/-- A bound of `tf P M` itself. -/
def sizT (m : ℕ) (D : ℤ) (E : List ℤ) (M : List (List ℤ)) (K : ℤ) : Bool := absT m D 0 D E (padL m [K]) (M.map (padL m)) 0 D

theorem sizT_ok {P m : ℕ} {D : ℤ} {E : List ℤ} {M : List (List ℤ)} {K : ℤ} (H : sizT m D E M K = true) {b σ : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (s0 : ((0 : ℤ) : ℝ) ≤ D * ta σ) (s1 : (D : ℝ) * ta σ ≤ D) : |tf P M b σ| ≤ K / 2 ^ P := by
  rw [tf, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]
  exact div_le_div_of_nonneg_right (strip H b0 b1 s0 s1) (by positivity)

end Mathri.Special.BesselN
