/-
The residual of the form below the transition, on cells of `a = c·ω - j` and `b = N·g - k`, for `W = Σ M_ij·a^i·b^j` in integers: the matrices of
`E W = -2(j + a)·∂_a W + 3(k + b)·∂_b W` (`eMQ`) and of `4c(k + b)·R` (`rQ`), and the checks by `absT` (`resQ`, `bdQ`). Apart from the forms: the certificates
import no more than this.
-/
module

public import Mathri.Special.BesselN.TransRes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (deriv force force_eq)

/-- `(-2i + 3j)·c_ij + 3k(j + 1)·c_i(j+1)`, `i` the power of the first row. -/
def eMR (k : ℤ) : ℤ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | i, r :: M => force (deriv r) fun d => Mathri.Poly.add (Mathri.Poly.smul (-2 * i) r) (Mathri.Poly.add (Mathri.Poly.smul (3 * k) d) (0 :: Mathri.Poly.smul 3 d)) :: eMR k (i + 1) M

/-- `E W`. -/
def eMQ (j k : ℤ) (M : List (List ℤ)) : List (List ℤ) := adM (eMR k 0 M) (smM (-2 * j) (dM M))

theorem ev1_hasD (b : ℝ) : ∀ r : List ℤ, HasDerivAt (fun x => ev1 x r) (ev1 b (deriv r)) b := by
  intro r
  have e : ∀ (x : ℝ) (r : List ℤ), ev1 x r = Mathri.Poly.ev r x := fun x r => by
    induction r with
    | nil => rfl
    | cons c r ih => rw [ev1, Mathri.Poly.ev, ih]
  simp only [e]
  exact Mathri.Poly.hasDerivAt_ev r b

private theorem eMR_has {A B : ℝ → ℝ} {κ x : ℝ} {j k : ℤ} (hA : HasDerivAt A (κ * (-2 * (j + A x))) x) (hB : HasDerivAt B (κ * (3 * (k + B x))) x) :
    ∀ (M : List (List ℤ)) (i : ℤ), HasDerivAt (fun x => ev2 (A x) (B x) M)
      (κ * (ev2 (A x) (B x) (eMR k i M) + 2 * i * ev2 (A x) (B x) M - 2 * j * ev2 (A x) (B x) (dM M))) x
  | [], i => by simpa [ev2, eMR, dM] using hasDerivAt_const x (0 : ℝ)
  | r :: M, i => by
    have ih := eMR_has hA hB M (i + 1)
    refine (((ev1_hasD (B x) r).comp x hB).add (hA.mul ih)).congr_deriv ?_
    rw [eMR, force_eq, ev2, ev2, adL_ev, adL_ev, smL_ev, smL_ev, ev1, smL_ev, dM, adM_ev, ev2, ev1]; push_cast; ring

theorem eMQ_has {A B : ℝ → ℝ} {κ x : ℝ} {j k : ℤ} (hA : HasDerivAt A (κ * (-2 * (j + A x))) x) (hB : HasDerivAt B (κ * (3 * (k + B x))) x)
    (M : List (List ℤ)) : HasDerivAt (fun x => ev2 (A x) (B x) M) (κ * ev2 (A x) (B x) (eMQ j k M)) x := by
  refine (eMR_has hA hB M 0).congr_deriv ?_
  rw [eMQ, adM_ev, smM_ev]; push_cast; ring

/-- `(α + β·a)·(k + b)·M`. -/
def mQ (α β k : ℤ) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (smM α M) fun X => force2 (adM X ([] :: smM β M)) fun Y => adM (smM k Y) (Y.map (0 :: ·))

theorem mQ_ev (α β k : ℤ) (a b : ℝ) (M : List (List ℤ)) : ev2 a b (mQ α β k M) = (α + β * a) * (k + b) * ev2 a b M := by
  simp only [mQ, force2_eq, adM_ev, ev2, ev1, shM_ev, smM_ev]; ring

/-- `4c(k + b)·R`, `R` the residual, for `s = ±1`. -/
def rQ (c j N k s : ℤ) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (eMQ j k M) fun M₁ => force2 (eMQ j k M₁) fun M₂ => force2 (mQ (4 * (c - j)) (-4) k M₂) fun A => force2 (mQ (4 * (3 * c - j)) (-4) k M₁) fun B =>
    force2 (mQ (5 * c - j) (-1) k M) fun C => force2 (adM A B) fun S => force2 (adM S C) fun S => adM S (smM (-(8 * s * N * c)) M₁)

theorem rQ_ev (c j N k s : ℤ) (a b : ℝ) (M : List (List ℤ)) : ev2 a b (rQ c j N k s M) = 4 * (k + b) * ((c - (j + a)) * ev2 a b (eMQ j k (eMQ j k M)) +
    (3 * c - (j + a)) * ev2 a b (eMQ j k M) + (5 * c - (j + a)) / 4 * ev2 a b M) - 8 * s * N * c * ev2 a b (eMQ j k M) := by
  simp only [rQ, force2_eq, adM_ev, mQ_ev, smM_ev]; push_cast; ring

/-- `|R| ≤ K` for `a` in `[u, v]/D`, in cells at `E/D`, and `b` in `[l, h]/D`. -/
def resQ (m : ℕ) (D u v : ℤ) (E : List ℤ) (c j N k s K : ℤ) (M : List (List ℤ)) (l h : ℤ) : Bool :=
  force2 (rQ c j N k s M) fun R => absT m D u v E (padL m [4 * c * k * K, 4 * c * K]) (R.map (padL m)) l h

/-- `|W - c| ≤ K` likewise. -/
def bdQ (m : ℕ) (D u v : ℤ) (E : List ℤ) (c K : ℤ) (M : List (List ℤ)) (l h : ℤ) : Bool :=
  force2 (adM [[-c]] M) fun R => absT m D u v E (padL m [K]) (R.map (padL m)) l h

theorem resQ_spec {m : ℕ} {D u v : ℤ} {E : List ℤ} {c j N k s K l h : ℤ} {M : List (List ℤ)} (H : resQ m D u v E c j N k s K M l h = true)
    {a b : ℝ} (a0 : (u : ℝ) ≤ D * a) (a1 : D * a ≤ (v : ℝ)) (b0 : (l : ℝ) ≤ D * b) (b1 : D * b ≤ (h : ℝ)) :
    |ev2 a b (rQ c j N k s M)| ≤ 4 * c * (k + b) * K := by
  rw [resQ, force2_eq] at H
  have c := absT_spec H a0 a1 b0 b1
  rw [padM_ev, padL_ev] at c
  simp only [ev1] at c
  push_cast at c
  exact c.trans (le_of_eq (by ring))

theorem bdQ_spec {m : ℕ} {D u v : ℤ} {E : List ℤ} {c K l h : ℤ} {M : List (List ℤ)} (H : bdQ m D u v E c K M l h = true)
    {a b : ℝ} (a0 : (u : ℝ) ≤ D * a) (a1 : D * a ≤ (v : ℝ)) (b0 : (l : ℝ) ≤ D * b) (b1 : D * b ≤ (h : ℝ)) : |ev2 a b M - c| ≤ K := by
  rw [bdQ, force2_eq] at H
  have g := absT_spec H a0 a1 b0 b1
  rw [padM_ev, padL_ev, adM_ev] at g
  simp only [ev1, ev2] at g
  convert g using 1
  · congr 1; push_cast; ring
  · ring

/-- One of the cells `[l, L₀], [L₀, L₁], …` holds `y`. -/
theorem strips {f : ℤ → ℤ → Prop} {y : ℝ} : ∀ (L : List ℤ) (l : ℤ), List.IsChain f (l :: L) → (l : ℝ) ≤ y →
    y ≤ ((l :: L).getLast (List.cons_ne_nil _ _) : ℤ) → L ≠ [] → ∃ a b : ℤ, f a b ∧ (a : ℝ) ≤ y ∧ y ≤ b
  | [], _, _, _, _, h => absurd rfl h
  | b :: L, l, H, h0, h1, _ => by
    rw [List.isChain_cons_cons] at H
    rcases le_total y b with c | c
    · exact ⟨l, b, H.1, h0, c⟩
    · cases L with
      | nil => exact ⟨l, b, H.1, h0, h1⟩
      | cons d L => exact strips (d :: L) b H.2 c (by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h1) (List.cons_ne_nil _ _)

/-! ## The values on the sides of a cell -/

/-- At `b = 0` and `b = 1`, in `a`. -/
def vb0 (M : List (List ℤ)) : List ℤ := M.map fun r => r.headD 0
def vb1 (M : List (List ℤ)) : List ℤ := M.map fun r => r.foldr Int.add 0

/-- At `a = 0` and `a = 1`, in `b`. -/
def va0 (M : List (List ℤ)) : List ℤ := M.headD []
def va1 (M : List (List ℤ)) : List ℤ := M.foldr Mathri.Poly.add []

theorem vb0_ev (a : ℝ) : ∀ M : List (List ℤ), ev1 a (vb0 M) = ev2 a 0 M
  | [] => rfl
  | r :: M => by
    have := vb0_ev a M
    rw [vb0] at this
    rw [vb0, List.map_cons, ev1, this, ev2]
    cases r <;> simp [ev1]

theorem vb1_ev (a : ℝ) : ∀ M : List (List ℤ), ev1 a (vb1 M) = ev2 a 1 M
  | [] => rfl
  | r :: M => by
    have := vb1_ev a M
    rw [vb1] at this
    rw [vb1, List.map_cons, ev1, this, ev2]
    congr 1
    induction r with
    | nil => simp [ev1]
    | cons c r ih => rw [List.foldr_cons, ev1, ← ih, one_mul]; simp only [Int.add_def]; push_cast; ring

theorem va0_ev (b : ℝ) (M : List (List ℤ)) : ev1 b (va0 M) = ev2 0 b M := by
  cases M <;> simp [va0, ev1, ev2]

theorem va1_ev (b : ℝ) : ∀ M : List (List ℤ), ev1 b (va1 M) = ev2 1 b M
  | [] => rfl
  | r :: M => by
    have := va1_ev b M
    rw [va1] at this
    rw [va1, List.foldr_cons, adL_ev, this, ev2, one_mul]

/-- `|p - q| ≤ K` on `[0, 1]`, by 25 cells. -/
def jnB (K : ℤ) (p q : List ℤ) : Bool :=
  absT 1 25 0 25 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [K]
    ((Mathri.Poly.add p (Mathri.Poly.smul (-1) q)).map fun c => [c]) 0 25

private theorem col_ev (a b : ℝ) : ∀ p : List ℤ, ev2 a b (p.map fun c => [c]) = ev1 a p
  | [] => rfl
  | c :: p => by rw [List.map_cons, ev2, col_ev a b p, ev1, ev1, ev1, mul_zero, add_zero]

theorem jnB_ok {K : ℤ} {p q : List ℤ} (h : jnB K p q = true) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : |ev1 y p - ev1 y q| ≤ K := by
  have c := absT_spec h (a := y) (b := y) (by push_cast; linarith only [h0]) (by push_cast; linarith only [h1]) (by push_cast; linarith only [h0])
    (by push_cast; linarith only [h1])
  rw [col_ev, adL_ev, smL_ev] at c
  simp only [ev1] at c
  push_cast at c
  convert c using 1
  · congr 1; ring
  · ring

end Mathri.Special.BesselN
