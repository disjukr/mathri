/-
Bounds of polynomials in two variables `z, t ∈ [-2, 2]` with integer coefficients, checked by the kernel: a list of rows, `p k l` the
coefficient of `t^k·z^l`, is converted exactly to the basis `e₀ = 1`, `e_n(2cos θ) = 2cos nθ` of Chebyshev's polynomials in both
variables (`pE`), and there the sum of the magnitudes (`pmag`) bounds the polynomial (`abs_ev_le`). In the powers of `z` it would be
larger by up to `(1 + √2)^n`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc.Cheb

abbrev Row := List Int
abbrev Poly := List Row

/-! ## Rows -/

def radd : Row → Row → Row
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: radd p q

def rsc (c : Int) : Row → Row
  | [] => []
  | a :: p => (c * a) :: rsc c p

/-- `Σ (n + k)·a_k·z^k`. -/
def rderN (n : Int) : Row → Row
  | [] => []
  | a :: p => (n * a) :: rderN (n + 1) p

/-- The derivative. -/
def rder : Row → Row
  | [] => []
  | _ :: p => rderN 1 p

/-- `z·Σ c_k·e_k`. -/
def rmul : Row → Row
  | [] => []
  | [c0] => [0, c0]
  | c0 :: c1 :: p => radd (0 :: c0 :: c1 :: p) (2 * c1 :: p)

/-- From the powers to the basis. -/
def rE : Row → Row
  | [] => []
  | c :: p => radd [c] (rmul (rE p))

def rmag2 : Row → Nat
  | [] => 0
  | a :: p => 2 * a.natAbs + rmag2 p
def rmag : Row → Nat
  | [] => 0
  | a :: p => a.natAbs + rmag2 p

/-- `Σ a_l·z^l`. -/
noncomputable def rv : Row → ℝ → ℝ
  | [], _ => 0
  | a :: p, z => a + z * rv p z

/-- `Σ a_l·b_(n+l)`. -/
noncomputable def re (b : ℕ → ℝ) : ℕ → Row → ℝ
  | _, [] => 0
  | n, a :: p => a * b n + re b (n + 1) p

theorem rv_radd (z : ℝ) : ∀ p q : Row, rv (radd p q) z = rv p z + rv q z
  | [], q => by simp [radd, rv]
  | a :: p, [] => by simp [radd, rv]
  | a :: p, b :: q => by simp only [radd, rv, rv_radd z p q]; push_cast; ring

theorem rv_rsc (z : ℝ) (c : Int) : ∀ p : Row, rv (rsc c p) z = c * rv p z
  | [] => by simp [rsc, rv]
  | a :: p => by simp only [rsc, rv, rv_rsc z c p]; push_cast; ring

theorem re_radd (b : ℕ → ℝ) : ∀ (n : ℕ) (p q : Row), re b n (radd p q) = re b n p + re b n q
  | n, [], q => by simp [radd, re]
  | n, a :: p, [] => by simp [radd, re]
  | n, a :: p, c :: q => by simp only [radd, re, re_radd b (n + 1) p q]; push_cast; ring

/-- The basis. -/
structure Basis (b : ℕ → ℝ) (z : ℝ) : Prop where
  zero : b 0 = 1
  one : b 1 = z
  two : z * b 1 = b 2 + 2 * b 0
  add : ∀ n, z * b (n + 2) = b (n + 3) + b (n + 1)
  le : ∀ n, |b (n + 1)| ≤ 2

theorem basis_exists {z : ℝ} (hz : |z| ≤ 2) : ∃ b, Basis b z := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  set θ := Real.arccos (z / 2)
  have c : 2 * Real.cos θ = z := by rw [Real.cos_arccos (by linarith only [h1]) (by linarith only [h2])]; ring
  have k : ∀ n : ℕ, z * (2 * Real.cos ((n + 1 : ℕ) * θ)) = 2 * Real.cos ((n + 2 : ℕ) * θ) + 2 * Real.cos ((n : ℕ) * θ) := fun n => by
    have e1 : ((n + 2 : ℕ) : ℝ) * θ = (n + 1 : ℕ) * θ + θ := by push_cast; ring
    have e2 : (n : ℝ) * θ = (n + 1 : ℕ) * θ - θ := by push_cast; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub, ← c]; ring
  refine ⟨fun n => if n = 0 then 1 else 2 * Real.cos (n * θ), by simp, by simpa using c, ?_, fun n => ?_, fun n => ?_⟩
  · have := k 0
    simp only [zero_add, Nat.cast_zero, zero_mul, Real.cos_zero] at this
    simpa using this
  · have := k (n + 1)
    simp only [Nat.succ_ne_zero, ite_false]
    rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at this
    exact this
  · simp only [Nat.succ_ne_zero, ite_false]
    rw [abs_mul, abs_two]
    linarith only [Real.abs_cos_le_one (((n + 1 : ℕ) : ℝ) * θ)]

theorem re_shift {b : ℕ → ℝ} {z : ℝ} (B : Basis b z) : ∀ (n : ℕ) (p : Row), z * re b (n + 2) p = re b (n + 3) p + re b (n + 1) p
  | n, [] => by simp [re]
  | n, a :: p => by
    simp only [re, mul_add, re_shift B (n + 1) p]
    linear_combination (a : ℝ) * B.add n

theorem re_rmul {b : ℕ → ℝ} {z : ℝ} (B : Basis b z) : ∀ p : Row, re b 0 (rmul p) = z * re b 0 p
  | [] => by simp [rmul, re]
  | [c0] => by simp [rmul, re, B.zero, B.one]; ring
  | c0 :: c1 :: p => by
    simp only [rmul, re_radd, re]
    push_cast
    have := re_shift B 0 p
    simp only [zero_add] at this ⊢
    linear_combination -this - (c1 : ℝ) * B.two + (c0 : ℝ) * (B.one - z * B.zero)

theorem re_rE {b : ℕ → ℝ} {z : ℝ} (B : Basis b z) : ∀ p : Row, re b 0 (rE p) = rv p z
  | [] => by simp [rE, re, rv]
  | c :: p => by simp only [rE, re_radd, re_rmul B, re_rE B p, re, rv, B.zero]; ring

theorem re_mag2 {b : ℕ → ℝ} {z : ℝ} (B : Basis b z) : ∀ (n : ℕ) (p : Row), |re b (n + 1) p| ≤ rmag2 p
  | n, [] => by simp [re, rmag2]
  | n, a :: p => by
    simp only [re, rmag2]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ (re_mag2 B (n + 1) p))
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (B.le n) (abs_nonneg _)

theorem re_mag {b : ℕ → ℝ} {z : ℝ} (B : Basis b z) : ∀ p : Row, |re b 0 p| ≤ rmag p
  | [] => by simp [re, rmag]
  | a :: p => by
    simp only [re, rmag, B.zero, mul_one]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ (re_mag2 B 0 p))
    rw [Nat.cast_natAbs, Int.cast_abs]

theorem hasDerivAt_rv : ∀ (p : Row) (z : ℝ), HasDerivAt (rv p) (rv (rder p) z) z
  | [], z => by simpa [rv, rder] using hasDerivAt_const z (0 : ℝ)
  | a :: p, z => by
    have k : ∀ (n : ℕ) (p : Row), rv (rderN (n + 1) p) z = rv (rderN n p) z + rv p z := fun n p => by
      induction p generalizing n with
      | nil => simp [rderN, rv]
      | cons a p ih =>
        have := ih (n + 1)
        push_cast at this
        simp only [rderN, rv, this]; push_cast; ring
    have k0 : ∀ p : Row, rv (rderN 0 p) z = z * rv (rder p) z := fun p => by cases p <;> simp [rderN, rder, rv]
    have h := ((hasDerivAt_id z).mul (hasDerivAt_rv p z)).const_add (a : ℝ)
    refine HasDerivAt.congr_deriv (f := rv (a :: p)) h ?_
    have := k 0 p
    simp only [Nat.cast_zero, zero_add] at this
    simp only [rder, this, k0, id]; ring

/-! ## Rows of rows -/

def padd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => radd a b :: padd p q

def pmap (f : Row → Row) : Poly → Poly
  | [] => []
  | a :: p => f a :: pmap f p

/-- `(a + b·z)·p`. -/
def pz (a b : Int) (p : Poly) : Poly := pmap (fun r => radd (rsc a r) (0 :: rsc b r)) p

/-- `(a + b·t)·p`. -/
def pt (a b : Int) (p : Poly) : Poly := padd (pmap (rsc a) p) ([] :: pmap (rsc b) p)

/-- `t·Σ p_k·e_k(t)`. -/
def pmul : Poly → Poly
  | [] => []
  | [c0] => [[], c0]
  | c0 :: c1 :: p => padd ([] :: c0 :: c1 :: p) (rsc 2 c1 :: p)

/-- From the powers to the basis, in both variables. -/
def pE : Poly → Poly
  | [] => []
  | c :: p => padd [rE c] (pmul (pE p))

def pmag2 : Poly → Nat
  | [] => 0
  | a :: p => 2 * rmag a + pmag2 p
def pmag : Poly → Nat
  | [] => 0
  | a :: p => rmag a + pmag2 p

/-- `Σ p_k(z)·t^k`. -/
noncomputable def ev : Poly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: p, t, z => rv r z + t * ev p t z

noncomputable def ev2 (bt bz : ℕ → ℝ) : ℕ → Poly → ℝ
  | _, [] => 0
  | n, r :: p => re bz 0 r * bt n + ev2 bt bz (n + 1) p

theorem ev_padd (t z : ℝ) : ∀ p q : Poly, ev (padd p q) t z = ev p t z + ev q t z
  | [], q => by simp [padd, ev]
  | a :: p, [] => by simp [padd, ev]
  | a :: p, b :: q => by simp only [padd, ev, ev_padd t z p q, rv_radd]; ring

theorem ev_pmap {f : Row → Row} {c : ℝ} (t z : ℝ) (h : ∀ r, rv (f r) z = c * rv r z) : ∀ p : Poly, ev (pmap f p) t z = c * ev p t z
  | [] => by simp [pmap, ev]
  | a :: p => by simp only [pmap, ev, ev_pmap t z h p, h]; ring

theorem ev_sc (t z : ℝ) (c : Int) (p : Poly) : ev (pmap (rsc c) p) t z = c * ev p t z := ev_pmap t z (rv_rsc z c) p

theorem ev_pz (t z : ℝ) (a b : Int) (p : Poly) : ev (pz a b p) t z = (a + b * z) * ev p t z :=
  ev_pmap t z (fun r => by simp only [rv_radd, rv_rsc, rv]; push_cast; ring) p

theorem ev_pt (t z : ℝ) (a b : Int) (p : Poly) : ev (pt a b p) t z = (a + b * t) * ev p t z := by
  simp only [pt, ev_padd, ev, ev_sc, rv]; ring

theorem hasDerivAt_ev (t : ℝ) : ∀ (p : Poly) (z : ℝ), HasDerivAt (ev p t) (ev (pmap rder p) t z) z
  | [], z => by simpa [ev, pmap] using hasDerivAt_const z (0 : ℝ)
  | r :: p, z => by
    have h := (hasDerivAt_rv r z).add ((hasDerivAt_ev t p z).const_mul t)
    exact HasDerivAt.congr_deriv (f := ev (r :: p) t) h rfl

theorem ev2_padd (bt bz : ℕ → ℝ) : ∀ (n : ℕ) (p q : Poly), ev2 bt bz n (padd p q) = ev2 bt bz n p + ev2 bt bz n q
  | n, [], q => by simp [padd, ev2]
  | n, a :: p, [] => by simp [padd, ev2]
  | n, a :: p, b :: q => by simp only [padd, ev2, ev2_padd bt bz (n + 1) p q, re_radd]; ring

theorem re_rsc (b : ℕ → ℝ) (c : Int) : ∀ (n : ℕ) (p : Row), re b n (rsc c p) = c * re b n p
  | n, [] => by simp [rsc, re]
  | n, a :: p => by simp only [rsc, re, re_rsc b c (n + 1) p]; push_cast; ring

theorem ev2_shift {bt bz : ℕ → ℝ} {t : ℝ} (B : Basis bt t) : ∀ (n : ℕ) (p : Poly),
    t * ev2 bt bz (n + 2) p = ev2 bt bz (n + 3) p + ev2 bt bz (n + 1) p
  | n, [] => by simp [ev2]
  | n, a :: p => by
    simp only [ev2, mul_add, ev2_shift B (n + 1) p]
    linear_combination re bz 0 a * B.add n

theorem ev2_pmul {bt bz : ℕ → ℝ} {t : ℝ} (B : Basis bt t) : ∀ p : Poly, ev2 bt bz 0 (pmul p) = t * ev2 bt bz 0 p
  | [] => by simp [pmul, ev2]
  | [c0] => by simp [pmul, ev2, re, B.zero, B.one]; ring
  | c0 :: c1 :: p => by
    simp only [pmul, ev2_padd, ev2, re_rsc, re]
    push_cast
    have := ev2_shift (bz := bz) B 0 p
    simp only [zero_add] at this ⊢
    linear_combination -this - re bz 0 c1 * B.two + re bz 0 c0 * (B.one - t * B.zero)

theorem ev2_pE {bt bz : ℕ → ℝ} {t z : ℝ} (B : Basis bt t) (Z : Basis bz z) : ∀ p : Poly, ev2 bt bz 0 (pE p) = ev p t z
  | [] => by simp [pE, ev2, ev]
  | c :: p => by simp only [pE, ev2_padd, ev2_pmul B, ev2_pE B Z p, ev2, ev, B.zero, re_rE Z]; ring

theorem ev2_mag2 {bt bz : ℕ → ℝ} {t z : ℝ} (B : Basis bt t) (Z : Basis bz z) : ∀ (n : ℕ) (p : Poly), |ev2 bt bz (n + 1) p| ≤ pmag2 p
  | n, [] => by simp [ev2, pmag2]
  | n, a :: p => by
    simp only [ev2, pmag2]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ (ev2_mag2 B Z (n + 1) p))
    rw [abs_mul, mul_comm]
    exact mul_le_mul (B.le n) (re_mag Z a) (abs_nonneg _) (by norm_num)

/-- **The bound.** -/
theorem abs_ev_le {t z : ℝ} (ht : |t| ≤ 2) (hz : |z| ≤ 2) (p : Poly) : |ev p t z| ≤ pmag (pE p) := by
  obtain ⟨bt, B⟩ := basis_exists ht
  obtain ⟨bz, Z⟩ := basis_exists hz
  rw [← ev2_pE B Z p]
  cases pE p with
  | nil => simp [ev2, pmag]
  | cons a q =>
    simp only [ev2, pmag, B.zero, mul_one]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (re_mag Z a) (ev2_mag2 B Z 0 q))

/-! ## One variable -/

/-- `p·q`. -/
def rprod : Row → Row → Row
  | [], _ => []
  | a :: p, q => radd (rsc a q) (0 :: rprod p q)

theorem rv_rprod (z : ℝ) : ∀ p q : Row, rv (rprod p q) z = rv p z * rv q z
  | [], q => by simp [rprod, rv]
  | a :: p, q => by simp only [rprod, rv_radd, rv_rsc, rv, rv_rprod z p q]; push_cast; ring

/-- The value at an integer `z`. -/
def rat (k : Int) : Row → Int
  | [] => 0
  | a :: p => a + k * rat k p

theorem rv_rat (k : Int) : ∀ p : Row, rv p k = rat k p
  | [] => by simp [rat, rv]
  | a :: p => by simp only [rat, rv, rv_rat k p]; push_cast; ring

/-- `p(t, k)` for an integer `k`, as a polynomial in `t`. -/
def pat (k : Int) : Poly → Row
  | [] => []
  | r :: p => rat k r :: pat k p

theorem rv_pat (k : Int) (t : ℝ) : ∀ p : Poly, rv (pat k p) t = ev p t k
  | [] => rfl
  | r :: p => by simp only [pat, rv, ev, rv_pat k t p, rv_rat]

theorem abs_rv_le {z : ℝ} (hz : |z| ≤ 2) (p : Row) : |rv p z| ≤ rmag (rE p) := by
  obtain ⟨b, B⟩ := basis_exists hz
  rw [← re_rE B p]; exact re_mag B _

/-- A lower bound, on a row in the basis. -/
def rlow : Row → Int
  | [] => 0
  | a :: p => a - rmag2 p

theorem rlow_le {z : ℝ} (hz : |z| ≤ 2) (p : Row) : (rlow (rE p) : ℝ) ≤ rv p z := by
  obtain ⟨b, B⟩ := basis_exists hz
  rw [← re_rE B p]
  cases rE p with
  | nil => simp [rlow, re]
  | cons a q =>
    simp only [rlow, re, B.zero, mul_one]
    push_cast
    have := (abs_le.1 (re_mag2 B 0 q)).1
    linarith only [this]

end Mathri.Special.GammaInc.Cheb
