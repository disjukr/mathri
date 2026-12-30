/-
Products and logarithmic derivatives of the polynomials `Σ M_ij·a^i·b^j` with integer coefficients (`ev2`): along a curve where
`a' = a·α` and `b' = b·β` the derivative of such a polynomial is `α·(a·∂/∂a) + β·(b·∂/∂b)` of it (`ev2_has`).
-/
module

public import Mathri.Special.BesselN.OscRes
public import Mathri.Special.BesselN.F32.TrnBox

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN Filter Topology
open Mathri.Poly (forceN forceN_eq)

/-- `c·p + q`. -/
def ax (c : ℤ) : List ℤ → List ℤ → List ℤ
  | [], q => q
  | x :: p, [] => Int.mul c x :: ax c p []
  | x :: p, y :: q => Int.add (Int.mul c x) y :: ax c p q

/-- The product of two rows. -/
def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: p, q => if c = 0 then 0 :: mul1 p q else ax c q (0 :: mul1 p q)

/-- `M + N`. -/
def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], N => N
  | M, [] => M
  | r :: M, s :: N => ax 1 r s :: add2 M N

/-- `P·M`. -/
def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | r :: P, M => add2 (M.map (mul1 r)) ([] :: mul2 P M)

/-- `(b·∂/∂b + k)` of a row. -/
def tR : ℤ → List ℤ → List ℤ
  | _, [] => []
  | k, c :: p => Int.mul k c :: tR (Int.add k 1) p

/-- `b·∂/∂b`. -/
def tB (M : List (List ℤ)) : List (List ℤ) := M.map (tR 0)

/-- `a·∂/∂a + k`. -/
def tA' : ℤ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | k, r :: M => r.map (Int.mul k ·) :: tA' (Int.add k 1) M

/-- `a·∂/∂a`. -/
def tA (M : List (List ℤ)) : List (List ℤ) := tA' 0 M

private theorem smul_ev1 (c : ℤ) (b : ℝ) : ∀ r : List ℤ, ev1 b (r.map (c * ·)) = c * ev1 b r
  | [] => by simp [ev1]
  | x :: r => by rw [List.map_cons, ev1, smul_ev1 c b r, ev1]; push_cast; ring

theorem ax_ev (c : ℤ) (b : ℝ) : ∀ p q : List ℤ, ev1 b (ax c p q) = c * ev1 b p + ev1 b q
  | [], q => by simp [ax, ev1]
  | x :: p, [] => by
    have h := ax_ev c b p []
    simp only [ax, ev1] at h ⊢
    rw [h, show Int.mul c x = c * x from rfl]; push_cast; ring
  | x :: p, y :: q => by
    rw [ax, ev1, ax_ev c b p q, ev1, ev1, show Int.add (Int.mul c x) y = c * x + y from rfl]; push_cast; ring

theorem add2_ev (a b : ℝ) : ∀ M N : List (List ℤ), ev2 a b (add2 M N) = ev2 a b M + ev2 a b N
  | [], N => by simp [add2, ev2]
  | r :: M, [] => by simp [add2, ev2]
  | r :: M, s :: N => by rw [add2, ev2, ax_ev, add2_ev a b M N, ev2, ev2]; push_cast; ring

theorem mul1_ev (b : ℝ) : ∀ p q : List ℤ, ev1 b (mul1 p q) = ev1 b p * ev1 b q
  | [], q => by simp [mul1, ev1]
  | c :: p, q => by
    rw [mul1]
    split_ifs with h
    · rw [ev1, mul1_ev b p q, ev1, h]; push_cast; ring
    · rw [ax_ev, ev1, mul1_ev b p q, ev1]; push_cast; ring

private theorem map_mul1_ev (a b : ℝ) (r : List ℤ) : ∀ M : List (List ℤ), ev2 a b (M.map (mul1 r)) = ev1 b r * ev2 a b M
  | [] => by simp [ev2]
  | q :: M => by rw [List.map_cons, ev2, map_mul1_ev a b r M, mul1_ev, ev2]; ring

theorem mul2_ev (a b : ℝ) : ∀ P M : List (List ℤ), ev2 a b (mul2 P M) = ev2 a b P * ev2 a b M
  | [], M => by simp [mul2, ev2]
  | r :: P, M => by rw [mul2, add2_ev, map_mul1_ev, ev2, mul2_ev a b P M, ev2, ev1]; ring

/-! ## Along a curve -/

private theorem tR_cons (k c : ℤ) (p : List ℤ) : tR k (c :: p) = k * c :: tR (k + 1) p := rfl

private theorem tA_cons (k : ℤ) (r : List ℤ) (M : List (List ℤ)) : tA' k (r :: M) = r.map (k * ·) :: tA' (k + 1) M := rfl

private theorem tR_add (b : ℝ) : ∀ (p : List ℤ) (k : ℤ), ev1 b (tR k p) = k * ev1 b p + ev1 b (tR 0 p)
  | [], k => by simp [tR, ev1]
  | c :: p, k => by
    rw [tR_cons, ev1, tR_add b p (k + 1), ev1, tR_cons, ev1, tR_add b p (0 + 1)]; push_cast; ring

private theorem tA_add (a b : ℝ) : ∀ (M : List (List ℤ)) (k : ℤ), ev2 a b (tA' k M) = k * ev2 a b M + ev2 a b (tA' 0 M)
  | [], k => by simp [tA', ev2]
  | r :: M, k => by
    rw [tA_cons, ev2, tA_add a b M (k + 1), ev2, tA_cons, ev2, tA_add a b M (0 + 1), smul_ev1, smul_ev1]; push_cast; ring

theorem ev1_has {b : ℝ → ℝ} {β x : ℝ} (hb : HasDerivAt b (b x * β) x) : ∀ p : List ℤ,
    HasDerivAt (fun x => ev1 (b x) p) (β * ev1 (b x) (tR 0 p)) x
  | [] => by simpa [ev1, tR] using hasDerivAt_const x (0 : ℝ)
  | c :: p => by
    refine ((hb.mul (ev1_has hb p)).const_add (c : ℝ)).congr_deriv ?_
    rw [tR_cons, ev1, tR_add (b x) p (0 + 1)]; push_cast; ring

theorem ev2_has {a b : ℝ → ℝ} {α β x : ℝ} (ha : HasDerivAt a (a x * α) x) (hb : HasDerivAt b (b x * β) x) : ∀ M : List (List ℤ),
    HasDerivAt (fun x => ev2 (a x) (b x) M) (α * ev2 (a x) (b x) (tA M) + β * ev2 (a x) (b x) (tB M)) x
  | [] => by simpa [ev2, tA, tA', tB] using hasDerivAt_const x (0 : ℝ)
  | r :: M => by
    refine ((ev1_has hb r).add (ha.mul (ev2_has ha hb M))).congr_deriv ?_
    simp only [tA, tB, List.map_cons]
    rw [tA_cons, ev2, ev2, tA_add (a x) (b x) M (0 + 1), smul_ev1]; push_cast; ring

theorem ev1_lim {ι : Type*} {l : Filter ι} {b : ι → ℝ} {b₀ : ℝ} (hb : Tendsto b l (𝓝 b₀)) : ∀ p : List ℤ,
    Tendsto (fun x => ev1 (b x) p) l (𝓝 (ev1 b₀ p))
  | [] => by simpa only [ev1] using tendsto_const_nhds
  | c :: p => by simpa only [ev1] using (hb.mul (ev1_lim hb p)).const_add (c : ℝ)

theorem ev2_lim {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    ∀ M : List (List ℤ), Tendsto (fun x => ev2 (a x) (b x) M) l (𝓝 (ev2 a₀ b₀ M))
  | [] => by simpa only [ev2] using tendsto_const_nhds
  | r :: M => by simpa only [ev2] using (ev1_lim hb r).add (ha.mul (ev2_lim ha hb M))

/-! ## Boxes -/

/-- `⌊M/D⌋`, entry by entry. -/
def flr (D : ℕ) (M : List (List ℤ)) : List (List ℤ) := M.map fun r => r.map fun c => Int.ediv c D

private theorem flr1_le {D : ℕ} (hD : 0 < D) {b : ℝ} (hb : 0 ≤ b) : ∀ r : List ℤ, D * ev1 b (r.map fun c => Int.ediv c D) ≤ ev1 b r
  | [] => by simp [ev1]
  | c :: r => by
    have k : (D : ℝ) * (Int.ediv c D : ℤ) ≤ c := by
      have := Int.mul_ediv_self_le (x := c) (k := D) (by omega)
      exact_mod_cast this
    rw [List.map_cons, ev1, ev1, mul_add, mul_left_comm]
    exact add_le_add k (mul_le_mul_of_nonneg_left (flr1_le hD hb r) hb)

private theorem flr_le {D : ℕ} (hD : 0 < D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ M : List (List ℤ), D * ev2 a b (flr D M) ≤ ev2 a b M
  | [] => by simp [flr, ev2]
  | r :: M => by
    rw [flr, List.map_cons, ev2, ev2, mul_add, mul_left_comm]
    exact add_le_add (flr1_le hD hb r) (mul_le_mul_of_nonneg_left (flr_le hD ha hb M) ha)

/-- `0 ≤ M` on every box `[s, s + 1]/A × [r, r + 1]/B`, `0 ≤ s`, `0 ≤ r`, for a column `(s, A)` with its `(r, B)`. The boxes test
`⌊M/D⌋`, with the largest coefficients of about 128 bits: besides being smaller, those are not all multiples of `2^64`, which the
kernel's caches hash to the same value (the hash of a numeral is its last 64 bits). -/
def colsOK (n m : ℕ) (L : List (ℤ × ℤ × List (ℤ × ℤ))) (M : List (List ℤ)) : Bool :=
  force2 M fun M => forceN (2 ^ (Nat.log2 (F32.l1M M) - 128)) fun D => force2 (flr D M) fun M =>
    L.all fun c => c.2.2.all fun q => F32.nnB n m c.1 c.2.1 q.1 q.2 M

theorem colsOK_spec {n m : ℕ} {L : List (ℤ × ℤ × List (ℤ × ℤ))} {M : List (List ℤ)} (h : colsOK n m L M = true)
    {s A r B : ℤ} {l : List (ℤ × ℤ)} (h1 : (s, A, l) ∈ L) (h2 : (r, B) ∈ l) {a b : ℝ}
    (a0 : (s : ℝ) ≤ A * a) (a1 : A * a ≤ s + 1) (b0 : (r : ℝ) ≤ B * b) (b1 : B * b ≤ r + 1) : 0 ≤ ev2 a b M := by
  rw [colsOK, force2_eq, forceN_eq, force2_eq] at h
  have k := List.all_eq_true.1 (List.all_eq_true.1 h _ h1) _ h2
  have pos : ∀ {s A : ℤ} {x : ℝ}, 0 ≤ s → s + 1 ≤ A → (s : ℝ) ≤ A * x → 0 ≤ x := fun {s A x} hs hA hx =>
    nonneg_of_mul_nonneg_right ((Int.cast_nonneg hs).trans hx) (Int.cast_pos.2 (by omega))
  have t := k
  simp only [F32.nnB, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨⟨s0, s1, r0, r1⟩, _⟩, _⟩ := t
  exact (mul_nonneg (Nat.cast_nonneg _) (F32.nnB_spec k a0 a1 b0 b1)).trans
    (flr_le (Nat.two_pow_pos _) (pos s0 s1 a0) (pos r0 r1 b0) M)

end Mathri.Special.BesselV
