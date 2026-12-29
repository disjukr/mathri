/-
`∂/∂a` and `∂/∂b` of `Σ M_ij·a^i·b^j` (`dA`, `dB`), and the bound of such a polynomial on `[0, 1]²` or a box from two certificates.
-/
module

public import Mathri.Special.BesselV.Pol
public import Mathri.Special.BesselV.Cover
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN

/-- `∂/∂a`. -/
def dA : List (List ℤ) → List (List ℤ)
  | [] => []
  | _ :: M => tA' 1 M

/-- `d/db` of a row. -/
def d1 : List ℤ → List ℤ
  | [] => []
  | _ :: p => tR 1 p

/-- `∂/∂b`. -/
def dB (M : List (List ℤ)) : List (List ℤ) := M.map d1

private theorem tR_succ (b : ℝ) : ∀ (p : List ℤ) (k : ℤ), ev1 b (tR (k + 1) p) = ev1 b p + ev1 b (tR k p)
  | [], k => by simp [tR, ev1]
  | c :: p, k => by
    have e : ∀ k : ℤ, tR k (c :: p) = k * c :: tR (k + 1) p := fun k => rfl
    rw [e, e, ev1, tR_succ b p (k + 1), ev1, ev1]; push_cast; ring

private theorem smul_ev1 (c : ℤ) (b : ℝ) : ∀ r : List ℤ, ev1 b (r.map (c * ·)) = c * ev1 b r
  | [] => by simp [ev1]
  | x :: r => by rw [List.map_cons, ev1, smul_ev1 c b r, ev1]; push_cast; ring

private theorem tA_succ (a b : ℝ) : ∀ (M : List (List ℤ)) (k : ℤ), ev2 a b (tA' (k + 1) M) = ev2 a b M + ev2 a b (tA' k M)
  | [], k => by simp [tA', ev2]
  | r :: M, k => by
    have e : ∀ k : ℤ, tA' k (r :: M) = r.map (k * ·) :: tA' (k + 1) M := fun k => rfl
    rw [e, e, ev2, tA_succ a b M (k + 1), ev2, ev2, smul_ev1, smul_ev1]; push_cast; ring

private theorem d1_step (b : ℝ) (c : ℤ) (p : List ℤ) : ev1 b (d1 (c :: p)) = ev1 b p + b * ev1 b (d1 p) := by
  rw [d1, show (1 : ℤ) = 0 + 1 from rfl, tR_succ]
  cases p with
  | nil => simp [tR, d1, ev1]
  | cons x p => rw [show tR 0 (x :: p) = 0 * x :: tR 1 p from rfl, d1]; simp only [ev1]; push_cast; ring

private theorem dA_step (a b : ℝ) (r : List ℤ) (M : List (List ℤ)) : ev2 a b (dA (r :: M)) = ev2 a b M + a * ev2 a b (dA M) := by
  rw [dA, show (1 : ℤ) = 0 + 1 from rfl, tA_succ]
  cases M with
  | nil => simp [tA', dA, ev2]
  | cons x M => rw [show tA' 0 (x :: M) = x.map (0 * ·) :: tA' 1 M from rfl, dA]; simp only [ev2]; rw [smul_ev1]; push_cast; ring

theorem d1_has (b : ℝ) : ∀ p : List ℤ, HasDerivAt (fun b => ev1 b p) (ev1 b (d1 p)) b
  | [] => by simpa [ev1, d1] using hasDerivAt_const b (0 : ℝ)
  | c :: p => (((hasDerivAt_id b).mul (d1_has b p)).const_add (c : ℝ)).congr_deriv (by rw [d1_step]; simp only [id]; ring)

theorem dB_has (a b : ℝ) : ∀ M : List (List ℤ), HasDerivAt (fun b => ev2 a b M) (ev2 a b (dB M)) b
  | [] => by simpa [ev2, dB] using hasDerivAt_const b (0 : ℝ)
  | r :: M => (d1_has b r).add ((dB_has a b M).const_mul a)

theorem dA_has (a b : ℝ) : ∀ M : List (List ℤ), HasDerivAt (fun a => ev2 a b M) (ev2 a b (dA M)) a
  | [] => by simpa [ev2, dA] using hasDerivAt_const a (0 : ℝ)
  | r :: M => (((hasDerivAt_id a).mul (dA_has a b M)).const_add (ev1 b r)).congr_deriv (by rw [dA_step]; simp only [id]; ring)

/-- `b = c` put into the rows: a row in `a`. -/
def atB1 (M : List (List ℤ)) : List ℤ := M.map List.sum

/-- `a = 1` put in. -/
def atA1 : List (List ℤ) → List ℤ
  | [] => []
  | r :: M => ax 1 r (atA1 M)

theorem ev1_one : ∀ p : List ℤ, ev1 1 p = (p.sum : ℤ)
  | [] => by simp [ev1]
  | c :: p => by rw [ev1, ev1_one p, List.sum_cons]; push_cast; ring

theorem atB1_ev (a : ℝ) : ∀ M : List (List ℤ), ev1 a (atB1 M) = ev2 a 1 M
  | [] => rfl
  | r :: M => by rw [atB1, List.map_cons, ev1, ev2, ev1_one, ← atB1_ev a M, atB1]

theorem atA1_ev (b : ℝ) : ∀ M : List (List ℤ), ev1 b (atA1 M) = ev2 1 b M
  | [] => rfl
  | r :: M => by rw [atA1, ax_ev, atA1_ev b M, ev2]; push_cast; ring

/-- `p` at the polynomial `q`. -/
def cmp1 (q : List ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => ax 1 [c] (mul1 q (cmp1 q p))

theorem cmp1_ev (x : ℝ) (q : List ℤ) : ∀ p : List ℤ, ev1 x (cmp1 q p) = ev1 (ev1 x q) p
  | [] => rfl
  | c :: p => by rw [cmp1, ax_ev, mul1_ev, cmp1_ev x q p, ev1, ev1, ev1]; push_cast; ring

/-- The boxes cover `[0, X] × [0, Y]`. -/
def fullOK (X Y : ℚ) (C : List (ℤ × ℤ × List (ℤ × ℤ))) : Bool :=
  decide (chn 0 (colI C) = true ∧ C ≠ [] ∧ X ≤ fin 0 (colI C)) && (C.all fun c => chn 0 c.2.2 && !c.2.2.isEmpty) &&
    C.all fun c => decide (Y ≤ fin 0 c.2.2)

/-- A row with `m` entries: zeros are added or dropped. -/
def cut : ℕ → List ℤ → List ℤ
  | 0, r => if r.all (· == 0) then [] else r
  | m + 1, [] => 0 :: cut m []
  | m + 1, c :: r => c :: cut m r

theorem cut_ev (x : ℝ) : ∀ (m : ℕ) (r : List ℤ), ev1 x (cut m r) = ev1 x r
  | 0, r => by
    rw [cut]
    split_ifs with h
    · induction r with
      | nil => rfl
      | cons c r ih =>
        rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
        have := ih h.2
        simp only [ev1, h.1] at this ⊢
        rw [← this]; simp
    · rfl
  | m + 1, [] => by simp only [cut, ev1, cut_ev x m []]; simp
  | m + 1, c :: r => by rw [cut, ev1, cut_ev x m r, ev1]

theorem cut2_ev (m : ℕ) (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (M.map (cut m)) = ev2 a b M
  | [] => rfl
  | r :: M => by rw [List.map_cons, ev2, cut_ev, cut2_ev m a b M, ev2]

/-- `k·p(4b)` in `b`. -/
def sc4 : ℤ → List ℤ → List ℤ
  | _, [] => []
  | k, c :: p => k * c :: sc4 (4 * k) p

theorem sc4_ev (b : ℝ) : ∀ (p : List ℤ) (k : ℤ), ev1 b (sc4 k p) = k * ev1 (4 * b) p
  | [], k => by simp [sc4, ev1]
  | c :: p, k => by rw [sc4, ev1, sc4_ev b p, ev1]; push_cast; ring

theorem sc42_ev (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (M.map (sc4 1)) = ev2 a (4 * b) M
  | [] => rfl
  | r :: M => by rw [List.map_cons, ev2, sc4_ev, sc42_ev a b M, ev2]; push_cast; ring

/-- `N·|M| ≤ S` on the boxes. -/
def absOK (n m : ℕ) (N S : ℤ) (C : List (ℤ × ℤ × List (ℤ × ℤ))) (M : List (List ℤ)) : Bool :=
  force2 M fun M => colsOK n m C ((ad2 N [[S]] M).map (cut m)) && colsOK n m C ((ad2 (-N) [[S]] M).map (cut m))

theorem absOK_spec {X Y : ℚ} {C : List (ℤ × ℤ × List (ℤ × ℤ))} {n m : ℕ} {N S : ℤ} {M : List (List ℤ)} (hC : fullOK X Y C = true)
    (h : absOK n m N S C M = true) (hN : 0 ≤ N) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ X) (b0 : 0 ≤ b) (b1 : b ≤ Y) : N * |ev2 a b M| ≤ S := by
  simp only [fullOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨k1, k2, k3⟩, k4⟩, k5⟩ := hC
  obtain ⟨⟨l, A, L⟩, hc, ⟨r, B⟩, hq, ⟨u0, u1⟩, v0, v1⟩ := cover_spec (lb := fun _ _ => 0) k1 k2 k4 (by rw [Rat.cast_zero]; exact a0)
    (a1.trans (by exact_mod_cast k3)) (b := b) fun c hc _ _ _ => by
      have k := List.all_eq_true.1 k5 c hc
      simp only [decide_eq_true_eq] at k
      exact ⟨by rw [Rat.cast_zero]; exact b0, b1.trans (by exact_mod_cast k)⟩
  rw [absOK, force2_eq, Bool.and_eq_true] at h
  have p := colsOK_spec h.1 hc hq u0 u1 v0 v1
  have q := colsOK_spec h.2 hc hq u0 u1 v0 v1
  rw [cut2_ev, ad2_ev] at p q
  simp only [ev2, ev1] at p q
  push_cast at p q
  have hN' : (0 : ℝ) ≤ N := by exact_mod_cast hN
  have e : (N : ℝ) * |ev2 a b M| = |N * ev2 a b M| := by rw [abs_mul, abs_of_nonneg hN']
  rw [e]
  exact abs_le.2 ⟨by linarith only [p], by linarith only [q]⟩

end Mathri.Special.BesselV
