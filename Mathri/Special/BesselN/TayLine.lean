/-
`p((u + v·y)/2^s)` as a truncated polynomial with an error (`Ta.line`, `TIn.line`), for the kernel: the exact coefficients are the digits of one
integer (`compK`), found by a multiplication a step of Horner's scheme, and are rounded once. `Ta.ev` instead multiplies and rounds every
coefficient at each step.
-/
module

public import Mathri.Special.BesselN.Tay
public import Mathri.Special.BesselN.F32.RowsPack
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly Mathri.Special.BesselN.F32

/-- The `k` digits of `W` in base `X`, less `H` each. -/
def dgL (H X : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k + 1, W => forceZ (Int.sub (Int.ofNat (Nat.mod W X)) (Int.ofNat H)) fun r => forceN (Nat.div W X) fun W => r :: dgL H X k W

private theorem dgL_eq {H : ℕ} : ∀ (q : List ℤ) (W : ℕ), l1 q < H → (W : ℤ) = evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length →
    dgL H (2 * H) q.length W = q
  | [], _, _, _ => rfl
  | c :: q, W, h, hW => by
    have hc : c.natAbs + l1 q < H := h
    have ih := dgL_eq (H := H) q (W / (2 * H)) (by omega)
    rw [evI, List.length_cons, off, forceN_eq] at hW
    have e : (W : ℤ) = (c + H) + (2 * H : ℕ) * (evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length) := by
      rw [hW]; push_cast; ring
    have r0 : 0 ≤ c + H := by omega
    have r1 : c + H < ((2 * H : ℕ) : ℤ) := by omega
    have e1 : ((W % (2 * H) : ℕ) : ℤ) = c + H := by
      rw [Int.natCast_mod, e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt r0 r1]
    have e2 : ((W / (2 * H) : ℕ) : ℤ) = evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length := by
      rw [Int.natCast_div, e, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt r0 r1, zero_add]
    rw [List.length_cons, dgL, forceZ_eq, forceN_eq]
    change (((W % (2 * H) : ℕ) : ℤ) - H) :: dgL H (2 * H) q.length (W / (2 * H)) = _
    rw [ih e2, e1, add_sub_cancel_right]

private theorem evI_off {H : ℕ} : ∀ q : List ℤ, l1 q < H → 0 ≤ evI ((2 * H : ℕ) : ℤ) q + off H (2 * H) q.length
  | [], _ => by simp [evI, off]
  | c :: q, h => by
    have hc : c.natAbs + l1 q < H := h
    have := mul_nonneg (Int.natCast_nonneg (2 * H)) (evI_off (H := H) q (by omega))
    rw [evI, List.length_cons, off, forceN_eq]; push_cast at this ⊢
    linarith only [this, show 0 ≤ c + H by omega]

/-- `comp s u v p`, for `|u| + |v| ≤ 2^s`, as the digits of one integer. -/
def compK (s : ℕ) (u v : ℤ) (p : List ℤ) : List ℤ :=
  forceN (Nat.pow 2 (Nat.add (Nat.mul s p.length) (Nat.succ (Nat.log2 (l1 p))))) fun H => forceN (Nat.mul 2 H) fun X =>
    force (scl s p) fun q => forceZ (Int.add u (Int.mul v (Int.ofNat X))) fun x => evF x q fun W =>
      forceN (off H X p.length) fun o => forceN (Int.toNat (Int.add W (Int.ofNat o))) fun W => dgL H X p.length W

private theorem compK_eq {s : ℕ} {u v : ℤ} (h : u.natAbs + v.natAbs ≤ 2 ^ s) (p : List ℤ) : compK s u v p = comp s u v p := by
  simp only [compK, forceN_eq, force_eq, forceZ_eq, evF_eq]
  set H := Nat.pow 2 (Nat.add (Nat.mul s p.length) (Nat.succ (Nat.log2 (l1 p)))) with hH
  have b : l1 (comp s u v p) < H := by
    have a := l1_comp h p
    have c : l1 p < 2 ^ (Nat.log2 (l1 p) + 1) := Nat.lt_log2_self
    have d : H = 2 ^ (s * p.length) * 2 ^ (Nat.log2 (l1 p) + 1) := by rw [← pow_add]; rfl
    rw [d]
    exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (by positivity)).trans a) (Nat.mul_lt_mul_of_pos_left c (by positivity))
  have e := evI_scl s u v ((2 * H : ℕ) : ℤ) p
  have n := evI_off _ b
  have k := dgL_eq (comp s u v p) (evI ((2 * H : ℕ) : ℤ) (comp s u v p) + off H (2 * H) (comp s u v p).length).toNat b (Int.toNat_of_nonneg n)
  rw [comp_length] at k
  rw [← e] at k
  exact k

/-- `p((u + v·y)/2^s)`, `N` coefficients. -/
def Ta.line (s : ℕ) (u v : ℤ) (N : ℕ) (p : List ℤ) : Ta :=
  force (compK s u v p) fun q => forceN (Nat.mul s (Nat.pred p.length)) fun P => ⟨cutL P N q, cutE P N q⟩

theorem TIn.line (P : ℕ) {s : ℕ} {u v : ℤ} (h : u.natAbs + v.natAbs ≤ 2 ^ s) (N : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (p : List ℤ) :
    TIn P (Ta.line s u v N p) y (Mathri.Poly.ev p ((u + v * y) / 2 ^ s) / 2 ^ P) := by
  simp only [TIn, Ta.line, force_eq, forceN_eq, compK_eq h]
  have a := cut_ev (s * p.length.pred) N h0 h1 (comp s u v p)
  have c := ev_comp s u v y p
  rw [mul_div_cancel₀ _ (by positivity)]
  suffices e : ev1 y (comp s u v p) / 2 ^ (s * p.length.pred) = Mathri.Poly.ev p ((u + v * y) / 2 ^ s) by rw [e] at a; exact a
  rw [show ∀ q : List ℤ, ev1 y q = Mathri.Poly.ev q y from fun q => by induction q with
    | nil => rfl
    | cons c q ih => rw [ev1, Mathri.Poly.ev, ih], div_eq_iff (by positivity)]
  cases p with
  | nil => simp [comp, Mathri.Poly.ev]
  | cons c₀ p =>
    apply mul_left_cancel₀ (show (2 : ℝ) ^ s ≠ 0 by positivity)
    rw [c, List.length_cons, Nat.pred_succ, Nat.mul_succ, pow_add]; ring

end Mathri.Special.BesselN
