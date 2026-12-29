/-
Integer polynomials by their values at one `m = 2^K` (`pk`), for the kernel: sums and products of polynomials are those of integers, and
the digits of the result are its coefficients, as these are far below `m` (`dig_spec`).
-/
module

public import Mathri.Real.PolyBound

@[expose] public section

namespace Mathri.Special.PolyMul

open Mathri.Poly

/-- `p(m)`. -/
def pk (m : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: p => forceZ (pk m p) fun r => Int.add a (Int.mul (.ofNat m) r)

/-- The digits `w_i - h` of `w` to the base `m`. -/
def unp (m h : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, w => forceN (Nat.mod w m) fun r => forceN (Nat.div w m) fun w' => Int.subNatNat r h :: unp m h n w'

theorem pk_ev (m : ℕ) : ∀ p : List ℤ, (pk m p : ℝ) = ev p m
  | [] => by simp [pk, ev]
  | a :: p => by
    rw [pk, forceZ_eq, ev, ← pk_ev m p]
    show ((a + (m : ℤ) * pk m p : ℤ) : ℝ) = _
    push_cast; ring

/-- Small digits are determined. -/
theorem pk_zero {m : ℕ} : ∀ {p : List ℤ}, (∀ c ∈ p, |c| < m) → pk m p = 0 → ∀ y, ev p y = 0
  | [], _, _, y => by simp [ev]
  | a :: p, h, h0, y => by
    rw [pk, forceZ_eq] at h0
    have h0 : a + (m : ℤ) * pk m p = 0 := h0
    have ha := h a (List.mem_cons_self ..)
    have a0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-pk m p, by linarith only [h0]⟩ ha
    have m0 : (m : ℤ) ≠ 0 := by have := abs_nonneg a; omega
    rw [a0, zero_add] at h0
    rw [ev, a0, pk_zero (fun c hc => h c (List.mem_cons_of_mem _ hc)) ((mul_eq_zero.1 h0).resolve_left m0) y]; simp

theorem l1_add : ∀ p q : List ℤ, l1 (add p q) ≤ l1 p + l1 q
  | [], q => by simp [add, l1]
  | a :: p, [] => by simp [add, l1]
  | a :: p, b :: q => by
    have h := l1_add p q
    have h2 := Int.natAbs_add_le a b
    show (a + b).natAbs + l1 (add p q) ≤ (a.natAbs + l1 p) + (b.natAbs + l1 q)
    omega

theorem l1_smul (c : ℤ) : ∀ p : List ℤ, l1 (smul c p) = c.natAbs * l1 p
  | [] => rfl
  | a :: p => by
    show (c * a).natAbs + l1 (smul c p) = c.natAbs * (a.natAbs + l1 p)
    rw [l1_smul c p, Int.natAbs_mul, Nat.mul_add]

theorem l1_mul : ∀ p q : List ℤ, l1 (mul p q) ≤ l1 p * l1 q
  | [], q => by simp [mul, l1]
  | a :: p, q => by
    rw [mul, force_eq]
    refine (l1_add _ _).trans ?_
    rw [l1_smul]
    show a.natAbs * l1 q + ((0 : ℤ).natAbs + l1 (mul p q)) ≤ (a.natAbs + l1 p) * l1 q
    have := l1_mul p q
    rw [Int.natAbs_zero, Nat.zero_add, Nat.add_mul]; omega

theorem le_l1 : ∀ {p : List ℤ}, ∀ c ∈ p, c.natAbs ≤ l1 p
  | a :: p, c, h => by
    show _ ≤ a.natAbs + l1 p
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_l1 c h; omega

private theorem mem_add {M N : ℕ} : ∀ {p q : List ℤ}, (∀ c ∈ p, c.natAbs ≤ M) → (∀ c ∈ q, c.natAbs ≤ N) → ∀ c ∈ add p q, c.natAbs ≤ M + N
  | [], q, _, h2, c, h => by have := h2 c (by simpa [add] using h); omega
  | a :: p, [], h1, _, c, h => by have := h1 c (by simpa [add] using h); omega
  | a :: p, b :: q, h1, h2, c, h => by
    rcases List.mem_cons.1 (show c ∈ (a + b) :: add p q from h) with rfl | h
    · have := h1 a (List.mem_cons_self ..); have := h2 b (List.mem_cons_self ..); have := Int.natAbs_add_le a b; omega
    · exact mem_add (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) c h

theorem pk_add (m : ℕ) (p q : List ℤ) : pk m (add p q) = pk m p + pk m q := by
  have : ((pk m (add p q) : ℤ) : ℝ) = (pk m p + pk m q : ℤ) := by push_cast; simp only [pk_ev, ev_add]
  exact_mod_cast this

theorem pk_smul (m : ℕ) (c : ℤ) (p : List ℤ) : pk m (smul c p) = c * pk m p := by
  have : ((pk m (smul c p) : ℤ) : ℝ) = (c * pk m p : ℤ) := by push_cast; simp only [pk_ev, ev_smul]
  exact_mod_cast this

theorem pk_mul (m : ℕ) (p q : List ℤ) : pk m (mul p q) = pk m p * pk m q := by
  have : ((pk m (mul p q) : ℤ) : ℝ) = (pk m p * pk m q : ℤ) := by push_cast; simp only [pk_ev, ev_mul]
  exact_mod_cast this

theorem pk_cons (m : ℕ) (a : ℤ) (p : List ℤ) : pk m (a :: p) = a + m * pk m p := by rw [pk, forceZ_eq]; rfl

theorem pk_nil (m : ℕ) : pk m [] = 0 := rfl

/-- **Digits with the same value at `2h` as `U`, and as small, are those of `U`.** -/
theorem ev_unique {C U : List ℤ} {h L : ℕ} (hC : ∀ c ∈ C, c.natAbs ≤ h) (hU : l1 U ≤ L) (h0 : 0 < h) (hL : 2 * L ≤ h)
    (e : pk (2 * h) C = pk (2 * h) U) (y : ℝ) : ev C y = ev U y := by
  have k : ∀ c ∈ smul (-1) U, c.natAbs ≤ L := fun c hc => (le_l1 c hc).trans (by rw [l1_smul]; simpa using hU)
  have z := pk_zero (m := 2 * h) (p := add C (smul (-1) U)) (fun c hc => by
    have := mem_add hC k c hc
    rw [Int.abs_eq_natAbs]; omega) (by rw [pk_add, pk_smul, e]; ring) y
  rw [ev_add, ev_smul] at z
  push_cast at z
  linarith only [z]

/-- `f` of a list with the value `Z m` at `m = 2^K`, `K` by `L`: of `n` digits, checked. -/
def dig (L n : ℕ) (Z : ℕ → ℤ) (f : List ℤ → Bool) : Bool :=
  forceN (Nat.pow 2 (Nat.add (Nat.log2 L) 2)) fun h => forceN (Nat.mul 2 h) fun m => forceZ (Z m) fun z =>
    force (unp m h n (Int.add z (pk m (List.replicate n (.ofNat h)))).toNat) fun C =>
      decide (pk m C = z) && (C.all fun c => Nat.ble c.natAbs h) && Nat.ble (Nat.mul 2 L) h && f C

theorem dig_spec {L n : ℕ} {Z : ℕ → ℤ} {f : List ℤ → Bool} (hd : dig L n Z f = true) {U : List ℤ} (hU : l1 U ≤ L) (hZ : ∀ m, Z m = pk m U) :
    ∃ C, f C = true ∧ ∀ y, ev C y = ev U y := by
  simp only [dig, force_eq, forceN_eq, forceZ_eq] at hd
  generalize hh : Nat.pow 2 (Nat.add (Nat.log2 L) 2) = h at hd
  generalize unp _ _ _ _ = C at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
  exact ⟨C, h4, ev_unique (fun c hc => Nat.le_of_ble_eq_true (List.all_eq_true.1 h2 c hc)) hU (by rw [← hh]; exact Nat.two_pow_pos _)
    (Nat.le_of_ble_eq_true h3) (h1.trans (hZ _))⟩

end Mathri.Special.PolyMul
