/-
The dominant solution from one cell of the form below the transition to the next: 4 cells of `ω` and 3 of `g ≤ 1/10`, to the left, where `ω` increases
and `g` decreases (`walk`).
-/
module

public import Mathri.Special.BesselN.ExpCell
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpWalk

open Mathri.Special.BesselJ Mathri.Special.BesselN

/-- The cells `W j k` with their residuals `K` and their differences `κ` at the borders, in units of `2^-P`. -/
structure Grid (P : ℕ) (W : ℕ → ℕ → List (List ℤ)) (K κ : ℤ) : Prop where
  κ0 : 0 ≤ κ
  ok : ∀ j k : ℕ, j ≤ 3 → k ≤ 2 → CellOK P 4 j 30 k 1 K (W j k)
  w : ∀ j k : ℕ, j ≤ 2 → k ≤ 2 → ∀ n x : ℝ, 4 * wE n x = j + 1 → (k : ℝ) ≤ 30 * gE n x → 30 * gE n x ≤ k + 1 →
    |wQ P 4 (j + 1 : ℕ) 30 k (W (j + 1) k) n x - wQ P 4 j 30 k (W j k) n x| ≤ κ / 2 ^ P ∧
      |wQ P 4 (j + 1 : ℕ) 30 k (eMQ (j + 1 : ℕ) k (W (j + 1) k)) n x - wQ P 4 j 30 k (eMQ j k (W j k)) n x| ≤ κ / 2 ^ P
  g : ∀ j k : ℕ, j ≤ 3 → k ≤ 1 → ∀ n x : ℝ, (j : ℝ) ≤ 4 * wE n x → 4 * wE n x ≤ j + 1 → 30 * gE n x = k + 1 →
    |wQ P 4 j 30 k (W j k) n x - wQ P 4 j 30 (k + 1 : ℕ) (W j (k + 1)) n x| ≤ κ / 2 ^ P ∧
      |wQ P 4 j 30 k (eMQ j k (W j k)) n x - wQ P 4 j 30 (k + 1 : ℕ) (eMQ j (k + 1 : ℕ) (W j (k + 1))) n x| ≤ κ / 2 ^ P

variable {f₀ f₁ : ℝ → ℝ} {C : ℝ} {P n : ℕ} {W : ℕ → ℕ → List (List ℤ)} {K κ : ℤ}

/-- A border of `Grid.w` from its checks. -/
theorem of_w {j k : ℕ} {M M' : List (List ℤ)} (e : W j k = M) (e' : W (j + 1) k = M') (h : jnB κ (va0 M') (va1 M) = true)
    (h' : jnB κ (va0 (eMQ (j + 1 : ℕ) k M')) (va1 (eMQ j k M)) = true) (n x : ℝ) (b : 4 * wE n x = j + 1) (b0 : (k : ℝ) ≤ 30 * gE n x) (b1 : 30 * gE n x ≤ k + 1) :
    |wQ P 4 (j + 1 : ℕ) 30 k (W (j + 1) k) n x - wQ P 4 j 30 k (W j k) n x| ≤ κ / 2 ^ P ∧
      |wQ P 4 (j + 1 : ℕ) 30 k (eMQ (j + 1 : ℕ) k (W (j + 1) k)) n x - wQ P 4 j 30 k (eMQ j k (W j k)) n x| ≤ κ / 2 ^ P := by
  rw [e, e']
  have a0 : (((k : ℤ) : ℝ)) ≤ ((30 : ℤ) : ℝ) * gE n x := by push_cast; exact b0
  have a1 : ((30 : ℤ) : ℝ) * gE n x ≤ ((k : ℤ) : ℝ) + 1 := by push_cast; exact b1
  have a : ((4 : ℤ) : ℝ) * wE n x = ((j : ℤ) : ℝ) + 1 := by push_cast; exact b
  have t := join_w (P := P) h a0 a1 a
  have t' := join_w (P := P) h' a0 a1 a
  rw [← Nat.cast_succ] at t t'
  exact ⟨t, t'⟩

/-- A border of `Grid.g` from its checks. -/
theorem of_g {j k : ℕ} {M M' : List (List ℤ)} (e : W j k = M) (e' : W j (k + 1) = M') (h : jnB κ (vb0 M') (vb1 M) = true)
    (h' : jnB κ (vb0 (eMQ j (k + 1 : ℕ) M')) (vb1 (eMQ j k M)) = true) (n x : ℝ) (a0 : (j : ℝ) ≤ 4 * wE n x) (a1 : 4 * wE n x ≤ j + 1) (b : 30 * gE n x = k + 1) :
    |wQ P 4 j 30 k (W j k) n x - wQ P 4 j 30 (k + 1 : ℕ) (W j (k + 1)) n x| ≤ κ / 2 ^ P ∧
      |wQ P 4 j 30 k (eMQ j k (W j k)) n x - wQ P 4 j 30 (k + 1 : ℕ) (eMQ j (k + 1 : ℕ) (W j (k + 1))) n x| ≤ κ / 2 ^ P := by
  rw [e, e']
  have b0 : ((j : ℤ) : ℝ) ≤ ((4 : ℤ) : ℝ) * wE n x := by push_cast; exact a0
  have b1 : ((4 : ℤ) : ℝ) * wE n x ≤ ((j : ℤ) : ℝ) + 1 := by push_cast; exact a1
  have a : ((30 : ℤ) : ℝ) * gE n x = ((k : ℤ) : ℝ) + 1 := by push_cast; exact b
  have t := join_g (P := P) h b0 b1 a
  have t' := join_g (P := P) h' b0 b1 a
  rw [← Nat.cast_succ] at t t'
  exact ⟨t, t'⟩

/-- To the left of `p`: the point itself is in the cell, or a border is. -/
private theorem next {n p x : ℝ} {j k : ℕ} (x0 : 0 < x) (xp : x ≤ p) (pn : p < n) (c : InQ 4 j 30 k n p) :
    (4 * wE n x ≤ j + 1 ∧ (k : ℝ) ≤ 30 * gE n x) ∨ (∃ q, x ≤ q ∧ q ≤ p ∧ 4 * wE n q = j + 1 ∧ (k : ℝ) ≤ 30 * gE n q ∧ j ≤ 2) ∨
      ∃ q, x ≤ q ∧ q ≤ p ∧ 4 * wE n q ≤ j + 1 ∧ (k : ℝ) = 30 * gE n q ∧ 1 ≤ k := by
  have xn := xp.trans_lt pn
  have c1 := c.a1
  have c2 := c.b0
  push_cast at c1 c2
  have B2 : ∀ y, x ≤ y → y ≤ p → 4 * wE n y ≤ j + 1 → 30 * gE n y < k → ∃ q, x ≤ q ∧ q ≤ p ∧ 4 * wE n q ≤ j + 1 ∧ (k : ℝ) = 30 * gE n q ∧ 1 ≤ k :=
    fun y a b h1 h2 => by
      have y0 := x0.trans_le a
      obtain ⟨q, q1, q2, q3⟩ := border (γ := k / 30) y0 b pn (by linarith only [h2]) (by linarith only [c2])
      refine ⟨q, a.trans q1, q2, by linarith only [h1, wE_anti (n := n) y0 q1], by linarith only [q3], ?_⟩
      have g0 := gE_pos y0 (b.trans_lt pn)
      exact Nat.one_le_iff_ne_zero.2 fun h => by rw [h] at h2; push_cast at h2; linarith only [h2, g0]
  rcases le_or_gt (4 * wE n x) (j + 1) with h1 | h1
  · rcases le_or_gt (k : ℝ) (30 * gE n x) with h2 | h2
    · exact .inl ⟨h1, h2⟩
    · exact .inr (.inr (B2 x le_rfl xp h1 h2))
  · obtain ⟨q, q1, q2, q3⟩ := border_w (n := n) (γ := (j + 1) / 4) xp (by linarith only [h1]) (by linarith only [c1])
    have q3 : 4 * wE n q = j + 1 := by linarith only [q3]
    rcases le_or_gt (k : ℝ) (30 * gE n q) with h2 | h2
    · refine .inr (.inl ⟨q, q1, q2, q3, h2, ?_⟩)
      have w1 := wE_lt x0 xn
      have : (j : ℝ) < 3 := by linarith only [w1, h1]
      have : j < 3 := by exact_mod_cast this
      omega
    · exact .inr (.inr (B2 q q1 q2 q3.le h2))

/-- After `m` more cells: the sum of `E` and `57/100·ζ` grows by `e` a cell, `ζ` by `z`. -/
theorem walk (hs : Sol f₀ f₁) (G : Grid P W K κ) {e z Φ Z : ℝ} (hK : (K : ℝ) / 2 ^ P ≤ 1 / 100) (hz : 1 / 125 * ((K : ℝ) / 2 ^ P) + 1 / 6 * (κ / 2 ^ P) ≤ z)
    (z1 : Z + 7 * z ≤ 1 / 100) (he : 1 / 25 * ((K : ℝ) / 2 ^ P) + 23 / 20 * (κ / 2 ^ P) ≤ e) (e1 : Φ + 7 * e ≤ 1 / 100) :
    ∀ (m j k i : ℕ), j ≤ 3 → k ≤ 2 → 3 - j + k = m → i + m ≤ 6 → ∀ p x : ℝ, 0 < x → x ≤ p → p < n → gE n p ≤ 1 / 10 → InQ 4 j 30 k n p → ∀ E ζ : ℝ,
      Sq f₀ f₁ C P 4 j 30 k (W j k) E ζ n p → E + 57 / 100 * ζ ≤ Φ + i * e → ζ ≤ Z + i * z →
      ∃ j' k' : ℕ, j' ≤ 3 ∧ k' ≤ 2 ∧ InQ 4 j' 30 k' n x ∧ Sq f₀ f₁ C P 4 j' 30 k' (W j' k') (Φ + 7 * e) (Z + 7 * z) n x := by
  intro m
  induction m with
  | zero =>
    intro j k i hj hk hm hi p x x0 xp pn hg c E ζ S SE Sζ
    have p0 := x0.trans_le xp
    have K0 : 0 ≤ (K : ℝ) / 2 ^ P := (abs_nonneg _).trans ((G.ok j k hj hk).res n p p0 pn c)
    obtain ⟨E0, ζ0⟩ := S.nonneg p0 pn
    have i6 : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
    have κ0 : 0 ≤ (κ : ℝ) / 2 ^ P := by have := G.κ0; positivity
    have z0 : 0 ≤ z := by linarith only [hz, K0, κ0]
    have e0 : 0 ≤ e := by linarith only [he, K0, κ0]
    have iz := mul_le_mul_of_nonneg_right i6 z0
    have ie := mul_le_mul_of_nonneg_right i6 e0
    have ζ1 : ζ ≤ 1 / 100 := by linarith only [Sζ, iz, z1, z0]
    have E1 : E ≤ 1 / 100 := by linarith only [SE, ie, e1, e0, ζ0]
    have L := c.a0
    have U := c.b1
    push_cast at L U
    have go : ∀ q, x ≤ q → q ≤ p → InQ 4 j 30 k n q → ∃ E' ζ', Sq f₀ f₁ C P 4 j 30 k (W j k) E' ζ' n q ∧
        E' + 57 / 100 * ζ' ≤ Φ + i * e + 1 / 25 * ((K : ℝ) / 2 ^ P) ∧ ζ' ≤ Z + i * z + 1 / 125 * ((K : ℝ) / 2 ^ P) := fun q a b cq => by
      obtain ⟨E', ζ', s1, s2, s3⟩ := q_step hs (G.ok j k hj hk) (by norm_num) (by norm_num) (x0.trans_le a) b pn cq c hg S E1 ζ1 hK
      exact ⟨E', ζ', s1, by linarith only [s2, SE], by linarith only [s3, Sζ]⟩
    have inq : ∀ q, x ≤ q → q ≤ p → 4 * wE n q ≤ j + 1 → (k : ℝ) ≤ 30 * gE n q → InQ 4 j 30 k n q := fun q a b h1 h2 => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast
      · linarith only [L, wE_anti (n := n) (x0.trans_le a) b]
      · exact h1
      · exact h2
      · linarith only [U, (gE_mono (x0.trans_le a) b pn).1]
    rcases next x0 xp pn c with ⟨h1, h2⟩ | ⟨q, a, b, h1, h2, j2⟩ | ⟨q, a, b, h1, h2, k1⟩
    · obtain ⟨E', ζ', s1, s2, s3⟩ := go x le_rfl xp (inq x le_rfl xp h1 h2)
      have t := (s1.nonneg x0 (xp.trans_lt pn)).2
      exact ⟨j, k, hj, hk, inq x le_rfl xp h1 h2, s1.up (by linarith only [s2, t, he, κ0, ie, e0]) (by linarith only [s3, hz, κ0, iz, z0])⟩
    · have q0 := x0.trans_le a
      have cq := inq q a b h1.le h2
      have cq' : InQ 4 (j + 1 : ℕ) 30 k n q := by
        refine ⟨?_, ?_, cq.b0, cq.b1⟩ <;> push_cast <;> linarith only [h1]
      have u := cq.b1
      push_cast at u
      obtain ⟨d0, d1⟩ := G.w j k j2 hk n q h1 h2 u
      obtain ⟨E', ζ', s1, s2, s3⟩ := go q a b cq
      have t := (s1.nonneg q0 (b.trans_lt pn)).2
      have S' := q_join (G.ok j k hj hk) (G.ok (j + 1) k (by omega) hk) q0 (b.trans_lt pn) cq cq' ((gE_mono q0 b pn).1.trans hg) s1 d0 d1
        (by linarith only [s2, t, he, κ0, ie, e0, e1]) (by linarith only [s3, hz, κ0, iz, z0, z1]) le_rfl le_rfl
      omega
    · have q0 := x0.trans_le a
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have cq := inq q a b h1 h2.le
      have l := cq.a0
      push_cast at l h2
      have cq' : InQ 4 j 30 k n q := by
        refine ⟨cq.a0, cq.a1, ?_, ?_⟩ <;> push_cast <;> linarith only [h2]
      obtain ⟨d0, d1⟩ := G.g j k hj (by omega) n q l h1 h2.symm
      obtain ⟨E', ζ', s1, s2, s3⟩ := go q a b cq
      have t := (s1.nonneg q0 (b.trans_lt pn)).2
      have S' := q_join (G.ok j (k + 1) hj hk) (G.ok j k hj (by omega)) q0 (b.trans_lt pn) cq cq' ((gE_mono q0 b pn).1.trans hg) s1 d0 d1
        (by linarith only [s2, t, he, κ0, ie, e0, e1]) (by linarith only [s3, hz, κ0, iz, z0, z1]) le_rfl le_rfl
      omega
  | succ m ih =>
    intro j k i hj hk hm hi p x x0 xp pn hg c E ζ S SE Sζ
    have p0 := x0.trans_le xp
    have K0 : 0 ≤ (K : ℝ) / 2 ^ P := (abs_nonneg _).trans ((G.ok j k hj hk).res n p p0 pn c)
    obtain ⟨E0, ζ0⟩ := S.nonneg p0 pn
    have i6 : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
    have κ0 : 0 ≤ (κ : ℝ) / 2 ^ P := by have := G.κ0; positivity
    have z0 : 0 ≤ z := by linarith only [hz, K0, κ0]
    have e0 : 0 ≤ e := by linarith only [he, K0, κ0]
    have iz := mul_le_mul_of_nonneg_right i6 z0
    have ie := mul_le_mul_of_nonneg_right i6 e0
    have ζ1 : ζ ≤ 1 / 100 := by linarith only [Sζ, iz, z1, z0]
    have E1 : E ≤ 1 / 100 := by linarith only [SE, ie, e1, e0, ζ0]
    have L := c.a0
    have U := c.b1
    push_cast at L U
    have go : ∀ q, x ≤ q → q ≤ p → InQ 4 j 30 k n q → ∃ E' ζ', Sq f₀ f₁ C P 4 j 30 k (W j k) E' ζ' n q ∧
        E' + 57 / 100 * ζ' ≤ Φ + i * e + 1 / 25 * ((K : ℝ) / 2 ^ P) ∧ ζ' ≤ Z + i * z + 1 / 125 * ((K : ℝ) / 2 ^ P) := fun q a b cq => by
      obtain ⟨E', ζ', s1, s2, s3⟩ := q_step hs (G.ok j k hj hk) (by norm_num) (by norm_num) (x0.trans_le a) b pn cq c hg S E1 ζ1 hK
      exact ⟨E', ζ', s1, by linarith only [s2, SE], by linarith only [s3, Sζ]⟩
    have inq : ∀ q, x ≤ q → q ≤ p → 4 * wE n q ≤ j + 1 → (k : ℝ) ≤ 30 * gE n q → InQ 4 j 30 k n q := fun q a b h1 h2 => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast
      · linarith only [L, wE_anti (n := n) (x0.trans_le a) b]
      · exact h1
      · exact h2
      · linarith only [U, (gE_mono (x0.trans_le a) b pn).1]
    rcases next x0 xp pn c with ⟨h1, h2⟩ | ⟨q, a, b, h1, h2, j2⟩ | ⟨q, a, b, h1, h2, k1⟩
    · obtain ⟨E', ζ', s1, s2, s3⟩ := go x le_rfl xp (inq x le_rfl xp h1 h2)
      have t := (s1.nonneg x0 (xp.trans_lt pn)).2
      exact ⟨j, k, hj, hk, inq x le_rfl xp h1 h2, s1.up (by linarith only [s2, t, he, κ0, ie, e0]) (by linarith only [s3, hz, κ0, iz, z0])⟩
    · have q0 := x0.trans_le a
      have cq := inq q a b h1.le h2
      have cq' : InQ 4 (j + 1 : ℕ) 30 k n q := by
        refine ⟨?_, ?_, cq.b0, cq.b1⟩ <;> push_cast <;> linarith only [h1]
      have u := cq.b1
      push_cast at u
      obtain ⟨d0, d1⟩ := G.w j k j2 hk n q h1 h2 u
      obtain ⟨E', ζ', s1, s2, s3⟩ := go q a b cq
      have t := (s1.nonneg q0 (b.trans_lt pn)).2
      have S' := q_join (G.ok j k hj hk) (G.ok (j + 1) k (by omega) hk) q0 (b.trans_lt pn) cq cq' ((gE_mono q0 b pn).1.trans hg) s1 d0 d1
        (by linarith only [s2, t, he, κ0, ie, e0, e1]) (by linarith only [s3, hz, κ0, iz, z0, z1]) le_rfl le_rfl
      exact ih (j + 1) k (i + 1) (by omega) hk (by omega) (by omega) q x x0 a (b.trans_lt pn) ((gE_mono q0 b pn).1.trans hg) cq' _ _ S'
        (by push_cast; linarith only [s2, he, κ0]) (by push_cast; linarith only [s3, hz, κ0])
    · have q0 := x0.trans_le a
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have cq := inq q a b h1 h2.le
      have l := cq.a0
      push_cast at l h2
      have cq' : InQ 4 j 30 k n q := by
        refine ⟨cq.a0, cq.a1, ?_, ?_⟩ <;> push_cast <;> linarith only [h2]
      obtain ⟨d0, d1⟩ := G.g j k hj (by omega) n q l h1 h2.symm
      obtain ⟨E', ζ', s1, s2, s3⟩ := go q a b cq
      have t := (s1.nonneg q0 (b.trans_lt pn)).2
      have S' := q_join (G.ok j (k + 1) hj hk) (G.ok j k hj (by omega)) q0 (b.trans_lt pn) cq cq' ((gE_mono q0 b pn).1.trans hg) s1 d0 d1
        (by linarith only [s2, t, he, κ0, ie, e0, e1]) (by linarith only [s3, hz, κ0, iz, z0, z1]) le_rfl le_rfl
      exact ih j k (i + 1) hj (by omega) (by omega) (by omega) q x x0 a (b.trans_lt pn) ((gE_mono q0 b pn).1.trans hg) cq' _ _ S'
        (by push_cast; linarith only [s2, he, κ0]) (by push_cast; linarith only [s3, hz, κ0])

end Mathri.Special.BesselN.F64.ExpWalk
