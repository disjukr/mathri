/-
The cells of `TI` and `TK` cover the domain: at coordinates `a = 3s/2`, `p` of `I_v` (`a = 3s`, `h` of `K_v`), whose places in the cell are
computed as `t` and `u` within `2^-42`, the polynomial of the table is that of the approximation, relatively (`iCell`, `kCell`).
-/
module

public import Mathri.Special.BesselV.F32.CellAt
public import Mathri.Special.BesselV.F32.Data
public import Mathri.Special.BesselV.FarIFn
public import Mathri.Special.BesselV.FarData
import Mathri.Special.BesselV.F32.Cells
import Mathri.Special.BesselV.F32.Tab
import Mathri.Special.BesselV.F32.PreSpec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- What the places are off their cells, at most. -/
private def ep : ℚ := 1 / 2 ^ 40

private theorem clt {p q : ℚ} (h : p < q) : (p : ℝ) < q := Rat.cast_lt.2 h
private theorem cle {p q : ℚ} (h : p ≤ q) : (p : ℝ) ≤ q := Rat.cast_le.2 h

/-! ## `I_v` -/

private def qI (b : ℚ) : ℚ := 13 / 5 * b + -3 / 5 * b ^ 2

private theorem qI_mono {b c : ℝ} (b1 : b ≤ 1) (c1 : c ≤ 1) (h : 13 / 5 * b + -3 / 5 * b ^ 2 ≤ 13 / 5 * c + -3 / 5 * c ^ 2) :
    b ≤ c := by
  by_contra k
  rw [not_le] at k
  have : 0 < (b - c) * (13 / 5 - 3 / 5 * (b + c)) := mul_pos (by linarith only [k]) (by linarith only [b1, c1])
  linarith only [this, h]

/-- The ends of the pieces. -/
private def pL (k : ℕ) : ℚ := if k = 0 then 0 else if k = 1 then 1 / 9 else 1 / 3
private def pH (k : ℕ) : ℚ := if k = 0 then 1 / 9 else if k = 1 then 1 / 3 else 1

private def loI (i k : ℕ) : ℚ := max ((i - ep) / 8) (pL k)
private def hiI (i k : ℕ) : ℚ := min ((i + 1 + ep) / 8) (pH k)

private def okI (i j k : ℕ) (c : Cel) : Bool :=
  decide (0 < c.A ∧ 0 < c.B ∧ (c.a₀ : ℚ) ≤ c.A * loI i k ∧ c.A * hiI i k ≤ c.a₀ + c.a₁ ∧
    (c.b₀ ≤ 0 ∨ 0 ≤ c.b₀ ∧ c.b₀ ≤ c.B ∧ (qI (c.b₀ / c.B) ≤ j - ep ∨ (c.b₀ / c.B : ℚ) * (3 - 2 * loI i k) ≤ loI i k)) ∧
    (c.B ≤ c.b₀ + c.b₁ ∨ 0 ≤ c.b₀ + c.b₁ ∧ j + 1 + ep ≤ qI ((c.b₀ + c.b₁) / c.B)))

private def deadI (i j k : ℕ) : Bool :=
  decide (hiI i k < loI i k ∨ j + 1 + ep < qI (loI i k / (3 - 2 * loI i k)))

private theorem covI : ∀ i < 8, ∀ j < 2, ∀ k < 3, (deadI i j k || LI.any fun e =>
    decide (e.1 = 2 * i + j ∧ e.2.1 = k) && okI i j k e.2.2 && geoOK e.2.2 8 (13 / 5) (-3 / 5) i j) = true := by decide +kernel

private theorem notI : ∀ e ∈ LI, (e.1 != 12 && e.1 != 14) = true := by decide

private theorem lo_le {a : ℝ} {i k : ℕ} (a0 : pL k ≤ a) (h : (i - ep : ℚ) ≤ 8 * a) : (loI i k : ℝ) ≤ a := by
  rw [loI, Rat.cast_max]
  refine max_le ?_ a0
  push_cast at h ⊢
  linarith only [h]

theorem iCell (fma : Bool) {a p : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (p0 : 0 < p) (p1 : p ≤ 1) (hd : a ≤ p * (3 - 2 * a)) {i j : ℕ} (hi : i < 8) (hj : j < 2)
    {r : BitVec 32} (hr : r.toNat = 64 * (2 * i + j)) {t u : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 2) (fu : Fin64 u) (hu : |val u| ≤ 1 / 2)
    (et : |val t - (8 * a - 1 / 2 - i)| ≤ 1 / 2 ^ 42) (eu : |val u - (13 / 5 * p + -3 / 5 * p ^ 2 - 1 / 2 - j)| ≤ 1 / 2 ^ 42) :
    Fin64 (cwF fma spI 3 4 Data.TI r t u) ∧ 1 / 5 ≤ ev2 a p (iPc (iKx a)) / 3 ^ 36 ∧ ev2 a p (iPc (iKx a)) / 3 ^ 36 ≤ 3 ∧
      |val (cwF fma spI 3 4 Data.TI r t u) - ev2 a p (iPc (iKx a)) / 3 ^ 36| ≤ 41 / 10 ^ 11 * (ev2 a p (iPc (iKx a)) / 3 ^ 36) := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨t3, t4⟩ := abs_le.1 et
  obtain ⟨u3, u4⟩ := abs_le.1 eu
  have hk : iKx a < 3 ∧ (pL (iKx a) : ℝ) ≤ a ∧ a ≤ pH (iKx a) := by
    unfold iKx
    split_ifs with h1 h2
    · exact ⟨by norm_num, by rw [pL]; push_cast; exact a0, by rw [pH]; push_cast; exact h1⟩
    · exact ⟨by norm_num, by rw [pL]; norm_num at h1 ⊢; exact h1.le, by rw [pH]; norm_num at h2 ⊢; exact h2⟩
    · exact ⟨by norm_num, by rw [pL]; norm_num at h2 ⊢; exact h2.le, by rw [pH]; norm_num; exact a1⟩
  generalize iKx a = k at hk ⊢
  obtain ⟨hk, k0, k1⟩ := hk
  have L : (loI i k : ℝ) ≤ a := lo_le k0 (by rw [ep]; push_cast; linarith only [t1, t4])
  have H : a ≤ hiI i k := by
    rw [hiI, Rat.cast_min]
    refine le_min ?_ k1
    rw [ep]; push_cast; linarith only [t2, t3]
  have L0 : (0 : ℝ) ≤ loI i k := by
    have : (0 : ℚ) ≤ loI i k := (by unfold pL; split_ifs <;> norm_num : (0 : ℚ) ≤ pL k).trans (le_max_right _ _)
    exact_mod_cast this
  have hl : (loI i k : ℝ) / (3 - 2 * loI i k) ≤ p := by
    rw [div_le_iff₀ (by linarith only [L, a1])]
    have := mul_le_mul_of_nonneg_left L p0.le
    linarith only [this, hd, L]
  have nd : deadI i j k = false := by
    rw [Bool.eq_false_iff, deadI, Ne, decide_eq_true_eq, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : (hiI i k : ℝ) < loI i k := by exact_mod_cast h
      linarith only [this, L, H]
    · have h' : ((j + 1 + ep : ℚ) : ℝ) < (qI (loI i k / (3 - 2 * loI i k)) : ℚ) := by exact_mod_cast h
      rw [qI, ep] at h'
      push_cast at h'
      have := qI_mono p1 (hl.trans p1) (by linarith only [h', u2, u3])
      have e := le_antisymm hl this
      rw [e] at h'
      linarith only [h', u2, u3]
  have c := covI i hi j hj k hk
  rw [nd, Bool.false_or, List.any_eq_true] at c
  obtain ⟨⟨n, k', c⟩, hm, h⟩ := c
  simp only [Bool.and_eq_true, decide_eq_true_eq, okI] at h
  obtain ⟨⟨⟨rfl, rfl⟩, A0, B0, c1, c2, c3, c4⟩, hg⟩ := h
  obtain ⟨X, hX⟩ := LI_ok _ hm
  simp only at hX
  have A0' : (0 : ℝ) < c.A := by exact_mod_cast A0
  have B0' : (0 : ℝ) < c.B := by exact_mod_cast B0
  have c1' : (c.a₀ : ℝ) ≤ c.A * loI i k' := by exact_mod_cast c1
  have c2' : (c.A * hiI i k' : ℝ) ≤ c.a₀ + c.a₁ := by exact_mod_cast c2
  have m1 := mul_le_mul_of_nonneg_left L A0'.le
  have m2 := mul_le_mul_of_nonneg_left H A0'.le
  have hT := tabI (n := 2 * i + j) (by omega)
  have q := cell_val fma (kt := 3) (ku := 4) (by norm_num) (by norm_num) (by decide) hX (B := 2) (by norm_num) (by norm_num) hT.1 hT.2.1 hg hr ft
    (ht.trans (by norm_num)) fu (hu.trans (by norm_num)) (a := a) (b := p) (c1'.trans m1) (m2.trans c2') (by
      rcases c3 with c3 | ⟨c3, c5, c6⟩
      · exact le_trans (by exact_mod_cast c3) (mul_pos B0' p0).le
      · have c3' : (0 : ℝ) ≤ c.b₀ := by exact_mod_cast c3
        have c5' : (c.b₀ : ℝ) ≤ c.B := by exact_mod_cast c5
        rw [mul_comm, ← div_le_iff₀ B0']
        rcases c6 with c6 | c6
        · have c6' : ((qI (c.b₀ / c.B) : ℚ) : ℝ) ≤ ((j - ep : ℚ) : ℝ) := by exact_mod_cast c6
          rw [qI, ep] at c6'
          push_cast at c6'
          exact qI_mono ((div_le_one B0').2 c5') p1 (by linarith only [c6', u1, u4])
        · have c6' : (c.b₀ / c.B : ℝ) * (3 - 2 * loI i k') ≤ loI i k' := by exact_mod_cast c6
          exact le_trans ((le_div_iff₀ (by linarith only [L, a1])).2 c6') hl) (by
      rcases c4 with c4 | ⟨c4, c5⟩
      · have c4' : (c.B : ℝ) ≤ c.b₀ + c.b₁ := by exact_mod_cast c4
        exact le_trans (mul_le_of_le_one_right B0'.le p1) c4'
      · have c4' : (0 : ℝ) ≤ c.b₀ + c.b₁ := by exact_mod_cast c4
        have c5' : ((j + 1 + ep : ℚ) : ℝ) ≤ (qI ((c.b₀ + c.b₁) / c.B) : ℚ) := by exact_mod_cast c5
        rw [qI, ep] at c5'
        push_cast at c5'
        rw [mul_comm, ← le_div_iff₀ B0']
        by_cases z : ((c.b₀ + c.b₁) / c.B : ℝ) ≤ 1
        · exact qI_mono p1 z (by linarith only [c5', u2, u3])
        · exact p1.trans (not_le.1 z).le)
    (by push_cast; exact et.trans (by norm_num)) (by push_cast; exact eu.trans (by norm_num))
    (by push_cast; exact abs_le.2 ⟨by linarith only [t1, t4], by linarith only [t2, t3]⟩)
    (by push_cast; exact abs_le.2 ⟨by linarith only [u1, u4], by linarith only [u2, u3]⟩)
  obtain ⟨f, e⟩ := cwF_ok fma (kt := 3) (ku := 4) (by norm_num) (by norm_num) (by decide) hT.1 (by norm_num) (by norm_num) hr ft (ht.trans (by norm_num)) fu
    (hu.trans (by norm_num))
  have lw := low_ok (hT.2.2 (notI _ hm)) (ht.trans (by norm_num)) (hu.trans (by norm_num))
  have k := cell_rel (by push_cast at e; linarith only [(abs_le.1 e).1, lw]) q.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_ofNat] at k
  have k2 := k.2.trans (mul_le_mul_of_nonneg_right (by norm_num : (4 / 10 ^ 10 + 5 * (2 / 2 ^ 40) : ℝ) ≤ 41 / 10 ^ 11) (by linarith only [k.1]))
  have up := (le_abs_self _).trans <| ab_ok hT.1 (ht.trans (by norm_num)) (hu.trans (by norm_num))
  exact ⟨f, k.1, by push_cast at e; linarith only [(abs_le.1 k2).1, (abs_le.1 e).2, up, k.1], k2⟩

/-! ## `K_v` -/

private def loK (i : ℕ) : ℚ := max 0 ((i - ep) / 4)
private def hiK (i : ℕ) : ℚ := min 1 ((i + 1 + ep) / 4)
private def blK (j : ℕ) : ℚ := max 0 ((j - ep) / 8)

private def okK (i j : ℕ) (c : Cel) : Bool :=
  decide (0 < c.A ∧ 0 < c.B ∧ (c.a₀ : ℚ) ≤ c.A * loK i ∧
    (c.A * hiK i ≤ c.a₀ + c.a₁ ∨ 6 * c.A ≤ 11 * (c.a₀ + c.a₁) ∧ 3 - 3 * ((c.a₀ + c.a₁) / c.A : ℚ) ≤ blK j ^ 2 * (3 + (c.a₀ + c.a₁) / c.A)) ∧
    (c.b₀ : ℚ) ≤ c.B * blK j ∧
    (c.B * min 1 ((j + 1 + ep) / 8 : ℚ) ≤ c.b₀ + c.b₁ ∨
      0 ≤ c.b₀ + c.b₁ ∧ 6 / 11 < loK i ∧ 3 - 3 * loK i ≤ ((c.b₀ + c.b₁) / c.B : ℚ) ^ 2 * (3 + loK i)))

private def deadK (i j : ℕ) : Bool := decide (6 / 11 < loK i ∧ 3 - 3 * loK i < blK j ^ 2 * (3 + loK i))

private theorem covK : ∀ i < 4, ∀ j < 8, (deadK i j || LK.any fun e =>
    decide (e.1 = 8 * i + j ∧ e.1 < 28) && okK i j e.2.2 && geoOK e.2.2 4 8 0 i j) = true := by decide +kernel

theorem kCell (fma : Bool) {a h : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hd : a ≤ 6 / 11 ∨ h ^ 2 * (3 + a) ≤ 3 - 3 * a) {i j : ℕ}
    (hi : i < 4) (hj : j < 8) {r : BitVec 32} (hr : r.toNat = 32 * (8 * i + j)) {t u : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 2)
    (fu : Fin64 u) (hu : |val u| ≤ 1 / 2) (et : |val t - (4 * a - 1 / 2 - i)| ≤ 1 / 2 ^ 42) (eu : |val u - (8 * h - 1 / 2 - j)| ≤ 1 / 2 ^ 42) :
    Fin64 (cwF fma spK 3 3 Data.TK r t u) ∧ 1 / 5 ≤ ev2 a h kQ0 / 3 ^ 32 ∧ ev2 a h kQ0 / 3 ^ 32 ≤ 3 ∧
      |val (cwF fma spK 3 3 Data.TK r t u) - ev2 a h kQ0 / 3 ^ 32| ≤ 101 / 10 ^ 11 * (ev2 a h kQ0 / 3 ^ 32) := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨t3, t4⟩ := abs_le.1 et
  obtain ⟨u3, u4⟩ := abs_le.1 eu
  have L : (loK i : ℝ) ≤ a := by
    rw [loK, Rat.cast_max, ep]; push_cast
    exact max_le a0 (by linarith only [t1, t4])
  have H : a ≤ hiK i := by
    rw [hiK, Rat.cast_min, ep]; push_cast
    exact le_min a1 (by linarith only [t2, t3])
  have B : (blK j : ℝ) ≤ h := by
    rw [blK, Rat.cast_max, ep]; push_cast
    exact max_le h0 (by linarith only [u1, u4])
  have B2 : h ≤ min 1 (((j : ℝ) + 1 + 1 / 2 ^ 40) / 8) := le_min h1 (by linarith only [u2, u3])
  have L0 : (0 : ℝ) ≤ loK i := by exact_mod_cast (le_max_left _ _ : (0 : ℚ) ≤ loK i)
  have B0 : (0 : ℝ) ≤ blK j := by exact_mod_cast (le_max_left _ _ : (0 : ℚ) ≤ blK j)
  have sq := pow_le_pow_left₀ B0 B 2
  have nd : deadK i j = false := by
    rw [Bool.eq_false_iff, deadK, Ne, decide_eq_true_eq]
    rintro ⟨x1, x2⟩
    have x1' := clt x1; push_cast at x1'
    have x2' := clt x2; push_cast at x2'
    rcases hd with hd | hd
    · linarith only [hd, x1', L]
    · have m := mul_le_mul sq (by linarith only [L] : (3 + loK i : ℝ) ≤ 3 + a) (by linarith only [L0]) (sq_nonneg h)
      linarith only [m, hd, x2', L]
  have c := covK i hi j hj
  rw [nd, Bool.false_or, List.any_eq_true] at c
  obtain ⟨⟨n, k', c⟩, hm, h⟩ := c
  simp only [Bool.and_eq_true, decide_eq_true_eq, okK] at h
  obtain ⟨⟨⟨rfl, n28⟩, A0, B0, c1, c2, c3, c4⟩, hg⟩ := h
  obtain ⟨X, hX⟩ := LK_ok _ hm
  simp only at hX
  have A0' : (0 : ℝ) < c.A := by exact_mod_cast A0
  have B0' : (0 : ℝ) < c.B := by exact_mod_cast B0
  have c1' : (c.a₀ : ℝ) ≤ c.A * loK i := by exact_mod_cast c1
  have c3' : (c.b₀ : ℝ) ≤ c.B * blK j := by exact_mod_cast c3
  have hT := tabK (n := 8 * i + j) n28
  have q := cell_val fma (kt := 3) (ku := 3) (by norm_num) (by norm_num) (by decide) hX (B := 2) (by norm_num) (by norm_num) hT.1 hT.2.1 hg hr ft
    (ht.trans (by norm_num)) fu (hu.trans (by norm_num)) (a := a) (b := h) (c1'.trans (mul_le_mul_of_nonneg_left L A0'.le)) (by
      rcases c2 with c2 | ⟨c2, c5⟩
      · have c2' := cle c2; push_cast at c2'
        exact (mul_le_mul_of_nonneg_left H A0'.le).trans c2'
      · have c2' : (6 * c.A : ℝ) ≤ 11 * (c.a₀ + c.a₁) := by exact_mod_cast c2
        have c5' := cle c5; push_cast at c5'
        rw [mul_comm, ← le_div_iff₀ A0']
        rcases hd with hd | hd
        · exact hd.trans (by rw [le_div_iff₀ A0']; linarith only [c2'])
        · by_contra z
          rw [not_le] at z
          have e0 : (0 : ℝ) ≤ (c.a₀ + c.a₁) / c.A := div_nonneg (by linarith only [c2', A0']) A0'.le
          have m := mul_le_mul sq (by linarith only [z] : 3 + (c.a₀ + c.a₁) / c.A ≤ 3 + a) (by linarith only [e0]) (sq_nonneg h)
          linarith only [m, hd, c5', z])
    (c3'.trans (mul_le_mul_of_nonneg_left B B0'.le)) (by
      rcases c4 with c4 | ⟨c4, c5, c6⟩
      · have c4' := cle c4; rw [ep] at c4'; push_cast at c4'
        exact (mul_le_mul_of_nonneg_left B2 B0'.le).trans c4'
      · have c4' : (0 : ℝ) ≤ c.b₀ + c.b₁ := by exact_mod_cast c4
        have c5' := clt c5; push_cast at c5'
        have c6' := cle c6; push_cast at c6'
        rw [mul_comm, ← le_div_iff₀ B0']
        rcases hd with hd | hd
        · linarith only [hd, c5', L]
        · by_contra z
          rw [not_le] at z
          have s2 := pow_lt_pow_left₀ z (div_nonneg c4' B0'.le) two_ne_zero
          have m := mul_lt_mul_of_pos_right s2 (by linarith only [L0] : (0 : ℝ) < 3 + loK i)
          have m2 := mul_le_mul_of_nonneg_left (by linarith only [L] : (3 + loK i : ℝ) ≤ 3 + a) (sq_nonneg h)
          linarith only [m, m2, hd, c6', L])
    (by push_cast; exact et.trans (by norm_num)) (by push_cast; rw [zero_mul, add_zero]; exact eu.trans (by norm_num))
    (by push_cast; exact abs_le.2 ⟨by linarith only [t1, t4], by linarith only [t2, t3]⟩)
    (by push_cast; exact abs_le.2 ⟨by linarith only [u1, u4], by linarith only [u2, u3]⟩)
  obtain ⟨f, e⟩ := cwF_ok fma (kt := 3) (ku := 3) (by norm_num) (by norm_num) (by decide) hT.1 (by norm_num) (by norm_num) hr ft (ht.trans (by norm_num)) fu
    (hu.trans (by norm_num))
  have lw := low_ok (hT.2.2 rfl) (ht.trans (by norm_num)) (hu.trans (by norm_num))
  have k := cell_rel (by push_cast at e; linarith only [(abs_le.1 e).1, lw]) q.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Int.cast_pow, Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat] at k
  have k2 := k.2.trans (mul_le_mul_of_nonneg_right (by norm_num : (1 / 10 ^ 9 + 5 * (2 / 2 ^ 40) : ℝ) ≤ 101 / 10 ^ 11) (by linarith only [k.1]))
  have up := (le_abs_self _).trans <| ab_ok hT.1 (ht.trans (by norm_num)) (hu.trans (by norm_num))
  exact ⟨f, k.1, by push_cast at e; linarith only [(abs_le.1 k2).1, (abs_le.1 e).2, up, k.1], k2⟩

end Mathri.Special.BesselV.F32
