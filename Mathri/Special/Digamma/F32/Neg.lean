/-
**The binary32 numbers stay off the zeros of `ψ`** (`neg_low`): `|ψ(x)| ≥ 2^-28` for every negative binary32 `x` that is not
an integer, by the generated checks of `Mathri.Special.Digamma.F32.Low`. The smallest value is about `2^-27.16`, at
`x = -0x1.0b2f02p+6`.
-/
module

public import Mathri.Special.Digamma.F32.Cert.Pole0
public import Mathri.Special.Digamma.F32.Cert.Pole1
public import Mathri.Special.Digamma.F32.Cert.Pole2
public import Mathri.Special.Digamma.F32.Cert.Pole3
public import Mathri.Special.Digamma.F32.Cert.Pole4
public import Mathri.Special.Digamma.F32.Cert.Pole5
public import Mathri.Special.Digamma.F32.Cert.Pole6
public import Mathri.Special.Digamma.F32.Cert.Pole7
public import Mathri.Special.Digamma.F32.Cert.Frac9
public import Mathri.Special.Digamma.F32.Cert.Frac10
public import Mathri.Special.Digamma.F32.Cert.Frac
public import Mathri.F32.EFT
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Special.Digamma.F32

open Mathri.F32 FloatLib.Floats

/-- The checks for the intervals between the poles up to `512`. -/
theorem poles_ok {n : ℕ} (h : n < 512) : ∃ c : ℕ × ℤ × ℤ, poleOK n c = true := by
  have hi : n % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hd := Nat.div_add_mod n 64
  have hq : n / 64 < 8 := by omega
  generalize n % 64 = i at *
  generalize n / 64 = q at *
  subst hd
  match q, hq with
  | 0, _ => exact ⟨_, Cert.Pole0.ok i hi⟩
  | 1, _ => exact ⟨_, Cert.Pole1.ok i hi⟩
  | 2, _ => exact ⟨_, Cert.Pole2.ok i hi⟩
  | 3, _ => exact ⟨_, Cert.Pole3.ok i hi⟩
  | 4, _ => exact ⟨_, Cert.Pole4.ok i hi⟩
  | 5, _ => exact ⟨_, Cert.Pole5.ok i hi⟩
  | 6, _ => exact ⟨_, Cert.Pole6.ok i hi⟩
  | 7, _ => exact ⟨_, Cert.Pole7.ok i hi⟩
  | _ + 8, h => exact absurd h (by omega)

/-- The checks for the binades from `512` on. -/
theorem binades_ok {e : ℕ} (h1 : 9 ≤ e) (h2 : e < 23) : ∃ j1 j2 z1 z2 L, binadeOK e j1 j2 z1 z2 L = true := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 9 + k := ⟨e - 9, by omega⟩
  have hk : k < 14 := by omega
  match k, hk with
  | 0, _ => exact ⟨_, _, _, _, _, Cert.Frac9.ok9⟩
  | 1, _ => exact ⟨_, _, _, _, _, Cert.Frac10.ok10⟩
  | 2, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok11⟩
  | 3, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok12⟩
  | 4, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok13⟩
  | 5, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok14⟩
  | 6, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok15⟩
  | 7, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok16⟩
  | 8, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok17⟩
  | 9, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok18⟩
  | 10, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok19⟩
  | 11, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok20⟩
  | 12, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok21⟩
  | 13, _ => exact ⟨_, _, _, _, _, Cert.Frac.ok22⟩
  | _ + 14, h => exact absurd h (by omega)

/-- A grid point from `2^e` on, `e ≤ 23`, as a fraction. -/
private theorem grid_nat {a : ℝ} (hg : OnGrid a) (e : ℤ) (t : ℕ) (ht : (t : ℤ) = 23 - e) (h : (2 : ℝ) ^ e ≤ a) :
    ∃ k : ℕ, a = (k : ℝ) / 2 ^ t := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h
  obtain ⟨m, hm⟩ := exists_int_of_le hg e (by rw [abs_of_pos a0]; exact h)
  rw [show e - 23 = -(t : ℤ) by omega, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hm
  have m0 : 0 ≤ m := by
    by_contra hc
    have : (m : ℝ) < 0 := by exact_mod_cast not_le.1 hc
    have := div_neg_of_neg_of_pos this (by positivity : (0 : ℝ) < 2 ^ t)
    linarith only [this, hm, a0]
  exact ⟨m.toNat, by rw [hm, ← Int.cast_natCast, Int.toNat_of_nonneg m0]⟩

/-- **Off the zeros.** -/
theorem neg_low {x : Binary32} (fx : Fin32 x) (h0 : val x < 0) (hn : ∀ n : ℤ, val x ≠ n) :
    1 / 2 ^ 28 ≤ |psi (val x)| := by
  obtain ⟨a, ha⟩ : ∃ a, val x = -a := ⟨-val x, (neg_neg _).symm⟩
  have a0 : 0 < a := by linarith only [ha, h0]
  have hg : OnGrid a := by have := onGrid_neg (onGrid_val fx); rwa [ha, neg_neg] at this
  have hn' : ∀ n : ℤ, a ≠ n := fun n h => hn (-n) (by push_cast; rw [ha, h])
  rw [ha]
  obtain ⟨n, n1, n2⟩ : ∃ n : ℕ, (n : ℝ) ≤ a ∧ a < n + 1 := ⟨⌊a⌋₊, Nat.floor_le a0.le, Nat.lt_floor_add_one a⟩
  have n1' : (n : ℝ) < a := lt_of_le_of_ne n1 (fun h => hn' n (by rw [← h]; push_cast; rfl))
  rcases Nat.lt_or_ge n 512 with hN | hN
  · obtain ⟨c, hc⟩ := poles_ok hN
    simp only [poleOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨b1, b2, b3⟩, u⟩, d⟩ := hc
    refine pole_low u d b1 b2 n1' n2 ?_
    have hT : (0 : ℝ) < 2 ^ grid n := by positivity
    have fin : (∃ k : ℕ, a = (k : ℝ) / 2 ^ grid n) → a ≤ (c.1 : ℝ) / 2 ^ grid n ∨ ((c.1 + 1 : ℕ) : ℝ) / 2 ^ grid n ≤ a := by
      rintro ⟨k, hk⟩
      rcases Nat.lt_or_ge c.1 k with h | h
      · right; rw [hk]; exact div_le_div_of_nonneg_right (Nat.cast_le.2 h) hT.le
      · left; rw [hk]; exact div_le_div_of_nonneg_right (Nat.cast_le.2 h) hT.le
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rcases le_or_gt (1 / 2) a with h2 | h2
      · exact fin (grid_nat hg (-1) 24 (by norm_num) (by norm_num at h2 ⊢; exact h2))
      · left
        have : ((2 ^ 23 : ℕ) : ℝ) ≤ c.1 := Nat.cast_le.2 (b3 rfl)
        change a ≤ (c.1 : ℝ) / 2 ^ 24
        rw [le_div_iff₀ (by positivity)]
        push_cast at this
        linarith only [this, h2]
    · have l1 := Nat.log2_self_le h.ne'
      have l2 : Nat.log2 n < 9 := (Nat.log2_lt h.ne').2 hN
      refine fin (grid_nat hg (Nat.log2 n : ℤ) (grid n) ?_ ?_)
      · unfold grid; rw [ite_eq_right h.ne']; omega
      · rw [zpow_natCast]; exact le_trans (by exact_mod_cast l1) n1
  · have hp : n ≠ 0 := by omega
    have l1 := Nat.log2_self_le hp
    have l3 := Nat.lt_log2_self (n := n)
    have l2 : 9 ≤ Nat.log2 n := (Nat.le_log2 hp).2 hN
    set e := Nat.log2 n with he
    have a1 : (2 : ℝ) ^ (e : ℤ) ≤ a := by rw [zpow_natCast]; exact le_trans (by exact_mod_cast l1) n1
    have l4 : e < 23 := by
      by_contra hc
      obtain ⟨k, hk⟩ := grid_nat hg 23 0 (by norm_num) (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) a1)
      exact hn' k (by rw [hk]; push_cast; simp)
    obtain ⟨k, hk⟩ := grid_nat hg (e : ℤ) (23 - e) (by omega) a1
    have hT : 0 < 2 ^ (23 - e) := Nat.pow_pos (by norm_num)
    have hT' : (0 : ℝ) < 2 ^ (23 - e) := by positivity
    have ek : (k : ℝ) / 2 ^ (23 - e) = ((k / 2 ^ (23 - e) : ℕ) : ℝ) + ((k % 2 ^ (23 - e) : ℕ) : ℝ) / 2 ^ (23 - e) := by
      have : (k : ℝ) = ((2 ^ (23 - e) * (k / 2 ^ (23 - e)) + k % 2 ^ (23 - e) : ℕ) : ℝ) := by rw [Nat.div_add_mod]
      rw [div_eq_iff hT'.ne', add_mul, div_mul_cancel₀ _ hT'.ne']
      push_cast at this ⊢; linarith only [this]
    have hq : k / 2 ^ (23 - e) = n := by
      apply Nat.div_eq_of_lt_le
      · have : ((n * 2 ^ (23 - e) : ℕ) : ℝ) ≤ k := by push_cast; rw [← le_div_iff₀ hT', ← hk]; exact n1
        exact_mod_cast this
      · have : ((k : ℕ) : ℝ) < (((n + 1) * 2 ^ (23 - e) : ℕ) : ℝ) := by push_cast; rw [← div_lt_iff₀ hT', ← hk]; exact n2
        exact_mod_cast this
    rw [hq, ← hk] at ek
    have hj : 0 < k % 2 ^ (23 - e) := by
      rcases Nat.eq_zero_or_pos (k % 2 ^ (23 - e)) with h | h
      · rw [h] at ek; exact absurd (by rw [ek]; push_cast; simp) (hn' n)
      · exact h
    obtain ⟨j1, j2, z1, z2, L, hL⟩ := binades_ok l2 l4
    rw [ek]
    exact binade_low hL l1 l3 hj (Nat.mod_lt _ hT)

end Mathri.Special.Digamma.F32
