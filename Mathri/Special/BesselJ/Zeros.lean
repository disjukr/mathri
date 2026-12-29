/-
How near the numbers `x = j·2^m/2^Q` of an interval come to all the solutions of `x + φ(x) = z_k`, `z_k = (4k + o)·τ/4`,
from blocks of consecutive `k` (`Mathri.Special.BesselJ.Phase`): `ivOK`, `ivOK_spec`.
-/
module

public import Mathri.Special.BesselJ.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselJ

open Mathri.Poly

/-- Blocks of `n` for the `n` of the list, one after the other from `k` on, until `k₁`. -/
def chain (Q D : ℕ) (p : List ℤ) (it A o m H k₁ : ℕ) : List ℕ → ℕ → Bool
  | [], k => Nat.ble k₁ k
  | n :: l, k => blockOK Q D p it A o m H k n && forceN (k + n) fun k => chain Q D p it A o m H k₁ l k

theorem chain_spec {Q D : ℕ} {c : ℤ} {p : List ℤ} (hp : phOK D (c :: p) = true) {it A o m H k₁ : ℕ} {τ : ℝ}
    (hτ : |2 ^ Q * (τ / 4) - A| ≤ 1) {x : ℝ} (hx : 16 ≤ x) {j : ℤ} (hj : 2 ^ Q * x = j * 2 ^ m) :
    ∀ (l : List ℕ) (k₀ : ℕ), chain Q D (c :: p) it A o m H k₁ l k₀ = true → ∀ k : ℕ, k₀ ≤ k → k < k₁ →
      H / 2 ^ Q ≤ |x + ph D (c :: p) x - (4 * k + o) * (τ / 4)|
  | [], k₀, h, k, h1, h2 => by
    have := Nat.le_of_ble_eq_true h; omega
  | n :: l, k₀, h, k, h1, h2 => by
    simp only [chain, forceN_eq, Bool.and_eq_true] at h
    by_cases hk : k < k₀ + n
    · exact block_spec hp h.1 hτ hx hj h1 hk
    · exact chain_spec hp hτ hx hj l _ h.2 k (not_lt.1 hk) h2

/-- The check of `lo ≤ x ≤ hi`, with the blocks `l` from `k₀` to `k₁`. -/
def ivOK (Q D : ℕ) (p : List ℤ) (it A o m H lo hi k₀ k₁ : ℕ) (l : List ℕ) : Bool :=
  decide (16 ≤ lo) && decide (1 ≤ A) && decide (H ≤ 2 ^ Q) &&
  decide (((4 * k₀ + o : ℕ) - 4 : ℤ) * A + (4 * k₀ + o + 4 : ℕ) + 2 * 2 ^ Q ≤ lo * 2 ^ Q) &&
  decide ((hi : ℤ) * 2 ^ Q + 2 * 2 ^ Q + (4 * k₁ + o : ℕ) ≤ (4 * k₁ + o : ℕ) * A) && chain Q D p it A o m H k₁ l k₀

theorem abs_ph_le {D : ℕ} {p : List ℤ} (hp : phOK D p = true) {x : ℝ} (hx : 16 ≤ x) : |ph D p x| ≤ 1 / 16 := by
  have h1 := ph_lip hp hx (le_max_left x (x + 1))
  cases p with
  | nil => simp [phOK] at hp
  | cons c p =>
    simp only [phOK, Bool.and_eq_true, decide_eq_true_eq] at hp
    have h2 := (Rat.cast_le (K := ℝ)).2 hp.2
    have hx0 : 0 < x := by linarith only [hx]
    have y0 : 0 < 1 / x := by positivity
    have y1 : 1 / x ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hx
    have h3 := odd_le y0.le y1 (c :: p)
    have h4 : ((bnd (c :: p)).1 : ℝ) ≤ (bnd (c :: p)).2 := by
      have b := (bnd_nonneg p).1
      have : (bnd (c :: p)).1 ≤ (bnd (c :: p)).2 := by
        simp only [bnd]
        have b2 : (bnd p).1 ≤ (bnd p).2 + 2 * (bnd p).1 := by linarith only [b, (bnd_nonneg p).2]
        linarith only [b2]
      exact_mod_cast this
    have hD : (0 : ℝ) < 2 ^ D := by positivity
    have b0 : (0 : ℝ) ≤ (bnd (c :: p)).1 := by exact_mod_cast (bnd_nonneg (c :: p)).1
    push_cast at h2
    rw [ph, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    refine h3.trans ?_
    have := mul_le_mul (h4.trans h2) y1 y0.le hD.le
    linarith only [this]

theorem ivOK_spec {Q D : ℕ} {c : ℤ} {p : List ℤ} (hp : phOK D (c :: p) = true) {it A o m H lo hi k₀ k₁ : ℕ} {l : List ℕ}
    (h : ivOK Q D (c :: p) it A o m H lo hi k₀ k₁ l = true) {τ : ℝ} (hτ : |2 ^ Q * (τ / 4) - A| ≤ 1) {x : ℝ} (hx : lo ≤ x)
    (hx' : x ≤ hi) {j : ℤ} (hj : 2 ^ Q * x = j * 2 ^ m) (k : ℤ) :
    H / 2 ^ Q ≤ |x + ph D (c :: p) x - (4 * k + o) * (τ / 4)| := by
  simp only [ivOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, hA1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hx16 : 16 ≤ x := le_trans (by exact_mod_cast h1) hx
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hH : (H : ℝ) / 2 ^ Q ≤ 1 := by rw [div_le_one hQ]; exact_mod_cast h2
  obtain ⟨p1, p2⟩ := abs_le.1 (abs_ph_le hp hx16)
  obtain ⟨t1, t2⟩ := abs_le.1 hτ
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hτ0 : 0 ≤ 2 ^ Q * (τ / 4) := by linarith only [t1, hA]
  -- `2^Q·z` near `(4k + o)·A`
  have hz : ∀ n : ℕ, |2 ^ Q * (n * (τ / 4)) - n * A| ≤ n := fun n => by
    rw [show 2 ^ Q * (n * (τ / 4)) - n * A = n * (2 ^ Q * (τ / 4) - A) by ring, abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) hτ
  have hQx := mul_le_mul_of_nonneg_left hx hQ.le
  have hQx' := mul_le_mul_of_nonneg_left hx' hQ.le
  rcases lt_or_ge k k₀ with hk | hk
  · -- below
    refine hH.trans (le_trans ?_ (le_abs_self _))
    have h3' : (((4 * k₀ + o : ℕ) : ℝ) - 4) * A + ((4 * k₀ + o + 4 : ℕ) : ℝ) + 2 * 2 ^ Q ≤ lo * 2 ^ Q := by exact_mod_cast h3
    have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast hk
    have e1 : (4 * (k : ℝ) + o) * (2 ^ Q * (τ / 4)) ≤ (((4 * k₀ + o : ℕ) : ℝ) - 4) * (2 ^ Q * (τ / 4)) := by
      refine mul_le_mul_of_nonneg_right ?_ hτ0; push_cast; linarith only [hk']
    obtain ⟨a1, a2⟩ := abs_le.1 (hz (4 * k₀ + o))
    refine le_of_mul_le_mul_left ?_ hQ
    push_cast at *
    linarith only [e1, a2, h3', t1, hQx, p1, mul_le_mul_of_nonneg_left p1 hQ.le, hk', hQ, t2]
  rcases lt_or_ge k k₁ with hk1 | hk1
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg k₀).trans hk)
    exact_mod_cast chain_spec hp hτ hx16 hj l k₀ h5 n (by exact_mod_cast hk) (by exact_mod_cast hk1)
  · refine hH.trans (le_trans ?_ (neg_le_abs _))
    have h4' : (hi : ℝ) * 2 ^ Q + 2 * 2 ^ Q + ((4 * k₁ + o : ℕ) : ℝ) ≤ ((4 * k₁ + o : ℕ) : ℝ) * A := by exact_mod_cast h4
    have hk' : (k₁ : ℝ) ≤ k := by exact_mod_cast hk1
    obtain ⟨a1, a2⟩ := abs_le.1 (hz (4 * k₁ + o))
    have e1 : ((4 * k₁ + o : ℕ) : ℝ) * (2 ^ Q * (τ / 4)) ≤ (4 * (k : ℝ) + o) * (2 ^ Q * (τ / 4)) := by
      refine mul_le_mul_of_nonneg_right ?_ hτ0; push_cast; linarith only [hk']
    refine le_of_mul_le_mul_left ?_ hQ
    push_cast at *
    linarith only [e1, a1, h4', hQx', mul_le_mul_of_nonneg_left p2 hQ.le, hQ]

end Mathri.Special.BesselJ
