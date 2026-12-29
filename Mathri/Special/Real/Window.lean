/-
The residues `(a·k + b) mod M` of consecutive `k`, by a descent as in Euclid's algorithm: `miss f M a b n w` decides in
about `log n` steps that none of them for `k < n` is below `w` (`miss_spec`).

If `(a·k + b) mod M = r < w ≤ a`, then with `t = (a·k + b)/M` the residue of `-M·t + b` modulo `a` is `r` as well: the
question for `(M, a, b, n)` becomes that for `(a, -M mod a, b mod a, (a·(n - 1) + b)/M + 1)`. For `a > M/2` the `k` are
counted from the other end, which replaces `a` by `M - a`. The answer `false` says nothing.
-/
module

public import Mathri.Real.PolyBound
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.Window

open Mathri.Poly

/-- Whether `w ≤ (a·k + b) mod M` for all `k < n`; `f` bounds the number of steps. -/
def miss : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, M, a, b, n, w =>
    forceN (a * (n - 1) + b) fun e =>
      bif Nat.ble (e + 1) M && Nat.ble w b then true
      else bif Nat.ble (M + 1) (2 * a) && Nat.ble a M then
        forceN (M - a) fun a' => forceN (e % M) fun b' => miss f M a' b' n w
      else bif Nat.ble w a && Nat.ble 1 a then
        forceN ((a - M % a) % a) fun a' => forceN (b % a) fun b' => forceN (e / M + 1) fun n' => miss f a a' b' n' w
      else false

private theorem flip_mod {M a b n k : ℕ} (ha : a ≤ M) (hk : k < n) :
    ((M - a) * (n - 1 - k) + (a * (n - 1) + b) % M) % M = (a * k + b) % M := by
  obtain ⟨j, hj⟩ : ∃ j, n - 1 = k + j := ⟨n - 1 - k, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, M = a + c := ⟨M - a, by omega⟩
  rw [hj, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show c * j + (a * (k + j) + b) = a * k + b + (a + c) * j by ring, Nat.add_mul_mod_self_left]

private theorem down_mod {M a b k w : ℕ} (ha : 0 < a) (hw : w ≤ a) (hr : (a * k + b) % M < w) :
    ((a - M % a) % a * ((a * k + b) / M) + b % a) % a = (a * k + b) % M := by
  have hd := Nat.div_add_mod (a * k + b) M
  set t := (a * k + b) / M
  set r := (a * k + b) % M
  have h1 : (a - M % a) % a + M ≡ 0 [MOD a] := by
    have h2 : (a - M % a) % a ≡ a - M % a [MOD a] := Nat.mod_modEq _ _
    have h3 : M ≡ M % a [MOD a] := (Nat.mod_modEq _ _).symm
    refine (h2.add h3).trans ?_
    rw [Nat.sub_add_cancel (Nat.mod_lt _ ha).le]
    exact (Nat.modEq_zero_iff_dvd).2 dvd_rfl
  have h4 : (a - M % a) % a * t + b % a ≡ r [MOD a] := by
    have h5 : (a - M % a) % a * t + b % a + M * t ≡ r + M * t [MOD a] := by
      have e1 : (a - M % a) % a * t + b % a + M * t = ((a - M % a) % a + M) * t + b % a := by ring
      have e2 : r + M * t ≡ b [MOD a] := by
        rw [add_comm, hd]; exact (Nat.modEq_iff_dvd' (by omega)).2 ⟨k, by omega⟩ |>.symm
      rw [e1]
      refine Nat.ModEq.trans ?_ e2.symm
      have := (h1.mul_right t).add (Nat.mod_modEq b a)
      rwa [zero_mul, zero_add] at this
    exact Nat.ModEq.add_right_cancel' _ h5
  exact Nat.ModEq.eq_of_lt_of_lt (by rw [Nat.ModEq, Nat.mod_mod]; exact h4) (Nat.mod_lt _ ha) (hr.trans_le hw)

/-- **The descent.** -/
theorem miss_spec : ∀ {f M a b n w : ℕ}, miss f M a b n w = true → ∀ k < n, w ≤ (a * k + b) % M
  | 0, _, _, _, _, _, h => by simp [miss] at h
  | f + 1, M, a, b, n, w, h => fun k hk => by
    simp only [miss, forceN_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
    have hm : a * k ≤ a * (n - 1) := Nat.mul_le_mul_left a (by omega)
    split_ifs at h with h1 h2 h3
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [← flip_mod h2.2 hk]; exact miss_spec h _ (by omega)
    · by_contra hr
      rw [not_le] at hr
      have := miss_spec h ((a * k + b) / M) (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
      rw [down_mod h3.2 h3.1 hr] at this
      omega

end Mathri.Special.Window
