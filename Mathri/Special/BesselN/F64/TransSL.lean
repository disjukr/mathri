/-
Upper bounds of `S` and `|L|` on a cell of `σ` (`slC`), and the oscillating region's `u`, `g` from them (`ug`).
-/
module

public import Mathri.Special.BesselN.F64.TransForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.TransSL

open Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm

/-- The positive coefficients. -/
def pS : List ℤ → ℕ
  | [] => 0
  | c :: p => Nat.add c.toNat (pS p)

theorem pS_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ∀ p : List ℤ, ev1 y p ≤ pS p
  | [] => by simp [ev1, pS]
  | c :: p => by
    have ih := pS_le h0 h1 p
    have a : (c : ℝ) ≤ c.toNat := by exact_mod_cast Int.self_le_toNat c
    have b := mul_le_mul_of_nonneg_left ih h0
    have d := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (pS p)) h1
    rw [ev1, pS, Nat.add_eq, Nat.cast_add]; linarith only [a, b, d]

/-- `S ≤ K/2^100` and `|L| ≤ 4` on the cell. -/
def slC (s₀ s₁ : ℤ) (qS qL : Quo) (K : ℕ) : Bool :=
  geoT 100 18 TransData.kZ ⟨[s₀, s₁], 0⟩ qS qL fun S L => Nat.ble (pS S.p + S.e) K && L.leOK (2 ^ 102)

theorem slC_ok {s₀ s₁ : ℤ} {qS qL : Quo} {K : ℕ} (H : slC s₀ s₁ qS qL K = true) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    TF.S ((s₀ + s₁ * y) / 2 ^ 100) ≤ K / 2 ^ 100 ∧ |TF.L ((s₀ + s₁ * y) / 2 ^ 100)| ≤ 4 := by
  obtain ⟨S, L, h, a, b⟩ := geoT_ok (T := TF) h0 h1 (TIn.pt 100 s₀ s₁ y) H
  rw [Bool.and_eq_true] at h
  refine ⟨?_, (b.le h0 h1 h.2).trans (by norm_num [TF])⟩
  have c := pS_le h0 h1 S.p
  have d : ((pS S.p + S.e : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.le_of_ble_eq_true h.1
  have e := (abs_le.1 a).2
  rw [le_div_iff₀ (by positivity)]
  change (2 : ℝ) ^ 100 * _ - _ ≤ _ at e
  push_cast at d
  linarith only [c, d, e]

/-- `u` and `g` for `S ≤ K`, `σ ≤ s`. -/
theorem ug {S σ k K s i u₀ g₀ : ℝ} (S0 : 0 < S) (σ0 : 0 < σ) (k0 : 0 < k) (i0 : 0 < i) (S1 : S ≤ K) (σ1 : σ ≤ s) (k1 : k ≤ 1000001 / 1000000)
    (hu : K * s * (1000001 / 1000000) * i ≤ u₀) (hg : (K * (1000001 / 1000000)) ^ 3 * i / 2 ≤ g₀) : S * σ * k * i ≤ u₀ ∧ (S * k) ^ 3 * i / 2 ≤ g₀ := by
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul S1 σ1 σ0.le (S0.le.trans S1)) k1 k0.le ?_) i0.le) hu
    exact mul_nonneg (S0.le.trans S1) (σ0.le.trans σ1)
  · refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul S1 k1 k0.le (S0.le.trans S1)) 3) i0.le) (by norm_num)) hg

end Mathri.Special.BesselN.F64.TransSL
