/-
What the certificates of a row of Airy's functions give (`RowOK`), and the class of an order (`class_at`), near `x = n`.
-/
module

public import Mathri.Special.BesselN.F64.TurnPick
public import Mathri.Special.BesselN.F64.TurnRowData
public import Mathri.Special.BesselN.F64.TurnTabData
public import Mathri.Special.BesselN.F64.FitAirD
public import Mathri.Special.BesselN.TransAiry
import Mathri.Special.BesselN.F64.LomErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Special.BesselN
open TransErr (θn)

/-- Half the width of the row `i`. -/
def hwI (i : ℕ) : ℤ := if i < 33 then 25 else 27

structure RowOK (a : List ℤ) (ρ i : ℕ) (r : Row) : Prop where
  num : r.i = i
  base : r.base TurnRowData.ks TurnTabData.tab = true
  box : ∀ b, ∀ k < 4, r.box TurnRowData.ks b ρ k = true
  f : ∀ v : ℝ, |v| ≤ hwI i / 128 + 1 / 2 ^ 40 → -81 / 16 ≤ (rowP i : ℝ) / 64 + v → |rv 2 (airRow i) v - isp / 2 ^ 90 * aQ 100 a (rowP i / 64 + v)| ≤ (r.f : ℝ) / 2 ^ 128
  d : ∀ v : ℝ, |v| ≤ hwI i / 128 + 1 / 2 ^ 40 → -81 / 16 ≤ (rowP i : ℝ) / 64 + v → |rD i v - isp / 2 ^ 90 * aQ₁ 100 a (rowP i / 64 + v)| ≤ (r.fd : ℝ) / 2 ^ 128

private theorem ev1_ev (b : ℝ) (p : List ℤ) : ev1 b p = Mathri.Poly.ev p b := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [ev1, Mathri.Poly.ev, ih]

theorem rowOK {a : List ℤ} {ρ i : ℕ} {r : Row} {l l' : ℤ} {E E' : List ℤ} (hi : r.i = i) (hb : r.base TurnRowData.ks TurnTabData.tab = true)
    (n0 : r.box TurnRowData.ks false ρ 0 = true) (n1 : r.box TurnRowData.ks false ρ 1 = true) (n2 : r.box TurnRowData.ks false ρ 2 = true)
    (n3 : r.box TurnRowData.ks false ρ 3 = true) (f0 : r.box TurnRowData.ks true ρ 0 = true) (f1 : r.box TurnRowData.ks true ρ 1 = true)
    (f2 : r.box TurnRowData.ks true ρ 2 = true) (f3 : r.box TurnRowData.ks true ρ 3 = true) (A : airOK a i r.p r.f l (hwI i * 8192 + 1) E = true)
    (A' : airDK a i r.p r.fd l' (hwI i * 8192 + 1) E' = true) (hl : (decide (l ≤ -(hwI i * 8192) - 1) || decide (i = 0 ∧ l ≤ -81920)) = true)
    (hl' : (decide (l' ≤ -(hwI i * 8192) - 1) || decide (i = 0 ∧ l' ≤ -81920)) = true) : RowOK a ρ i r := by
  have hp : r.p = rowP i := by rw [← hi]; exact (r.base_ok hb).2.2.2.2.1
  have p20 : (0 : ℝ) < 2 ^ 20 := by positivity
  have lo : ∀ {l : ℤ}, (decide (l ≤ -(hwI i * 8192) - 1) || decide (i = 0 ∧ l ≤ -81920)) = true → ∀ v : ℝ, |v| ≤ hwI i / 128 + 1 / 2 ^ 40 →
      -81 / 16 ≤ (rowP i : ℝ) / 64 + v → (l : ℝ) / 2 ^ 20 ≤ v := fun {l} h v h0 h1 => by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rw [div_le_iff₀ p20]
    rcases h with h | ⟨rfl, h⟩
    · have h : (l : ℝ) ≤ -(hwI i * 8192) - 1 := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right (abs_le.1 h0).1 p20.le
      linarith only [h, this]
    · have h : (l : ℝ) ≤ -81920 := by exact_mod_cast h
      rw [show rowP 0 = -320 from rfl] at h1; push_cast at h1
      linarith only [h, h1]
  have hi' : ∀ v : ℝ, |v| ≤ hwI i / 128 + 1 / 2 ^ 40 → v ≤ ((hwI i * 8192 + 1 : ℤ) : ℝ) / 2 ^ 20 := fun v h0 => by
    rw [le_div_iff₀ p20]; push_cast
    have := mul_le_mul_of_nonneg_right (abs_le.1 h0).2 p20.le
    linarith only [this]
  refine ⟨hi, hb, fun b k hk => ?_, fun v h0 h1 => ?_, fun v h0 h1 => ?_⟩
  · cases b <;> interval_cases k <;> assumption
  · have := airOK_spec A (lo hl v h0 h1) (hi' v h0)
    rwa [hp, ← ev1_ev] at this
  · have := airDK_spec A' (lo hl' v h0 h1) (hi' v h0)
    rwa [hp, ← ev1_ev] at this

private theorem ks_ok : (TurnRowData.ks.all Cls.ok) = true := by decide +kernel

private def cover (h : ℕ) : ℕ → List Cls → Bool
  | l, [] => Nat.ble h l
  | l, k :: L => Nat.ble k.n₀ l && cover h (k.n₁ + 1) L

private theorem cover_ok {h n : ℕ} : ∀ (L : List Cls) (l : ℕ), cover h l L = true → l ≤ n → n < h → ∃ k ∈ L, k.n₀ ≤ n ∧ n ≤ k.n₁
  | [], l, H, h0, h1 => absurd (Nat.le_of_ble_eq_true H) (by omega)
  | k :: L, l, H, h0, h1 => by
    rw [cover, Bool.and_eq_true] at H
    have a := Nat.le_of_ble_eq_true H.1
    by_cases e : n ≤ k.n₁
    · exact ⟨k, List.mem_cons_self, by omega, e⟩
    · obtain ⟨q, m, r⟩ := cover_ok L _ H.2 (by omega) h1
      exact ⟨q, List.mem_cons_of_mem _ m, r⟩

/-- The class of an order. -/
theorem class_at {n : ℕ} (hn : 16 ≤ n) (hn1 : n ≤ 2 ^ 31) {Y : ℝ} (hY : Y ^ 3 * n = 1) : ∃ k ∈ TurnRowData.ks, k.At n Y := by
  obtain ⟨k, m, h0, h1⟩ := cover_ok (h := 2 ^ 31 + 1) (n := n) TurnRowData.ks 16 (by decide +kernel) hn (by omega)
  exact ⟨k, m, Cls.ok_spec (List.all_eq_true.1 ks_ok k m) h0 h1 (by have := TransErr.θn_ge hn; linarith only [this]) hY⟩

end Mathri.Special.BesselN.F64
