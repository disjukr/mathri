/-
A rational of the table at an argument from an interval (`rat_at`), for paths T and U.
-/
module

public import Mathri.Special.GammaIncInv.F32.RatErr
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data Mathri.Special.GammaInc
open Mathri.Erf (dq)

/-- `S·C + D` for an `S` near `s`. -/
theorem aff_near {S C D : Binary64} {s c x : ℝ} {B e : ℕ} (fS : Fin64 S) (fC : Fin64 C) (eC : val C = c) (fD : Fin64 D)
    (hS : |val S - s| * |c| ≤ e / 2 ^ 52) (h : |s * c| ≤ B) (hB : B ≤ 2 ^ 8) (he : e ≤ 2 ^ 8) (hs : s * c + val D = x) (h1 : |x| ≤ 1) :
    Ab (B + e + 1) (S * C + D) x 1 := by
  have hB' : (B : ℝ) ≤ 2 ^ 8 := by exact_mod_cast hB
  have he' : (e : ℝ) ≤ 2 ^ 8 := by exact_mod_cast he
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k : |val S * val C - s * c| ≤ e / 2 ^ 52 := by rw [eC, ← sub_mul, abs_mul]; exact hS
  obtain ⟨k1, k2⟩ := abs_le.1 k
  have k3 : |val S * val C| ≤ B + 1 / 2 ^ 44 := by
    obtain ⟨u1, u2⟩ := abs_le.1 h
    rw [abs_le]; constructor <;> linarith only [k1, k2, u1, u2, he']
  obtain ⟨f1, e1⟩ := mul_r fS fC (by linarith only [k3, hB', big])
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨a3, a4⟩ := abs_le.1 h1
  have e2 : |val (S * C) + val D| ≤ 1 + 1 / 2 ^ 40 := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, hs, k1, k2, k3, hB', he', sm]
  obtain ⟨f2, e3⟩ := add_r f1 fD (by linarith only [e2, big])
  obtain ⟨a5, a6⟩ := abs_le.1 e3
  refine ⟨f2, h1, ?_⟩
  push_cast
  rw [abs_le]; constructor <;> linarith only [a1, a2, a5, a6, hs, k1, k2, k3, sm, b0, e0, e2]

/-- `(c·s + d)/2^h` is within `[-1, 1]` and `c·s/2^h` within `[-B, B]` for `s` from `lo` to `hi`. -/
def aOK (c d : ℤ) (h B : ℕ) (lo hi : ℚ) : Bool :=
  decide (0 ≤ c) && decide (-2 ^ h ≤ c * lo + d) && decide (c * hi + d ≤ 2 ^ h) && decide (-(B * 2 ^ h) ≤ c * lo) && decide (c * hi ≤ B * 2 ^ h)

theorem aOK_spec {c d : ℤ} {h B : ℕ} {lo hi : ℚ} (H : aOK c d h B lo hi = true) {s : ℝ} (h0 : lo ≤ s) (h1 : s ≤ hi) :
    |((c * s + d) / 2 ^ h : ℝ)| ≤ 1 ∧ |s * (c / 2 ^ h)| ≤ B := by
  simp only [aOK, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := H
  have P : (0 : ℝ) < 2 ^ h := by positivity
  have e1' : (0 : ℝ) ≤ c := by exact_mod_cast e1
  have e2' := (Rat.cast_le (K := ℝ)).2 e2
  have e3' := (Rat.cast_le (K := ℝ)).2 e3
  have e4' := (Rat.cast_le (K := ℝ)).2 e4
  have e5' := (Rat.cast_le (K := ℝ)).2 e5
  push_cast at e2' e3' e4' e5'
  have k0 := mul_le_mul_of_nonneg_left h0 e1'
  have k1 := mul_le_mul_of_nonneg_left h1 e1'
  constructor
  · rw [abs_div, abs_of_pos P, div_le_one P, abs_le]; constructor <;> linarith only [k0, k1, e2', e3']
  · rw [← mul_div_assoc, abs_div, abs_of_pos P, div_le_iff₀ P, abs_le]; constructor <;> linarith only [k0, k1, e4', e5']

/-- **`N/D` in the program** for `S` near `s` and `W` within `2^-52` relatively of `i`. -/
theorem rat_at {F : RatP} {r : BitVec 32} {c : Cut} (h : rowOK F r = true) (hb : rowB F = true) (hq : F.sq 20000 c = true) {B Bv e n : ℕ}
    {lo hi lo' hi' : ℚ} (hx : aOK F.C0 F.C1 F.h B lo hi = true) (hv : aOK F.E0 F.E1 F.h Bv lo' hi' = true) (hB : B ≤ 100) (hBv : Bv ≤ 100)
    (he : e ≤ 100) (hn : estC 3 (estC 3 0 (2 * Bv + 1)) (B + e + 1) = n) (h3 : n ≤ 200) {S W : Binary64} {s i : ℝ} (fS : Fin64 S) (fW : Fin64 W)
    (hS : |val S - s| * |(F.C0 / 2 ^ F.h : ℝ)| ≤ e / 2 ^ 52) (hW : |val W - i| ≤ 1 / 2 ^ 52 * |i|) (s0 : lo ≤ s) (s1 : s ≤ hi) (i0 : lo' ≤ i)
    (i1 : i ≤ hi') : 0 < F.den (F.argx s) (F.argv i) ∧
      Fin64 (ratF S W r) ∧ |val (ratF S W r) - F.num (F.argx s) (F.argv i) / F.den (F.argx s) (F.argv i)| ≤
        (n * 40000 + 1) / 2 ^ 52 * (F.num (F.argx s) (F.argv i) / F.den (F.argx s) (F.argv i)) ∧
      1 / 2 ^ 25 ≤ F.num (F.argx s) (F.argv i) / F.den (F.argx s) (F.argv i) ∧ F.num (F.argx s) (F.argv i) / F.den (F.argx s) (F.argv i) ≤ 2 ^ 25 := by
  obtain ⟨⟨f0, v0⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, f3, v3⟩ := row_scal h
  obtain ⟨x1, x2⟩ := aOK_spec hx s0 s1
  obtain ⟨y1, y2⟩ := aOK_spec hv i0 i1
  have hX : Ab (B + e + 1) (S * tbF r 0 + tbF r 1) (F.argx s) 1 := aff_near fS f0 v0 f1 hS x2 (by omega) (by omega) (by rw [v1, RatP.argx]; ring) x1
  have hV : Ab (2 * Bv + 1) (W * tbF r 2 + tbF r 3) (F.argv i) 1 := by
    have := aff_near (B := Bv) (e := Bv) (x := F.argv i) fW f2 v2 f3 (by
      have k := mul_le_mul_of_nonneg_right hW (abs_nonneg (F.E0 / 2 ^ F.h : ℝ))
      have y2' := y2
      rw [abs_mul] at y2'
      rw [mul_assoc] at k
      have k2 := mul_le_mul_of_nonneg_left y2' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      exact (k.trans k2).trans (le_of_eq (by ring))) y2 (by omega) (by omega) (by rw [v3, RatP.argv]; ring) y1
    rwa [← two_mul] at this
  obtain ⟨⟨n1, n2⟩, d1, d2⟩ := nd_range hb hq x1 y1
  have d0 : 0 < F.den (F.argx s) (F.argv i) := by linarith only [show 1 / 20000 ≤ F.den (F.argx s) (F.argv i) from d1]
  have R := rat_nr h hb hq hX hV (by omega) (by omega) hn h3
  refine ⟨d0, R.1, ?_, ?_, ?_⟩
  · have := R.2.2; push_cast at this; refine this.trans (le_of_eq ?_); ring
  · rw [le_div_iff₀ d0]; linarith only [show 1 / 20000 ≤ F.num (F.argx s) (F.argv i) from n1, show F.den (F.argx s) (F.argv i) ≤ 2 ^ 10 from d2]
  · rw [div_le_iff₀ d0]; linarith only [show F.num (F.argx s) (F.argv i) ≤ 2 ^ 10 from n2, show 1 / 20000 ≤ F.den (F.argx s) (F.argv i) from d1]

end Mathri.Special.GammaIncInv.F32
