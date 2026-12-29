/-
A lower bound of `|ζ(s)|` on `[-1, 1)`: `ζ(s) ≤ -1/16`, from a check of `(s-1)·ζ(s)` against a quadratic.
-/
module

public import Mathri.Special.RiemannZeta.Check

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.Poly

/-- `(s-1)·ζ(s)` is within `1/100` of `1/2 + 21/50·s + 21/250·s²`. -/
def lowOK16 (E : EmData) (Z : Sz) (r B : ℕ) : Bool :=
  szOK E 16 Z 0 r && iforce (emF E Z.K Z.N Z.k Z.m Z.D 0) fun F =>
    supLe (add F.p [-(2 ^ Z.K / 2), -(21 * 2 ^ Z.K / 50), -(21 * 2 ^ Z.K / 250)]) B &&
    decide (100 * (B + (2 * F.e + r) + 3) ≤ 2 ^ Z.K)

theorem lowOK16_spec {E : EmData} (hE : E.Ok 16) {Z : Sz} {r B : ℕ} (h : lowOK16 E Z r B = true) {s : ℝ}
    (h1 : -1 ≤ s) (h2 : s < 1) : zetaR s ≤ -1 / 16 := by
  simp only [lowOK16, iforce_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h3, h4, h5⟩ := h
  obtain ⟨hF, hR⟩ := szOK_spec hE h3
  have hx : |s| ≤ 1 := abs_le.2 ⟨h1, h2.le⟩
  have r1 := (hR s hx (by push_cast; intro h; linarith only [h, h2]) 1 hx (Or.inl le_rfl)).1
  have g4 := hF.iok s hx
  have s3 := supLe_spec h4 hx
  dsimp only at g4
  generalize emF E Z.K Z.N Z.k Z.m Z.D 0 = F at *
  rw [ev_add] at s3
  simp only [ev, mul_zero, add_zero] at s3
  -- the coefficients of the quadratic, rounded down
  have fl : ∀ (a : ℤ) (n : ℕ), 0 < n → |((a / n : ℤ) : ℝ) - a / n| ≤ 1 := by
    intro a n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have a1 := Int.mul_ediv_add_emod a n
    have a2 := Int.emod_nonneg a (by omega : (n : ℤ) ≠ 0)
    have a3 := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < n)
    have b1 : (n : ℝ) * (a / n : ℤ) + (a % n : ℤ) = a := by exact_mod_cast a1
    have b2 : (0 : ℝ) ≤ (a % n : ℤ) := by exact_mod_cast a2
    have b3 : ((a % n : ℤ) : ℝ) < n := by exact_mod_cast a3
    rw [show ((a / n : ℤ) : ℝ) - a / n = -((a % n : ℤ) / n) by rw [← b1]; field_simp; ring, abs_neg, abs_of_nonneg (by positivity),
      div_le_one hn']
    exact b3.le
  have c0 := fl (2 ^ Z.K) 2 (by norm_num)
  have c1 := fl (21 * 2 ^ Z.K) 50 (by norm_num)
  have c2 := fl (21 * 2 ^ Z.K) 250 (by norm_num)
  push_cast at s3 r1 g4 c0 c1 c2
  rw [zero_add] at r1
  have h5' : (100 : ℝ) * (B + (2 * F.e + r) + 3) ≤ 2 ^ Z.K := by exact_mod_cast h5
  have hK : (0 : ℝ) < 2 ^ Z.K := by positivity
  generalize ((2 ^ Z.K / 2 : ℤ) : ℝ) = q0 at *
  generalize ((21 * 2 ^ Z.K / 50 : ℤ) : ℝ) = q1 at *
  generalize ((21 * 2 ^ Z.K / 250 : ℤ) : ℝ) = q2 at *
  have d1 : |s * (q1 - 21 * 2 ^ Z.K / 50)| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans c1
  have d2 : |s * (s * (q2 - 21 * 2 ^ Z.K / 250))| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hx).trans ((mul_le_of_le_one_left (abs_nonneg _) hx).trans c2)
  have k0 : (1 - s) * (1 / 16) ≤ 1 / 2 + 21 / 50 * s + 21 / 250 * (s * s) - 1 / 100 := by
    nlinarith only [h1, h2, mul_nonneg (by linarith only [h1] : 0 ≤ s + 1) (by linarith only [h1] : 0 ≤ s + 1)]
  have k1 := mul_le_mul_of_nonneg_left k0 hK.le
  have k2 : 2 ^ Z.K * ((1 - s) * (1 / 16)) ≤ 2 ^ Z.K * ((s - 1) * zetaR s) := by
    rw [zero_sub, show (-1 : ℝ) + s = s - 1 by ring] at r1
    linarith only [(abs_le.1 s3).1, (abs_le.1 r1).1, (abs_le.1 g4).1, h5', k1, (abs_le.1 c0).1, (abs_le.1 d1).1,
      (abs_le.1 d2).1]
  have k3 := le_of_mul_le_mul_left k2 hK
  have h6 : 0 < 1 - s := by linarith only [h2]
  have : (1 - s) * (1 / 16) ≤ (1 - s) * -zetaR s := by linarith only [k3]
  have := le_of_mul_le_mul_left this h6
  linarith only [this]

end Mathri.Special.RiemannZeta.F64
