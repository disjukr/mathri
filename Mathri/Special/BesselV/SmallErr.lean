/-
The error of an approximation of `K_v` on `(0, 2]` that starts at `x = 2`. If `k' = d/x` and `d' = (x² + v²)/x·k + x·(x/2)^(-v)·r` with
`|r| ≤ ε`, then `|k/K_v - 1|` at `x` is at most its value at 2, plus `|P(2)|·I_v(2)/K_v(2)` for `P = d·K_v - k·x·K_v'`, plus `ε/K_v(2)`
(`small_err`). No constant of growth: `(x/2)^(-v)` solves the equation with `r = -1` (`Y_has`, `Z_has`).
-/
module

public import Mathri.Special.BesselV.Wron
import Mathri.Special.BesselV.Lim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Set

/-- A bound of the derivative bounds the difference. -/
theorem dist_le {f f' g g' : ℝ → ℝ} {b x : ℝ} (hf : ∀ y, 0 < y → y ≤ b → HasDerivAt f (f' y) y) (hg : ∀ y, 0 < y → y ≤ b → HasDerivAt g (g' y) y)
    (h : ∀ y, 0 < y → y ≤ b → |f' y| ≤ g' y) (hx : 0 < x) (hb : x ≤ b) : |f x - f b| ≤ g b - g x := by
  have m : ∀ {F F' : ℝ → ℝ}, (∀ y, 0 < y → y ≤ b → HasDerivAt F (F' y) y) → (∀ y, 0 < y → y ≤ b → 0 ≤ F' y) → F x ≤ F b := fun {F F'} hF h0 => by
    have p : ∀ y ∈ Icc x b, 0 < y ∧ y ≤ b := fun y hy => ⟨hx.trans_le hy.1, hy.2⟩
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x b) (fun y hy => (hF y (p y hy).1 (p y hy).2).continuousAt.continuousWithinAt)
      (fun y hy => (hF y (p y (interior_subset hy)).1 (p y (interior_subset hy)).2).hasDerivWithinAt)
      (fun y hy => h0 y (p y (interior_subset hy)).1 (p y (interior_subset hy)).2) (left_mem_Icc.2 hb) (right_mem_Icc.2 hb) hb
  have a := m (fun y h0 h1 => (hg y h0 h1).sub (hf y h0 h1)) fun y h0 h1 => by linarith only [(abs_le.1 (h y h0 h1)).2]
  have c := m (fun y h0 h1 => (hg y h0 h1).add (hf y h0 h1)) fun y h0 h1 => by linarith only [(abs_le.1 (h y h0 h1)).1]
  simp only [Pi.sub_apply, Pi.add_apply] at a c
  exact abs_le.2 ⟨by linarith only [a], by linarith only [c]⟩

variable {v x : ℝ}

private noncomputable def Z (v x : ℝ) : ℝ := -((x / 2) ^ (-v) * (v * kV v x + kD v x))

private theorem pw_has (v : ℝ) (hx : 0 < x) : HasDerivAt (fun x : ℝ => (x / 2) ^ (-v)) (-v / x * (x / 2) ^ (-v)) x := by
  refine (((hasDerivAt_id x).div_const 2).rpow_const (p := -v) (.inl (half_pos hx).ne')).congr_deriv ?_
  simp only [id]
  rw [Real.rpow_sub_one (half_pos hx).ne']; field_simp

private theorem Z_has (v : ℝ) (hx : 0 < x) : HasDerivAt (Z v) (-(x * (x / 2) ^ (-v) * kV v x)) x := by
  refine ((pw_has v hx).mul (((kV_hasD v hx).const_mul v).add (kD_has v hx))).neg.congr_deriv ?_
  simp only [Pi.add_apply]; field_simp; ring

private theorem Z_pos (v : ℝ) (hx : 0 < x) : 0 < Z v x := by
  have h := kV_rec (v - 1) hx
  rw [show v - 1 + 2 = v + 1 by ring, show v - 1 + 1 = v by ring] at h
  have e : v * kV v x + kD v x = -(x * kV (v - 1) x) := by rw [kD, h]; field_simp; ring
  rw [Z, e, mul_neg, neg_neg]
  exact mul_pos (Real.rpow_pos_of_pos (half_pos hx) _) (mul_pos hx (kV_pos _ hx))

private theorem Y_has (v : ℝ) (hx : 0 < x) : HasDerivAt (fun x => (x / 2) ^ (-v) / kV v x) (Z v x / (x * kV v x ^ 2)) x := by
  have h := (kV_pos v hx).ne'
  refine ((pw_has v hx).div (kV_hasD v hx) h).congr_deriv ?_
  rw [Z]; field_simp; ring

/-- **The error from `x = 2` down.** -/
theorem small_err {k d r : ℝ → ℝ} {ε : ℝ} (hv : 0 ≤ v) (hk : ∀ x, 0 < x → x ≤ 2 → HasDerivAt k (d x / x) x)
    (hd : ∀ x, 0 < x → x ≤ 2 → HasDerivAt d ((x ^ 2 + v ^ 2) / x * k x + x * ((x / 2) ^ (-v) * r x)) x)
    (hr : ∀ x, 0 < x → x ≤ 2 → |r x| ≤ ε) (hx : 0 < x) (h2 : x ≤ 2) :
    |k x / kV v x - 1| ≤ |k 2 / kV v 2 - 1| + |d 2 * kV v 2 - k 2 * kD v 2| * (iV v 2 / kV v 2) + ε / kV v 2 := by
  set A := |d 2 * kV v 2 - k 2 * kD v 2| with hA
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (hr 2 two_pos le_rfl)
  have b1 : ∀ y, 0 < y → y ≤ 2 → |d y * kV v y - k y * kD v y| ≤ A + ε * Z v y := fun y h0 h1 => by
    have := dist_le (f := fun x => d x * kV v x - k x * kD v x) (g := fun x => -(ε * Z v x))
      (fun y h0 h1 => ((hd y h0 h1).mul (kV_hasD v h0)).sub ((hk y h0 h1).mul (kD_has v h0)))
      (fun y h0 h1 => ((Z_has v h0).const_mul ε).neg) (fun y h0 h1 => by
        have k0 := kV_pos v h0
        have t0 := Real.rpow_pos_of_pos (half_pos h0) (-v)
        have e : ((y ^ 2 + v ^ 2) / y * k y + y * ((y / 2) ^ (-v) * r y)) * kV v y + d y * (kD v y / y) -
          (d y / y * kD v y + k y * ((y ^ 2 + v ^ 2) / y * kV v y)) = y * (y / 2) ^ (-v) * kV v y * r y := by ring
        rw [e, abs_mul, abs_of_pos (by positivity)]
        have := mul_le_mul_of_nonneg_left (hr y h0 h1) (by positivity : 0 ≤ y * (y / 2) ^ (-v) * kV v y)
        linarith only [this]) h0 h1
    have a := abs_sub_abs_le_abs_sub (d y * kV v y - k y * kD v y) (d 2 * kV v 2 - k 2 * kD v 2)
    have z := mul_nonneg ε0 (Z_pos v (two_pos (α := ℝ))).le
    linarith only [this, a, z, hA]
  have b2 := dist_le (f := fun x => k x / kV v x) (g := fun x => A * (iV v x / kV v x) + ε * ((x / 2) ^ (-v) / kV v x))
    (fun y h0 h1 => (hk y h0 h1).div (kV_hasD v h0) (kV_pos v h0).ne')
    (fun y h0 h1 => ((ratio_has v h0).const_mul A).add ((Y_has v h0).const_mul ε)) (fun y h0 h1 => by
      have k0 := kV_pos v h0
      have e : (d y / y * kV v y - k y * (kD v y / y)) / kV v y ^ 2 = (d y * kV v y - k y * kD v y) / (y * kV v y ^ 2) := by field_simp
      rw [e, abs_div, abs_of_pos (by positivity : 0 < y * kV v y ^ 2)]
      refine (div_le_div_of_nonneg_right (b1 y h0 h1) (by positivity)).trans (le_of_eq ?_)
      field_simp) hx h2
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.one_rpow] at b2
  have t0 := mul_nonneg ε0 (div_pos (Real.rpow_pos_of_pos (half_pos hx) (-v)) (kV_pos v hx)).le
  have a := abs_add_le (k x / kV v x - k 2 / kV v 2) (k 2 / kV v 2 - 1)
  rw [show k x / kV v x - k 2 / kV v 2 + (k 2 / kV v 2 - 1) = k x / kV v x - 1 by ring] at a
  rw [mul_one_div] at b2
  have t1 := mul_nonneg (abs_nonneg (d 2 * kV v 2 - k 2 * kD v 2)) (div_pos (iV_pos (by linarith only [hv] : -1 < v) hx) (kV_pos v hx)).le
  linarith only [a, b2, t0, t1, hA]

end Mathri.Special.BesselV
