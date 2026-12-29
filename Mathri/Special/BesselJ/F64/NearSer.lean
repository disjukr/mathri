/-
`Y₀` and `Y₁` below 1/2 by their first 8 terms with rational coefficients, `z = x²/4`, `M = gK - log x`:

    -(π/2)·Y₀(x) = M - z·(M + 1) + z²·(M·Σ a0_k·z^k + Σ b0_k·z^k)
    -(π/2)·Y₁(x) = 1/x + x/2·(M + 1/2 + z·(M·Σ a1_k·z^k + Σ b1_k·z^k))

(`y0_ser`, `y1_ser`), and the sizes of `M` and `x·M`.
-/
module

public import Mathri.Special.BesselJ.Real
public import Mathri.Special.BesselK.F64.Ser
import Mathri.Special.BesselK.Anchor
import Mathri.Real.Log2
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Finset Mathri.Real Mathri.Special.BesselI Mathri.Special.BesselK Mathri.Special.BesselJ
open Mathri.Special.BesselK.F64 (sm)

def ja0 (k : ℕ) : ℚ := (-1) ^ k * icQ 0 (k + 2)
def jb0 (k : ℕ) : ℚ := (-1) ^ k * (hQ (k + 2) * icQ 0 (k + 2))
def ja1 (k : ℕ) : ℚ := -((-1) ^ k * icQ 1 (k + 1))
def jb1 (k : ℕ) : ℚ := (-1) ^ k * (icQ 0 (k + 2) / 2 - hQ (k + 2) * icQ 1 (k + 1))

/-- The first `N` terms leave at most twice the next one. -/
private theorem tail {a : ℕ → ℝ} (ha : Small a) {N : ℕ} (h : ∀ k, N ≤ k → |a k| ≤ ic 0 k) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 16) :
    |E a (-z) - ∑ k ∈ range N, a k * (-z) ^ k| ≤ 2 * (ic 0 N * z ^ N) := by
  refine E_tail ha (-z) (N := N) (w := fun k => ic 0 k * z ^ k) (fun k hk => ?_) fun k hk => ?_
  · rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (h k hk) (by positivity)
  · have h7 : 0 ≤ ic 0 k * z ^ k := mul_nonneg (ic_pos 0 k).le (by positivity)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h6 : z / ((k + 1) * (k + 1 + (0 : ℕ))) ≤ 1 / 2 := by
      refine (div_le_self h0 ?_).trans (h1.trans (by norm_num))
      have : (1 : ℝ) ≤ k + 1 := by linarith only [k0]
      push_cast; rw [add_zero]; exact one_le_mul_of_one_le_of_one_le this this
    have := mul_le_mul_of_nonneg_left h6 h7
    rw [ic_succ, pow_succ]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

private theorem num (N : ℕ) {z c : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 16) (h : 2 * (1 / ((N.factorial : ℝ) * N.factorial) * (1 / 16) ^ N) ≤ c) :
    2 * (ic 0 N * z ^ N) ≤ c := by
  refine le_trans ?_ h
  unfold ic
  rw [add_zero]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 N) (by positivity)) (by norm_num)

private theorem ic1_le (k : ℕ) : ic 1 k ≤ ic 0 k := by
  rw [show ic 1 k = ic 0 k / (k + (0 : ℕ) + 1) from ic_up 0 k]
  exact div_le_self (ic_pos 0 k).le (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) k])

section
variable {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 16)
include h0 h1

private theorem e0 : |E (ic 0) (-z) - (1 - z + z ^ 2 * sm ja0 6 z)| ≤ 1 / 2 ^ 61 := by
  have t := (tail (ic_small 0) (N := 8) (fun k _ => by rw [abs_of_pos (ic_pos 0 k)]) h0 h1).trans
    (num 8 h0 h1 (c := 1 / 2 ^ 61) (by norm_num [Nat.factorial]))
  convert t using 3
  simp only [sm, sum_range_succ, sum_range_zero, ja0, icQ, ic, Nat.factorial]; push_cast; ring

private theorem e1 : |E (ic 1) (-z) - (1 - z * -sm ja1 7 z)| ≤ 1 / 2 ^ 61 := by
  have t := (tail (ic_small 1) (N := 8) (fun k _ => by rw [abs_of_pos (ic_pos 1 k)]; exact ic1_le k) h0 h1).trans
    (num 8 h0 h1 (c := 1 / 2 ^ 61) (by norm_num [Nat.factorial]))
  convert t using 3
  simp only [sm, sum_range_succ, sum_range_zero, ja1, icQ, ic, Nat.factorial]; push_cast; ring

private theorem e2 : |E tc (-z) - (-z + z ^ 2 * sm jb0 6 z)| ≤ 1 / 2 ^ 58 := by
  have t : |E tc (-z) - ∑ k ∈ range 8, tc k * (-z) ^ k| ≤ 2 * ((8 : ℕ) * (ic 0 8 * z ^ 8)) := by
    refine E_tail tc_small (-z) (N := 8) (w := fun k => k * (ic 0 k * z ^ k)) (fun k hk => ?_) fun k hk => ?_
    · rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg h0, ← mul_assoc, abs_of_nonneg (tc_le k).1]
      exact mul_le_mul_of_nonneg_right (tc_le k).2 (by positivity)
    · have hk0 : (8 : ℝ) ≤ k := by exact_mod_cast hk
      have h7 : 0 ≤ ic 0 k * z ^ k := mul_nonneg (ic_pos 0 k).le (by positivity)
      have h6 : z / (k + 1) ≤ k / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (8 : ℝ) * 1 ≤ k * (k + 1) := mul_le_mul hk0 (by linarith only [hk0]) zero_le_one (by linarith only [hk0])
        linarith only [this, h1]
      have := mul_le_mul_of_nonneg_left h6 h7
      rw [ic_succ, pow_succ]
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · push_cast; field_simp; ring
      · ring
  have n := num 8 h0 h1 (c := 1 / 2 ^ 61) (by norm_num [Nat.factorial])
  have t' := t.trans (show 2 * (((8 : ℕ) : ℝ) * (ic 0 8 * z ^ 8)) ≤ 1 / 2 ^ 58 by push_cast; norm_num at n ⊢; linarith only [n])
  convert t' using 3
  simp only [sm, sum_range_succ, sum_range_zero, jb0, icQ, hQ, tc, hsum, Nat.factorial]; push_cast; ring

private theorem e3 (hz : 0 < z) : |E (der tc) (-z) + (E (ic 0) (-z) - 1) / z / 2 - (1 / 2 + z * sm jb1 7 z)| ≤ 1 / 2 ^ 60 := by
  have t := (tail tc_small.der (N := 8) (fun k _ => by rw [abs_of_nonneg (der_tc_le k).1]; exact (der_tc_le k).2) h0 h1).trans
    (num 8 h0 h1 (c := 1 / 2 ^ 61) (by norm_num [Nat.factorial]))
  have u : |(E (ic 0) (-z) - 1) / z / 2 - (-(1 / 2) + z * sm ja0 7 z / 2)| ≤ 1 / 2 ^ 61 := by
    have a := tail (ic_small 0) (N := 9) (fun k _ => by rw [abs_of_pos (ic_pos 0 k)]) h0 h1
    have n := num 8 h0 h1 (c := 1 / 2 ^ 61) (by norm_num [Nat.factorial])
    have i : ic 0 9 ≤ ic 0 8 := by norm_num [ic, Nat.factorial]
    have b := mul_le_mul_of_nonneg_right i (by positivity : 0 ≤ z ^ 9)
    have e : (E (ic 0) (-z) - 1) / z / 2 - (-(1 / 2) + z * sm ja0 7 z / 2) = (E (ic 0) (-z) - ∑ k ∈ range 9, ic 0 k * (-z) ^ k) / (2 * z) := by
      simp only [sm, sum_range_succ, sum_range_zero, ja0, icQ, ic, Nat.factorial]; push_cast; field_simp; ring
    rw [e, abs_div, abs_of_pos (by linarith only [hz] : 0 < 2 * z), div_le_iff₀ (by linarith only [hz])]
    refine a.trans ?_
    have m := mul_le_mul_of_nonneg_right n h0
    rw [show ic 0 8 * z ^ 9 = ic 0 8 * z ^ 8 * z by ring] at b
    have p : 0 ≤ 1 / 2 ^ 61 * z := by positivity
    linarith only [m, b, p]
  have e : E (der tc) (-z) + (E (ic 0) (-z) - 1) / z / 2 - (1 / 2 + z * sm jb1 7 z) = (E (der tc) (-z) - ∑ k ∈ range 8, der tc k * (-z) ^ k) +
      ((E (ic 0) (-z) - 1) / z / 2 - (-(1 / 2) + z * sm ja0 7 z / 2)) := by
    simp only [sm, sum_range_succ, sum_range_zero, ja0, jb1, icQ, hQ, der_tc, hsum, Nat.factorial]; push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add t u).trans (by norm_num))

end

section
variable {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1 / 2)
include hx h1

private theorem zz : 0 ≤ x ^ 2 / 4 ∧ x ^ 2 / 4 ≤ 1 / 16 := by
  have := pow_le_pow_left₀ hx.le h1 2
  exact ⟨by positivity, by norm_num at this ⊢; linarith only [this]⟩

/-- **`Y₀`.** -/
theorem y0_ser : |-(Real.pi / 2 * yR 0 x) - (gK - Real.log x - x ^ 2 / 4 * (gK - Real.log x + 1) +
      (x ^ 2 / 4) ^ 2 * ((gK - Real.log x) * sm ja0 6 (x ^ 2 / 4) + sm jb0 6 (x ^ 2 / 4)))| ≤ |gK - Real.log x| / 2 ^ 61 + 1 / 2 ^ 58 := by
  obtain ⟨z0, z1⟩ := zz hx h1
  have a := e0 z0 z1
  have b := e2 z0 z1
  have p := Real.pi_pos
  have e : -(Real.pi / 2 * yR 0 x) = (gK - Real.log x) * E (ic 0) (-(x ^ 2 / 4)) + E tc (-(x ^ 2 / 4)) := by
    rw [yR_zero hx, jR_zero]; field_simp; ring
  rw [e]
  generalize x ^ 2 / 4 = z at *
  generalize gK - Real.log x = M at *
  rw [show M * E (ic 0) (-z) + E tc (-z) - (M - z * (M + 1) + z ^ 2 * (M * sm ja0 6 z + sm jb0 6 z)) =
    M * (E (ic 0) (-z) - (1 - z + z ^ 2 * sm ja0 6 z)) + (E tc (-z) - (-z + z ^ 2 * sm jb0 6 z)) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ b)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left a (abs_nonneg _)).trans (le_of_eq (by ring))

/-- **`Y₁`.** -/
theorem y1_ser : |-(Real.pi / 2 * yR 1 x) - (1 / x + x / 2 * (gK - Real.log x + 1 / 2 +
      x ^ 2 / 4 * ((gK - Real.log x) * sm ja1 7 (x ^ 2 / 4) + sm jb1 7 (x ^ 2 / 4))))| ≤ x / 2 * (|gK - Real.log x| / 2 ^ 61 + 1 / 2 ^ 60) := by
  obtain ⟨z0, z1⟩ := zz hx h1
  have a := e1 z0 z1
  have b := e3 z0 z1 (by positivity)
  have p := Real.pi_pos
  have e : -(Real.pi / 2 * yR 1 x) = 1 / x + x / 2 * ((gK - Real.log x) * E (ic 1) (-(x ^ 2 / 4)) +
      (E (der tc) (-(x ^ 2 / 4)) + (E (ic 0) (-(x ^ 2 / 4)) - 1) / (x ^ 2 / 4) / 2)) := by
    rw [yR_one hx, jR_zero, jR_one]; field_simp; ring
  rw [e]
  generalize x ^ 2 / 4 = z at *
  generalize gK - Real.log x = M at *
  generalize E (der tc) (-z) + (E (ic 0) (-z) - 1) / z / 2 = D at *
  rw [show 1 / x + x / 2 * (M * E (ic 1) (-z) + D) - (1 / x + x / 2 * (M + 1 / 2 + z * (M * sm ja1 7 z + sm jb1 7 z))) =
    x / 2 * (M * (E (ic 1) (-z) - (1 - z * -sm ja1 7 z)) + (D - (1 / 2 + z * sm jb1 7 z))) by ring, abs_mul, abs_of_pos (by linarith only [hx] : 0 < x / 2)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ b)) (by linarith only [hx])
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left a (abs_nonneg _)).trans (le_of_eq (by ring))

/-- `M` is at least 0.809, `x·M` at most `1/2 - 0.19·x`. -/
theorem m_half (g0 : 1159 / 10000 ≤ gK) (g1 : gK ≤ 1160 / 10000) : 809 / 1000 ≤ gK - Real.log x ∧ x * (gK - Real.log x) ≤ 1 / 2 - 19 / 100 * x := by
  have l0 := Mathri.Real.log2_gt
  have l1 := Mathri.Real.log2_lt
  have h2 : 0 < 2 * x := by linarith only [hx]
  have a := Real.log_le_log hx h1
  rw [one_div, Real.log_inv] at a
  have b := Real.one_sub_inv_le_log_of_pos h2
  rw [Real.log_mul (by norm_num) hx.ne'] at b
  refine ⟨by linarith only [a, l0, g0], ?_⟩
  have c := mul_le_mul_of_nonneg_left (show gK - Real.log x ≤ (2 * x)⁻¹ - 19 / 100 by linarith only [b, l1, g1]) hx.le
  refine c.trans (le_of_eq ?_)
  field_simp

end

end Mathri.Special.BesselJ.F64
