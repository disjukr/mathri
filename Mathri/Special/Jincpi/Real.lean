/-
`jincpi v` as a function of `X = π|v|` (`jincpiR_abs`), its bound by 2, crude but enough, and its nearness to 1 at small `v`.
-/
module

public import Mathri.Special.Jincpi.Spec
public import Mathri.Special.BesselJ.Spec
import Mathri.Special.BesselJ.F32.Tab
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Jincpi

open Mathri.Real Mathri.Special.BesselI Mathri.Special.BesselJ Mathri.Special.BesselJ.F32

theorem jincpiR_abs {v : ℝ} (h : v ≠ 0) : jincpiR v = 2 * jR 1 (Real.pi * |v|) * (1 / (Real.pi * |v|)) := by
  have a := abs_pos.2 h
  have p := Real.pi_pos
  unfold jincpiR
  rw [ite_eq_right h, mul_one_div]
  rcases abs_cases v with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]
  · rw [e, mul_neg, jR_neg le_rfl, ite_eq_right one_ne_zero]
    ring

theorem jR_div {X : ℝ} (h : 0 < X) : 2 * jR 1 X * (1 / X) = BesselI.E (ic 1) (-(X ^ 2 / 4)) := by
  rw [jR_one]; field_simp

private theorem pv_one : ∀ p : List ℚ, pv p 1 = ((p.foldr (fun c r => c + r) 0 : ℚ) : ℝ)
  | [] => by simp
  | c :: p => by rw [pv_cons, pv_one p]; simp

/-- `|J_n(1)|`. -/
private theorem at_one {n : ℕ} {b : ℚ} (h : |(jz n).foldr (fun c r => c + r) 0| ≤ b) (hn : n ≤ 1) : |jR n 1| ≤ b + 1 / 2 ^ 50 := by
  have a := jz_ok (n := n) (s := 1) (by norm_num) le_rfl
  rw [pv_one] at a
  have h' := (Rat.cast_le (K := ℝ)).2 h
  rw [Rat.cast_abs] at h'
  have e : jR n 1 = BesselI.E (ic n) (-((1 : ℝ) / 4)) / 2 ^ n := by
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · rw [jR_zero]; norm_num
    · rw [jR_one]; norm_num; ring
  rw [e]
  exact (Mathri.F64.abs_le_of_sub a).trans (by linarith only [h'])

theorem jinc_le {X : ℝ} (h : 0 < X) : |2 * jR 1 X * (1 / X)| ≤ 2 := by
  rcases le_total X 1 with h1 | h1
  · have s0 := sq_nonneg X
    have s1 : X ^ 2 ≤ 1 := pow_le_one₀ h.le h1
    have a := jz_ok (n := 1) s0 s1
    have t := abs_pv_le (r := 1) (s := X ^ 2) (by rw [abs_of_nonneg s0]; push_cast; exact s1) (jz 1)
    have b : pabs (jz 1) 1 ≤ 3 / 4 := by decide +kernel
    have b' := (Rat.cast_le (K := ℝ)).2 b
    push_cast at b'
    have k := Mathri.F64.abs_le_of_sub a
    rw [pow_one, abs_div, abs_two] at k
    rw [jR_div h]
    norm_num at k; linarith only [k, t, b']
  · have a0 := at_one (n := 0) (b := 77 / 100) (by decide +kernel) (by norm_num)
    have a1 := at_one (n := 1) (b := 45 / 100) (by decide +kernel) le_rfl
    have m := jR_anti (show (1 : ℝ) ∈ Set.Ici (1 / 2) by rw [Set.mem_Ici]; norm_num)
      (show X ∈ Set.Ici (1 / 2 : ℝ) by rw [Set.mem_Ici]; linarith only [h1]) h1
    dsimp only at m
    push_cast at a0 a1
    have q0 := pow_le_pow_left₀ (abs_nonneg _) a0 2
    have q1 := pow_le_pow_left₀ (abs_nonneg _) a1 2
    rw [sq_abs] at q0 q1
    have q2 : jR 1 X ^ 2 ≤ 1 := by
      have := sq_nonneg (jR 0 X)
      norm_num at q0 q1; linarith only [this, q0, q1, m]
    have q3 : |jR 1 X| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 q2
    have w : 1 / X ≤ 1 := by rw [div_le_one h]; exact h1
    rw [abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : 0 < 1 / X)]
    have := mul_le_mul q3 w (by positivity) zero_le_one
    linarith only [this]

/-- Near 1 at small arguments. -/
theorem jinc_one {X : ℝ} (h : 0 < X) (h1 : X ≤ 1 / 2 ^ 28) : |2 * jR 1 X * (1 / X) - 1| ≤ 1 / 2 ^ 55 := by
  have s0 := sq_nonneg X
  have s1 : X ^ 2 ≤ 1 / 2 ^ 56 := (pow_le_pow_left₀ h.le h1 2).trans (by norm_num)
  have a := n1_ok s0 (s1.trans (by norm_num))
  have e : n1 = 1 :: n1.tail := by decide +kernel
  have t := abs_pv_le (r := 1 / 4) (s := X ^ 2) (by rw [abs_of_nonneg s0]; push_cast; exact s1.trans (by norm_num)) n1.tail
  have b : pabs n1.tail (1 / 4) ≤ 1 / 2 := by decide +kernel
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at b'
  rw [jR_div h]
  rw [e, pv_cons] at a
  have c := mul_le_mul s1 (t.trans b') (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg s0, ← abs_mul, abs_of_nonneg s0] at c
  have k := abs_sub_le (BesselI.E (ic 1) (-(X ^ 2 / 4))) (((1 : ℚ) : ℝ) + X ^ 2 * pv n1.tail (X ^ 2)) 1
  rw [show ((1 : ℚ) : ℝ) + X ^ 2 * pv n1.tail (X ^ 2) - 1 = X ^ 2 * pv n1.tail (X ^ 2) by push_cast; ring] at k
  linarith only [a, c, k]

end Mathri.Special.Jincpi
