/-
The normal quantile of the binary32 inverse incomplete gamma functions: the program's rational `zN/zD` at `r` is within `2^-32·(1 + |z|)` of the `z` with
`Φ(-z) = e^(-r²)` (`zprog_near`).
-/
module

public import Mathri.Special.GammaIncInv.ZData
import Mathri.Special.GammaIncInv.ZCert
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set ZData

private theorem all_ok : ∀ S ∈ zRow.P :: zRow.Ps, ZP.ok 42 S = true := by
  simp only [zRow, List.forall_mem_cons]
  exact ⟨z0_ok, z1_ok, z2_ok, z3_ok, z4_ok, z5_ok, z6_ok, z7_ok, z8_ok, z9_ok, z10_ok, z11_ok, z12_ok, z13_ok, z14_ok, z15_ok, by simp⟩

private theorem all_cmp : ∀ S ∈ zRow.P :: zRow.Ps, S = z15 ∨ ZP.cmp zN zD S = true := by
  simp only [zRow, List.forall_mem_cons]
  exact ⟨.inr z0_cmp, .inr z1_cmp, .inr z2_cmp, .inr z3_cmp, .inr z4_cmp, .inr z5_cmp, .inr z6_cmp, .inr z7_cmp, .inr z8_cmp, .inr z9_cmp, .inr z10_cmp,
    .inr z11_cmp, .inr z12_cmp, .inr z13_cmp, .inr z14_cmp, .inl trivial, by simp⟩

/-- `Z(r)` on a piece. -/
theorem z_near {S : UP} (hS : S ∈ zRow.P :: zRow.Ps) {r z : ℝ} (hr : r ∈ Icc S.lo S.hi) (r1 : r ≤ 41 / 4) (hz : -(1 / 50) ≤ z)
    (hp : ndtr (-z) = Real.exp (-r ^ 2)) : |z - S.R 0 r| ≤ 1 / 2 ^ 37 := ZRow.near zRow_ok all_ok hS hr r1 hz hp

/-- **The program's `Z(r)`.** -/
theorem zprog_near {r z : ℝ} (r0 : 13 / 16 ≤ r) (r1 : r ≤ 41 / 4) (hz : -(1 / 50) ≤ z) (hp : ndtr (-z) = Real.exp (-r ^ 2)) :
    0 < rv zD r ∧ |z - rv zN r / rv zD r| ≤ 1 / 2 ^ 32 * (1 + |z|) := by
  have hj : joins zRow.P zRow.Ps = true := by
    have := zRow_ok; simp only [ZRow.ok, Bool.and_eq_true] at this; exact this.1.1.1.1.1.1
  have e0 : zRow.P.lo = 13 / 16 := by simp only [zRow, z0, UP.lo]; norm_num
  have e1 : z14.hi = 41 / 4 := by simp only [z14, UP.hi]; norm_num
  have e2 : z15.lo = 41 / 4 := by simp only [z15, UP.lo]; norm_num
  have e3 : endOf zRow.P zRow.Ps = 12 := by simp only [zRow, endOf, z15, UP.hi]; norm_num
  have key : ∀ S ∈ zRow.P :: zRow.Ps, r ∈ Icc S.lo S.hi → ZP.cmp zN zD S = true → 0 < rv zD r ∧ |z - rv zN r / rv zD r| ≤ 1 / 2 ^ 32 * (1 + |z|) := by
    intro S m i hc
    have a := z_near m i r1 hz hp
    obtain ⟨b, c⟩ := ZP.cmp_ok hc i
    refine ⟨b, ?_⟩
    have t := abs_sub_le z (S.R 0 r) (rv zN r / rv zD r)
    rw [abs_sub_comm (S.R 0 r)] at t
    have d := (abs_le.1 a).1
    have e := le_abs_self z
    have f := abs_nonneg z
    linarith only [a, c, t, d, e, f]
  obtain ⟨S, m, i, -⟩ := spl_mem hj (t := r) (by rw [e0]; exact r0) (by rw [e3]; linarith only [r1])
  rcases all_cmp S m with h | h
  · have : r = 41 / 4 := le_antisymm r1 (by rw [← e2, ← h]; exact i.1)
    refine key z14 (by simp [zRow]) ⟨?_, by rw [e1]; exact r1⟩ z14_cmp
    rw [this]; simp only [z14, UP.lo]; norm_num
  · exact key S m i h

end Mathri.Special.GammaIncInv
