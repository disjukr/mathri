/-
**`beta` in binary64 within an ulp** (`betaFn_spec`): the arms of `betaF` together. For `b ≥ 2^11`, `B(a, b) ≤ e^-746 < 2^-1074`, so
that `+0` is within an ulp.
-/
module

public import Mathri.Special.Beta.F64.Fn
import Mathri.Special.Beta.F64.Bounds
import Mathri.Special.Beta.F64.Edge
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Sinh Mathri.Special.Sech Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
  Mathri.Special.Beta

set_option exponentiation.threshold 2000

private theorem exp_746 : Real.exp (-746) ≤ 2 ^ (-1074 : ℤ) := by
  have h : Real.exp (-746) ≤ Real.exp (-(1074 * Real.log 2)) := Real.exp_le_exp.2 (by linarith only [Mathri.Real.log2_lt])
  refine h.trans (le_of_eq ?_)
  rw [Real.exp_neg, show (1074 : ℝ) * Real.log 2 = ((1074 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num),
    zpow_neg]
  norm_cast

private theorem wM70_ok : Fin64 (d64 wM70) ∧ val (d64 wM70) = 1 / 2 ^ 70 := by
  have h := of_decodes (w := wM70) (q := 1 / 2 ^ 70) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by push_cast; norm_num)⟩
private theorem w2p11_ok : Fin64 (d64 w2p11) ∧ val (d64 w2p11) = 2 ^ 11 := by
  have h := of_decodes (w := w2p11) (q := 2 ^ 11) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by push_cast; norm_num)⟩

/-- On `x ≥ y > 0`. -/
theorem betaF_spec (f : Bool) {K : Ker64} (hK : ChKerGood K) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true)
    {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hy : 0 < val y) (hyx : val y ≤ val x) :
    Close64 (betaF f K T Td x y) (betaR (val x) (val y)) 0 := by
  unfold betaF
  have i1 := lt_iff fy wM70_ok.1
  have i2 := lt_iff fy w2p11_ok.1
  rw [wM70_ok.2] at i1
  rw [w2p11_ok.2] at i2
  by_cases h1 : y < d64 wM70
  · rw [ite_eq_left h1]; exact bTiny_spec f fx fy hy (i1.1 h1) hyx
  rw [ite_eq_right h1]
  have h1' := not_lt.1 fun j => h1 (i1.2 j)
  by_cases h2 : y < d64 w2p11
  · rw [ite_eq_left h2]; exact bMid_spec f hK hT hTd fx fy h1' hyx (i2.1 h2).le
  rw [ite_eq_right h2]
  have h2' := not_lt.1 fun j => h2 (i2.2 j)
  have o : Fin64 (d64 0) ∧ val (d64 0) = 0 := by exact_mod_cast of_decodes (w := 0) (q := 0) (by decide +kernel)
  refine .inl ⟨o.1, ?_⟩
  have x0 := hy.trans_le hyx
  rw [o.2, zero_sub, abs_neg, abs_of_pos (betaR_pos x0 hy), zpow_zero, one_mul]
  refine le_trans ?_ (ulp64_ge_min _)
  rw [betaR_exp x0 hy]
  exact (Real.exp_le_exp.2 (lB_low h2' hyx)).trans exp_746

/-- **The promise.** -/
theorem betaFn_spec (f : Bool) {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) (hK : ChKerGood K) {T Td : List (BitVec 64)}
    (hT : RowsOK T) (hTd : ddTabOK Td = true) (name : String) : BetaSpec64 (betaFn f KI T Td name).run 0 := by
  rw [show (betaFn f KI T Td name).run = shellF (betaF f K T Td) 0#64 from funext fun a => funext fun b => betaFn_run f he T Td name a b]
  refine ⟨fun a b ha hb => ?_, shell_ends _ 0#64⟩
  obtain ⟨x, y, -, hx, hy, hyx, e, e'⟩ := shell_pos (betaF f K T Td) 0#64 ha hb
  rw [e, e']
  exact betaF_spec f hK hT hTd hx.1 hy.1 hy.2 hyx

end Mathri.Special.Beta.F64
