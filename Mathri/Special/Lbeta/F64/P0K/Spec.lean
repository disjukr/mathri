/-
**`lbeta` in binary64 within an ulp or `2^-53`** (`lbetaFn_spec`): the arms of `lbetaF` together.
-/
module

public import Mathri.Special.Lbeta.Spec
public import Mathri.Special.Lbeta.F64.Fn
import Mathri.Special.Beta.F64.Mid

@[expose] public section

namespace Mathri.Special.Lbeta.F64

open Mathri.IR Mathri.F64 Mathri.Special.Beta Mathri.Special.Beta.F64 Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats

private theorem wM70L_ok : Fin64 (d64 wM70L) ∧ val (d64 wM70L) = 1 / 2 ^ 70 := by
  have h := of_decodes (w := wM70L) (q := 1 / 2 ^ 70) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by push_cast; norm_num)⟩
private theorem w2p64_ok : Fin64 (d64 w2p64) ∧ val (d64 w2p64) = 2 ^ 64 := by
  have h := of_decodes (w := w2p64) (q := 2 ^ 64) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by push_cast; norm_num)⟩

private theorem split {z : Binary64} {L : ℝ} (h : Fin64 z ∧ |val z - L| ≤ max (ulp L) (1 / 2 ^ 53)) :
    Close64 z L 0 ∨ (Fin64 z ∧ |val z - L| ≤ 2 ^ (0 : ℤ) * (1 / 2 ^ 53)) := by
  rcases le_max_iff.1 h.2 with j | j
  · exact .inl (.inl ⟨h.1, by rw [zpow_zero, one_mul]; exact j⟩)
  · exact .inr ⟨h.1, by rw [zpow_zero, one_mul]; exact j⟩

/-- On `x ≥ y > 0`. -/
theorem lbetaF_spec (f : Bool) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true)
    {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hy : 0 < val y) (hyx : val y ≤ val x) :
    Close64 (lbetaF f T Td x y) (lB (val x) (val y)) 0 ∨
      (Fin64 (lbetaF f T Td x y) ∧ |val (lbetaF f T Td x y) - lB (val x) (val y)| ≤ 2 ^ (0 : ℤ) * (1 / 2 ^ 53)) := by
  unfold lbetaF
  have i1 := lt_iff fy wM70L_ok.1
  have i2 := lt_iff fy w2p64_ok.1
  rw [wM70L_ok.2] at i1
  rw [w2p64_ok.2] at i2
  by_cases h1 : y < d64 wM70L
  · rw [ite_eq_left h1]; exact split (lTiny_spec f hTd fx fy hy (i1.1 h1) hyx)
  rw [ite_eq_right h1]
  have h1' := not_lt.1 fun j => h1 (i1.2 j)
  by_cases h2 : y < d64 w2p64
  · rw [ite_eq_left h2]; exact split (lbMid_spec f hT hTd fx fy h1' hyx (i2.1 h2).le)
  rw [ite_eq_right h2]
  exact .inl (lHuge_spec f hT hTd fx fy (not_lt.1 fun j => h2 (i2.2 j)) hyx)

/-- `lbetaF` from `2^-70` on. -/
theorem lbetaF_mid (f : Bool) (T Td : List (BitVec 64)) {x y : Binary64} (fy : Fin64 y) (h : 1 / 2 ^ 70 ≤ val y) :
    lbetaF f T Td x y = if y < d64 w2p64 then (lPair f T Td x y).1 + (lPair f T Td x y).2 else lHuge f T Td x y := by
  have i1 := lt_iff fy wM70L_ok.1
  rw [wM70L_ok.2] at i1
  exact ite_eq_right fun j => absurd (i1.1 j) (not_lt.2 h)

/-- **The promise.** -/
theorem lbetaFn_spec (f : Bool) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true) (name : String) :
    Strong64 (lbetaFn f T Td name).run 0 := by
  rw [show (lbetaFn f T Td name).run = shellF (lbetaF f T Td) 0xfff0000000000000#64 from funext fun a => funext fun b => lbetaFn_run f T Td name a b]
  refine ⟨fun a b ha hb => ?_, shell_ends _ _⟩
  obtain ⟨x, y, -, hx, hy, hyx, e, e'⟩ := shell_pos (lbetaF f T Td) 0xfff0000000000000#64 ha hb
  rw [e]
  unfold lbetaR
  rw [e', log_betaR hx.2 hy.2]
  exact lbetaF_spec f hT hTd hx.1 hy.1 hy.2 hyx

end Mathri.Special.Lbeta.F64
