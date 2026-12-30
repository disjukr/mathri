/-
The cell of the series below the transition (`cellN`, the value of `cellE`): it holds the real `w` and `g` (`cell_dom`), and with that the program's series
is the form there: `formJ`, `formY`.
-/
module

public import Mathri.Special.BesselN.F64.ExpSer
public import Mathri.Special.BesselN.ExpCell
public import Mathri.Special.BesselN.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpFit

open Mathri.Special.BesselN Mathri.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- The value of `cellE`. -/
def cellN (g u : Binary64) : ℕ :=
  if word 0x3fa1f7047dc11f70 < u then (if word 0x3fabacf914c1bad0 < u then 5 else if word 0x3fa642c8590b2164 < u then 4 else 3)
  else if word 0x3fab22d0e5604189 < g then 2 else if word 0x3fa0e5604189374c < g then 1 else 0

private theorem cw : (Fin64 (word 0x3fa1f7047dc11f70) ∧ |val (word 0x3fa1f7047dc11f70) - 1 / 285 * 10| ≤ 1 / 2 ^ 57) ∧
    (Fin64 (word 0x3fabacf914c1bad0) ∧ |val (word 0x3fabacf914c1bad0) - 1 / 185 * 10| ≤ 1 / 2 ^ 57) ∧
    (Fin64 (word 0x3fa642c8590b2164) ∧ |val (word 0x3fa642c8590b2164) - 1 / 23| ≤ 1 / 2 ^ 57) ∧
    (Fin64 (word 0x3fab22d0e5604189) ∧ |val (word 0x3fab22d0e5604189) - 53 / 1000| ≤ 1 / 2 ^ 57) ∧
    Fin64 (word 0x3fa0e5604189374c) ∧ |val (word 0x3fa0e5604189374c) - 33 / 1000| ≤ 1 / 2 ^ 57 := by
  have K : ∀ w : ℕ, decodes w (mkRat (Mathri.Special.RiemannZeta.wz 160 w) (2 ^ 160)) = true → ∀ q : ℚ, |mkRat (Mathri.Special.RiemannZeta.wz 160 w) (2 ^ 160) - q| ≤ 1 / 2 ^ 57 →
      Fin64 (word w) ∧ |val (word w) - (q : ℝ)| ≤ 1 / 2 ^ 57 := fun w h q hq => by
    have k := of_decodes h
    refine ⟨k.1, ?_⟩
    rw [show val (word w) = _ from k.2]
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this ⊢; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := K 0x3fa1f7047dc11f70 (by decide +kernel) (1 / 285 * 10) (by decide +kernel); push_cast at this; exact this
  · have := K 0x3fabacf914c1bad0 (by decide +kernel) (1 / 185 * 10) (by decide +kernel); push_cast at this; exact this
  · have := K 0x3fa642c8590b2164 (by decide +kernel) (1 / 23) (by decide +kernel); push_cast at this; exact this
  · have := K 0x3fab22d0e5604189 (by decide +kernel) (53 / 1000) (by decide +kernel); push_cast at this; exact this
  · have := K 0x3fa0e5604189374c (by decide +kernel) (33 / 1000) (by decide +kernel); push_cast at this; exact this

/-- The cell of the program holds `w` and `g`. -/
theorem cell_dom {w g : ℝ} (w0 : 0 < w) (g0 : 0 < g) (g1 : g ≤ 1 / 10) (w1 : w < 1) (r₁ : 510 * g ^ 2 < 5 * w + 1) (r₂ : 255 * (g ^ 2 * w ^ 3) < 1) {gv uv : Binary64}
    (hg : Rl gv g (1005 / 100)) (hu : Rl uv (w * g) (201 / 100)) :
    cellN gv uv < 6 ∧ Dom (gLo (cellN gv uv)) (gHi (cellN gv uv)) (uLo (cellN gv uv)) (uHi (cellN gv uv)) w g ∧ (cellN gv uv = 3 → w * g ≤ 1 / 229 * 10) := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩, f5, v5⟩ := cw
  have wg : w * g ≤ 1 / 10 := (mul_le_mul w1.le g1 g0.le (by norm_num)).trans (by norm_num)
  have wg0 := mul_pos w0 g0
  have eg := abs_le.1 hg.e
  have eu := abs_le.1 hu.e
  have v1 := abs_le.1 v1; have v2 := abs_le.1 v2; have v3 := abs_le.1 v3; have v4 := abs_le.1 v4; have v5 := abs_le.1 v5
  have l1 := lt_iff f1 hu.f; have l2 := lt_iff f2 hu.f; have l3 := lt_iff f3 hu.f; have l4 := lt_iff f4 hg.f; have l5 := lt_iff f5 hg.f
  unfold cellN
  by_cases c1 : word 0x3fa1f7047dc11f70 < uv
  · rw [ite_eq_left c1]
    rw [l1] at c1
    by_cases c2 : word 0x3fabacf914c1bad0 < uv
    · rw [ite_eq_left c2]
      rw [l2] at c2
      refine ⟨by norm_num, ⟨.inr rfl, ?_, .inl ?_, ?_, r₁, r₂⟩, fun h => absurd h (by norm_num)⟩ <;> simp only [gHi, uLo, uHi, List.getD_cons_zero, List.getD_cons_succ] <;> push_cast <;>
        linarith only [eg.1, eg.2, eu.1, eu.2, g1, wg, wg0, v2.1, c2]
    · rw [ite_eq_right c2]
      rw [l2] at c2
      by_cases c3 : word 0x3fa642c8590b2164 < uv
      · rw [ite_eq_left c3]
        rw [l3] at c3
        refine ⟨by norm_num, ⟨.inr rfl, ?_, .inl ?_, ?_, r₁, r₂⟩, fun h => absurd h (by norm_num)⟩ <;> simp only [gHi, uLo, uHi, List.getD_cons_zero, List.getD_cons_succ] <;> push_cast <;>
          linarith only [eg.1, eg.2, eu.1, eu.2, g1, wg, wg0, v2.2, c2, v3.1, c3]
      · rw [ite_eq_right c3]
        rw [l3] at c3
        refine ⟨by norm_num, ⟨.inr rfl, ?_, .inl ?_, ?_, r₁, r₂⟩, fun _ => ?_⟩
        all_goals try simp only [gHi, uLo, uHi, List.getD_cons_zero, List.getD_cons_succ]
        all_goals push_cast
        all_goals linarith only [eg.1, eg.2, eu.1, eu.2, g1, wg, wg0, v1.1, c1, v3.2, c3]
  · rw [ite_eq_right c1]
    rw [l1] at c1
    by_cases c4 : word 0x3fab22d0e5604189 < gv
    · rw [ite_eq_left c4]
      rw [l4] at c4
      refine ⟨by norm_num, ⟨.inl ?_, ?_, .inr rfl, ?_, r₁, r₂⟩, fun h => absurd h (by norm_num)⟩ <;> simp only [gLo, gHi, uHi, List.getD_cons_zero, List.getD_cons_succ] <;> push_cast <;>
        linarith only [eg.1, eg.2, eu.1, eu.2, g1, wg, wg0, g0, v1.2, c1, v4.1, c4]
    · rw [ite_eq_right c4]
      rw [l4] at c4
      by_cases c5 : word 0x3fa0e5604189374c < gv
      · rw [ite_eq_left c5]
        rw [l5] at c5
        refine ⟨by norm_num, ⟨.inl ?_, ?_, .inr rfl, ?_, r₁, r₂⟩, fun h => absurd h (by norm_num)⟩ <;> simp only [gLo, gHi, uHi, List.getD_cons_zero, List.getD_cons_succ] <;> push_cast <;>
          linarith only [eg.1, eg.2, eu.1, eu.2, g1, wg, wg0, g0, v1.2, c1, v4.2, c4, v5.1, c5]
      · rw [ite_eq_right c5]
        rw [l5] at c5
        refine ⟨by norm_num, ⟨.inr rfl, ?_, .inr rfl, ?_, r₁, r₂⟩, fun h => absurd h (by norm_num)⟩ <;> simp only [gHi, uHi, List.getD_cons_zero] <;> push_cast <;>
          linarith only [eg.1, eg.2, eu.1, eu.2, g1, wg, wg0, g0, v1.2, c1, v5.2, c5]

private theorem join {v T W w g r e : ℝ} (r0 : 0 < r) (h : w * g * r = 1) (s : |v - T| ≤ e / 2 ^ 53) (t : |W - T| * (w * g) ≤ 5 / 4 / 2 ^ 55) :
    |v - W| ≤ (e + 5 / 16 * r) / 2 ^ 53 := by
  have t' := mul_le_mul_of_nonneg_right t r0.le
  rw [mul_assoc, h, mul_one, abs_sub_comm] at t'
  have := abs_add_le (v - T) (T - W)
  rw [sub_add_sub_cancel] at this
  linarith only [this, s, t']

/-- What the certificates give for the table `T` on the cell `k`. -/
def CellOK (T : Tab) (M : List (List ℤ)) (k : ℕ) : Prop :=
  ∃ (b₀ : ℕ) (S : List (ℕ × ℕ × ℕ)), covOK T (gLo k) (gHi k) (uLo k) (uHi k) b₀ S = true ∧ AllS (StrP T M) b₀ S

section
variable (b : Bool) {n x : ℝ} (x0 : 0 < x) (xn : x < n) (g1 : gE n x ≤ 1 / 10) (r₁ : 510 * gE n x ^ 2 < 5 * wE n x + 1) (r₂ : 255 * (gE n x ^ 2 * wE n x ^ 3) < 1) {gv wv uv : Binary64}
  (hg : Rl gv (gE n x) (1005 / 100)) (hw : Rl wv (wE n x) (502 / 100)) (hu : Rl uv (1 / rE n x) (201 / 100))
include x0 xn g1 r₁ r₂ hg hw hu

omit hw in
private theorem dom_ok : cellN gv uv < 6 ∧ Dom (gLo (cellN gv uv)) (gHi (cellN gv uv)) (uLo (cellN gv uv)) (uHi (cellN gv uv)) (wE n x) (gE n x) ∧
    (cellN gv uv = 3 → 229 / 10 ≤ rE n x) := by
  have r0 := rE_pos x0 xn
  have e : wE n x * gE n x = 1 / rE n x := by rw [eq_div_iff r0.ne']; exact wgr x0 xn
  rw [← e] at hu
  obtain ⟨a, d, c⟩ := cell_dom (wE_pos x0 xn) (gE_pos x0 xn) g1 (wE_lt x0 xn) r₁ r₂ hg hu
  refine ⟨a, d, fun h => ?_⟩
  have := c h
  rw [e, div_le_iff₀ r0] at this
  linarith only [this]

/-- **The series of `J`** against the form. -/
theorem formJ (F : ∀ k, k < 6 → CellOK (jT k) ExpData.wJ k) : cellN gv uv < 6 ∧ Fin64 (serV b false (cellN gv uv) gv wv) ∧
    |1 + val (serV b false (cellN gv uv) gv wv) - wQ 100 1 0 10 0 ExpData.wJ n x| ≤ (28 / 100 + 5 / 16 * rE n x) / 2 ^ 53 := by
  obtain ⟨hk, D, -⟩ := dom_ok x0 xn g1 r₁ r₂ hg hu
  have r0 := rE_pos x0 xn
  have w0 := wE_pos x0 xn; have w1 := wE_lt x0 xn; have g0 := gE_pos x0 xn
  obtain ⟨f, s⟩ := serJ_ok b hk w0 w1 g0 D hg hw
  refine ⟨hk, f, ?_⟩
  obtain ⟨b₀, S, H, A⟩ := F _ hk
  have ec : (jT (cellN gv uv)).c = 1 ∧ (jT (cellN gv uv)).N = 10 ∧ (jT (cellN gv uv)).j = 0 ∧ (jT (cellN gv uv)).m = 0 := by
    rw [jT, tab, Mathri.Poly.forceZ_eq, Mathri.Poly.forceZ_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have t := fit_le H A w0 g0 D (by rw [ec.1, ec.2.2.1]; push_cast; linarith only [w0]) (by rw [ec.1, ec.2.2.1]; push_cast; linarith only [w1])
    (by rw [ec.2.1, ec.2.2.2]; push_cast; linarith only [g0]) (by rw [ec.2.1, ec.2.2.2]; push_cast; linarith only [g1])
  rw [ec.1, ec.2.1, ec.2.2.1, ec.2.2.2] at t
  have e : wQ 100 1 0 10 0 ExpData.wJ n x = ev2 (((1 : ℕ) : ℝ) * wE n x - ((0 : ℕ) : ℝ)) (((10 : ℕ) : ℝ) * gE n x - ((0 : ℕ) : ℝ)) ExpData.wJ / 2 ^ 100 := by rw [wQ]; push_cast; rfl
  rw [← e] at t
  exact join r0 (wgr x0 xn) s t

/-- **The series of `Y`** against the form. -/
theorem formY {j m : ℕ} (Q : InQ 4 j 30 m n x) (F : ∀ k, k < 6 → CellOK (yT k j m) (ExpData.wY j m) k) :
    cellN gv uv < 6 ∧ Fin64 (serV b true (cellN gv uv) gv wv) ∧ ∃ e : ℝ, (e ≤ 46 / 100 ∨ 229 / 10 ≤ rE n x ∧ e ≤ 4) ∧
      |1 + val (serV b true (cellN gv uv) gv wv) - wQ 100 4 j 30 m (ExpData.wY j m) n x| ≤ (e + 5 / 16 * rE n x) / 2 ^ 53 := by
  obtain ⟨hk, D, h3⟩ := dom_ok x0 xn g1 r₁ r₂ hg hu
  have r0 := rE_pos x0 xn
  have w0 := wE_pos x0 xn; have w1 := wE_lt x0 xn; have g0 := gE_pos x0 xn
  obtain ⟨f, s⟩ := serY_ok b hk w0 w1 g0 D hg hw
  refine ⟨hk, f, if cellN gv uv = 3 then 4 else 46 / 100, ?_, ?_⟩
  rotate_left
  · obtain ⟨b₀, S, H, A⟩ := F _ hk
    have ec : (yT (cellN gv uv) j m).c = 4 ∧ (yT (cellN gv uv) j m).N = 30 ∧ (yT (cellN gv uv) j m).j = j ∧ (yT (cellN gv uv) j m).m = m := by
      rw [yT, tab, Mathri.Poly.forceZ_eq, Mathri.Poly.forceZ_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨q1, q2, q3, q4⟩ := Q
    push_cast at q1 q2 q3 q4
    have t := fit_le H A w0 g0 D (by rw [ec.1, ec.2.2.1]; push_cast; exact q1) (by rw [ec.1, ec.2.2.1]; push_cast; exact q2)
      (by rw [ec.2.1, ec.2.2.2]; push_cast; exact q3) (by rw [ec.2.1, ec.2.2.2]; push_cast; exact q4)
    rw [ec.1, ec.2.1, ec.2.2.1, ec.2.2.2] at t
    have e : wQ 100 4 j 30 m (ExpData.wY j m) n x = ev2 (((4 : ℕ) : ℝ) * wE n x - (j : ℝ)) (((30 : ℕ) : ℝ) * gE n x - (m : ℝ)) (ExpData.wY j m) / 2 ^ 100 := by rw [wQ]; push_cast; rfl
    rw [← e] at t
    exact join r0 (wgr x0 xn) (s j m) t
  · split_ifs with c
    · exact .inr ⟨h3 c, le_rfl⟩
    · exact .inl le_rfl

end

end Mathri.Special.BesselN.F64.ExpFit
