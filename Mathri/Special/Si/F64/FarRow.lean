/-
What `Si` and `Ci` evaluate for `a ≥ 8` (docs/si.md): `u = RN(1/a)` and the pairs of `x·f(x)` and `x·g(x)` at `1/u`, by the
rows of the nearest center `k/128` (`fgRow`, `fgRow_spec`).
-/
module

public import Mathri.Special.Si.F64.FGRow
public import Mathri.Special.F64.RowSame
public import Mathri.Special.Si.F64.DataFG
public import Mathri.Special.Expint.F64.Fn
public import Mathri.Special.F64.ShiftIdx
import Mathri.Special.Si.F64.Cert.FG0
import Mathri.Special.Si.F64.Cert.FG1
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Si.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The rows of `x·f(x)` and of `x·g(x)`, from the rows 80 and 97 of a table on. -/
def FGIn (T : List (BitVec 64)) : Prop := ∀ k < 34, RowSame T DataFG.T (80 + k) k

/-- `x·f(x)` (`j = 80`) or `x·g(x)` (`j = 97`) at `x = 1/u`, a pair. -/
def fgRow (T : List (BitVec 64)) (b : Bool) (j : ℕ) (u : Binary64) : Binary64 × Binary64 := dirP b T (rowIdx wM7 (BitVec.ofNat 32 j) u) u

private theorem spec (b : Bool) {T : List (BitVec 64)} (HT : FGIn T) {j : ℕ} (hj : j ≤ 17) {h : ℝ → ℝ} (H : FGRows DataFG.T j h) {u : Binary64} (fu : Fin64 u) (h0 : 1 / 2 ^ 59 ≤ val u)
    (h1 : val u ≤ 1 / 8) :
    Fin64 (fgRow T b (80 + j) u).1 ∧ Fin64 (fgRow T b (80 + j) u).2 ∧ |val (fgRow T b (80 + j) u).1 + val (fgRow T b (80 + j) u).2 - h (val u)| ≤ 1 / 2 ^ 64 ∧
      |val (fgRow T b (80 + j) u).2| ≤ 1 / 2 ^ 14 := by
  obtain ⟨k, hk, e, d⟩ := idx_spec (n := 7) (w := wM7) (by norm_num) (by decide +kernel) (by decide) (by decide) (80 + j) fu
    (le_trans (by positivity) h0) (h1.trans (by norm_num))
  unfold fgRow
  rw [e, show BitVec.ofNat 32 (80 + j + k) <<< 4 = rowS (80 + (j + k)) by rw [rowS, Nat.add_assoc], dirP_same (HT (j + k) (by omega))]
  exact H b k hk fu h0 d

theorem fRow_spec (b : Bool) {T : List (BitVec 64)} (HT : FGIn T) {u : Binary64} (fu : Fin64 u) (h0 : 1 / 2 ^ 59 ≤ val u) (h1 : val u ≤ 1 / 8) :
    Fin64 (fgRow T b 80 u).1 ∧ Fin64 (fgRow T b 80 u).2 ∧ |val (fgRow T b 80 u).1 + val (fgRow T b 80 u).2 - fw (val u)| ≤ 1 / 2 ^ 64 ∧
      |val (fgRow T b 80 u).2| ≤ 1 / 2 ^ 14 := spec b HT (by norm_num) (fgRows_of Cert.SerFG.hfg.1 Cert.FG0.rows) fu h0 h1

theorem gRow_spec (b : Bool) {T : List (BitVec 64)} (HT : FGIn T) {u : Binary64} (fu : Fin64 u) (h0 : 1 / 2 ^ 59 ≤ val u) (h1 : val u ≤ 1 / 8) :
    Fin64 (fgRow T b 97 u).1 ∧ Fin64 (fgRow T b 97 u).2 ∧ |val (fgRow T b 97 u).1 + val (fgRow T b 97 u).2 - gw (val u)| ≤ 1 / 2 ^ 64 ∧
      |val (fgRow T b 97 u).2| ≤ 1 / 2 ^ 14 := spec b HT (by norm_num) (fgRows_of Cert.SerFG.hfg.2 Cert.FG1.rows) fu h0 h1

theorem one_ok : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  obtain ⟨o1, o2⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨o1, by rw [Rat.cast_one] at o2; exact o2⟩

/-- `RN(1/a)`. -/
theorem inv_ok {a : Binary64} (fa : Fin64 a) (h0 : 8 ≤ val a) (h1 : val a ≤ 2 ^ 59) :
    Fin64 (d64 wOne / a) ∧ |val (d64 wOne / a) - 1 / val a| ≤ 1 / val a / 2 ^ 53 + 1 / 2 ^ 200 ∧ 1 / 2 ^ 59 ≤ val (d64 wOne / a) ∧
      val (d64 wOne / a) ≤ 1 / 8 := by
  have a0 : 0 < val a := by linarith only [h0]
  obtain ⟨o1, o2⟩ := one_ok
  have q0 : 1 / 2 ^ 59 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  have q1 : 1 / val a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h0
  have qa : |1 / val a| = 1 / val a := abs_of_pos (by positivity)
  obtain ⟨f, v⟩ := div_ok o1 fa a0.ne' (by rw [o2, qa]; exact q1.trans (by norm_num))
  rw [o2] at v
  have e := rn_err (1 / val a)
  rw [← v, qa] at e
  refine ⟨f, e, ?_, ?_⟩
  · have g : OnGrid (1 / 2 ^ 59 : ℝ) := by
      have := onGrid_of_int 1 (-59) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    have := FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt_mono fmt q0
    rwa [roundAt_of_onGrid g, ← v] at this
  · have g : OnGrid (1 / 8 : ℝ) := by
      have := onGrid_of_int 1 (-3) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    have := FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt_mono fmt q1
    rwa [roundAt_of_onGrid g, ← v] at this

end Mathri.Special.Si.F64
