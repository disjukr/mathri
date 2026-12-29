/-
The table's sines and cosines of `jπ/128`, `j ≤ 63`, as pairs (`tS_ok`, `tC_ok`), and `jπ/128` in a pair (`tA_ok`).
-/
module

public import Mathri.Special.F64.Wp
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.CR.AccTableData
import Mathri.Sin.F64.Table
import Mathri.F64.Exact
import Mathri.Real.PiBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real Mathri.Sin

set_option exponentiation.threshold 2000

/-- An entry of the table. -/
def tw (n : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (Mathri.Sin.F64.TableData.T.ws.getD n 0).toNat

/-- `sin(jπ/128)` and `cos(jπ/128)`. -/
def tS (j : ℕ) : Pair := (tw (4 * j), tw (4 * j + 1))
def tC (j : ℕ) : Pair := (tw (4 * j + 2), tw (4 * j + 3))

private theorem fr {j : ℕ} (hj : j ≤ 63) : 0 ≤ (j : ℝ) * Real.pi / 128 ∧ (j : ℝ) * Real.pi / 128 ≤ Real.pi / 2 - 1 / 128 * Real.pi := by
  have : (j : ℝ) ≤ 63 := by exact_mod_cast hj
  have := mul_le_mul_of_nonneg_right this Real.pi_pos.le
  exact ⟨by positivity, by linarith only [this]⟩

private theorem half {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ 64) : 1 / 64 ≤ Real.sin (j * Real.pi / 128) := by
  have a : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have b : (j : ℝ) ≤ 64 := by exact_mod_cast hj
  have p := Real.pi_pos
  have b' := mul_le_mul_of_nonneg_right b p.le
  have := Real.mul_le_sin (x := j * Real.pi / 128) (by positivity) (by linarith only [b'])
  refine le_trans ?_ this
  rw [show 2 / Real.pi * (j * Real.pi / 128) = j / 64 by field_simp; norm_num]
  linarith only [a]

theorem cos_ge {j : ℕ} (hj : j ≤ 63) : 1 / 64 ≤ Real.cos (j * Real.pi / 128) := by
  have := half (j := 64 - j) (by omega) (by omega)
  rw [Nat.cast_sub (by omega)] at this
  rwa [← Real.sin_pi_div_two_sub, show Real.pi / 2 - j * Real.pi / 128 = ((64 : ℕ) - (j : ℝ)) * Real.pi / 128 by push_cast; ring]

private theorem ent {j : ℕ} (hj : j ≤ 63) : (Fin64 (tw (4 * j)) ∧ Fin64 (tw (4 * j + 1)) ∧ Fin64 (tw (4 * j + 2)) ∧ Fin64 (tw (4 * j + 3))) ∧
    SinOK (val (tw (4 * j))) (val (tw (4 * j + 1))) (Real.sin (j * Real.pi / 128)) ∧ CosOK (val (tw (4 * j + 2))) (val (tw (4 * j + 3))) (Real.cos (j * Real.pi / 128)) ∧
    |val (tw (4 * j)) + val (tw (4 * j + 1)) - Real.sin (j * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.sin (j * Real.pi / 128)| ∧
      |val (tw (4 * j + 2)) + val (tw (4 * j + 3)) - Real.cos (j * Real.pi / 128)| ≤ 1 / 2 ^ 100 := by
  have T := Mathri.Sin.F64.TableData.T_ok
  obtain ⟨f, a, c⟩ := d1Tab_spec T (i := j) (by omega)
  obtain ⟨x, y⟩ := D1Tab.entriesCR T d1TabCR_ok (i := j) (by omega)
  rw [← (D1Tab.decodes_all T (n := 4 * j) (by omega)).2, ← (D1Tab.decodes_all T (n := 4 * j + 1) (by omega)).2] at x
  rw [← (D1Tab.decodes_all T (n := 4 * j + 2) (by omega)).2, ← (D1Tab.decodes_all T (n := 4 * j + 3) (by omega)).2] at y
  exact ⟨f, a, c, x, y⟩

theorem tS_ok {j : ℕ} (hj : j ≤ 63) : Wp 1 3 7 (tS j) (Real.sin (j * Real.pi / 128)) := by
  obtain ⟨⟨f1, f2, -, -⟩, ⟨-, a2, -, -⟩, -, e, -⟩ := ent hj
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, abs_zero, mul_zero, sub_zero, abs_nonpos_iff] at e ⊢
    have z : val (tw (4 * 0)) = 0 := by
      have := of_decodes (w := 0) (q := 0) (by decide +kernel); push_cast at this; exact this.2
    rw [show 4 * 0 = 0 from rfl] at z
    exact wp_zero f1 f2 z (by change val (tw (0 + 1)) = 0; linarith only [z, e])
  · have s := half h1 (by omega)
    have s1 := Real.sin_le_one (j * Real.pi / 128)
    have sp : |Real.sin (j * Real.pi / 128)| = Real.sin (j * Real.pi / 128) := abs_of_pos (by linarith only [s])
    refine ⟨f1, f2, .inr (by rw [sp]; exact le_trans (by norm_num) s), by rw [sp]; exact s1.trans (by norm_num), ?_, e⟩
    rw [sp] at e ⊢
    have t := abs_sub (val (tw (4 * j)) + val (tw (4 * j + 1)) - Real.sin (j * Real.pi / 128)) (val (tw (4 * j + 1)))
    have t' := abs_add_le (val (tw (4 * j)) + val (tw (4 * j + 1)) - Real.sin (j * Real.pi / 128) - val (tw (4 * j + 1))) (Real.sin (j * Real.pi / 128))
    rw [show val (tw (4 * j)) + val (tw (4 * j + 1)) - Real.sin (j * Real.pi / 128) - val (tw (4 * j + 1)) + Real.sin (j * Real.pi / 128) = val (tw (4 * j)) by ring, sp] at t'
    change |val (tw (4 * j + 1))| ≤ _
    linarith only [t, t', e, a2, s]

theorem tC_ok {j : ℕ} (hj : j ≤ 63) : Wp 64 128 7 (tC j) (Real.cos (j * Real.pi / 128)) := by
  obtain ⟨⟨-, -, f1, f2⟩, -, ⟨-, a2, -, -⟩, -, e⟩ := ent hj
  have s := cos_ge hj
  have s1 := Real.cos_le_one (j * Real.pi / 128)
  have sp : |Real.cos (j * Real.pi / 128)| = Real.cos (j * Real.pi / 128) := abs_of_pos (by linarith only [s])
  refine ⟨f1, f2, .inr (by rw [sp]; exact le_trans (by norm_num) s), by rw [sp]; exact s1.trans (by norm_num), ?_, ?_⟩ <;> rw [sp]
  · refine a2.trans ?_; linarith only [s]
  · refine e.trans ?_; linarith only [s]

/-- `jπ/128`, `J = j`. -/
def tA (J : Binary64) : Pair := (J * d64 0x3f9921fb54442d00, J * d64 0x3c98469898cc5170)

theorem tA_ok {j : ℕ} (hj : j ≤ 63) {J : Binary64} (fJ : Fin64 J) (vJ : val J = j) : Wp 2 64 7 (tA J) (j * Real.pi / 128) := by
  have h1 := of_decodes (w := 0x3f9921fb54442d00) (q := 27633741218861 / 1125899906842624) (by decide +kernel)
  have h2 := of_decodes (w := 0x3c98469898cc5170) (q := 427063790847255 / 5070602400912917605986812821504) (by decide +kernel)
  obtain ⟨f1, v1⟩ := h1
  obtain ⟨f2, v2⟩ := h2
  push_cast at v1 v2
  have j0 : (0 : ℝ) ≤ j := by positivity
  have j1 : (j : ℝ) ≤ 63 := by exact_mod_cast hj
  have p3 := Real.pi_gt_three
  have aj : |(j : ℝ) * Real.pi / 128| = j * Real.pi / 128 := abs_of_nonneg (by positivity)
  obtain ⟨g1, w1, -⟩ := op_mul fJ f1 (by rw [vJ, v1, abs_of_nonneg (by positivity)]; exact (mul_le_mul_of_nonneg_right j1 (by norm_num)).trans (by norm_num))
  have w1 : val (J * d64 0x3f9921fb54442d00) = j * (27633741218861 / 1125899906842624) := by
    rw [w1, vJ, v1]
    refine roundAt_of_onGrid ?_
    have := onGrid_of_int ((j : ℤ) * 27633741218861) (-50) (by rw [abs_of_nonneg (by positivity)]; norm_num; omega) (by norm_num)
    push_cast at this
    norm_num at this ⊢
    convert this using 1; ring
  obtain ⟨g2, e2, w2⟩ := op_mul fJ f2 (by rw [vJ, v2, abs_of_nonneg (by positivity)]; exact (mul_le_mul_of_nonneg_right j1 (by norm_num)).trans (by norm_num))
  have pi : |27633741218861 / 1125899906842624 + 427063790847255 / 5070602400912917605986812821504 - Real.pi / 128| ≤ 1 / 2 ^ 108 := by
    have p1 := piLo270_lt
    have p2 := lt_piHi270
    unfold piLo270 at p1
    unfold piHi270 at p2
    push_cast at p1 p2
    norm_num at p1 p2
    rw [abs_le]; norm_num
    constructor <;> linarith only [p1, p2]
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rw [vJ] at e2
    simp only [Nat.cast_zero, zero_mul, zero_div] at e2 w1 ⊢
    exact wp_zero g1 g2 w1 (e2.trans (roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))))
  have h : (1 : ℝ) ≤ j := by exact_mod_cast h
  rw [vJ, v2] at w2
  rw [abs_of_nonneg (show (0 : ℝ) ≤ j * (427063790847255 / 5070602400912917605986812821504) by positivity)] at w2
  refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
  · right
    rw [aj]
    have := mul_le_mul h p3.le (by norm_num) j0
    linarith only [this]
  · rw [aj]
    have := mul_le_mul j1 Real.pi_le_four Real.pi_pos.le (by norm_num)
    linarith only [this]
  · rw [aj]
    change |val (J * d64 0x3c98469898cc5170)| ≤ _
    have := abs_add_le (val (J * d64 0x3c98469898cc5170) - j * (427063790847255 / 5070602400912917605986812821504)) (j * (427063790847255 / 5070602400912917605986812821504))
    rw [sub_add_cancel, abs_of_nonneg (show (0 : ℝ) ≤ j * (427063790847255 / 5070602400912917605986812821504) by positivity)] at this
    have q3 := mul_le_mul_of_nonneg_left p3.le j0
    norm_num at this w2 q3 ⊢
    linarith only [this, w2, q3, h]
  · rw [aj]
    change |val (J * d64 0x3f9921fb54442d00) + val (J * d64 0x3c98469898cc5170) - _| ≤ _
    have a := abs_add_le (val (J * d64 0x3c98469898cc5170) - j * (427063790847255 / 5070602400912917605986812821504))
      (j * (27633741218861 / 1125899906842624 + 427063790847255 / 5070602400912917605986812821504 - Real.pi / 128))
    have q := mul_le_mul_of_nonneg_left pi j0
    rw [abs_mul (j : ℝ), abs_of_nonneg j0] at a
    rw [w1, show ∀ t : ℝ, j * (27633741218861 / 1125899906842624) + t - j * Real.pi / 128 = t - j * (427063790847255 / 5070602400912917605986812821504) +
      j * (27633741218861 / 1125899906842624 + 427063790847255 / 5070602400912917605986812821504 - Real.pi / 128) by intro t; ring]
    have q3 := mul_le_mul_of_nonneg_left p3.le j0
    refine a.trans ?_
    norm_num at q w2 q3 ⊢
    linarith only [q, w2, q3, h]

end Mathri.Special.Ellint3.F64
