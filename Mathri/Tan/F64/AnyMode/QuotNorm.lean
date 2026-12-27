/-
The errors of the operations of `Mathri.Tan.qtDD` in any mode: each as a relative error (`qt_rel`),
and the renormalisation of a double-double (`qt_norm`).
-/
module

public import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Relative from `2u·|z| + 2η`, the underflow term put beside `M`. -/
theorem qt_rel {x z M : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) (hM : 1 / 2 ^ 300 ≤ M) :
    |x - z| ≤ 1 / 2 ^ 51 * |z| + 1 / 2 ^ 150 * M := by
  have h1 : 2 * η ≤ 1 / 2 ^ 150 * (1 / 2 ^ 300) := by unfold η; norm_num
  have h2 := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 150)
  have h3 : 2 * u * |z| ≤ 1 / 2 ^ 51 * |z| := by
    rw [u_eq]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  exact h.trans (add_le_add h3 (h1.trans h2))

/-- The quotient of `h + l ≈ s` and its renormalisation: `N = RM(h + l)` and `e = (h + l) - N` once
rounded. -/
theorem qt_norm (m : Mode) {h l : Binary64} {s : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hs0 : 1 / 2 ^ 70 ≤ |s|) (hs1 : |s| ≤ 1)
    (he : |val h + val l - s| ≤ 336 / 2 ^ 69 * |s|) (hl : |val l| ≤ 1 / 4000 * |s|) :
    Fin64 (ExecFloat.Binary.add h l m) ∧
      Fin64 (ExecFloat.Binary.sub l (ExecFloat.Binary.sub (ExecFloat.Binary.add h l m) h m) m) ∧
      |val (ExecFloat.Binary.add h l m) - (val h + val l)| ≤ 1 / 2 ^ 51 * |val h + val l| ∧
      |val (ExecFloat.Binary.sub l (ExecFloat.Binary.sub (ExecFloat.Binary.add h l m) h m) m) -
          (val h + val l - val (ExecFloat.Binary.add h l m))| ≤
        1 / 2 ^ 101 * |val h + val l| ∧
      999 / 1000 * |s| ≤ |val h + val l| ∧ |val h + val l| ≤ 1001 / 1000 * |s| := by
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hs : (0 : ℝ) < |s| := lt_of_lt_of_le (by norm_num) hs0
  have d := abs_le_of_sub he
  have hVlo : 999 / 1000 * |s| ≤ |val h + val l| := by
    have := abs_sub_abs_le_abs_sub s (val h + val l)
    rw [abs_sub_comm] at this
    linarith only [this, he, hs]
  have hVhi : |val h + val l| ≤ 1001 / 1000 * |s| := by linarith only [d, hs]
  have hhlo : 998 / 1000 * |s| ≤ |val h| := by
    have := abs_sub_abs_le_abs_sub (val h + val l) (val l)
    rw [add_sub_cancel_right] at this
    have h2 := abs_sub_abs_le_abs_sub (val h + val l) (val h)
    rw [add_sub_cancel_left] at h2
    linarith only [h2, hVlo, hl, hs]
  have hhhi : |val h| ≤ 1002 / 1000 * |s| := by
    have := abs_sub (val h + val l) (val l)
    rw [add_sub_cancel_right] at this
    linarith only [this, hVhi, hl, hs]
  obtain ⟨fN, vN⟩ := addM_spec m fh fl (by linarith only [hVhi, hs1, big])
  have eN := roundAtM_err m (val h + val l)
  rw [← vN] at eN
  have eN' : |val (ExecFloat.Binary.add h l m) - (val h + val l)| ≤
      1 / 2 ^ 51 * |val h + val l| := by
    have h1 : 2 * η ≤ 1 / 2 ^ 500 := by unfold η; norm_num
    have h2 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 100 * |val h + val l| := by
      have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 100 * (999 / 1000 * (1 / 2 ^ 70)) := by norm_num
      exact this.trans (by linarith only [hVlo, hs0])
    rw [u_eq] at eN
    linarith only [eN, h1, h2, abs_nonneg (val h + val l)]
  have bN := abs_le_of_sub eN'
  have g : OnGrid (val (ExecFloat.Binary.add h l m) - val h) := by
    have h1 := f2s_first_onGrid m (onGrid_val fh) (onGrid_val fl)
      (by linarith only [hl, hhlo, hs]) (le_trans (b := 998 / 1000 * (1 / 2 ^ 70)) (by
        rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num]; norm_num)
        (by linarith only [hhlo, hs0]))
    have := onGrid_neg h1
    rwa [neg_sub, ← vN] at this
  obtain ⟨fd, vd⟩ := subM_exact m fN fh (by
    refine (abs_sub _ _).trans ?_; linarith only [bN, hVhi, hhhi, hs1, big]) g
  have e3 : val l - val (ExecFloat.Binary.sub (ExecFloat.Binary.add h l m) h m) =
      val h + val l - val (ExecFloat.Binary.add h l m) := by rw [vd]; ring
  have be : |val h + val l - val (ExecFloat.Binary.add h l m)| ≤ 1 / 2 ^ 51 * |val h + val l| := by
    rw [abs_sub_comm]; exact eN'
  obtain ⟨fe, ve⟩ := subM_spec m fl fd (by rw [e3]; linarith only [be, hVhi, hs1, big])
  rw [e3] at ve
  have ee := roundAtM_err m (val h + val l - val (ExecFloat.Binary.add h l m))
  rw [← ve] at ee
  refine ⟨fN, fe, eN', ?_, hVlo, hVhi⟩
  have h1 : 2 * η ≤ 1 / 2 ^ 500 := by unfold η; norm_num
  have h2 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 110 * |val h + val l| := by
    have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 110 * (999 / 1000 * (1 / 2 ^ 70)) := by norm_num
    exact this.trans (by linarith only [hVlo, hs0])
  rw [u_eq] at ee
  linarith only [ee, be, h1, h2, abs_nonneg (val h + val l)]

end Mathri.Tan
