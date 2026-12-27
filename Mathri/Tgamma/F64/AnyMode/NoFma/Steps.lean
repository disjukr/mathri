/-
One `a·w + b` without FMA in any rounding mode against the ideals (`node`), and the Fast2Sum
(`f2sM_spec`), for the quick kernel of the binary64 `tgamma`.
-/
module

public import Mathri.Lgamma.F64.QuickCheck
public import Mathri.F64.ProdM
public import Mathri.F64.ModeDD
public import Mathri.F64.TwoProdM

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Lgamma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The first component and what it lacks of `a + b`, `|b| ≤ |a|`. -/
def f2sM (m : Mode) (a b : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.add a b m
  (s, ExecFloat.Binary.sub b (ExecFloat.Binary.sub s a m) m)

/-- A cell at `z`, without FMA in the mode `m`. -/
def qCellM (m : Mode) (ws : List Nat) (z : Binary64) : Binary64 × Binary64 :=
  let c (j : ℕ) := fw (ws.getD j 0)
  let z2 := ExecFloat.Binary.mul z z m
  let z4 := ExecFloat.Binary.mul z2 z2 m
  let q := maM m false
    (maM m false (c 12) z4
      (maM m false (maM m false (c 11) z (c 10)) z2 (maM m false (c 9) z (c 8)))) z4
    (maM m false (maM m false (c 7) z (c 6)) z2 (maM m false (c 5) z (c 4)))
  let a := maM m false z q (c 3)
  let p := ExecFloat.Binary.mul z (c 2) m
  let s := f2sM m (c 0) p
  (s.1, maM m false z a
    (ExecFloat.Binary.add (ExecFloat.Binary.add s.2 (dkPM m z (c 2) p) m) (c 1) m))

/-! ## One step -/

/-- **`a·w + b`** against `A·W + B`, the inputs being close to the ideals. -/
theorem node (m : Mode) {a w b : Binary64} {A W B Ma Mw Mb ea ew eb : ℝ} (fa : Fin64 a)
    (fw' : Fin64 w) (fb : Fin64 b) (hA : |A| ≤ Ma) (hW : |W| ≤ Mw) (hB : |B| ≤ Mb)
    (ha : |val a - A| ≤ ea) (hw : |val w - W| ≤ ew) (hb : |val b - B| ≤ eb)
    (la : ea ≤ 1) (lw : ew ≤ 1) (lb : eb ≤ 1) (ua : Ma ≤ 2 ^ 29) (uw : Mw ≤ 2 ^ 29) (ub : Mb ≤ 2 ^ 29) :
    Fin64 (maM m false a w b) ∧
      |val (maM m false a w b) - (A * W + B)| ≤
        (1 + 3 / 2 ^ 52) * (ea * (Mw + ew) + Ma * ew + eb) +
          (2001 / 1000 * (Ma * Mw) + Mb) / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |A * W + B| ≤ Ma * Mw + Mb := by
  have Ma0 : 0 ≤ Ma := (abs_nonneg _).trans hA
  have Mw0 : 0 ≤ Mw := (abs_nonneg _).trans hW
  have ea0 : 0 ≤ ea := (abs_nonneg _).trans ha
  have ew0 : 0 ≤ ew := (abs_nonneg _).trans hw
  have av : |val a| ≤ Ma + ea := by have := abs_le_of_sub ha; linarith only [this, hA]
  have wv : |val w| ≤ Mw + ew := by have := abs_le_of_sub hw; linarith only [this, hW]
  have bv : |val b| ≤ Mb + eb := by have := abs_le_of_sub hb; linarith only [this, hB]
  have hs : 4 * ((Ma + ea) * (Mw + ew)) + (Mb + eb) ≤ 2 ^ 63 := by
    have h1 := mul_le_mul (show Ma + ea ≤ 2 ^ 30 by linarith only [ua, la, show (1 : ℝ) ≤ 2 ^ 29 by norm_num])
      (show Mw + ew ≤ 2 ^ 30 by linarith only [uw, lw, show (1 : ℝ) ≤ 2 ^ 29 by norm_num])
      (add_nonneg Mw0 ew0) (by positivity)
    have n : 4 * ((2 : ℝ) ^ 30 * 2 ^ 30) + 2 ^ 30 ≤ 2 ^ 63 := by norm_num
    linarith only [h1, n, ub, lb, show (1 : ℝ) + 2 ^ 29 ≤ 2 ^ 30 by norm_num]
  obtain ⟨f, e, -⟩ := maM_err m false fa fw' fb av wv bv hs
  have AW : |A * W| ≤ Ma * Mw := by rw [abs_mul]; exact mul_le_mul hA hW (abs_nonneg _) Ma0
  have s0 : |A * W + B| ≤ Ma * Mw + Mb := (abs_add_le _ _).trans (add_le_add AW hB)
  refine ⟨f, ?_, s0⟩
  have d : |val a * val w - A * W| ≤ ea * (Mw + ew) + Ma * ew := by
    rw [show val a * val w - A * W = (val a - A) * val w + A * (val w - W) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul ha wv (abs_nonneg _) ea0
    · rw [abs_mul]; exact mul_le_mul hA hw (abs_nonneg _) Ma0
  set D := ea * (Mw + ew) + Ma * ew with hD
  have D0 : 0 ≤ D := (abs_nonneg _).trans d
  have eb0 : 0 ≤ eb := (abs_nonneg _).trans hb
  have P : |val a * val w| ≤ Ma * Mw + D := by
    have h1 := abs_le_of_sub d; linarith only [h1, AW]
  have S : |val a * val w + val b| ≤ Ma * Mw + D + (Mb + eb) := (abs_add_le _ _).trans (add_le_add P bv)
  have t : |val (maM m false a w b) - (A * W + B)| ≤
      |val (maM m false a w b) - (val a * val w + val b)| + D + eb := by
    rw [show val (maM m false a w b) - (A * W + B) =
      (val (maM m false a w b) - (val a * val w + val b)) + (val a * val w - A * W) + (val b - B)
      by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl d)) hb)
  have h1 := mul_le_mul_of_nonneg_left S (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
  have h2 := mul_le_mul_of_nonneg_left P (show (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 by positivity)
  have m1 := mul_nonneg D0 (show (0 : ℝ) ≤ 3 / 2 ^ 52 - 1 / 2 ^ 52 - 1001 / 1000 / 2 ^ 52 by norm_num)
  have m2 := mul_nonneg eb0 (show (0 : ℝ) ≤ 3 / 2 ^ 52 - 1 / 2 ^ 52 by norm_num)
  linarith only [t, e, h1, h2, m1, m2]

/-! ## The Fast2Sum -/

/-- `f2sM` of `c` and a smaller `p`. -/
theorem f2sM_spec (m : Mode) {c p : Binary64} (fc : Fin64 c) (fp : Fin64 p) (hc : |val c| ≤ 2 ^ 63)
    (h : |val p| ≤ |val c|) (h0 : 1 / 2 ^ 900 ≤ |val c|) :
    Fin64 (f2sM m c p).1 ∧ Fin64 (f2sM m c p).2 ∧
      |val (f2sM m c p).1 - (val c + val p)| ≤ 1 / 2 ^ 52 * |val c + val p| + 1 / 2 ^ 1000 ∧
      |val (f2sM m c p).2| ≤ 1 / 2 ^ 51 * |val c + val p| + 1 / 2 ^ 998 ∧
      |val (f2sM m c p).1 + val (f2sM m c p).2 - (val c + val p)| ≤
        1 / 2 ^ 103 * |val c + val p| + 1 / 2 ^ 999 := by
  have hp : |val p| ≤ 2 ^ 63 := h.trans hc
  have s0 := abs_add_le (val c) (val p)
  have big : (2 : ℝ) ^ 63 + 2 ^ 63 ≤ 2 ^ 68 := by norm_num
  have big' : (2 : ℝ) ^ 68 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 68 = 2 ^ (68 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have e0 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  obtain ⟨fs, es⟩ := addM_err m fc fp ((s0.trans (add_le_add hc hp)).trans (big.trans big'))
  obtain ⟨-, vs⟩ := addM_spec m fc fp ((s0.trans (add_le_add hc hp)).trans (big.trans big'))
  rw [u0] at es
  set s := ExecFloat.Binary.add c p m with hs
  have es' : |val s - (val c + val p)| ≤ 1 / 2 ^ 52 * |val c + val p| + 1 / 2 ^ 1000 := by
    linarith only [es, e0]
  have g := f2s_first_onGrid m (onGrid_val fc) (onGrid_val fp) h
    (by rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num]
        exact le_trans (by norm_num) h0)
  rw [← vs] at g
  have g' : OnGrid (val s - val c) := by
    rw [show val s - val c = -(val c - val s) by ring]; exact onGrid_neg g
  have hsm : |val s| ≤ 2 ^ 65 := by
    have h1 := abs_le_of_sub es'
    have h2 := s0.trans (add_le_add hc hp)
    have n : (2 : ℝ) ^ 63 + 2 ^ 63 + 1 / 2 ^ 52 * (2 ^ 63 + 2 ^ 63) + 1 / 2 ^ 1000 ≤ 2 ^ 65 := by
      norm_num
    linarith only [h1, h2, n]
  have d1 : |val s - val c| ≤ 2 ^ 66 := by
    have n : (2 : ℝ) ^ 65 + 2 ^ 63 ≤ 2 ^ 66 := by norm_num
    linarith only [abs_sub (val s) (val c), hsm, hc, n]
  have n53 : (2 : ℝ) ^ 66 ≤ 2 ^ 68 := by norm_num
  obtain ⟨ft, vt⟩ := subM_exact m fs fc (d1.trans (n53.trans big')) g'
  set t := ExecFloat.Binary.sub s c m with ht
  have d2 : val p - val t = -(val s - (val c + val p)) := by rw [vt]; ring
  have n0 : 1 / 2 ^ 52 * |val c + val p| ≤ |val c + val p| :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1) (abs_nonneg _))
      (le_of_eq (one_mul _))
  have d3 : |val p - val t| ≤ 1 / 2 ^ 52 * |val c + val p| + 1 / 2 ^ 1000 := by
    rw [d2, abs_neg]; exact es'
  have d4 : |val p - val t| ≤ 2 ^ 68 := by
    have h2 := s0.trans (add_le_add hc hp)
    have n : (2 : ℝ) ^ 63 + 2 ^ 63 + 1 / 2 ^ 1000 ≤ 2 ^ 68 := by norm_num
    linarith only [d3, n0, h2, n]
  obtain ⟨fe, ee⟩ := subM_err m fp ft (d4.trans big')
  rw [u0] at ee
  set e := ExecFloat.Binary.sub p t m with he
  have eb : |val e| ≤ 1 / 2 ^ 51 * |val c + val p| + 1 / 2 ^ 998 := by
    have h1 := abs_le_of_sub ee
    have h2 := mul_le_mul_of_nonneg_left d3 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 52 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 998 := by
      norm_num
    have m1 := mul_nonneg (abs_nonneg (val c + val p))
      (show (0 : ℝ) ≤ 1 / 2 ^ 51 - 1 / 2 ^ 52 - 1 / 2 ^ 104 by norm_num)
    linarith only [h1, h2, d3, e0, n, m1]
  refine ⟨fs, fe, es', eb, ?_⟩
  change |val s + val e - _| ≤ _
  have e2 : val s + val e - (val c + val p) = val e - (val p - val t) := by rw [vt]; ring
  rw [e2]
  have h2 := mul_le_mul_of_nonneg_left d3 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
  have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 999 := by norm_num
  have m1 := mul_nonneg (abs_nonneg (val c + val p))
    (show (0 : ℝ) ≤ 1 / 2 ^ 103 - 1 / 2 ^ 104 by norm_num)
  linarith only [ee, h2, e0, n, m1]

end Mathri.Tgamma.F64.AnyMode.NoFma
