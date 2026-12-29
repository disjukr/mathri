/-
More parts of the binary64 `K₀`, `K₁`, `K₂` near 0 (`Mathri.Special.BesselK.F64.Near`): `m = log x - gK` (`lgM_spec`),
`m·A + B` (`polM_spec`), and `1/x`, `2/x²` as pairs (`rcp_spec`, `sq2_spec`).
-/
module

public import Mathri.Special.BesselK.F64.NearErr
import Mathri.Special.BesselK.Const
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Next
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (wOne)

set_option exponentiation.threshold 2000

/-! ## The constants -/

theorem gK_near : 1159 / 10000 ≤ gK ∧ gK ≤ 1160 / 10000 ∧ |val (d64 wGH) + val (d64 wGL) - gK| ≤ 1 / 2 ^ 105 ∧
    Fin64 (d64 wGH) ∧ Fin64 (d64 wGL) ∧ |val (d64 wGL)| ≤ 1 / 2 ^ 61 ∧ 0 ≤ val (d64 wGH) ∧ val (d64 wGH) ≤ 1160 / 10000 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wGH) (q := 4176873045757785 / 2 ^ 55) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wGL) (q := 7846758421629569 / 2 ^ 114) (by decide +kernel)
  have v1 : val (d64 wGH) = _ := v1
  have v2 : val (d64 wGL) = _ := v2
  have h := abs_le.1 (show |2 ^ 280 * gK - (Const.G.m : ℝ)| ≤ (Const.G.r : ℝ) from Const.G_ok)
  have em : (Const.G.m : ℝ) = 225216549098177875729986693269671367283685613751388234819840936561245585309305498908 := by
    simp only [Const.G]; norm_num
  have er : (Const.G.r : ℝ) = 16777216 := by simp only [Const.G]; norm_num
  rw [em, er] at h
  rw [v1, v2]
  push_cast
  refine ⟨?_, ?_, ?_, f1, f2, ?_, by positivity, by norm_num⟩
  · norm_num at h ⊢; linarith only [h.1]
  · norm_num at h ⊢; linarith only [h.2]
  · rw [abs_le]; norm_num at h ⊢; constructor <;> linarith only [h.1, h.2]
  · rw [abs_of_pos (by positivity)]; norm_num

theorem one_ok : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wOne) = _ from v]; push_cast; rfl⟩

/-! ## The logarithm -/

/-- A double below 1. -/
theorem below_one {x : Binary64} (fx : Fin64 x) (h : val x < 1) : val x ≤ 1 - 1 / 2 ^ 53 := by
  by_contra hc
  have hc := not_le.1 hc
  have g : OnGrid (1 - 1 / 2 ^ 53 : ℝ) := by
    have := onGrid_of_int (2 ^ 53 - 1) (-53) (by norm_num) (by norm_num)
    have e : ((2 ^ 53 - 1 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) = 1 - 1 / 2 ^ 53 := by push_cast; norm_num
    rwa [e] at this
  have hs := next_ge (E := -1) g (by norm_num) (onGrid_val fx) hc
  norm_num at hs; linarith only [hs, h]

theorem log_far {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 - 1 / 2 ^ 53) : 1 / 2 ^ 53 ≤ |Real.log x| := by
  have := Real.log_le_sub_one_of_pos h0
  rw [abs_of_nonpos (by linarith only [this, h1, (by positivity : (0 : ℝ) < 1 / 2 ^ 53)])]; linarith only [this, h1]

/-- `|log x| ≤ |m| ≤ 710`. -/
theorem m_size {x : ℝ} (h0 : 2 ^ (-1022 : ℤ) ≤ x) (h1 : x ≤ 1) : |Real.log x| ≤ |Real.log x - gK| ∧ |Real.log x - gK| ≤ 710 ∧
    1159 / 10000 ≤ |Real.log x - gK| ∧ |Real.log x - gK| = -(Real.log x - gK) := by
  obtain ⟨g0, g1, -⟩ := gK_near
  have p : (0 : ℝ) < 2 ^ (-1022 : ℤ) := two_zpow_pos _
  have a := Real.log_le_log p h0
  rw [Real.log_zpow] at a
  have b := Mathri.Real.log2_lt
  have c := Real.log_nonpos (p.le.trans h0) h1
  have e : |Real.log x - gK| = -(Real.log x - gK) := abs_of_nonpos (by linarith only [c, g0])
  rw [e, abs_of_nonpos c]
  push_cast at a
  refine ⟨by linarith only [g0], by linarith only [a, b, g1], by linarith only [c, g0], rfl⟩

/-- **`m`.** -/
theorem lgM_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x < 1) :
    Fin64 (lgM b W x) ∧
      |val (lgM b W x) - (Real.log (val x) - gK)| ≤ (65 / 64 * |Real.log (val x) - gK| + 3 / 25) / 2 ^ 53 := by
  obtain ⟨m1, m2, m3, -⟩ := m_size h0 h1.le
  obtain ⟨-, g1, gg, fG, -, gl, G0, G1⟩ := gK_near
  obtain ⟨f1, f2, e, d⟩ := lnPair_near b hI fx h0 (log_far ((two_zpow_pos _).trans_le h0) (below_one fx h1))
  unfold lgM
  set h := lnPair b W x
  set ℓ := Real.log (val x)
  have l0 := abs_nonneg ℓ
  have big : (2000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have k0 := abs_sub (val h.2) (val (d64 wGH))
  rw [abs_of_nonneg G0] at k0
  obtain ⟨f3, -, e3⟩ := op_sub f2 fG (k0.trans (le_trans (by norm_num at d G1 ⊢; linarith only [d, G1, m1, m2]) big))
  have k2 : |val h.1 + val (h.2 - d64 wGH) - (ℓ - gK)| ≤ 1 / 2 ^ 53 * |val h.2 - val (d64 wGH)| + 1 / 2 ^ 1000 + |ℓ| / 2 ^ 61 +
      (1 / 2 ^ 61 + 1 / 2 ^ 105) := by
    have t1 := abs_le.1 e3; have t := abs_le.1 e; have t3 := abs_le.1 gg; have t4 := abs_le.1 gl
    rw [abs_le]; constructor <;> linarith only [t1.1, t1.2, t.1, t.2, t3.1, t3.2, t4.1, t4.2]
  have k2' := abs_le_of_sub k2
  obtain ⟨f4, -, e4⟩ := op_add f1 f3 (k2'.trans (le_trans (by norm_num at m2 m1 k0 d G1 ti ⊢; linarith only [m2, m1, k0, d, G1, ti]) big))
  refine ⟨f4, ?_⟩
  rw [show val (h.1 + (h.2 - d64 wGH)) - (ℓ - gK) = (val (h.1 + (h.2 - d64 wGH)) - (val h.1 + val (h.2 - d64 wGH))) +
    (val h.1 + val (h.2 - d64 wGH) - (ℓ - gK)) by ring]
  refine (abs_add_le _ _).trans ?_
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  norm_num at k0 k2 k2' e4 ti m3 d G1 ⊢
  linarith only [k0, k2, k2', e4, ti, m1, m3, d, G1]

/-! ## `m·A + B` -/

private theorem pol_real {m M A B m' A' B' w a c ea ec : ℝ} (hM : |m| = M) (M0 : 1 / 10 ≤ M) (hm : |m' - m| ≤ (65 / 64 * M + 3 / 25) / 2 ^ 53)
    (hA : |A' - A| ≤ ea / 2 ^ 63) (hB : |B' - B| ≤ ec / 2 ^ 63) (hA0 : |A| ≤ a) (hB0 : |B| ≤ c) (a1 : a ≤ 1) (ea1 : ea ≤ 2048)
    (ec1 : ec ≤ 2048) (hw : |w - (m' * A' + B')| ≤ |m' * A' + B'| / 2 ^ 53 + |m' * A'| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + 1 / 2 ^ 998) :
    |w - (m * A + B)| ≤ (M * (ea + 3088 * a + 1) + (ec + 1024 * c + 123 * a + 1)) / 2 ^ 63 := by
  have a0 := (abs_nonneg _).trans hA0
  have c0 := (abs_nonneg _).trans hB0
  have ea0 : 0 ≤ ea / 2 ^ 63 := (abs_nonneg _).trans hA
  have M0' : 0 ≤ M := by linarith only [M0]
  have ti : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t1 : |m' * A' - m * A| ≤ M * (ea / 2 ^ 63 + 65 / 64 / 2 ^ 53 * a + 1 / 2 ^ 90) + 3 / 25 / 2 ^ 53 * a := by
    rw [show m' * A' - m * A = m * (A' - A) + (m' - m) * A + (m' - m) * (A' - A) by ring]
    have u1 : |m * (A' - A)| ≤ M * (ea / 2 ^ 63) := by rw [abs_mul, hM]; exact mul_le_mul_of_nonneg_left hA M0'
    have u2 : |(m' - m) * A| ≤ (65 / 64 * M + 3 / 25) / 2 ^ 53 * a := by rw [abs_mul]; exact mul_le_mul hm hA0 (abs_nonneg _) (by positivity)
    have u3 : |(m' - m) * (A' - A)| ≤ (65 / 64 * M + 3 / 25) / 2 ^ 53 * (2048 / 2 ^ 63) := by
      rw [abs_mul]; exact mul_le_mul hm (hA.trans (div_le_div_of_nonneg_right ea1 (by positivity))) (abs_nonneg _) (by positivity)
    have v1 := abs_add_le (m * (A' - A) + (m' - m) * A) ((m' - m) * (A' - A))
    have v2 := abs_add_le (m * (A' - A)) ((m' - m) * A)
    norm_num [-abs_mul] at u3 ⊢; linarith only [u1, u2, u3, v1, v2, M0]
  have t2 : |m * A| ≤ M * a := by rw [abs_mul, hM]; exact mul_le_mul_of_nonneg_left hA0 M0'
  have t3 := abs_le_of_sub t1
  have t4 := abs_add_le (m' * A') B'
  have t5 := abs_le_of_sub hB
  have Ma := mul_le_mul_of_nonneg_left a1 M0'
  have Me := mul_le_mul_of_nonneg_left ea1 M0'
  have Ma0 := mul_nonneg M0' a0
  rw [show w - (m * A + B) = (w - (m' * A' + B')) + (m' * A' - m * A) + (B' - B) by ring]
  have v1 := abs_add_le (w - (m' * A' + B') + (m' * A' - m * A)) (B' - B)
  have v2 := abs_add_le (w - (m' * A' + B')) (m' * A' - m * A)
  generalize (1 : ℝ) / 2 ^ 998 = η at *
  norm_num [-abs_mul] at t1 t3 t5 hw v1 v2 ti ⊢
  linarith only [t1, t2, t3, t4, t5, hw, v1, v2, ti, Ma, Me, Ma0, M0, hB, hB0, ec1, a1, a0]

/-- The error of `polM` in `2^-63`, over `|m|` and without. -/
def cM : ℕ → ℚ
  | 0 => 1557
  | 1 => 2091
  | _ => 1020
def cN : ℕ → ℚ
  | 0 => 1071
  | 1 => 603
  | _ => 441

/-- **`m·A + B`.** -/
theorem polM_spec (b : Bool) {n : ℕ} (hn : n ≤ 2) {z m' : Binary64} {s m : ℝ} (fz : Fin64 z) (vz : val z = Model.roundAt fmt s) (h0 : 0 ≤ s)
    (h1 : s ≤ (rS n : ℝ)) (fm : Fin64 m') (M0 : 1 / 10 ≤ |m|) (M1 : |m| ≤ 710) (hm : |val m' - m| ≤ (65 / 64 * |m| + 3 / 25) / 2 ^ 53) :
    Fin64 (polM b n m' z) ∧ |val (polM b n m' z) - (m * sA n s + sB n s)| ≤ (|m| * cM n + cN n) / 2 ^ 63 := by
  obtain ⟨⟨fA, eA', bA⟩, fB, eB', bB⟩ := pol_spec b hn fz vz h0 h1
  have q : (mA n : ℝ) ≤ 1 ∧ (mB n : ℝ) ≤ 1 ∧ (eA n : ℝ) ≤ 2048 ∧ (eB n : ℝ) ≤ 2048 ∧ (eA n : ℝ) + 3088 * mA n + 1 ≤ cM n ∧
      (eB n : ℝ) + 1024 * mB n + 123 * mA n + 1 ≤ cN n := by
    interval_cases n <;> simp only [mA, mB, eA, eB, cM, cN] <;> norm_num
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
  have a1 := abs_le_of_sub eA'
  have b1 := abs_le_of_sub eB'
  have m1 := abs_le_of_sub hm
  have b900 : (2000 : ℝ) ≤ 2 ^ 900 := by norm_num
  have a2 : |val (polA b n z)| ≤ 2 := by norm_num at a1 ⊢; linarith only [a1, bA, q1, q3]
  have b2 : |val (polB b n z)| ≤ 2 := by norm_num at b1 ⊢; linarith only [b1, bB, q2, q4]
  have m2 : |val m'| ≤ 1000 := by norm_num at m1 ⊢; linarith only [m1, M1]
  obtain ⟨f, e⟩ := ma_wide b fm fA fB (by
      rw [abs_mul]; exact (mul_le_mul m2 a2 (abs_nonneg _) (by norm_num)).trans (le_trans (by norm_num) b900))
    (b2.trans (le_trans (by norm_num) b900))
  refine ⟨f, (pol_real rfl M0 hm eA' eB' bA bB q1 q3 q4 e).trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left q5 (abs_nonneg _)) q6

end Mathri.Special.BesselK.F64
