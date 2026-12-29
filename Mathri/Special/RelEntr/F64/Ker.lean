/-
The kernel of `rel_entr` and `kl_div` on `x` and `y` in the middle of the range (`ker_spec`): a zero at
`x = y`, else a rounding of a real near the function.
-/
module

public import Mathri.Special.RelEntr.F64.Near
import Mathri.Special.RelEntr.F64.Arith
import Mathri.Special.RelEntr.F64.NearKl
import Mathri.Special.RelEntr.F64.Far
import Mathri.Special.RelEntr.F64.FarKl
import Mathri.F64.Exact
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem e484 : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by rw [zpow_neg, one_div]; norm_cast
private theorem e500 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_cast

private theorem mz {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x = 0 ∨ val y = 0) :
    Fin64 (x * y) ∧ val (x * y) = 0 := by
  have e : val x * val y = 0 := mul_eq_zero.2 h
  obtain ⟨f, v⟩ := mul_ok fx fy (by rw [e]; norm_num)
  exact ⟨f, by rw [v, e, roundAt_of_onGrid onGrid_zero]⟩

private theorem a0 {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : val x = 0) (hy : val y = 0) :
    Fin64 (x + y) ∧ val (x + y) = 0 := by
  have := add_ex fx fy (by rw [hx, hy, add_zero]; exact onGrid_zero) (by rw [hx, hy]; norm_num)
  rwa [hx, hy, add_zero] at this

private theorem s0 {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : val x = 0) (hy : val y = 0) :
    Fin64 (x - y) ∧ val (x - y) = 0 := by
  have := sub_ex fx fy (by rw [hx, hy, sub_zero]; exact onGrid_zero) (by rw [hx, hy]; norm_num)
  rwa [hx, hy, sub_zero] at this

private theorem ma0 (b : Bool) {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c)
    (h : val x = 0) (hc : val c = 0) : Fin64 (ma b x y c) ∧ val (ma b x y c) = 0 := by
  cases b
  · obtain ⟨f, v⟩ := mz fx fy (.inl h)
    exact a0 f fc v hc
  · have e : val x * val y + val c = 0 := by rw [h, hc, zero_mul, zero_add]
    have f : Fin64 (ExecFloat.Binary.fma x y c) := fma_fin fx fy fc (by rw [e, abs_zero]; exact (two_zpow_pos _).le)
    exact ⟨f, by rw [show ma true x y c = ExecFloat.Binary.fma x y c from rfl, fma_val f, e,
      roundAt_of_onGrid onGrid_zero]⟩

private theorem res0 (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : val x = 0) (hy : val y = 0) :
    Fin64 (res b x y (x * y)) ∧ val (res b x y (x * y)) = 0 := by
  obtain ⟨f, v⟩ := mz fx fy (.inl hx)
  cases b
  · obtain ⟨-, f2, v2, -⟩ := dkP_zero fx fy (by rw [hx, abs_zero]; positivity) (by rw [hy, abs_zero]; positivity) (.inl hx)
    simp only [res, Bool.false_eq_true, ite_false]
    exact ⟨f2, v2⟩
  · have := ma0 true fx fy (neg_fin f) hx (by rw [val_neg f, v, neg_zero])
    simp only [ma, ite_true] at this
    simp only [res, ite_true]
    exact this

/-- At `x = y`. -/
private theorem near_zero (k b : Bool) {x d : Binary64} (fx : Fin64 x) (fd : Fin64 d) (vd : val d = 0)
    (hX1 : 1 / 2 ^ 480 ≤ val x) (hX2 : val x ≤ 2 ^ 480) : Fin64 (nearK k b x d) ∧ val (nearK k b x d) = 0 := by
  have hX : 0 < val x := lt_of_lt_of_le (by positivity) hX1
  have e : val d / val x = 0 := by rw [vd, zero_div]
  have fw : Fin64 (d / x) := div_fin fd fx hX.ne' (by rw [e, abs_zero]; exact (two_zpow_pos _).le)
  have vw : val (d / x) = 0 := by rw [div_val fx fw, e, roundAt_of_onGrid onGrid_zero]
  obtain ⟨fp, vp⟩ := mz fd fw (.inl vd)
  obtain ⟨fq, eq⟩ := q13_spec b (w := d / x) (W := 0) fw (by simp) (by rw [vw]; simp)
  have fH : Fin64 (d64 wH) := (of_decodes (w := wH) (q := 1 / 2) (by decide +kernel)).1
  cases k
  · obtain ⟨f1, -⟩ : Fin64 (ma b (d / x) (q13 b (d / x)) (d64 wH)) ∧ True := by
      refine ⟨(ma_err b fw fq fH (by rw [vw, zero_mul, abs_zero]; positivity) ?_).1, trivial⟩
      have := (of_decodes (w := wH) (q := 1 / 2) (by decide +kernel)).2
      rw [show d64 wH = ExecFloat.Binary.ofNatBits wH from rfl, this]
      push_cast; rw [abs_of_pos (by norm_num)]; norm_num
    exact ma0 b fp f1 fd vp vd
  · obtain ⟨fe, ve⟩ := res0 b fd fw vd vw
    obtain ⟨fr, vr⟩ := res_zero b fw fx fd vw vd (by rw [e484, abs_of_pos hX]; exact le_trans (by norm_num) hX1)
      (by rw [e500, abs_of_pos hX]; exact hX2.trans (by norm_num))
    obtain ⟨f1, v1⟩ := mz fw fr (.inl vw)
    obtain ⟨f2, v2⟩ := s0 fe f1 ve v1
    obtain ⟨f3, v3⟩ := mz f2 fH (.inl v2)
    obtain ⟨f4, v4⟩ := mz fp fw (.inl vp)
    obtain ⟨f5, v5⟩ := ma0 b f4 fq f3 v4 v3
    obtain ⟨f6, v6⟩ := mz fp fH (.inl vp)
    exact a0 f6 f5 v6 v5

theorem absF_spec {d : Binary64} (fd : Fin64 d) : Fin64 (absF d) ∧ val (absF d) = |val d| := by
  have e : absF d = ExecFloat.Binary.abs d := by
    unfold absF
    rw [sp64_absW, ← toNatBits_abs64]; exact ExecFloat.Binary.ofNatBits_toNatBits _
  rw [e]; exact ⟨abs_fin fd, val_abs fd⟩

/-- Two numbers of the grid within a factor `2` are equal or `X·2^-55` apart. -/
private theorem gap {X Y : ℝ} (gX : OnGrid X) (gY : OnGrid Y) (hX : 1 / 2 ^ 428 ≤ X) (h : X ≤ 2 * Y)
    (hne : X ≠ Y) : X / 2 ^ 55 ≤ |X - Y| := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have Y0 : 0 < Y := by linarith only [h, X0]
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow X0 (one_lt_two (α := ℝ))
  replace hE1 : (2 : ℝ) ^ E ≤ X := hE1
  replace hE2 : X < (2 : ℝ) ^ (E + 1) := hE2
  have hE : -430 ≤ E := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-429 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-429 : ℤ) = 1 / 2 ^ 429 := by rw [zpow_neg, one_div]; norm_cast
    have h3 : (1 : ℝ) / 2 ^ 429 < 1 / 2 ^ 428 := by norm_num
    exact absurd (hX.trans_lt (hE2.trans_le (h1.trans h2.le))) (not_lt.2 h3.le)
  have p1 : (2 : ℝ) ^ E = 2 * 2 ^ (E - 1) := by
    rw [show E = 1 + (E - 1) by ring, zpow_add₀ (by norm_num), zpow_one]; congr 2; ring
  have p2 : (2 : ℝ) ^ (E + 1) = 4 * 2 ^ (E - 1) := by rw [zpow_add_one₀ (by norm_num), p1]; ring
  have p0 := two_zpow_pos (E - 1)
  obtain ⟨n, hn⟩ := exists_int_of_le gX (E - 1) (by rw [abs_of_pos X0]; linarith only [hE1, p1, p0])
  obtain ⟨m, hm⟩ := exists_int_of_le gY (E - 1) (by rw [abs_of_pos Y0]; linarith only [hE1, p1, h])
  have g0 := two_zpow_pos (E - 1 - 52)
  have p3 : (2 : ℝ) ^ (E - 1) = 2 ^ 52 * 2 ^ (E - 1 - 52) := by
    rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hnm : n ≠ m := fun hc => hne (by rw [hn, hm, hc])
  have h1 : (1 : ℝ) ≤ |(n : ℝ) - m| := by
    rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hnm)
  have h2 : |X - Y| = |(n : ℝ) - m| * 2 ^ (E - 1 - 52) := by
    rw [hn, hm, ← sub_mul, abs_mul, abs_of_pos g0]
  have h3 := mul_le_mul_of_nonneg_right h1 g0.le
  rw [h2, div_le_iff₀ (by norm_num)]
  linarith only [h3, hE2, p2, p3, g0]

/-- **The kernel.** -/
theorem ker_spec (k b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hX1 : 1 / 2 ^ 428 ≤ val x) (hX2 : val x ≤ 2 ^ 480) (hY1 : 1 / 2 ^ 480 ≤ val y) (hY2 : val y ≤ 2 ^ 480)
    (hr1 : 1 / 2 ^ 480 ≤ val x / val y) (hr2 : val x / val y ≤ 2 ^ 480) :
    (val x = val y ∧ Fin64 (ker k b W x y) ∧ val (ker k b W x y) = 0) ∨
      (Good (ker k b W x y) (F k (val x) (val y)) ∧ (2 : ℝ) ^ (-900 : ℤ) ≤ |F k (val x) (val y)|) := by
  have hX : 0 < val x := lt_of_lt_of_le (by positivity) hX1
  have hX1' : 1 / 2 ^ 480 ≤ val x := le_trans (by norm_num) hX1
  have hY : 0 < val y := lt_of_lt_of_le (by positivity) hY1
  have n1 : (2 : ℝ) ^ 480 * 100 ≤ 2 ^ 1000 := by norm_num
  have p0 : (0 : ℝ) < 2 ^ 480 := by positivity
  have e9 : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by rw [zpow_neg, one_div]; norm_cast
  have hD := abs_sub (val x) (val y)
  rw [abs_of_pos hX, abs_of_pos hY] at hD
  obtain ⟨fd, vd, ed⟩ := op_sub fx fy (by linarith only [hD, hX2, hY2, n1, p0])
  obtain ⟨fa, va⟩ := absF_spec fd
  obtain ⟨f32, v32⟩ := of_decodes (w := w32) (q := 32) (by decide +kernel)
  have v32' : val (d64 w32) = 2 ^ (5 : ℤ) := by rw [show d64 w32 = ExecFloat.Binary.ofNatBits w32 from rfl, v32]; norm_num
  have ad := abs_sub_abs_le_abs_sub (val (x - y)) (val x - val y)
  have T1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * val x :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left hX1 (by positivity))
  have gm : OnGrid (val (absF (x - y)) * 2 ^ (5 : ℤ)) := by
    obtain ⟨a, e, h, h', he⟩ := onGrid_val fa
    exact ⟨a, e + 5, by rw [h, mul_assoc, ← zpow_add₀ (by norm_num)], h', by omega⟩
  have hm : Fin64 (d64 w32 * absF (x - y)) ∧ val (d64 w32 * absF (x - y)) = 32 * |val (x - y)| := by
    have e5 : val (absF (x - y)) * (2 : ℝ) ^ (5 : ℤ) = 32 * |val (x - y)| := by rw [va]; norm_num; ring
    obtain ⟨f, v, -⟩ := op_mul f32 fa (by
      rw [show val (ExecFloat.Binary.ofNatBits w32 : Binary64) = 2 ^ (5 : ℤ) from v32', mul_comm, e5, abs_of_nonneg (by positivity)]
      linarith only [ad, ed, hD, hX2, hY2, n1, p0, hX, T1])
    refine ⟨f, ?_⟩
    rw [show (d64 w32 * absF (x - y)) = ExecFloat.Binary.ofNatBits w32 * absF (x - y) from rfl, v,
      show val (ExecFloat.Binary.ofNatBits w32 : Binary64) = 2 ^ (5 : ℤ) from v32', mul_comm, e5, roundAt_of_onGrid (e5 ▸ gm)]
  have hc := lt_iff fx hm.1
  rw [hm.2] at hc
  unfold ker
  by_cases h : x < d64 w32 * absF (x - y)
  · rw [ite_eq_left h]
    have h1 := hc.1 h
    -- a rounding does not cross `x/32`
    have g : OnGrid (val x * 2 ^ (-5 : ℤ)) := by
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (-428) (by
        rw [abs_of_pos hX, zpow_neg, ← one_div]; exact_mod_cast hX1)
      obtain ⟨a, e, ha, ha', he⟩ := onGrid_val fx
      by_cases hc2 : -1069 ≤ e
      · exact ⟨a, e + -5, by rw [ha, mul_assoc, ← zpow_add₀ (by norm_num)], ha', by omega⟩
      · exfalso
        have a1 : |(a : ℝ)| < 2 ^ 53 := by exact_mod_cast ha'
        have a2 : (2 : ℝ) ^ e ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have a3 : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 := by rw [zpow_neg, one_div]; norm_cast
        have a4 : val x ≤ 2 ^ 53 * (1 / 2 ^ 1000) := by
          rw [ha]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_pos (two_zpow_pos e), ← a3]
          exact mul_le_mul a1.le a2 (two_zpow_pos e).le (by positivity)
        have a5 : (2 : ℝ) ^ 53 * (1 / 2 ^ 1000) < 1 / 2 ^ 428 := by norm_num
        linarith only [a4, a5, hX1]
    have e5 : val x * (2 : ℝ) ^ (-5 : ℤ) = val x / 32 := by rw [zpow_neg]; norm_num; ring
    have hd : val x ≤ 32 * |val x - val y| := by
      by_contra hc2
      have h2 : |val x - val y| ≤ val x / 32 := by linarith only [not_le.1 hc2]
      have h3 : |val (x - y)| ≤ val x / 32 := by
        rw [vd, abs_le]
        have g' : OnGrid (-(val x / 32)) := by
          rw [← e5]
          obtain ⟨a, e, h, h', he⟩ := g
          exact ⟨-a, e, by rw [h]; push_cast; ring, by rwa [abs_neg], he⟩
        exact ⟨rn_ge g' (abs_le.1 h2).1, rn_le (e5 ▸ g) (abs_le.1 h2).2⟩
      linarith only [h1, h3]
    right
    cases k
    · obtain ⟨g1, g2⟩ := far_rel b hI fx fy hX1' hX2 hY1 hY2 hr1 hr2 hd
      exact ⟨g1, by rw [e9]; exact le_trans (by norm_num) g2⟩
    · obtain ⟨g1, g2⟩ := far_kl' b hI fx fy hX1' hX2 hY1 hY2 hr1 hr2 hd
      exact ⟨g1, by rw [e9]; exact le_trans (by norm_num) g2⟩
  · rw [ite_eq_right h]
    have h1 : 32 * |val (x - y)| ≤ val x := not_lt.1 (fun h2 => h (hc.2 h2))
    have ad2 := abs_sub_abs_le_abs_sub (val x - val y) (val (x - y))
    rw [abs_sub_comm (val x - val y)] at ad2
    have D0 := abs_nonneg (val x - val y)
    have h2 : |val x - val y| ≤ 1 / 20 * val x := by linarith only [ad2, ed, h1, T1, hX, D0]
    have ve : val (x - y) = val x - val y := by
      rw [vd]
      exact Model.roundAt_sub_eq_of_sterbenz fmt ((onGrid_iff _).2 (onGrid_val fx))
        ((onGrid_iff _).2 (onGrid_val fy)) (by linarith only [abs_le.1 h2, hX, (abs_le.1 h2).2])
        (by linarith only [(abs_le.1 h2).1, hX])
    rw [ve] at h1
    by_cases hne : val x = val y
    · left
      obtain ⟨f, v⟩ := near_zero k b fx fd (by rw [ve, hne, sub_self]) hX1' hX2
      exact ⟨hne, f, v⟩
    · right
      have h0 := gap (onGrid_val fx) (onGrid_val fy) hX1 (by linarith only [(abs_le.1 h2).2, hX]) hne
      have hd0 : 1 / 2 ^ 483 ≤ |val x - val y| := le_trans (by linarith only [hX1] : _ ≤ val x / 2 ^ 55) h0
      have hW1 : 1 / 2 ^ 55 ≤ |(val x - val y) / val x| := by
        rw [abs_div, abs_of_pos hX, le_div_iff₀ hX]; linarith only [h0]
      have hW2 : |(val x - val y) / val x| ≤ 1 / 32 := by
        rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]; linarith only [h1]
      have hP : (val x - val y) * ((val x - val y) / val x) = |val x - val y| * |(val x - val y) / val x| := by
        rw [← abs_mul, abs_of_nonneg]
        rw [show (val x - val y) * ((val x - val y) / val x) = (val x - val y) * (val x - val y) / val x by ring]
        exact div_nonneg (mul_self_nonneg _) hX.le
      obtain ⟨n1, n2⟩ := near_kl hX (hW2.trans (by norm_num))
      rw [hP] at n1 n2
      have hF : F true (val x) (val y) = val x * Real.log (val x / val y) - (val x - val y) := by simp [F]
      have hF' : F false (val x) (val y) = F true (val x) (val y) + (val x - val y) := by simp [F]
      rw [← hF] at n1 n2
      have p1 := mul_le_mul hd0 hW1 (by positivity) D0
      have p2 := mul_le_mul_of_nonneg_left hW2 D0
      cases k
      · refine ⟨near_rel b fx fd ve hX1 hX2 h1 h0, ?_⟩
        have t := abs_sub (F false (val x) (val y)) (F true (val x) (val y))
        rw [hF', add_sub_cancel_left, ← hF', abs_of_nonneg (by linarith only [n1, p1, (by positivity : (0:ℝ) ≤ 1 / 2 ^ 483 * (1 / 2 ^ 55))] : 0 ≤ F true (val x) (val y))] at t
        have t2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 * (1 / 2 ^ 483) := by norm_num
        rw [e9]; linarith only [t, n2, p2, hd0, t2, D0]
      · refine ⟨near_kl' b fx fd ve hX1 hX2 h1 h0, ?_⟩
        have t2 : (1 : ℝ) / 2 ^ 900 ≤ 9 / 20 * (1 / 2 ^ 483 * (1 / 2 ^ 55)) := by norm_num
        rw [e9]; refine le_trans ?_ (le_abs_self _); linarith only [n1, p1, t2]

end Mathri.Special.RelEntr.F64
