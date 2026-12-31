/-
`mathri_xlog1pyf_p0_any` (`anyFn`): `xlog1pyf` within an ulp in every rounding mode, with no axiom: the
scalar `mathri_xlog1pyf_p0` (`cert0`), and what its SPMD versions run outside round-to-nearest: `x·log(1 + y)` in binary64 in the caller's mode,
`y - y²/2` for the logarithm where `|y| < 2^-20`, rounded to nearest on its words.
-/
module

public import Mathri.Special.Xlog1py.F32.P0.Gen
public import Mathri.Special.Xlog1py.Promise
public import Mathri.Special.F32.XLogAny32
public import Mathri.Special.F32.LogNear
public import Mathri.Promise.Alt2
import Mathri.Special.Exprel.F32.P0.Err
import Mathri.F32.Decode
import Mathri.F32.Grid
import Mathri.F64.TwoSum
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Xlog1py.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Special.F32 Mathri.Special.Xlog1py FloatLib.Floats
open Mathri.F32 (Fin32 val)

set_option exponentiation.threshold 2000

/-- `log` of the caller's mode. -/
def anyLog : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "log_any_nf"

/-- `2^-20` and `-2^-20`. -/
def wP20 : Nat := 0x3eb0000000000000
def wM20 : Nat := 0xbeb0000000000000

/-- `log(1 + y)`, `[y]`. -/
def lnIR : Exp [.f64] .f64 :=
  .ite (.ite (.lt64 (v# 0) (.f64 wP20)) (.lt64 (.f64 wM20) (v# 0)) (.bconst false))
    (.sub64 (v# 0) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 0x3fe0000000000000)))
    (.call (ps := [.f64]) "log_any_nf" .hot anyLog.body
      (.tcons (.add64 (.f64 0x3ff0000000000000) (v# 0)) .tnil))

/-- What `lnIR` computes. -/
noncomputable def lnM (m : IR.Mode) (y : Binary64) : Binary64 :=
  if (if decide (y < d64 wP20) then decide (d64 wM20 < y) else false) then
    sub64M m y (mul64M m (mul64M m y y) (d64 0x3fe0000000000000))
  else anyLog.runM m (add64M m (d64 0x3ff0000000000000) y)

theorem lnIR_evalM (m : IR.Mode) (y : Binary64) :
    lnIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) = lnM m y := by
  simp only [lnIR, lnM, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- The kernel on `[y, x]`. -/
def kerIR : Exp [.f32, .f32] .f32 :=
  .let_ "" (.mul64 (.ext (v# 1)) (.call (ps := [.f64]) "ln1p_any32" .hot lnIR
    (.tcons (.ext (v# 0)) .tnil))) (rsignWIR .zero)

def anyIR : Exp [.f32, .f32] .f32 :=
  .note (.rem "x log(1 + y) in binary64 in the current mode, rounded to float on its bits.") <|
  Mathri.F32.XLog.shellIR "xlog1pyf_any" "" 0xbf800000 0 kerIR

def anyFn : Fn2 := ⟨"mathri_xlog1pyf_p0_any", anyIR⟩

/-- The kernel in the mode `m`. -/
noncomputable def kerM (m : IR.Mode) (x y : Binary32) : Binary32 :=
  rsignW (mul64M m (extM m x) (lnM m (extM m y)))

theorem anyFn_runM (m : IR.Mode) (x y : Binary32) : anyFn.runM m x y =
    Mathri.F32.XLog.shell (ExecFloat.Binary.ofNatBits 0xbf800000) (ExecFloat.Binary.ofNatBits 0)
      (kerM m) x y := by
  refine (shellIR_evalM m _ _ _ _ _ x y).trans ?_
  have h : (fun x y => kerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil))) = kerM m := by
    funext x y
    unfold kerIR kerM
    rw [← lnIR_evalM]
    simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, rsignWIR_evalM]
    rfl
  rw [h]

/-- The logarithm on the arguments `y > -1` of a binary32. -/
theorem ln_spec (m : IR.Mode) {y : Binary64} (fy : Fin64 y) (hg : Mathri.F32.OnGrid (F64.val y))
    (h1 : -1 < F64.val y) (h2 : F64.val y ≤ 2 ^ 128) :
    Fin64 (lnM m y) ∧ |Real.log (1 + F64.val y)| ≤ 2 ^ 10 ∧
      |F64.val (lnM m y) - Real.log (1 + F64.val y)| ≤
        (1 / 2 ^ 26 + 1 / 2 ^ 40) * |Real.log (1 + F64.val y)| + 1 / 2 ^ 999 := by
  set t := F64.val y with ht
  have gap := Mathri.Special.Exprel.gap_m1 hg h1
  have p0 : 0 < 1 + t := by linarith only [h1]
  have big : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) from (zpow_natCast 2 200).symm]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have size : |Real.log (1 + t)| ≤ 2 ^ 10 := by
    have a := Real.log_le_log (by positivity) gap
    have b := Real.log_le_log p0 (show 1 + t ≤ 2 ^ 129 by
      have : (1 : ℝ) + 2 ^ 128 ≤ 2 ^ 129 := by norm_num
      linarith only [h2, this])
    rw [one_div, Real.log_inv, Real.log_pow] at a
    rw [Real.log_pow] at b
    have L := Real.log_two_lt_d9
    push_cast at a b
    rw [abs_le]; constructor <;> linarith only [a, b, L]
  have w : F64.Fin64 (d64 wP20) ∧ F64.val (d64 wP20) = 1 / 2 ^ 20 := by
    have := F64.of_decodes (w := wP20) (q := 1 / 2 ^ 20) (by decide +kernel); exact ⟨this.1, this.2.trans (by norm_num)⟩
  have w' : F64.Fin64 (d64 wM20) ∧ F64.val (d64 wM20) = -(1 / 2 ^ 20) := by
    have := F64.of_decodes (w := wM20) (q := -(1 / 2 ^ 20)) (by decide +kernel); exact ⟨this.1, this.2.trans (by norm_num)⟩
  have hu : 2 * F64.u = 1 / 2 ^ 52 := by unfold F64.u; norm_num
  have hη : 2 * F64.η ≤ 1 / 2 ^ 1073 := by
    rw [show (1 : ℝ) / 2 ^ 1073 = 2 ^ (-1073 : ℤ) by rw [zpow_neg, one_div]; norm_cast,
      show (2 : ℝ) * F64.η = 2 ^ (-1074 : ℤ) by
        unfold F64.η
        rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 1002 := by norm_num
  by_cases small : |t| < 1 / 2 ^ 20
  · obtain ⟨s1, s2⟩ := abs_lt.1 small
    have c : (if decide (y < d64 wP20) then decide (d64 wM20 < y) else false) = true := by
      rw [ite_eq_left (decide_eq_true ((F64.lt_iff fy w.1).2 (by rw [w.2]; exact s2)))]
      exact decide_eq_true ((F64.lt_iff w'.1 fy).2 (by rw [w'.2]; exact s1))
    have a0 := abs_nonneg t
    have tb : |t| ≤ 1 := small.le.trans (by norm_num)
    have yy : |t * t| ≤ |t| := by
      rw [abs_mul]; exact mul_le_of_le_one_left a0 tb
    obtain ⟨f1, e1⟩ := mulM_err m fy fy (by
      rw [← ht]; exact yy.trans (tb.trans ((by norm_num : (1 : ℝ) ≤ 2 ^ 200).trans big)))
    rw [← ht, hu] at e1
    change F64.Fin64 (mul64M m y y) at f1
    change |F64.val (mul64M m y y) - t * t| ≤ _ at e1
    set q := mul64M m y y
    have hf : F64.Fin64 (d64 0x3fe0000000000000) ∧ F64.val (d64 0x3fe0000000000000) = 1 / 2 := by
      have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    have n0 : (1 : ℝ) / 2 ^ 1073 ≤ 1 := by norm_num
    have aq : |F64.val q| ≤ 2 * |t| + 1 / 2 ^ 1002 := by
      have h3 := abs_sub_abs_le_abs_sub (F64.val q) (t * t)
      have h4 := mul_le_mul_of_nonneg_left yy (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [h3, h4, e1, yy, hη, tiny, a0]
    have aq' : |F64.val q| ≤ 4 := by
      have : (1 : ℝ) / 2 ^ 1002 ≤ 1 := by norm_num
      linarith only [aq, tb, this]
    obtain ⟨f2, e2⟩ := mulM_err m f1 hf.1 (by
      rw [hf.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have : (4 : ℝ) ≤ 2 ^ 200 := by norm_num
      exact le_trans (by linarith only [aq']) (this.trans big))
    rw [hf.2, hu] at e2
    change F64.Fin64 (mul64M m q (d64 0x3fe0000000000000)) at f2
    change |F64.val (mul64M m q (d64 0x3fe0000000000000)) - _| ≤ _ at e2
    set r := mul64M m q (d64 0x3fe0000000000000)
    have eq2 : |F64.val q * (1 / 2)| = |F64.val q| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [eq2] at e2
    have tq : |t * t| ≤ 1 / 2 ^ 20 * |t| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right small.le a0
    have er : |F64.val r - t * t / 2| ≤ 1 / 2 ^ 50 * |t| + 1 / 2 ^ 1001 := by
      have h3 := abs_sub_le (F64.val r) (F64.val q * (1 / 2)) (t * t / 2)
      have h4 : |F64.val q * (1 / 2) - t * t / 2| = |F64.val q - t * t| / 2 := by
        rw [show F64.val q * (1 / 2) - t * t / 2 = (F64.val q - t * t) * (1 / 2) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      have h5 := mul_le_mul_of_nonneg_left yy (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [h3, h4, h5, e1, e2, aq, hη, tiny, a0]
    have ar : |F64.val r| ≤ 1 / 2 ^ 19 * |t| + 1 / 2 ^ 1001 := by
      have h3 := abs_sub_abs_le_abs_sub (F64.val r) (t * t / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
      linarith only [h3, er, tq, a0]
    have ar1 : |F64.val r| ≤ 1 := by
      have : (1 : ℝ) / 2 ^ 1001 ≤ 1 / 2 := by norm_num
      linarith only [ar, tb, this, a0]
    obtain ⟨f3, e3⟩ := subM_err m fy f2 (by
      rw [← ht]
      have h3 := abs_sub t (F64.val r)
      have : (2 : ℝ) ≤ 2 ^ 200 := by norm_num
      exact le_trans (by linarith only [h3, tb, ar1]) (this.trans big))
    rw [← ht, hu] at e3
    change F64.Fin64 (sub64M m y r) at f3
    change |F64.val (sub64M m y r) - _| ≤ _ at e3
    have v : lnM m y = sub64M m y r := by unfold lnM; rw [ite_eq_left c]
    rw [v]
    refine ⟨f3, size, ?_⟩
    have ser := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith only [small, show (1 : ℝ) / 2 ^ 20 < 1 by norm_num]) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at ser
    norm_num only at ser
    have c3 : |t| ^ 3 / (1 - |t|) ≤ 1 / 2 ^ 38 * |t| := by
      have h3 : 1 / 2 ≤ 1 - |t| := by linarith only [small, show (1 : ℝ) / 2 ^ 20 < 1 / 2 by norm_num]
      rw [div_le_iff₀ (by linarith only [h3])]
      have h4 : |t| ^ 3 ≤ 1 / 2 ^ 40 * |t| := by
        rw [pow_succ]
        refine mul_le_mul_of_nonneg_right ?_ a0
        exact (pow_le_pow_left₀ a0 small.le 2).trans (by norm_num)
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / 2 ^ 38 * |t| by positivity)
      linarith only [h4, h5, a0]
    have ser' : |Real.log (1 + t) - (t - t * t / 2)| ≤ 1 / 2 ^ 38 * |t| := by
      refine le_trans (le_of_eq ?_) (ser.trans c3)
      congr 1; ring
    have half : |t| / 2 ≤ |Real.log (1 + t)| := by
      have h3 := abs_sub_abs_le_abs_sub (t - t * t / 2) (Real.log (1 + t))
      have h4 := abs_sub_abs_le_abs_sub t (t * t / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4
      rw [abs_sub_comm] at ser'
      have h5 : 1 / 2 ^ 38 * |t| ≤ 1 / 8 * |t| := mul_le_mul_of_nonneg_right (by norm_num) a0
      have h6 : 1 / 2 ^ 20 * |t| ≤ 1 / 8 * |t| := mul_le_mul_of_nonneg_right (by norm_num) a0
      linarith only [h3, h4, h5, h6, tq, ser', a0]
    have e4 : |F64.val (sub64M m y r) - (t - t * t / 2)| ≤ 1 / 2 ^ 48 * |t| + 1 / 2 ^ 1000 := by
      have h3 := abs_sub_le (F64.val (sub64M m y r)) (t - F64.val r) (t - t * t / 2)
      have h4 : |t - F64.val r - (t - t * t / 2)| = |F64.val r - t * t / 2| := by
        rw [abs_sub_comm (F64.val r)]; congr 1; ring
      have h5 := abs_sub t (F64.val r)
      have h6 : |F64.val r| ≤ |t| + 1 / 2 ^ 1001 := by
        have : 1 / 2 ^ 19 * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right (by norm_num) a0
        linarith only [ar, this]
      have h7 := mul_le_mul_of_nonneg_left (show |t - F64.val r| ≤ 2 * |t| + 1 / 2 ^ 1001 by
        linarith only [h5, h6]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have n1 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 1001) + 1 / 2 ^ 1073 + 1 / 2 ^ 1001 ≤ 1 / 2 ^ 1000 := by
        norm_num
      linarith only [h3, h4, h7, er, e3, hη, n1, a0]
    have tri := abs_sub_le (F64.val (sub64M m y r)) (t - t * t / 2) (Real.log (1 + t))
    rw [abs_sub_comm (t - t * t / 2)] at tri
    have h8 : 1 / 2 ^ 48 * |t| + 1 / 2 ^ 38 * |t| ≤ 1 / 2 ^ 26 * (|t| / 2) := by
      rw [← add_mul, show (1 : ℝ) / 2 ^ 26 * (|t| / 2) = 1 / 2 ^ 27 * |t| by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) a0
    have h9 := mul_le_mul_of_nonneg_left half (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 26)
    have h10 : 1 / 2 ^ 26 * |Real.log (1 + t)| ≤
        (1 / 2 ^ 26 + 1 / 2 ^ 40) * |Real.log (1 + t)| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 999 := by norm_num
    linarith only [tri, e4, ser', h8, h9, h10, n2]
  · have large := not_lt.1 small
    have c : (if decide (y < d64 wP20) then decide (d64 wM20 < y) else false) = false := by
      split_ifs with h
      · have h' := (F64.lt_iff fy w.1).1 (of_decide_eq_true h)
        rw [w.2] at h'
        refine decide_eq_false fun k => ?_
        have k' := (F64.lt_iff w'.1 fy).1 k
        rw [w'.2] at k'
        exact small (abs_lt.2 ⟨k', h'⟩)
      · rfl
    have one : F64.Fin64 (d64 0x3ff0000000000000) ∧ F64.val (d64 0x3ff0000000000000) = 1 := by
      have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    obtain ⟨f1, e1⟩ := addM_err m one.1 fy (by
      rw [one.2, ← ht, abs_of_pos p0]
      have : (1 : ℝ) + 2 ^ 128 ≤ 2 ^ 200 := by norm_num
      exact le_trans (by linarith only [h2]) (this.trans big))
    rw [one.2, ← ht, hu, abs_of_pos p0] at e1
    change F64.Fin64 (add64M m (d64 0x3ff0000000000000) y) at f1
    change |F64.val (add64M m (d64 0x3ff0000000000000) y) - _| ≤ _ at e1
    set W := add64M m (d64 0x3ff0000000000000) y
    have small' : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 60 * (1 + t) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left gap (by positivity))
      norm_num
    obtain ⟨b1, b2⟩ := abs_le.1 e1
    have wlo : 1 / 2 ^ 149 ≤ F64.val W := by
      have : (1 : ℝ) / 2 ^ 149 ≤ 1 / 2 * (1 / 2 ^ 24) := by norm_num
      linarith only [this, gap, b1, small', hη, p0]
    have whi : F64.val W ≤ 2 ^ 129 := by
      have : 2 * ((1 : ℝ) + 2 ^ 128) ≤ 2 * 2 ^ 129 - 2 := by norm_num
      linarith only [this, h2, b2, small', hη, p0]
    have w0 : 0 < F64.val W := lt_of_lt_of_le (by positivity) wlo
    have v : lnM m y = anyLog.runM m W := by
      unfold lnM; rw [ite_eq_right (by rw [c]; exact Bool.false_ne_true)]
    obtain ⟨fL, -, hL⟩ := logAt32 (logAt_any "log_any_nf" m) f1 wlo whi
    change F64.Fin64 (anyLog.runM m W) at fL
    change |F64.val (anyLog.runM m W) - _| ≤ _ at hL
    rw [v]
    refine ⟨fL, size, ?_⟩
    have dlog : |Real.log (F64.val W) - Real.log (1 + t)| ≤ 1 / 2 ^ 50 := by
      have hs : |F64.val W / (1 + t) - 1| ≤ 1 / 2 ^ 51 := by
        rw [div_sub_one p0.ne', abs_div, abs_of_pos p0, div_le_iff₀ p0, abs_le]
        constructor <;> linarith only [b1, b2, small', hη, p0]
      obtain ⟨s1, s2⟩ := abs_le.1 hs
      have p : 0 < F64.val W / (1 + t) := div_pos w0 p0
      rw [← Real.log_div w0.ne' p0.ne']
      have a := Real.log_le_sub_one_of_pos p
      have b := Real.one_sub_inv_le_log_of_pos p
      have c : (F64.val W / (1 + t))⁻¹ ≤ 1 + 1 / 2 ^ 50 := by
        rw [inv_le_comm₀ p (by norm_num)]
        refine le_trans ?_ (by linarith only [s1] : (1 : ℝ) - 1 / 2 ^ 51 ≤ _); norm_num
      rw [abs_le]; constructor
      · linarith only [b, c]
      · refine a.trans (s2.trans (by norm_num))
    have low : 1 / 2 ^ 21 ≤ |Real.log (1 + t)| := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h] at large
        have a := Real.one_sub_inv_le_log_of_pos p0
        have b : (1 + t)⁻¹ ≤ 1 - 1 / 2 ^ 21 := by
          rw [inv_le_comm₀ p0 (by norm_num)]
          refine le_trans ?_ (by linarith only [large] : (1 : ℝ) + 1 / 2 ^ 20 ≤ 1 + t)
          norm_num
        exact le_trans (by linarith only [a, b]) (le_abs_self _)
      · rw [abs_of_nonpos h] at large
        have a := Real.log_le_sub_one_of_pos p0
        have : (1 : ℝ) / 2 ^ 21 ≤ 1 / 2 ^ 20 := by norm_num
        exact le_trans (by linarith only [a, large, this]) (neg_le_abs _)
    have aw : |Real.log (F64.val W)| ≤ |Real.log (1 + t)| + 1 / 2 ^ 50 := by
      have := abs_sub_abs_le_abs_sub (Real.log (F64.val W)) (Real.log (1 + t))
      linarith only [this, dlog]
    have tri := abs_sub_le (F64.val (anyLog.runM m W)) (Real.log (F64.val W)) (Real.log (1 + t))
    have h3 := mul_le_mul_of_nonneg_left aw (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
    have h4 := mul_le_mul_of_nonneg_left low (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 27)
    have h5 : (1 / 2 ^ 27 + 1 / 2 ^ 48) * |Real.log (1 + t)| ≤
        (1 / 2 ^ 26 + 1 / 2 ^ 40) * |Real.log (1 + t)| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have n1 : (1 : ℝ) / 2 ^ 48 * (1 / 2 ^ 50) + 1 / 2 ^ 50 ≤ 1 / 2 ^ 27 * (1 / 2 ^ 21) := by norm_num
    have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 999 := by norm_num
    linarith only [tri, hL, dlog, h3, h4, h5, n1, n2]

/-- **`xlog1pyf` within an ulp** in every mode. -/
theorem anyFn_spec (m : IR.Mode) : Xlog1pySpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = _ from funext₂ (anyFn_runM m)]
  refine shellW_spec (by have := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel); exact_mod_cast this)
    (by have := F32.of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this)
    (by norm_num) (kerM m) fun x y fx fy _ hy => ?_
  obtain ⟨fY, vY⟩ := extM_spec m fy
  have hi : F32.val y ≤ 2 ^ 128 := by
    refine (le_abs_self _).trans ((F32.abs_val_le_max fy).trans ?_)
    change F32.maxR ≤ _
    rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨fL, hG, hL⟩ := ln_spec m fY (by rw [vY]; exact F32.onGrid_val fy) (by rw [vY]; exact hy)
    (by rw [vY]; exact hi)
  rw [vY] at hG hL
  exact kerW_close m fx fL hG hL

/-! ## The registrations -/

def certified : CertifiedXlog1pyf where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Xlog1py.F32.P0.Any.certified"
  sound := (funext₂ anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

def alt : AnyMode32Of2 where
  F := xlog1pyf
  onRun f a := match a with
    | .cr => Xlog1pySpec32CR f
    | .p n => Xlog1pySpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofXlog1pyf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Xlog1py.F32.P0.Any.anyFn_spec"

def altP0 : AltMode32Of2 :=
  alt.alt (ofXlog1pyf Gen.certified) rfl "Mathri.Special.Xlog1py.F32.P0.Any.altP0"

def altP0NoFma : AltMode32Of2 :=
  alt.alt (ofXlog1pyf Gen.noFma) rfl "Mathri.Special.Xlog1py.F32.P0.Any.altP0NoFma"

/-- The same program as the scalar `mathri_xlog1pyf_p0`: there it is faster than that of the SPMD versions,
`Gen`, whose logarithm is more accurate. -/
def cert0 : CertifiedXlog1pyf :=
  { certified with
    fn := ⟨"mathri_xlog1pyf_p0", anyIR⟩
    theorem_ := "Mathri.Special.Xlog1py.F32.P0.Any.cert0" }

def any0 : AnyMode32Of2 :=
  { alt with
    impl := ofXlog1pyf cert0
    anyMode := anyFn_spec }

end Mathri.Special.Xlog1py.F32.P0.Any
