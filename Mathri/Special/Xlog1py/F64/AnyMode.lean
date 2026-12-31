/-
`mathri_xlog1py_p2` outside round-to-nearest (`Mathri.TryMode`): `x` times `log(1 + y)` in the caller's
mode (within one ulp, `y` itself near 0), one more rounding in that mode (`Mathri.F64.XLog.xAnyFn`),
within 4 ulp and without an axiom. A NaN from `|x| = 2^1000` up, where the program of round-to-nearest
runs.
-/
module

public import Mathri.Special.Xlog1py.F64.P2.Gen
public import Mathri.Special.Xlog1py.Promise
public import Mathri.Special.F64.XLogAny
public import Mathri.Log1p.F64.AnyMode.NoFma.Inst
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ovf
import Mathri.F64.Scale
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Special.Xlog1py.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.F64.XLog Mathri.Special.Xlog1py Mathri.Special.Xlog1py.F64
  FloatLib.Floats
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `log(1 + y)` of the caller's mode. -/
def anyLog : Fn1D := Mathri.Log1p.F64.AnyMode.NoFma.Inst.any "log1p_any_nf"

/-- `log(1 + y)`, `y` itself near 0, as `Mathri.Special.Xlog1py.F64.lnIR`. -/
def lnAnyIR : Exp [.f64] .f64 := Mathri.Special.Xlog1py.F64.lnIR "xlog1py_any_log1p_p0" anyLog.body

/-- What `lnAnyIR` computes. -/
noncomputable def lnAny (m : Mode) (y : Binary64) : Binary64 :=
  if decide (y < d64 wP54) then (if decide (d64 wM54 < y) then y else anyLog.runM m y)
  else anyLog.runM m y

private theorem lnIR_evalM (nm : String) (l : Fn1D) (m : Mode) (y : Binary64) :
    (Mathri.Special.Xlog1py.F64.lnIR nm l.body).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y .nil) =
      if decide (y < d64 wP54) then (if decide (d64 wM54 < y) then y else l.runM m y)
      else l.runM m y := rfl

theorem lnAnyIR_evalM (m : Mode) (y : Binary64) :
    lnAnyIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) = lnAny m y :=
  lnIR_evalM _ anyLog m y

/-- `|log(1 + y)| ≤ 1024` on the finite binary64 `y > -1`. -/
theorem abs_log1p_le {y : Binary64} (fy : Fin64 y) (hy : -1 < val y) :
    |Real.log (1 + val y)| ≤ 1024 := by
  have hl := Real.log_two_lt_d9
  have lo : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 + val y := by
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    rcases le_or_gt (-(1 / 2)) (val y) with h | h
    · exact le_trans (by norm_num) (by linarith only [h] : (1 / 2 : ℝ) ≤ 1 + val y)
    · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fy) (-1)
        (by rw [abs_of_neg (by linarith only [h])]; norm_num; linarith only [h])
      rw [show (-1 : ℤ) - 52 = -53 by norm_num, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hn
      have e : 1 + val y = ((n + 2 ^ 53 : ℤ) : ℝ) * (1 / 2 ^ 53) := by
        rw [hn, Int.cast_add, show (((2 : ℤ) ^ 53 : ℤ) : ℝ) = 2 ^ 53 by norm_num]; field_simp; ring
      have n1 : (1 : ℤ) ≤ n + 2 ^ 53 := by
        have : (0 : ℝ) < ((n + 2 ^ 53 : ℤ) : ℝ) := by
          have h1 : 0 < 1 + val y := by linarith only [hy]
          rw [e] at h1
          exact pos_of_mul_pos_left h1 (by positivity)
        exact_mod_cast this
      rw [e]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast n1)
  have hi : 1 + val y ≤ 2 ^ (1025 : ℤ) := by
    have h1 := (le_abs_self _).trans (abs_val_le_max fy)
    have h2 : val y ≤ 2 ^ 1024 := h1.trans max_lt_two_1024.le
    have h3 : (1 : ℝ) ≤ 2 ^ 1024 := one_le_pow₀ (by norm_num)
    rw [show (2 : ℝ) ^ (1025 : ℤ) = 2 ^ 1024 * 2 from
      (zpow_natCast _ 1025).trans (pow_succ 2 1024)]
    generalize (2 : ℝ) ^ 1024 = P at h2 h3 ⊢
    linarith only [h2, h3]
  have a := Real.log_le_log (two_zpow_pos _) lo
  have b := Real.log_le_log (by linarith only [hy]) hi
  rw [Real.log_zpow] at a b
  push_cast at a b
  have l0 := Real.log_two_gt_d9
  exact abs_le.2 ⟨by linarith only [a, hl], by linarith only [b, hl]⟩

theorem near {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (y : Binary64) (fy : Fin64 y)
    (hy : -1 < val y) : NearLog (lnAny m y) (lg (val y)) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wP54) (q := 1 / 2 ^ 54) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wM54) (q := -(1 / 2 ^ 54)) (by decide +kernel)
  push_cast at v1 v2
  have v1' : val (d64 wP54) = 1 / 2 ^ 54 := v1
  have v2' : val (d64 wM54) = -(1 / 2 ^ 54) := v2
  unfold lg
  have big := abs_log1p_le fy hy
  have main : 1 / 2 ^ 54 ≤ |val y| → NearLog (anyLog.runM m y) (Real.log (1 + val y)) := fun k => by
    obtain ⟨f, e⟩ := (Mathri.Log1p.F64.AnyMode.NoFma.Inst.any_spec "log1p_any_nf" hm).1 y fy hy
    rw [zpow_zero, one_mul] at e
    refine nearLog_of f e (le_trans ?_ (log1p_ge hy k)) big
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  unfold lnAny
  by_cases h1 : y < d64 wP54
  · have h1' := (lt_iff fy f1).1 h1
    rw [v1'] at h1'
    rw [ite_eq_left (decide_eq_true h1)]
    by_cases h2 : d64 wM54 < y
    · have h2' := (lt_iff f2 fy).1 h2
      rw [v2'] at h2'
      rw [ite_eq_left (decide_eq_true h2)]
      refine ⟨fy, ?_, big⟩
      have ha : |val y| ≤ 1 / 2 ^ 54 := abs_le.2 ⟨h2'.le, h1'.le⟩
      obtain ⟨m1, m2⟩ := log1p_near (ha.trans (by norm_num))
      have s1 : val y ^ 2 ≤ 1 / 2 ^ 54 * |val y| := by
        rw [← sq_abs, pow_two]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      have e1 : |val y - Real.log (1 + val y)| ≤ 1 / 2 ^ 53 * |val y| := by
        rw [abs_of_nonneg (by linarith only [m2])]; linarith only [m1, s1]
      have := abs_sub_abs_le_abs_sub (val y) (Real.log (1 + val y))
      linarith only [e1, this, abs_nonneg (val y)]
    · have h2' := not_lt.1 (fun j => h2 ((lt_iff f2 fy).2 j))
      rw [v2'] at h2'
      rw [ite_eq_right (fun j => h2 (of_decide_eq_true j))]
      exact main (le_trans (by linarith only [h2']) (neg_abs_le _ |> neg_le.1))
  · have h1' := not_lt.1 (fun j => h1 ((lt_iff fy f1).2 j))
    rw [v1'] at h1'
    rw [ite_eq_right (fun j => h1 (of_decide_eq_true j))]
    exact main (h1'.trans (le_abs_self _))

/-- The program of `mathri_xlog1py_p2` outside round-to-nearest. -/
def anyFn : Fn2D := xAnyFn "xlog1py_any" 0xbff0000000000000 0 lnAnyIR "mathri_xlog1py_p2_any"

/-- With the program `c` in round-to-nearest. -/
theorem spec (c : CertifiedXlog1py) (hc : c.p = 2) (m : Mode) (hm : m.InC) :
    Xlog1pySpec64 (fun x y => Kind.runTry .f64x2 c.fn anyFn m (x, y)) 2 := by
  have hf := c.sound
  rw [hc] at hf
  by_cases hn : m = .nearest
  · have e : (fun x y => Kind.runTry .f64x2 c.fn anyFn m (x, y)) = c.fn.run := by
      funext x y
      unfold Kind.runTry
      exact ite_eq_right (fun h => h.1 hn)
    rw [e]; exact hf
  have hd := hm.resolve_left hn
  have e : (fun x y => Kind.runTry .f64x2 c.fn anyFn m (x, y)) = fun x y =>
      if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (xAnyF 0xbff0000000000000 0 (lnAny m) m x y) = false
      then xAnyF 0xbff0000000000000 0 (lnAny m) m x y else c.fn.run x y := by
    funext x y
    have a : anyFn.runM m x y = xAnyF 0xbff0000000000000 0 (lnAny m) m x y :=
      xAnyFn_runM _ _ _ _ _ m (lnAny m) (fun y => lnAnyIR_evalM m y) x y
    unfold Kind.runTry
    change (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anyFn.runM m x y) = false then
      anyFn.runM m x y else c.fn.run x y) = _
    rw [a]
  rw [e]
  exact xTry_spec
    (by have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel); exact_mod_cast this)
    (by have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this)
    (by norm_num) hf m (fun y fy hy => near hd y fy hy)

/-- The entry for the program `c` of `mathri_xlog1py_p2`. -/
def altOf (c : CertifiedXlog1py) (hc : c.p = 2) (thm : String) : TryMode where
  F := Mathri.Special.Xlog1py.xlog1py
  onRun g _ := fun
    | .cr => Xlog1pySpec64CR (fun x y => g (x, y))
    | .p n => Xlog1pySpec64 (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofXlog1py c
  alt := anyFn
  anyMode m hm := by
    change (match (ofXlog1py c).acc with
      | .cr => Xlog1pySpec64CR (fun x y => Kind.runTry .f64x2 c.fn anyFn m (x, y))
      | .p n => Xlog1pySpec64 (fun x y => Kind.runTry .f64x2 c.fn anyFn m (x, y)) n)
    rw [show (ofXlog1py c).acc = .p 2 by unfold ofXlog1py; rw [← hc]]
    exact spec c hc m hm
  theorem_ := thm

/-- With FMA. -/
def alt : TryMode := altOf P2.Gen.certified rfl "Mathri.Special.Xlog1py.F64.AnyMode.alt"

/-- Without FMA. -/
def altNoFma : TryMode := altOf P2.Gen.noFma rfl "Mathri.Special.Xlog1py.F64.AnyMode.altNoFma"

end Mathri.Special.Xlog1py.F64.AnyMode
