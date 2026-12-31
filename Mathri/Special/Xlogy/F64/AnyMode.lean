/-
`mathri_xlogy_p2` outside round-to-nearest (`Mathri.TryMode`): `x` times `log y` in the caller's mode
(within one ulp, `+0` at 1), one more rounding in that mode (`Mathri.F64.XLog.xAnyFn`), within 4 ulp and
without an axiom. A NaN from `|x| = 2^1000` up, where the program of round-to-nearest runs.
-/
module

public import Mathri.Special.Xlogy.F64.P2.Gen
public import Mathri.Special.Xlogy.Promise
public import Mathri.Special.F64.XLogAny
public import Mathri.Log.F64.AnyMode.NoFma.Inst
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ovf
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.Xlogy.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.F64.XLog Mathri.Special.Xlogy FloatLib.Floats
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `log y` of the caller's mode. -/
def anyLog : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "log_any_nf"

/-- `log y`, `+0` at 1, as `Mathri.Special.Xlogy.F64.lnIR`. -/
def lnAnyIR : Exp [.f64] .f64 := Mathri.Special.Xlogy.F64.lnIR "xlogy_any_log_p0" anyLog.body

/-- What `lnAnyIR` computes. -/
noncomputable def lnAny (m : Mode) (y : Binary64) : Binary64 :=
  if decide (Pair.wd y = 0x3ff0000000000000#64) then d64 0 else anyLog.runM m y

private theorem lnIR_evalM (nm : String) (l : Fn1D) (m : Mode) (y : Binary64) :
    (Mathri.Special.Xlogy.F64.lnIR nm l.body).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y .nil) = if decide (Pair.wd y = 0x3ff0000000000000#64) then d64 0 else l.runM m y := rfl

theorem lnAnyIR_evalM (m : Mode) (y : Binary64) :
    lnAnyIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) = lnAny m y :=
  lnIR_evalM _ anyLog m y

/-- `|log y| ≤ 1024` on the finite binary64 `y > 0`. -/
theorem abs_log_le {y : Binary64} (fy : Fin64 y) (hy : 0 < val y) : |Real.log (val y)| ≤ 1024 := by
  have hl := Real.log_two_lt_d9
  have lo : (2 : ℝ) ^ (-1074 : ℤ) ≤ val y := by
    obtain ⟨n, e, h, -, he⟩ := onGrid_val fy
    have n1 : (1 : ℝ) ≤ n := by
      have : (0 : ℝ) < n := by
        rw [h] at hy; exact pos_of_mul_pos_left hy (two_zpow_pos _).le
      exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast this)
    rw [h]
    exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left (two_zpow_pos _).le n1)
  have hi : val y ≤ 2 ^ (1024 : ℤ) := by
    have h1 := (le_abs_self _).trans (abs_val_le_max fy)
    exact h1.trans (by rw [show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 from zpow_natCast _ _]; exact max_lt_two_1024.le)
  have a := Real.log_le_log (two_zpow_pos _) lo
  have b := Real.log_le_log hy hi
  rw [Real.log_zpow] at a b
  push_cast at a b
  have l0 := Real.log_two_gt_d9
  exact abs_le.2 ⟨by linarith only [a, hl], by linarith only [b, hl]⟩

theorem near {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (y : Binary64) (fy : Fin64 y)
    (hy : 0 < val y) : NearLog (lnAny m y) (lg (val y)) := by
  have o := wOne64_spec
  unfold lnAny lg
  by_cases k : y = d64 wOne64
  · rw [ite_eq_left (decide_eq_true (by rw [k]; decide))]
    have hg : Real.log (val y) = 0 := by rw [k, o.2, Real.log_one]
    refine ⟨zero64_spec.1, ?_, ?_⟩
    · rw [hg, abs_zero, mul_zero, sub_zero]; exact (abs_eq_zero.2 zero64_spec.2).le
    · rw [hg, abs_zero]; norm_num
  · have k' : ¬ Pair.wd y = 0x3ff0000000000000#64 := fun j =>
      k ((Pair.wd_eq_iff y (d64 wOne64)).1 (j.trans (by decide)))
    rw [ite_eq_right (fun j => k' (of_decide_eq_true j))]
    obtain ⟨f, e⟩ := (Mathri.Log.F64.AnyMode.NoFma.Inst.any_spec "log_any_nf" hm).1 y fy hy
    rw [zpow_zero, one_mul] at e
    have h1 : val y ≠ 1 := fun j => k (eq_one fy j)
    refine nearLog_of f e (le_trans ?_ (log_ge fy hy h1)) (abs_log_le fy hy)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- The program of `mathri_xlogy_p2` outside round-to-nearest. -/
def anyFn : Fn2D := xAnyFn "xlogy_any" 0 0x3ff0000000000000 lnAnyIR "mathri_xlogy_p2_any"

/-- With the program `c` in round-to-nearest. -/
theorem spec (c : CertifiedXlogy) (hc : c.p = 2) (m : Mode) (hm : m.InC) :
    XlogySpec64 (fun x y => Kind.runTry .f64x2 c.fn anyFn m (x, y)) 2 := by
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
      if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (xAnyF 0 0x3ff0000000000000 (lnAny m) m x y) = false
      then xAnyF 0 0x3ff0000000000000 (lnAny m) m x y else c.fn.run x y := by
    funext x y
    have a : anyFn.runM m x y = xAnyF 0 0x3ff0000000000000 (lnAny m) m x y :=
      xAnyFn_runM _ _ _ _ _ m (lnAny m) (fun y => lnAnyIR_evalM m y) x y
    unfold Kind.runTry
    change (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anyFn.runM m x y) = false then
      anyFn.runM m x y else c.fn.run x y) = _
    rw [a]
  rw [e]
  exact xTry_spec
    (by have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this)
    (by have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact_mod_cast this)
    (by norm_num) hf m (fun y fy hy => near hd y fy hy)

/-- The entry for the program `c` of `mathri_xlogy_p2`. -/
def altOf (c : CertifiedXlogy) (hc : c.p = 2) (thm : String) : TryMode where
  F := Mathri.Special.Xlogy.xlogy
  onRun g _ := fun
    | .cr => XlogySpec64CR (fun x y => g (x, y))
    | .p n => XlogySpec64 (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofXlogy c
  alt := anyFn
  anyMode m hm := by
    change (match (ofXlogy c).acc with
      | .cr => XlogySpec64CR (fun x y => Kind.runTry .f64x2 c.fn anyFn m (x, y))
      | .p n => XlogySpec64 (fun x y => Kind.runTry .f64x2 c.fn anyFn m (x, y)) n)
    rw [show (ofXlogy c).acc = .p 2 by unfold ofXlogy; rw [← hc]]
    exact spec c hc m hm
  theorem_ := thm

/-- With FMA. -/
def alt : TryMode := altOf P2.Gen.certified rfl "Mathri.Special.Xlogy.F64.AnyMode.alt"

/-- Without FMA. -/
def altNoFma : TryMode := altOf P2.Gen.noFma rfl "Mathri.Special.Xlogy.F64.AnyMode.altNoFma"

end Mathri.Special.Xlogy.F64.AnyMode
