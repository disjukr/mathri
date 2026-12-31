/-
The `e^x` of the binary32 `logistic` and `log1pexp`: the main path of the binary64 `mathri_exp_p0`
(`Mathri.Exp.pnEF`), with no range test, within one ulp for `|x| < 700`, so within `2^-52`
relatively where the programs run it (`ExpRel`). With FMA and without.
-/
module

public import Mathri.Special.Logistic.F64.Err
public import Mathri.Exp.F64.PnInst

@[expose] public section

namespace Mathri.Special.Logistic.F32

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- The program of `e^x` with no range test. -/
def expFn (f : Bool) : Fn1D :=
  ⟨if f then "logisticf_exp" else "logisticf_exp_nofma", pnEIR f true true true (pnEV f Mathri.Exp.F64.PnInst.W)
    Mathri.Exp2.F64.CR.QuickData.T512 (pnYIR f)⟩

private theorem run_eq (f : Bool) (V : PnWords) {T : List (BitVec 64)} (hT : T.length = 1024)
    (name : String) (x : Binary64) :
    (⟨name, pnEIR f true true true V T (pnYIR f)⟩ : Fn1D).run x = pnEF f true true true V T x := by
  cases f <;>
  · unfold pnEIR pnTailIR pnLIR pnTrIR pnEndIR pnYIR Fn1D.run Exp.eval
    simp only [Exp.evalP, Env.get]
    rw [pn_idx hT]
    rw [pn_idx1 hT]
    rfl

theorem expFn_rel (f : Bool) : ExpRel (expFn f).run 690 := by
  intro x hx hb
  have hI := Mathri.Exp.F64.PnInst.inst
  unfold expFn
  rw [run_eq f _ (quickTab_spec hI.tab).1]
  have hxa : |val x| < 700 := lt_of_le_of_lt hb (by norm_num)
  obtain ⟨hf, he⟩ := pnEnd_p0 (δ := 240) (pnEF_V f true hI (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num) (by norm_num) hx hxa) (by norm_num)
  refine ⟨hf, ?_⟩
  obtain ⟨b1, -⟩ := abs_le.1 hb
  have h1 := two_pow_le_exp (x := val x) 1000 (by norm_num; linarith only [b1])
  have h3 := ulp_rel (z := Real.exp (val x)) (by rwa [abs_of_pos (Real.exp_pos _)])
  rw [abs_of_pos (Real.exp_pos _)] at h3
  rw [zpow_zero, one_mul] at he
  exact he.trans h3

end Mathri.Special.Logistic.F32
