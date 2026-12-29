/-
The logarithm of `rel_entrf` and `kl_divf`: the fast path of the binary64 `mathri_log_p20`, with FMA (`hot`)
and without (`hotN`). It is that function on positive normal arguments, and `x/y` of two binary32 is one.
-/
module

public import Mathri.Log.F64.P20.Gen
public import Mathri.Log.Spec
import Mathri.Log2.F64.P1.Fn
import Mathri.Special.F64.CallD
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.RelEntr.F32

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The fast path of `mathri_log_p20`. -/
def hot : Fn1D := ⟨"log_hot", lnFastIR Mathri.Log.F64.P20.Data.P Mathri.Log.F64.P20.Data.Q⟩

/-- The fast path of `mathri_log_p20` without FMA. -/
def hotN : Fn1D :=
  ⟨"log_hot", lnFastNIR Mathri.Log.F64.NoFma.PnData.P Mathri.Log.F64.NoFma.PnTab.C Mathri.Log.F64.NoFma.PnData.Q20⟩

/-- What the kernel needs of its logarithm. -/
def IsLog (l : Binary64 → Binary64) : Prop :=
  ∀ q : Binary64, Fin64 q → 1 / 2 ^ 1000 ≤ val q →
    Fin64 (l q) ∧ |val (l q) - Real.log (val q)| ≤ 1 / 2 ^ 32 * |Real.log (val q)| + 1 / 2 ^ 1000

/-- The test for the fast path, on a normal. -/
private theorem cond {x : Binary64} (hf : Fin64 x) (h : 1 / 2 ^ 1000 ≤ val x) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat := by
  have hw := toNatBits_lt64 x
  have hfw := (fin_iff_word64 x).1 hf
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 1000 := by
    have e : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by rw [zpow_neg, one_div]; norm_cast
    rw [e]; norm_num
  obtain ⟨h1, h2, -⟩ := pos_word hf (n.trans h)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show wMinN.toNat = 2 ^ 52 from rfl, show wNormW.toNat = 0x7fe0000000000000 from rfl]
  clear n h hf
  omega

/-- A function that runs `b` on positive normal arguments, there. -/
private theorem run_ite (nm nm' : String) (r : Note) (b g : Exp [.f64] .f64) {x : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat) :
    (Fn1D.mk nm (.note r (.ite (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) b g))).run x =
      (Fn1D.mk nm' b).run x := by
  unfold Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact ite_eq_left h

/-- Within `2^20` ulp with a fallback, `b` is close without it. -/
private theorem isLog (nm nm' : String) (r : Note) (b g : Exp [.f64] .f64)
    (h : LogSpec64 (Fn1D.mk nm
      (.note r (.ite (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) b g))).run 20) :
    IsLog (Fn1D.mk nm' b).run := by
  intro q fq hq
  obtain ⟨f, e'⟩ := h.1 q fq (lt_of_lt_of_le (by positivity) hq)
  rw [run_ite nm nm' r b g (cond fq hq)] at f e'
  refine ⟨f, e'.trans ?_⟩
  have u := ulp64_le (Real.log (val q))
  rw [show (2 : ℝ) ^ (20 : ℤ) = 2 ^ 20 by norm_num]
  have := mul_le_mul_of_nonneg_left u (by norm_num : (0 : ℝ) ≤ 2 ^ 20)
  refine this.trans ?_
  have t : (2 : ℝ) ^ 20 * (1 / 2 ^ 1074) ≤ 1 / 2 ^ 1000 := by norm_num
  linarith only [t]

theorem hot_isLog : IsLog hot.run :=
  isLog "mathri_log_p20" _ _ _ Mathri.Log.F64.Inst.p0.fn.body Mathri.Log.F64.P20.Gen.certified.sound

theorem hotN_isLog : IsLog hotN.run :=
  isLog "mathri_log_p20" _ _ _ Mathri.Log.F64.Inst.p0NoFma.fn.body Mathri.Log.F64.P20.Gen.noFma.sound

end Mathri.Special.RelEntr.F32
