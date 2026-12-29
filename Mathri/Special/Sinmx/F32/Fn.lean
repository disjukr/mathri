/-
`sinmxf` as MathriIR and its correctness, in round-to-nearest, with FMA or without:

    |x| < 2^24       the kernel (`Mathri.Special.Sinmx.F32.uV`), rounded once
    otherwise        -x: `|sin x|` is at most an ulp; `∓∞` for `±∞`, NaN for NaN

Both are computed and one is selected: there is no branch.
-/
module

public import Mathri.Special.Sinmx.F32.Ker
public import Mathri.F32.Word
public import Mathri.F32.Cmp
public import Mathri.F64.Cvt
import Mathri.F32.Class
import Mathri.F32.EFT
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Special.Sinmx.Real

@[expose] public section

namespace Mathri.Special.Sinmx.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.F64 (extF rndF)

set_option exponentiation.threshold 2000

/-- `|x|`'s word. -/
abbrev aw (x : Binary32) : BitVec 32 := wordOf x &&& 0x7fffffff#32

/-- The model. -/
noncomputable def sF (b : Bool) (x : Binary32) : Binary32 :=
  if (aw x).toNat < (0x4b800000#32).toNat then rndF (uV b (extF x)) else -x

/-- The program. -/
def sFn (b : Bool) (name : String) : Fn1 := ⟨name,
  .let_ "a" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.let_ "X" (.ext (v# 1))
  -- [X, a, x]
  (.let_ "y" (.rnd (uIR b))
  -- [y, X, a, x]
  (.let_ "n" (.note (.rem "-x from 2^24 on, where |sin x| is at most an ulp, and for infinities and NaN.") (.neg (v# 3)))
    (.ite (.ult (v# 3) (.word 0x4b800000#32)) (v# 1) (v# 0)))))⟩

theorem sFn_run (b : Bool) (name : String) (x : Binary32) : (sFn b name).run x = sF b x := by
  unfold sFn sF Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (congrArg rndF (uIR_eval b (extF x) _)) rfl

private theorem w24 : Mathri.F32.wordAbs32 0x4b800000 = 2 ^ 24 := by
  unfold Mathri.F32.wordAbs32; norm_num

/-- The last rounding. -/
private theorem rnd_near {y : Binary64} {F : ℝ} (fy : F64.Fin64 y) (hF : |F| ≤ 2 ^ 30)
    (h : |F64.val y - F| ≤ 1 / 2 ^ 26 * |F| + 1 / 2 ^ 300) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - F| ≤ F32.ulp F := by
  have q : (1 : ℝ) / 2 ^ 300 ≤ 1 / 4 * (1 / 2 ^ 149) := by norm_num
  obtain ⟨f, e⟩ := F64.rnd_spec fy (by
    have := F64.abs_le_of_sub h
    norm_num at q hF ⊢; linarith only [this, hF, q])
  refine ⟨f, ?_⟩
  rw [e]
  refine F32.faithful ?_
  have h1 := F32.ulp_ge F
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec F
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp F := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h2
  have h0 := abs_nonneg F
  linarith only [h, h1, h2, q, h0]

private theorem isNaN_neg (z : Binary32) : ExecFloat.Binary.isNaN (-z) = ExecFloat.Binary.isNaN z := by
  unfold ExecFloat.Binary.isNaN
  rw [ExecFloat.Binary.toModel_neg, Model.isNaN_neg]

/-- On the finite numbers. -/
private theorem sF_fin (b : Bool) {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (sF b x) ∧ |F32.val (sF b x) - sinmxR (F32.val x)| ≤ F32.ulp (sinmxR (F32.val x)) := by
  obtain ⟨fe, ve⟩ := F64.ext_spec hx
  have c24 := F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)
  rw [w24] at c24
  have hF : |F32.val x| ≤ 2 ^ 24 → |sinmxR (F32.val x)| ≤ 2 ^ 30 := fun h => by
    have := abs_sub (Real.sin (F32.val x)) (F32.val x)
    have h1 := Real.abs_sin_le_one (F32.val x)
    unfold sinmxR; norm_num at h ⊢; linarith only [this, h1, h]
  unfold sF
  rw [F32.ax_toNat, show (0x4b800000#32).toNat = 0x4b800000 from rfl]
  split_ifs with h1
  · have a2 : |F32.val x| ≤ 2 ^ 24 := (c24.1 h1).le
    obtain ⟨f, e⟩ := uV_err b fe (by rw [ve]; exact a2)
    rw [ve] at e
    exact rnd_near f (hF a2) e
  · have a4 : (2 : ℝ) ^ 24 ≤ |F32.val x| := by
      rcases (not_lt.1 h1).lt_or_eq with h | h
      · exact (c24.2.2 h).le
      · exact (c24.2.1 h.symm).ge
    refine ⟨F32.neg_fin hx, ?_⟩
    rw [F32.val_neg hx, show -F32.val x - sinmxR (F32.val x) = -Real.sin (F32.val x) by unfold sinmxR; ring,
      abs_neg]
    have h23 := F32.ulp_ge_pow (v := sinmxR (F32.val x)) (E := 23) (by
      have := sinmx_ge (F32.val x); norm_num at a4 ⊢; linarith only [this, a4])
    norm_num at h23
    exact (Real.abs_sin_le_one _).trans h23

/-- **The program is within one ulp of `sin x - x`.** -/
theorem sFn_spec (b : Bool) (name : String) : Spec32 (sFn b name).run 0 := by
  rw [show (sFn b name).run = sF b from funext (sFn_run b name)]
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]; exact sF_fin b hx
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · have h := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    unfold sF
    rw [ite_eq_right (by
      rw [F32.ax_toNat, show (0x4b800000#32).toNat = 0x4b800000 from rfl]; omega), isNaN_neg]
    exact hx

end Mathri.Special.Sinmx.F32
