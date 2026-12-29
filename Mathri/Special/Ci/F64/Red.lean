/-
The reduction `a = K·π/128 + rh + rl` of `ci` for `a ≥ 1` (docs/ci.md): with FMA Cody–Waite below `2^30` (`d1CWF`) and
Payne–Hanek from there on (`nfPHR`), without FMA `Mathri.NoFma.nfRed`.
-/
module

public import Mathri.Sin.F64.NoFma.Red
public import Mathri.Sin.F64.CW
import Mathri.Sin.F64.CR.Fast
import Mathri.Sin.F64.NoFma.FnCW
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Ci.F64

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.NoFma FloatLib.Floats

/-- `(K mod 256, rh, rl)`. -/
def redF (b : Bool) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  if b then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < (0x41d0000000000000#64).toNat then
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d1CWF x).1)).setWidth 32, (d1CWF x).2.1, (d1CWF x).2.2)
    else nfPHR x
  else nfRed x

/-- Cody–Waite with FMA, in the context `[ax, ux, x]`. -/
def cwIR : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .note (.rem "Cody-Waite: r = x - k*pi/128 = rh + rl, k the integer nearest to x*128/pi, in the low bits of kf0.") <|
  .let_ "kf0" (.fma64 (v# 2) (.f64 wMK) (.f64 wC)) <|
  .let_ "kf" (.sub64 (v# 0) (.f64 wC)) <|
  .let_ "r1" (.fma64 (v# 0) (.f64 wNP1) (v# 4)) <|
  .let_ "w" (.mul64 (v# 1) (.f64 wP2)) <|
  .let_ "we" (.fma64 (v# 2) (.f64 wP2) (.neg64 (v# 0))) <|
  .let_ "rh" (.sub64 (v# 2) (v# 1)) <|
  .let_ "rl" (.sub64 (.sub64 (.sub64 (v# 3) (v# 0)) (v# 2)) (.fma64 (v# 4) (.f64 wP3) (v# 1))) <|
    .tcons (.trunc (.bits64 (v# 6))) (.tcons (v# 1) (.tcons (v# 0) .tnil))

/-- `redF`, in the context `[ax, ux, x]`. -/
def redIR (b : Bool) : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  if b then .ite (.expect (.ult (v# 0) (.word 0x41d0000000000000#64)) true) cwIR nfPHRIR else nfRedIR

theorem redIR_eval (b : Bool) (x : Binary64) :
    (redIR b).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      ((redF b x).1, (redF b x).2.1, (redF b x).2.2, ()) := by
  cases b
  · exact nfRedIR_eval x
  · unfold redIR redF
    simp only [ite_true, Exp.evalP, Env.get, decide_eq_true_eq, nfPHRIR_eval]
    split_ifs
    · rfl
    · rfl

/-- **The reduction.** -/
theorem redF_ok (b : Bool) {x : Binary64} (hx : Fin64 x) (h1 : 1 ≤ val x) :
    ∃ K : ℤ, ((redF b x).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (redF b x).2.1 ∧ Fin64 (redF b x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧ |val (redF b x).2.1| ≤ 1 / 80 ∧
      |val (redF b x).2.2| ≤ 1 / 2 ^ 51 * |val (redF b x).2.1| + 1 / 2 ^ 76 ∧
      (val (redF b x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (redF b x).2.1|) ∧
      |val (redF b x).2.1 + val (redF b x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 69 * |val x - K * Real.pi / 128| + 1 / 2 ^ 126 := by
  have a : |val x| = val x := abs_of_pos (by linarith only [h1])
  have h27 : 1 / 2 ^ 27 ≤ |val x| := by rw [a]; exact le_trans (by norm_num) h1
  cases b
  · exact nfRed_ok hx h27
  · unfold redF
    rw [ite_eq_left rfl, F64.word64_abs_toNat, show (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 from rfl]
    split_ifs with hc
    · have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 by norm_num] at hhi
      obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := c64CW_ok hx h27 hhi
      refine ⟨K, cw_idx k1, k2, k3, k4, k5, k6, k7, k8.trans ?_⟩
      have := abs_nonneg (val x - K * Real.pi / 128)
      norm_num; linarith only [this]
    · obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := nfPH_spec hx (by rw [a]; exact le_trans (by norm_num) h1)
      rw [a] at k4 k8
      exact ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩

end Mathri.Special.Ci.F64
