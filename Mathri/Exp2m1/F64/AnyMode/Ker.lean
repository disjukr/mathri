/-
The base of `exp2m1` for the programs of `Mathri.Expm1.F64.AnyMode.Base`: `log 2` in double-double
and as an integer, the thresholds, and `exp2_cr`'s kernel of the caller's mode on `|x| < 1021`
(`a2KerIR`, the program of `Mathri.Exp2.a2IR` up to its test).
-/
module

public import Mathri.Expm1.F64.AnyMode.BaseTiny
public import Mathri.Exp2.F64.CR.AnyFn
public import Mathri.Exp2.F64.Inst
import Mathri.Exp2.F64.CR.AnyKer
import Mathri.Exp2.F64.CR.AnyInst
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2m1.F64.AnyMode

open Mathri.IR Mathri.Expm1 Mathri.F64 FloatLib.Floats
open Mathri.Exp2
open Mathri.Exp (acTT)

set_option exponentiation.threshold 2000

/-- The kernel on `x` (variable 0): `(th, fl, sb)`. -/
def kerIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  let W := Mathri.Exp2.F64.Data.W
  .note (.rem "Fast path in the caller's rounding mode: s = x + 1.5*2^40") <|
  .note (.rem "has k = about 4096*x in its low bits; z = x - k/4096.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH64))
  (.let_ "z" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH64)))
  (.let_ "sb" (.bits64 (v# 1))
  (.note (.rem "2^(j/4096) as the product of two double-double table entries,") <|
    .note (.rem "T0 for the high 6 bits of j and T1 for the low 6 bits.") <|
    .let_ "t0h" (tabIR W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR W.T1h (v# 2))
  (.let_ "t1l" (tabIR W.T1l (v# 3))
  (.note (.rem "th + tl = T0 * T1.") <|
    .let_ "th" (.mul64 (v# 3) (v# 1))
  (.let_ "tl" (.add64 (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2))))
  (.note (.rem "P = (2^z - 1)/z, fl = th*z*P + tl, so that") <|
    .note (.rem "th + fl approximates 2^(j/4096) * 2^z.") <|
    .let_ "P" (.add64 (.f64 W.wC1)
      (.add64 (.mul64 (v# 7) (.f64 W.wC2))
        (.mul64 (.mul64 (v# 7) (v# 7)) (.add64 (.f64 W.wC3) (.mul64 (v# 7) (.f64 W.wC4))))))
  (.let_ "fl" (.add64 (.mul64 (.mul64 (v# 2) (v# 8)) (v# 0)) (v# 1))
  -- [fl, p, tl, th, t1l, t1h, t0l, t0h, sb, …]
    (.tcons (v# 3) (.tcons (v# 0) (.tcons (v# 8) .tnil)))))))))))))

theorem kerIR_eval : KerEval (Mathri.Exp2.a2Ker Mathri.Exp2.F64.Data.W) kerIR := by
  intro m pool Γ x ρ
  unfold kerIR a2Ker a2Fl a2P acTT a2SB a2Z a2Kd a2S tabIR
  simp only [Exp.evalM, Env.get]
  rfl

private theorem lam_bounds :
    0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

/-- The words of the base. -/
def base : BaseW where
  wH := 0x3fe62e42fefa39ef
  wL := 0x3c7abc9e3b39803f
  L := 0xb17217f7d1cf79ab#64
  sh := 1
  aSub := 0x0020000000000000#64
  aPoly := 0x3fb6000000000000#64
  farU := 0xc04dffffffffffff#64

private theorem hH : Fin64 (d64 base.wH) ∧
    val (d64 base.wH) =
      6243314768165359 / 9007199254740992 := by
  obtain ⟨f, v⟩ := of_decodes (w := base.wH)
    (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem hL : Fin64 (d64 base.wL) ∧
    val (d64 base.wL) =
      (7525737178955839 / 324518553658426726783156020576256) := by
  obtain ⟨f, v⟩ := of_decodes (w := base.wL)
    (q := (7525737178955839 / 324518553658426726783156020576256)) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem baseOK : BaseOK base (Mathri.Exp2.a2Ker Mathri.Exp2.F64.Data.W)
    (Real.log 2) (11 / 128) 60 1021 where
  lam_lo := by
    have h := lam_bounds
    linarith only [h.1]
  lam_hi := by
    have h := lam_bounds
    linarith only [h.2]
  fH := hH.1
  fL := hL.1
  err := by
    obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
    rw [hH.2, hL.2, abs_le]
    have a : (Mathri.Real.ln2Hi : ℝ)
        - (6243314768165359 / 9007199254740992 +
            (7525737178955839 / 324518553658426726783156020576256))
        ≤ 1 / 2 ^ 104 := by
      unfold Mathri.Real.ln2Hi; norm_num
    have b : (6243314768165359 / 9007199254740992 +
        (7525737178955839 / 324518553658426726783156020576256) : ℝ)
        - Mathri.Real.ln2Lo ≤ 1 / 2 ^ 104 := by
      unfold Mathri.Real.ln2Lo; norm_num
    constructor <;> linarith only [a, b, h1, h2]
  H_lo := by rw [hH.2]; norm_num
  H_hi := by rw [hH.2]; norm_num
  L_le := by rw [hL.2]; norm_num [abs_of_pos]
  L_err := by
    obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
    rw [show base.sh = 1 from rfl, show base.L.toNat = 0xb17217f7d1cf79ab from rfl, abs_le]
    have a : 2 * (Mathri.Real.ln2Hi : ℝ)
        - 2 ^ 1 * (0xb17217f7d1cf79ab : ℕ) / 2 ^ 64 ≤ 1 / 2 ^ 55 := by
      unfold Mathri.Real.ln2Hi; norm_num
    have b : (2 : ℝ) ^ 1 * (0xb17217f7d1cf79ab : ℕ) / 2 ^ 64
        - 2 * Mathri.Real.ln2Lo ≤ 1 / 2 ^ 55 := by
      unfold Mathri.Real.ln2Lo; norm_num
    constructor <;> linarith only [a, b, h1, h2]
  sh_le := by decide
  sub_lo := by decide
  sub_hi := by decide
  sub_lam := by
    have h := lam_bounds
    rw [show base.aSub.toNat = 9007199254740992 from rfl]
    push_cast; linarith only [h.1]
  sub_lam2 := by
    have h := lam_bounds
    rw [show base.aSub.toNat = 9007199254740992 from rfl]
    push_cast; linarith only [h.2]
  poly_word := by decide
  poly_val := by
    rw [show base.aPoly.toNat = 0x3fb6000000000000 from rfl]; unfold wordAbs; norm_num
  poly_hi := by
    have h := lam_bounds
    linarith only [h.2]
  poly_lo := by
    have h := lam_bounds
    linarith only [h.1]
  far_word := ⟨0x404e000000000000, by norm_num, by decide, by unfold wordAbs; norm_num⟩
  far_hi := by
    rw [show (60 : ℝ) * Real.log 2 = ((60 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  far_lo := by
    rw [Real.exp_neg, show (60 : ℝ) * Real.log 2 = ((60 : ℕ) : ℝ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  bnd_le := by norm_num
  kerSpec := fun m x hx hxa => by
    obtain ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, hv⟩ :=
      Mathri.Exp2.a2Ker_spec Mathri.Exp2.F64.Inst.inst Mathri.Exp2.F64.CR.AnyInst.polyOK m hx hxa
    have e : Real.exp (val x * Real.log 2) * 2 ^ (-ie) = (2 : ℝ) ^ (val x - ie) := by
      rw [mul_comm (val x), ← Real.rpow_def_of_pos (by norm_num), sub_eq_add_neg,
        Real.rpow_add (by norm_num), ← Int.cast_neg, Real.rpow_intCast]
    exact ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, by rw [e]; exact hv⟩

end Mathri.Exp2m1.F64.AnyMode
