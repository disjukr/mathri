/-
The base of `exp10m1` for the programs of `Mathri.Expm1.F64.AnyMode.Base`: `log 10` in double-double
and as an integer, the thresholds, and `exp10_cr`'s kernel of the caller's mode on `|x| < 307`
(`a10KerIR`, the program of `Mathri.Exp10.a10IR` up to its test).
-/
module

public import Mathri.Expm1.F64.AnyMode.BaseTiny
public import Mathri.Exp10.F64.CR.AnyFn
public import Mathri.Exp10.F64.Inst
import Mathri.Exp10.F64.CR.AnyKer
import Mathri.Exp10m1.Real
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp10m1.F64.AnyMode

open Mathri.IR Mathri.Expm1 Mathri.F64 FloatLib.Floats
open Mathri.Exp10
open Mathri.Exp (acTT acSB acZ acZh acKd acS wSH52)
open Mathri.Exp2 (tabIR)

set_option exponentiation.threshold 2000

/-- The kernel on `x` (variable 0): `(th, fl, sb)`. -/
def kerIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  let E := Mathri.Exp10.F64.Inst.E
  .note (.rem "s = 1.5*2^52 + k with k about x*4096*log2(10).") <|
  .let_ "s" (.fma64 (v# 0) (.f64 E.wInv) (.f64 wSH52))
  (.let_ "kd" (.sub64 (v# 0) (.f64 wSH52))
  (.note (.rem "Reduction z = x - k*log10(2)/4096 in two steps.") <|
    .let_ "zh" (.fma64 (.neg64 (v# 0)) (.f64 E.wL2H) (v# 2))
  (.let_ "z" (.fma64 (.neg64 (v# 1)) (.f64 E.wL2L) (v# 0))
  (.note (.rem "2^(k/4096) = th + tl, the product of two table entries picked by the bits of s.") <|
    .let_ "sb" (.bits64 (v# 3))
  (.let_ "t0h" (tabIR E.W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR E.W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR E.W.T1h (v# 2))
  (.let_ "t1l" (tabIR E.W.T1l (v# 3))
  (.let_ "th" (.mul64 (v# 3) (v# 1))
  (.let_ "tl" (.add64 (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2))))
  (.note (.rem "p is about (10^z - 1)/z; th + fl is about 2^(j/4096)*10^z.") <|
    .let_ "p" (.fma64 (v# 7) (.fma64 (v# 7) (.fma64 (v# 7) (.f64 E.wC4) (.f64 E.wC3)) (.f64 E.wC2))
      (.f64 E.wC1))
  (.let_ "fl" (.fma64 (.mul64 (v# 2) (v# 8)) (v# 0) (v# 1))
  -- [fl, p, tl, th, t1l, t1h, t0l, t0h, sb, …]
    (.tcons (v# 3) (.tcons (v# 0) (.tcons (v# 8) .tnil)))))))))))))))

theorem kerIR_eval : KerEval (Mathri.Exp10.a10Ker Mathri.Exp10.F64.Inst.E) kerIR := by
  intro m pool Γ x ρ
  unfold kerIR a10Ker a10Fl a10P acTT acSB acZ acZh acKd acS a10E tabIR
  simp only [Exp.evalM, Env.get]
  rfl

private theorem lam_bounds :
    2302585 / 1000000 < Real.log 10 ∧ Real.log 10 < 2302586 / 1000000 :=
  ⟨Mathri.Exp10m1.ln10_gt, Mathri.Exp10m1.ln10_lt⟩

/-- The words of the base. -/
def base : BaseW where
  wH := 0x40026bb1bbb55516
  wL := 0xbcaf48ad494ea3e9
  L := 0x935d8dddaaa8ac16#64
  sh := 3
  aSub := 0x0008000000000000#64
  aPoly := 0x3f98000000000000#64
  farU := 0xc031ffffffffffff#64

private theorem hH : Fin64 (d64 base.wH) ∧
    val (d64 base.wH) =
      2592480341699211 / 1125899906842624 := by
  obtain ⟨f, v⟩ := of_decodes (w := base.wH)
    (q := 2592480341699211 / 1125899906842624) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem hL : Fin64 (d64 base.wL) ∧
    val (d64 base.wL) =
      -(8805633374462953 / 40564819207303340847894502572032) := by
  obtain ⟨f, v⟩ := of_decodes (w := base.wL)
    (q := -(8805633374462953 / 40564819207303340847894502572032)) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem baseOK : BaseOK base (Mathri.Exp10.a10Ker Mathri.Exp10.F64.Inst.E)
    (Real.log 10) (3 / 128) 18 307 where
  lam_lo := by
    have h := lam_bounds
    linarith only [h.1]
  lam_hi := by
    have h := lam_bounds
    linarith only [h.2]
  fH := hH.1
  fL := hL.1
  err := by
    obtain ⟨h1, h2⟩ := Mathri.Exp10.ln10_mem
    rw [hH.2, hL.2, abs_le]
    have a : (Mathri.Exp10.ln10Hi : ℝ)
        - (2592480341699211 / 1125899906842624 +
            -(8805633374462953 / 40564819207303340847894502572032))
        ≤ 1 / 2 ^ 104 := by
      unfold Mathri.Exp10.ln10Hi; norm_num
    have b : (2592480341699211 / 1125899906842624 +
        -(8805633374462953 / 40564819207303340847894502572032) : ℝ)
        - Mathri.Exp10.ln10Lo ≤ 1 / 2 ^ 104 := by
      unfold Mathri.Exp10.ln10Lo; norm_num
    constructor <;> linarith only [a, b, h1, h2]
  H_lo := by rw [hH.2]; norm_num
  H_hi := by rw [hH.2]; norm_num
  L_le := by rw [hL.2]; norm_num [abs_of_pos]
  L_err := by
    obtain ⟨h1, h2⟩ := Mathri.Exp10.ln10_mem
    rw [show base.sh = 3 from rfl, show base.L.toNat = 0x935d8dddaaa8ac16 from rfl, abs_le]
    have a : 2 * (Mathri.Exp10.ln10Hi : ℝ)
        - 2 ^ 3 * (0x935d8dddaaa8ac16 : ℕ) / 2 ^ 64 ≤ 1 / 2 ^ 55 := by
      unfold Mathri.Exp10.ln10Hi; norm_num
    have b : (2 : ℝ) ^ 3 * (0x935d8dddaaa8ac16 : ℕ) / 2 ^ 64
        - 2 * Mathri.Exp10.ln10Lo ≤ 1 / 2 ^ 55 := by
      unfold Mathri.Exp10.ln10Lo; norm_num
    constructor <;> linarith only [a, b, h1, h2]
  sh_le := by decide
  sub_lo := by decide
  sub_hi := by decide
  sub_lam := by
    have h := lam_bounds
    rw [show base.aSub.toNat = 2251799813685248 from rfl]
    push_cast; linarith only [h.1]
  sub_lam2 := by
    have h := lam_bounds
    rw [show base.aSub.toNat = 2251799813685248 from rfl]
    push_cast; linarith only [h.2]
  poly_word := by decide
  poly_val := by
    rw [show base.aPoly.toNat = 0x3f98000000000000 from rfl]; unfold wordAbs; norm_num
  poly_hi := by
    have h := lam_bounds
    linarith only [h.2]
  poly_lo := by
    have h := lam_bounds
    linarith only [h.1]
  far_word := ⟨0x4032000000000000, by norm_num, by decide, by unfold wordAbs; norm_num⟩
  far_hi := by
    rw [show (18 : ℝ) * Real.log 10 = ((18 : ℕ) : ℝ) * Real.log 10 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
    norm_num
  far_lo := by
    rw [Real.exp_neg, show (18 : ℝ) * Real.log 10 = ((18 : ℕ) : ℝ) * Real.log 10 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  bnd_le := by norm_num
  kerSpec := fun m x hx hxa => by
    obtain ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, hv⟩ :=
      Mathri.Exp10.a10Ker_spec Mathri.Exp10.F64.Inst.inst m hx hxa
    have e : Real.exp (val x * Real.log 10) * 2 ^ (-ie) =
        (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie) := by
      have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), ← Int.cast_neg, Real.rpow_intCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        show Real.log 2 * (val x * (Real.log 10 / Real.log 2)) = val x * Real.log 10 by
          field_simp]
    exact ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, by rw [e]; exact hv⟩

end Mathri.Exp10m1.F64.AnyMode
