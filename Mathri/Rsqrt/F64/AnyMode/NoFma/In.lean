/-
`mathri_rsqrt_in` without FMA in every rounding mode (`inAny`): on a positive normal `x`, the kernel of
`Mathri.Rsqrt.F64.AnyMode.NoFma.crFn` with its two words scaled by `2^-i` and the two ends of
`Mathri.F64.endsDD`, in the caller's mode; where the test fails, and on every other `x`, the integer program of
`rsqrt_in` (`Mathri.Rsqrt.F64.rsInFn`), which has no rounded operation.
-/
module

public import Mathri.Rsqrt.F64.AnyMode.NoFma.CrSpec
public import Mathri.Rsqrt.F64.IN.Fn
public import Mathri.Rsqrt.Promise
public import Mathri.Promise.AnyModeIn
public import Mathri.F64.InShellM
import Mathri.Rsqrt.F64.IN.Spec
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Rsqrt.F64.AnyMode.NoFma

open Mathri Mathri.IR Mathri.F64 Mathri.Rsqrt.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `2^-i`, from `k`. -/
def scaleW (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (kW w + 0x3ff0000000000000#64).toNat

/-- `x` positive and normal. -/
def inCondIR : Exp [.u64, .u64, .f64] .bool :=
  .ult (.isub (v# 1) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64)

/-- `(h, l)` close to `1/sqrt(x)`. -/
def inKerNfIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- y: [y, ax, ux, x]
  .note (.rem "y = x*4^-i in [1/2, 2)") <|
   .let_ "y" (.ofBits64 (.or (.and (v# 1) (.word 0x001fffffffffffff#64)) (.word 0x3fe0000000000000#64)))
  -- k: [k, y, ax, ux, x]
  (.let_ "k" (.isub (.word 0x1ff0000000000000#64) (.shr (.and (v# 2) (.word 0x7fe0000000000000#64)) 1))
  -- t: [t, k, y, ax, ux, x]
  (.note (.rem "1/sqrt(y) = sqrt(y)*(1/y): t = 1/y, s = sqrt(y), p = s*t, in the caller's mode") <|
   .let_ "t" (.div64 (.f64 wOne64) (v# 1))
  -- s: [s, t, k, y, …]
  (.let_ "s" (.sqrt64 (v# 2))
  -- p: [p, s, t, k, y, …]
  (.let_ "p" (.mul64 (v# 0) (v# 1))
  -- sh: [sh, p, s, t, k, y, …]
  (.note (.rem "s = sh + sl, p = ph + pl: the products with sh and ph are exact") <|
   .let_ "sh" (hi26IR (v# 1))
  -- sl: [sl, sh, p, s, t, k, y, …]
  (.let_ "sl" (.sub64 (v# 2) (v# 0))
  -- ph: [ph, sl, sh, p, s, t, k, y, …]
  (.let_ "ph" (hi26IR (v# 2))
  -- pl: [pl, ph, sl, sh, p, s, t, k, y, …]
  (.let_ "pl" (.sub64 (v# 3) (v# 0))
  -- sg: [sg, pl, ph, sl, sh, p, s, t, k, y, …]
  (.note (.rem "Correction tl = p*(sg*t/2 - dl), with sg = s^2 - y, dl = s*p - 1") <|
   .let_ "sg" (.add64 (.sub64 (.mul64 (v# 3) (v# 3)) (v# 8))
      (.mul64 (v# 2) (.add64 (v# 5) (v# 3))))
  -- dl: [dl, sg, pl, ph, sl, sh, p, s, t, k, y, …]
  (.let_ "dl" (.add64 (.sub64 (.mul64 (v# 4) (v# 2)) (.f64 wOne64))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 5))))
  -- tl: [tl, dl, sg, pl, ph, sl, sh, p, s, t, k, y, …]
  (.let_ "tl" (.mul64 (v# 6) (.sub64 (.mul64 (v# 1) (.mul64 (.f64 wHalf) (v# 8))) (v# 0)))
  -- S: [S, tl, dl, sg, pl, ph, sl, sh, p, s, t, k, y, …]
  (.note (.rem "scale by 2^-i") <|
   .let_ "S" (.ofBits64 (.iadd (v# 10) (.word 0x3ff0000000000000#64)))
    (.tcons (.mul64 (v# 8) (v# 0)) (.tcons (.mul64 (v# 1) (v# 0)) .tnil))))))))))))))

theorem inKerNfIR_evalM (m : Mode) (x : Binary64) :
    inKerNfIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      (ExecFloat.Binary.mul (pM m (yW (bits64 x))) (scaleW (bits64 x)) m,
        ExecFloat.Binary.mul (tlM m (yW (bits64 x))) (scaleW (bits64 x)) m, ()) := by
  unfold inKerNfIR env3
  simp only [Exp.evalM, Env.get, hi26IR]
  rfl

/-- The integer program, called. -/
def inSlowIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) "rsqrt_in_int" .cold rsInFn.body (.tcons x .tnil)

/-- The program of `mathri_rsqrt_in` without FMA. -/
def inFn : Fn1DI := ⟨"mathri_rsqrt_in",
  inShellIR "1/sqrt(x), in any rounding mode." inCondIR inKerNfIR wE63 (inSlowIR (v# 8))
    (inSlowIR (v# 2))⟩

/-- **`inFn` keeps the promise in every rounding mode.** -/
theorem inFn_spec (m : Mode) : RsqrtSpec64In (inFn.runM m) := by
  have hbody : ∀ x : Binary64,
      rsInFn.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        ((rsInF m x).1, (rsInF m x).2, ()) := fun x => by
    rw [← rsInFn_runM]; rfl
  have key : ∀ x : Binary64, inFn.runM m x =
      if nRange (bits64 x) then
        endsDD m (ExecFloat.Binary.ofNatBits wE63)
          (ExecFloat.Binary.mul (pM m (yW (bits64 x))) (scaleW (bits64 x)) m)
          (ExecFloat.Binary.mul (tlM m (yW (bits64 x))) (scaleW (bits64 x)) m) (rsInF m x)
      else rsInF m x := fun x => by
    have hdd := endsDDIR_evalM m wE63 (inSlowIR (v# 8))
      (ExecFloat.Binary.mul (pM m (yW (bits64 x))) (scaleW (bits64 x)) m)
      (ExecFloat.Binary.mul (tlM m (yW (bits64 x))) (scaleW (bits64 x)) m) (env3 x) (rsInF m x)
      (fun _ _ _ _ => hbody x)
    have hrest : (inSlowIR (v# 2)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
        ((rsInF m x).1, (rsInF m x).2, ()) := hbody x
    have hker := inKerNfIR_evalM m x
    have hc : inCondIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
        decide (nRange (bits64 x)) := rfl
    unfold inFn Fn1DI.runM inShellIR
    simp only [Exp.evalM, Env.get]
    change ((if inCondIR.evalM m _ (env3 x) = true then _ else (inSlowIR (v# 2)).evalM m _ (env3 x)).1,
      (if inCondIR.evalM m _ (env3 x) = true then _ else (inSlowIR (v# 2)).evalM m _ (env3 x)).2.1) = _
    rw [hc, hrest]
    by_cases h : nRange (bits64 x)
    · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
      erw [hker, hdd]
    · rw [ite_eq_right (by simp [h]), ite_eq_right h]
  obtain ⟨hin, e1, e2, e3, e4, e5, e6⟩ := rsInF_spec m
  have hslow : ∀ {x : Binary64}, ¬ nRange (bits64 x) → inFn.runM m x = rsInF m x := fun h => by
    rw [key, ite_eq_right h]
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · rw [key]
    split_ifs with h
    swap
    · exact hin x hx hpos
    obtain ⟨-, -, j, hj, hk, fy, y1, y2, ev⟩ := range_spec h
    obtain ⟨H, btl⟩ := nearDD m fy y1 y2.le
    obtain ⟨v1, v2⟩ := rsqrtR_unit y1 y2.le
    set w := bits64 x
    set y := yW w
    set v := rsqrtR (val y) with hv
    set n : ℤ := 511 - (j : ℤ) with hn
    have v0 : 0 < v := by linarith only [v1]
    have pn := two_zpow_pos n
    have n1 : (-512 : ℤ) ≤ n := by omega
    have n2 : n ≤ 511 := by omega
    have hS : Fin64 (scaleW w) ∧ val (scaleW w) = 2 ^ n := by
      have e : (kW w + 0x3ff0000000000000#64).toNat = (1534 - j) * 2 ^ 52 := by
        rw [BitVec.toNat_add, hk, show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
        omega
      obtain ⟨f, u⟩ := val_nw (n := (1534 - j) * 2 ^ 52) (by omega) (by omega)
      unfold scaleW
      rw [e]
      refine ⟨f, ?_⟩
      have c : ((2 ^ 52 + 0 : ℕ) : ℝ) = 2 ^ (52 : ℤ) := by norm_num
      rw [u, wordAbs, show (1534 - j) * 2 ^ 52 % 2 ^ 52 = 0 by omega,
        show (1534 - j) * 2 ^ 52 / 2 ^ 52 = 1534 - j by omega, c, ← zpow_add₀ (by norm_num)]
      exact congrArg (fun k : ℤ => (2 : ℝ) ^ k) (by omega)
    obtain ⟨fS, vS⟩ := hS
    have hhi : (2 : ℝ) ^ n ≤ 2 ^ (511 : ℤ) := zpow_le_zpow_right₀ (by norm_num) n2
    have hlo : (2 : ℝ) ^ (-512 : ℤ) ≤ 2 ^ n := zpow_le_zpow_right₀ (by norm_num) n1
    have cap : ∀ z : ℝ, |z| ≤ 4 → |z * 2 ^ n| ≤ 2 ^ (1023 : ℤ) := fun z hz => by
      rw [abs_mul, abs_of_pos pn]
      refine (mul_le_mul hz hhi pn.le (by norm_num)).trans ?_
      norm_num
    have av : |v| = v := abs_of_pos v0
    have bhl := H.hl
    rw [av] at bhl
    have bhv := H.hv
    rw [av] at bhv
    have bp : |val (pM m y)| ≤ 16 / 10 := by
      have h := abs_sub_abs_le_abs_sub (val (pM m y)) (v - val (tlM m y))
      have h' : |v - val (tlM m y)| ≤ v + 1 / 2 ^ 39 :=
        (abs_sub _ _).trans (by rw [av]; linarith only [btl])
      have e : val (pM m y) - (v - val (tlM m y)) = val (pM m y) + val (tlM m y) - v := by ring
      rw [e] at h
      linarith only [h, h', bhv, v2, v0]
    have lp : 1 / 2 ≤ val (pM m y) := by
      have h1 := (abs_le.1 bhv).1
      have h2 := (abs_le.1 btl).2
      linarith only [h1, h2, v1, v2]
    obtain ⟨fh, vh⟩ := mulM_spec m H.fh fS (by rw [vS]; exact cap _ (bp.trans (by norm_num)))
    obtain ⟨fl, vl⟩ := mulM_spec m H.fl fS (by
      rw [vS]; exact cap _ (btl.trans (by norm_num)))
    rw [vS] at vh vl
    have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * 2 ^ (-512 : ℤ) := by norm_num
    have vh' : val (ExecFloat.Binary.mul (pM m y) (scaleW w) m) = val (pM m y) * 2 ^ n := by
      have p0 : 0 < val (pM m y) := by linarith only [lp]
      rw [vh, roundAtM_mul_two_zpow m n (by
        rw [abs_of_pos p0]
        exact (show (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 by norm_num).trans lp) (by
        rw [abs_of_pos (mul_pos p0 pn)]
        exact low.trans (mul_le_mul lp hlo (two_zpow_pos _).le p0.le)),
        roundAtM_of_onGrid m (onGrid_val H.fh)]
    have el : |val (ExecFloat.Binary.mul (tlM m y) (scaleW w) m) - val (tlM m y) * 2 ^ n| ≤
        1 / 2 ^ 90 * 2 ^ n := by
      rw [vl]
      refine (roundAtM_err m _).trans ?_
      have h1 : 2 * u * |val (tlM m y) * 2 ^ n| ≤ 1 / 2 ^ 91 * 2 ^ n := by
        rw [abs_mul, abs_of_pos pn, show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num]
        have := mul_le_mul_of_nonneg_right btl pn.le
        linarith only [this]
      have h2 : 2 * η ≤ 1 / 2 ^ 91 * 2 ^ n := by
        have : 2 * η ≤ 1 / 2 ^ 91 * (2 : ℝ) ^ (-512 : ℤ) := by unfold η; norm_num
        exact this.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
      linarith only [h1, h2]
    set Hh := ExecFloat.Binary.mul (pM m y) (scaleW w) m with hHh
    set Ll := ExecFloat.Binary.mul (tlM m y) (scaleW w) m with hLl
    clear_value Hh Ll
    have vn : 0 < v * 2 ^ n := mul_pos v0 pn
    have vq : 1 / 2 * 2 ^ n ≤ v * 2 ^ n := mul_le_mul_of_nonneg_right (by linarith only [v1]) pn.le
    have H' : NearDD (ExecFloat.Binary.ofNatBits wE63) Hh Ll (v * 2 ^ n) (1 / 2 ^ 63) (17 / 2 ^ 69) := by
      refine ⟨fh, fl, H.fE, H.hE, by norm_num, by positivity, by norm_num, ?_, ?_, ?_, ?_⟩
      · rw [abs_of_pos vn]
        have e : val Hh + val Ll - v * 2 ^ n =
            (val (pM m y) + val (tlM m y) - v) * 2 ^ n + (val Ll - val (tlM m y) * 2 ^ n) := by
          rw [vh']; ring
        have h1 : |(val (pM m y) + val (tlM m y) - v) * 2 ^ n| ≤ 1 / 2 ^ 65 * v * 2 ^ n := by
          rw [abs_mul, abs_of_pos pn]; exact mul_le_mul_of_nonneg_right bhv pn.le
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add h1 el).trans ?_)
        linarith only [vq, vn]
      · rw [abs_of_pos vn]
        have h := abs_sub_abs_le_abs_sub (val Ll) (val (tlM m y) * 2 ^ n)
        have h' : |val (tlM m y) * 2 ^ n| ≤ 1 / 2 ^ 39 * 2 ^ n := by
          rw [abs_mul, abs_of_pos pn]; exact mul_le_mul_of_nonneg_right btl pn.le
        linarith only [h, h', el, vq, pn]
      · rw [abs_of_pos vn]
        refine le_trans ?_ vq
        have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 * 2 ^ (-512 : ℤ) := by norm_num
        exact this.trans (mul_le_mul_of_nonneg_left hlo (by norm_num))
      · rw [abs_of_pos vn]
        refine (mul_le_mul v2 hhi pn.le (by norm_num)).trans ?_
        norm_num
    rw [ev]
    exact endsDD_enclX m H' (by rw [← ev]; exact hin x hx hpos)
  · rw [hslow (by unfold zero64; decide)]; exact e1
  · rw [hslow (by unfold Mathri.Rsqrt.nzero64; decide)]; exact e2
  · rw [hslow (by unfold inf64; decide)]; exact e3
  · have : ¬ nRange (bits64 x) := fun h => by
      obtain ⟨-, p, -⟩ := range_spec h
      linarith only [p, hneg]
    rw [hslow this]; exact e4 x hx hneg
  · rw [hslow (by unfold ninf64; decide)]; exact e5
  · have : ¬ nRange (bits64 x) := fun h => sp64_nan_not_fin hx (range_spec h).1
    rw [hslow this]; exact e6 x hx

/-- `mathri_rsqrt_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := Mathri.Rsqrt.rsqrtIn
  onRun f := RsqrtSpec64In f
  promise_iff f := by
    show RsqrtSpec64In f.run ↔ RsqrtSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Rsqrt.F64.AnyMode.NoFma.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Rsqrt.F64.AnyMode.NoFma.inFn_spec"

end Mathri.Rsqrt.F64.AnyMode.NoFma
