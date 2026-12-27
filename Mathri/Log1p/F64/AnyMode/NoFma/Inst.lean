/-
The binary64 `log1p` without FMA outside round-to-nearest, in the caller's mode: `mathri_log1p_pN`
runs `Mathri.Log1p.AnyMode.NoFma.pnFn` (`Mathri.AltMode64`), `mathri_log1p_in` the interval version
`inAny` (`Mathri.Registry.altInsNoFma`), and `mathri_log1p_cr` first tries `crFn` (`altDir`,
`Mathri.AltDir64`).
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.InBody
public import Mathri.Log1p.F64.IN.Inst
public import Mathri.Log1p.F64.AnyMode.Inst
public import Mathri.Log.F64.CR.NoFma.Data
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.Log1p.F64.P0.NoFma
public import Mathri.Log1p.F64.P4.NoFma
public import Mathri.Log1p.F64.P12.NoFma
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn
import Mathri.F64.EndsSIR
import Mathri.F64.InShellM
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Log1p.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.F64 Mathri.Log1p Mathri.Log1p.AnyMode Mathri.Log1p.AnyMode.NoFma Mathri.Log Mathri.Log.LFN
  Mathri.Log2.F64.Data FloatLib.Floats
open Mathri.Log2.F64.AnyMode.Inst (wAll alt64_all)
open Mathri.Log1p.F64.AnyMode.Inst (on64)

set_option exponentiation.threshold 2000

/-- The arguments of the programs: the tables and the polynomial of the logarithm's `cr`. -/
def A : LPN :=
  ⟨true, false, Mathri.Log.F64.CR.FastData.P, Mathri.Log.F64.CR.NoFma.Data.N, 0x0020000000000000#64, 0#64⟩

theorem hA : LPNOK A 1 where
  all := Mathri.Log.F64.CR.NoFma.Data.all
  base := fun _ => rfl
  poly := ⟨_, _, 33 / 8, _, _, _, _, _, _, Mathri.Log.F64.CR.FastData.poly, by decide +kernel,
    by norm_num⟩

/-- The accurate path of `log1p_in`, on the word of `x`: `x` and its neighbor below `2^-54`, the series
below `2^-26`, else by the sign. -/
def slow : SlowIR := fun _ =>
  .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x3c90000000000000#64))
    (.let_ "e" (.iadd (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x8000000000000000#64))
      (.let_ "x" (.ofBits64 (v# 1)) (.let_ "e'" (v# 1) endsSIR)))
    (truncEndsIR (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word Mathri.Log1p.lpwSmall))
      (lpSInCall _)
      (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) (lpAccInCall D _)
        (lpNAccInCall Mathri.Atan.F64.CR.AccData.D D _))))

/-- What `slow` computes. -/
def slowF (x : Binary64) : Binary64 × Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x3c90000000000000 then
    endsSF x (absW x + 0x8000000000000000#64)
  else truncEnds
    (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x3e50000000000000 then lpSInF (bits64 x)
    else if (bits64 x).toNat < 0x8000000000000000 then lpAccInF D (bits64 x)
    else lpNAccInF Mathri.Atan.F64.CR.AccData.D D (bits64 x))

private theorem zIR_noRnd (g : ℕ → Lin.Gen ℕ) (Γ : List Ty) : (Mathri.Asinh.zIR g Γ).noRnd = true :=
  Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

theorem slow_ok (m : Mode) : SlowOK A 1 (fun _ => False) m slow slowF where
  p2 := fun h => absurd h Bool.false_ne_true
  eval := fun Γ x ρ => by
    have free : (slow Γ).noRnd = true := by
      simp only [slow, truncEndsIR, endsSIR, lpSInCall, lpAccInCall, lpNAccInCall, Exp.noRnd]
      simp only [Bool.and_eq_true, and_true, true_and]
      exact ⟨zIR_noRnd _ _, zIR_noRnd _ _, zIR_noRnd _ _⟩
    rw [Exp.evalM_of_noRnd m _ _ free]
    unfold slow slowF
    have eb : bits64 x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) := rfl
    have back : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat :
        Binary64) = x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]
    rw [eb]
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    by_cases a : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3c90000000000000#64).toNat
    · rw [ite_eq_left a, ite_eq_left (show _ < 0x3c90000000000000 from a)]
      simp only [endsSIR_eval, back]
    rw [ite_eq_right a, ite_eq_right (show ¬ _ < 0x3c90000000000000 from a)]
    refine truncEndsIR_eval _ _ ?_
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    by_cases b : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        Mathri.Log1p.lpwSmall.toNat
    · rw [ite_eq_left b, ite_eq_left (show _ < 0x3e50000000000000 from b), lpSInCall_ir]
    rw [ite_eq_right b, ite_eq_right (show ¬ _ < 0x3e50000000000000 from b)]
    by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat
    · rw [ite_eq_left c, ite_eq_left (show _ < 0x8000000000000000 from c), lpAccInCall_ir]
    rw [ite_eq_right c, ite_eq_right (show ¬ _ < 0x8000000000000000 from c), lpNAccInCall_ir]
  encl := fun x hx h1 h0 _ _ => by
    rw [div_one]
    have hw : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      exact ax_toNat x
    unfold slowF
    rw [hw]
    split_ifs with a b c
    · exact (lpIn_tiny hx a).2
    all_goals
      refine enclX_trunc ?_
      have h54 : 1 / 2 ^ 54 ≤ |val x| := by
        have := le_abs_of_ax hx (T := 969) (by norm_num) (by norm_num) (show 969 * 2 ^ 52 ≤
          ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega)
        rwa [show (((969 : ℕ) : ℤ) - 1023) = -54 by norm_num,
          show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num] at this
    · have h26 : |val x| < 1 / 2 ^ 26 := by
        have := abs_lt_of_ax hx (T := 997) (by norm_num)
          (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 by omega)
        rwa [show (((997 : ℕ) : ℤ) - 1023) = -26 by norm_num,
          show (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 by norm_num] at this
      exact lpSInCall_spec x hx h54 h26
    all_goals
      have h26 : 1 / 2 ^ 26 ≤ |val x| := by
        have := le_abs_of_ax hx (T := 997) (by norm_num) (by norm_num) (show 997 * 2 ^ 52 ≤
          ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega)
        rwa [show (((997 : ℕ) : ℤ) - 1023) = -26 by norm_num,
          show (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 by norm_num] at this
    · rw [sp64_bits] at c
      have pos : 0 < val x :=
        lt_of_le_of_ne ((val_word_sign x hx).1 c) (Ne.symm h0)
      exact lpAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
        Mathri.Log2.F64.Inst.linOK x hx h26 pos
    · rw [sp64_bits] at c
      have neg : val x < 0 :=
        lt_of_le_of_ne ((val_word_sign x hx).2.1 (by omega)) h0
      exact lpNAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
        Mathri.Log2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin
        x hx h26 neg h1

/-- `mathri_log1p_in` without FMA. -/
def inFn : Fn1DI := inFnP A slow id "mathri_log1p_in"

theorem inFn_spec (m : Mode) : Log1pSpec64In (inFn.runM m) := by
  have k : ∀ x, IsIn 1 (fun _ => False) x (inFn.runM m x) := fun x => by
    obtain ⟨r, e, h⟩ := inBody_spec hA (slow_ok m) (fun h => absurd h (by decide)) x
    have : inFn.runM m x = r := by
      unfold Fn1DI.runM inFn inFnP
      simp only [id_eq, Exp.evalM]
      rw [e]
    rwa [this]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x h hi => (k x).2.2.2.1 h hi, fun x hx h0 => (k x).2.2.2.2 hx h0⟩
  · have := (k x).1 hx h1 id
    rwa [div_one] at this
  · exact (k _).2.1 rfl
  · exact (k _).2.2.1 rfl

/-- `mathri_log1p_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := Mathri.Log1p.log1pIn
  onRun f := Log1pSpec64In f
  promise_iff f := by
    show Log1pSpec64In f.run ↔ Log1pSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Log1p.F64.AnyMode.NoFma.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Log1p.F64.AnyMode.NoFma.Inst.inFn_spec"

/-- The fast path of `mathri_log1p_cr` without FMA in the directed modes, `2^-1021 ≤ |x|`. -/
def altDir : AltDir64 where
  func := "log1p"
  F := .mk (fun v => Real.log (1 + v))
  alt := crFn A "mathri_log1p_cr_any"
  lo := 0x0020000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x hx hlo _ => by
    rw [Erased.out_mk]
    have h := crFn_spec hA m "mathri_log1p_cr_any" hx (fun t => by
      refine .inr ?_
      have h1 := tiny_le hx t
      have low : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x| := by
        have := le_abs_of_ax hx (T := 2) (by norm_num) (by norm_num) (show 2 * 2 ^ 52 ≤
          ExecFloat.Binary.toNatBits x % 2 ^ 63 by
          have := hlo
          unfold alt64Cond at this
          rw [ax_toNat] at this
          exact not_lt.1 this)
        rwa [show (((2 : ℕ) : ℤ) - 1023) = -1021 by norm_num] at this
      rw [div_one]
      exact tinyCr_e rfl m hm hx h1 low _)
    simp only [div_one] at h
    exact h
  theorem_ := "Mathri.Log1p.F64.AnyMode.NoFma.Inst.altDir"

/-- The faithful program of every mode, printed as `name`. -/
def any (name : String) : Fn1D := pnFn A name

theorem hB : LPInt A 1 (Mathri.Log1p.F64.AnyMode.Inst.args false) where
  ok := Mathri.Log1p.F64.AnyMode.Inst.ok false
  e := rfl
  wT := fun h => absurd h (by decide)
  pos := fun h => absurd h (by decide)
  sub := fun h => absurd h (by decide)

theorem any_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log1pSpec64 ((any name).runM m) 0 := by
  have h := pnFn_spec hA hB m hm name
  simp only [div_one] at h
  refine ⟨fun x hx hl => ?_, h.2⟩
  rw [zpow_zero, one_mul]
  exact h.1 x hx hl

/-- The program of `pN` without FMA within `2^p` ulp, `p ≥ 0`, run as the faithful `any` outside
round-to-nearest (`Mathri.AltMode64`). -/
def alt (c : CertifiedLog1p) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨log1p, on64, fun _ a => by cases a <;> exact Iff.rfl, ofLog1p c, any name, wAll,
    fun m hm => alt64_all (P := (Log1pSpec64 · c.p)) c.sound
      (fun m hm => ⟨fun x hx hl => F64.close_mono ((any_spec name hm).1 x hx hl) hp, (any_spec name hm).2⟩) m hm,
    thm⟩

def p0 : AltMode64 :=
  alt Mathri.Log1p.F64.P0.NoFma.p0 (by decide) "mathri_log1p_p0_any"
    "Mathri.Log1p.F64.AnyMode.NoFma.Inst.p0"

def p4 : AltMode64 :=
  alt Mathri.Log1p.F64.P4.NoFma.p4 (by decide) "mathri_log1p_p4_any"
    "Mathri.Log1p.F64.AnyMode.NoFma.Inst.p4"

def p12 : AltMode64 :=
  alt Mathri.Log1p.F64.P12.NoFma.p12 (by decide) "mathri_log1p_p12_any"
    "Mathri.Log1p.F64.AnyMode.NoFma.Inst.p12"

def p28 : AltMode64 :=
  alt Mathri.Log1p.F64.P28.Gen.log1p_p28NoFma (by decide) "mathri_log1p_p28_any"
    "Mathri.Log1p.F64.AnyMode.NoFma.Inst.p28"

end Mathri.Log1p.F64.AnyMode.NoFma.Inst
