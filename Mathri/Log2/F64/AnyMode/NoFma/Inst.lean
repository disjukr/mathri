/-
The binary64 `log2` without FMA outside round-to-nearest, in the caller's mode: `mathri_log2_pN` runs
`Mathri.Log.lnaPNFn` (`Mathri.AltMode64`), `mathri_log2_in` the interval version `inAny`
(`Mathri.Registry.altInsNoFma`), and `mathri_log2_cr` first tries `Mathri.Log.lnaCRFn` (`altDir`,
`Mathri.AltDir64`).
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.Run
public import Mathri.Log2.F64.IN.Inst
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.Log2.F64.CR.NoFma.Data
public import Mathri.Log2.F64.P0.Gen
public import Mathri.Log2.F64.P3.GenNoFma
public import Mathri.Log2.F64.P20.Gen
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn
import Mathri.Log.F64.IN.Strict
import Mathri.Log2.F64.IN.Strict
import Mathri.Log2.F64.IN.Exact
import Mathri.IR.LinMode
import Mathri.Log2.F64.Red

@[expose] public section

namespace Mathri.Log2.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Log2 FloatLib.Floats
open Mathri.Log2.F64.AnyMode.Inst (wAll alt64_all)

set_option exponentiation.threshold 2000

/-- The tables and the polynomial of the kernel. -/
abbrev P : LFWords := Mathri.Log2.F64.CR.FastData.P

/-- The constants of the kernel without FMA. -/
abbrev N : LFWordsN := Mathri.Log2.F64.CR.NoFma.Data.N

theorem hP : LFAllN P N (Real.log 2) := Mathri.Log2.F64.CR.NoFma.Data.all

theorem hcE : decodes (lnaW P) (4 * (47 / 8 : ℚ) / 2 ^ 53) = true := by decide +kernel

/-- `mathri_log2_in` without FMA. -/
def inFn : Fn1DI := lnaInFn false true false P N (Mathri.Log2.accInCall Mathri.Log2.F64.Data.D) "mathri_log2_in"

theorem accNoRnd (Γ : List Ty) : (Mathri.Log2.accInCall Mathri.Log2.F64.Data.D Γ).noRnd = true := by
  simp only [Mathri.Log2.accInCall, Mathri.Log2.accInIR, Exp.noRnd, Bool.and_true]
  exact Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

theorem acc : LnaAcc true false (Real.log 2) (Mathri.Log2.accInF Mathri.Log2.F64.Data.D) where
  h2 := fun _ => rfl
  h10 := fun h => absurd h Bool.false_ne_true
  norm := by
    intro x hx hN h1 h2 _
    have hpos : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) hN
    have np : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n := by
      refine l64_notPow2 hx hpos fun c => h2 rfl (lna_pow2_of (by rw [lna_pre_norm hN hx] at c; exact c))
    have h := Mathri.Log2.F64.IN.Inst.accIn x hx hpos np
    rw [lna_word_norm hN hx] at h
    exact log2_strict hx h.2 ⟨hpos, np⟩
  sub := by
    intro x hs h2
    obtain ⟨hx, hpos, -, w⟩ := lna_word_sub hs
    have np : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n := by
      refine l64_notPow2 hx hpos fun c => h2 rfl (lna_pow2_of (by rw [lna_pre_sub hs] at c; exact c))
    have h := Mathri.Log2.F64.IN.Inst.accIn x hx hpos np
    rw [w] at h
    exact log2_strict hx h.2 ⟨hpos, np⟩

theorem inFn_spec (m : Mode) : Log2Spec64In (inFn.runM m) := by
  have e : inFn.runM m = lnaInF m false true false P N (Mathri.Log2.accInF Mathri.Log2.F64.Data.D) :=
    funext (lnaInFn_runM m false true false P N (Mathri.Log2.accInCall_ir _) accNoRnd _)
  rw [e]
  have h := lnaInF_spec m (e := false) (p2 := true) (p10 := false) hP (fun h => absurd h Bool.false_ne_true)
    Mathri.Log2.F64.CR.FastData.poly hcE acc
  exact h

/-- `mathri_log2_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := Mathri.Log2.log2In
  onRun f := Log2Spec64In f
  promise_iff f := by
    show Log2Spec64In f.run ↔ Log2Spec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Log2.F64.AnyMode.NoFma.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Log2.F64.AnyMode.NoFma.Inst.inFn_spec"

/-- The fast path of `mathri_log2_cr` without FMA in the directed modes, on the positive normal `x`. -/
def altDir : AltDir64 where
  func := "log2"
  F := .mk fun x => Real.logb 2 x
  alt := lnaCRFn false true P N "mathri_log2_cr_any"
  lo := Mathri.Log2.wMinN
  bound := 0x7ff0000000000000#64
  anyMode := fun m _ x _ _ _ => by
    rw [lnaCRFn_runM, Erased.out_mk]
    have h := lnaCRF_spec m (e := false) (p2 := true) hP (fun h => absurd h Bool.false_ne_true)
      (fun _ => rfl)
      Mathri.Log2.F64.CR.FastData.poly hcE x
    exact h
  theorem_ := "Mathri.Log2.F64.AnyMode.NoFma.Inst.altDir"

/-- The faithful program of every mode, printed as `name`. -/
def any (name : String) : Fn1D := lnaPNFn false P N name

theorem any_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log2Spec64 ((any name).runM m) 0 := by
  have e : (any name).runM m = lnaPNF m false P N := funext (lnaPNFn_runM m false P N name)
  rw [e]
  have he : false = true → ((Real.log 2) : ℝ) = 1 := fun h => absurd h Bool.false_ne_true
  have h := lnaPNF_spec m hm (e := false) hP he Mathri.Log2.F64.CR.FastData.poly hcE (by push_cast; norm_num)
  refine ⟨fun x hx hl => ?_, h.2⟩
  rw [zpow_zero, one_mul]
  exact h.1 x hx hl

/-- The program of `pN` without FMA within `2^p` ulp, `p ≥ 0`, run as the faithful `any` outside
round-to-nearest (`Mathri.AltMode64`). -/
def alt (c : Mathri.Log2.CertifiedLog2) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨Mathri.Log2.log2, Mathri.Log2.F64.AnyMode.Inst.log2On64, fun _ a => by cases a <;> exact Iff.rfl, Mathri.Log2.ofLog2 c, any name, wAll,
    fun m hm => alt64_all (P := (Log2Spec64 · c.p)) c.sound
      (fun m hm => ⟨fun x hx hl => F64.close_mono ((any_spec name hm).1 x hx hl) hp, (any_spec name hm).2⟩) m hm,
    thm⟩

def p0 : AltMode64 :=
  alt Mathri.Log2.F64.P0.Gen.noFma le_rfl "mathri_log2_p0_any"
    "Mathri.Log2.F64.AnyMode.NoFma.Inst.p0"

def p3 : AltMode64 :=
  alt Mathri.Log2.F64.P3.GenNoFma.certified (by decide) "mathri_log2_p3_any"
    "Mathri.Log2.F64.AnyMode.NoFma.Inst.p3"

def p20 : AltMode64 :=
  alt Mathri.Log2.F64.P20.Gen.noFma (by decide) "mathri_log2_p20_any"
    "Mathri.Log2.F64.AnyMode.NoFma.Inst.p20"

end Mathri.Log2.F64.AnyMode.NoFma.Inst
