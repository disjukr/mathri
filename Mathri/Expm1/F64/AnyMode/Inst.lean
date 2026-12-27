/-
The binary64 `expm1` outside round-to-nearest, in the caller's mode for `|x| < 708`: every
`mathri_expm1_pN` with FMA runs `emAnyF` (`Mathri.AltMode64`), and `mathri_expm1_cr` first tries
`emAnyCRF` (`Mathri.AltDir64`).
-/
module

public import Mathri.Expm1.F64.AnyMode.Fn
public import Mathri.Expm1.F64.QuickInst
public import Mathri.Expm1.F64.P17.Gen
public import Mathri.Expm1.Promise
public import Mathri.Promise.Alt64
public import Mathri.Promise.AltDir64
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1.F64.AnyMode.Inst

open Mathri.IR Mathri.Expm1 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The promise of `mathri_expm1_<acc>`, of the function a program computes. -/
def emOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Expm1Spec64CR g
  | .p n => Expm1Spec64 g n

/-- The word of `708`. -/
def wAnyEm : BitVec 64 := 0x4086200000000000#64

private theorem em_cond {x : Binary64} (h : alt64Cond wAnyEm x) : Fin64 x ∧ |val x| < 708 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAnyEm.toNat = 0x4086200000000000 from rfl] at h
  exact emAny_cond h

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes below `wAnyEm`, and keeps `±0`. -/
theorem em_alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : Expm1Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 708 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (Real.exp (val x) - 1)| ≤
        ulp (Real.exp (val x) - 1))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : Expm1Spec64 (f.runAlt64 g wAnyEm m) p := by
  obtain ⟨hp0, hhi, hnan, hinf, hninf, hzero⟩ := hf
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wAnyEm x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wAnyEm m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wAnyEm x) → f.runAlt64 g wAnyEm m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g wAnyEm m x = f.run x :=
    fun x hx => hrn x (fun h => absurd (em_cond h.2).1 hx)
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAnyEm x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := hg m hd x hx (em_cond hc'.2).2
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (Real.exp (val x) - 1) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      exact le_mul_of_one_le_left h0 h1
    · rw [hrn x hc']; exact hp0 x hx hlt
  · have hc' : ¬ (m ≠ .nearest ∧ alt64Cond wAnyEm x) := fun h => by
      have h1 := (abs_lt.1 (em_cond h.2).2).2
      have h2 := Real.log_two_gt_d9
      linarith only [h1, h2, hge]
    rw [hrn x hc']; exact hhi x hx hge
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc))]
    exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAnyEm x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact hz m hd x hx h0
    · rw [hrn x hc']; exact hzero x hx h0

/-- The faithful program of every mode, printed as `name`. -/
def anyEm (name : String) : Fn1D := emAnyFn Mathri.Exp.F64.Inst.E name

/-- `c` with `anyEm`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedExpm1) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨expm1, emOn64, fun _ a => by cases a <;> exact Iff.rfl, ofExpm1 c, anyEm name, wAnyEm,
    fun m hm => em_alt64_spec hp c.sound
      (fun m hm x hx hxa => by
        unfold anyEm; rw [emAnyFn_runM]; exact emAny_spec Mathri.Exp.F64.Inst.inst hm hx hxa)
      (fun m _ x hx h0 => by unfold anyEm; rw [emAnyFn_runM]; exact emAny_zero _ m hx h0)
      m hm, thm⟩

def p0 : AltMode64 := alt Expm1.F64.QuickInst.p0 (by decide) "mathri_expm1_p0_any"
  "Mathri.Expm1.F64.AnyMode.Inst.p0"
def p9 : AltMode64 := alt Expm1.F64.QuickInst.p9 (by decide) "mathri_expm1_p9_any"
  "Mathri.Expm1.F64.AnyMode.Inst.p9"
def p17 : AltMode64 := alt Expm1.F64.P17.Gen.certified (by decide) "mathri_expm1_p17_any"
  "Mathri.Expm1.F64.AnyMode.Inst.p17"

/-- `mathri_expm1_cr` in the directed modes on `2^-54 ≤ |x| < 708`. -/
def altDir : AltDir64 where
  func := "expm1"
  F := .mk fun x => Real.exp x - 1
  alt := emAnyCRFn Mathri.Exp.F64.Inst.E "mathri_expm1_cr_any"
  -- `2^-54`: below it the polynomial path can underflow
  lo := 0x3c90000000000000#64
  bound := wAnyEm
  anyMode := fun m _ x _ hl hc => by
    obtain ⟨hf, hxa⟩ := em_cond hc
    have h0 : 1 / 2 ^ 54 ≤ |val x| := by
      unfold alt64Cond at hl
      rw [word64_abs_toNat, show (0x3c90000000000000#64).toNat = 0x3c90000000000000 from rfl] at hl
      exact (abs_cmp hf (c := 0x3c90000000000000) (by norm_num)
        (show wordAbs 0x3c90000000000000 = 1 / 2 ^ 54 by unfold wordAbs; norm_num)).2 hl
    rw [emAnyCRFn_runM, Erased.out_mk]
    exact emAnyCR_spec Mathri.Exp.F64.Inst.inst m hf h0 hxa
  theorem_ := "Mathri.Expm1.F64.AnyMode.Inst.altDir"

end Mathri.Expm1.F64.AnyMode.Inst
