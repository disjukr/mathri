/-
The binary64 `exp10m1` outside round-to-nearest, in the caller's mode for `|x| < 307`: every
`mathri_exp10m1_pN` with FMA runs `bxF` (`Mathri.AltMode64`), and `mathri_exp10m1_cr` first tries
`bxCRF` (`Mathri.AltDir64`).
-/
module

public import Mathri.Exp10m1.F64.AnyMode.Ker
public import Mathri.Exp10m1.F64.P0.Gen
public import Mathri.Exp10m1.F64.P8.Gen
public import Mathri.Exp10m1.F64.P9.Gen
public import Mathri.Exp10m1.Promise
public import Mathri.Promise.Alt64
public import Mathri.Promise.AltDir64
import Mathri.Expm1.F64.AnyMode.BaseSpec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp10m1.F64.AnyMode.Inst

open Mathri.IR Mathri.Exp10m1 Mathri.Expm1 Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The promise of `mathri_exp10m1_<acc>`, of the function a program computes. -/
def on64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Exp10m1Spec64CR g
  | .p n => Exp10m1Spec64 g n

/-- The word of `307`. -/
def wBnd : BitVec 64 := 0x4073300000000000#64

private theorem base_cond {x : Binary64} (h : alt64Cond wBnd x) : Fin64 x ∧ |val x| < 307 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wBnd.toNat = 0x4073300000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x4073300000000000) (by norm_num)).1 h
  rwa [show wordAbs 0x4073300000000000 = 307 by unfold wordAbs; norm_num] at this

theorem value_eq (t : ℝ) : Real.exp (t * Real.log 10) - 1 = e10m1 t := by
  unfold e10m1
  rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num)]

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes below `wBnd`, and keeps `±0`. -/
theorem alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : Exp10m1Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 307 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (e10m1 (val x))| ≤ ulp (e10m1 (val x)))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : Exp10m1Spec64 (f.runAlt64 g wBnd m) p := by
  obtain ⟨hp0, hhi, hnan, hinf, hninf, hzero⟩ := hf
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wBnd x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wBnd m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wBnd x) → f.runAlt64 g wBnd m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g wBnd m x = f.run x :=
    fun x hx => hrn x (fun h => absurd (base_cond h.2).1 hx)
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wBnd x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := hg m hd x hx (base_cond hc'.2).2
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (e10m1 (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      exact le_mul_of_one_le_left h0 h1
    · rw [hrn x hc']; exact hp0 x hx hlt
  · have hc' : ¬ (m ≠ .nearest ∧ alt64Cond wBnd x) := fun h => by
      have h1 := (abs_lt.1 (base_cond h.2).2).2
      have h2 : e10m1 (val x) < 2 ^ 1024 := by
        have a : (10 : ℝ) ^ val x ≤ (10 : ℝ) ^ ((307 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [h1])
        rw [Real.rpow_natCast] at a
        have b : (10 : ℝ) ^ 307 < 2 ^ 1024 := by norm_num
        unfold e10m1; linarith only [a, b]
      exact absurd hge (not_le.2 h2)
    rw [hrn x hc']; exact hhi x hx hge
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc))]
    exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wBnd x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact hz m hd x hx h0
    · rw [hrn x hc']; exact hzero x hx h0

/-- The faithful program of every mode, printed as `name`. -/
def anyB (name : String) : Fn1D := bxFn base kerIR name

/-- `c` with `anyB`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedExp10m1) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨exp10m1, on64, fun _ a => by cases a <;> exact Iff.rfl, ofExp10m1 c, anyB name, wBnd,
    fun m hm => alt64_spec hp c.sound
      (fun m hm x hx hxa => by
        unfold anyB; rw [bxFn_runM kerIR_eval, ← value_eq]
        exact bx_spec baseOK hm hx hxa)
      (fun m _ x hx h0 => by unfold anyB; rw [bxFn_runM kerIR_eval]; exact bx_zero baseOK m hx h0)
      m hm, thm⟩

def p0 : AltMode64 := alt Exp10m1.F64.P0.Gen.certified (by decide) "mathri_exp10m1_p0_any"
  "Mathri.Exp10m1.F64.AnyMode.Inst.p0"
def p8 : AltMode64 := alt Exp10m1.F64.P8.Gen.certified (by decide) "mathri_exp10m1_p8_any"
  "Mathri.Exp10m1.F64.AnyMode.Inst.p8"
def p9 : AltMode64 := alt Exp10m1.F64.P9.Gen.certified (by decide) "mathri_exp10m1_p9_any"
  "Mathri.Exp10m1.F64.AnyMode.Inst.p9"

/-- `mathri_exp10m1_cr` in the directed modes on `2^-56 ≤ |x| < 307`. -/
def altDir : AltDir64 where
  func := "exp10m1"
  F := .mk fun x => (10 : ℝ) ^ x - 1
  alt := bxCRFn base kerIR "mathri_exp10m1_cr_any"
  -- `2^-56`: below it the polynomial path can underflow
  lo := wTinyB
  bound := wBnd
  anyMode := fun m _ x _ hl hc => by
    obtain ⟨hf, hxa⟩ := base_cond hc
    have h0 : 1 / 2 ^ 56 ≤ |val x| := by
      unfold alt64Cond at hl
      rw [word64_abs_toNat, show wTinyB.toNat = 0x3c70000000000000 from rfl] at hl
      exact (abs_cmp hf (c := 0x3c70000000000000) (by norm_num)
        (show wordAbs 0x3c70000000000000 = 1 / 2 ^ 56 by unfold wordAbs; norm_num)).2 hl
    rw [bxCRFn_runM kerIR_eval, Erased.out_mk]
    have h := bxCR_spec baseOK m hf h0 hxa
    rw [value_eq] at h
    exact h
  theorem_ := "Mathri.Exp10m1.F64.AnyMode.Inst.altDir"

end Mathri.Exp10m1.F64.AnyMode.Inst
