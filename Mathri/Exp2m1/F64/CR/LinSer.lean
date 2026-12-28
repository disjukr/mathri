/-
The series accurate path of the correctly rounded binary64 `2^x - 1` on `2^-53 ≤ |x| < 23/256` as
a straight-line word program, proved to compute its Nat model: from the word `w` of `x`,
`A = ⌊arcA w·L/2^192⌋ ≈ |x|·log 2·2^190` (`atan`'s `gDec`, `gA`, `L = ⌊log 2·2^192⌋`), `tanh`'s
series on `A` (`Mathri.Sinh.gSerXY`), `V = smV (arcS w) A` and `atan`'s output, one
program per sign (`gE2SP`, `gE2SN`) as in `expm1` (`Mathri.Expm1.gEmSP`).
-/
module

public import Mathri.Exp2m1.F64.CR.AccS
public import Mathri.Sinh.F64.CR.TanhLinSer
public import Mathri.Atan.F64.CR.LinAtan
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.IR.Lin FloatLib.Floats
open Mathri.Atan (aF arcA arcE arcM arcS arcOut gDec gDec_spec gA gA_spec gA_val arcE_lt arcM_lt gArcOut
  gArcOut_spec)
open Mathri.Sinh (gSerXY)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `⌊log 2·2^192⌋`. -/
def wL192 : ℕ := Mathri.Real.ln2N256 / 2 ^ 64

/-- `A ≈ |x|·log 2·2^190`, from the word `w` of `x`. -/
def e2A (w : ℕ) : ℕ := arcA w * wL192 / 2 ^ 192

/-- The output word of the series path. -/
def e2AccSW (w : ℕ) : ℕ := arcOut (smV (arcS w) (e2A w)) (arcS w)

/-- The 6 limbs of `e2A w`, from the word `xb` of `w`. -/
def gSerA (c : ℕ × ℕ × ℕ) (xb : ℕ) : Gen (List ℕ) := do
  let d ⇐ Gen.noted "A = floor(|x| * log 2 * 2^190): decode x, multiply by floor(log 2 * 2^192)"
    (gDec c xb)
  let A0 ⇐ gA c d.2.1 d.2.2.2.1
  let Cl ⇐ constLimbs wL192 6
  gMulShr c A0 Cl 6 0 6

theorem wL192_lt : wL192 < 2 ^ 192 := by unfold wL192 Mathri.Real.ln2N256; norm_num

theorem gSerA_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {xb w : ℕ} (hw : w < 2 ^ 64) (hA : arcA w < 2 ^ 192) :
    Spec ρ₀ (gSerA c xb) (fun vs => Cst vs c ∧ Has vs xb (ow w)) (fun o vs => LV vs o 6 (e2A w)) := by
  unfold gSerA
  refine Spec.start fun vs0 ⟨hc, hx⟩ => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono hv⟩)
    fun d vs1 e1 ⟨_, hE, _, hm, _⟩ => ?_
  refine Spec.gen_step (gA_spec ρ₀ (c := c) (arcE_lt w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono hv, hm.mono hv⟩) fun A0 vs2 e2 hAl => ?_
  have hM1 : 1 ≤ arcM w := by unfold arcM; omega
  rw [gA_val hA hM1] at hAl
  refine Spec.gen_step (gConst_spec ρ₀ (c := wL192) (n := 6) wL192_lt) (fun _ _ => trivial)
    fun Cl vs3 e3 hCl => ?_
  have hb : arcM w * 2 ^ (arcE w - 885) * wL192 / 2 ^ (32 * 6 + 0) < 2 ^ (32 * 6) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hA wL192_lt.le (by positivity))
      (by norm_num)
  exact Spec.last (gMulShr_spec ρ₀ (c := c) (by norm_num) 6 (by norm_num) 6 hb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hAl.mono (by ext_tac), hCl.mono hv⟩) fun _ _ _ h => h

/-- The series on `x > 0`, from the word `xb` of `x`. -/
def gE2SP (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Series path, x > 0: A = x*log 2 (scale 2^190), X1 ~ cosh A, Y1 ~ sinh A"
    (Gen.noted "(2^197)"
      (gCst))
  let A ⇐ gSerA c xb
  let o ⇐ gSerXY c A
  let T ⇐ Gen.noted "V = (Y1 + X1 - 2^197) / 2^7 ~ (2^x - 1) * 2^190, then convert to binary64"
    (constLimbs (2 ^ 197) 7)
  let Sm ⇐ gAdd c o.2 o.1
  let P ⇐ gSubSat c (Sm.take 7) T
  let V ⇐ gShr c P 0 7 6
  gArcOut c V c.2.2

/-- The series on `x < 0`, from the word `xb` of `x`. -/
def gE2SN (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Series path, x < 0: A = |x|*log 2 (scale 2^190), X1 ~ cosh A, Y1 ~ sinh A"
    (Gen.noted "(2^197)"
      (gCst))
  let A ⇐ gSerA c xb
  let o ⇐ gSerXY c A
  let T ⇐ Gen.noted "V = (Y1 + 2^197 - X1) / 2^7 ~ (1 - 2^x) * 2^190, then convert with a minus"
    (Gen.noted "sign"
      (constLimbs (2 ^ 197) 7))
  let Sm ⇐ gAdd c o.2 T
  let P ⇐ gSubSat c (Sm.take 7) o.1
  let V ⇐ gShr c P 0 7 6
  gArcOut c V c.2.1

/-- The series, with `smXY` for `Mathri.Sinh.thXY`. -/
theorem gSerXY_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {A : List ℕ} {Av : ℕ} (hA : Av * 8 ≤ aF) :
    Spec ρ₀ (gSerXY c A) (fun vs => Cst vs c ∧ LV vs A 6 Av)
      (fun o vs => LV vs o.1 7 (smXY Av).1 ∧ LV vs o.2 7 (smXY Av).2) :=
  Mathri.Sinh.gSerXY_spec ρ₀ hA

/-- What the series needs of the word `w` of `x`. -/
structure E2SOK (w : ℕ) : Prop where
  lt : w < 2 ^ 64
  a192 : arcA w < 2 ^ 192
  a8 : e2A w * 8 ≤ aF
  x : (smXY (e2A w)).1 < 2 ^ 199
  y : (smXY (e2A w)).2 < 2 ^ 199
  v1 : 2 ^ 134 ≤ smV (arcS w) (e2A w)
  v2 : smV (arcS w) (e2A w) < 2 ^ 192

theorem gE2S_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : E2SOK w) :
    Spec ρ₀ (cond (arcS w) (gE2SN xb) (gE2SP xb)) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (e2AccSW w))) := by
  have hX := hok.x
  have hY := hok.y
  by_cases hs : arcS w = true
  · rw [hs]
    unfold gE2SN
    refine Spec.start fun vs0 hx => ?_
    refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gSerA_spec ρ₀ (c := c) hok.lt hok.a192)
      (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun A vs2a e2a hA => ?_
    refine Spec.gen_step (gSerXY_spec ρ₀ (c := c) hok.a8)
      (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono hv⟩) fun o vs2 e2 ⟨hX1, hY1⟩ => ?_
    refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 197) (n := 7) (by norm_num)) (fun _ _ => trivial)
      fun T vs3 e3 hT => ?_
    refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := o.2) (y := T) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), hY1.mono (by ext_tac), hT.mono hv⟩) fun Sm vs4 e4 hSm => ?_
    have lS : LV vs4 (Sm.take 7) 7 ((smXY (e2A w)).2 + 2 ^ 197) := hSm.take 7 (by norm_num) (by omega)
    refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := Sm.take 7) (y := o.1) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), lS.mono hv, hX1.mono (by ext_tac)⟩) fun P vs5 e5 hP => ?_
    have hV : smV (arcS w) (e2A w) = ((smXY (e2A w)).2 + 2 ^ 197 - (smXY (e2A w)).1) / 2 ^ (32 * 0 + 7) := by
      unfold smV; rw [ite_eq_left hs]
    have hb : ((smXY (e2A w)).2 + 2 ^ 197 - (smXY (e2A w)).1) / 2 ^ (32 * 0 + 7) < 2 ^ (32 * 6) := by
      rw [← hV]; exact hok.v2
    refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 0 (by norm_num) 6 hb)
      (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv⟩) fun V vs6 e6 hVl => ?_
    rw [← hV] at hVl
    have hone : Has vs6 c.2.1 (if true then 1 else 0) := hc.2.1.mono (by ext_tac)
    refine Spec.last (gArcOut_spec ρ₀ (c := c) (V := V) (Vv := smV (arcS w) (e2A w)) true hok.v1 hok.v2)
      (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, hone.mono hv⟩) fun _ _ _ h => ?_
    unfold e2AccSW; rw [hs]; rw [hs] at h; exact h
  · rw [Bool.eq_false_iff.2 hs]
    unfold gE2SP
    refine Spec.start fun vs0 hx => ?_
    refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gSerA_spec ρ₀ (c := c) hok.lt hok.a192)
      (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun A vs2a e2a hA => ?_
    refine Spec.gen_step (gSerXY_spec ρ₀ (c := c) hok.a8)
      (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono hv⟩) fun o vs2 e2 ⟨hX1, hY1⟩ => ?_
    refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 197) (n := 7) (by norm_num)) (fun _ _ => trivial)
      fun T vs3 e3 hT => ?_
    refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := o.2) (y := o.1) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), hY1.mono (by ext_tac), hX1.mono (by ext_tac)⟩)
      fun Sm vs4 e4 hSm => ?_
    have lS : LV vs4 (Sm.take 7) 7 ((smXY (e2A w)).2 + (smXY (e2A w)).1) := hSm.take 7 (by norm_num) (by omega)
    refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := Sm.take 7) (y := T) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), lS.mono hv, hT.mono (by ext_tac)⟩) fun P vs5 e5 hP => ?_
    have hV : smV (arcS w) (e2A w) = ((smXY (e2A w)).2 + (smXY (e2A w)).1 - 2 ^ 197) / 2 ^ (32 * 0 + 7) := by
      unfold smV; rw [ite_eq_right hs]
    have hb : ((smXY (e2A w)).2 + (smXY (e2A w)).1 - 2 ^ 197) / 2 ^ (32 * 0 + 7) < 2 ^ (32 * 6) := by
      rw [← hV]; exact hok.v2
    refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 0 (by norm_num) 6 hb)
      (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv⟩) fun V vs6 e6 hVl => ?_
    rw [← hV] at hVl
    have hz : Has vs6 c.2.2 (if false then 1 else 0) := hc.2.2.mono (by ext_tac)
    refine Spec.last (gArcOut_spec ρ₀ (c := c) (V := V) (Vv := smV (arcS w) (e2A w)) false hok.v1 hok.v2)
      (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, hz.mono hv⟩) fun _ _ _ h => ?_
    unfold e2AccSW; rw [Bool.eq_false_iff.2 hs] at h ⊢; exact h

end Mathri.Exp2m1
