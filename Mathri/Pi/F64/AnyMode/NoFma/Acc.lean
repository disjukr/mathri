/-
The accurate path of `mathri_tanpi_in` without FMA outside round-to-nearest: the word of
`Mathri.Pi.accZCallTP`, computed by `Mathri.Tan.gTanQC` (one series for both kernels, the quotient
from the upper end of the rounding test). As the C function `c64_tanpi_any_accurate` (`accSCallTP`).
-/
module

import Mathri.IR.LinInline
public import Mathri.Pi.F64.IN.AccTan
public import Mathri.Tan.F64.AnyMode.NoFma.Acc
import all Mathri.Pi.F64.IN.AccTan

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.TMD FloatLib.Floats
  Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The accurate path of `tanpi_in`, from the word `xb` of `x` and the word `hx` of a double near
`tan(πx)`. -/
def gAccTPS (xb hx : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
    "Accurate path of tanpi_in: reduce |x| exactly, take the sine and the cosine and divide."
    (Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let sx ⇐ Gen.emit (.shr xb 63)
  gTanQC ppBn ax sx hx

/-- The accurate path on the input words `inp 0` (of `x`) and `inp 1` (of the candidate). -/
def gAccTPSX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  let h ⇐ Gen.emit (.inp 1)
  gAccTPS x h

/-- The accurate path of `tanpi_in` as MathriIR, on the two words on top of the context. -/
def accSIRTP (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccTPSX 0).1 (gAccTPSX 0).2

set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 2000 in
/-- **The accurate path from a candidate** (axiom `Mathri.TMD.tanpi_in_tmd`), for the word of a
double `u` within `2^-50` of `tan(πx)`. -/
theorem accSIRTP_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x u : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hw1 : ρ.word 1 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt .tan |val x|)
    (hu : Fin64 u) (hun : |val u - pifR .tan (val x)| ≤ 1 / 2 ^ 50 * |pifR .tan (val x)|) :
    TruncOK ((accSIRTP Γ).evalP pool ρ) (pifR .tan (val x)) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  obtain ⟨H, hHd⟩ : ∃ H, H = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) := ⟨_, rfl⟩
  rw [← hHd] at hw1
  have hHt : H.toNat % 2 ^ 63 = ExecFloat.Binary.toNatBits u % 2 ^ 63 := by
    rw [hHd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 u)]
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hS1, hS2, hC1, hC2, hlt, htr⟩ := ppTanZ_word hx hlo hhi hne
  rw [← hX] at he he' hS1 hS2 hC1 hC2 hlt htr
  have hK := tanKers_pp (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)
  obtain ⟨mz, ml, mu⟩ := tanCore_mag (sx := decide (X.toNat / 2 ^ 63 = 1)) hS1 hS2 hC1 hC2 hlt htr
  obtain ⟨mlo, mhi⟩ := word_near hu mz ml mu hun
  rw [← hHt] at mlo mhi
  have hS : Spec ρ gAccTPSX (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (ppTanBitsZ X.toNat))) := by
    unfold gAccTPSX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := H) (fun _ _ => by rw [← hw1]; rfl) fun hb vs1' e1' hhb => ?_
    refine Spec.last ?_ (fun vs hv => (⟨hxb.mono (by ext_tac), hhb.mono hv⟩ :
      Has vs xb X ∧ Has vs hb H)) fun _ _ _ h => h
    unfold gAccTPS
    refine Spec.start fun vs2 ⟨hx2, hh2⟩ => ?_
    refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs3 e3 hc => ?_
    refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
      (fun vs hv => sem_and (hx2.mono (by ext_tac)) (hc.mono hv)) fun ax vs4 e4 hax => ?_
    refine Spec.emit_step (w := X >>> 63) (fun vs hv => sem_shr (hx2.mono (by ext_tac)) 63)
      fun sx vs5 e5 hsx => ?_
    have h := gTanQC_spec ρ ppBn (ax := ax) (sx := sx) (hx := hb) (X := X) (H := H) (abs_word X)
      (Nat.mod_lt _ (by positivity)) he (by omega) (by rw [hK]; exact hS1) (by rw [hK]; exact hS2)
      (by rw [hK]; exact hC1) (by rw [hK]; exact hC2) (by rw [hK]; exact mlo) (by rw [hK]; exact mhi)
    rw [hK] at h
    exact Spec.last h (fun vs hv => ⟨hax.mono (by ext_tac), hsx.mono hv, hh2.mono (by ext_tac)⟩)
      fun _ _ _ h => h
  unfold accSIRTP
  generalize hG : gAccTPSX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => TruncOK r (pifR .tan (val x)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact htr

set_option compiler.extract_closed false in
/-- The accurate path of `tanpi_in` as the C function `c64_tanpi_any_accurate`, on the words of the
candidate and of `x` on top of the context. -/
def accSCallTP (Γ : List Ty) : Exp (.u64 :: .u64 :: Γ) .f64 :=
  .call (ps := [.u64, .u64]) (params := ["hb", "ux"]) "c64_tanpi_any_accurate" .cold
    (accSIRTP [.u64, .u64]) (.tcons (v# 0) (.tcons (v# 1) .tnil))

private theorem call_two {Γ : List Ty} {t : Ty} {prm : List String} (pool : ℕ → FloatLib.Floats.Binary32)
    (name : String) (h : Inline) (body : Exp [.u64, .u64] t) (a b : BitVec 64) (ρ : Env Γ) :
    (Exp.call (ps := [.u64, .u64]) (params := prm) name h body (.tcons (v# 0) (.tcons (v# 1) .tnil))).evalP
        pool (.cons b (.cons a ρ)) = body.evalP pool (.cons a (.cons b .nil)) := rfl

attribute [local irreducible] accSIRTP in
theorem accSCallTP_top (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (a b : BitVec 64) (ρ : Env Γ) :
    (accSCallTP Γ).evalP pool (.cons b (.cons a ρ)) =
      (accSCallTP []).evalP pool (.cons b (.cons a .nil)) := by
  rw [accSCallTP, accSCallTP, call_two, call_two]

attribute [local irreducible] accSIRTP in
/-- **It is a strict truncation of `tan(πx)`** (axiom `Mathri.TMD.tanpi_in_tmd`). -/
theorem accSCallTP_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty}
    (ρ : Env (.u64 :: .u64 :: Γ)) {x u : Binary64}
    (hw : ρ.word 1 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hw0 : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt .tan |val x|)
    (hu : Fin64 u) (hun : |val u - pifR .tan (val x)| ≤ 1 / 2 ^ 50 * |pifR .tan (val x)|) :
    TruncOK ((accSCallTP Γ).evalP pool ρ) (pifR .tan (val x)) := by
  cases ρ with
  | cons b ρ =>
  cases ρ with
  | cons w ρ =>
  have eb : b = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) := (word_cons_zero _ _).symm.trans hw0
  have ew : w = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) := by
    refine Eq.trans ?_ hw
    exact (word_cons_zero ρ w).symm
  subst eb ew
  rw [accSCallTP, call_two]
  exact accSIRTP_eval pool _ (word_cons_zero _ _) (by rw [Env.word]; exact word_cons_zero _ _)
    hx hlo hhi hne hu hun

end Mathri.Pi
