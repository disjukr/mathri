/-
`mathri_exp2f_p0_dir_scalar`: the FMA-free program that `mathri_exp2f_p0_scalar`, `_p16_scalar` and `_p20_scalar` run outside
round-to-nearest. It is the correctly rounded `QuickInst.crNoFma` with the family's ends after its slow path
by selects (`Mathri.Exp2.e2SelFn`); its hot path stays as it is. Faithful in every mode.
-/
module

public import Mathri.Exp2.F32.P0.DirSpec
public import Mathri.Exp2.F32.P0.Spec
public import Mathri.Exp2.F32.QuickInst
public import Mathri.Exp2.F32.AnyMode.CRSel
public import Mathri.Exp2.F32.P16.NoFma
public import Mathri.Exp2.F32.P20.Gen
public import Mathri.Exp2.F32.P0.NoFma
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Exp2.F32.P0.GenDirScalar

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F32 (inf32 ninf32)

/-- `cr` with the ends after its slow path. -/
def dirFn : Fn1 :=
  e2SelFn wHi32 wLo32 QuickInst.crNoFma.fn "mathri_exp2f_p0_dir_scalar"

/-- The hot path of `cr` keeps `|x|` below the overflow bound. -/
theorem below : Below wHi32 QuickInst.crNoFma.fn := by
  intro m pool x h
  have e : QuickInst.crNoFma.fn.body.testM m pool (.cons x .nil) =
      some ((F32.rangeE e2FastLoW (e2FastLoW + e2FastSpanW)).evalM m pool (.cons x .nil)) := rfl
  rw [e, Option.some.injEq] at h
  exact Nat.lt_of_lt_of_le ((F32.rangeE_iff m pool x (by decide) (by decide)).1 h).2 (by decide)

theorem spec (m : Mode) : Exp2Spec32 (dirFn.runM m) 0 := by
  have h := e2Dir_spec (QuickInst.crNoFma_spec m)
  have eq : ∀ x : Binary32, ExecFloat.Binary.isNaN x = false →
      dirFn.runM m x = e2FGW wHi32 wLo32 (QuickInst.crNoFma.fn.runM m) x := fun x hx =>
    e2SelFn_eq m (by decide) (by decide) (by decide) (by decide) (le_refl _) (by decide) below _ hx
  have fin : ∀ x : Binary32, F32.Fin32 x →
      dirFn.runM m x = e2FGW wHi32 wLo32 (QuickInst.crNoFma.fn.runM m) x := fun x hx =>
    eq x (F32.not_nan_of_fin hx)
  refine ⟨fun x hx hv => ?_, fun x hx hv => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [fin x hx]; exact h.1 x hx hv
  · rw [fin x hx]; exact h.2.1 x hx hv
  · rw [fin x hx]; exact h.2.2.1 x hx hv
  · rw [dirFn, e2SelFn_nan m (by decide) (by decide) (le_refl _) (by decide) below _ hx]
    exact (QuickInst.crNoFma_spec m).2.1 x hx
  · rw [eq inf32 (by decide)]; exact h.2.2.2.2.1
  · rw [eq ninf32 (by decide)]; exact h.2.2.2.2.2

def noFma : CertifiedExp2f where
  fn := dirFn
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.GenDirScalar.noFma"
  sound := exp2Spec32_rn (spec .nearest)

theorem noFma_any (m : Mode) : Exp2Spec32 (noFma.fn.runM m) 0 := spec m

/-! The scalar `p16` and `p20`: the programs of the SPMD versions under other names, so that
scalar code can take `noFma` outside round-to-nearest. -/

def p0 : CertifiedExp2f where
  fn := { P0.NoFma.certified.fn with name := "mathri_exp2f_p0_scalar" }
  p := P0.NoFma.certified.p
  theorem_ := P0.NoFma.certified.theorem_
  sound := P0.NoFma.certified.sound

def p16 : CertifiedExp2f where
  fn := { P16.NoFma.certified.fn with name := "mathri_exp2f_p16_scalar" }
  p := P16.NoFma.certified.p
  theorem_ := P16.NoFma.certified.theorem_
  sound := P16.NoFma.certified.sound

def p20 : CertifiedExp2f where
  fn := { P20.Gen.p20NoFma.fn with name := "mathri_exp2f_p20_scalar" }
  p := P20.Gen.p20NoFma.p
  theorem_ := P20.Gen.p20NoFma.theorem_
  sound := P20.Gen.p20NoFma.sound

end Mathri.Exp2.F32.P0.GenDirScalar
