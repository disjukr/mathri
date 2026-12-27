/-
`mathri_expf_p0_dir_scalar`: the FMA-free program that `mathri_expf_pN_scalar` runs outside
round-to-nearest. It is the correctly rounded `QuickInst.crNoFma` with the family's ends after its slow path
by selects (`Mathri.Exp2.e2SelFn`); its hot path stays as it is. Faithful in every mode.
-/
module

public import Mathri.Exp.F32.P0.DirSpec
public import Mathri.Exp.F32.P0.Spec
public import Mathri.Exp.F32.QuickInst
public import Mathri.Exp2.F32.AnyMode.CRSel
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Exp.F32.P0.GenDirScalar

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F32 (inf32 ninf32)

/-- `cr` with the ends after its slow path. -/
def dirFn : Fn1 :=
  e2SelFn wHiE32 wLoE32 QuickInst.crNoFma.fn "mathri_expf_p0_dir_scalar"

/-- The hot path of `cr` keeps `|x|` below the overflow bound. -/
theorem below : Below wHiE32 QuickInst.crNoFma.fn := by
  intro m pool x h
  have e : QuickInst.crNoFma.fn.body.testM m pool (.cons x .nil) =
      some ((F32.rangeE 0x37000000 wHiE32).evalM m pool (.cons x .nil)) := rfl
  rw [e, Option.some.injEq] at h
  exact ((F32.rangeE_iff m pool x (by decide) (by decide)).1 h).2

theorem spec (m : Mode) : ExpSpec32 (dirFn.runM m) 0 := by
  have h := efDir_spec (QuickInst.crNoFma_spec m)
  have eq : ∀ x : Binary32, ExecFloat.Binary.isNaN x = false →
      dirFn.runM m x = e2FGW wHiE32 wLoE32 (QuickInst.crNoFma.fn.runM m) x := fun x hx =>
    e2SelFn_eq m (by decide) (by decide) (by decide) (by decide) (le_refl _) (by decide) below _ hx
  have fin : ∀ x : Binary32, F32.Fin32 x →
      dirFn.runM m x = e2FGW wHiE32 wLoE32 (QuickInst.crNoFma.fn.runM m) x := fun x hx =>
    eq x (F32.not_nan_of_fin hx)
  refine ⟨fun x hx hv => ?_, fun x hx hv => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [fin x hx]; exact h.1 x hx hv
  · rw [fin x hx]; exact h.2.1 x hx hv
  · rw [fin x hx]; exact h.2.2.1 x hx hv
  · rw [dirFn, e2SelFn_nan m (by decide) (by decide) (le_refl _) (by decide) below _ hx]
    exact (QuickInst.crNoFma_spec m).2.1 x hx
  · rw [eq inf32 (by decide)]; exact h.2.2.2.2.1
  · rw [eq ninf32 (by decide)]; exact h.2.2.2.2.2

def noFma : CertifiedExpf where
  fn := dirFn
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.GenDirScalar.noFma"
  sound := expSpec32_rn (spec .nearest)

theorem noFma_any (m : Mode) : ExpSpec32 (noFma.fn.runM m) 0 := spec m

end Mathri.Exp.F32.P0.GenDirScalar
