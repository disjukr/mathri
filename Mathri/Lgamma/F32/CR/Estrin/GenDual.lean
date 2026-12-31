/-
`mathri_lgammaf_cr` with FMA (docs/lgamma.md): in round-to-nearest the 44 cells of
`Mathri.Lgamma.F32.CR.Estrin.Gen`, whose fused operations are right in that mode alone; in the other modes of
C the same cells without FMA (`Mathri.Lgamma.F32.CR.Estrin.NoFma`), right in all of them.
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.Gen
public import Mathri.Lgamma.F32.CR.Estrin.NoFma

@[expose] public section

namespace Mathri.Lgamma.F32.CR.Estrin.GenDual

open Mathri.Lgamma Mathri.Tgamma Mathri.IR

/-- The program to nearest, without a test of the mode. -/
def rn : Fn1 :=
  poleRnFn (lgFast Data.T Data.U Data.Q) "lgammaf_cr_slow" CR.Gen.fn "mathri_lgammaf_cr"

/-- `mathri_lgammaf_cr`, with FMA. -/
def fn : Fn1 :=
  F32.dualFn "mathri_lgammaf_cr" rn
    ⟨"mathri_lgammaf_cr",
      .call (ps := [.f32]) (params := ["x"]) "lgammaf_cr_dir" .hot NoFma.fn.body (.tcons (v# 0) .tnil)⟩

theorem fn_runM (m : Mode) : fn.runM m = if m = .nearest then rn.run else NoFma.fn.runM m := by
  unfold fn
  rw [F32.dualFn_runM]
  rfl

/-- **`mathri_lgammaf_cr` with FMA is correctly rounded in the four rounding modes of C**, under
`Mathri.TMD.lgammaf_cell`. -/
theorem spec (m : Mode) (hm : lgmCMode m) : LgammaSpec32RM m (fn.runM m) := by
  rw [fn_runM]
  split_ifs with h
  · subst h
    have := Gen.spec .nearest
    unfold Gen.fn lgEstFn at this
    rwa [poleFn_runM, ite_eq_left rfl] at this
  · exact NoFma.spec m hm

/-- `mathri_lgammaf_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLgammafCR where
  fn := fn
  theorem_ := "Mathri.Lgamma.F32.CR.Estrin.GenDual.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ spec .nearest (Or.inl rfl)

end Mathri.Lgamma.F32.CR.Estrin.GenDual
