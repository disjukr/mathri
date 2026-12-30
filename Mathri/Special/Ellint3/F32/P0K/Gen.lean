/-
`mathri_ellint_3f_p0k` (docs/ellint_3.md): the incomplete elliptic integral of the third kind in binary32 within `1 + κ` ulp, with no
axiom; within `ulp Π + 2^-24·|φ·∂Π/∂φ|` (`p0_strong`), and within one ulp for `ν ≤ 1` and before a pole (`p0_ulp`). Around the bodies of
`mathri_sin_p9` and `mathri_cos_p9` (`p0`) or of their FMA-free variants (`p0NoFma`).
-/
module

public import Mathri.Special.Ellint3.F32.Spec
public import Mathri.Sin.F64.P9.GenFull
public import Mathri.Cos.F64.P9.GenFull
public import Mathri.Sin.F64.P9.NoFma
public import Mathri.Cos.F64.P9.NoFma

@[expose] public section

namespace Mathri.Special.Ellint3.F32.P0K.Gen

def fn : IR.Fn3 := pi3Fn true "sin_p9_full" "cos_p9_full" Mathri.Sin.F64.P9.GenFull.certified.fn Mathri.Cos.F64.P9.GenFull.certified.fn "mathri_ellint_3f_p0k"

def fnNoFma : IR.Fn3 := pi3Fn false "sin_p9_nf_frame" "cos_p9_nf" Mathri.Sin.F64.P9.NoFma.certified.fn Mathri.Cos.F64.P9.NoFma.certified.fn "mathri_ellint_3f_p0k"

theorem fn_run : pi3F true Mathri.Sin.F64.P9.GenFull.certified.fn.run Mathri.Cos.F64.P9.GenFull.certified.fn.run = fn.run := by
  funext k n x; exact (pi3Fn_run _ _ _ _ _ _ k n x).symm

theorem fnNoFma_run : pi3F false Mathri.Sin.F64.P9.NoFma.certified.fn.run Mathri.Cos.F64.P9.NoFma.certified.fn.run = fnNoFma.run := by
  funext k n x; exact (pi3Fn_run _ _ _ _ _ _ k n x).symm

/-- Within `1 + κ` ulp. -/
def p0 : Certified32 where
  fn := fn
  p := 0
  theorem_ := "Mathri.Special.Ellint3.F32.P0K.Gen.p0"
  sound := Eq.mp (congrArg (Spec32 · 0) fn_run)
    (pi3F_spec true Mathri.Sin.F64.P9.GenFull.certified.sound Mathri.Cos.F64.P9.GenFull.certified.sound le_rfl le_rfl)

/-- Within `1 + κ` ulp, without FMA. -/
def p0NoFma : Certified32 where
  fn := fnNoFma
  p := 0
  theorem_ := "Mathri.Special.Ellint3.F32.P0K.Gen.p0NoFma"
  sound := Eq.mp (congrArg (Spec32 · 0) fnNoFma_run)
    (pi3F_spec false Mathri.Sin.F64.P9.NoFma.certified.sound Mathri.Cos.F64.P9.NoFma.certified.sound le_rfl le_rfl)

/-- **The term of `φ` alone suffices.** -/
theorem p0_strong : Strong32 p0.fn.run 0 := Eq.mp (congrArg (Strong32 · 0) fn_run)
  (pi3F_strong true Mathri.Sin.F64.P9.GenFull.certified.sound Mathri.Cos.F64.P9.GenFull.certified.sound le_rfl le_rfl)

theorem p0NoFma_strong : Strong32 p0NoFma.fn.run 0 := Eq.mp (congrArg (Strong32 · 0) fnNoFma_run)
  (pi3F_strong false Mathri.Sin.F64.P9.NoFma.certified.sound Mathri.Cos.F64.P9.NoFma.certified.sound le_rfl le_rfl)

/-- **One ulp** for `ν ≤ 1`, and before a pole. -/
theorem p0_ulp : Ulp32 p0.fn.run 0 := Eq.mp (congrArg (Ulp32 · 0) fn_run)
  (pi3F_ulp true Mathri.Sin.F64.P9.GenFull.certified.sound Mathri.Cos.F64.P9.GenFull.certified.sound le_rfl le_rfl)

theorem p0NoFma_ulp : Ulp32 p0NoFma.fn.run 0 := Eq.mp (congrArg (Ulp32 · 0) fnNoFma_run)
  (pi3F_ulp false Mathri.Sin.F64.P9.NoFma.certified.sound Mathri.Cos.F64.P9.NoFma.certified.sound le_rfl le_rfl)

end Mathri.Special.Ellint3.F32.P0K.Gen
