/-
`mathri_ellint_1f_p0` (docs/ellint_1.md): the incomplete elliptic integral of the first kind in binary32 within one ulp, with no
axiom, around the bodies of `mathri_sin_p9` and `mathri_cos_p9` (`p0`) or of their FMA-free variants (`p0NoFma`).
-/
module

public import Mathri.Special.Ellint1.F32.Proof
public import Mathri.Sin.F64.P9.GenFull
public import Mathri.Cos.F64.P9.GenFull
public import Mathri.Sin.F64.P9.NoFma
public import Mathri.Cos.F64.P9.NoFma

@[expose] public section

namespace Mathri.Special.Ellint1.F32.P0.Gen

/-- Within one ulp. -/
def p0 : Certified32 where
  fn := ellFn true (core1 true) (one1IR true "ellint_1f_shell") "ellint_1f_shell" "sin_p9_full" "cos_p9_full"
    Mathri.Sin.F64.P9.GenFull.certified.fn Mathri.Cos.F64.P9.GenFull.certified.fn "mathri_ellint_1f_p0"
  p := 0
  theorem_ := "Mathri.Special.Ellint1.F32.P0.Gen.p0"
  sound := by
    have h := ell1F_spec true true Mathri.Sin.F64.P9.GenFull.certified.sound Mathri.Cos.F64.P9.GenFull.certified.sound le_rfl le_rfl
    refine Eq.mp (congrArg (Spec32 · 0) ?_) h
    funext k x
    exact (ellFn_run _ _ _ _ _ _ _ _ _ k x).symm

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified32 where
  fn := ellFn false (core1 false) (one1IR false "ellint_1f_nofma_shell") "ellint_1f_nofma_shell" "sin_p9_nf_frame" "cos_p9_nf"
    Mathri.Sin.F64.P9.NoFma.certified.fn Mathri.Cos.F64.P9.NoFma.certified.fn "mathri_ellint_1f_p0"
  p := 0
  theorem_ := "Mathri.Special.Ellint1.F32.P0.Gen.p0NoFma"
  sound := by
    have h := ell1F_spec false false Mathri.Sin.F64.P9.NoFma.certified.sound Mathri.Cos.F64.P9.NoFma.certified.sound le_rfl le_rfl
    refine Eq.mp (congrArg (Spec32 · 0) ?_) h
    funext k x
    exact (ellFn_run _ _ _ _ _ _ _ _ _ k x).symm

end Mathri.Special.Ellint1.F32.P0.Gen
