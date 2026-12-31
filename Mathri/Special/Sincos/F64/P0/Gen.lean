/-
`mathri_sincos_p0`: the binary64 `sin` and `cos` of one argument, each faithful, on every input, with no
axiom. Out of the short path it runs the whole programs behind `mathri_sin_p0` and `mathri_cos_p0`.
-/
module

public import Mathri.Special.Sincos.Spec
public import Mathri.Sin.F64.P0.SinCos
public import Mathri.Sin.F64.P0.NoFma.SinCos
public import Mathri.Sin.F64.P0.GenFull
public import Mathri.Cos.F64.P0.GenFull
public import Mathri.Sin.F64.P0.NoFma
public import Mathri.Cos.F64.P0.NoFma
public import Mathri.Sin.F64.ShortTable

@[expose] public section

namespace Mathri.Special.Sincos.F64.P0.Gen

open Mathri.Sin Mathri.Sin.F64.TableData

def p0 : Certified64 where
  fn := sinCosFn "mathri_sincos_p0" T.ws "sin_p0_full" "cos_p0_full" Sin.F64.P0.GenFull.certified.fn
    Cos.F64.P0.GenFull.certified.fn
  theorem_ := "Mathri.Special.Sincos.F64.P0.Gen.p0"
  sound := by
    rw [funext (sinCosFn_run _ _ _ _ _ _)]
    exact sinCosF_spec T_sh Sin.F64.P0.GenFull.certified.sound Cos.F64.P0.GenFull.certified.sound

def p0NoFma : Certified64 where
  fn := sinCosNFn "mathri_sincos_p0" T.ws "sin_p0_nf_full" "cos_p0_nf_full" Sin.F64.P0.NoFma.full.fn
    Cos.F64.P0.NoFma.full.fn
  theorem_ := "Mathri.Special.Sincos.F64.P0.Gen.p0NoFma"
  sound := by
    rw [funext (sinCosNFn_run _ _ _ _ _ _)]
    exact sinCosNF_spec T_sh Sin.F64.P0.NoFma.full.sound Cos.F64.P0.NoFma.full.sound

end Mathri.Special.Sincos.F64.P0.Gen
