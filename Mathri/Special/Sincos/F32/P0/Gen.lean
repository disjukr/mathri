/-
`mathri_sincosf_p0`: the binary32 `sin` and `cos` of one argument, each faithful, on every input, with no
axiom. Out of the short path it runs the programs that `mathri_sinf_p0` and `mathri_cosf_p0` run there.
-/
module

public import Mathri.Special.Sincos.F32.Fn
public import Mathri.Sin.F32.NoFma
public import Mathri.Cos.F32.NoFma

@[expose] public section

namespace Mathri.Special.Sincos.F32.P0.Gen

open Mathri.Sin.Row Mathri.NoFma

def p0 : Certified32 where
  fn := sc32Fn false kcubIR sinfP0.fn cosfP0.fn "sinf_p0_far" "cosf_p0_far" "mathri_sincosf_p0"
  theorem_ := "Mathri.Special.Sincos.F32.P0.Gen.p0"
  sound := by
    rw [funext (sc32Fn_run (fun p i r ρ => kcubIR_eval p i r ρ) _ _ _ _ _ _)]
    exact sc32F_spec (rwRed_ok false) kcub_ok sinfP0.sound cosfP0.sound

def p0NoFma : Certified32 where
  fn := sc32Fn true kcubNIR sinfP0.fn cosfP0.fn "sinf_p0_far" "cosf_p0_far" "mathri_sincosf_p0"
  theorem_ := "Mathri.Special.Sincos.F32.P0.Gen.p0NoFma"
  sound := by
    rw [funext (sc32Fn_run (fun p i r ρ => kcubNIR_eval p i r ρ) _ _ _ _ _ _)]
    exact sc32F_spec (rwRed_ok true) kcubN_ok sinfP0.sound cosfP0.sound

end Mathri.Special.Sincos.F32.P0.Gen
