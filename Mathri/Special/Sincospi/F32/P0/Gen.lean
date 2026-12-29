/-
`mathri_sincospif_p0`: the binary32 `sin(πx)` and `cos(πx)` of one argument, each faithful, on every input,
with no axiom. With FMA one reduction for both (`Mathri.Special.Sincospi.F32.Fn`); without, the table-free
programs of `sinpif` and `cospif`.
-/
module

public import Mathri.Special.Sincospi.F32.Fn
public import Mathri.Pi.F32.P0.WideInst

@[expose] public section

namespace Mathri.Special.Sincospi.F32.P0.Gen

open Mathri.Pi Mathri.Pi.F32.P0.WideInst

def p0 : Certified32 where
  fn := scp32Fn k3IR sinpif_p0.fn cospif_p0.fn "sinpif_p0_slow" "cospif_p0_slow" "mathri_sincospif_p0"
  theorem_ := "Mathri.Special.Sincospi.F32.P0.Gen.p0"
  sound := by
    rw [funext (scp32Fn_run _ _ _ _ _)]
    exact ⟨lowFn_sin k3IR_ok k3_low sinpif_p0.sound _ _, cosF_spec k3_low cospif_p0.sound⟩

def p0NoFma : Certified32 where
  fn := bothFn sinpif_p0NoFma.fn cospif_p0NoFma.fn "sinpif_p0_nf_wide" "cospif_p0_nf_wide" "mathri_sincospif_p0"
  theorem_ := "Mathri.Special.Sincospi.F32.P0.Gen.p0NoFma"
  sound := ⟨sinpif_p0NoFma.sound, cospif_p0NoFma.sound⟩

end Mathri.Special.Sincospi.F32.P0.Gen
