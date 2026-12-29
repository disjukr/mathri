/-
`mathri_ellint_3_p0k` (docs/ellint_3.md): the incomplete elliptic integral of the third kind in binary64 within `1 + κ` ulp, with no axiom;
within `ulp Π + 2^-53·|φ·∂Π/∂φ|` (`p0_strong`), and within one ulp for `ν ≤ 1` (`p0_ulp`). `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Ellint3.F64.Spec
public import Mathri.Special.Ellint3.F64.EntryIR
public import Mathri.Special.Ellint3.F64.QuadIR
public import Mathri.Log2.F64.Inst
import Mathri.Special.Ellint3.F64.QuadFn

@[expose] public section

namespace Mathri.Special.Ellint3.F64.P0K.Gen

open Mathri.Log2.F64.Data (W)

def fn (b : Bool) : IR.Fn3D := pi3Fn b W (fun k n sh sl ch cl => quadC b W k n sh sl ch cl) "mathri_ellint_3_p0k"

theorem fn_run (b : Bool) : pi3F b W (quadP b W) = (fn b).run := by
  funext k n x; exact (pi3Fn_run b W (fun k n sh sl ch cl ρ => quadC_eval b W k n sh sl ch cl ρ) _ k n x).symm

theorem sound (b : Bool) : Spec64 (fn b).run 0 := by
  rw [← fn_run]; exact pi3F_spec (quad_qfn b Mathri.Log2.F64.Inst.inst) Mathri.Log2.F64.Inst.inst

theorem strong (b : Bool) : Strong64 (fn b).run 0 := by
  rw [← fn_run]; exact pi3F_strong (quad_qfn b Mathri.Log2.F64.Inst.inst) Mathri.Log2.F64.Inst.inst

theorem ulp (b : Bool) : Ulp64 (fn b).run 0 := by
  rw [← fn_run]; exact pi3F_ulp (quad_qfn b Mathri.Log2.F64.Inst.inst) Mathri.Log2.F64.Inst.inst

/-- Within `1 + κ` ulp. -/
def p0 : Certified64 where
  fn := fn true
  p := 0
  theorem_ := "Mathri.Special.Ellint3.F64.P0K.Gen.p0"
  sound := sound true

/-- Within `1 + κ` ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := fn false
  p := 0
  theorem_ := "Mathri.Special.Ellint3.F64.P0K.Gen.p0NoFma"
  sound := sound false

/-- **The term of `φ` alone suffices.** -/
theorem p0_strong : Strong64 p0.fn.run 0 := strong true

theorem p0NoFma_strong : Strong64 p0NoFma.fn.run 0 := strong false

/-- **One ulp** for `ν ≤ 1`. -/
theorem p0_ulp : Ulp64 p0.fn.run 0 := ulp true

theorem p0NoFma_ulp : Ulp64 p0NoFma.fn.run 0 := ulp false

end Mathri.Special.Ellint3.F64.P0K.Gen
