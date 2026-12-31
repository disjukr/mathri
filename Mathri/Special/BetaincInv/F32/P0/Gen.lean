/-
`mathri_betainc_reg_invf_p0` and `mathri_betaincc_reg_invf_p0` (docs/betainc_reg_inv.md): the inverses of the binary32 `I_x(a, b)` and
`1 - I_x(a, b)` in `x`, within an ulp, with FMA and without, with no axiom.
-/
module

public import Mathri.Special.BetaincInv.F32.Bound
public import Mathri.Special.BetaincReg.F32.P0.Gen

@[expose] public section

namespace Mathri.Special.BetaincInv.F32.P0.Gen

/-- The C names; `t` ends those of the functions with a variant for FMA. -/
def names (t : String) : Nms := ⟨BetaincReg.F32.P0.Gen.names t, "betaincinvf_", t⟩

/-- `mathri_betainc_reg_invf_p0` with FMA. -/
def p0 : Certified32 false where
  fn := fn "mathri_betainc_reg_invf_p0" "betainc_reg_invf_ends" (names "_fma") true false
  p := 0
  theorem_ := "Mathri.Special.BetaincInv.F32.P0.Gen.p0"
  sound := fn_spec _ _ _ _ _

/-- Without FMA. -/
def p0NoFma : Certified32 false where
  fn := fn "mathri_betainc_reg_invf_p0" "betainc_reg_invf_ends" (names "") false false
  p := 0
  theorem_ := "Mathri.Special.BetaincInv.F32.P0.Gen.p0NoFma"
  sound := fn_spec _ _ _ _ _

/-- `mathri_betaincc_reg_invf_p0` with FMA. -/
def c : Certified32 true where
  fn := fn "mathri_betaincc_reg_invf_p0" "betaincc_reg_invf_ends" (names "_fma") true true
  p := 0
  theorem_ := "Mathri.Special.BetaincInv.F32.P0.Gen.c"
  sound := fn_spec _ _ _ _ _

/-- Without FMA. -/
def cNoFma : Certified32 true where
  fn := fn "mathri_betaincc_reg_invf_p0" "betaincc_reg_invf_ends" (names "") false true
  p := 0
  theorem_ := "Mathri.Special.BetaincInv.F32.P0.Gen.cNoFma"
  sound := fn_spec _ _ _ _ _

end Mathri.Special.BetaincInv.F32.P0.Gen
