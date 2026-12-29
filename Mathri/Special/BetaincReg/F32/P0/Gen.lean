/-
`mathri_betainc_regf_p0` (docs/betainc_reg.md): the binary32 `I_x(a, b)` within an ulp, with FMA and without, from the bodies of the
FMA-free `mathri_exp_p0` and `mathri_expm1_p0`, with no axiom.
-/
module

public import Mathri.Special.BetaincReg.F32.Ends
public import Mathri.Special.GammaInc.F32.P0.Gen

@[expose] public section

namespace Mathri.Special.BetaincReg.F32.P0.Gen

open Mathri.Special.GammaInc.F32.P0.Gen (ker ker_ok)

/-- The C names; `t` ends those of the functions with a variant for FMA. -/
def names (t : String) : Names where
  ex := "exp_nf_frame"
  em := "expm1_nf_frame"
  lam := "betaincf_shift"
  lg0 := "betaincf_log"
  lg := "betaincf_log_2"
  rg := "betaincf_rgamma"
  g := "betaincf_stirling"
  e := "betaincf_exponent"
  s := "betaincf_correction" ++ t
  lo := "betaincf_fraction" ++ t
  gs := "betaincf_small_series"
  sm := "betaincf_small"
  mid := "betaincf_uniform" ++ t
  far := "betaincf_far" ++ t
  ker := "betaincf_kernel" ++ t

/-- With FMA. -/
def p0 : Certified32 where
  fn := fn "mathri_betainc_regf_p0" "betaincf_ends" (names "_fma") ker true
  p := 0
  theorem_ := "Mathri.Special.BetaincReg.F32.P0.Gen.p0"
  sound := fn_spec ker_ok _ _ _ _

/-- Without FMA. -/
def p0NoFma : Certified32 where
  fn := fn "mathri_betainc_regf_p0" "betaincf_ends" (names "") ker false
  p := 0
  theorem_ := "Mathri.Special.BetaincReg.F32.P0.Gen.p0NoFma"
  sound := fn_spec ker_ok _ _ _ _

end Mathri.Special.BetaincReg.F32.P0.Gen
