/-
`KerOK`: what the ends of `Mathri.F64.ModeEnds` need of the double-double of the body.
-/
module

public import Mathri.Lgamma.F64.AnyMode.NoFma.Model
public import Mathri.F64.ModeEnds
public import Mathri.Lgamma.Spec
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Lgamma.F64.AnyMode.NoFma

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Tgamma
open Mathri.Tgamma.F64.AnyMode.NoFma (f2sM f2sM_spec)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the ends need of the body's double-double. -/
def KerOK (m : Mode) (x : Binary64) : Prop :=
  ∃ e B : ℝ, B ≤ 1 / 2 ^ 55 ∧
    NearDD (ExecFloat.Binary.ofNatBits wE62) (endM m x).1 (endM m x).2
      (Mathri.Lgamma.lgam (val x)) e B

theorem wE_val : Fin64 (ExecFloat.Binary.ofNatBits wE62 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wE62 : Binary64) = 1 / 2 ^ 62 := by
  obtain ⟨f, v⟩ := of_decodes (w := wE62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

/-- `NearDD` from a double-double within `2^-63` of `Y`. -/
theorem near_of {h l : Binary64} {Y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hv : |val h + val l - Y| ≤ 1 / 2 ^ 63 * |Y|) (hl : |val l| ≤ 1 / 4000 * |Y|)
    (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Y|) (h2 : |Y| ≤ 2 ^ (900 : ℤ)) :
    NearDD (ExecFloat.Binary.ofNatBits wE62) h l Y (1 / 2 ^ 62) (1 / 2 ^ 63) :=
  ⟨fh, fl, wE_val.1, wE_val.2, by norm_num, by positivity, by norm_num, hv, hl, h1, h2⟩

end Mathri.Lgamma.F64.AnyMode.NoFma
