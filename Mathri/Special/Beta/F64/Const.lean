/-
Constants of the binary64 `beta` and `lbeta` (docs/beta64.md): `log(2π)/2` as a pair (`wCSh`, `wCSl`, `cS_ok`), from Stirling's
series at `16`.
-/
module

public import Mathri.Special.Beta.F64.Real
public import Mathri.Special.Beta.F64.Tay
public import Mathri.Special.Beta.F64.Ops
import Mathri.Real.Log2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

def wCSh : ℕ := 0x3fed67f1c864beb5
def wCSl : ℕ := 0xbc865b5a1b7ff5df

private theorem near16 : lgNear 0 16 37084492585402284647033153909370285842 = true := by decide +kernel

/-- `log(2π)/2`. -/
theorem cS_ok : Ap (d64 wCSh, d64 wCSl) cS (1 / 2 ^ 62) 1 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wCSh) (q := 8277062471433909 / 9007199254740992) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wCSl) (q := -6292892054189535 / 162259276829213363391578010288128) (by decide +kernel)
  have h1 := lgNear_spec near16
  rw [show ((16 : ℕ) : ℝ) / 2 ^ 0 = 16 by norm_num] at h1
  have h2 := lG_stir (x := 16) le_rfl
  have hl : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have e : mu (1 / 16) = ((1 / 16 * (1 / 12 + 1 / 16 * (1 / 16) * (-1 / 360 + 1 / 16 * (1 / 16) * (1 / 1260 + 1 / 16 * (1 / 16) * (-1 / 1680 +
      1 / 16 * (1 / 16) * (1 / 1188 + 1 / 16 * (1 / 16) * (-691 / 360360 + 1 / 16 * (1 / 16) * (1 / 156 + 1 / 16 * (1 / 16) * (-3617 / 122400)))))))) : ℚ) : ℝ) := by
    unfold mu; push_cast; ring
  rw [hl, e] at h2
  obtain ⟨m1, m2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at m1; unfold Mathri.Real.ln2Hi at m2
  push_cast at m1 m2
  rw [show d64 wCSh = ExecFloat.Binary.ofNatBits wCSh from rfl, show d64 wCSl = ExecFloat.Binary.ofNatBits wCSl from rfl]
  refine ⟨f1, f2, ?_, ?_, ?_⟩
  · dsimp only
    rw [v1, v2]
    have a := abs_le.1 h1; have b := abs_le.1 h2
    push_cast at a b ⊢
    norm_num at a b m1 m2 ⊢
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, m1, m2]
  · dsimp only; rw [v1]; push_cast; rw [abs_of_pos (by norm_num)]; norm_num
  · dsimp only; rw [v2]; push_cast; rw [abs_of_neg (by norm_num)]; norm_num

end Mathri.Special.Beta.F64
