/-
The value of `oscE` (`Mathri.Special.BesselN.F64.OscFn`) as a double: `oscV`, from the words of `OscVal`, `OsRed`, `OsSer`, `OsAm` and `OsMul`.
-/
module

public import Mathri.Special.BesselN.F64.OscVal
public import Mathri.Special.BesselN.F64.OsRed
public import Mathri.Special.BesselN.F64.OsSer
public import Mathri.Special.BesselN.F64.OsAm
public import Mathri.Special.BesselN.F64.OsMul
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.NoFma Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

/-- The word `c` of the entry `j` of the table of the sine and the cosine. -/
def osT (j : BitVec 32) (c : ℕ) : Binary64 := word (Sin.F64.TableData.T.ws.getD (4 * (j.toNat % 256) + c) 0).toNat

section
variable (b : Bool) (j : BitVec 32) (f : Binary64 × Binary64) (P Q : Binary64)

/-- `f²`, `cos f - 1` and `sin f - f`. -/
def osR2 : Binary64 := f.1 * f.1
def osCm : Binary64 := osR2 f * maD b (osR2 f) (maD b (osR2 f) (word 0xbf56c16c16c16c17) (word 0x3fa5555555555555)) (word 0xbfe0000000000000)
def osSm : Binary64 := f.1 * osR2 f * maD b (osR2 f) (maD b (osR2 f) (word 0xbf2a01a01a01a01a) (word 0x3f81111111111111)) (word 0xbfc5555555555555)
/-- `ch - sh·f`, the sine, and the low part of the cosine. -/
def osPr : Binary64 × Binary64 := prdD b (osT j 0) f.1
def osV : Binary64 × Binary64 := t2s (osT j 2) (-(osPr b j f).1)
def osSn : Binary64 := maD b (osT j 2) f.1 (osT j 0 * osCm b f + osT j 2 * osSm b f) + osT j 0
def osLo : Binary64 := osT j 3 - (osPr b j f).2 - maD b (osT j 1) f.1 (osT j 0 * f.2) + (osT j 2 * osCm b f - osT j 0 * osSm b f)
/-- `P·cos - Q·sin`, `P` without its 1. -/
def osW2 : Binary64 × Binary64 := t2s (osV b j f).1 (maD b ((osV b j f).1 + osLo b j f) P (-(osSn b j f * Q)))
def osW : Binary64 × Binary64 := nrmD ((osW2 b j f P Q).1, (osW2 b j f P Q).2 + ((osV b j f).2 + osLo b j f))
end

/-- The index: `K` of the phase, `off` and `64n` for `x > 2n`. -/
def osIx (l : Binary64) (H : BitVec 32 × Binary64 × Binary64) (off m : BitVec 32) (far : Prop) [Decidable far] : BitVec 32 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (osK l H.2.1))).setWidth 32 + H.1 + off + if far then (0#32 - m) <<< 6 else 0#32

/-- **The value of `oscE`.** -/
def oscV (b y : Bool) (n x : Binary64) (m : BitVec 32) : Binary64 :=
  let X := oX b n x
  let H := nfPHR X.1
  osY b (osA b (oR b n x) x) (osW b (osIx X.2 H (if y then 160#32 else 224#32) m (OFar n x)) (osF b X.2 H.2.1 H.2.2) (osP b (oU b n x) (oG b n x)) (osQ b (oU b n x) (oG b n x)))

end Mathri.Special.BesselN.F64
