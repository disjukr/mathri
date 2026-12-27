/-
The chain of exceptions of `Mathri.TMD.tan_in_tmd` before an accurate path of the interval `tan` that
also takes the word `hb` of a candidate: `Mathri.Tan.accTInIRG` with that second word.
-/
module

public import Mathri.Tan.F64.IN.Acc
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.SignBit
import all Mathri.Tan.F64.IN.Acc

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- The body of the cold function on `[ux, hb]`, for an accurate path `acc` on the same two words
on top. -/
def accTSIRG (acc : Exp [.u64, .u64, .u64, .u64, .u64] .f64) : Exp [.u64, .u64] .f64 :=
  .note (.rem "Accurate path of the interval tan, on the bits ux of x: the listed exceptions first,") <|
  .note (.rem "else the truncating accurate path, which takes hb, the bits of a double near tan x.") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (excIR (.and (v# 1) (.word 0x8000000000000000#64)) tanInZ
      (.let_ "hb" (v# 2) (.let_ "ux" (v# 2) acc)))

private theorem tanInZ_ok : ∀ p ∈ tanInZ, p.1 < 2 ^ 63 ∧ p.2 < 2 ^ 64 ∧
    TruncOK (ExecFloat.Binary.ofNatBits p.2 : Binary64)
      (Real.tan (val (ExecFloat.Binary.ofNatBits p.1 : Binary64))) := by
  intro p hp
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
  obtain ⟨hadj, hb1, hb2⟩ := tanInHard_adj h hh
  obtain ⟨a1, a2⟩ := (Mathri.TMD.tan_in_tmd).2 h hh
  exact ⟨hb1, hb2, truncOK_of_adjW hadj a1 a2⟩

set_option maxRecDepth 10000 in
/-- **The cold function is a strict truncation of `tan x`** (axiom `Mathri.TMD.tan_in_tmd`), for an
accurate path that is one off the exceptions. -/
theorem accTSIRG_eval (pool : ℕ → FloatLib.Floats.Binary32) {acc : Exp [.u64, .u64, .u64, .u64, .u64] .f64}
    {hb : BitVec 64} {x : Binary64} (hacc : ∀ (ρ : Env [.u64, .u64, .u64, .u64, .u64]),
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → ρ.word 1 = hb →
      (∀ h ∈ Mathri.TMD.tanInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) →
      TruncOK (acc.evalP pool ρ) (Real.tan (val x)))
    (hx : Fin64 x) :
    TruncOK ((accTSIRG acc).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons hb .nil)))
      (Real.tan (val x)) := by
  set ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hax : (ux &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : ux.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  -- `|x|` is the binary64 of the magnitude word
  have va : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      |val x| := by rw [← abs_eq_word, val_abs hx]
  have hsx := val_word_sign x hx
  have hZ := tanInZ_ok
  have hZm : ∀ h ∈ Mathri.TMD.tanInHard, (h.1, zW h.2.1 h.2.2) ∈ tanInZ :=
    fun h hh => List.mem_map.2 ⟨h, hh, rfl⟩
  unfold accTSIRG
  generalize tanInZ = L at hZ hZm
  simp only [Exp.evalP, Env.get]
  refine excIR_eval (Γ := [.u64]) pool (fun r => TruncOK r (Real.tan (val x)))
    (ux &&& 0x7fffffffffffffff#64) ux (.cons hb .nil) (.and (v# 1) (.word 0x8000000000000000#64))
    (.let_ "hb" (v# 2) (.let_ "ux" (v# 2) acc)) L ?_ ?_ (fun p hp => (hZ p hp).1.trans (by norm_num))
  · intro p hp _ he
    simp only [Exp.evalP, Env.get]
    obtain ⟨-, hp2, htr⟩ := hZ p hp
    rw [hax] at he
    rw [← he, va] at htr
    have fz := htr.1
    have hz : (BitVec.ofNat 64 p.2).toNat = p.2 := by rw [BitVec.toNat_ofNat]; omega
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have hsg : ux &&& 0x8000000000000000#64 = 0 :=
        and_sign_lt ux (by rw [BitVec.lt_def, hux]; exact hs)
      rw [hsg, show BitVec.ofNat 64 p.2 ^^^ 0 = BitVec.ofNat 64 p.2 from BitVec.xor_zero, hz,
        ← abs_of_nonneg (hsx.1 hs)]
      exact htr
    · have hsg : ux &&& 0x8000000000000000#64 = 0x8000000000000000#64 :=
        and_sign_ge ux (by rw [BitVec.lt_def, hux]; exact hs)
      rw [hsg]
      obtain ⟨f', v'⟩ := val_xor_sign (BitVec.ofNat 64 p.2) (by rw [hz]; exact fz)
      have hn := truncOK_neg htr
      rw [abs_of_nonpos (hsx.2.1 (by omega)), Real.tan_neg, neg_neg] at hn
      exact truncOK_congr hn f' (by rw [v', hz, val_neg fz])
  · -- the accurate path
    intro hne
    refine hacc _ rfl rfl fun h hh he => ?_
    refine hne (h.1, zW h.2.1 h.2.2) (hZm h hh) ?_
    rw [hax]; exact he

end Mathri.Tan
