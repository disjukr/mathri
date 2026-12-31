/-
The last rounding of the programs of `Mathri.Special` that run a binary64 kernel in the caller's
mode: to nearest on the words for a finite binary64 (`Mathri.F32.rndWF`), and by the conversion of
the mode for `±∞` and NaN, which it gives as every mode does.
-/
module

public import Mathri.F32.RndW
public import Mathri.F64.Mode
public import Mathri.Special.F32.AnyRnd
public import Mathri.F32.Special
import Mathri.Special.F64.UlpRel
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.Cvt
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN

@[expose] public section

namespace Mathri.Special.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The model of `lastIR`. -/
def lastM (m : Mode) (y : Binary64) : Binary32 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat then F32.rndWF y
  else rndM m y

/-- The binary64 at variable 0, rounded to binary32. -/
def lastIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
    (F32.rndWIR (v# 0)) (.rnd (v# 0))

theorem lastIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (y : Binary64) (ρ : Env Γ) :
    (lastIR : Exp (.f64 :: Γ) .f32).evalM m pool (.cons y ρ) = lastM m y := by
  unfold lastIR lastM
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, decide_eq_true_eq]
  rfl

private theorem mag (y : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mathri.F64.toNatBits_lt64 _),
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem lastM_fin (m : Mode) {y : Binary64} (hy : Fin64 y) : lastM m y = F32.rndWF y := by
  unfold lastM
  rw [mag, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl, ite_eq_left]
  have h := (Mathri.F64.fin_iff_word64 y).1 hy
  omega

/-- Within `2^-25` of `F`, relatively: within an ulp. -/
theorem lastM_faithful (m : Mode) {y : Binary64} {F : ℝ} (hy : Fin64 y) (hF : |F| ≤ 2 ^ 126)
    (h : |val y - F| ≤ 1 / 2 ^ 25 * |F|) :
    F32.Fin32 (lastM m y) ∧ |F32.val (lastM m y) - F| ≤ F32.ulp F := by
  rw [lastM_fin m hy]; exact rndW_faithful hy hF h

/-- Within `8` binary64 ulp of a `F` of ordinary size: within a binary32 ulp. -/
theorem lastM_ulp (m : Mode) {y : Binary64} {F : ℝ} (hy : Fin64 y) (h : |val y - F| ≤ 8 * ulp F)
    (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |F|) (h1 : |F| ≤ 2 ^ 126) :
    F32.Fin32 (lastM m y) ∧ |F32.val (lastM m y) - F| ≤ F32.ulp F := by
  refine lastM_faithful m hy h1 (h.trans ?_)
  have hu := Mathri.F64.ulp_le_rel_mul h0
  linarith only [hu, abs_nonneg F]

theorem lastM_nan (m : Mode) {y : Binary64} (hy : ExecFloat.Binary.isNaN y = true) :
    ExecFloat.Binary.isNaN (lastM m y) = true := by
  have hnf : ¬ Fin64 y := by
    intro h
    have h' : Model.isFinite (ExecFloat.Binary.toModel y) = true := h
    have hn : Model.isNaN (ExecFloat.Binary.toModel y) = true := hy
    exact Bool.false_ne_true ((Model.isFinite_eq_false_of_isNaN hn).symm.trans h')
  have he : lastM m y = rndM m y := by
    unfold lastM
    rw [mag, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl, ite_eq_right]
    intro h
    exact hnf ((Mathri.F64.fin_iff_word64 y).2 (by omega))
  rw [he]
  exact (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) hy _)

theorem lastM_inf (m : Mode) :
    lastM m (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) = F32.inf32 := by
  cases m <;> apply Configured.Family.toModel_injective <;> decide +kernel

theorem lastM_ninf (m : Mode) :
    lastM m (ExecFloat.Binary.ofNatBits 0xfff0000000000000) = F32.ninf32 := by
  cases m <;> apply Configured.Family.toModel_injective <;> decide +kernel

theorem lastM_zero (m : Mode) : lastM m (ExecFloat.Binary.ofNatBits 0) = F32.zero32 := by
  cases m <;> apply Configured.Family.toModel_injective <;> decide +kernel

/-- A zero comes back with its sign. -/
theorem lastM_ext_zero (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    lastM m (extF x) = x := by
  have h1 : lastM m (extF (ExecFloat.Binary.ofNatBits 0)) = ExecFloat.Binary.ofNatBits 0 := by
    cases m <;> apply Configured.Family.toModel_injective <;> decide +kernel
  have h2 : lastM m (extF (ExecFloat.Binary.ofNatBits (2 ^ 31))) =
      ExecFloat.Binary.ofNatBits (2 ^ 31) := by
    cases m <;> apply Configured.Family.toModel_injective <;> decide +kernel
  have hw := F32.word_zero hx h0
  have hlt : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31) with h | h
  · have e : x = ExecFloat.Binary.ofNatBits 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
    rw [e]; exact h1
  · have e : x = ExecFloat.Binary.ofNatBits (2 ^ 31) := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
    rw [e]; exact h2

theorem extM_inf (m : Mode) : extM m F32.inf32 = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 := by
  cases m <;> apply Configured.Family.toModel_injective <;> decide +kernel

theorem extM_ninf (m : Mode) :
    extM m F32.ninf32 = ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by
  cases m <;> apply Configured.Family.toModel_injective <;> decide +kernel

theorem extM_nan (m : Mode) {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (extM m x) = true :=
  (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h _)

end Mathri.Special.F32
