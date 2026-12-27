/-
The program of `lgamma` without FMA at the ends of its range (`kerIR`) as operations on binary64,
and its two classes of arguments as reals.
-/
module

public import Mathri.Lgamma.F64.AnyMode.NoFma.Fn
public import Mathri.Log.F64.AnyMode.NoFma.Front
public import Mathri.Tgamma.F64.AnyMode.NoFma.Steps
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Lgamma.F64.AnyMode.NoFma

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Tgamma
open Mathri.Tgamma.F64.AnyMode.NoFma (f2sM f2sM_spec)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The models -/

/-- The word of `x`. -/
def bx (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- The binary64 of a word. -/
def ofW (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits w.toNat

/-- `|x|`, as the program computes it. -/
def absx (x : Binary64) : Binary64 := ofW (bx x &&& 0x7fffffffffffffff#64)

def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

def zero64 : Binary64 := ExecFloat.Binary.ofNatBits 0

/-- The power of two and the mantissa of a large `x`. -/
def scale (x : Binary64) : Binary64 := ofW (bx x &&& 0x7ff0000000000000#64)

def mant (x : Binary64) : Binary64 := ofW ((bx x &&& 0x000fffffffffffff#64) ||| 0x3ff0000000000000#64)

def Tiny (x : Binary64) : Prop :=
  (bx x &&& 0x7fffffffffffffff#64) - 0x0010000000000000#64 < 0x3b80000000000000#64

def Large (x : Binary64) : Prop := bx x - 0x4450000000000000#64 < 0x32a0000000000000#64

instance (x : Binary64) : Decidable (Tiny x) := by unfold Tiny; infer_instance
instance (x : Binary64) : Decidable (Large x) := by unfold Large; infer_instance

/-- `(h, l, S)` of the body, from `h + l` of `log |x|`. -/
noncomputable def pairOf (m : Mode) (x h l : Binary64) : Binary64 × Binary64 × Binary64 :=
  if Tiny x then (ExecFloat.Binary.sub zero64 h m, ExecFloat.Binary.sub zero64 l m, one64)
  else
    let s := mant x
    let p := ExecFloat.Binary.mul s h m
    let pe := dkPM m s h p
    let qr := f2sM m p (ExecFloat.Binary.sub zero64 s m)
    (qr.1, ExecFloat.Binary.add qr.2 (ExecFloat.Binary.add pe (ExecFloat.Binary.mul s l m) m) m,
      scale x)

/-- The double-double of the body. -/
noncomputable def endOf (m : Mode) (x h l : Binary64) : Binary64 × Binary64 :=
  let t := pairOf m x h l
  let r := f2sM m t.1 t.2.1
  (ExecFloat.Binary.mul r.1 t.2.2 m, ExecFloat.Binary.mul r.2 t.2.2 m)

/-- `endOf` on the kernel of `log`. -/
noncomputable def endM (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  endOf m x (lnaH m true P N (absx x)) (lnaL m true P N (absx x))

/-! ## The classes as reals -/

private theorem bx_toNat (x : Binary64) : (bx x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [bx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

private theorem and_abs (x : Binary64) : (bx x &&& 0x7fffffffffffffff#64).toNat =
    ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [BitVec.toNat_and, bx_toNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

/-- `|x|` of a finite `x`. -/
theorem absx_spec {x : Binary64} (fx : Fin64 x) : Fin64 (absx x) ∧ val (absx x) = |val x| := by
  have e : absx x = ExecFloat.Binary.abs x := by
    rw [abs_eq_word, absx, ofW, and_abs]
  rw [e]; exact ⟨abs_fin fx, val_abs fx⟩

theorem tiny_word {x : Binary64} (h : Tiny x) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3b90000000000000 := by
  unfold Tiny at h
  rw [BitVec.lt_def, BitVec.toNat_sub, and_abs,
    show (0x0010000000000000#64).toNat = 2 ^ 52 from rfl,
    show (0x3b80000000000000#64).toNat = 0x3b80000000000000 from rfl] at h
  omega

theorem large_word {x : Binary64} (h : Large x) :
    0x4450000000000000 ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 0x76f0000000000000 := by
  unfold Large at h
  have := toNatBits_lt64 x
  rw [BitVec.lt_def, BitVec.toNat_sub, bx_toNat,
    show (0x4450000000000000#64).toNat = 0x4450000000000000 from rfl,
    show (0x32a0000000000000#64).toNat = 0x32a0000000000000 from rfl] at h
  omega

theorem tiny_val {x : Binary64} (h : Tiny x) :
    Fin64 x ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x| ∧ |val x| ≤ 2 ^ (-70 : ℤ) := by
  obtain ⟨h1, h2⟩ := tiny_word h
  have fx : Fin64 x := fin_of_magword (by omega)
  obtain ⟨fa, va⟩ := absx_spec fx
  have hw : ExecFloat.Binary.toNatBits (absx x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [absx, ofW, and_abs]
    exact bits_lt64 _ (by omega)
  have l := (le_abs_of_word fa (T := 1) (by norm_num) (by rw [hw]; omega)).1
  have u := abs_lt_of_word fa (T := 953) (by norm_num) (by rw [hw]; omega)
  rw [va, abs_abs] at l u
  refine ⟨fx, le_trans (le_of_eq ?_) l, u.le.trans (le_of_eq ?_)⟩ <;> norm_num

theorem large_val {x : Binary64} (h : Large x) :
    Fin64 x ∧ (2 : ℝ) ^ (70 : ℤ) ≤ val x ∧ Fin64 (scale x) ∧ Fin64 (mant x) ∧
      ∃ k : ℤ, 70 ≤ k ∧ k < 880 ∧ val (scale x) = 2 ^ k ∧ 1 ≤ val (mant x) ∧ val (mant x) < 2 ∧
        val x = val (mant x) * 2 ^ k := by
  obtain ⟨h1, h2⟩ := large_word h
  set n := ExecFloat.Binary.toNatBits x with hn
  have fx : Fin64 x := fin_of_magword (by rw [← hn]; omega)
  have v := val_of_word x fx (by rw [← hn]; omega)
  rw [← hn, ite_eq_right (by omega), one_mul] at v
  have e1 : (bx x &&& 0x7ff0000000000000#64).toNat = n / 2 ^ 52 * 2 ^ 52 := by
    have : bx x &&& 0x7ff0000000000000#64 = (bx x >>> 52 &&& 0x7ff#64) <<< 52 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      interval_cases i <;> simp (config := { decide := true })
    rw [this, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, bx_toNat,
      Nat.shiftRight_eq_div_pow, show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  have e2 : ((bx x &&& 0x000fffffffffffff#64) ||| 0x3ff0000000000000#64).toNat =
      1023 * 2 ^ 52 + n % 2 ^ 52 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, bx_toNat,
      show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,
      show (0x3ff0000000000000#64).toNat = 2 ^ 52 * 1023 from rfl, Nat.lor_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity))]
    ring
  have ws : ExecFloat.Binary.toNatBits (scale x) = n / 2 ^ 52 * 2 ^ 52 := by
    rw [scale, ofW, e1]
    exact bits_lt64 _ (by omega)
  have wm : ExecFloat.Binary.toNatBits (mant x) = 1023 * 2 ^ 52 + n % 2 ^ 52 := by
    rw [mant, ofW, e2]
    exact bits_lt64 _ (by omega)
  have fs : Fin64 (scale x) := fin_of_magword (by rw [ws]; omega)
  have fm : Fin64 (mant x) := fin_of_magword (by rw [wm]; omega)
  have vs := val_of_word (scale x) fs (by rw [ws]; omega)
  have vm := val_of_word (mant x) fm (by rw [wm]; omega)
  rw [ws, ite_eq_right (by omega), one_mul,
    show n / 2 ^ 52 * 2 ^ 52 % 2 ^ 52 = 0 by omega,
    show n / 2 ^ 52 * 2 ^ 52 / 2 ^ 52 % 2048 = n / 2 ^ 52 by omega, Nat.add_zero] at vs
  rw [wm, ite_eq_right (by omega), one_mul,
    show (1023 * 2 ^ 52 + n % 2 ^ 52) % 2 ^ 52 = n % 2 ^ 52 by omega,
    show (1023 * 2 ^ 52 + n % 2 ^ 52) / 2 ^ 52 % 2048 = 1023 by omega] at vm
  have vs' : val (scale x) = 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) := by
    rw [vs, show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; ring
  have vm' : val (mant x) = ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-52 : ℤ) := by
    rw [vm]; norm_num
  have m1 : 1 ≤ val (mant x) := by
    rw [vm']
    have : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (two_zpow_pos _).le)
    norm_num
  have m2 : val (mant x) < 2 := by
    rw [vm']
    have : ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
      have := Nat.mod_lt n (show 0 < 2 ^ 52 by positivity)
      exact_mod_cast (show 2 ^ 52 + n % 2 ^ 52 < 2 ^ 53 by omega)
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right this (two_zpow_pos _)) (le_of_eq ?_)
    norm_num
  set k : ℤ := ((n / 2 ^ 52 : ℕ) : ℤ) - 1023 with hk
  have k1 : 70 ≤ k := by omega
  have k2 : k < 880 := by omega
  have vx : val x = val (mant x) * 2 ^ k := by
    rw [v, vm', mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 2; omega
  refine ⟨fx, ?_, fs, fm, k, k1, k2, vs', m1, m2, vx⟩
  rw [vx]
  exact le_trans (zpow_le_zpow_right₀ (by norm_num) k1)
    (le_mul_of_one_le_left (two_zpow_pos _).le m1)

end Mathri.Lgamma.F64.AnyMode.NoFma
