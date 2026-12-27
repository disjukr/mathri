/-
The correctly rounded (`lnaCRFn_spec`) and the faithful (`lnaPNFn_spec`) programs without FMA of every
rounding mode of the binary64 `log`, `log2` and `log10`.
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.Spec
public import Mathri.Log.Spec
public import Mathri.Log2.Spec
import Mathri.Log.F64.CR.FastTable
import Mathri.Log.F64.CR.FastPoly
import Mathri.Log.F64.CR.FastSpec
import Mathri.Log.F64.PnRed
import Mathri.F64.Directed
import Mathri.F64.EFT
import Mathri.Real.Log2
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.ModeOut
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Special
import Mathri.F64.Scale
import Mathri.IR.LinMode
import Mathri.Log2.F64.P1.Spec
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log.LFN Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words -/

/-- The word of a positive normal `x`. -/
def LnaNorm (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat

/-- The word of a positive subnormal `x`. -/
def LnaSub (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat < (0x000fffffffffffff#64).toNat

instance (x : Binary64) : Decidable (LnaNorm x) := by unfold LnaNorm; infer_instance
instance (x : Binary64) : Decidable (LnaSub x) := by unfold LnaSub; infer_instance

theorem lna_sub_iff (x : Binary64) : LnaSub x ↔
    1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 52 := by
  have hw := toNatBits_lt64 x
  unfold LnaSub
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  omega

theorem lna_norm_iff (x : Binary64) : LnaNorm x ↔
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by
  have hw := toNatBits_lt64 x
  unfold LnaNorm
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show wMinN.toNat = 2 ^ 52 from rfl, show wNormW.toNat = 0x7fe0000000000000 from rfl]
  omega

/-- A word of `[1, 0x7ff0…)` is that of a finite positive binary64. -/
theorem lna_pos {x : Binary64} (h : 1 ≤ ExecFloat.Binary.toNatBits x ∧
    ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) : Fin64 x ∧ 0 < val x := by
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨s1, -, s3, -⟩ := val_word_sign x hf
  exact ⟨hf, lt_of_le_of_ne (s1 (by omega)) fun h0 => s3 (by omega) h0.symm⟩

/-- A power of two, in the mode: `E - C` for the exponent field `E` of `y`. -/
theorem lna_pow2 (m : Mode) {y : Binary64} (hn : LnaNorm y)
    (hz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x000fffffffffffff#64 = 0#64)
    {c : Nat} {C : ℤ} (hc : decodes c C = true) (hC : |C| ≤ 2000) :
    ∃ E : ℤ, 1 ≤ E ∧ E ≤ 2046 ∧ val y = 2 ^ (E - 1023) ∧
      Fin64 (ExecFloat.Binary.sub (cvt64M m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) >>> 52))
        (d64 c) m) ∧
      val (ExecFloat.Binary.sub (cvt64M m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) >>> 52))
        (d64 c) m) = E - C := by
  obtain ⟨hx, hN⟩ := lq64_cond hn
  obtain ⟨w1, w2, wv⟩ := l64_word hx hN
  set ix := ExecFloat.Binary.toNatBits y with hix
  have hw := toNatBits_lt64 y
  have hmod : ix % 2 ^ 52 = 0 := by
    have h4 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h4
    simpa using h4
  set E := ix / 2 ^ 52 with hE
  have hsh : (BitVec.ofNat 64 ix >>> 52).toNat = E := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]
  have hE1 : 1 ≤ E := by omega
  have hE2 : E ≤ 2046 := by omega
  have hvx : val y = 2 ^ ((E : ℤ) - 1023) := by
    rw [← wv]
    unfold wordAbs
    rw [hmod, ← hE, Nat.add_zero]
    push_cast
    rw [show (4503599627370496 : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; ring
  obtain ⟨fk, vk⟩ := cvt64M_small m (a := BitVec.ofNat 64 ix >>> 52) (by omega)
  rw [hsh] at vk
  obtain ⟨fc, vc⟩ := of_decodes hc
  push_cast at vc
  have hC' : |(C : ℝ)| ≤ 2000 := by rw [← Int.cast_abs]; exact_mod_cast hC
  have hb : |(E : ℝ) - C| ≤ 2 ^ 13 := by
    have a : (E : ℝ) ≤ 2046 := by exact_mod_cast hE2
    have b : (0 : ℝ) ≤ E := Nat.cast_nonneg E
    obtain ⟨c1, c2⟩ := abs_le.1 hC'
    rw [show (2 : ℝ) ^ 13 = 8192 by norm_num, abs_le]
    constructor <;> linarith only [a, b, c1, c2]
  have hg : OnGrid ((E : ℝ) - C) := by
    have := onGrid_int ((E : ℤ) - C) (by
      rw [abs_le] at hC
      rw [abs_lt]; constructor <;> omega)
    exact_mod_cast this
  obtain ⟨fz, vz⟩ := subM_exact m (a := cvt64M m (BitVec.ofNat 64 ix >>> 52)) (b := d64 c) fk fc
    (by rw [vk, vc]; exact lna_big hb) (by rw [vk, vc]; exact hg)
  rw [vk, vc] at vz
  exact ⟨E, by exact_mod_cast hE1, by exact_mod_cast hE2, hvx, fz, by rw [vz]; norm_cast⟩

/-- `log_b` of a power of two, `b = 2`. -/
theorem lna_logb2 (z : ℤ) : Real.log ((2 : ℝ) ^ z) / Real.log 2 = z := by
  rw [Real.log_zpow, mul_div_assoc, div_self (Real.log_pos (by norm_num)).ne', mul_one]

theorem lna_round_zero (m : Mode) : IsRound m 0 (d64 0) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v
  have r0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
  have m0 : (0 : ℝ) ≤ maxR := by
    rw [maxR, posMax_eq]
    norm_num
  unfold IsRound
  rw [r0, abs_zero, ite_eq_left m0]
  refine ⟨f, v, fun _ => ?_⟩
  have s0 : signBit (d64 0) = false := by
    unfold signBit d64
    rw [decide_eq_false_iff_not]
    have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
      decide +kernel
    omega
  rw [s0]; simp

private theorem lna_one {x : Binary64}
    (h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64) : val x = 1 := by
  have h3 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h3
  rw [Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h3
  obtain ⟨-, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h3]
  simpa using v

theorem lna_ne_one {x : Binary64} (hx : Fin64 x)
    (h : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64) : val x ≠ 1 := by
  intro h1
  apply h
  rw [lf_eq_one hx h1]
  decide +kernel


theorem t1000_le : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 :=
  zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)

theorem lcr_add_sub (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a - val b| ≤ 2 ^ 13) : Fin64 (ExecFloat.Binary.sub a b m) ∧
      RndM (val (ExecFloat.Binary.sub a b m)) (val a - val b) := by
  obtain ⟨f, v⟩ := subM_spec m fa fb (lna_big h)
  exact ⟨f, by rw [v]; exact lcr_rnd m _⟩

/-- **`x·2^52` is exact** on a subnormal `x`. -/
theorem lna_xp (m : Mode) {x : Binary64} (hs : 1 ≤ ExecFloat.Binary.toNatBits x ∧
    ExecFloat.Binary.toNatBits x < 2 ^ 52) :
    Fin64 (ExecFloat.Binary.mul x (d64 w2p52) m) ∧
      val (ExecFloat.Binary.mul x (d64 w2p52) m) = val x * 2 ^ 52 ∧
      (2 : ℝ) ^ (-1022 : ℤ) ≤ val (ExecFloat.Binary.mul x (d64 w2p52) m) ∧
      val (ExecFloat.Binary.mul x (d64 w2p52) m) < 2 ^ (-970 : ℤ) := by
  obtain ⟨hx, hpos⟩ := lna_pos (x := x) ⟨hs.1, lt_trans hs.2 (by norm_num)⟩
  obtain ⟨fc, vc⟩ := of_decodes (w := w2p52) (q := 2 ^ 52) (by decide +kernel)
  push_cast at vc
  have lo := f64_pos_ge hx hpos
  have hi : val x < 2 ^ (-1022 : ℤ) := by
    have := (word_cmp hx (c := 2 ^ 52) (by norm_num)).1 (by
      rw [Nat.mod_eq_of_lt (lt_trans hs.2 (by norm_num))]; exact hs.2)
    have e : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
    rw [e, abs_of_pos hpos] at this; exact this
  have e52 : val x * 2 ^ 52 < 2 ^ (-970 : ℤ) := by
    rw [show (2 : ℝ) ^ (-970 : ℤ) = 2 ^ (-1022 : ℤ) * 2 ^ 52 by
      rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num)]; norm_num]
    exact mul_lt_mul_of_pos_right hi (by positivity)
  have l52 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x * 2 ^ 52 := by
    rw [show (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1074 : ℤ) * 2 ^ 52 by
      rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_right lo (by positivity)
  have g : OnGrid (val x * 2 ^ 52) := by
    obtain ⟨k, e, hk, hk1, he⟩ := onGrid_val hx
    refine ⟨k, e + 52, ?_, hk1, by omega⟩
    rw [hk, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_cast]; ring
  have small : |val x * 2 ^ 52| ≤ 2 ^ 13 := by
    rw [abs_of_nonneg (mul_nonneg hpos.le (by positivity))]
    have : (2 : ℝ) ^ (-970 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [this, e52]
  obtain ⟨f, v⟩ := mulM_exact m hx fc (lna_big (by rw [vc]; exact small)) (by rw [vc]; exact g)
  rw [vc] at v
  exact ⟨f, v, by rw [v]; exact l52, by rw [v]; exact e52⟩

/-! ## `cr` -/

/-- The main path, in the mode `m`. -/
noncomputable def lnaCRMain (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) :
    Binary64 :=
  lcrTest m (lnaH m e P N x) (lnaL m e P N x) (lnaE m P (lnaV m P x) (lnaH m e P N x))

/-- `lnaCRFn` in the mode `m`. -/
noncomputable def lnaCRF (m : Mode) (e p2 : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) :
    Binary64 :=
  if LnaNorm x then
    if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 then d64 0
    else if p2 = true ∧ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x000fffffffffffff#64 =
        0#64 then
      ExecFloat.Binary.sub (cvt64M m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 52))
        (d64 0x408ff80000000000) m
    else lnaCRMain m e P N x
  else altNaN64

private theorem lnaTest_evalM (m : Mode) (pool : Nat → Binary32) (P : LFWords) {Γ : List Ty}
    (L V2 H : Binary64) (ρ : Env Γ) :
    (lnaTestIR P).evalM m pool (.cons L (.cons V2 (.cons H ρ))) =
      lcrTest m H L (ExecFloat.Binary.add (ExecFloat.Binary.mul V2 (d64 (lnaW P)) m)
        (ExecFloat.Binary.mul (lfAbs H) (d64 lnaW67) m) m) := by
  simp only [lnaTestIR, lnaWidthIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold lcrTest lfAbs d64 altNaN64
  dsimp only

private theorem lnaKerCR_evalM (m : Mode) (pool : Nat → Binary32) (e : Bool) (P : LFWords)
    (N : LFWordsN) (x : Binary64) :
    (lfCoreNIR e P N (lnaTestIR P)).evalM m pool (.cons x .nil) = lnaCRMain m e P N x := by
  rw [lnaCore_evalM, lnaTest_evalM]
  rfl

theorem lnaCRFn_runM (m : Mode) (e p2 : Bool) (P : LFWords) (N : LFWordsN) (name : String)
    (x : Binary64) : (lnaCRFn e p2 P N name).runM m x = lnaCRF m e p2 P N x := by
  unfold Fn1D.runM lnaCRFn lnaCRF LnaNorm
  cases p2
  · simp only [Exp.evalM, lnaNormIR, Env.get, decide_eq_true_eq, lnaKerCR_evalM, Bool.false_eq_true,
      false_and, ↓reduceIte]
    split_ifs <;> rfl
  · simp only [Exp.evalM, lnaNormIR, Env.get, decide_eq_true_eq, lnaKerCR_evalM, true_and, ↓reduceIte]
    split_ifs <;> rfl

/-- **NaN or rounded in the mode**, on every `x`. -/
theorem lnaCRF_spec (m : Mode) {e p2 : Bool} {P : LFWords} {N : LFWordsN} {L : ℝ}
    (hP : LFAllN P N L) (he : e = true → L = 1) (h2 : p2 = true → L = Real.log 2)
    {B φ cE p0 p1 p2' p3 p4 p5 : ℚ} (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2' p3 p4 p5)
    (hcE : decodes (lnaW P) (4 * cE / 2 ^ 53) = true) (x : Binary64) :
    lnaCRF m e p2 P N x = altNaN64 ∨ IsRound m (Real.log (val x) / L) (lnaCRF m e p2 P N x) := by
  unfold lnaCRF
  split_ifs with hc h1 h3
  · right
    rw [lna_one h1, Real.log_one, zero_div]
    exact lna_round_zero m
  · right
    obtain ⟨hp, hz⟩ := h3
    obtain ⟨E, hE1, hE2, hv, f, v⟩ := lna_pow2 m hc hz (c := 0x408ff80000000000) (C := 1023)
      (by decide +kernel) (by norm_num)
    have hE3 : E ≠ 1023 := by
      intro h
      apply h1
      obtain ⟨hx, -⟩ := lq64_cond hc
      rw [lf_eq_one hx (by rw [hv, h, sub_self, zpow_zero])]
      decide +kernel
    rw [h2 hp, hv, lna_logb2]
    have hE : (((E - 1023 : ℤ)) : ℝ) = (E : ℝ) - ((1023 : ℤ) : ℝ) := by push_cast; ring
    have h1' : (1 : ℝ) ≤ |((E - 1023 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |E - 1023| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h2' : |((E - 1023 : ℤ) : ℝ)| ≤ 2 ^ (11 : ℤ) := by
      have : |E - 1023| ≤ 2048 := by rw [abs_le]; omega
      rw [show (2 : ℝ) ^ (11 : ℤ) = ((2048 : ℤ) : ℝ) by norm_num, ← Int.cast_abs]
      exact_mod_cast this
    have hg : OnGrid (((E - 1023 : ℤ)) : ℝ) := onGrid_int _ (by rw [abs_lt]; omega)
    refine isRound_mid f (by rw [v, roundAtM_of_onGrid m hg, hE])
      (le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) h1')
      (h2'.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  · obtain ⟨hx, hn⟩ := lq64_cond hc
    have hx1 := lna_ne_one hx h1
    have E := (lna_end m hQ hcE (lna_front m hP he hx hn hx1).1).1
    exact lcrTest_spec m E.fh E.fl E.fe le_rfl E.e0 E.e1 E.hl E.hH E.hm E.hY1 E.hY2
  · exact .inl rfl

/-! ## The special inputs -/

/-- **The special inputs**, for a program that is `log2`'s shell off the positive finite words. -/
theorem lna_ends {f : Binary64 → Binary64} (h : ∀ x : Binary64,
    ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) →
      f x = l64Shell id x) : Log2SpecEnds64 f := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := l64Shell_ends id
  have np : ∀ x : Binary64, (Fin64 x → 0 < val x → False) → f x = l64Shell id x := fun x hx =>
    h x fun hr => hx (lna_pos hr).1 (lna_pos hr).2
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [np x fun _ p => by linarith only [p, hx]]; exact s1 x fx hx
  · rw [np x fun _ p => by linarith only [p, hx]]; exact s2 x fx hx
  · rw [np x fun fx _ => nan_not_fin hx fx]; exact s3 x hx
  · rw [h inf64 (by
      rw [show ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 by decide +kernel]; omega)]
    exact s4
  · rw [h ninf64 (by
      rw [show ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 by decide +kernel]; omega)]
    exact s5

/-! ## `pN` -/

/-- `h` of the program on a subnormal `x`, from `xp = x·2^52`. -/
noncomputable def lnaSubH (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (xp : Binary64) :
    Binary64 :=
  ExecFloat.Binary.sub (lnaH m e P N xp) (ExecFloat.Binary.mul (d64 lnaW52) (d64 P.wCH) m) m

/-- `l` of the program on a subnormal `x`. -/
noncomputable def lnaSubL (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (xp : Binary64) :
    Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.sub (lnaH m e P N xp)
      (lnaSubH m e P N xp) m) (ExecFloat.Binary.mul (d64 lnaW52) (d64 P.wCH) m) m)
    (ExecFloat.Binary.sub (lnaL m e P N xp) (ExecFloat.Binary.mul (d64 lnaW52) (d64 P.wCL) m) m) m

/-- `lnaPNFn` in the mode `m`. -/
noncomputable def lnaPNF (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) :
    Binary64 :=
  if LnaNorm x then
    if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 then d64 0
    else fixDD m (lnaH m e P N x) (lnaL m e P N x)
  else if LnaSub x then
    fixDD m (lnaSubH m e P N (ExecFloat.Binary.mul x (d64 w2p52) m))
      (lnaSubL m e P N (ExecFloat.Binary.mul x (d64 w2p52) m))
  else l64Shell id x

private theorem lnaKerPN_evalM (m : Mode) (pool : Nat → Binary32) (e : Bool) (P : LFWords)
    (N : LFWordsN) (x : Binary64) :
    (lfCoreNIR e P N (.let_ "h" (v# 2) (.let_ "l" (v# 1) fixDDIR))).evalM m pool (.cons x .nil) =
      fixDD m (lnaH m e P N x) (lnaL m e P N x) := by
  rw [lnaCore_evalM]
  rfl

private theorem lnaKerSub_evalM (m : Mode) (pool : Nat → Binary32) (e : Bool) (P : LFWords)
    (N : LFWordsN) (xp x : Binary64) :
    (lfCoreNIR (Γ := [.f64]) e P N (lnaSubEndIR P)).evalM m pool
      (.cons xp (.cons (t := .f64) x .nil)) =
      fixDD m (lnaSubH m e P N xp) (lnaSubL m e P N xp) := by
  rw [lnaCore_evalM]
  rfl

private theorem lnaSpec_evalM (m : Mode) (pool : Nat → Binary32) {x : Binary64}
    (hn : ¬ LnaNorm x) (hs : ¬ LnaSub x) :
    lnaSpecIR.evalM m pool (.cons x .nil) = l64Shell id x := by
  have h : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat <
      (0x7fefffffffffffff#64).toNat := by
    intro h
    obtain ⟨h1, h2⟩ := (l64Test _ (toNatBits_lt64 x)).1 h
    rw [lna_norm_iff] at hn
    rw [lna_sub_iff] at hs
    omega
  unfold lnaSpecIR l64Shell
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rw [ite_eq_right h]

theorem lna_ite_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ = true then a.evalM m pool ρ
      else b.evalM m pool ρ := by
  rw [Exp.evalM]

theorem lnaPNFn_runM (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (name : String)
    (x : Binary64) : (lnaPNFn e P N name).runM m x = lnaPNF m e P N x := by
  have c1 : (Exp.expect (lnaNormIR (Γ := [.f64]) (v# 0)) true).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ↔ LnaNorm x := by
    simp only [lnaNormIR, Exp.evalM, Env.get, LnaNorm, decide_eq_true_eq]
  have c2 : (Exp.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64) : Exp [.f64] .bool).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ↔
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 := by
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  have c3 : (Exp.ult (.isub (.bits64 (v# 0)) (.word 1#64)) (.word 0x000fffffffffffff#64) :
      Exp [.f64] .bool).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ↔
      LnaSub x := by
    simp only [Exp.evalM, Env.get, LnaSub, decide_eq_true_eq]
  unfold Fn1D.runM lnaPNFn lnaPNF
  dsimp only
  rw [lna_ite_evalM]
  by_cases h1 : LnaNorm x
  · rw [ite_eq_left (c1.2 h1), ite_eq_left h1, lna_ite_evalM]
    by_cases h2 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64
    · rw [ite_eq_left (c2.2 h2), ite_eq_left h2]
      simp only [Exp.evalM, d64]
    · rw [ite_eq_right (mt c2.1 h2), ite_eq_right h2]
      exact lnaKerPN_evalM m _ e P N x
  · rw [ite_eq_right (mt c1.1 h1), ite_eq_right h1, lna_ite_evalM]
    by_cases h3 : LnaSub x
    · rw [ite_eq_left (c3.2 h3), ite_eq_left h3]
      simp only [Exp.evalM, Env.get]
      exact lnaKerSub_evalM m _ e P N _ x
    · rw [ite_eq_right (mt c3.1 h3), ite_eq_right h3]
      exact lnaSpec_evalM m _ h1 h3

/-- What the faithful program needs of a positive finite `x` that is not `1`. -/
theorem lnaPNF_norm (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {e : Bool}
    {P : LFWords} {N : LFWordsN} {L : ℝ} (hP : LFAllN P N L) (he : e = true → L = 1)
    {B φ cE p0 p1 p2 p3 p4 p5 : ℚ} (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5)
    (hcE : decodes (lnaW P) (4 * cE / 2 ^ 53) = true) (hB : 11 * (B : ℝ) + φ ≤ 99 / 10)
    {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    Fin64 (fixDD m (lnaH m e P N x) (lnaL m e P N x)) ∧
      |val (fixDD m (lnaH m e P N x) (lnaL m e P N x)) - Real.log (val x) / L| ≤
        ulp (Real.log (val x) / L) := by
  obtain ⟨E, hV⟩ := lna_end m hQ hcE (lna_front m hP he hx hn h1).1
  have hV := hV hB
  have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 62 := by
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t2 : (2 : ℝ) ^ 11 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have M0 := E.hM0
  have h1h : 1 / 2 ^ 62 ≤ |val (lnaH m e P N x)| := by
    have := E.hh
    change _ ≤ |val (lnaHi m (lnaS m P x) (lnaT m e P N x))|
    linarith only [this, M0]
  have hY : (2 : ℝ) ^ (-1000 : ℤ) ≤ |Real.log (val x) / L| := by
    have := E.hY
    exact t1.trans (by linarith only [this, M0])
  exact fixDD_faithful hm E.fh E.fl (t1.trans h1h) (E.hH.trans t2) E.hlh hY hV

/-- **The subnormal inputs** of the faithful program. -/
theorem lnaPNF_sub (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {e : Bool}
    {P : LFWords} {N : LFWordsN} {L : ℝ} (hP : LFAllN P N L) (he : e = true → L = 1)
    {B φ cE p0 p1 p2 p3 p4 p5 : ℚ} (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5)
    (hcE : decodes (lnaW P) (4 * cE / 2 ^ 53) = true) (hB : 11 * (B : ℝ) + φ ≤ 99 / 10)
    {x : Binary64} (hs : LnaSub x) :
    Fin64 (fixDD m (lnaSubH m e P N (ExecFloat.Binary.mul x (d64 w2p52) m))
        (lnaSubL m e P N (ExecFloat.Binary.mul x (d64 w2p52) m))) ∧
      |val (fixDD m (lnaSubH m e P N (ExecFloat.Binary.mul x (d64 w2p52) m))
        (lnaSubL m e P N (ExecFloat.Binary.mul x (d64 w2p52) m))) - Real.log (val x) / L| ≤
        ulp (Real.log (val x) / L) := by
  rw [lna_sub_iff] at hs
  obtain ⟨hx, hpos⟩ := lna_pos (x := x) ⟨hs.1, lt_trans hs.2 (by norm_num)⟩
  obtain ⟨fxp, vxp, hxp1, hxp2⟩ := lna_xp m hs
  set xp := ExecFloat.Binary.mul x (d64 w2p52) m with hxpd
  obtain ⟨⟨_, _, ch, cl, _, _, hI⟩, -⟩ := hP.all
  obtain ⟨hL1, hL2, ⟨n, hn⟩, hch0, hch1, hcl, hll, -⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨dch, dcl⟩, -⟩, -⟩ := hd
  obtain ⟨fCH, vCH⟩ := of_decodes dch
  obtain ⟨fCL, vCL⟩ := of_decodes dcl
  obtain ⟨f52, v52⟩ := of_decodes (w := lnaW52) (q := 52) (by decide +kernel)
  push_cast at v52
  have hx1 : val xp ≠ 1 := by
    intro h; rw [h] at hxp2
    have : (2 : ℝ) ^ (-970 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [this, hxp2]
  obtain ⟨E, hV⟩ := lna_end m hQ hcE (lna_front m hP he fxp hxp1 hx1).1
  have hV := hV hB
  set h := lnaH m e P N xp with hhd
  set l := lnaL m e P N xp with hld
  change LNAEnd h l _ _ _ at E
  change |val h + val l - _| ≤ _ at hV
  set Yp := Real.log (val xp) / L with hYp
  -- `Y`, `Yp` and `h`
  have hlog : Real.log (val x) / L = Yp - 52 * (Real.log 2 / L) := by
    rw [hYp, vxp, Real.log_mul hpos.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hlxp : Real.log (val xp) ≤ -(970 * Real.log 2) := by
    have := Real.log_le_log (lt_of_lt_of_le (two_zpow_pos _) hxp1) hxp2.le
    rw [Real.log_zpow] at this; push_cast at this; linarith only [this]
  have hlxp' : -(1022 * Real.log 2) ≤ Real.log (val xp) := by
    have := Real.log_le_log (two_zpow_pos (-1022)) hxp1
    rw [Real.log_zpow] at this; push_cast at this; linarith only [this]
  have g1 := Mathri.Real.log2_gt
  have g2 := Mathri.Real.log2_lt
  have hq1 : 2887 / 10000 ≤ Real.log 2 / L := by
    rw [le_div_iff₀ hL0]; linarith only [hL2, g1]
  have hq2 : Real.log 2 / L ≤ 101 / 100 * 1 := by
    rw [div_le_iff₀ hL0]; linarith only [hL1, g2]
  have hYp1 : Yp ≤ -279 := by
    have : Yp ≤ -970 * (Real.log 2 / L) := by
      rw [hYp, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith only [hlxp]) hL0.le
    linarith only [this, hq1]
  have hYp2 : -1033 ≤ Yp := by
    have : -1022 * (Real.log 2 / L) ≤ Yp := by
      rw [hYp, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith only [hlxp']) hL0.le
    linarith only [this, hq2]
  have hYpa : |Yp| = -Yp := abs_of_neg (by linarith only [hYp1])
  rw [hYpa] at hV
  have hVs : |val h + val l - Yp| ≤ 1 / 2 ^ 40 := by linarith only [hV, hYp2]
  have bl : |val l| ≤ 1 := E.hl
  have hh1 : -1035 ≤ val h ∧ val h ≤ -277 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hVs
    obtain ⟨b1, b2⟩ := abs_le.1 bl
    constructor <;> linarith only [a1, a2, b1, b2, hYp1, hYp2]
  have habs : |val h| = -val h := abs_of_neg (by linarith only [hh1.2])
  -- `C`
  have big : ∀ {y : ℝ}, |y| ≤ 2 ^ 13 → |y| ≤ 2 ^ (1023 : ℤ) := lna_big
  have hC0 : 0 ≤ 52 * (ch : ℝ) := by linarith only [hch0]
  have hC1 : 52 * (ch : ℝ) ≤ 52 := by linarith only [hch1]
  have gC : OnGrid (52 * (ch : ℝ)) := by
    rw [hn, show (52 : ℝ) * (n * 2 ^ (-42 : ℤ)) = ((52 * n : ℤ) : ℝ) * 2 ^ (-42 : ℤ) by push_cast; ring]
    refine onGrid_of_int_le _ _ ?_ (by norm_num)
    have h1 : (n : ℝ) ≤ 2 ^ 42 := by
      rw [hn, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at hch1; linarith only [hch1]
    have h2 : n ≤ 2 ^ 42 := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ n := by
      rw [hn, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at hch0; linarith only [hch0]
    have h4 : 0 ≤ n := by exact_mod_cast h3
    rw [abs_of_nonneg (by omega)]; omega
  obtain ⟨fC, vC⟩ := mulM_exact m f52 fCH (big (by
    rw [v52, vCH, abs_of_nonneg hC0]; linarith only [hC1])) (by rw [v52, vCH]; exact gC)
  rw [v52, vCH] at vC
  set C := ExecFloat.Binary.mul (d64 lnaW52) (d64 P.wCH) m with hCd
  have bC : |val C| ≤ 52 := by rw [vC, abs_of_nonneg hC0]; exact hC1
  have hhC : |val h - val C| ≤ 1100 := by
    have := abs_sub (val h) (val C); linarith only [this, bC, habs, hh1.1]
  obtain ⟨fH, vH⟩ := subM_spec m E.fh fC (big (hhC.trans (by norm_num)))
  have eH : lnaSubH m e P N xp = ExecFloat.Binary.sub h C m := rfl
  have eL : lnaSubL m e P N xp = ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.sub h
      (ExecFloat.Binary.sub h C m) m) C m) (ExecFloat.Binary.sub l (ExecFloat.Binary.mul (d64 lnaW52)
      (d64 P.wCL) m) m) m := rfl
  rw [eH, eL]
  set H := ExecFloat.Binary.sub h C m with hHd
  have rH : RndM (val H) (val h - val C) := by rw [vH]; exact lcr_rnd m _
  have dH := (rH.abs_le hhC).1
  have gH : OnGrid (val h - val H) := by
    have e2 : val h - val C = val h + -val C := by ring
    rw [vH, e2]
    refine f2s_first_onGrid m (onGrid_val E.fh) (onGrid_neg (onGrid_val fC)) ?_ ?_
    · rw [abs_neg]; linarith only [bC, habs, hh1.2]
    · exact (t1000_le).trans (by rw [habs]; linarith only [hh1.2])
  have bhH : |val h - val H| ≤ 100 := by
    have := abs_add_le ((val h - val C) - val H) (val C)
    rw [show val h - val C - val H + val C = val h - val H by ring, abs_sub_comm (val h - val C)] at this
    linarith only [this, dH, bC]
  obtain ⟨fD, vD⟩ := subM_exact m E.fh fH (big (bhH.trans (by norm_num))) gH
  set D := ExecFloat.Binary.sub h H m with hDd
  have hr : |val h - val C - val H| ≤ 1 / 2 ^ 41 := by
    rw [abs_sub_comm]; exact dH.trans (by norm_num)
  have hDC : val D - val C = val h - val C - val H := by rw [vD]; ring
  obtain ⟨f1, r1⟩ := lcr_add_sub m fD fC (by rw [hDC]; exact hr.trans (by norm_num))
  rw [hDC] at r1
  obtain ⟨d1, b1⟩ := r1.abs_le hr
  have hcl52 : |52 * (cl : ℝ)| ≤ 1 / 2 ^ 36 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 52)]; linarith only [hcl]
  obtain ⟨f2, r2⟩ := lcr_mul m f52 fCL (by rw [v52, vCL]; exact hcl52.trans (by norm_num))
  rw [v52, vCL] at r2
  obtain ⟨d2, b2⟩ := r2.abs_le hcl52
  set q2 := ExecFloat.Binary.mul (d64 lnaW52) (d64 P.wCL) m with hq2d
  have hl2 : |val l - val q2| ≤ 1 + 1 / 2 ^ 35 := by
    have := abs_sub (val l) (val q2); linarith only [this, bl, b2]
  obtain ⟨f3, r3⟩ := lcr_add_sub m E.fl f2 (hl2.trans (by norm_num))
  obtain ⟨d3, b3⟩ := r3.abs_le hl2
  set q1 := ExecFloat.Binary.sub D C m with hq1d
  set q3 := ExecFloat.Binary.sub l q2 m with hq3d
  have h13 : |val q1 + val q3| ≤ 1001 / 1000 := by
    have := abs_add_le (val q1) (val q3); linarith only [this, b1, b3]
  obtain ⟨f4, r4⟩ := lcr_add m f1 f3 (h13.trans (by norm_num))
  obtain ⟨d4, b4⟩ := r4.abs_le h13
  set l' := ExecFloat.Binary.add q1 q3 m with hl'd
  have hll' : |52 * (ch : ℝ) + 52 * cl - 52 * (Real.log 2 / L)| ≤ 1 / 2 ^ 80 := by
    have e : 52 * (ch : ℝ) + 52 * cl - 52 * (Real.log 2 / L) = 52 * (((ch : ℝ) + cl) * L - Real.log 2) / L := by
      field_simp
    rw [e, abs_div, abs_of_pos hL0, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 52), div_le_iff₀ hL0]
    linarith only [hll, hL1]
  have hY : Real.log (val x) / L ≤ -293 := by rw [hlog]; linarith only [hYp1, hq1]
  have hYa : |Real.log (val x) / L| = -(Real.log (val x) / L) := abs_of_neg (by linarith only [hY])
  have hres : |val H + val l' - Real.log (val x) / L| ≤
      (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.log (val x) / L| := by
    have e : val H + val l' - Real.log (val x) / L = (val h + val l - Yp) +
        (val q1 - (val h - val C - val H)) + (val q3 - (val l - val q2)) + (val l' - (val q1 + val q3))
        - (val q2 - 52 * cl) - (52 * (ch : ℝ) + 52 * cl - 52 * (Real.log 2 / L)) := by
      rw [hlog, vC]; ring
    rw [e, hYa]
    have a1 := abs_sub ((val h + val l - Yp) + (val q1 - (val h - val C - val H)) +
      (val q3 - (val l - val q2)) + (val l' - (val q1 + val q3)) - (val q2 - 52 * cl))
      (52 * (ch : ℝ) + 52 * cl - 52 * (Real.log 2 / L))
    have a2 := abs_sub ((val h + val l - Yp) + (val q1 - (val h - val C - val H)) +
      (val q3 - (val l - val q2)) + (val l' - (val q1 + val q3))) (val q2 - 52 * cl)
    have a3 := abs_add_le ((val h + val l - Yp) + (val q1 - (val h - val C - val H)) +
      (val q3 - (val l - val q2))) (val l' - (val q1 + val q3))
    have a4 := abs_add_le ((val h + val l - Yp) + (val q1 - (val h - val C - val H)))
      (val q3 - (val l - val q2))
    have a5 := abs_add_le (val h + val l - Yp) (val q1 - (val h - val C - val H))
    have hY' : Real.log (val x) / L ≤ Yp - 15 := by rw [hlog]; linarith only [hq1]
    linarith only [a1, a2, a3, a4, a5, hV, d1, d2, d3, d4, hll', hY']
  have bH : 275 ≤ |val H| := by
    have := abs_sub_abs_le_abs_sub (val h - val C) (val H)
    have h2 := abs_sub_abs_le_abs_sub (val h) (val C)
    rw [abs_sub_comm (val h - val C)] at this
    have dH' : |val H - (val h - val C)| ≤ 1 := dH.trans (by norm_num)
    have C0 : 0 ≤ val C := by rw [vC]; exact hC0
    have : |val h - val C| = -(val h - val C) := abs_of_neg (by linarith only [hh1.2, C0])
    have h3 := abs_sub_abs_le_abs_sub (val h - val C) (val H)
    rw [abs_sub_comm (val h - val C)] at h3
    linarith only [h3, dH', this, C0, hh1.2]
  have bH2 : |val H| ≤ 2000 := by
    have := abs_sub_abs_le_abs_sub (val H) (val h - val C)
    linarith only [this, dH, hhC]
  have bl' : |val l'| ≤ 2 := by linarith only [b4]
  refine fixDD_faithful hm fH f4 (t1000_le.trans (by linarith only [bH]))
    (bH2.trans (le_trans (by norm_num : (2000 : ℝ) ≤ 2 ^ (11 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))) (by linarith only [bl', bH])
    (t1000_le.trans (by rw [hYa]; linarith only [hY])) hres

/-- **The faithful program's promise**, in the directed modes. -/
theorem lnaPNF_spec (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {e : Bool}
    {P : LFWords} {N : LFWordsN} {L : ℝ} (hP : LFAllN P N L) (he : e = true → L = 1)
    {B φ cE p0 p1 p2 p3 p4 p5 : ℚ} (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5)
    (hcE : decodes (lnaW P) (4 * cE / 2 ^ 53) = true) (hB : 11 * (B : ℝ) + φ ≤ 99 / 10) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (lnaPNF m e P N x) ∧
      |val (lnaPNF m e P N x) - Real.log (val x) / L| ≤ ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lnaPNF m e P N) := by
  refine ⟨fun x hx hpos => ?_, lna_ends fun x hr => ?_⟩
  · have hr : 1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 :=
      (l64Test _ (toNatBits_lt64 x)).1 ((l64Test _ (toNatBits_lt64 x)).2 (word_pos64 hx hpos))
    unfold lnaPNF
    by_cases hn : LnaNorm x
    · rw [ite_eq_left hn]
      obtain ⟨-, hN⟩ := lq64_cond hn
      by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64
      · rw [ite_eq_left h1, lna_one h1, Real.log_one, zero_div]
        obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
        refine ⟨f, ?_⟩
        rw [v, Rat.cast_zero, sub_zero, abs_zero]
        simpa using ulp_ge (0 : ℝ)
      · rw [ite_eq_right h1]
        exact lnaPNF_norm m hm hP he hQ hcE hB hx hN (lna_ne_one hx h1)
    · have hs : LnaSub x := by
        rw [lna_sub_iff]; rw [lna_norm_iff] at hn; omega
      rw [ite_eq_right hn, ite_eq_left hs]
      exact lnaPNF_sub m hm hP he hQ hcE hB hs
  · unfold lnaPNF
    rw [ite_eq_right fun hn => hr (by rw [lna_norm_iff] at hn; omega),
      ite_eq_right fun hs => hr (by rw [lna_sub_iff] at hs; omega)]

end Mathri.Log
