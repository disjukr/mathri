/-
The binary64 facts under the paths of `Mathri.Expm1.bxF` below `2^-56`: the value of a small word,
the integer product of the subnormal results (`sub_spec`), the double-double of `x·λ` (`dd_spec`),
and the hypotheses on a base (`BaseOK`).
-/
module

public import Mathri.Expm1.F64.AnyMode.Base
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- What the programs of a base need: `λ` with its double-double and integer, the thresholds, and
the kernel on `|x| < bnd`. -/
structure BaseOK (B : BaseW) (ker : BaseKer) (lam T F bnd : ℝ) : Prop where
  lam_lo : 69 / 100 ≤ lam
  lam_hi : lam ≤ 231 / 100
  fH : Fin64 (d64 B.wH)
  fL : Fin64 (d64 B.wL)
  err : |val (d64 B.wH) + val (d64 B.wL) - lam| ≤ 1 / 2 ^ 104
  H_lo : 69 / 100 ≤ val (d64 B.wH)
  H_hi : val (d64 B.wH) ≤ 231 / 100
  L_le : |val (d64 B.wL)| ≤ 1 / 2 ^ 51
  L_err : |(2 : ℝ) ^ B.sh * B.L.toNat / 2 ^ 64 - 2 * lam| ≤ 1 / 2 ^ 55
  sh_le : B.sh ≤ 3
  sub_lo : 2 ^ 51 ≤ B.aSub.toNat
  sub_hi : B.aSub.toNat ≤ 2 ^ 53
  sub_lam : 2 ^ 52 * (1 + 1 / 2 ^ 40) ≤ (B.aSub.toNat : ℝ) * lam
  sub_lam2 : (B.aSub.toNat : ℝ) * lam ≤ 2 ^ 53 - 2
  poly_word : 2 ^ 52 ≤ B.aPoly.toNat
  poly_val : wordAbs B.aPoly.toNat = T
  poly_hi : T * lam ≤ 1 / 16 - 1 / 2 ^ 20
  poly_lo : 1 / 32 ≤ T * lam
  far_word : ∃ c : ℕ, 2 ^ 52 ≤ c ∧ B.farU.toNat = 2 ^ 63 + c - 1 ∧ wordAbs c = F
  far_hi : Real.exp (F * lam) ≤ 2 ^ 60
  far_lo : Real.exp (-(F * lam)) < 1 / 2 ^ 55
  bnd_le : bnd ≤ 1021
  kerSpec : ∀ (m : Mode) (x : Binary64), Fin64 x → |val x| < bnd →
    ∃ ie : ℤ, -1022 ≤ ie ∧ ie ≤ 1021 ∧
      ((ker m x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (ker m x).1 ∧ Fin64 (ker m x).2.1 ∧ 1 ≤ val (ker m x).1 ∧ val (ker m x).1 ≤ 2 ∧
      |val (ker m x).2.1| ≤ val (ker m x).1 / 2 ^ 12 ∧
      |val (ker m x).1 + val (ker m x).2.1 - Real.exp (val x * lam) * 2 ^ (-ie)| ≤
        27 * val (ker m x).1 / 2 ^ 66

/-! ## Small words -/

/-- The value of a word below `2^-1021` in magnitude: its integer times `2^-1074`. -/
theorem val_small {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) :
    val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      (((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ)) := by
  by_cases h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
  · rw [val_word hx h0]
    have e1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 = 1 := by omega
    have e2 : 2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 63 % 2 ^ 52 =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    unfold wordAbs
    rw [e1, e2]
    norm_num
  · obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
    have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
    have hv : val x = m.toReal := by rw [← hm]; rfl
    obtain ⟨hs, hE, hF⟩ := fields_of_word m
    have he : m.expField = 0 := by rw [hE]; omega
    have h2047 : fmt.expAllOnesNat = 2047 := by decide
    have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -1074 := by decide
    have hfr : m.fracField = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [hF, hb]; omega
    have hsg : (if m.signBit = true then (-1 : ℝ) else 1) =
        (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) := by
      have hw := toNatBits_lt64 x
      rw [hs, ← hb]
      by_cases hc : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · have : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
        simp only [this, hc, decide_false, ite_true, Bool.false_eq_true, ite_false]
      · have : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
        simp only [this, hc, decide_true, ite_true, ite_false]
    rw [hv, ← hsg, ← hfr, Model.toReal_eq, Model.toDyadic?, ite_eq_left fmt_ieee,
      Model.ieeeToDyadic?]
    have hc : (Model.IEEE.isNaN m || Model.IEEE.isInfinite m) = false := by
      simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h2047, he]; simp
    rw [hc]
    simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true]
    cases hz : (m.fracField == 0)
    · simp only [Bool.false_eq_true, ite_false]
      rw [Model.Dyadic.toReal_mk]
      simp only [FloatLib.Floats.Formats.Flocq.bpow, binaryRadix,
        Radix.toReal]
      norm_num [mul_assoc]
    · have : m.fracField = 0 := by simpa using hz
      simp only [ite_true, this, Nat.cast_zero, zero_mul, mul_zero]
      rw [Model.Dyadic.toReal_mk]
      simp

/-- `ulp v ≥ 2^-1074`. -/
theorem ulp_ge_tiny (v : ℝ) : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp v := by
  obtain ⟨c, hc, e, -⟩ := ulp_spec v
  rw [e]; exact zpow_le_zpow_right₀ (by norm_num) hc

/-! ## The integer path -/

private theorem sub_word {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) {x : Binary64}
    (hk : ExecFloat.Binary.toNatBits x % 2 ^ 63 < B.aSub.toNat) :
    ∃ n : ℕ, bxSub B x = ExecFloat.Binary.ofNatBits
        (n + (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0 else 2 ^ 63)) ∧ n < 2 ^ 53 ∧
      |(n : ℝ) - (ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) * lam| ≤ 5 / 8 := by
  set k := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hkd
  have hw := toNatBits_lt64 x
  have hk53 : k < 2 ^ 53 := lt_of_lt_of_le hk hB.sub_hi
  have hsh : 2 ^ B.sh ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hB.sh_le
  have hks : k * 2 ^ B.sh < 2 ^ 56 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left k hsh) (by omega)
  set H := k * 2 ^ B.sh * B.L.toNat / 2 ^ 64 with hH
  have hHlt : H < 2 ^ 56 := by
    refine lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) hks
    rw [Nat.mul_comm (2 ^ 64)]
    exact Nat.mul_le_mul_left _ B.L.isLt.le
  set n := (H + 1) / 2 with hn
  set t : ℝ := (k : ℝ) * ((2 : ℝ) ^ B.sh * B.L.toNat / 2 ^ 64) / 2 with ht
  have htk : |t - (k : ℝ) * lam| ≤ 1 / 8 := by
    have e : t - (k : ℝ) * lam =
        (k : ℝ) * ((2 : ℝ) ^ B.sh * B.L.toNat / 2 ^ 64 - 2 * lam) / 2 := by rw [ht]; ring
    rw [e, abs_div, abs_mul, Nat.abs_cast, abs_two]
    have hkr : (k : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hk53.le
    have := mul_le_mul hkr hB.L_err (abs_nonneg _) (by positivity)
    have e2 : (2 : ℝ) ^ 53 * (1 / 2 ^ 55) = 1 / 4 := by norm_num
    linarith only [this, e2]
  have hH2 : (H : ℝ) ≤ 2 * t ∧ 2 * t < H + 1 := by
    have e : 2 * t = ((k * 2 ^ B.sh * B.L.toNat : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ) := by
      rw [ht]; push_cast; ring
    constructor
    · rw [e, hH]; exact Nat.cast_div_le
    · rw [e, hH, div_lt_iff₀ (by positivity)]
      exact_mod_cast (by
        have := Nat.lt_div_mul_add (a := k * 2 ^ B.sh * B.L.toNat) (b := 2 ^ 64) (by norm_num)
        omega : k * 2 ^ B.sh * B.L.toNat < (k * 2 ^ B.sh * B.L.toNat / 2 ^ 64 + 1) * 2 ^ 64)
  have hn1 : (H : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : H ≤ 2 * n)
  have hn2 : 2 * (n : ℝ) ≤ H + 1 := by exact_mod_cast (by omega : 2 * n ≤ H + 1)
  have hnt : |(n : ℝ) - t| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith only [hn1, hn2, hH2.1, hH2.2]
  have hnk : |(n : ℝ) - k * lam| ≤ 5 / 8 := by
    refine (abs_sub_le _ t _).trans ?_; linarith only [hnt, htk]
  have hn53 : n < 2 ^ 53 := by
    have h1 : (k : ℝ) * lam ≤ (B.aSub.toNat : ℝ) * lam :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le)
        (le_trans (by norm_num) hB.lam_lo)
    have h2 : (n : ℝ) < 2 ^ 53 := by
      have := (abs_le.1 hnk).2
      linarith only [this, h1, hB.sub_lam2]
    exact_mod_cast h2
  refine ⟨n, ?_, hn53, hnk⟩
  unfold bxSub ux64
  congr 1
  have ea : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat = k :=
    word64_abs_toNat x
  have es : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) <<<
      B.sh).toNat = k * 2 ^ B.sh := by
    rw [BitVec.toNat_shiftLeft, ea, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have eh : ((BitVec.ofNat 64 (k * 2 ^ B.sh * B.L.toNat / 2 ^ 64) + 1#64) >>> 1).toNat = n := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, ← hH,
      Nat.mod_eq_of_lt (by omega : H < 2 ^ 64), show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : H + 1 < 2 ^ 64), Nat.shiftRight_eq_div_pow, hn, pow_one]
  have eg : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat =
      (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0 else 2 ^ 63) := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow,
      Nat.testBit_eq_decide_div_mod_eq]
    by_cases hc : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 63 % 2 = 1 := by omega
      simp only [this, hc, decide_false, Bool.toNat_false, zero_mul, ite_true]
    · have : ExecFloat.Binary.toNatBits x / 2 ^ 63 % 2 = 1 := by omega
      simp only [this, hc, decide_true, Bool.toNat_true, one_mul, ite_false]
  rw [es, BitVec.toNat_or, eh, eg]
  split_ifs
  · rw [Nat.or_zero, Nat.add_zero]
  · rw [Nat.or_comm, Nat.add_comm]
    have := Nat.two_pow_add_eq_or_of_lt (i := 63) (b := n) (by omega) 1
    rw [Nat.mul_one] at this
    exact this.symm

/-- **The integer path** is faithful. -/
theorem sub_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) {x : Binary64} (hx : Fin64 x)
    (hk : ExecFloat.Binary.toNatBits x % 2 ^ 63 < B.aSub.toNat) :
    Fin64 (bxSub B x) ∧ |val (bxSub B x) - (Real.exp (val x * lam) - 1)| ≤
      ulp (Real.exp (val x * lam) - 1) := by
  obtain ⟨n, e, hn, hnk⟩ := sub_word hB hk
  set sg := (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0 else 2 ^ 63) with hsg
  have hsg' : sg = 0 ∨ sg = 2 ^ 63 := by rw [hsg]; split_ifs <;> simp
  have hw : n + sg < 2 ^ 64 := by omega
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (n + sg) : Binary64) = n + sg :=
    toNatBits_ofNatBits64 _ hw
  have fo : Fin64 (ExecFloat.Binary.ofNatBits (n + sg) : Binary64) :=
    fin_ofNatBits _ hw (by omega)
  have vo := val_small fo (by rw [hb]; omega)
  rw [hb] at vo
  have hk53 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53 := lt_of_lt_of_le hk hB.sub_hi
  have vx := val_small hx hk53
  rw [e]
  refine ⟨fo, ?_⟩
  set k := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hkd
  set σ : ℝ := (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) with hσ
  have vo' : val (ExecFloat.Binary.ofNatBits (n + sg) : Binary64) =
      σ * ((n : ℝ) * 2 ^ (-1074 : ℤ)) := by
    rw [vo, show (n + sg) % 2 ^ 63 = n by omega, hσ]
    congr 1
    have : (n + sg < 2 ^ 63) ↔ (ExecFloat.Binary.toNatBits x < 2 ^ 63) := by
      rw [hsg]; split_ifs with h
      · exact ⟨fun _ => h, fun _ => by omega⟩
      · exact ⟨fun h' => by omega, fun h' => absurd h' h⟩
    simp only [this]
  have aσ : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hp : (0 : ℝ) < 2 ^ (-1074 : ℤ) := two_zpow_pos _
  set t := val x * lam with ht
  have et : t = σ * ((k : ℝ) * lam * 2 ^ (-1074 : ℤ)) := by rw [ht, vx]; ring
  have d1 : |val (ExecFloat.Binary.ofNatBits (n + sg) : Binary64) - t| ≤
      5 / 8 * 2 ^ (-1074 : ℤ) := by
    rw [vo', et, show σ * ((n : ℝ) * 2 ^ (-1074 : ℤ)) - σ * ((k : ℝ) * lam * 2 ^ (-1074 : ℤ)) =
      σ * (((n : ℝ) - k * lam) * 2 ^ (-1074 : ℤ)) by ring, abs_mul, aσ, one_mul, abs_mul,
      abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hnk hp.le
  have hta : |t| ≤ 2 ^ (-1019 : ℤ) := by
    have hkr : (k : ℝ) * lam ≤ 2 ^ 55 := by
      have h1 : (k : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hk53.le
      have := mul_le_mul h1 hB.lam_hi (le_trans (by norm_num) hB.lam_lo) (by positivity)
      exact this.trans (by norm_num)
    have h0 : (0 : ℝ) ≤ (k : ℝ) * lam :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans (by norm_num) hB.lam_lo)
    rw [et, abs_mul, aσ, one_mul, abs_of_nonneg (mul_nonneg h0 hp.le)]
    refine (mul_le_mul_of_nonneg_right hkr hp.le).trans (le_of_eq ?_)
    rw [show (-1019 : ℤ) = 55 + -1074 by norm_num, zpow_add₀ (by norm_num)]
    norm_num
  have d2 : |Real.exp t - 1 - t| ≤ 1 / 8 * 2 ^ (-1074 : ℤ) := by
    have h1 : |t| ≤ 1 := hta.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    refine (Real.abs_exp_sub_one_sub_id_le h1).trans ?_
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hta 2).trans ?_
    rw [← zpow_natCast, ← zpow_mul,
      show (1 : ℝ) / 8 * 2 ^ (-1074 : ℤ) = 2 ^ (-1077 : ℤ) by
        rw [show (-1077 : ℤ) = -3 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine le_trans ?_ (ulp_ge_tiny _)
  have h := abs_sub_le (val (ExecFloat.Binary.ofNatBits (n + sg) : Binary64)) t (Real.exp t - 1)
  rw [abs_sub_comm t] at h
  generalize (2 : ℝ) ^ (-1074 : ℤ) = P at h d1 d2 hp ⊢
  linarith only [h, d1, d2, hp]

/-- `±0` is kept. -/
theorem sub_zero_eq {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) {x : Binary64}
    (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0) : bxSub B x = x := by
  have hk : ExecFloat.Binary.toNatBits x % 2 ^ 63 < B.aSub.toNat := by
    have := hB.sub_lo; omega
  obtain ⟨n, e, -, hnk⟩ := sub_word hB hk
  rw [h0, Nat.cast_zero, zero_mul, sub_zero, Nat.abs_cast] at hnk
  have n0 : n = 0 := by
    have : (n : ℝ) < 1 := lt_of_le_of_lt hnk (by norm_num)
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
  have hw := toNatBits_lt64 x
  have ew : n + (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0 else 2 ^ 63) =
      ExecFloat.Binary.toNatBits x := by split_ifs <;> omega
  rw [e, ew, ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## The double-double of `x·λ` -/

private theorem rm1 {m : Mode} {r z Z : ℝ} (h : r = Model.roundAt fmt z m) (hz : |z| ≤ Z) :
    |r - z| ≤ Z / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 := roundAtM_err m z
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    have : η ≤ 1 / 2 ^ 1001 := by
      unfold η
      rw [show (1 : ℝ) / 2 ^ 1001 = 2 ^ (-1001 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 * (1 / 2 ^ 1001) by ring]
    linarith only [this]
  rw [← h, h2u, show (1 : ℝ) / 2 ^ 52 * |z| = |z| / 2 ^ 52 by ring] at h1
  exact h1.trans (add_le_add (div_le_div_of_nonneg_right hz (by positivity)) hη)

/-- `(yh, yl)` is `x·λ`. -/
theorem dd_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : 1 / 2 ^ 500 ≤ |val x|) (h1 : |val x| ≤ 2 ^ 600) :
    Fin64 (bxH B m x) ∧ Fin64 (bxL B m x) ∧
      |val (bxH B m x) + val (bxL B m x) - val x * lam| ≤ |val x| / 2 ^ 101 ∧
      |val (bxH B m x) - val x * lam| ≤ |val x| * (7 / 2 ^ 52) ∧
      |val (bxL B m x)| ≤ |val x| * (8 / 2 ^ 52) := by
  set X := val x with hXd
  set a := |X| with had
  set h := val (d64 B.wH) with hhd
  set l := val (d64 B.wL) with hld
  have hpos : 0 < a := lt_of_lt_of_le (by positivity) h0
  have big : (2 : ℝ) ^ 602 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 602 = 2 ^ (602 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have b602 : a * 4 ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ big
    have e : (2 : ℝ) ^ 602 = 2 ^ 600 * 4 := by
      rw [show (602 : ℕ) = 600 + 2 from rfl, pow_add]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 400 := by
    have := div_le_div_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ 2 ^ 400)
    refine le_trans ?_ this
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hh0 : 0 < h := lt_of_lt_of_le (by norm_num) hB.H_lo
  have aXh : |X * h| = a * h := by rw [abs_mul, ← had, abs_of_pos hh0]
  have aXh' : |X * h| ≤ a * (231 / 100) := by
    rw [aXh]; exact mul_le_mul_of_nonneg_left hB.H_hi hpos.le
  obtain ⟨fy, vy⟩ := mulM_spec m hx hB.fH (by
    rw [← hXd, ← hhd]; linarith only [aXh', b602, hpos])
  rw [← hXd, ← hhd] at vy
  set yh := ExecFloat.Binary.mul x (d64 B.wH) m with hyh
  have ey := rm1 vy aXh'
  have g : OnGrid (X * h + val (-yh)) := by
    rw [val_neg fy, vy, ← sub_eq_add_neg]
    have ea : (2 : ℝ) ^ (-500 : ℤ) ≤ |X| := by
      rw [show (2 : ℝ) ^ (-500 : ℤ) = 1 / 2 ^ 500 by norm_num]; exact h0
    have eb : (2 : ℝ) ^ (-1 : ℤ) ≤ |h| := by
      rw [abs_of_pos hh0, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
      linarith only [hB.H_lo]
    have := onGrid_neg (mul_err_onGridM m (onGrid_val hx) (onGrid_val hB.fH) ea eb (by norm_num))
    rwa [neg_sub, ← hXd, ← hhd] at this
  have ex : X * h + val (-yh) = X * h - val yh := by rw [val_neg fy, ← sub_eq_add_neg]
  have ae : |X * h - val yh| ≤ a * (232 / 100) / 2 ^ 52 := by
    rw [abs_sub_comm]
    refine ey.trans ?_
    linarith only [tiny, hpos, show a / 2 ^ 400 ≤ a / 2 ^ 70 from
      div_le_div_of_nonneg_left hpos.le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by norm_num))]
  obtain ⟨fc, vc⟩ := fmaM_val m hx hB.fH (neg_fin fy) (by
    rw [← hXd, ← hhd, ex]; linarith only [ae, b602, hpos])
  rw [← hXd, ← hhd, roundAtM_of_onGrid m g, ex] at vc
  set c := ExecFloat.Binary.fma x (d64 B.wH) (-yh) m with hc
  have aXl : |X * l| ≤ a / 2 ^ 51 := by
    rw [abs_mul, ← had]
    refine (mul_le_mul_of_nonneg_left hB.L_le hpos.le).trans (le_of_eq (by ring))
  have az : |X * l + val c| ≤ a * (433 / 100) / 2 ^ 52 := by
    refine (abs_add_le _ _).trans ?_
    rw [vc]; linarith only [aXl, ae, hpos]
  obtain ⟨fz, vz⟩ := fmaM_val m hx hB.fL fc (by
    rw [← hXd, ← hld]; linarith only [az, b602, hpos])
  rw [← hXd, ← hld] at vz
  set yl := ExecFloat.Binary.fma x (d64 B.wL) c m with hyl
  have ez := rm1 vz az
  have e1 : |val yh + val yl - X * lam| ≤ a / 2 ^ 101 := by
    have e : val yh + val yl - X * lam = (val yl - (X * l + val c)) + X * (h + l - lam) := by
      rw [vc]; ring
    have k : |X * (h + l - lam)| ≤ a * (1 / 2 ^ 104) := by
      rw [abs_mul, ← had]; exact mul_le_mul_of_nonneg_left hB.err hpos.le
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have t2 : a / 2 ^ 400 ≤ a / 2 ^ 110 :=
      div_le_div_of_nonneg_left hpos.le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by norm_num))
    linarith only [ez, k, tiny, t2, hpos]
  have e2 : |val yh - X * lam| ≤ a * (7 / 2 ^ 52) := by
    have e : val yh - X * lam = (val yh - X * h) + X * (h - lam) := by ring
    have k : |h - lam| ≤ 1 / 2 ^ 50 := by
      have e' : h - lam = (h + l - lam) - l := by ring
      rw [e']
      refine (abs_sub _ _).trans ?_
      have := hB.err
      have := hB.L_le
      linarith only [hB.err, hB.L_le, show (1 : ℝ) / 2 ^ 104 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 by norm_num]
    have k' : |X * (h - lam)| ≤ a * (1 / 2 ^ 50) := by
      rw [abs_mul, ← had]; exact mul_le_mul_of_nonneg_left k hpos.le
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm] at ae
    linarith only [ae, k', hpos]
  refine ⟨fy, fz, e1, e2, ?_⟩
  show |val yl| ≤ a * (8 / 2 ^ 52)
  have e : val yl = (val yh + val yl - X * lam) - (val yh - X * lam) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have : a / 2 ^ 101 ≤ a / 2 ^ 52 :=
    div_le_div_of_nonneg_left hpos.le (by positivity) (pow_le_pow_right₀ (by norm_num)
      (by norm_num))
  linarith only [e1, e2, this]

end Mathri.Expm1
