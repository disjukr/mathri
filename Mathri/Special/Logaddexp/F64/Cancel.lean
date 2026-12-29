/-
The accurate path on binary64 inputs: `cancel` is within an ulp and `2^-183·a` of `log(e^m + e^-a)`, `a` the
magnitude of the maximum (`cancel_spec`).
-/
module

public import Mathri.Special.Logaddexp.F64.Fn
public import Mathri.Special.Logaddexp.F64.Acc
import Mathri.F64.Scale
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

open Mathri.IR Mathri.IR.Lin Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2500

/-- The fields of a normal negative number. -/
private theorem fields {x : Binary64} (fx : Fin64 x) (hn : 2 ^ 52 ≤ (absW x).toNat) (h0 : val x < 0) :
    ∃ f A : ℕ, ((bits64 x >>> 52) &&& 0x7ff#64).toNat = f ∧ (aWord x).toNat = A ∧ 1 ≤ f ∧ f ≤ 2046 ∧
      2 ^ 52 ≤ A ∧ A < 2 ^ 53 ∧ -val x = A * 2 ^ ((f : ℤ) - 1075) := by
  rw [sp64_absW] at hn
  have hv := val_word fx hn
  have hw := toNatBits_lt64 x
  have hf := (fin_iff_word64 x).1 fx
  have hb := sp64_bits x
  have e1 : ((bits64 x >>> 52) &&& 0x7ff#64).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow,
      show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have e2 : (aWord x).toNat = 2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 := by
    unfold aWord
    rw [BitVec.toNat_add, BitVec.toNat_and, hb, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl]
    omega
  generalize ExecFloat.Binary.toNatBits x = n at *
  refine ⟨_, _, e1, e2, by omega, by omega, by omega, by omega, ?_⟩
  have hs : ¬ n < 2 ^ 63 := by
    intro h; rw [ite_eq_left h, one_mul] at hv
    unfold wordAbs at hv
    have : 0 ≤ val x := by rw [hv]; positivity
    linarith only [this, h0]
  rw [hv, ite_eq_right hs]
  unfold wordAbs
  rw [show n % 2 ^ 63 % 2 ^ 52 = n % 2 ^ 52 by omega, show n % 2 ^ 63 / 2 ^ 52 = n / 2 ^ 52 % 2048 by omega]
  ring

private theorem ow_eq {w : BitVec 64} {n : ℕ} (h : w.toNat = n) : w = ow n := by
  apply BitVec.eq_of_toNat_eq
  unfold ow
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt w.isLt]

/-- `iWord` is `|m|·2^54`. -/
private theorem iWord_spec {m : Binary64} (fm : Fin64 m) (m1 : -1024 < val m) (m2 : val m ≤ -(1 / 4)) :
    ∃ I : ℕ, iWord m = ow I ∧ I < 2 ^ 64 ∧ -(I / 2 ^ 54 : ℝ) = val m := by
  have hn : 2 ^ 52 ≤ (absW m).toNat := by
    rw [sp64_absW]
    by_contra h
    have := (word_cmp fm (c := 2 ^ 52) le_rfl).1 (not_le.1 h)
    unfold wordAbs at this
    rw [abs_of_nonpos (by linarith only [m2])] at this
    norm_num at this
    linarith only [this, m2, (by norm_num : (4503599627370496 : ℝ) * (1 / 2 ^ 1074) ≤ 1 / 8)]
  obtain ⟨f, A, e1, e2, f1, f2, A1, A2, hv⟩ := fields fm hn (by linarith only [m2])
  have A1r : (2 : ℝ) ^ (52 : ℤ) ≤ A := by exact_mod_cast A1
  have A2r : (A : ℝ) < 2 ^ (53 : ℤ) := by exact_mod_cast A2
  have p := two_zpow_pos ((f : ℤ) - 1075)
  have g1 : 1021 ≤ f := by
    by_contra h
    have h1 := mul_lt_mul_of_pos_right A2r p
    rw [← hv, ← zpow_add₀ (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (53 + ((f : ℤ) - 1075)) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [h3] at h2
    linarith only [h1, h2, m2]
  have g2 : f ≤ 1032 := by
    by_contra h
    have h1 := mul_le_mul_of_nonneg_right A1r p.le
    rw [← hv, ← zpow_add₀ (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (10 : ℤ) ≤ 2 ^ (52 + ((f : ℤ) - 1075)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
    linarith only [h1, h2, h3, m1]
  have hs : (((bits64 m >>> 52) &&& 0x7ff#64) - 1021#64).toNat % 64 = f - 1021 := by
    rw [BitVec.toNat_sub, e1, show (1021#64).toNat = 1021 from rfl]; omega
  have hlt : A * 2 ^ (f - 1021) < 2 ^ 64 := by
    calc A * 2 ^ (f - 1021) < 2 ^ 53 * 2 ^ (f - 1021) := Nat.mul_lt_mul_of_pos_right A2 (by positivity)
      _ ≤ 2 ^ 53 * 2 ^ 11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ 64 := by norm_num
  refine ⟨A * 2 ^ (f - 1021), ow_eq ?_, hlt, ?_⟩
  · unfold iWord
    rw [hs]
    change (aWord m <<< (f - 1021)).toNat = _
    rw [BitVec.toNat_shiftLeft, e2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  · rw [neg_eq_iff_eq_neg, hv, show (f : ℤ) - 1075 = ((f - 1021 : ℕ) : ℤ) - 54 by omega, zpow_sub₀ (by norm_num),
      zpow_natCast]
    push_cast; norm_num; ring

private theorem cancelW_eq (b : Bool) {D : PAccData} (hL : AccLinOK D) {I A e : ℕ} {S a : ℝ}
    (hA : AccOK D I A e S a) (hI : I < 2 ^ 64) (hA2 : A < 2 ^ 53) :
    cancelW b D (ow I) (ow A) (ow e) =
      outF b (ow (if decide (laV D I A e < 0) then 1 else 0))
        (ow ((laV D I A e).natAbs / 2 ^ laK (laV D I A e).natAbs % 2 ^ 32))
        (ow ((laV D I A e).natAbs / 2 ^ laK (laV D I A e).natAbs / 2 ^ 32)) (ow (laK (laV D I A e).natAbs)) (ow e) := by
  unfold cancelW
  have h := laAccIR_eval (fun w => ExecFloat.Binary.ofNatBits w) hL (Γ := [.u64, .u64, .u64])
    (.cons (ow I) (.cons (ow A) (.cons (ow e) .nil))) hA hI hA2 rfl rfl rfl
  simp only [Exp.evalP, h, Env.pushT, List.reverseAux]
  exact outIR_eval b _ _ _ _ _ _ _ _

/-- **The accurate path.** -/
theorem cancel_spec (b : Bool) {D : PAccData} (hD : PAccOK D) (hL : AccLinOK D) {m M : Binary64} {j : ℤ} {a : ℝ}
    (fm : Fin64 m) (m1 : -1024 < val m) (m2 : val m ≤ -(1 / 4)) (fM : Fin64 M) (nM : 2 ^ 52 ≤ (absW M).toNat)
    (M0 : val M < 0) (hj : j = 64 ∨ j = -336 ∧ (2 : ℝ) ^ (-680 : ℤ) ≤ -val M) (ha : a = -val M * 2 ^ (j - 64))
    (ha1 : a ≤ 3 / 4) (h1 : a / 2 ≤ Real.exp (val m)) (h2 : Real.exp (val m) ≤ 2 * a)
    (hS : |Real.exp (val m) - (1 - Real.exp (-a))| ≤ 1 / 40) :
    Fin64 (cancel b D m M (BitVec.ofInt 64 j)) ∧
      |val (cancel b D m M (BitVec.ofInt 64 j)) - Real.log (Real.exp (val m) + Real.exp (-a))| ≤
        ulp (Real.log (Real.exp (val m) + Real.exp (-a))) + a / 2 ^ 183 := by
  obtain ⟨I, i1, i2, i3⟩ := iWord_spec fm m1 m2
  obtain ⟨f, A, e1, e2, f1, f2, A1, A2, hv⟩ := fields fM nM M0
  have A1r : (2 : ℝ) ^ (52 : ℤ) ≤ A := by exact_mod_cast A1
  have A2r : (A : ℝ) < 2 ^ (53 : ℤ) := by exact_mod_cast A2
  have ha' : a = A * 2 ^ ((f : ℤ) + j - 1139) := by
    rw [ha, hv, mul_assoc, ← zpow_add₀ (by norm_num), show (f : ℤ) - 1075 + (j - 64) = f + j - 1139 by ring]
  have k1 : 0 ≤ (f : ℤ) + j := by
    rcases hj with rfl | ⟨rfl, hj⟩
    · omega
    · by_contra h
      have h1 := mul_lt_mul_of_pos_right A2r (two_zpow_pos ((f : ℤ) - 1075))
      rw [← hv, ← zpow_add₀ (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (53 + ((f : ℤ) - 1075)) ≤ 2 ^ (-680 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith only [h1, h2, hj]
  have k2 : (f : ℤ) + j < 1200 := by
    by_contra h
    have h1 := mul_le_mul_of_nonneg_right A1r (two_zpow_pos ((f : ℤ) + j - 1139)).le
    rw [← ha', ← zpow_add₀ (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (52 + ((f : ℤ) + j - 1139)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_zero] at h2
    linarith only [h1, h2, ha1]
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le k1
  rw [he] at ha' k2
  have a0 : 0 ≤ a := by rw [ha']; positivity
  have w3 : eWord M (BitVec.ofInt 64 j) = ow e := by
    apply ow_eq
    unfold eWord
    rw [BitVec.toNat_add, e1, BitVec.toNat_ofInt]
    omega
  rw [← i3] at h1 h2 hS ⊢
  have hA := acc_real hD i2 A1 A2 ha' ha1 h1 h2
  have ho := out_spec b hA (by omega) hS a0 (by linarith only [ha1])
  have hr := cancelW_eq b hL hA i2 A2
  unfold cancel
  rw [i1, ow_eq e2, w3, hr, show Real.exp (-(I / 2 ^ 54)) + Real.exp (-a) =
    1 + (Real.exp (-(I / 2 ^ 54)) - (1 - Real.exp (-a))) by ring]
  exact ho

end Mathri.Special.Logaddexp.F64
