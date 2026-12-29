/-
The errors of the parts of the binary64 `trigamma` (`Mathri.Special.Trigamma.F64.Fn`), each within an ulp of `ψ₁(x)`:

* `row_spec`: `1 ≤ x < 16`; `smlF_spec`: `2^-30 ≤ x < 1`, `ψ₁(1 + x) + 1/x²`;
* `inv_spec`: `1/x` for `x ≥ 2^60`;
* `tinyF_spec`: `1/x²` for `2^-512 < x < 2^-30`, scaled; `ovf_spec`: below, an overflow.
-/
module

public import Mathri.Special.Trigamma.F64.Fn
public import Mathri.Special.Trigamma.F64.Row
public import Mathri.F64.Result
import Mathri.Special.Digamma.F64.Parts
import Mathri.Special.Trigamma.Real
import Mathri.Special.F64.ScaleBack
import Mathri.F64.Split
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Trigamma.F64

open Mathri.F64 Mathri.NoFma Mathri.IR Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Digamma.F64 (oneP dK dW hz2_le one_spec sum_ulp)

set_option exponentiation.threshold 2000

theorem psi1_le' {t : ℝ} (ht : 1 ≤ t) : psi1 t ≤ 1 / t + 1 / t ^ 2 := hz2_le ht

theorem psi1_pos' {t : ℝ} (ht : 0 < t) : 0 < psi1 t := lt_trans (by positivity) (psi1_pos ht)

/-- A rounding error of the size `t/19·2^-53` in the argument. -/
private theorem psi1_move {t h : ℝ} (ht : 1 ≤ t) (hh : |h| ≤ 1 / 8 / 2 ^ 53) :
    |psi1 (t + h) - psi1 t| ≤ psi1 t / 2 / 2 ^ 53 := by
  have t0 : 0 < t := by linarith only [ht]
  have k := abs_psi1_expand_le t0 hh (by linarith only [ht]) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, zero_add, one_mul, mul_one, pow_one,
    Nat.cast_one] at k
  rw [← psi1_hz] at k
  have h32 : Mathri.Real.hz (1 + 2) t ≤ psi1 t := by
    rw [psi1_hz]
    refine (Mathri.Real.summable_hz (by norm_num) t0).tsum_le_tsum (fun m => ?_) (Mathri.Real.summable_hz (by norm_num) t0)
    have m0 : (1 : ℝ) ≤ t + m := by have := Nat.cast_nonneg (α := ℝ) m; linarith only [this, ht]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ m0 (by norm_num))
  refine k.trans ?_
  have := mul_le_mul hh (mul_le_mul_of_nonneg_left h32 (show (0 : ℝ) ≤ 2 * (1 + 1) by norm_num))
    (mul_nonneg (by norm_num) (Mathri.Real.hz_nonneg _ t0)) (by positivity)
  linarith only [this]

private theorem og (n : ℤ) (e : ℤ) (v : ℝ) (hv : v = n * 2 ^ e) (hn : |n| < 2 ^ 53) (he : -1074 ≤ e) : OnGrid v :=
  hv ▸ onGrid_of_int n e hn he

/-- **`1 ≤ x < 16`.** -/
theorem row_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {x : Binary64} (fx : Fin64 x) (h1 : 1 ≤ val x)
    (h2 : val x < 16) :
    Fin64 ((dK b T x (x - dW T x 12)).1 + (dK b T x (x - dW T x 12)).2) ∧
      |val ((dK b T x (x - dW T x 12)).1 + (dK b T x (x - dW T x 12)).2) - psi1 (val x)| ≤ ulp (psi1 (val x)) := by
  obtain ⟨c, g12, w12, -, -, hc, c1, c17, H⟩ := cell_spec b hT fx h1 h2
  have x0 : 0 < val x := by linarith only [h1]
  have hc' := abs_le.1 hc
  obtain ⟨fz, vz⟩ := sub_sterb fx g12 (by linarith only [hc'.2, w12, c1]) (by linarith only [hc'.1, w12, c1])
    (by norm_num; linarith only [h2])
  rw [w12] at vz
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) 0 (by rw [abs_of_pos x0]; norm_num; exact h1)
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val g12) 0 (by
    rw [w12, abs_of_pos (by linarith only [c1])]; norm_num; exact c1)
  rw [w12] at hn
  obtain ⟨k1, k2, -, k4⟩ := H _ fz ⟨(m - n) * 2 ^ 60, by rw [vz, hm, hn]; push_cast; norm_num; ring⟩
    (by rw [vz, add_sub_cancel, sub_self, abs_zero]; positivity)
  rw [vz, add_sub_cancel] at k4
  have p := psi1_pos' x0
  have hV : |psi1 (val x)| ≤ 2 ^ 63 := by
    rw [abs_of_pos p]
    refine (psi1_le' h1).trans ?_
    have a1 : 1 / val x ≤ 1 := by rw [div_le_one x0]; exact h1
    have a2 : 1 / val x ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ h1
    linarith only [a1, a2]
  exact sum_ulp k1 k2 (by rw [abs_of_pos p]; exact k4) hV

/-- **`ψ₁(1 + a)`** for `a < 1`. -/
theorem oneP_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 30 ≤ val a) (h1 : val a < 1) :
    Fin64 (oneP b T a).1 ∧ Fin64 (oneP b T a).2 ∧
      |val (oneP b T a).1 + val (oneP b T a).2 - psi1 (1 + val a)| ≤ psi1 (1 + val a) * (101 / 100) / 2 ^ 53 ∧
        |val (oneP b T a).2| ≤ 1 / 2 ^ 8 := by
  obtain ⟨f1, v1⟩ := one_spec
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hs : |val (d64 Mathri.Special.Digamma.F64.wOne) + val a| = 1 + val a := by rw [v1, abs_of_pos (by linarith only [a0])]
  obtain ⟨fy, vy⟩ := add_ok f1 fa (by rw [hs]; linarith only [h1])
  have ey := rn_err (val (d64 Mathri.Special.Digamma.F64.wOne) + val a)
  rw [hs, ← vy, v1] at ey
  have y1 : 1 ≤ val (d64 Mathri.Special.Digamma.F64.wOne + a) := by
    rw [vy, v1]; exact rn_ge (og 1 0 1 (by norm_num) (by norm_num) (by norm_num)) (by linarith only [a0])
  have ey' := abs_le.1 ey
  obtain ⟨c, g12, w12, g13, w13, hc, c1, c17, H⟩ := cell_spec b hT fy y1 (by linarith only [ey'.2, h1])
  unfold oneP
  set y := d64 Mathri.Special.Digamma.F64.wOne + a with hy
  have hc' := abs_le.1 hc
  have z0 : |val a - (c - 1)| ≤ (1 + val a) / 19 + 1 / 2 ^ 47 := by
    rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, ey'.1, ey'.2, h1]
  obtain ⟨fz, vz⟩ := sub_ok fa g13 (by rw [w13]; linarith only [z0, h1])
  rw [w13] at vz
  have ez := rn_err (val a - (c - 1))
  rw [← vz] at ez
  have hz : ∃ k : ℤ, val (a - dW T y 13) * 2 ^ 112 = k := by
    have m1 : IsMul (-112) (val a) := by
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) (-60) (by rw [abs_of_pos a0]; norm_num at h0 ⊢; linarith only [h0])
      exact ⟨n, by rw [hn]; norm_num⟩
    have m2 : IsMul (-112) c := by
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val g12) 0 (by
        rw [w12, abs_of_pos (by linarith only [c1])]; norm_num; exact c1)
      rw [w12] at hn
      exact IsMul.mono ⟨n, hn⟩ (by norm_num)
    obtain ⟨k, hk⟩ := round_isMul (by norm_num) (m1.sub (m2.sub (IsMul.one (by norm_num))))
    refine ⟨k, ?_⟩
    rw [vz, hk, mul_assoc]
    norm_num
  have hd : |c + val (a - dW T y 13) - (1 + val a)| ≤ 1 / 8 / 2 ^ 53 := by
    rw [show c + val (a - dW T y 13) - (1 + val a) = val (a - dW T y 13) - (val a - (c - 1)) by ring]
    linarith only [ez, z0, h1]
  have hd' := abs_le.1 hd
  obtain ⟨k1, k2, k3, k4⟩ := H _ fz hz (by
    rw [abs_le]; constructor <;> linarith only [hd'.1, hd'.2, ey'.1, ey'.2, h1])
  refine ⟨k1, k2, ?_, k3⟩
  have m := psi1_move (t := 1 + val a) (by linarith only [a0]) hd
  rw [add_sub_cancel] at m
  have := abs_add_le (val (dK b T y (a - dW T y 13)).1 + val (dK b T y (a - dW T y 13)).2 -
    psi1 (c + val (a - dW T y 13))) (psi1 (c + val (a - dW T y 13)) - psi1 (1 + val a))
  rw [sub_add_sub_cancel] at this
  have p := psi1_pos' (t := 1 + val a) (by linarith only [a0])
  linarith only [this, m, k4, (abs_le.1 m).2, p]

/-- **`2^-30 ≤ x < 1`.** -/
theorem smlF_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {x : Binary64} (fx : Fin64 x)
    (h0 : 1 / 2 ^ 30 ≤ val x) (h1 : val x < 1) :
    Fin64 (smlF b T x) ∧ |val (smlF b T x) - psi1 (val x)| ≤ ulp (psi1 (val x)) := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  obtain ⟨p1, p2, p3, p4⟩ := oneP_spec b hT fx h0 h1
  obtain ⟨i1, i2, i3, i4⟩ := invSq_spec b fx h0 (by linarith only [h1])
  have hst : psi1 (val x) = 1 / val x ^ 2 + psi1 (1 + val x) := by rw [add_comm 1]; exact psi1_step x0
  have hP := psi1_le' (t := 1 + val x) (by linarith only [x0])
  have hP0 := psi1_pos' (t := 1 + val x) (by linarith only [x0])
  have V1 : 1 ≤ 1 / val x ^ 2 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ x0.le h1.le
  have V2 : 1 / val x ^ 2 ≤ 2 ^ 60 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) h0 2
    norm_num at this ⊢; linarith only [this]
  have hP1 : psi1 (1 + val x) ≤ 2 := by
    have a1 : 1 / (1 + val x) ≤ 1 := by rw [div_le_one (by linarith only [x0])]; linarith only [x0]
    have a2 : 1 / (1 + val x) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith only [x0])
    linarith only [hP, a1, a2]
  have hR : psi1 (1 + val x) ≤ 4 / 5 * (1 / val x ^ 2) := by
    refine hP.trans ?_
    have e : 4 / 5 * (1 / val x ^ 2) - (1 / (1 + val x) + 1 / (1 + val x) ^ 2) =
        (4 + 8 * val x - 6 * val x ^ 2 - 5 * val x ^ 3) / (5 * (val x ^ 2 * (1 + val x) ^ 2)) := by field_simp; ring
    have x2 : val x ^ 2 ≤ val x := by
      have := mul_le_mul_of_nonneg_left h1.le x0.le; linarith only [this]
    have x3 : val x ^ 3 ≤ val x := by
      have := mul_le_mul_of_nonneg_left (x2.trans h1.le) x0.le; linarith only [this]
    have : 0 ≤ 4 / 5 * (1 / val x ^ 2) - (1 / (1 + val x) + 1 / (1 + val x) ^ 2) := by
      rw [e]; exact div_nonneg (by linarith only [x2, x3, h1]) (by positivity)
    linarith only [this]
  unfold smlF
  set A := 1 / val x ^ 2
  set B := psi1 (1 + val x)
  have p3' := abs_le.1 p3
  have p4' := abs_le.1 p4
  have i3' := abs_le.1 i3
  have i4' := abs_le.1 i4
  have s1 : |val (invSq b x).1| ≤ 2 * A := by rw [abs_le]; constructor <;> linarith only [i3'.1, i3'.2, i4'.1, i4'.2, V1]
  have s2 : |val (oneP b T x).1| ≤ 3 := by rw [abs_le]; constructor <;> linarith only [p3'.1, p3'.2, p4'.1, p4'.2, hP0, hP1]
  obtain ⟨fw, w, vw, ew⟩ := pairSum_spec i1 i2 p1 p2 (by linarith only [s1, s2, V2]) (by linarith only [i4, p4, V2])
  refine ⟨fw, ?_⟩
  rw [vw, hst]
  have hAB : 0 < A + B := by linarith only [V1, hP0]
  have hu := ulp_ge (A + B)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos hAB] at hu
  refine faithful ?_
  have ew' := abs_le.1 ew
  have s3 := abs_add_le (val (invSq b x).1) (val (oneP b T x).1)
  have k : |w - (A + B)| ≤ B * (101 / 100) / 2 ^ 53 + (A + B) / 2 ^ 59 := by
    rw [abs_le]
    constructor <;> linarith only [ew'.1, ew'.2, s3, s1, s2, i4, p4, i3'.1, i3'.2, p3'.1, p3'.2, V1, hP0]
  linarith only [k, hu, hR, V1]

/-! ## Large and tiny arguments -/

/-- **`x ≥ 2^60`.** -/
theorem inv_spec {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ 60 ≤ val x) :
    Fin64 (d64 w1P / x) ∧ |val (d64 w1P / x) - psi1 (val x)| ≤ ulp (psi1 (val x)) := by
  have x0 : 0 < val x := by linarith only [h0]
  obtain ⟨f1, v1⟩ := one_spec
  replace f1 : Fin64 (d64 w1P) := f1
  replace v1 : val (d64 w1P) = 1 := v1
  have Q0 : 0 < 1 / val x := by positivity
  have Q1 : 1 / val x ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) h0
  obtain ⟨f, v⟩ := div_ok f1 fx x0.ne' (by rw [v1, abs_of_pos Q0]; linarith only [Q1])
  refine ⟨f, ?_⟩
  rw [v, v1]
  have l := (psi1_large (z := val x) (by linarith only [h0])).1
  have u := psi1_le' (t := val x) (by linarith only [h0])
  rw [show 1 / val x ^ 2 = 1 / val x * (1 / val x) by field_simp] at u
  have hu := ulp_ge (psi1 (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos (lt_of_lt_of_le Q0 l)] at hu
  have m := mul_le_mul_of_nonneg_left Q1 Q0.le
  refine faithful ?_
  rw [abs_le]
  constructor <;> linarith only [l, u, hu, m, Q0]

/-- The double of a power of two by its word. -/
private theorem pow_word {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2046) :
    Fin64 (f64w (j * 2 ^ 52)) ∧ val (f64w (j * 2 ^ 52)) = 2 ^ ((j : ℤ) - 1023) := by
  have hw : ExecFloat.Binary.toNatBits (f64w (j * 2 ^ 52)) = j * 2 ^ 52 := toNatBits_ofNatBits_lt _ (by omega)
  have hm : j * 2 ^ 52 % 2 ^ 63 = j * 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  have f : Fin64 (f64w (j * 2 ^ 52)) := (fin_iff_word64 _).2 (by rw [hw]; omega)
  refine ⟨f, ?_⟩
  rw [val_word f (by rw [hw, hm]; omega), hw, hm, ite_eq_left (by omega), one_mul]
  unfold wordAbs
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), add_zero, show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num,
    ← zpow_add₀ (by norm_num)]
  congr 1; ring

private theorem sh1 {n : ℕ} (u : BitVec 64) (hu : u.toNat = n) (h : n / 2 ^ 52 ≤ 2000) :
    ((2045#64 - u >>> 52) <<< 52).toNat = (2045 - n / 2 ^ 52) * 2 ^ 52 := by
  have e : (u >>> 52).toNat = n / 2 ^ 52 := by rw [BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

private theorem sh2 {n : ℕ} (u : BitVec 64) (hu : u.toNat = n) (h1 : 511 ≤ n / 2 ^ 52) (h : n / 2 ^ 52 ≤ 1500) :
    ((3067#64 - (u >>> 52) <<< 1) <<< 52).toNat = (3067 - 2 * (n / 2 ^ 52)) * 2 ^ 52 := by
  have e : (u >>> 52).toNat = n / 2 ^ 52 := by rw [BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- The scaling of `x`: `y = x·2^s` in `[1/2, 1)`, exact, and `2^(2s)`. -/
private theorem scale_spec {x : Binary64} (fx : Fin64 x) (hs : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : 511 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52) (h2 : ExecFloat.Binary.toNatBits x / 2 ^ 52 ≤ 992) :
    ∃ s : ℤ, 30 ≤ s ∧ s ≤ 511 ∧ Fin64 (scF x) ∧ val (scF x) = val x * 2 ^ s ∧ 1 / 2 ≤ val (scF x) ∧ val (scF x) < 1 ∧
      Fin64 (scC x) ∧ val (scC x) = 2 ^ (2 * s) := by
  set n := ExecFloat.Binary.toNatBits x with hn
  have hb : (bits64 x).toNat = n := sp64_bits x
  have hm : n % 2 ^ 63 = n := Nat.mod_eq_of_lt hs
  have hv := val_word fx (by rw [← hn, hm]; omega)
  rw [← hn, hm, ite_eq_left hs, one_mul] at hv
  unfold scF scC
  rw [sh1 _ hb (by omega), sh2 _ hb h1 (by omega)]
  have hr : n % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  unfold wordAbs at hv
  set E := n / 2 ^ 52
  set r := n % 2 ^ 52
  obtain ⟨fS, vS⟩ := pow_word (j := 2045 - E) (by omega) (by omega)
  obtain ⟨fC, vC⟩ := pow_word (j := 3067 - 2 * E) (by omega) (by omega)
  have eS : (((2045 - E : ℕ) : ℤ) - 1023) = 1022 - E := by omega
  have eC : (((3067 - 2 * E : ℕ) : ℤ) - 1023) = 2 * (1022 - E) := by omega
  rw [eS] at vS
  rw [eC] at vC
  have hy : val x * 2 ^ (1022 - (E : ℤ)) = ((2 ^ 52 + r : ℕ) : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [hv, mul_assoc, ← zpow_add₀ (by norm_num)]
    push_cast
    congr 2
    ring
  have hr' : (r : ℝ) < 2 ^ 52 := by exact_mod_cast hr
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have y1 : 1 / 2 ≤ val x * 2 ^ (1022 - (E : ℤ)) := by
    rw [hy, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; push_cast; linarith only [r0]
  have y2 : val x * 2 ^ (1022 - (E : ℤ)) < 1 := by
    rw [hy, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; push_cast; linarith only [hr']
  have g : OnGrid (val x * 2 ^ (1022 - (E : ℤ))) := by
    rw [hy]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    rw [Nat.abs_cast]; omega
  have hp : |val x * val (f64w ((2045 - E) * 2 ^ 52))| ≤ 2 ^ 64 := by
    rw [vS, abs_of_pos (by linarith only [y1])]; linarith only [y2]
  obtain ⟨fy, vy⟩ := mul_ok fx fS hp
  rw [vS, roundAt_of_onGrid g] at vy
  exact ⟨1022 - E, by omega, by omega, fy, vy, by rw [vy]; exact y1, by rw [vy]; exact y2, fC, vC⟩

/-- **`2^-512 < x < 2^-30`.** -/
theorem tinyF_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hs : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : 511 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52) (h2 : ExecFloat.Binary.toNatBits x / 2 ^ 52 ≤ 992) :
    Close64 (tinyF b x) (psi1 (val x)) 0 := by
  obtain ⟨s, s1, s2, fy, vy, y1, y2, fC, vC⟩ := scale_spec fx hs h1 h2
  have y0 : 0 < val (scF x) := by linarith only [y1]
  have ps := two_zpow_pos s
  have x0 : 0 < val x := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) ps.le
    linarith only [this, vy, y0]
  obtain ⟨i1, i2, i3, i4⟩ := invSq_spec b fy (by linarith only [y1]) (by linarith only [y2])
  unfold tinyF
  set y := scF x
  have V1 : 1 ≤ 1 / val y ^ 2 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ y0.le y2.le
  have V2 : 1 / val y ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) y1 2
    linarith only [this]
  have p2s : (2 : ℝ) ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, zpow_add₀ (by norm_num)]
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ (2 * s) := by
    rw [show (2 : ℝ) ^ 60 = 2 ^ (60 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hst : psi1 (val x) = (1 / val y ^ 2 + psi1 (val x + 1) / 2 ^ (2 * s)) * 2 ^ (2 * s) := by
    rw [psi1_step x0, add_mul, div_mul_cancel₀ _ (two_zpow_pos _).ne', p2s, vy]
    field_simp
  have hP0 := psi1_pos' (t := val x + 1) (by linarith only [x0])
  have hP1 : psi1 (val x + 1) ≤ 2 := by
    have a1 : 1 / (val x + 1) ≤ 1 := by rw [div_le_one (by linarith only [x0])]; linarith only [x0]
    have a2 : 1 / (val x + 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith only [x0])
    linarith only [psi1_le' (t := val x + 1) (by linarith only [x0]), a1, a2]
  have hδ0 : 0 ≤ psi1 (val x + 1) / 2 ^ (2 * s) := by positivity
  have hδ1 : psi1 (val x + 1) / 2 ^ (2 * s) ≤ 1 / 2 ^ 59 := by
    rw [div_le_iff₀ (two_zpow_pos _)]; linarith only [hP1, big]
  rw [hst]
  set δ := psi1 (val x + 1) / 2 ^ (2 * s)
  set V := 1 / val y ^ 2
  have i3' := abs_le.1 i3
  obtain ⟨fR, vR⟩ := add_ok i1 i2 (by rw [abs_le]; constructor <;> linarith only [i3'.1, i3'.2, V1, V2])
  have σ0 : 0 < V + δ := by linarith only [V1, hδ0]
  have k := sback_spec (R := (invSq b y).1 + (invSq b y).2) (σ := V + δ) (z := val (invSq b y).1 + val (invSq b y).2) fR fC vC vR
    (by rw [abs_of_pos σ0]; exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by linarith only [V1, hδ0]))
    (by rw [abs_of_pos σ0, abs_le]; constructor <;> linarith only [i3'.1, i3'.2, V1, hδ0, hδ1])
  have hR : 0 < val ((invSq b y).1 + (invSq b y).2) := by
    rw [vR]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (rn_ge (og 1 (-1) _ (by norm_num) (by norm_num) (by norm_num)) ?_)
    linarith only [i3'.1, V1]
  unfold sback at k
  rwa [ite_eq_right ?_] at k
  intro hc
  have fz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
  have := (lt_iff fR fz.1).1 hc
  rw [fz.2] at this
  linarith only [this, hR]

/-- **`0 < x ≤ 2^-512`**: beyond the largest finite value. -/
theorem ovf_spec {x : Binary64} (h0 : 0 < val x) (h1 : val x ≤ 2 ^ (-512 : ℤ)) :
    Close64 (d64 0x7ff0000000000000) (psi1 (val x)) 0 := by
  have hp := psi1_pos h0
  have hb : (2 : ℝ) ^ 1024 ≤ psi1 (val x) := by
    refine le_trans ?_ hp.le
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ h0.le h1 2
    have e : ((2 : ℝ) ^ (-512 : ℤ)) ^ 2 = 2 ^ (-1024 : ℤ) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [e] at this
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
    rw [← zpow_natCast (2 : ℝ) 1024, ← zpow_add₀ (by norm_num)]; norm_num
  have hV : 0 < psi1 (val x) := lt_of_lt_of_le (by positivity) hb
  refine .inr ⟨?_, ?_⟩
  · unfold infOf64; rw [ite_eq_right (not_lt.2 hV.le)]
  · rw [max64_def, zpow_zero, one_mul, abs_of_pos hV]
    have hu := ulp_ge (psi1 (val x))
    have a := abs_nonneg (psi1 (val x))
    have : (0 : ℝ) < 2 ^ 971 := by positivity
    have h2 : 0 ≤ ulp (psi1 (val x)) := le_trans (by positivity) hu
    generalize (2 : ℝ) ^ 1024 = X at *
    generalize (2 : ℝ) ^ 971 = Y at *
    linarith only [hb, this, h2]

end Mathri.Special.Trigamma.F64
