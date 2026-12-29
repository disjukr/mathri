/-
`lbeta` for `b ≥ 2^64` (docs/lbeta.md): `log B(a, b)` is `-lam a b` up to `2^-58` relatively (`lB_huge`), and `lam` is
homogeneous, so the pair is taken with `b` scaled into `[16, 32)`. With FMA (`f`) or without.
-/
module

public import Mathri.Special.Beta.F64.Bounds
public import Mathri.Special.F64.ScaleBack
public import Mathri.F64.Result
public import Mathri.F64.Word
import Mathri.Expm1.F64.Poly
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of a power of two, `2^e ≤ y < 2^(e+1)`. -/
def hE (y : Binary64) : BitVec 64 := bits64 y - (bits64 y &&& 0x000fffffffffffff#64)
/-- `2^(4 - e)`. -/
def hD (y : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (0x8020000000000000#64 - hE y).toNat
/-- `2^(e - 4)`. -/
def hU (y : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (hE y - 0x0040000000000000#64).toNat

/-- `lbeta` for `b ≥ 2^64`. -/
def lHuge (f : Bool) (T Td : List (BitVec 64)) (x y : Binary64) : Binary64 :=
  let P := farV f T Td true (x * hD y) (y * hD y)
  sback (P.1 + P.2) (hU y)

/-- A power of two by its word. -/
private theorem pow_word {E : ℕ} (h0 : 1 ≤ E) (h1 : E ≤ 2046) :
    Fin64 (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) = 2 ^ ((E : ℤ) - 1023) := by
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) = E * 2 ^ 52 :=
    toNatBits_ofNatBits_lt _ (by omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) := by
    refine (fin_iff_word64 _).2 ?_
    rw [hw]; omega
  refine ⟨f, ?_⟩
  rw [val_word f (by rw [hw]; omega), hw, ite_eq_left (by omega), one_mul]
  unfold wordAbs
  rw [show E * 2 ^ 52 % 2 ^ 63 % 2 ^ 52 = 0 by omega, show E * 2 ^ 52 % 2 ^ 63 / 2 ^ 52 = E by omega, add_zero]
  push_cast
  rw [show (E : ℤ) - 1023 = 52 + ((E : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]; norm_num

/-- The scales. -/
theorem h_ok {y : Binary64} (fy : Fin64 y) (hy : 2 ^ 64 ≤ val y) :
    ∃ k : ℕ, 60 ≤ k ∧ Fin64 (hD y) ∧ val (hD y) = 2 ^ (-(k : ℤ)) ∧ Fin64 (hU y) ∧ val (hU y) = 2 ^ (k : ℤ) ∧
      16 ≤ val y * 2 ^ (-(k : ℤ)) ∧ val y * 2 ^ (-(k : ℤ)) ≤ 32 := by
  obtain ⟨w1, w2, w3⟩ := pos_word fy ((by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ 64).trans hy)
  have w4 := (fin_iff_word64 y).1 fy
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits y)
  rw [← w3] at b1 b2
  have e1 : (bits64 y).toNat = ExecFloat.Binary.toNatBits y := sp64_bits y
  generalize ExecFloat.Binary.toNatBits y = w at *
  obtain ⟨E, r, hw, hr⟩ : ∃ E r : ℕ, w = E * 2 ^ 52 + r ∧ r < 2 ^ 52 := ⟨w / 2 ^ 52, w % 2 ^ 52, by omega, by omega⟩
  have hE' : w / 2 ^ 52 = E := by omega
  rw [hE'] at b1 b2
  have E1 : 1087 ≤ E := by
    by_contra hc
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (E : ℤ) - 1022 ≤ 64 by omega)
    have e : (2 : ℝ) ^ (64 : ℤ) = 2 ^ 64 := by norm_cast
    linarith only [this, b2, hy, e]
  have E2 : E ≤ 2046 := by omega
  have eE : (hE y).toNat = E * 2 ^ 52 := by
    unfold hE
    have m : (bits64 y &&& 0x000fffffffffffff#64).toNat = r := by
      rw [BitVec.toNat_and, e1, show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [BitVec.toNat_sub, m, e1]; omega
  have eD : (0x8020000000000000#64 - hE y).toNat = (2050 - E) * 2 ^ 52 := by
    rw [BitVec.toNat_sub, eE, show (0x8020000000000000#64).toNat = 2050 * 2 ^ 52 by decide]; omega
  have eU : (hE y - 0x0040000000000000#64).toNat = (E - 4) * 2 ^ 52 := by
    rw [BitVec.toNat_sub, eE, show (0x0040000000000000#64).toNat = 4 * 2 ^ 52 by decide]; omega
  obtain ⟨d1, d2⟩ := pow_word (E := 2050 - E) (by omega) (by omega)
  obtain ⟨u1, u2⟩ := pow_word (E := E - 4) (by omega) (by omega)
  have rD : hD y = ExecFloat.Binary.ofNatBits ((2050 - E) * 2 ^ 52) := congrArg ExecFloat.Binary.ofNatBits eD
  have rU : hU y = ExecFloat.Binary.ofNatBits ((E - 4) * 2 ^ 52) := congrArg ExecFloat.Binary.ofNatBits eU
  refine ⟨E - 1027, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rD]; exact d1
  · rw [rD, d2, show ((2050 - E : ℕ) : ℤ) - 1023 = -((E - 1027 : ℕ) : ℤ) by omega]
  · rw [rU]; exact u1
  · rw [rU, u2, show ((E - 4 : ℕ) : ℤ) - 1023 = ((E - 1027 : ℕ) : ℤ) by omega]
  · have := mul_le_mul_of_nonneg_right b1 (two_zpow_pos (-((E - 1027 : ℕ) : ℤ))).le
    rw [← zpow_add₀ (by norm_num), show (E : ℤ) - 1023 + -((E - 1027 : ℕ) : ℤ) = 4 by omega] at this
    exact le_trans (by norm_num) this
  · have := mul_le_mul_of_nonneg_right b2.le (two_zpow_pos (-((E - 1027 : ℕ) : ℤ))).le
    rw [← zpow_add₀ (by norm_num), show (E : ℤ) - 1022 + -((E - 1027 : ℕ) : ℤ) = 5 by omega] at this
    exact this.trans (by norm_num)

private theorem lam_mul {X Y c : ℝ} (hc : 0 < c) : lam (X * c) (Y * c) = lam X Y * c := by
  unfold lam
  rw [← add_mul, mul_div_mul_right _ _ hc.ne', mul_div_mul_right _ _ hc.ne']; ring

theorem lHuge_spec (f : Bool) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true) {x y : Binary64}
    (fx : Fin64 x) (fy : Fin64 y) (hy : 2 ^ 64 ≤ val y) (hyx : val y ≤ val x) :
    Close64 (lHuge f T Td x y) (lB (val x) (val y)) 0 := by
  obtain ⟨k, k1, d1, d2, u1, u2, y1, y2⟩ := h_ok fy hy
  have c0 := two_zpow_pos (-(k : ℤ))
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have x0 := y0.trans_le hyx
  have hx' := mul_le_mul_of_nonneg_right hyx c0.le
  have cle : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have xle : val x * 2 ^ (-(k : ℤ)) ≤ 2 ^ (1023 : ℤ) := by
    have h1 := (le_abs_self _).trans ((Model.abs_toReal_le_posMaxFinite_of_isFinite _ fx).trans max_lt_two_1024.le)
    have h2 := mul_le_mul h1 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -(k : ℤ) ≤ -1 by omega)) c0.le (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have nrm : ∀ {z : ℝ}, 16 ≤ z → (2 : ℝ) ^ (-1022 : ℤ) ≤ z := fun h => (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 16).trans h
  obtain ⟨gx, vx⟩ := Mathri.Expm1.mul_pow2 fx d1 d2
    (by rw [abs_of_pos x0]; exact nrm (by linarith only [hy, hyx, show (16 : ℝ) ≤ 2 ^ 64 by norm_num]))
    (by rw [abs_of_pos (mul_pos x0 c0)]; exact nrm (y1.trans hx')) (by rw [abs_of_pos (mul_pos x0 c0)]; exact xle)
  obtain ⟨gy, vy⟩ := Mathri.Expm1.mul_pow2 fy d1 d2
    (by rw [abs_of_pos y0]; exact nrm (by linarith only [hy, show (16 : ℝ) ≤ 2 ^ 64 by norm_num]))
    (by rw [abs_of_pos (mul_pos y0 c0)]; exact nrm y1) (by rw [abs_of_pos (mul_pos y0 c0)]; exact hx'.trans xle)
  rw [← vy, ← vx] at hx'
  rw [← vy] at y1 y2
  obtain ⟨ε, he, a⟩ := farV_ap f hT hTd true gx gy (y1.trans hx') (le_trans (by norm_num) y1) hx' (y2.trans (by norm_num))
  obtain ⟨e, -⟩ := far_err true y1 hx' he
  have h16 := (far_err true y1 hx' he).2
  rw [farR_z y1 hx', vx, vy, lam_mul c0] at a e h16
  obtain ⟨n1, n2⟩ := lB_huge hy hyx
  set l := lam (val x) (val y) * 2 ^ (-(k : ℤ)) with hl
  unfold lHuge
  dsimp only
  generalize farV f T Td true (x * hD y) (y * hD y) = P at *
  have l16 : 16 ≤ l := by linarith only [h16]
  have E1 := a.err.trans e
  rw [abs_neg, abs_of_pos (by linarith only [l16] : 0 < l)] at E1
  have m : max 1 (l / 746) ≤ l / 16 := max_le (by linarith only [l16]) (by linarith only [l16])
  have n3 := mul_le_mul_of_nonneg_right n1 c0.le
  rw [← abs_of_pos c0, ← abs_mul, abs_of_pos c0, add_mul, ← hl, div_mul_eq_mul_div, ← hl] at n3
  set σ := lB (val x) (val y) * 2 ^ (-(k : ℤ)) with hσ
  have n3' := abs_le.1 n3
  have σn : σ < 0 := by linarith only [n3'.2, l16]
  obtain ⟨g, v, -⟩ := op_add a.f1 a.f2 ((abs_add_le _ _).trans ((add_le_add a.hi a.lo).trans (by
    rw [← vy]
    linarith only [y2, y1, show (2 : ℝ) ^ 80 ≤ 2 ^ 1000 from pow_le_pow_right₀ (by norm_num) (by norm_num)])))
  have fin := sback_spec g u1 u2 v (σ := σ) (by
      rw [abs_of_neg σn, show (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 by rw [zpow_neg, one_div]; norm_cast]
      have : (1 : ℝ) / 2 ^ 900 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      linarith only [this, n3'.2, l16]) (by
      rw [abs_of_neg σn]
      have E1' := abs_le.1 E1
      rw [abs_le]; constructor <;> linarith only [E1'.1, E1'.2, n3'.1, n3'.2, m, l16])
  rwa [hσ, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one] at fin

end Mathri.Special.Beta.F64
