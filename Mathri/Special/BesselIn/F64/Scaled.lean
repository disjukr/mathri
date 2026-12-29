/-
The paths of the binary64 `e^(-a)·I₀(a)` and `e^(-a)·I₁(a)`, `a = |x|`: `nearE0` and `nearE1` below 31, `farE_spec` for every
finite `a` from 31 on; and the arguments next to 0: `tiny1` and `tiny2` for `I₁` and `I₂`, `tinyE` for `e^(-a)·I₁(a)`.
-/
module

public import Mathri.Special.BesselIn.F64.Main
import Mathri.Special.F64.NearU
import Mathri.Special.F64.LogCell
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.BesselIn.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Beta.F64
  Mathri.Special.BesselI Mathri.Special.BesselI.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (wOne)

set_option exponentiation.threshold 2000

variable {T : List (BitVec 64)} {n : ℕ}

/-- Finite values are below `2^1024`. -/
theorem val_lt_top {x : Binary64} (fx : Fin64 x) : |val x| < 2 ^ (1024 : ℤ) := by
  have h := (word_cmp fx (c := 0x7ff0000000000000) (by norm_num)).1 (by have := sp64_fin_lt fx; norm_num at this ⊢; exact this)
  rwa [show wordAbs 0x7ff0000000000000 = 2 ^ (1024 : ℤ) by unfold wordAbs; norm_num] at h

/-- The product with a power of two is exact. -/
theorem mul_two {x c : Binary64} (fx : Fin64 x) (fc : Fin64 c) {k : ℤ} (vc : val c = 2 ^ k) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x|)
    (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x * 2 ^ k|) (hk : k ≤ -1) : Fin64 (x * c) ∧ val (x * c) = val x * 2 ^ k := by
  have hb : |val x * val c| ≤ 2 ^ (1023 : ℤ) := by
    rw [vc, abs_mul, abs_of_pos (two_zpow_pos k), show (1023 : ℤ) = 1024 + -1 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul (val_lt_top fx).le (zpow_le_zpow_right₀ (by norm_num) hk) (two_zpow_pos _).le (two_zpow_pos _).le
  have f := mul_fin fx fc hb
  exact ⟨f, by rw [mul_val f, vc, roundAt_mul_two_zpow k h1 h2, roundAt_of_onGrid (onGrid_val fx)]⟩

/-- The sum of a pair times a power of two. -/
theorem sum_scale {p q C : Binary64} {Φ ε l : ℝ} (h : Pr p q Φ ε l) (e0 : ε ≤ 3 / 2 ^ 56) (h0 : 1 / 2 ^ 400 ≤ Φ)
    (h1 : Φ ≤ 2 ^ 20) (fC : Fin64 C) {k : ℤ} (vC : val C = 2 ^ k) : Close64 ((p + q) * C) (Φ * 2 ^ k) 0 := by
  have P := le_trans (by positivity) h0
  have he := h.err.trans (mul_le_mul_of_nonneg_right e0 P)
  obtain ⟨f, v⟩ := add_ok h.fp h.fq (by
    have := abs_le_of_sub he
    rw [abs_of_nonneg P] at this
    norm_num at this h1 ⊢; linarith only [this, h1])
  exact back_spec f fC vC v (le_trans (by norm_num) h0) he

/-- **`e^(-a)·I₀(a)` below 31.** -/
theorem nearE0 (b : Bool) (hT : TabOK T 0) {a : Binary64} (fa : Fin64 a) (a0 : 0 ≤ val a) (a1 : val a ≤ 31) :
    let P := dirP b T (ixY 47 0x8010#32 (d64 w3 + a)) a
    Close64 ((P.1 + P.2) * d64 (wS 0)) (lapI 0 0 (val a)) 0 := by
  intro P
  obtain ⟨h, h0, h1⟩ := row_spec b hT fa a0 a1
  have := sum_scale h (by norm_num) (le_trans (by norm_num) h0) (h1.trans (by norm_num))
    (kS (n := 0) (by norm_num)).1 (kS (n := 0) (by norm_num)).2
  rwa [show 2 ^ sg 0 * lapI 0 0 (val a) * 2 ^ (-(sg 0 : ℤ)) = lapI 0 0 (val a) by rw [zpow_neg, zpow_natCast]; field_simp] at this

private theorem c0 {z : Binary64} {r : ℝ} (h : Fin64 z ∧ |val z - r| ≤ ulp r) : Close64 z r 0 :=
  .inl ⟨h.1, by rw [zpow_zero, one_mul]; exact h.2⟩

/-- **`e^(-a)·I₁(a)` below 31.** -/
theorem nearE1 (b : Bool) (hT : TabOK T 1) {a : Binary64} (fa : Fin64 a) (a0 : 1 / 2 ^ 55 ≤ val a) (a1 : val a ≤ 31) :
    let P := dirP b T (ixY 47 0x8010#32 (d64 w3 + a)) a
    let X := a * d64 wm9
    Close64 (X * P.1 + pmX b X P.1 P.2) (val a * lapI 1 0 (val a)) 0 := by
  intro P X
  have A0 : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨h, h0, h1⟩ := row_spec b hT fa A0.le a1
  have e9 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 2 ^ 9 := by norm_num
  have t : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 64 := by
    rw [show (1 : ℝ) / 2 ^ 64 = 2 ^ (-64 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have x0 : 1 / 2 ^ 64 ≤ val a * 2 ^ (-9 : ℤ) := by rw [e9]; norm_num at a0 ⊢; linarith only [a0]
  obtain ⟨fX, vX⟩ := mul_two fa km9.1 km9.2 (by rw [abs_of_pos A0]; exact t.trans (le_trans (by norm_num) a0))
    (by rw [abs_of_pos (mul_pos A0 (two_zpow_pos _))]; exact t.trans x0) (by norm_num)
  have g := h.mulX b fX (by rw [vX]; exact le_trans (by norm_num) x0) (by rw [vX, e9]; norm_num; linarith only [a1])
    (le_trans (by norm_num) h0) (h1.trans (by norm_num)) (by norm_num) (by norm_num)
  have P0 : 0 < 2 ^ sg 1 * lapI 1 0 (val a) := lt_of_lt_of_le (by positivity) h0
  have r := g.sum (mul_pos (by rw [vX]; exact mul_pos A0 (two_zpow_pos _)) P0) (by
    refine (mul_le_mul (b := 1) ?_ h1 P0.le (by norm_num)).trans (by norm_num)
    rw [vX, e9]; norm_num; linarith only [a1]) (by norm_num)
  rw [show val X * (2 ^ sg 1 * lapI 1 0 (val a)) = val a * lapI 1 0 (val a) by
    rw [vX, e9, show sg 1 = 9 from rfl]; field_simp] at r
  exact c0 r

/-- What the words of `a` against `2^58` and `2^500` say. -/
def WordOK (u : BitVec 64) (a : ℝ) : Prop :=
  (u.toNat < w58.toNat → a ≤ 2 ^ 58) ∧ (¬ u.toNat < w58.toNat → 2 ^ 58 ≤ a) ∧ (u.toNat < w500.toNat → a ≤ 2 ^ 500) ∧
    (¬ u.toNat < w500.toNat → 2 ^ 500 ≤ a)

/-- **`e^(-a)·I_n(a)` from 31 on.** -/
theorem farE_spec (b : Bool) (hn : n ≤ 2) (hT : TabOK T n) {a : Binary64} (fa : Fin64 a) (h0 : 31 ≤ val a) {u : BitVec 64}
    (hu : WordOK u (val a)) : Close64 (farE b T u a) (val a ^ n * lapI n 0 (val a)) 0 := by
  obtain ⟨u1, u2, u3, u4⟩ := hu
  have a0 : 0 < val a := by linarith only [h0]
  have hc : w58.toNat < w500.toNat := by decide
  unfold farE
  dsimp only
  -- the pair and the scale
  have fin : ∀ {A t C : Binary64} {k : ℤ} {m : ℕ}, Fin64 A → 1 ≤ val A → val A ≤ 2 ^ 540 → val a = val A * (2 ^ m) ^ 2 →
      Fin64 t → (val t = 0 ∨ 1 / 2 ^ 59 ≤ val t) → val t ≤ 1 / 30 → |val t - 1 / val a| ≤ 1 / 2 ^ 57 → Fin64 C → val C = 2 ^ k →
      2 ^ 16 * (2 : ℝ) ^ m * 2 ^ k = 1 →
      Close64 (((farV b T 115 A (d64 wOne / A) t).1 + (farV b T 115 A (d64 wOne / A) t).2) * C) (val a ^ n * lapI n 0 (val a)) 0 := by
    intro A t C k m fA A0 A1 hA ft t0 t1 t2 fC vC hk
    obtain ⟨h, w0, w1⟩ := farP_spec b hn hT fA A0 A1 ft t0 t1 h0 t2
    have s0 : 0 < √(val A) := Real.sqrt_pos.2 (by linarith only [A0])
    have s1 : 1 ≤ √(val A) := Real.one_le_sqrt.2 A0
    have s2 : √(val A) ≤ 2 ^ 270 := Real.sqrt_le_iff.2 ⟨by positivity, A1.trans (le_of_eq (by rw [← pow_mul]))⟩
    have e : √(val a) = √(val A) * 2 ^ m := by rw [hA, Real.sqrt_mul (by linarith only [A0]), Real.sqrt_sq (by positivity)]
    have r := sum_scale h (by norm_num) (by
      rw [le_div_iff₀ s0]
      exact (mul_le_mul_of_nonneg_left s2 (by positivity)).trans (le_trans (by norm_num) w0))
      ((div_le_self (le_trans (by positivity) w0) s1).trans w1) fC vC
    have e2 : 2 ^ 16 * (√(val a) * (val a ^ n * lapI n 0 (val a))) / √(val A) * 2 ^ k = val a ^ n * lapI n 0 (val a) := by
      rw [e]
      calc _ = 2 ^ 16 * 2 ^ m * 2 ^ k * (val a ^ n * lapI n 0 (val a)) * (√(val A) / √(val A)) := by ring
        _ = _ := by rw [hk, div_self s0.ne', one_mul, mul_one]
    rwa [e2] at r
  have i0 : 0 < 1 / val a := by positivity
  have zero : ¬ u.toNat < w58.toNat → |val (d64 0) - 1 / val a| ≤ 1 / 2 ^ 57 := fun h => by
    rw [k0.2, zero_sub, abs_neg, abs_of_pos i0]
    exact (one_div_le_one_div_of_le (by positivity) (u2 h)).trans (by norm_num)
  by_cases h5 : u.toNat < w500.toNat
  · rw [ite_eq_left h5, ite_eq_left h5]
    have ha5 : val a ≤ 2 ^ 540 := (u3 h5).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    by_cases h58 : u.toNat < w58.toNat
    · rw [ite_eq_left h58]
      obtain ⟨f, r0, r1, r2⟩ := inv_near fa h0 (u1 h58)
      exact fin (m := 0) fa (by linarith only [h0]) ha5 (by rw [pow_zero, one_pow, mul_one]) f (.inr r0) r1 r2 kF.1 kF.2 (by norm_num)
    · rw [ite_eq_right h58]
      exact fin (m := 0) fa (by linarith only [h0]) ha5 (by rw [pow_zero, one_pow, mul_one]) k0.1 (.inl k0.2) (by rw [k0.2]; norm_num)
        (zero h58) kF.1 kF.2 (by norm_num)
  · have h58 : ¬ u.toNat < w58.toNat := fun h => h5 (h.trans hc)
    rw [ite_eq_right h5, ite_eq_right h5, ite_eq_right h58]
    have hb := u4 h5
    have hm := val_lt_top fa
    rw [abs_of_pos a0] at hm
    have p5 : (0 : ℝ) < 2 ^ 500 := by positivity
    have ez : (2 : ℝ) ^ (-500 : ℤ) = 1 / 2 ^ 500 := by rw [zpow_neg, one_div]; norm_cast
    have l1 : 1 ≤ val a * 2 ^ (-500 : ℤ) := by rw [ez, mul_one_div, le_div_iff₀ p5, one_mul]; exact hb
    have one : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨fA, vA⟩ := mul_two fa km500.1 km500.2 (by rw [abs_of_pos a0]; exact one.trans (by linarith only [h0]))
      (by rw [abs_of_pos (mul_pos a0 (two_zpow_pos _))]; exact one.trans l1) (by norm_num)
    refine fin (m := 250) fA (by rw [vA]; exact l1) ?_ ?_ k0.1 (.inl k0.2) (by rw [k0.2]; norm_num) (zero h58) kFb.1 kFb.2 ?_
    · rw [vA, ez, mul_one_div, div_le_iff₀ p5, ← pow_add]
      refine hm.le.trans ?_
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · rw [vA, ez, ← pow_mul]; field_simp
    · rw [show (-266 : ℤ) = -((16 + 250 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_add]; field_simp

/-! ## Next to 0 -/

private theorem half {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 1) {L : ℝ} (hL : |val a / 2 - L| ≤ |L| / 2 ^ 54) :
    Close64 (a * d64 wHalf) L 0 := by
  have e : val a * val (d64 wHalf) = val a / 2 := by rw [kH.2]; norm_num; ring
  obtain ⟨f, v⟩ := mul_ok fa kH.1 (by
    rw [e, abs_of_nonneg (by linarith only [h0])]; exact le_trans (by linarith only [h1]) (by norm_num : (1 : ℝ) ≤ 2 ^ 64))
  exact c0 ⟨f, by rw [v, e]; exact faithful_rel hL⟩

/-- **`I₁(a)` for `a ≤ 2^-30`.** -/
theorem tiny1 {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 1 / 2 ^ 30) : Close64 (a * d64 wHalf) (iR 1 (val a)) 0 := by
  obtain ⟨l, r⟩ := iR_small 1 h0 (h1.trans (by norm_num))
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at l r
  refine half fa h0 (h1.trans (by norm_num)) ?_
  have s : val a ^ 2 ≤ 1 / 2 ^ 30 * (1 / 2 ^ 30) := by rw [sq]; exact mul_le_mul h1 h1 h0 (by positivity)
  have m := mul_le_mul_of_nonneg_left s (by linarith only [h0] : 0 ≤ val a / 2)
  generalize iR 1 (val a) = L at *
  rw [abs_of_nonneg (by linarith only [l, h0] : 0 ≤ L), abs_le]
  norm_num at m ⊢
  constructor <;> linarith only [l, r, m, h0]

/-- **`e^(-a)·I₁(a)` for `a ≤ 2^-55`.** -/
theorem tinyE {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 1 / 2 ^ 55) :
    Close64 (a * d64 wHalf) (val a * lapI 1 0 (val a)) 0 := by
  obtain ⟨l, r⟩ := iR_small 1 h0 (h1.trans (by norm_num))
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at l r
  refine half fa h0 (h1.trans (by norm_num)) ?_
  have e : val a * lapI 1 0 (val a) = Real.exp (-val a) * iR 1 (val a) := by
    rw [iR_eq_lap, pow_one, mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [e]
  have x0 := Real.add_one_le_exp (-val a)
  have x1 : Real.exp (-val a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
  generalize Real.exp (-val a) = X at *
  generalize iR 1 (val a) = I at *
  have I0 : 0 ≤ I := by linarith only [l, h0]
  have s : val a ^ 2 ≤ 1 / 2 ^ 55 * (1 / 2 ^ 55) := by rw [sq]; exact mul_le_mul h1 h1 h0 (by positivity)
  have m := mul_le_mul_of_nonneg_left s (by linarith only [h0] : 0 ≤ val a / 2)
  have m1 := mul_le_mul_of_nonneg_right x1 I0
  have m2 := mul_le_mul_of_nonneg_right x0 I0
  have m3 := mul_le_mul_of_nonneg_right h1 I0
  have L0 : 0 ≤ X * I := mul_nonneg (by linarith only [x0, h1, (by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1)]) I0
  rw [abs_of_nonneg L0, abs_le]
  norm_num at m m3 ⊢
  constructor <;> linarith only [l, r, m, m1, m2, m3, h0, I0]

/-- **`I₂(a)` for `a ≤ 2^-30`.** -/
theorem tiny2 {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 1 / 2 ^ 30) :
    Close64 (a * d64 w8th * a) (iR 2 (val a)) 0 := by
  obtain ⟨l, r⟩ := iR_small 2 h0 (h1.trans (by norm_num))
  have e8 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial], show val a ^ 2 / 2 ^ 2 / 2 = val a / 8 * val a by ring] at l r
  have s : val a ^ 2 ≤ 1 / 2 ^ 30 * (1 / 2 ^ 30) := by rw [sq]; exact mul_le_mul h1 h1 h0 (by positivity)
  have q0 : 0 ≤ val a / 8 * val a := mul_nonneg (by linarith only [h0]) h0
  have m := mul_le_mul_of_nonneg_left s q0
  by_cases hs : 1 / 2 ^ 600 ≤ val a
  · have t : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 603 := by
      rw [show (1 : ℝ) / 2 ^ 603 = 2 ^ (-603 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have t2 : (1 : ℝ) / 2 ^ 603 = 1 / 2 ^ 600 * (1 / 8) := by rw [show (603 : ℕ) = 600 + 3 from rfl, pow_add]; norm_num
    have t3 : (0 : ℝ) < 1 / 2 ^ 600 := by positivity
    obtain ⟨f1, v1⟩ := mul_two fa k8.1 k8.2 (by
        rw [abs_of_nonneg h0]; rw [t2] at t
        generalize (1 : ℝ) / 2 ^ 600 = q at *
        generalize (2 : ℝ) ^ (-1022 : ℤ) = Y at *
        linarith only [t, hs, t3]) (by
        rw [e8, abs_of_nonneg (by linarith only [h0])]; rw [t2] at t
        generalize (1 : ℝ) / 2 ^ 600 = q at *
        generalize (2 : ℝ) ^ (-1022 : ℤ) = Y at *
        linarith only [t, hs]) (by norm_num)
    rw [e8, mul_one_div] at v1
    obtain ⟨f2, v2⟩ := mul_ok f1 fa (by rw [v1, abs_of_nonneg q0]; norm_num at m s ⊢; nlinarith only [s, h0])
    refine c0 ⟨f2, ?_⟩
    rw [v2, v1]
    refine faithful_rel ?_
    generalize iR 2 (val a) = L at *
    rw [abs_of_nonneg (by linarith only [l, q0] : 0 ≤ L), abs_le]
    norm_num at m ⊢
    constructor <;> linarith only [l, r, m, q0]
  · have hs := (not_le.1 hs).le
    have e : val a * val (d64 w8th) = val a / 8 := by rw [k8.2, e8, mul_one_div]
    obtain ⟨f1, v1⟩ := mul_ok fa k8.1 (by rw [e, abs_of_nonneg (by linarith only [h0])]; norm_num at h1 ⊢; linarith only [h1])
    rw [e] at v1
    have b0 : 0 ≤ val (a * d64 w8th) := by
      rw [v1]; exact rn_ge (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)) (by linarith only [h0])
    have b1 : val (a * d64 w8th) ≤ val a := by
      rw [v1]
      have := Model.roundAt_mono fmt (by linarith only [h0] : val a / 8 ≤ val a)
      rwa [roundAt_of_onGrid (onGrid_val fa)] at this
    have sm : (1 : ℝ) / 2 ^ 600 * (1 / 2 ^ 600) * 2 ≤ 2 ^ (-1074 : ℤ) := by
      rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by rw [zpow_neg, one_div]; norm_cast]
      rw [show (1 : ℝ) / 2 ^ 600 * (1 / 2 ^ 600) * 2 = 1 / 2 ^ 1199 by
        rw [show (1199 : ℕ) = 599 + 600 from rfl, show (600 : ℕ) = 599 + 1 from rfl, pow_succ, pow_add, pow_succ]; field_simp]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have z0 : 0 ≤ val (a * d64 w8th) * val a := mul_nonneg b0 h0
    have z1 : val (a * d64 w8th) * val a ≤ 1 / 2 ^ 600 * (1 / 2 ^ 600) := mul_le_mul (b1.trans hs) hs h0 (by positivity)
    have z2 : val a / 8 * val a ≤ 1 / 2 ^ 600 * (1 / 2 ^ 600) := mul_le_mul (by linarith only [h0, hs]) hs h0 (by positivity)
    have y0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := two_zpow_pos _
    have g1 : OnGrid ((2 : ℝ) ^ (-1074 : ℤ)) := by simpa using onGrid_of_int 1 (-1074) (by norm_num) le_rfl
    have one : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨f2, v2⟩ := mul_ok f1 fa (by
      rw [abs_of_nonneg z0]; exact le_trans (by linarith only [z1, sm, one, z0]) (by norm_num : (1 : ℝ) ≤ 2 ^ 64))
    refine c0 ⟨f2, ?_⟩
    have k1 : 0 ≤ val (a * d64 w8th * a) := by rw [v2]; exact rn_ge (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)) z0
    have k2 : val (a * d64 w8th * a) ≤ 2 ^ (-1074 : ℤ) := by
      rw [v2, ← roundAt_of_onGrid g1]; exact Model.roundAt_mono fmt (by
        generalize (1 : ℝ) / 2 ^ 600 = q at *; linarith only [z1, sm, z0])
    refine le_trans ?_ (ulp64_ge_min _)
    generalize (2 : ℝ) ^ (-1074 : ℤ) = Y at *
    generalize (1 : ℝ) / 2 ^ 600 = q at *
    rw [abs_le]
    norm_num at m
    constructor <;> linarith only [k1, k2, l, r, m, z2, sm, q0, y0, s]

end Mathri.Special.BesselIn.F64
