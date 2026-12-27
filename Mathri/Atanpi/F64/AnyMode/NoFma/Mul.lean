/-
The product of a double-double arc by `1/π` in every rounding mode without FMA (`ivMulN_spec`): the
high word of the arc and `1/π` are cut to half so that their product is exact, and the rest goes to the
low word. Same bounds as `Mathri.Atanpi.F64.AnyMode.ivMul_spec`, so its endings apply.
-/
module

public import Mathri.Atanpi.F64.AnyMode.Mul
public import Mathri.F64.Hi26
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `1/π` cut to 26 bits, and the rest of `1/π`. -/
def wIvC1 : Nat := 0x3fd45f3068000000
def wIvC2 : Nat := 0x3e3727220a94fe14

/-- `(p, s)` close to `(h + l)/π`. -/
noncomputable def ivMulN (m : Mode) (h l : Binary64) : Binary64 × Binary64 :=
  let h1 := hi26 h
  (ExecFloat.Binary.mul h1 (ExecFloat.Binary.ofNatBits wIvC1) m,
    ExecFloat.Binary.add
      (ExecFloat.Binary.mul (ExecFloat.Binary.sub h h1 m) (ExecFloat.Binary.ofNatBits wIvH) m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul h1 (ExecFloat.Binary.ofNatBits wIvC2) m)
        (ExecFloat.Binary.mul l (ExecFloat.Binary.ofNatBits wIvH) m) m) m)

/-- `ivMulN`, on `[l, h, …]`. -/
def ivMulNIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "(h + l)/pi as p + s, without FMA: the upper half of h times 1/pi cut to 26 bits is \
      exact.") <|
    .let_ "h1" (hi26IR (v# 1))
  (.tcons (.mul64 (v# 0) (.f64 0x3fd45f3068000000)) (.tcons
    (.add64 (.mul64 (.sub64 (v# 2) (v# 0)) (.f64 0x3fd45f306dc9c883))
      (.add64 (.mul64 (v# 0) (.f64 0x3e3727220a94fe14))
        (.mul64 (v# 1) (.f64 0x3fd45f306dc9c883))))
    .tnil))

theorem ivMulNIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (h l : Binary64)
    (ρ : Env Γ) :
    ivMulNIR.evalM m pool (.cons l (.cons h ρ)) = ((ivMulN m h l).1, (ivMulN m h l).2, ()) := by
  have e : (hi26IR (v# 1) : Exp (.f64 :: .f64 :: Γ) .f64).evalM m pool (.cons l (.cons h ρ)) = hi26 h := by
    simp only [hi26IR, Exp.evalM, Env.get]
    rfl
  simp only [ivMulNIR, Exp.evalM, Env.get, ivMulN, e]
  rfl

/-- `hi26` commutes with negation. -/
private theorem iv_hi26_neg (x : Binary64) : hi26 (-x) = -hi26 x := by
  have bit : ∀ y : Binary64, ExecFloat.Binary.toNatBits (-y) =
      ExecFloat.Binary.toNatBits y ^^^ 2 ^ 63 := fun y => by
    rw [← sp64_xor_neg y, toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.toNat_xor,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y)]
    rfl
  have word : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ^^^ 0x8000000000000000#64 := by
    rw [bit, BitVec.ofNat_xor]
    rfl
  have mask : ∀ w : BitVec 64, (w ^^^ 0x8000000000000000#64) &&& wHalf26 =
      (w &&& wHalf26) ^^^ 0x8000000000000000#64 := fun w => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_and,
      Nat.and_xor_distrib_right,
      show (0x8000000000000000#64).toNat &&& wHalf26.toNat = (0x8000000000000000#64).toNat by decide]
  unfold hi26
  rw [word, mask]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wHalf26 = w
  have t : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = w.toNat :=
    toNatBits_ofNatBits_lt _ w.isLt
  rw [← sp64_xor_neg, t, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The upper half of a finite `x` not too small: close to `x`, and its product with a 26-bit
constant on the grid. -/
private theorem iv_hi26 {x : Binary64} (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val x|) :
    Fin64 (hi26 x) ∧ |val x - val (hi26 x)| ≤ |val x| / 2 ^ 25 ∧ |val (hi26 x)| ≤ |val x| ∧
      OnGrid (val (hi26 x) * (42722829 / 2 ^ 27)) := by
  have pos : ∀ y : Binary64, Fin64 y → (2 : ℝ) ^ (-1000 : ℤ) ≤ val y →
      Fin64 (hi26 y) ∧ |val y - val (hi26 y)| ≤ val y / 2 ^ 25 ∧ |val (hi26 y)| ≤ val y ∧
        OnGrid (val (hi26 y) * (42722829 / 2 ^ 27)) := by
    intro y fy y0
    obtain ⟨M, E, vy, M0, M1, E0, E1, f, v⟩ := hi26_spec fy y0
    have E2 : -1053 ≤ E := by
      by_contra c
      have : val y < 2 ^ (-1000 : ℤ) := by
        rw [vy]
        have a : (M : ℝ) < 2 ^ (53 : ℤ) := by
          rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℕ) : ℝ) by norm_num]; exact_mod_cast M1
        have b : (2 : ℝ) ^ E ≤ 2 ^ (-1054 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
        refine (mul_lt_mul_of_pos_right a (two_zpow_pos E)).trans_le ?_
        refine (mul_le_mul_of_nonneg_left b (two_zpow_pos 53).le).trans ?_
        rw [← zpow_add₀ two_ne_zero]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact absurd this (not_lt.2 y0)
    have split : (M : ℝ) = ((M / 2 ^ 27 : ℕ) : ℝ) * 2 ^ 27 + ((M % 2 ^ 27 : ℕ) : ℝ) := by
      have := Nat.div_add_mod M (2 ^ 27)
      rw [mul_comm] at this
      exact_mod_cast this.symm
    have r : ((M % 2 ^ 27 : ℕ) : ℝ) ≤ 2 ^ 27 := by
      exact_mod_cast (Nat.mod_lt M (by norm_num : 0 < 2 ^ 27)).le
    have Mr : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast M0
    have d : val y - val (hi26 y) = ((M % 2 ^ 27 : ℕ) : ℝ) * 2 ^ E := by
      rw [vy, v, zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (27 : ℤ) = 2 ^ 27 by norm_cast, split]
      push_cast [Nat.cast_add]
      ring_nf
    have v0 : 0 ≤ val (hi26 y) := by
      rw [v]; exact mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le
    have d0 : 0 ≤ val y - val (hi26 y) := by
      rw [d]; exact mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg d0, d, vy, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 25)]
      have p := two_zpow_pos E
      have : ((M % 2 ^ 27 : ℕ) : ℝ) * 2 ^ 25 ≤ (M : ℝ) := by
        have h := mul_le_mul_of_nonneg_right r (by positivity : (0 : ℝ) ≤ 2 ^ 25)
        exact h.trans (le_trans (by norm_num) Mr)
      have := mul_le_mul_of_nonneg_right this p.le
      linarith only [this]
    · rw [abs_of_nonneg v0]; linarith only [d0]
    · have q : (M / 2 ^ 27 : ℕ) < 2 ^ 26 := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
      have e : val (hi26 y) * (42722829 / 2 ^ 27) =
          (((M / 2 ^ 27) * 42722829 : ℕ) : ℝ) * 2 ^ E := by
        rw [v, zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (27 : ℤ) = 2 ^ 27 by norm_cast]
        push_cast
        ring
      rw [e]
      have lt : (M / 2 ^ 27) * 42722829 < 2 ^ 53 := by
        have := Nat.mul_lt_mul_of_lt_of_lt q (show 42722829 < 2 ^ 26 by norm_num)
        exact this.trans (by norm_num)
      exact_mod_cast onGrid_of_int (((M / 2 ^ 27) * 42722829 : ℕ) : ℤ) E (by rw [Nat.abs_cast]; exact_mod_cast lt) (by omega)
  have x0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos _).trans_le h0)
  rcases lt_or_gt_of_ne x0 with n | p
  · rw [abs_of_neg n] at h0 ⊢
    obtain ⟨a, b, c, d⟩ := pos (-x) (neg_fin fx) (by rwa [val_neg fx])
    rw [iv_hi26_neg] at a b c d
    have f : Fin64 (hi26 x) := by
      unfold Fin64 at a ⊢; rwa [ExecFloat.Binary.isFinite_neg] at a
    rw [val_neg fx, val_neg f] at b
    rw [val_neg fx, val_neg f, abs_neg] at c
    rw [val_neg f, neg_mul] at d
    refine ⟨f, ?_, c, by have := onGrid_neg d; rwa [neg_neg] at this⟩
    rw [abs_sub_comm]
    rwa [show -val x - -val (hi26 x) = val (hi26 x) - val x by ring] at b
  · rw [abs_of_pos p] at h0 ⊢
    exact pos x fx h0

private theorem iv_constN : Fin64 (ExecFloat.Binary.ofNatBits wIvC1) ∧
    val (ExecFloat.Binary.ofNatBits wIvC1 : Binary64) = 42722829 / 2 ^ 27 ∧
    Fin64 (ExecFloat.Binary.ofNatBits wIvC2) ∧
    val (ExecFloat.Binary.ofNatBits wIvC2 : Binary64) = 1629237906063237 / 2 ^ 78 ∧
    Fin64 (ExecFloat.Binary.ofNatBits wIvH) ∧
    val (ExecFloat.Binary.ofNatBits wIvH : Binary64) = 5734161139222659 / 2 ^ 54 := by
  have a := of_decodes (w := wIvC1) (q := 42722829 / 2 ^ 27) (by decide +kernel)
  have b := of_decodes (w := wIvC2) (q := 1629237906063237 / 2 ^ 78) (by decide +kernel)
  have c := of_decodes (w := wIvH) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  exact ⟨a.1, by rw [a.2]; push_cast; ring, b.1, by rw [b.2]; push_cast; ring,
    c.1, by rw [c.2]; push_cast; ring⟩

/-- The two words are `1/π` within `2^-77`, and the high word of `1/π` within `2^-54`. -/
private theorem iv_closeN :
    |42722829 / 2 ^ 27 + 1629237906063237 / 2 ^ 78 - 1 / π| ≤ 1 / 2 ^ 77 ∧
      |5734161139222659 / 2 ^ 54 - 1 / π| ≤ 1 / 2 ^ 54 := by
  have h1 : (Mathri.Real.piLo270 : ℝ) < π := Mathri.Real.piLo270_lt
  have h2 := Mathri.Real.lt_piHi270
  have hp : 0 < π := pi_pos
  unfold Mathri.Real.piLo270 at h1
  unfold Mathri.Real.piHi270 at h2
  push_cast at h1 h2
  have key : ∀ c b : ℝ, -b * π ≤ c * π - 1 → c * π - 1 ≤ b * π → |c - 1 / π| ≤ b := by
    intro c b l r
    have e : c - 1 / π = (c * π - 1) / π := by field_simp
    rw [e, abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
    exact ⟨l, r⟩
  constructor
  · refine key _ _ ?_ ?_ <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]
  · refine key _ _ ?_ ?_ <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

private theorem iv_piN : 318 / 1000 ≤ 1 / π ∧ 1 / π ≤ 319 / 1000 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have hp : 0 < π := pi_pos
  constructor
  · rw [le_div_iff₀ hp]; linarith only [h2]
  · rw [div_le_iff₀ hp]; linarith only [h1]

/-- **The product by `1/π` without FMA** in any mode. -/
theorem ivMulN_spec (m : Mode) {h l : Binary64} {R : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (e : |val h + val l - R| ≤ 11 / 2 ^ 66 * |R|) (el : |val l| ≤ |R| / 2 ^ 14)
    (lo : 1 / 2 ^ 892 ≤ |R|) (hi : |R| ≤ 4) :
    Fin64 (ivMulN m h l).1 ∧ Fin64 (ivMulN m h l).2 ∧
      |val (ivMulN m h l).1 + val (ivMulN m h l).2 - R / π| ≤ 122 / 2 ^ 69 * |R / π| ∧
      |val (ivMulN m h l).2| ≤ |R / π| / 2 ^ 12 ∧ 1 / 2 ^ 894 ≤ |R / π| ∧ |R / π| ≤ 2 := by
  obtain ⟨f1, v1, f2, v2, f3, v3⟩ := iv_constN
  obtain ⟨cl, cH⟩ := iv_closeN
  obtain ⟨q1, q2⟩ := iv_piN
  have R0 : 0 < |R| := lt_of_lt_of_le (by positivity) lo
  have big : (2 : ℝ) ^ 10 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 10 = 2 ^ (10 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have small : ∀ x : ℝ, x ≤ 8 → x ≤ 2 ^ (1023 : ℤ) := fun x h => h.trans (le_trans (by norm_num) big)
  have u53 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have eta : 2 * η ≤ |R| / 2 ^ 150 := by
    have h1 : 2 * η ≤ 1 / 2 ^ 892 / 2 ^ 150 := by unfold η; norm_num
    exact h1.trans (by gcongr)
  have hH : |val h| ≤ |R| * (1001 / 1000) := by
    have a := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [abs_neg, sub_neg_eq_add] at a
    have b := abs_sub_abs_le_abs_sub (val h + val l) R
    linarith only [a, b, e, el, R0]
  have hL : |R| / 2 ≤ |val h| := by
    have a := abs_sub_abs_le_abs_sub R (val h + val l)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val h) (val l)
    linarith only [a, b, e, el, R0]
  have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h| := by
    refine le_trans (le_trans ?_ (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2))) hL
    norm_num
  obtain ⟨fk, dk, bk, gk⟩ := iv_hi26 fh h1000
  unfold ivMulN
  dsimp only
  generalize hi26 h = k at fk dk bk gk ⊢
  generalize (ExecFloat.Binary.ofNatBits wIvC1 : Binary64) = C1 at f1 v1 ⊢
  generalize (ExecFloat.Binary.ofNatBits wIvC2 : Binary64) = C2 at f2 v2 ⊢
  generalize (ExecFloat.Binary.ofNatBits wIvH : Binary64) = C at f3 v3 ⊢
  have C0 : (0 : ℝ) ≤ val C := by rw [v3]; positivity
  have C1b : val C ≤ 319 / 1000 := by rw [v3]; norm_num
  have bk' : |val k| ≤ |R| * (1001 / 1000) := bk.trans hH
  have dk' : |val h - val k| ≤ |R| / 2 ^ 24 := by
    linarith only [dk, hH, R0]
  have aC1 : |val C1| ≤ 319 / 1000 := by
    rw [v1, abs_of_nonneg (by positivity)]; norm_num
  have aC2 : |val C2| ≤ 1 / 2 ^ 27 := by
    rw [v2, abs_of_nonneg (by positivity)]; norm_num
  have bkC : |val k * val C1| ≤ |R| * (32 / 100) := by
    rw [abs_mul]
    have := mul_le_mul bk' aC1 (abs_nonneg _) (by positivity)
    linarith only [this, R0]
  obtain ⟨fp, vp⟩ := mulM_exact m fk f1 (small _ (bkC.trans (by linarith only [hi])))
    (by rw [v1]; exact gk)
  generalize ExecFloat.Binary.mul k C1 m = p at fp vp ⊢
  have bd : |val h - val k| ≤ 8 := dk'.trans (by
    have : |R| / 2 ^ 24 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith only [hi]
    linarith only [this])
  obtain ⟨fd, vd⟩ := subM_spec m fh fk (small _ bd)
  have ed := roundAtM_err m (val h - val k)
  rw [← vd, u53] at ed
  generalize ExecFloat.Binary.sub h k m = d at fd ed ⊢
  have ed' : |val d - (val h - val k)| ≤ |R| / 2 ^ 75 := by
    linarith only [ed, dk', eta, R0]
  have bdv : |val d| ≤ |R| / 2 ^ 24 * (1001 / 1000) := by
    have := abs_sub_abs_le_abs_sub (val d) (val h - val k)
    linarith only [this, ed', dk', R0]
  have mulb : ∀ (a b : Binary64), Fin64 a → Fin64 b → ∀ B : ℝ, |val a * val b| ≤ B → B ≤ 8 →
      Fin64 (ExecFloat.Binary.mul a b m) ∧
        |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ B / 2 ^ 52 + |R| / 2 ^ 150 := by
    intro a b fa fb B hB hB8
    obtain ⟨f, e⟩ := mulM_err m fa fb (small _ (hB.trans hB8))
    rw [u53] at e
    exact ⟨f, by linarith only [e, eta, hB]⟩
  have le8 : ∀ n : ℕ, 2 ≤ 2 ^ n → |R| / 2 ^ n ≤ 2 := by
    intro n hn
    have : (2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]; linarith only [hi, this]
  have b1 : |val d * val C| ≤ |R| / 2 ^ 24 * (32 / 100) := by
    rw [abs_mul, abs_of_nonneg C0]
    have := mul_le_mul bdv C1b C0 (by positivity)
    linarith only [this, R0]
  have b2 : |val k * val C2| ≤ |R| / 2 ^ 27 * (1001 / 1000) := by
    rw [abs_mul]
    have := mul_le_mul bk' aC2 (abs_nonneg _) (by positivity)
    linarith only [this]
  have b3 : |val l * val C| ≤ |R| / 2 ^ 14 * (319 / 1000) := by
    rw [abs_mul, abs_of_nonneg C0]
    exact mul_le_mul el C1b C0 (by positivity)
  obtain ⟨ft1, e1⟩ := mulb d C fd f3 _ b1 (by linarith only [le8 24 (by norm_num), R0])
  obtain ⟨ft2, e2⟩ := mulb k C2 fk f2 _ b2 (by linarith only [le8 27 (by norm_num), R0])
  obtain ⟨ft3, e3⟩ := mulb l C fl f3 _ b3 (by linarith only [le8 14 (by norm_num), R0])
  generalize ExecFloat.Binary.mul d C m = t1 at ft1 e1 ⊢
  generalize ExecFloat.Binary.mul k C2 m = t2 at ft2 e2 ⊢
  generalize ExecFloat.Binary.mul l C m = t3 at ft3 e3 ⊢
  have bt1 : |val t1| ≤ |R| / 2 ^ 25 := by
    have := abs_sub_abs_le_abs_sub (val t1) (val d * val C)
    linarith only [this, e1, b1, R0]
  have bt2 : |val t2| ≤ |R| / 2 ^ 26 := by
    have := abs_sub_abs_le_abs_sub (val t2) (val k * val C2)
    linarith only [this, e2, b2, R0]
  have bt3 : |val t3| ≤ |R| / 2 ^ 14 * (320 / 1000) := by
    have := abs_sub_abs_le_abs_sub (val t3) (val l * val C)
    linarith only [this, e3, b3, R0]
  have s23 : |val t2 + val t3| ≤ |R| / 2 ^ 14 * (321 / 1000) :=
    (abs_add_le _ _).trans (by linarith only [bt2, bt3, R0])
  obtain ⟨f4, e4⟩ := addM_err m ft2 ft3 (small _ (s23.trans (by
    linarith only [le8 14 (by norm_num), R0])))
  rw [u53] at e4
  generalize ExecFloat.Binary.add t2 t3 m = t4 at f4 e4 ⊢
  have bt4 : |val t4| ≤ |R| / 2 ^ 14 * (322 / 1000) := by
    have := abs_sub_abs_le_abs_sub (val t4) (val t2 + val t3)
    linarith only [this, e4, s23, eta, R0]
  have s14 : |val t1 + val t4| ≤ |R| / 2 ^ 14 * (323 / 1000) :=
    (abs_add_le _ _).trans (by linarith only [bt1, bt4, R0])
  obtain ⟨fs, es⟩ := addM_err m ft1 f4 (small _ (s14.trans (by
    linarith only [le8 14 (by norm_num), R0])))
  rw [u53] at es
  generalize ExecFloat.Binary.add t1 t4 m = s at fs es ⊢
  have bs : |val s| ≤ |R| / 2 ^ 14 * (324 / 1000) := by
    have := abs_sub_abs_le_abs_sub (val s) (val t1 + val t4)
    linarith only [this, es, s14, eta, R0]
  -- the sum of the errors
  have eR : R / π = R * (1 / π) := by ring
  have aR : |R / π| = |R| * (1 / π) := by rw [eR, abs_mul, abs_of_pos (one_div_pos.2 pi_pos)]
  have lowR : |R| * (318 / 1000) ≤ |R / π| := by
    rw [aR]; exact mul_le_mul_of_nonneg_left q1 (abs_nonneg _)
  have upR : |R / π| ≤ |R| * (319 / 1000) := by
    rw [aR]; exact mul_le_mul_of_nonneg_left q2 (abs_nonneg _)
  have c1 : |val k * (val C1 + val C2 - 1 / π)| ≤ |R| / 2 ^ 76 := by
    rw [abs_mul]
    have c' : |val C1 + val C2 - 1 / π| ≤ 1 / 2 ^ 77 := by rw [v1, v2]; exact cl
    have := mul_le_mul bk' c' (abs_nonneg _) (by positivity)
    linarith only [this, R0]
  have c2 : |(val h + val l - R) * (1 / π)| ≤ 11 / 2 ^ 66 * |R / π| := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 pi_pos), aR, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right e (one_div_pos.2 pi_pos).le
  have cC : |val C - 1 / π| ≤ 1 / 2 ^ 54 := by rw [v3]; exact cH
  have c3 : |val l * (val C - 1 / π)| ≤ |R| / 2 ^ 68 := by
    rw [abs_mul]
    have := mul_le_mul el cC (abs_nonneg _) (by positivity)
    linarith only [this, R0]
  have c4 : |(val h - val k) * (val C - 1 / π)| ≤ |R| / 2 ^ 78 := by
    rw [abs_mul]
    have := mul_le_mul dk' cC (abs_nonneg _) (by positivity)
    linarith only [this]
  have c5 : |(val d - (val h - val k)) * val C| ≤ |R| / 2 ^ 76 := by
    rw [abs_mul, abs_of_nonneg C0]
    have := mul_le_mul ed' C1b C0 (by positivity)
    linarith only [this, R0]
  have dec : val p + val s - R / π =
      (val s - (val t1 + val t4)) + (val t4 - (val t2 + val t3)) + (val t1 - val d * val C) +
      (val t2 - val k * val C2) + (val t3 - val l * val C) + (val d - (val h - val k)) * val C +
      val k * (val C1 + val C2 - 1 / π) + (val h - val k) * (val C - 1 / π) +
      val l * (val C - 1 / π) + (val h + val l - R) * (1 / π) := by
    rw [vp, eR]; ring
  have r1 : |val s - (val t1 + val t4)| ≤ |R| * (33 / 100) / 2 ^ 66 := by linarith only [es, s14, eta, R0]
  have r2 : |val t4 - (val t2 + val t3)| ≤ |R| * (33 / 100) / 2 ^ 66 := by linarith only [e4, s23, eta, R0]
  have r3 : |val t1 - val d * val C| ≤ |R| / 2 ^ 75 := by linarith only [e1, R0]
  have r4 : |val t2 - val k * val C2| ≤ |R| / 2 ^ 75 := by linarith only [e2, R0]
  have r5 : |val t3 - val l * val C| ≤ |R| * (33 / 100) / 2 ^ 66 := by linarith only [e3, R0]
  refine ⟨fp, fs, ?_, ?_, ?_, ?_⟩
  · have t1' := abs_le.1 r1
    have t2' := abs_le.1 r2
    have t3' := abs_le.1 r3
    have t4' := abs_le.1 r4
    have t5' := abs_le.1 r5
    have u1 := abs_le.1 c1
    have u2 := abs_le.1 c2
    have u3 := abs_le.1 c3
    have u4 := abs_le.1 c4
    have u5 := abs_le.1 c5
    rw [abs_le, dec]
    constructor <;> linarith only [t1'.1, t1'.2, t2'.1, t2'.2, t3'.1, t3'.2, t4'.1, t4'.2, t5'.1,
      t5'.2, u1.1, u1.2, u2.1, u2.2, u3.1, u3.2, u4.1, u4.2, u5.1, u5.2, lowR, R0]
  · linarith only [bs, lowR, R0]
  · have t : (1 : ℝ) / 2 ^ 894 = 1 / 2 ^ 892 / 4 := by norm_num
    linarith only [lowR, lo, t, R0]
  · linarith only [upR, hi]

end Mathri.Atanpi.F64.AnyMode
