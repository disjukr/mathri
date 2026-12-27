/-
The product by `1/π` of the high and low parts of a kernel (`Mathri.Atan.F64.AnyMode.NoFma.Pn.HL`), in
every rounding mode without FMA (`Mathri.Atanpi.F64.AnyMode.ivMulN`), and the last faithful addition:
in the directed modes the result is within an ulp of `v/π` (`ivFix_spec`).
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Spec
public import Mathri.Atanpi.F64.AnyMode.NoFma.Mul
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma.Pn

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Atanpi.F64.AnyMode Mathri.Atan.F64.AnyMode.NoFma.Pn
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open _root_.Real

set_option exponentiation.threshold 2000

theorem hi26_eq (x : Binary64) : hi26 x = hi x 27 := by
  have e : ∀ w : BitVec 64, w &&& wHalf26 = (w >>> 27) <<< 27 := fun w => by
    unfold wHalf26
    ext i hi
    rw [BitVec.getElem_and, BitVec.getElem_shiftLeft]
    have m : ∀ j : Fin 64, (0xfffffffff8000000#64 : BitVec 64).getLsbD j.val = decide (27 ≤ j.val) := by
      decide
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, m ⟨i, hi⟩]
    by_cases h : i < 27
    · simp [h, Nat.not_le.2 h]
    · simp only [h, BitVec.getElem_ushiftRight, Nat.not_lt.1 h, decide_true, Bool.and_true]
      rw [show 27 + (i - 27) = i by omega, BitVec.getLsbD_eq_getElem hi]
      simp
  unfold hi26 hi hiWord
  rw [e]

/-- The two words of `1/π` in 26 bits and the rest, and the high word. -/
private theorem consts : Fin64 (ExecFloat.Binary.ofNatBits wIvC1) ∧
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

/-- How close the words are to `1/π`. -/
private theorem close :
    |42722829 / 2 ^ 27 + 1629237906063237 / 2 ^ 78 - 1 / π| ≤ 1 / 2 ^ 77 ∧
      |5734161139222659 / 2 ^ 54 - 1 / π| ≤ 1 / 2 ^ 55 ∧ 318 / 1000 ≤ 1 / π ∧ 1 / π ≤ 319 / 1000 := by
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
  have q1 := pi_gt_d4
  have q2 := pi_lt_d4
  refine ⟨key _ _ ?_ ?_, key _ _ ?_ ?_, ?_, ?_⟩
  · norm_num at h1 h2 ⊢; linarith only [h1, h2]
  · norm_num at h1 h2 ⊢; linarith only [h1, h2]
  · norm_num at h1 h2 ⊢; linarith only [h1, h2]
  · norm_num at h1 h2 ⊢; linarith only [h1, h2]
  · rw [le_div_iff₀ hp]; linarith only [q2]
  · rw [div_le_iff₀ hp]; linarith only [q1]

private theorem big10 : (2 : ℝ) ^ 10 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **The product by `1/π` and the last addition**: within an ulp of `v/π` in the directed modes. -/
theorem ivFix_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {v : ℝ} {h l : Binary64}
    (H : HL v h l) :
    Fin64 (fixDD m (ivMulN m h l).1 (ivMulN m h l).2) ∧
      |val (fixDD m (ivMulN m h l).1 (ivMulN m h l).2) - v / π| ≤ ulp (v / π) := by
  obtain ⟨f1, v1, f2, v2, f3, v3⟩ := consts
  obtain ⟨cl, cH, q1, q2⟩ := close
  have e := H.err
  have el := H.low
  have lo := H.v0
  have up := H.v1
  have R0 : 0 < |v| := lt_of_lt_of_le (by positivity) lo
  have small : ∀ x : ℝ, x ≤ 8 → x ≤ 2 ^ (1023 : ℤ) := fun x h => h.trans (le_trans (by norm_num) big10)
  have u53 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have eta : 2 * η ≤ |v| / 2 ^ 90 := by
    have h1 : 2 * η ≤ 1 / 2 ^ 900 / 2 ^ 90 := by
      have : (2 : ℝ) * η = 1 / 2 ^ 1074 := by unfold η; rw [pow_succ]; ring
      rw [this, div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact h1.trans (div_le_div_of_nonneg_right lo (by positivity))
  have hH : |val h| ≤ |v| * (103 / 100) := by
    have a := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [abs_neg, sub_neg_eq_add] at a
    have b := abs_sub_abs_le_abs_sub (val h + val l) v
    linarith only [a, b, e, el, R0]
  have hL : |v| / 2 ≤ |val h| := by
    have a := abs_sub_abs_le_abs_sub v (val h + val l)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val h) (val l)
    linarith only [a, b, e, el, R0]
  have n1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val h| := by
    refine le_trans (le_trans ?_ (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2))) hL
    have : (1 : ℝ) / 2 ^ 900 / 2 = 2 ^ (-901 : ℤ) := by
      rw [zpow_neg, show (901 : ℤ) = ((900 + 1 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ]; ring
    rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fk, ⟨M, E, hM, hM27, hE⟩, gk, dk0, bk⟩ :=
    hi_spec H.fh (.inr n1022) 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at dk0
  have p1 : Fin64 (ExecFloat.Binary.mul (hi h 27) (ExecFloat.Binary.ofNatBits wIvC1) m) ∧
      val (ExecFloat.Binary.mul (hi h 27) (ExecFloat.Binary.ofNatBits wIvC1) m) =
        val (hi h 27) * val (ExecFloat.Binary.ofNatBits wIvC1 : Binary64) := by
    refine mulM_exact m fk f1 (small _ ?_) ?_
    · rw [v1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 42722829 / 2 ^ 27)]
      have := mul_le_mul (bk.trans hH) (show (42722829 : ℝ) / 2 ^ 27 ≤ 1 by norm_num) (by positivity)
        (by positivity)
      linarith only [this, up]
    · have e : val (hi h 27) * val (ExecFloat.Binary.ofNatBits wIvC1 : Binary64) =
          ((M * 42722829 : ℤ) : ℝ) * 2 ^ (E - 27) := by
        rw [hM, v1, zpow_sub₀ two_ne_zero]; push_cast
        rw [show (2 : ℝ) ^ (27 : ℤ) = 2 ^ 27 by norm_cast]; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [abs_mul]
      have h27 : |M| < 2 ^ 26 := hM27
      exact (Int.mul_lt_mul_of_pos_right h27 (by norm_num)).trans (by norm_num)
  obtain ⟨fd, vd⟩ := subM_exact m H.fh fk (small _ (dk0.trans (by
    linarith only [hH, up, abs_nonneg (val h)]))) gk
  unfold ivMulN
  dsimp only
  rw [hi26_eq]
  generalize hi h 27 = k at fk dk0 bk p1 fd vd ⊢
  generalize (ExecFloat.Binary.ofNatBits wIvC1 : Binary64) = C1 at f1 v1 p1 ⊢
  generalize (ExecFloat.Binary.ofNatBits wIvC2 : Binary64) = C2 at f2 v2 ⊢
  generalize (ExecFloat.Binary.ofNatBits wIvH : Binary64) = C at f3 v3 ⊢
  obtain ⟨fp, vp⟩ := p1
  generalize ExecFloat.Binary.mul k C1 m = p at fp vp ⊢
  generalize ExecFloat.Binary.sub h k m = d at fd vd ⊢
  have C0 : (0 : ℝ) ≤ val C := by rw [v3]; positivity
  have C1b : val C ≤ 319 / 1000 := by rw [v3]; norm_num
  have bk' : |val k| ≤ |v| * (103 / 100) := bk.trans hH
  have dk : |val d| ≤ |v| / 2 ^ 24 := by
    rw [vd]; linarith only [dk0, hH, R0]
  have aC2 : |val C2| ≤ 1 / 2 ^ 27 := by
    rw [v2, abs_of_nonneg (by positivity)]; norm_num
  have mulb : ∀ (a b : Binary64), Fin64 a → Fin64 b → ∀ B : ℝ, |val a * val b| ≤ B → B ≤ 8 →
      Fin64 (ExecFloat.Binary.mul a b m) ∧
        |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ B / 2 ^ 52 + |v| / 2 ^ 90 := by
    intro a b fa fb B hB hB8
    obtain ⟨f, e⟩ := mulM_err m fa fb (small _ (hB.trans hB8))
    rw [u53] at e
    exact ⟨f, by linarith only [e, eta, hB]⟩
  have b1 : |val d * val C| ≤ |v| / 2 ^ 24 * (319 / 1000) := by
    rw [abs_mul, abs_of_nonneg C0]; exact mul_le_mul dk C1b C0 (by positivity)
  have b2 : |val k * val C2| ≤ |v| * (103 / 100) / 2 ^ 27 := by
    rw [abs_mul]
    have := mul_le_mul bk' aC2 (abs_nonneg _) (by positivity)
    linarith only [this]
  have b3 : |val l * val C| ≤ |v| / 48 * (319 / 1000) := by
    rw [abs_mul, abs_of_nonneg C0]; exact mul_le_mul el C1b C0 (by positivity)
  obtain ⟨ft1, e1⟩ := mulb d C fd f3 _ b1 (by linarith only [up, R0])
  obtain ⟨ft2, e2⟩ := mulb k C2 fk f2 _ b2 (by linarith only [up, R0])
  obtain ⟨ft3, e3⟩ := mulb l C H.fl f3 _ b3 (by linarith only [up, R0])
  generalize ExecFloat.Binary.mul d C m = t1 at ft1 e1 ⊢
  generalize ExecFloat.Binary.mul k C2 m = t2 at ft2 e2 ⊢
  generalize ExecFloat.Binary.mul l C m = t3 at ft3 e3 ⊢
  have bt1 : |val t1| ≤ |v| / 2 ^ 25 := by
    have := abs_sub_abs_le_abs_sub (val t1) (val d * val C)
    linarith only [this, e1, b1, R0]
  have bt2 : |val t2| ≤ |v| / 2 ^ 26 := by
    have := abs_sub_abs_le_abs_sub (val t2) (val k * val C2)
    linarith only [this, e2, b2, R0]
  have bt3 : |val t3| ≤ |v| * (665 / 100000) := by
    have := abs_sub_abs_le_abs_sub (val t3) (val l * val C)
    linarith only [this, e3, b3, R0]
  have s23 : |val t2 + val t3| ≤ |v| * (666 / 100000) :=
    (abs_add_le _ _).trans (by linarith only [bt2, bt3, R0])
  obtain ⟨f4, e4⟩ := addM_err m ft2 ft3 (small _ (s23.trans (by linarith only [up, R0])))
  rw [u53] at e4
  generalize ExecFloat.Binary.add t2 t3 m = t4 at f4 e4 ⊢
  have bt4 : |val t4| ≤ |v| * (667 / 100000) := by
    have := abs_sub_abs_le_abs_sub (val t4) (val t2 + val t3)
    linarith only [this, e4, s23, eta, R0]
  have s14 : |val t1 + val t4| ≤ |v| * (668 / 100000) :=
    (abs_add_le _ _).trans (by linarith only [bt1, bt4, R0])
  obtain ⟨fs, es⟩ := addM_err m ft1 f4 (small _ (s14.trans (by linarith only [up, R0])))
  rw [u53] at es
  generalize ExecFloat.Binary.add t1 t4 m = s at fs es ⊢
  have bs : |val s| ≤ |v| * (670 / 100000) := by
    have := abs_sub_abs_le_abs_sub (val s) (val t1 + val t4)
    linarith only [this, es, s14, eta, R0]
  -- the sum of the errors
  have eR : v / π = v * (1 / π) := by ring
  have aR : |v / π| = |v| * (1 / π) := by rw [eR, abs_mul, abs_of_pos (one_div_pos.2 pi_pos)]
  have lowR : |v| * (318 / 1000) ≤ |v / π| := by
    rw [aR]; exact mul_le_mul_of_nonneg_left q1 (abs_nonneg _)
  have upR : |v / π| ≤ |v| * (319 / 1000) := by
    rw [aR]; exact mul_le_mul_of_nonneg_left q2 (abs_nonneg _)
  have c1 : |val k * (val C1 + val C2 - 1 / π)| ≤ |v| / 2 ^ 76 := by
    rw [abs_mul]
    have c' : |val C1 + val C2 - 1 / π| ≤ 1 / 2 ^ 77 := by rw [v1, v2]; exact cl
    have := mul_le_mul bk' c' (abs_nonneg _) (by positivity)
    linarith only [this, R0]
  have c2 : |(val h + val l - v) * (1 / π)| ≤ 2 / 3 / 2 ^ 54 * |v / π| := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 pi_pos), aR, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right e (one_div_pos.2 pi_pos).le
  have cC : |val C - 1 / π| ≤ 1 / 2 ^ 55 := by rw [v3]; exact cH
  have c3 : |val l * (val C - 1 / π)| ≤ |v| / 48 / 2 ^ 55 := by
    rw [abs_mul]
    have := mul_le_mul el cC (abs_nonneg _) (by positivity)
    linarith only [this]
  have c4 : |val d * (val C - 1 / π)| ≤ |v| / 2 ^ 79 := by
    rw [abs_mul]
    have := mul_le_mul dk cC (abs_nonneg _) (by positivity)
    linarith only [this]
  have dec : val p + val s - v / π =
      (val s - (val t1 + val t4)) + (val t4 - (val t2 + val t3)) + (val t1 - val d * val C) +
      (val t2 - val k * val C2) + (val t3 - val l * val C) +
      val k * (val C1 + val C2 - 1 / π) + val d * (val C - 1 / π) +
      val l * (val C - 1 / π) + (val h + val l - v) * (1 / π) := by
    rw [vp, eR, vd]; ring
  have r1 : |val s - (val t1 + val t4)| ≤ |v| * (669 / 100000) / 2 ^ 52 := by
    linarith only [es, s14, eta, R0]
  have r2 : |val t4 - (val t2 + val t3)| ≤ |v| * (667 / 100000) / 2 ^ 52 := by
    linarith only [e4, s23, eta, R0]
  have r3 : |val t1 - val d * val C| ≤ |v| / 2 ^ 75 := by linarith only [e1, R0]
  have r4 : |val t2 - val k * val C2| ≤ |v| / 2 ^ 75 := by linarith only [e2, R0]
  have r5 : |val t3 - val l * val C| ≤ |v| * (666 / 100000) / 2 ^ 52 := by linarith only [e3, R0]
  have err : |val p + val s - v / π| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |v / π| := by
    have t1' := abs_le.1 r1
    have t2' := abs_le.1 r2
    have t3' := abs_le.1 r3
    have t4' := abs_le.1 r4
    have t5' := abs_le.1 r5
    have u1 := abs_le.1 c1
    have u2 := abs_le.1 c2
    have u3 := abs_le.1 c3
    have u4 := abs_le.1 c4
    rw [abs_le, dec]
    constructor <;> linarith only [t1'.1, t1'.2, t2'.1, t2'.2, t3'.1, t3'.2, t4'.1, t4'.2, t5'.1,
      t5'.2, u1.1, u1.2, u2.1, u2.2, u3.1, u3.2, u4.1, u4.2, lowR, R0]
  have tiny : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 910 := by
    rw [show (1 : ℝ) / 2 ^ 910 = 2 ^ (-910 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have vlo : 1 / 2 ^ 910 ≤ |v / π| := by
    have : (1 : ℝ) / 2 ^ 910 = 1 / 2 ^ 900 / 2 ^ 10 := by rw [div_div, ← pow_add]
    linarith only [this, lo, lowR, R0]
  have plo : |v / π| / 2 ≤ |val p| := by
    have a := abs_sub_abs_le_abs_sub (v / π) (val p + val s)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val p) (val s)
    linarith only [a, b, err, bs, lowR, R0]
  have pup : |val p| ≤ 8 := by
    have a := abs_sub_abs_le_abs_sub (val p) (-val s)
    rw [abs_neg, sub_neg_eq_add] at a
    have b := abs_sub_abs_le_abs_sub (val p + val s) (v / π)
    linarith only [a, b, err, bs, upR, up, R0]
  have big : (8 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (3 : ℤ) ≤ 1000))
    norm_num
  refine fixDD_faithful hm fp fs ?_ (pup.trans big) ?_ (tiny.trans vlo) err
  · have t2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 911 := by
      rw [show (1 : ℝ) / 2 ^ 911 = 2 ^ (-911 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : (1 : ℝ) / 2 ^ 911 = 1 / 2 ^ 910 / 2 := by rw [div_div, ← pow_succ]
    refine le_trans ?_ plo
    linarith only [t2, this, vlo]
  · linarith only [bs, plo, lowR, R0]

end Mathri.Atanpi.F64.AnyMode.NoFma.Pn
