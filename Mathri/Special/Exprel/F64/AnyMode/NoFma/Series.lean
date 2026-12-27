/-
The series of `sqrt1pm1` near `0` and its rounding.
-/
module

public import Mathri.Special.Exprel.F64.AnyMode.NoFmaFn
public import Mathri.Special.Exprel.Promise
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Root
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.F64.UlpRel
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDD
import Mathri.F64.ModeFix
import Mathri.F64.ModeOut
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Ops
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.Exprel Mathri.Special.Logistic
  Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000


theorem ulp_low' (v : ℝ) : 1 / 2 ^ 53 * |v| ≤ ulp v := by
  have u := ulp_ge v
  rwa [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u

theorem tiny1000 {z : ℝ} (h : 1 / 2 ^ 1000 ≤ z) : (2 : ℝ) ^ (-1000 : ℤ) ≤ z := by
  rwa [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; norm_cast]

/-- Any rounding is within one ulp. -/
theorem abs_round_le_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  obtain ⟨c, hc, hu, hs, -⟩ := ulp_spec z
  rw [hu]
  have hg := two_zpow_pos c
  set g : ℝ := 2 ^ c with hgdef
  set n0 := ⌊z / g⌋
  have hf0 : (n0 : ℝ) ≤ z / g := Int.floor_le _
  have hf1 : z / g < n0 + 1 := Int.lt_floor_add_one _
  have hsg : |z / g| < 2 ^ 53 := by
    rw [abs_div, abs_of_pos hg, div_lt_iff₀ hg]
    rw [hgdef, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    convert hs using 2; push_cast; ring
  have hsg' := abs_lt.1 hsg
  have hb0 : |n0| ≤ 2 ^ 53 := by
    have a : (-2 ^ 53 : ℝ) < n0 + 1 := by linarith only [hf1, hsg'.1]
    have b : (n0 : ℝ) < 2 ^ 53 := by linarith only [hf0, hsg'.2]
    have a' : (-2 ^ 53 : ℤ) < n0 + 1 := by exact_mod_cast a
    have b' : n0 < (2 ^ 53 : ℤ) := by exact_mod_cast b
    rw [abs_le]; omega
  have hb1 : |n0 + 1| ≤ 2 ^ 53 := by
    have a : (-2 ^ 53 : ℝ) < n0 + 1 := by linarith only [hf1, hsg'.1]
    have b : (n0 : ℝ) < 2 ^ 53 := by linarith only [hf0, hsg'.2]
    have a' : (-2 ^ 53 : ℤ) < n0 + 1 := by exact_mod_cast a
    have b' : n0 < (2 ^ 53 : ℤ) := by exact_mod_cast b
    rw [abs_le]; omega
  have ha : (n0 : ℝ) * g ≤ z := by
    have := mul_le_mul_of_nonneg_right hf0 hg.le; rwa [div_mul_cancel₀ _ hg.ne'] at this
  have hb : z ≤ ((n0 + 1 : ℤ) : ℝ) * g := by
    have := mul_le_mul_of_nonneg_right hf1.le hg.le
    rw [div_mul_cancel₀ _ hg.ne'] at this; push_cast; exact this
  have B := roundAtM_between m (onGrid_of_int_le n0 c hb0 (by omega))
    (onGrid_of_int_le (n0 + 1) c hb1 (by omega)) ha hb
  rw [← hgdef] at B
  push_cast at B hb
  rw [add_mul, one_mul] at B hb
  rw [abs_le]
  exact ⟨by linarith only [B.1, hb], by linarith only [B.2, ha]⟩

theorem cW (w : ℕ) (q : ℚ) (h : decodes w q = true) : Fin64 (f64w w) ∧ val (f64w w) = q :=
  of_decodes h

theorem wa (c : ℕ) (E : ℤ) (h1 : c % 2 ^ 52 = 0) (h2 : ((c / 2 ^ 52 : ℕ) : ℤ) - 1023 = E) :
    wordAbs c = 2 ^ E := by
  unfold wordAbs
  rw [h1, add_zero, ← h2]
  generalize c / 2 ^ 52 = k
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num)]
  congr 1; push_cast; ring

/-- The test `ax < 2^E` on the words. -/
theorem lt_word {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c) (E : ℤ)
    (h1 : c % 2 ^ 52 = 0) (h2 : ((c / 2 ^ 52 : ℕ) : ℤ) - 1023 = E) :
    ((bits64 x &&& 0x7fffffffffffffff#64).toNat < c → |val x| < 2 ^ E) ∧
      (¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < c → 2 ^ E ≤ |val x|) := by
  have W := word_cmp hx hc
  rw [wa c E h1 h2] at W
  unfold bits64
  rw [word64_abs_toNat]
  refine ⟨W.1, fun h => ?_⟩
  rcases (not_lt.1 h).eq_or_lt with h | h
  · exact (W.2.1 h.symm).ge
  · exact (W.2.2 h).le

/-- `sqrt1pm1 x` is `x/(sqrt(1+x) + 1)`, between `x/3` and `x` in magnitude near `0`. -/
theorem v_bounds {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 18) :
    |x| / 3 ≤ |sqrt1pm1 x| ∧ |sqrt1pm1 x - x / 2| ≤ x * x / 4 := by
  have c : (1 : ℝ) / 2 ^ 18 ≤ 1 / 2 := by norm_num
  have h := abs_le.1 (hx.trans c)
  have p : 0 ≤ 1 + x := by linarith only [h.1]
  have ww := Real.mul_self_sqrt p
  have w0 := Real.sqrt_nonneg (1 + x)
  unfold sqrt1pm1
  generalize hw : √(1 + x) = w at ww w0 ⊢
  have w2 : w ≤ 2 := by
    refine (sq_le_sq₀ w0 (by norm_num)).1 ?_
    rw [sq w, ww]; linarith only [h.2]
  have vw : (w - 1) * (w + 1) = x := by
    rw [show (w - 1) * (w + 1) = w * w - 1 by ring, ww]; ring
  have vabs : |w - 1| * (w + 1) = |x| := by
    rw [← vw, abs_mul, abs_of_pos (by linarith only [w0] : 0 < w + 1)]
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (show w + 1 ≤ 3 by linarith only [w2]) (abs_nonneg (w - 1))
    linarith only [this, vabs]
  · have e : w - 1 - x / 2 = -((w - 1) * (w - 1) / 2) := by rw [← vw]; ring
    rw [e, abs_neg, abs_of_nonneg (by exact div_nonneg (mul_self_nonneg _) (by norm_num))]
    have h1 : |w - 1| * 1 ≤ |x| := vabs ▸ mul_le_mul_of_nonneg_left
      (by linarith only [w0]) (abs_nonneg _)
    rw [mul_one] at h1
    have h2 := mul_le_mul h1 h1 (abs_nonneg _) (abs_nonneg _)
    rw [abs_mul_abs_self, abs_mul_abs_self] at h2
    have h3 := mul_self_nonneg (w - 1)
    -- `v = x/(w+1)` with `w + 1 ≥ 3/2`
    have w3 : 1 / 2 ≤ w := by
      refine (sq_le_sq₀ (by norm_num) w0).1 ?_
      rw [sq w, ww]; linarith only [h.1]
    have h4 : |w - 1| * (3 / 2) ≤ |x| := vabs ▸ mul_le_mul_of_nonneg_left
      (by linarith only [w3]) (abs_nonneg _)
    have h5 := mul_le_mul h4 h4 (by positivity) (abs_nonneg _)
    have h6 : |w - 1| * (3 / 2) * (|w - 1| * (3 / 2)) = (w - 1) * (w - 1) * (9 / 4) := by
      rw [← abs_mul_abs_self (w - 1)]; ring
    rw [h6, abs_mul_abs_self] at h5
    linarith only [h5, h3]

/-- The series of `sqrt(1 + 2h) - 1` to `h^3`. -/
theorem series {h : ℝ} (hh : |h| ≤ 1 / 2 ^ 19) :
    |sqrt1pm1 (2 * h) - (h - h * h / 2 + h * h * h / 2)| ≤ h * h * (h * h) := by
  have c : (1 : ℝ) / 2 ^ 19 ≤ 1 / 8 := by norm_num
  have b := abs_le.1 (hh.trans c)
  have p : 0 ≤ 1 + 2 * h := by linarith only [b.1]
  have ww := Real.mul_self_sqrt p
  have w0 := Real.sqrt_nonneg (1 + 2 * h)
  unfold sqrt1pm1
  generalize hw : √(1 + 2 * h) = w at ww w0 ⊢
  have w1 : 1 / 2 ≤ w := by
    refine (sq_le_sq₀ (by norm_num) w0).1 ?_
    rw [sq w, ww]; linarith only [b.1]
  have h2 := mul_self_nonneg h
  have q1 : 0 ≤ h * h * h + h * h / 8 := by
    have := mul_nonneg h2 (show (0 : ℝ) ≤ h + 1 / 8 by linarith only [b.1])
    linarith only [this]
  have q2 : h * h * h - h * h / 8 ≤ 0 := by
    have := mul_nonneg h2 (show (0 : ℝ) ≤ 1 / 8 - h by linarith only [b.2])
    linarith only [this]
  have q3 : h * h ≤ 1 / 64 := by
    have := mul_le_mul (hh.trans c) (hh.trans c) (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at this
    exact this.trans (by norm_num)
  obtain ⟨P, hP⟩ : ∃ P, P = 1 + h - h * h / 2 + h * h * h / 2 := ⟨_, rfl⟩
  have P1 : 1 / 2 ≤ P := by linarith only [hP, b.1, q1, q3]
  have e : (w - P) * (w + P) = -(h * h * (h * h) * (5 / 4 - h / 2 + h * h / 4)) := by
    rw [show (w - P) * (w + P) = w * w - P * P by ring, ww, hP]; ring
  have k0 : 0 ≤ 5 / 4 - h / 2 + h * h / 4 := by linarith only [b.2, h2]
  have k1 : 5 / 4 - h / 2 + h * h / 4 ≤ w + P + 1 / 2 := by linarith only [b.1, q3, w1, P1]
  have k2 : 5 / 4 - h / 2 + h * h / 4 ≤ w + P := by
    have : 3 / 2 ≤ w + P := by
      have w2 : 7 / 8 ≤ w := by
        refine (sq_le_sq₀ (by norm_num) w0).1 ?_
        rw [sq w, ww]
        have := (abs_le.1 (hh.trans (show (1 : ℝ) / 2 ^ 19 ≤ 1 / 16 by norm_num))).1
        linarith only [this]
      linarith only [w2, hP, b.1, q1, q3]
    linarith only [this, b.1, q3]
  have h4 : 0 ≤ h * h * (h * h) := mul_nonneg h2 h2
  have main : |w - P| * (w + P) ≤ h * h * (h * h) * (w + P) := by
    have a : |w - P| * (w + P) = |(w - P) * (w + P)| := by
      rw [abs_mul, abs_of_pos (by linarith only [w1, P1] : 0 < w + P)]
    rw [a, e, abs_neg, abs_of_nonneg (mul_nonneg h4 k0)]
    exact mul_le_mul_of_nonneg_left k2 h4
  have := le_of_mul_le_mul_right main (by linarith only [w1, P1] : 0 < w + P)
  rwa [show w - 1 - (h - h * h / 2 + h * h * h / 2) = w - P by rw [hP]; ring]

/-- `x/2` rounded, in any mode: within `2^-1074`. -/
theorem half_round (m : Mode) {x : ℝ} (g : OnGrid x) :
    |Model.roundAt fmt (x * (1 / 2)) m - x * (1 / 2)| ≤ 2 ^ (-1074 : ℤ) := by
  have p := two_zpow_pos (-1074)
  obtain ⟨M, e, hx, hM, he⟩ := g
  by_cases c : -1073 ≤ e
  · have : OnGrid (x * (1 / 2)) := by
      refine ⟨M, e - 1, ?_, hM, by omega⟩
      rw [hx, zpow_sub_one₀ (by norm_num)]; ring
    rw [roundAtM_of_onGrid m this, sub_self, abs_zero]; exact p.le
  · have e74 : e = -1074 := by omega
    have z : x * (1 / 2) = (M : ℝ) / 2 * 2 ^ (-1074 : ℤ) := by rw [hx, e74]; ring
    have k : |M / 2| ≤ 2 ^ 53 ∧ |M / 2 + 1| ≤ 2 ^ 53 := by
      have := abs_lt.1 hM
      constructor <;> rw [abs_le] <;> omega
    have l : ((M / 2 : ℤ) : ℝ) ≤ M / 2 := by
      have : 2 * (M / 2) ≤ M := by omega
      have : (2 : ℝ) * ((M / 2 : ℤ) : ℝ) ≤ M := by exact_mod_cast this
      linarith only [this]
    have u : (M : ℝ) / 2 ≤ ((M / 2 + 1 : ℤ) : ℝ) := by
      have : M ≤ 2 * (M / 2 + 1) := by omega
      have : (M : ℝ) ≤ 2 * ((M / 2 + 1 : ℤ) : ℝ) := by exact_mod_cast this
      linarith only [this]
    have B := roundAtM_between m (z := x * (1 / 2))
      (onGrid_of_int_le (M / 2) (-1074) k.1 le_rfl) (onGrid_of_int_le (M / 2 + 1) (-1074) k.2 le_rfl)
      (z ▸ mul_le_mul_of_nonneg_right l p.le) (z ▸ mul_le_mul_of_nonneg_right u p.le)
    have l' := mul_le_mul_of_nonneg_right l p.le
    have u' := mul_le_mul_of_nonneg_right u p.le
    have e1 : ((M / 2 + 1 : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) =
        ((M / 2 : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) + 2 ^ (-1074 : ℤ) := by
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul]
    rw [e1] at B u'
    rw [abs_le, z]
    rw [z] at B
    exact ⟨by linarith only [B.1, u'], by linarith only [B.2, l']⟩

end Mathri.Special.Exprel.F64.AnyMode
