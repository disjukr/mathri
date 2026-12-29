/-
Sums and products of pairs of doubles, with FMA (`b`) or without, for the binary64 special functions:

* `mulE b x y p`: the error of the product `p = RN(x·y)` (`mulE_spec`);
* `pairSum`: `S1 + L1 + S2 + L2`, rounded once after an exact sum of the leading parts (`pairSum_spec`);
* `rn_mix`: a value within `2^-54·max(1, |v|)` of `v` rounds within `max(ulp v, 2^-53)` of it.
-/
module

public import Mathri.IR
public import Mathri.F64.TwoSum
public import Mathri.F64.TwoProd
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The error of a product. -/
def mulE (b : Bool) (x y p : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma x y (-p) else dkP x y p

/-- `mulE`. -/
def mulEIR {Γ : List Ty} (b : Bool) (x y p : Exp Γ .f64) : Exp Γ .f64 :=
  if b then .fma64 x y (.neg64 p) else dkPCall x y p

theorem mulEIR_eval {Γ : List Ty} (b : Bool) (x y p : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (mulEIR b x y p).evalP pool ρ = mulE b (x.evalP pool ρ) (y.evalP pool ρ) (p.evalP pool ρ) := by
  cases b
  · simp only [mulEIR, mulE, Bool.false_eq_true, ite_false, dkPCall_eval]
  · simp only [mulEIR, mulE, ite_true, Exp.evalP]

/-- **A product and its error**, of factors from `2^-100` to `2^100`. -/
theorem mulE_spec (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx0 : 1 / 2 ^ 100 ≤ |val x|)
    (hx1 : |val x| ≤ 2 ^ 100) (hy0 : 1 / 2 ^ 100 ≤ |val y|) (hy1 : |val y| ≤ 2 ^ 100) (hxy : |val x * val y| ≤ 2 ^ 64) :
    Fin64 (x * y) ∧ Fin64 (mulE b x y (x * y)) ∧ |val (x * y) - val x * val y| ≤ |val x * val y| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ |val x * val y| / 2 ^ 105 + 1 / 2 ^ 199 := by
  obtain ⟨fp, vp⟩ := mul_ok fx fy hxy
  have ep := rn_err (val x * val y)
  rw [← vp] at ep
  have h0 := abs_nonneg (val x * val y)
  cases b
  · have t1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 100 := by norm_num
    have t2 : (2 : ℝ) ^ 100 ≤ 2 ^ (500 : ℤ) := by norm_num
    have t3 : (2 : ℝ) ^ 64 ≤ 2 ^ (1000 : ℤ) := by norm_num
    obtain ⟨-, f, v⟩ := dkP_spec fx fy (t1.trans hx0) (hx1.trans t2) (t1.trans hy0) (hy1.trans t2) (hxy.trans t3)
    refine ⟨fp, f, ep, ?_⟩
    simp only [mulE, Bool.false_eq_true, ite_false]
    rw [v, sub_self, abs_zero]; positivity
  · simp only [mulE, ite_true]
    have e1 : val x * val y + val (-(x * y)) = -(val (x * y) - val x * val y) := by rw [val_neg fp]; ring
    have hb : |val x * val y + val (-(x * y))| ≤ |val x * val y| / 2 ^ 53 + 1 / 2 ^ 200 := by rwa [e1, abs_neg]
    have f : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin fp) (by
      have : (2 : ℝ) ^ 65 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [hb, hxy, this, h0])
    have e2 := rn_err (val x * val y + val (-(x * y)))
    rw [← fma_val f] at e2
    refine ⟨fp, f, ep, ?_⟩
    rw [show val x * val y - val (x * y) = val x * val y + val (-(x * y)) by rw [val_neg fp]; ring]
    linarith only [e2, hb, h0]

/-! ## The sum of two pairs -/

/-- `S1 + L1 + S2 + L2`. -/
def pairSum (S1 L1 S2 L2 : Binary64) : Binary64 :=
  (t2s S1 S2).1 + ((t2s S1 S2).2 + (L1 + L2))

/-- `pairSum` on variables. -/
def pairSumIR {Γ : List Ty} (S1 L1 S2 L2 : Var Γ .f64) : Exp Γ .f64 :=
  .note (.rem "The sum of the two pairs: S + E = s1 + s2 exactly (2Sum), the rest is small.") <|
  .let_ "S" (.add64 (.var S1) (.var S2)) <|
  .let_ "B" (.sub64 (v# 0) (.var S1.succ)) <|
  .let_ "E" (.add64 (.sub64 (.var S1.succ.succ) (.sub64 (v# 1) (v# 0))) (.sub64 (.var S2.succ.succ) (v# 0))) <|
  .add64 (v# 2) (.add64 (v# 0) (.add64 (.var L1.succ.succ.succ) (.var L2.succ.succ.succ)))

theorem pairSumIR_eval {Γ : List Ty} (S1 L1 S2 L2 : Var Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (pairSumIR S1 L1 S2 L2).evalP pool ρ = pairSum (ρ.get S1) (ρ.get L1) (ρ.get S2) (ρ.get L2) := by
  simp only [pairSumIR, pairSum, t2s, Exp.evalP, Env.get]

/-- **The sum of two pairs** is `RN` of a value within about `(|L1| + |L2|)/2^52 + |S1 + S2|/2^105` of the sum. -/
theorem pairSum_spec {S1 L1 S2 L2 : Binary64} (f1 : Fin64 S1) (g1 : Fin64 L1) (f2 : Fin64 S2) (g2 : Fin64 L2)
    (hS : |val S1| + |val S2| ≤ 2 ^ 64) (hL : |val L1| + |val L2| ≤ 2 ^ 64) :
    Fin64 (pairSum S1 L1 S2 L2) ∧ ∃ w, val (pairSum S1 L1 S2 L2) = Model.roundAt fmt w ∧
      |w - (val S1 + val L1 + val S2 + val L2)| ≤
        (|val L1| + |val L2|) / 2 ^ 52 * (1025 / 1024) + |val S1 + val S2| / 2 ^ 105 + 1 / 2 ^ 190 := by
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big' : (2 : ℝ) ^ 70 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have a1 := abs_nonneg (val S1); have a2 := abs_nonneg (val S2)
  have a3 := abs_nonneg (val L1); have a4 := abs_nonneg (val L2)
  obtain ⟨fS, fE, vS, vE⟩ := t2s_spec f1 f2 (by linarith only [hS, a2, big]) (by linarith only [hS, a1, big])
  have hs := abs_add_le (val S1) (val S2)
  have hl := abs_add_le (val L1) (val L2)
  have eS := rn_err (val S1 + val S2)
  rw [← vS] at eS
  unfold pairSum
  set S := (t2s S1 S2).1
  set E := (t2s S1 S2).2
  have hE : |val E| ≤ |val S1 + val S2| / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show val E = -(val S - (val S1 + val S2)) by linarith only [vE], abs_neg]; exact eS
  obtain ⟨fl, vl⟩ := add_ok g1 g2 (hl.trans hL)
  have el := rn_err (val L1 + val L2)
  rw [← vl] at el
  have hl2 := abs_le_of_sub el
  have hm := abs_add_le (val E) (val (L1 + L2))
  obtain ⟨fm, vm, -⟩ := op_add fE fl (le_trans (by linarith only [hm, hl2, hl, hE, hs, hS, hL]) big')
  have em := rn_err (val E + val (L1 + L2))
  rw [← vm] at em
  have hm2 := abs_le_of_sub em
  have hS2 := abs_le_of_sub eS
  have hf := abs_add_le (val S) (val (E + (L1 + L2)))
  obtain ⟨ff, vf, -⟩ := op_add fS fm (le_trans (by linarith only [hf, hm2, hm, hS2, hl2, hl, hE, hs, hS, hL]) big')
  refine ⟨ff, _, vf, ?_⟩
  rw [show val S + val (E + (L1 + L2)) - (val S1 + val L1 + val S2 + val L2) =
    (val (E + (L1 + L2)) - (val E + val (L1 + L2))) + (val (L1 + L2) - (val L1 + val L2)) by linarith only [vE]]
  refine (abs_add_le _ _).trans ?_
  linarith only [em, el, hm, hl2, hl, hE, abs_nonneg (val S1 + val S2), a3, a4]

/-! ## The last rounding -/

/-- Rounding below `1`, by the grid of `2^-53`. -/
private theorem rn_unit {w : ℝ} (h : |w| ≤ 3 / 4) : |Model.roundAt fmt w - w| ≤ 1 / 2 ^ 54 := by
  have hr := abs_sub_round (w * 2 ^ 53)
  have hn : |round (w * 2 ^ 53)| < 2 ^ 53 := by
    have h1 := abs_sub_abs_le_abs_sub ((round (w * 2 ^ 53) : ℤ) : ℝ) (w * 2 ^ 53)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 53)] at h1
    have : |((round (w * 2 ^ 53) : ℤ) : ℝ)| < 2 ^ 53 := by
      norm_num at hr h1 h ⊢; linarith only [h1, hr, h]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have hg := onGrid_of_int (round (w * 2 ^ 53)) (-53) hn (by norm_num)
  refine (round_nearest hg w).trans ?_
  rw [show ((round (w * 2 ^ 53) : ℤ) : ℝ) * 2 ^ (-53 : ℤ) - w = -(w * 2 ^ 53 - (round (w * 2 ^ 53) : ℤ)) * 2 ^ (-53 : ℤ) by
    norm_num; ring, abs_mul, abs_neg]
  norm_num at hr ⊢
  linarith only [hr]

/-- **The last rounding** of a value whose error is absolute near a zero. -/
theorem rn_mix {v w : ℝ} (h : |w - v| ≤ 1 / 2 ^ 54 * max 1 |v|) :
    |Model.roundAt fmt w - v| ≤ max (ulp v) (1 / 2 ^ 53) := by
  have hu := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rcases le_total 1 |v| with h1 | h1
  · rw [max_eq_right h1] at h
    exact (faithful (by linarith only [h, hu])).trans (le_max_left _ _)
  rw [max_eq_left h1] at h
  rcases le_or_gt (1 / 2) |v| with h2 | h2
  · have hu2 := ulp_ge_pow (v := v) (E := -1) (by norm_num; linarith only [h2])
    norm_num at hu2
    exact (faithful (by linarith only [h, hu2])).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hw := abs_le_of_sub h
    have e := rn_unit (w := w) (by linarith only [hw, h2])
    have : |Model.roundAt fmt w - v| ≤ |Model.roundAt fmt w - w| + |w - v| := by
      have := abs_add_le (Model.roundAt fmt w - w) (w - v); rwa [sub_add_sub_cancel] at this
    linarith only [this, e, h]

end Mathri.Special.F64
