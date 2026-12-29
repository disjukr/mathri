/-
The binary64 `dilog` for `|x| ≤ 1/16`: `x + x·r`, `r = x·B(x)`, `B(x) = (Li₂(x) - x)/x²` (`small_spec`).
-/
module

public import Mathri.Special.Dilog.F64.Fn
public import Mathri.F64.EFT
import Mathri.Special.F64.SLRun
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Dilog.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats Finset

set_option exponentiation.threshold 2000

/-- The coefficients of `(Li₂(t) - t)/t²`. -/
def bC (k : ℕ) : ℚ := 1 / ((k : ℚ) + 2) ^ 2

/-- `Li₂(t) = t + t²·Σ bC k·t^k`. -/
theorem dilog_bC {t : ℝ} (n : ℕ) {r : ℝ} (ht : |t| ≤ r) (hr : r < 1) :
    |dilog t - (t + t ^ 2 * ∑ j ∈ range n, (bC j : ℝ) * t ^ j)| ≤ r ^ (n + 1) / (1 - r) * |t| := by
  have h := dilog_series (n + 1) ht hr
  have e : psum (n + 1) t = t + t ^ 2 * ∑ j ∈ range n, (bC j : ℝ) * t ^ j := by
    unfold psum bC
    rw [sum_range_succ', mul_sum, add_comm]
    congr 1
    · norm_num
    · refine sum_congr rfl fun j _ => ?_
      push_cast; ring
  rwa [e] at h

private theorem ideal (x : Binary64) (X : ℝ) : (SL.irun smallOps [x] [X]).getD 0 0 = X * evw smallW X := by
  simp only [smallOps, smallW, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, evw]
  ring

private theorem idealN (x : Binary64) (X : ℝ) : (SL.irun smallOpsN [x] [X]).getD 0 0 = X * evw smallW X := by
  simp only [smallOpsN, smallW, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, evw]
  ring

/-- `|x| ≤ (1 + 2^-20)/16`. -/
def smAV : SL.AV := ⟨2 ^ 252 + 2 ^ 232, 0, 0, 0, 1074⟩

private theorem ok_run : outOK smallOps [smAV] 0 (11 * 2 ^ 196) = true ∧ outOK smallOpsN [smAV] 0 (11 * 2 ^ 196) = true := by decide +kernel

private theorem ok_poly : polyNear 100 bC 20 smallW 24 (2 ^ 20 + 1) (5 * 2 ^ 47) = true := by decide +kernel

/-- `r`. -/
private theorem r_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1 / 16 + 1 / 2 ^ 24) :
    Fin64 ((SL.run (if b then smallOps else smallOpsN) [x]).getD 0 (SL.word 0)) ∧
      |val ((SL.run (if b then smallOps else smallOpsN) [x]).getD 0 (SL.word 0)) - val x * evw smallW (val x)| ≤ 11 / 2 ^ 60 := by
  have g : SL.Goods 1 [smAV] [x] [val x] := by
    refine ⟨good_of fx ?_ ?_ ?_ (fun h => absurd h (lt_irrefl _)), trivial⟩
    · have := mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      push_cast; norm_num at this ⊢; linarith only [this]
    · rw [Nat.cast_zero]; positivity
    · rw [sub_self, abs_zero, zero_mul, Nat.cast_zero]
  cases b
  · obtain ⟨f, -, e, -⟩ := out_spec ok_run.2 g
    rw [idealN] at e
    exact ⟨f, e.trans (by norm_num)⟩
  · obtain ⟨f, -, e, -⟩ := out_spec ok_run.1 g
    rw [ideal] at e
    exact ⟨f, e.trans (by norm_num)⟩

/-- **`Li₂` near `0`.** -/
theorem small_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : |val x| ≤ 1 / 16 + 1 / 2 ^ 24) :
    Fin64 (smF b x) ∧ |val (smF b x) - dilog (val x)| ≤ ulp (dilog (val x)) := by
  obtain ⟨fr, er⟩ := r_spec b fx hx
  have hp := polyNear_spec ok_poly (t := val x) (by push_cast; norm_num at hx ⊢; linarith only [hx])
  have hd := dilog_bC 20 (t := val x) (r := 1 / 8) (by norm_num at hx ⊢; linarith only [hx]) (by norm_num)
  have h1 := dilog_bC 1 (t := val x) (r := 1 / 15) (by norm_num at hx ⊢; linarith only [hx]) (by norm_num)
  rw [sum_range_one, pow_zero, mul_one] at h1
  have x0 := abs_nonneg (val x)
  have hu := ulp_ge (dilog (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have h2 : |dilog (val x) - val x| ≤ 21 / 1000 * |val x| := by
    have q : |val x ^ 2 * (bC 0 : ℝ)| ≤ |val x| * ((1 / 16 + 1 / 2 ^ 24) * (1 / 4)) := by
      rw [sq, mul_assoc, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul hx (le_of_eq ?_) (abs_nonneg _) (by norm_num)) x0
      unfold bC; norm_num
    have := abs_add_le (dilog (val x) - (val x + val x ^ 2 * (bC 0 : ℝ))) (val x ^ 2 * (bC 0 : ℝ))
    rw [show dilog (val x) - (val x + val x ^ 2 * (bC 0 : ℝ)) + val x ^ 2 * (bC 0 : ℝ) = dilog (val x) - val x by ring] at this
    generalize val x ^ 2 * (bC 0 : ℝ) = Q at h1 q this
    norm_num at h1 q ⊢; linarith only [this, h1, q, x0]
  have hV : 979 / 1000 * |val x| ≤ |dilog (val x)| := by
    have := abs_sub_abs_le_abs_sub (val x) (dilog (val x))
    rw [abs_sub_comm] at this; linarith only [this, h2]
  set r := val ((SL.run (if b then smallOps else smallOpsN) [x]).getD 0 (SL.word 0)) with hr
  set B := ∑ j ∈ range 20, (bC j : ℝ) * val x ^ j
  set W := evw smallW (val x)
  set X := val x
  -- against the polynomial
  have e1 : |X * r + X - dilog X| ≤ 2 / 5 / 2 ^ 53 * |X| := by
    have a1 : |X * (r - X * W)| ≤ |X| * (11 / 2 ^ 60) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left er x0
    have a2 : |X ^ 2 * (W - B)| ≤ |X| * ((1 / 16 + 1 / 2 ^ 24) * (5 / 2 ^ 53)) := by
      rw [show X ^ 2 * (W - B) = X * (X * (W - B)) by ring, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul hx (hp.trans (le_of_eq ?_)) (abs_nonneg _) (by norm_num)) x0
      norm_num
    rw [show X * r + X - dilog X = X * (r - X * W) + X ^ 2 * (W - B) - (dilog X - (X + X ^ 2 * B)) by ring]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    norm_num at a1 a2 hd ⊢; linarith only [a1, a2, hd, x0]
  have hr1 : |X * r| ≤ 22 / 1000 * |X| := by
    have t := abs_add_le (X * r + X - dilog X) (dilog X - X)
    rw [show X * r + X - dilog X + (dilog X - X) = X * r by ring] at t
    norm_num at t h2 e1 ⊢; linarith only [t, h2, e1, x0]
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have b1 : |X * r + X| ≤ 1 := by
    have := abs_add_le (X * r) X; norm_num at hx; linarith only [this, hr1, hx]
  cases b
  · obtain ⟨f1, v1⟩ := mul_ok fx fr (hr1.trans (by norm_num at hx ⊢; linarith only [hx]))
    have e2 := rn_err (X * r)
    rw [← v1] at e2
    have e3 : |X + val (x * (SL.run smallOpsN [x]).getD 0 (SL.word 0)) - dilog X| ≤ 43 / 100 / 2 ^ 53 * |X| := by
      rw [show ∀ p : ℝ, X + p - dilog X = (p - X * r) + (X * r + X - dilog X) from fun p => by ring]
      refine (abs_add_le _ _).trans ((add_le_add e2 e1).trans ?_)
      norm_num at hr1 h0 ⊢; linarith only [hr1, h0]
    obtain ⟨f2, v2⟩ := add_ok fx f1 (by
      have t := abs_sub_abs_le_abs_sub (X + val (x * (SL.run smallOpsN [x]).getD 0 (SL.word 0))) (dilog X)
      have t2 := abs_sub_abs_le_abs_sub (dilog X) X
      norm_num at t t2 e3 h2 hx ⊢; linarith only [t, t2, e3, h2, hx])
    refine ⟨f2, ?_⟩
    show |val (x + x * (SL.run smallOpsN [x]).getD 0 (SL.word 0)) - _| ≤ _
    rw [show val (x + x * (SL.run smallOpsN [x]).getD 0 (SL.word 0)) = _ from v2]
    refine faithful (e3.trans ?_)
    norm_num at hu hV ⊢; linarith only [hu, hV, x0]
  · have f : Fin64 (ExecFloat.Binary.fma x ((SL.run smallOps [x]).getD 0 (SL.word 0)) x) := fma_fin fx fr fx (b1.trans big)
    refine ⟨f, ?_⟩
    show |val (ExecFloat.Binary.fma x ((SL.run smallOps [x]).getD 0 (SL.word 0)) x) - _| ≤ _
    rw [fma_val f]
    refine faithful (e1.trans ?_)
    norm_num at hu hV ⊢; linarith only [hu, hV, x0]

end Mathri.Special.Dilog.F64
