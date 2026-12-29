/-
The binary64 `beta` and `lbeta` for arguments below `16` (docs/beta64.md), with FMA (`b`) or without: `log Γ(x)`, or
`log Γ(1 + x)` for `x < 1`, by the row of its argument (`g1F`, `g1F_spec`), and the sum of three (`smF`, `smF_spec`).
-/
module

public import Mathri.Special.Beta.F64.Cells
public import Mathri.Special.Beta.F64.Ops
public import Mathri.Special.F64.InvPair
import Mathri.Special.Trigamma.Real
import Mathri.F64.Split
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.Real.Log2
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.F64 Mathri.NoFma Mathri.IR Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Digamma (psi psi_eq psi_step reg_pos psi_mono psi_ser serR abs_psi_expand_le)
open Mathri.Special.Digamma.F64 (rowR dW dK)

set_option exponentiation.threshold 2000

/-! ## The real functions -/

/-- `log Γ` moves by its slope. -/
theorem lG_move {t h K : ℝ} (ht : 0 < t) (hh : 0 < t + h) (hK : ∀ x, min t (t + h) ≤ x → x ≤ max t (t + h) → |psi x| ≤ K) :
    |lG (t + h) - lG t| ≤ K * |h| := by
  have hd : ∀ y ∈ Set.uIcc t (t + h), HasDerivWithinAt lG (psi y) (Set.uIcc t (t + h)) y := fun y hy =>
    (hasDerivAt_lG (lt_of_lt_of_le (lt_min ht hh) hy.1)).hasDerivWithinAt
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun y hy => by rw [Real.norm_eq_abs]; exact hK y hy.1 hy.2)
    (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at m

private theorem serR_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 8) : |w * serR w| ≤ 1 / 90 := by
  have hw : |w| ≤ ((1 / 8 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have h := Mathri.Real.abs_pv_le hw [0, 1 / 12, -1 / 120, 1 / 252, -1 / 240, 1 / 132, -691 / 32760, 1 / 12, -3617 / 8160]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 90 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  push_cast at h2
  refine le_of_eq_of_le ?_ h2
  unfold serR; congr 1; ring

/-- `ψ` around `1`. -/
theorem psi_one {t : ℝ} (h0 : 63 / 64 ≤ t) (h1 : t ≤ 9 / 8) : |psi t| ≤ 2 / 3 := by
  have hL := Mathri.Real.log2_gt
  have hL' := Mathri.Real.log2_lt
  rw [abs_le]
  constructor
  · refine le_trans ?_ (psi_mono (by norm_num) h0)
    have s1 := psi_step (reg_pos (show (0 : ℝ) < 63 / 64 by norm_num))
    have s2 := psi_step (reg_pos (show (0 : ℝ) < 63 / 64 + 1 by norm_num))
    have s3 := psi_ser (a := 63 / 64 + 1 + 1) (by norm_num)
    have s4 := serR_le (w := 1 / (63 / 64 + 1 + 1) * (1 / (63 / 64 + 1 + 1))) (by norm_num) (by norm_num)
    generalize 1 / (63 / 64 + 1 + 1) * (1 / (63 / 64 + 1 + 1)) * serR (1 / (63 / 64 + 1 + 1) * (1 / (63 / 64 + 1 + 1) : ℝ)) = R at *
    have l1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 191 / 192 by norm_num)
    have l2 : Real.log (63 / 64 + 1 + 1) = Real.log 3 + Real.log (191 / 192) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have l3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    have l4 : 2 * Real.log 3 = 3 * Real.log 2 + Real.log (9 / 8) := by
      have e1 : 2 * Real.log 3 = Real.log (3 ^ 2) := by rw [Real.log_pow]; norm_num
      have e2 : 3 * Real.log 2 = Real.log (2 ^ 3) := by rw [Real.log_pow]; norm_num
      rw [e1, e2, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [l2] at s3
    norm_num at s1 s2 s3 l1 l3 s4 ⊢
    have := (abs_le.1 s3).1
    have := (abs_le.1 s4).2
    linarith only [s1, s2, ‹_ ≤ psi (191 / 64) - _›, ‹R ≤ _›, l1, l3, l4, hL]
  · refine (psi_mono (by linarith only [h0]) (h1.trans (show (9 / 8 : ℝ) ≤ 2 by norm_num))).trans ?_
    have s3 := psi_ser (a := 3) (by norm_num)
    have s2 := psi_step (reg_pos (show (0 : ℝ) < 2 by norm_num))
    have s4 := serR_le (w := 1 / 3 * (1 / 3)) (by norm_num) (by norm_num)
    generalize 1 / 3 * (1 / 3) * serR (1 / 3 * (1 / 3) : ℝ) = R at *
    have l3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    have l4 : 2 * Real.log 3 = 3 * Real.log 2 + Real.log (9 / 8) := by
      have e1 : 2 * Real.log 3 = Real.log (3 ^ 2) := by rw [Real.log_pow]; norm_num
      have e2 : 3 * Real.log 2 = Real.log (2 ^ 3) := by rw [Real.log_pow]; norm_num
      rw [e1, e2, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    norm_num at s2 s3 l3 s4
    have := (abs_le.1 s3).2
    have := (abs_le.1 s4).1
    linarith only [s2, ‹psi 3 - _ ≤ _›, ‹_ ≤ R›, l3, l4, hL']

theorem psi_mid {t : ℝ} (h0 : 63 / 64 ≤ t) (h1 : t ≤ 36) : |psi t| ≤ 4 := by
  have hL' := Mathri.Real.log2_lt
  rw [abs_le]
  constructor
  · have := (abs_le.1 (psi_one le_rfl (by norm_num))).1
    linarith only [this, psi_mono (by norm_num) h0]
  · refine (psi_mono (by linarith only [h0]) h1).trans ?_
    have s3 := psi_ser (a := 36) (by norm_num)
    have s4 := serR_le (w := 1 / 36 * (1 / 36)) (by norm_num) (by norm_num)
    generalize 1 / 36 * (1 / 36) * serR (1 / 36 * (1 / 36) : ℝ) = R at *
    have l3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    have l4 : Real.log 36 = 5 * Real.log 2 + Real.log (9 / 8) := by
      have e2 : 5 * Real.log 2 = Real.log (2 ^ 5) := by rw [Real.log_pow]; norm_num
      rw [e2, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    norm_num at s3 l3 s4
    have := (abs_le.1 s3).2
    have := (abs_le.1 s4).1
    linarith only [‹psi 36 - _ ≤ _›, ‹_ ≤ R›, l3, l4, hL']

private theorem hz2_le {t : ℝ} (ht : 63 / 64 ≤ t) : Mathri.Real.hz 2 t ≤ 2 := by
  have t0 : 0 < t := by linarith only [ht]
  refine (Mathri.Special.Trigamma.psi1_le t0).trans ?_
  unfold Mathri.Special.Trigamma.G
  have u0 : 0 < 1 / t := by positivity
  have u1 : 1 / t ≤ 64 / 63 := by rw [div_le_div_iff₀ t0 (by norm_num)]; linarith only [ht]
  rw [show 1 / (2 * t ^ 2) = (1 / t) ^ 2 / 2 by field_simp, show 1 / (6 * t ^ 3) = (1 / t) ^ 3 / 6 by field_simp,
    show 1 / (30 * t ^ 5) = (1 / t) ^ 5 / 30 by field_simp, show 1 / (42 * t ^ 7) = (1 / t) ^ 7 / 42 by field_simp]
  generalize 1 / t = u at *
  have h2 := pow_le_pow_left₀ u0.le u1 2
  have h3 := pow_le_pow_left₀ u0.le u1 3
  have h7 := pow_le_pow_left₀ u0.le u1 7
  have h5 : 0 ≤ u ^ 5 := by positivity
  norm_num at h2 h3 h7
  linarith only [h2, h3, h7, h5, u1]

/-- `ψ` moves little. -/
theorem psi_near {t h : ℝ} (ht : 63 / 64 ≤ t) (hh : |h| ≤ 1 / 4) : |psi (t + h) - psi t| ≤ 4 * |h| := by
  have k := abs_psi_expand_le (c := t) (h := h) (r := |h|) (by linarith only [ht]) le_rfl (by linarith only [ht, hh]) 0
  simp only [Finset.sum_range_zero, sub_zero, pow_zero, one_mul, zero_add] at k
  refine k.trans ?_
  rw [mul_comm 4]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hd : 1 / 2 ≤ 1 - |h| / t := by
    have : |h| / t ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith only [ht])]; linarith only [ht, hh]
    linarith only [this]
  rw [div_le_iff₀ (by linarith only [hd])]
  linarith only [hz2_le ht, hd]

theorem lG_mid {t : ℝ} (h0 : 1 ≤ t) (h1 : t ≤ 35) : |lG t| ≤ 136 := by
  have h := lG_move (t := 1) (h := t - 1) (K := 4) one_pos (by linarith only [h0]) (fun x hx hy =>
    psi_mid (by rw [min_eq_left (by linarith only [h0])] at hx; linarith only [hx])
      (by rw [max_eq_right (by linarith only [h0])] at hy; linarith only [hy, h1]))
  have e : lG 1 = 0 := by unfold lG; rw [Real.Gamma_one, Real.log_one]
  rw [add_sub_cancel, e, sub_zero, abs_of_nonneg (show 0 ≤ t - 1 by linarith only [h0])] at h
  linarith only [h, h1]

/-! ## A row -/

/-- `1 + x` or `x`. -/
def argY (o : Bool) (x : Binary64) : Binary64 := if o then d64 w1P + x else x

/-- What is subtracted from `x`. -/
def argC (T : List (BitVec 64)) (o : Bool) (y : Binary64) : Binary64 := if o then dW T y 13 else dW T y 12

/-- `log Γ(1 + x)` (`o`) or `log Γ(x)`. -/
def g1F (b : Bool) (T : List (BitVec 64)) (o : Bool) (x : Binary64) : Binary64 × Binary64 :=
  dK b T (argY o x) (x - argC T o (argY o x))

/-- The slope at the same place. -/
def g1D (b : Bool) (T : List (BitVec 64)) (o : Bool) (x : Binary64) : Binary64 :=
  ma b (dW T (argY o x) 2 + dW T (argY o x) 2) (x - argC T o (argY o x)) (dW T (argY o x) 0)

/-- The argument. -/
def argR (o : Bool) (x : ℝ) : ℝ := if o then 1 + x else x

theorem one_P : Fin64 (d64 w1P) ∧ val (d64 w1P) = 1 := by
  have := of_decodes (w := w1P) (q := 1) (by decide +kernel); push_cast at this; exact this

private theorem sub_mul_exact {x c : Binary64} {K : ℤ} (fx : Fin64 x) (fc : Fin64 c) (hK : -1000 ≤ K) (hK2 : K ≤ 0)
    (m1 : IsMul K (val x)) (m2 : IsMul K (val c)) (h : |val x - val c| < 2 ^ (K + 53)) :
    Fin64 (x - c) ∧ val (x - c) = val x - val c := by
  have h2 : (2 : ℝ) ^ (K + 53) ≤ 2 ^ (64 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨f, v⟩ := sub_ok fx fc (by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_cast]; linarith only [h, h2])
  refine ⟨f, ?_⟩
  obtain ⟨n, hn⟩ := m1.sub m2
  rw [v, roundAt_of_onGrid]
  rw [hn]
  refine onGrid_of_int n K ?_ (by omega)
  rw [hn, abs_mul, abs_of_pos (two_zpow_pos K), zpow_add₀ (by norm_num), mul_comm] at h
  have h3 := lt_of_mul_lt_mul_left h (two_zpow_pos K).le
  rw [← Int.cast_abs] at h3
  exact_mod_cast h3

private theorem mul_of_le {x : Binary64} (fx : Fin64 x) {E K : ℤ} (hK : E - 52 = K) (h : (2 : ℝ) ^ E ≤ |val x|) : IsMul K (val x) := by
  subst hK; exact exists_int_of_le (onGrid_val fx) E h

/-- The place of the row: `z` is exact but for `x < 1/16`. -/
private theorem g1_z {T : List (BitVec 64)} {o : Bool} {x : Binary64} {c : ℝ} (fx : Fin64 x)
    (ho : if o then 1 / 2 ^ 70 ≤ val x ∧ val x < 2 else 1 ≤ val x ∧ val x < 32) (fy : Fin64 (argY o x))
    (ey : |val (argY o x) - argR o (val x)| ≤ 1 / 2 ^ 51) (fc : Fin64 (argC T o (argY o x)))
    (vc : val (argC T o (argY o x)) = if o then c - 1 else c) (mc : IsMul (-52) c) (c1 : 1 ≤ c)
    (hc : |val (argY o x) - c| ≤ c / 15) (hc2 : val (argY o x) < 2 → |val (argY o x) - c| ≤ 1 / 31) :
    Fin64 (x - argC T o (argY o x)) ∧ (∃ k : ℤ, val (x - argC T o (argY o x)) * 2 ^ 122 = k) ∧
      |c + val (x - argC T o (argY o x)) - argR o (val x)| ≤ (if o && decide (val x < 1 / 16) then 34 / 2 ^ 63 else 0) := by
  have ey' := abs_le.1 ey
  have hc' := abs_le.1 hc
  have grid : ∀ {z : ℝ} {K : ℤ}, -122 ≤ K → IsMul K z → ∃ k : ℤ, z * 2 ^ 122 = k := fun {z K} hK m => by
    obtain ⟨n, hn⟩ := m.mono hK
    exact ⟨n, by rw [hn, mul_assoc]; norm_num⟩
  cases o
  · simp only [Bool.false_eq_true, ite_false, argY, argR, argC, Bool.false_and] at *
    have ax : |val x| = val x := abs_of_pos (by linarith only [ho.1])
    have m1 : IsMul (-52) (val x) := mul_of_le fx (E := 0) (by norm_num) (by rw [ax]; norm_num; exact ho.1)
    have H : Fin64 (x - dW T x 12) ∧ val (x - dW T x 12) = val x - val (dW T x 12) := by
      rcases lt_or_ge (val x) 16 with h | h
      · refine sub_mul_exact fx fc (by norm_num) (by norm_num) m1 (by rw [vc]; exact mc) ?_
        rw [vc, abs_lt]; norm_num; constructor <;> linarith only [hc'.1, hc'.2, h, ho.1]
      · have m3 : IsMul (-49) (val x) := mul_of_le fx (E := 3) (by norm_num) (by rw [ax]; norm_num; linarith only [h])
        have m4 : IsMul (-49) (val (dW T x 12)) := mul_of_le fc (E := 3) (by norm_num) (by
          rw [vc, abs_of_pos (by linarith only [c1])]; norm_num; linarith only [h, hc'.2, c1])
        refine sub_mul_exact fx fc (by norm_num) (by norm_num) m3 m4 ?_
        rw [vc, abs_lt]; norm_num; constructor <;> linarith only [hc'.1, hc'.2, h, ho.2]
    obtain ⟨f, v⟩ := H
    refine ⟨f, grid (K := -52) (by norm_num) (by rw [v, vc]; exact m1.sub mc), ?_⟩
    rw [v, vc, show c + (val x - c) - val x = 0 by ring, abs_zero]
  · simp only [ite_true, argY, argR, argC, Bool.true_and, decide_eq_true_eq] at *
    have x0 : 0 < val x := lt_of_lt_of_le (by positivity) ho.1
    have mc1 : IsMul (-52) (c - 1) := mc.sub (IsMul.one (by norm_num))
    rcases lt_or_ge (val x) (1 / 16) with hx | hx
    · rw [ite_eq_left hx]
      have h2 := abs_le.1 (hc2 (by linarith only [ey'.2, hx]))
      have hz0 : |val x - (c - 1)| ≤ 1 / 31 + 1 / 2 ^ 51 := by
        rw [abs_le]; constructor <;> linarith only [h2.1, h2.2, ey'.1, ey'.2]
      obtain ⟨f, v⟩ := sub_ok fx fc (by rw [vc]; exact hz0.trans (by norm_num))
      rw [vc] at v
      have e := rn_err (val x - (c - 1))
      have m1 : IsMul (-122) (val x) := mul_of_le fx (E := -70) (by norm_num) (by
        rw [abs_of_pos x0]; exact le_trans (by norm_num) ho.1)
      have m2 : IsMul (-122) (c - 1) := mc1.mono (by norm_num)
      refine ⟨f, grid (K := -122) le_rfl (by rw [v]; exact round_isMul (by norm_num) (m1.sub m2)), ?_⟩
      rw [show c + val (x - dW T (d64 w1P + x) 13) - (1 + val x) = val (x - dW T (d64 w1P + x) 13) - (val x - (c - 1)) by ring, v]
      linarith only [e, hz0]
    · rw [ite_eq_right (not_lt.2 hx)]
      rcases lt_or_ge (val (d64 w1P + x)) 2 with hy | hy
      · have h2 := abs_le.1 (hc2 hy)
        have m1 : IsMul (-56) (val x) := mul_of_le fx (E := -4) (by norm_num) (by rw [abs_of_pos x0]; norm_num; exact hx)
        obtain ⟨f, v⟩ := sub_mul_exact fx fc (by norm_num) (by norm_num) m1 (by rw [vc]; exact mc1.mono (by norm_num)) (by
          rw [vc, abs_lt]; norm_num; constructor <;> linarith only [h2.1, h2.2, ey'.1, ey'.2])
        refine ⟨f, grid (K := -56) (by norm_num) (by rw [v, vc]; exact m1.sub (mc1.mono (by norm_num))), ?_⟩
        rw [v, vc, show c + (val x - (c - 1)) - (1 + val x) = 0 by ring, abs_zero]
      · have m1 : IsMul (-53) (val x) := mul_of_le fx (E := -1) (by norm_num) (by
          rw [abs_of_pos x0]; norm_num; linarith only [hy, ey'.2])
        obtain ⟨f, v⟩ := sub_mul_exact fx fc (by norm_num) (by norm_num) m1 (by rw [vc]; exact mc1.mono (by norm_num)) (by
          rw [vc, abs_lt]; norm_num; constructor <;> linarith only [hc'.1, hc'.2, ey'.1, ey'.2, ho.2])
        refine ⟨f, grid (K := -53) (by norm_num) (by rw [v, vc]; exact m1.sub (mc1.mono (by norm_num))), ?_⟩
        rw [v, vc, show c + (val x - (c - 1)) - (1 + val x) = 0 by ring, abs_zero]

private theorem g1_arg {o : Bool} {x : Binary64} (fx : Fin64 x)
    (ho : if o then 1 / 2 ^ 70 ≤ val x ∧ val x < 2 else 1 ≤ val x ∧ val x < 32) :
    Fin64 (argY o x) ∧ |val (argY o x) - argR o (val x)| ≤ 1 / 2 ^ 51 ∧ 1 ≤ val (argY o x) ∧ val (argY o x) < 32 ∧
      1 ≤ argR o (val x) ∧ argR o (val x) < 32 ∧ (val x < 16 → argR o (val x) < 16) := by
  obtain ⟨f1, v1⟩ := one_P
  cases o
  · simp only [Bool.false_eq_true, ite_false, argY, argR] at *
    exact ⟨fx, by rw [sub_self, abs_zero]; positivity, ho.1, ho.2, ho.1, ho.2, id⟩
  · simp only [ite_true, argY, argR] at *
    have x0 : 0 < val x := lt_of_lt_of_le (by positivity) ho.1
    have ax : |1 + val x| = 1 + val x := abs_of_pos (by linarith only [x0])
    obtain ⟨f, v⟩ := add_ok f1 fx (by rw [v1, ax]; norm_num; linarith only [ho.2])
    have e := rn_err (val (d64 w1P) + val x)
    rw [← v, v1, ax] at e
    have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 53 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
    have e1 : |val (d64 w1P + x) - (1 + val x)| ≤ 1 / 2 ^ 51 := by linarith only [e, ho.2, t]
    have e' := abs_le.1 e1
    refine ⟨f, e1, ?_, by linarith only [e'.2, ho.2], by linarith only [x0], by linarith only [ho.2], fun _ => by linarith only [ho.2]⟩
    rw [v, v1]
    exact rn_ge (by have := onGrid_val f1; rwa [v1] at this) (by linarith only [x0])

/-- The error of the value from that of the place. -/
private theorem g1_val {o : Bool} {X Y w : ℝ} (r1 : 1 ≤ argR o X) (r16 : X < 16 → argR o X < 16)
    (hYX : X < 16 → Y < 16) (hY2 : o = true → X < 1 / 16 → Y < 2)
    (ez : |w - argR o X| ≤ if o && decide (X < 1 / 16) then 34 / 2 ^ 63 else 0) :
    rowE Y + |lG w - lG (argR o X)| ≤ (if X < 16 then 4 / 5 / 2 ^ 57 else 27 / 25 / 2 ^ 57) := by
  by_cases hx : (o && decide (X < 1 / 16)) = true
  · rw [ite_eq_left hx] at ez
    rw [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨rfl, hx⟩ := hx
    have hR : argR true X = 1 + X := rfl
    rw [ite_eq_left (show X < 16 by linarith only [hx]), show rowE Y = 3 / 2 ^ 61 by unfold rowE; rw [ite_eq_left (hY2 rfl hx)]]
    set R := argR true X
    have ez1 := abs_le.1 (ez.trans (show _ ≤ (1 / 2 ^ 57 : ℝ) by norm_num))
    have m := lG_move (t := R) (h := w - R) (K := 2 / 3) (by linarith only [r1]) (by linarith only [ez1.1, r1])
      (fun u h1 h2 => psi_one
        (le_trans (le_min (by linarith only [r1]) (by linarith only [ez1.1, r1])) h1)
        (h2.trans (max_le (by linarith only [hR, hx]) (by linarith only [hR, hx, ez1.2]))))
    rw [add_sub_cancel] at m
    have m2 := mul_le_mul_of_nonneg_left ez (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    norm_num at m2 m ⊢
    linarith only [m, m2]
  · rw [ite_eq_right hx] at ez
    have : w = argR o X := by linarith only [(abs_le.1 ez).1, (abs_le.1 ez).2]
    rw [this, sub_self, abs_zero, add_zero]
    unfold rowE
    by_cases h : X < 16
    · rw [ite_eq_left h]
      have := hYX h
      split_ifs
      · norm_num
      · exact le_rfl
    · rw [ite_eq_right h]
      split_ifs <;> norm_num

/-- The slope from the row's coefficients `k` and `A`. -/
private theorem g1_slope (b : Bool) {k A z : Binary64} {c R : ℝ} (k5 : Fin64 A) (k6 : Fin64 k) (fz : Fin64 z)
    (k7 : |val A + 2 * val k * val z - psi (c + val z)| ≤ 1 / (64 * c)) (k8 : |val A| ≤ 4) (k9 : |val k| ≤ 4)
    (z4 : |val z| ≤ 4) (r1 : 1 ≤ R) (c1 : 1 ≤ c) (c35 : c ≤ 35) (hRc : R * 59 ≤ c * 63)
    (ez1 : |c + val z - R| ≤ 1 / 2 ^ 57) :
    Fin64 (ma b (k + k) z A) ∧ |val (ma b (k + k) z A) - psi R| ≤ 1 / (59 * R) := by
  obtain ⟨g, -, e2⟩ := op_add k6 k6 (by
    have := abs_add_le (val k) (val k)
    exact this.trans (le_trans (by linarith only [k9]) (show (8 : ℝ) ≤ 2 ^ 1000 by norm_num)))
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t' : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have s2 := abs_add_le (val k) (val k)
  have e2' := abs_le_of_sub e2
  generalize hq : (1 : ℝ) / 2 ^ 1000 = q1 at *
  generalize hq' : (1 : ℝ) / 2 ^ 998 = q2 at *
  have p1 := mul_le_mul (e2'.trans (show _ ≤ (9 : ℝ) by linarith only [s2, k9, t])) z4 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at p1
  obtain ⟨fD, eD⟩ := ma_wide b g fz k5 (p1.trans (by norm_num)) (k8.trans (by norm_num))
  rw [hq'] at eD
  refine ⟨fD, ?_⟩
  have s3 := abs_add_le (val (k + k) * val z) (val A)
  have p2 := mul_le_mul (e2.trans (show _ ≤ (1 / 2 ^ 49 : ℝ) by linarith only [s2, k9, t])) z4 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at p2
  have m := psi_near (t := R) (h := c + val z - R) (by linarith only [r1]) (ez1.trans (by norm_num))
  rw [add_sub_cancel] at m
  have eD2 : |val (ma b (k + k) z A) - (val (k + k) * val z + val A)| ≤ 1 / 2 ^ 46 := by linarith only [eD, s3, p1, k8, t']
  have cR : 1 / (64 * c) + 1 / 2 ^ 20 ≤ 1 / (59 * R) := by
    have h2 : 1 / 2 ^ 20 ≤ 1 / (64 * c) / 63 := by
      rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith only [c35])
    have h3 : 1 / (63 * c) ≤ 1 / (59 * R) := one_div_le_one_div_of_le (by positivity) (by linarith only [hRc])
    have h4 : 1 / (64 * c) + 1 / (64 * c) / 63 = 1 / (63 * c) := by field_simp; norm_num
    linarith only [h2, h3, h4]
  have e : val (ma b (k + k) z A) - psi R = (val (ma b (k + k) z A) - (val (k + k) * val z + val A)) +
      (val (k + k) - (val k + val k)) * val z + (val A + 2 * val k * val z - psi (c + val z)) + (psi (c + val z) - psi R) := by ring
  have w := abs_le.1 eD2; have w2 := abs_le.1 p2; have w3 := abs_le.1 k7; have w4 := abs_le.1 (m.trans (mul_le_mul_of_nonneg_left ez1 (by norm_num)))
  rw [e, abs_le]
  constructor <;> linarith only [w.1, w.2, w2.1, w2.2, w3.1, w3.2, w4.1, w4.2, cR]

private theorem argC_spec {T : List (BitVec 64)} (o : Bool) {y : Binary64} {c : ℝ} (g12 : Fin64 (dW T y 12)) (g13 : Fin64 (dW T y 13))
    (w12 : val (dW T y 12) = c) (w13 : val (dW T y 13) = c - 1) :
    Fin64 (argC T o y) ∧ val (argC T o y) = if o then c - 1 else c := by
  cases o
  · exact ⟨g12, w12⟩
  · exact ⟨g13, w13⟩

/-- **A row with its argument**, and the slope there. -/
theorem g1F_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {o : Bool} {x : Binary64} (fx : Fin64 x)
    (ho : if o then 1 / 2 ^ 70 ≤ val x ∧ val x < 2 else 1 ≤ val x ∧ val x < 32) :
    Fin64 (g1F b T o x).1 ∧ Fin64 (g1F b T o x).2 ∧
      |val (g1F b T o x).1 + val (g1F b T o x).2 - lG (argR o (val x))| ≤ (if val x < 16 then 4 / 5 / 2 ^ 57 else 27 / 25 / 2 ^ 57) ∧
      |val (g1F b T o x).2| ≤ 135 / 2 ^ 14 ∧ Fin64 (g1D b T o x) ∧
      |val (g1D b T o x) - psi (argR o (val x))| ≤ 1 / (59 * argR o (val x)) ∧ 1 ≤ argR o (val x) ∧ argR o (val x) < 32 := by
  obtain ⟨fy, ey, y1, y2, r1, r2, r16⟩ := g1_arg fx ho
  obtain ⟨c, g12, w12, g13, w13, hc, c1, c35, hc2, H⟩ := cell_spec b hT fy y1 y2
  have mc : IsMul (-52) c := by
    have := mul_of_le g12 (E := 0) (K := -52) (by norm_num) (by rw [w12, abs_of_pos (by linarith only [c1])]; norm_num; exact c1)
    rwa [w12] at this
  obtain ⟨fz, hz, ez⟩ := g1_z (c := c) fx ho fy ey (argC_spec o g12 g13 w12 w13).1
    (argC_spec o g12 g13 w12 w13).2 mc c1 hc hc2
  have ey' := abs_le.1 ey
  have hc' := abs_le.1 hc
  have ez1 : |c + val (x - argC T o (argY o x)) - argR o (val x)| ≤ 1 / 2 ^ 57 := ez.trans (by split_ifs <;> norm_num)
  have ez1' := abs_le.1 ez1
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := H _ fz hz (by
    rw [abs_le]; constructor <;> linarith only [ez1'.1, ez1'.2, ey'.1, ey'.2])
  have hY : val x < 16 → val (argY o x) < 16 := fun h => by
    cases o
    · exact h
    · have hR : argR true (val x) = 1 + val x := rfl
      simp only [ite_true] at ho
      linarith only [ey'.2, hR, ho.2]
  have hY2 : o = true → val x < 1 / 16 → val (argY o x) < 2 := fun h h2 => by
    subst h
    have hR : argR true (val x) = 1 + val x := rfl
    linarith only [ey'.2, hR, h2]
  obtain ⟨q1, q2⟩ := g1_slope b k5 k6 fz k7 k8 k9
    (by rw [abs_le]; constructor <;> linarith only [ez1'.1, ez1'.2, ey'.1, ey'.2, hc'.1, hc'.2, c35, y2]) r1 c1 c35
    (by linarith only [ey'.1, ey'.2, hc'.1, hc'.2, c1]) ez1
  refine ⟨k1, k2, ?_, k4, q1, q2, r1, r2⟩
  refine le_trans ?_ (g1_val r1 r16 hY hY2 ez)
  refine le_trans (abs_sub_le _ (lG (c + val (x - argC T o (argY o x)))) _) ?_
  exact add_le_add k3 le_rfl

end Mathri.Special.Beta.F64
