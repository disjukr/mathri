/-
`Shi(a)` and `Chi(a)`, `a ≥ 8`, by the shared paths of `Mathri.Special.Shi.F64.Body`:

* `idx_lo`, `hi_dir`: the rows of `a < 22`;
* `hyp_large`: `22 ≤ a ≤ 718`, the factor and the exponential of `Ei(a)/2`, which `Shi` and `Chi` meet to `e^(-a)/(2a)`;
* `hyp_big`: beyond the finite numbers from 718 on.
-/
module

public import Mathri.Special.Shi.F64.Body
public import Mathri.Special.Shi.F64.Real
public import Mathri.Special.Expint.F64.Main
public import Mathri.Special.Expint.F64.Table
public import Mathri.Special.F64.LogCell
import Mathri.Special.Expint.F64.Ends
import Mathri.Special.F64.ShiftIdxN
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Shi.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint
  Mathri.Special.Expint.F64 Mathri.Special.ExpintE1 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The rows -/

/-- The row by the top bits. -/
theorem idx_lo {u : BitVec 64} {j : ℕ} (hn : u.toNat / 2 ^ 48 = 0x3fd0 + j) : topIdx 0x3fd0#32 u = rowS j := by
  unfold topIdx rowS
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hn, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- The checks of the rows from 8 to 22. -/
def HiRows (T : List (BitVec 64)) (D : Ser) : Prop :=
  ∀ k < 57, ∃ w0 w1 C, cellOK D (rowW T (rowS (80 + k)) (rowS (80 + k))) (rwAt T (rowS (80 + k)) 12) w0 w1 C = true ∧
    dq w0 ≤ (32 + k) / 2 ^ 2 - 1 / 2 ^ 3 ∧ (32 + k) / 2 ^ 2 + 1 / 2 ^ 3 ≤ dq w1

/-- **`F` on `[8, 22]`.** -/
theorem hi_dir (b : Bool) {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {T : List (BitVec 64)} (H : HiRows T D) {x : Binary64} (fx : Fin64 x)
    (h0 : 8 ≤ val x) (h1 : val x ≤ 22) :
    Fin64 (dirF b T (rowIdx wM2 48#32 x) x) ∧ |val (dirF b T (rowIdx wM2 48#32 x) x) - F (val x)| ≤ ulp (F (val x)) := by
  obtain ⟨k, hk, hi, hd⟩ := idx_specN (n := 2) (w := wM2) (N := 88) (by norm_num) (by norm_num) (by decide +kernel) (by decide)
    (by decide) fx (by linarith only [h0]) (by norm_num; exact h1)
  obtain ⟨l, r⟩ := abs_le.1 hd
  have k32 : 32 ≤ k := by
    by_contra hc
    have : (k : ℝ) ≤ 31 := by exact_mod_cast (by omega : k ≤ 31)
    norm_num at r; linarith only [this, r, h0]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le k32
  rw [show rowIdx wM2 48#32 x = rowS (80 + m) by
    rw [show (48#32 : BitVec 32) = BitVec.ofNat 32 48 from rfl, hi 48, rowS]; congr 2; omega]
  obtain ⟨w0, w1, C, hC, e0, e1⟩ := H m (by omega)
  have e0' := (Rat.cast_le (K := ℝ)).2 e0
  have e1' := (Rat.cast_le (K := ℝ)).2 e1
  push_cast at e0' e1' l r
  exact cell_ulp b hF hC fx (le_trans (by norm_num) h0) (by norm_num at e0' l ⊢; linarith only [e0', l])
    (by norm_num at e1' r ⊢; linarith only [e1', r])

/-! ## Large `x` -/

private theorem far_same (b : Bool) {T : List (BitVec 64)} (H : FarSame T) {a : Binary64} (fa : Fin64 a) (h0 : 22 ≤ val a)
    (h1 : val a ≤ 740) :
    farP b T wM7 9#32 (d64 wKp) (d64 wKp) a = farP b Expint.F64.Table.T wM7 161#32 (d64 wKp) (d64 wKp) a := by
  have a0 : 0 < val a := by linarith only [h0]
  obtain ⟨o1, o2⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at o2
  have q0 : 0 < 1 / val a := by positivity
  have q1 : 1 / val a ≤ 1 / 22 := one_div_le_one_div_of_le (by norm_num) h0
  obtain ⟨fu, vu⟩ := div_ok o1 fa a0.ne' (by rw [o2, abs_of_pos q0]; exact q1.trans (by norm_num))
  have eu := rn_err (1 / val a)
  rw [o2] at vu
  rw [← vu, abs_of_pos q0] at eu
  obtain ⟨u1, u2⟩ := abs_le.1 eu
  have hq : 1 / 740 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  obtain ⟨k, -, hi, hd⟩ := idx_specN (n := 7) (w := wM7) (N := 16) (by norm_num) (by norm_num) (by decide +kernel) (by decide)
    (by decide) fu (by norm_num at u1 hq; linarith only [u1, hq]) (by norm_num at u2 q1 ⊢; linarith only [u2, q1])
  have k7 : k < 7 := by
    by_contra hc
    have hk : (7 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hc
    have := (abs_le.1 hd).1
    norm_num at this u2 q1; linarith only [this, u2, q1, hk]
  have r1 : rowIdx wM7 9#32 (ExecFloat.Binary.ofNatBits wOne / a) = rowS (9 + k) := hi 9
  have r2 : rowIdx wM7 161#32 (ExecFloat.Binary.ofNatBits wOne / a) = rowS (161 + k) := hi 161
  obtain ⟨s1, s2⟩ := H k k7
  have e : dirP b T (rowIdx wM7 9#32 (d64 wOne / a)) (d64 wOne / a) =
      dirP b Expint.F64.Table.T (rowIdx wM7 161#32 (d64 wOne / a)) (d64 wOne / a) := by
    show dirP b T (rowIdx wM7 9#32 (ExecFloat.Binary.ofNatBits wOne / a)) _ =
      dirP b Expint.F64.Table.T (rowIdx wM7 161#32 (ExecFloat.Binary.ofNatBits wOne / a)) _
    rw [r1, r2]; unfold dirP; rw [s1, s2]
  unfold farP
  simp only [e]

/-- `Ei` over a step of 1. -/
private theorem ei_step {a : ℝ} (ha : 1 < a) : (Real.exp a - Real.exp (a - 1)) / a ≤ expintR a - expintR (a - 1) := by
  have a0 : 0 < a := by linarith only [ha]
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => expintR t - Real.exp t / a) (Real.exp t / t - Real.exp t / a) t := fun t ht =>
    (hasDerivAt_expintR ht).sub ((Real.hasDerivAt_exp t).div_const a)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (a - 1) a)
    (fun t ht => (hd t (by linarith only [ht.1, ha])).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (by linarith only [(interior_subset ht).1, ha])).differentiableAt.differentiableWithinAt) (fun t ht => by
      have h0 : 0 < t := by linarith only [(interior_subset ht).1, ha]
      rw [(hd t h0).deriv, sub_nonneg]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le h0 (interior_subset ht).2)
    (Set.left_mem_Icc.2 (by linarith only)) (Set.right_mem_Icc.2 (by linarith only)) (by linarith only : a - 1 ≤ a)
  dsimp only at hm
  rw [sub_div]; linarith only [hm]

/-- `Ei ≥ 0` from 4 on. -/
private theorem ei_nonneg {x : ℝ} (hx : 4 ≤ x) : 0 ≤ expintR x := by
  have m2 := expintR_sub_ge (x := 1) (y := x) (by norm_num) (by linarith only [hx])
  have e1 := Real.exp_one_lt_d9
  have m3 : -7 ≤ expintR 1 := by
    have h := expintR_eq (x := 1) one_ne_zero
    have c := cR_eq (x := 1) one_pos
    have b1 := abs_bin_sub_le (n := 0) (σ := 1) (.inl rfl) (X := 1) (ε := 2.72) (by norm_num; linarith only [e1]) zero_le_one le_rfl
    have b2 := abs_bin_sub_le (n := 0) (σ := -1) (.inr rfl) (X := 1) (ε := 2.72) (by norm_num; linarith only [e1]) zero_le_one le_rfl
    have b3 := ExpintE1.expintE1R_le (x := 1) one_pos
    have b4 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    rw [Finset.sum_range_zero, sub_zero, one_mul] at b1
    rw [Finset.sum_range_zero, sub_zero, neg_one_mul] at b2
    have b1 := abs_le.1 b1
    have b2 := abs_le.1 b2
    rw [div_one] at b3
    rw [h, ← c]
    norm_num at b1 b2 ⊢; linarith only [b1.1, b2.2, b3, b4]
  norm_num at m2; linarith only [m2, m3, hx]

/-- `Ei(a) ≥ e^a/(2a)`. -/
private theorem ei_ge {a : ℝ} (ha : 5 ≤ a) : Real.exp a / (2 * a) ≤ expintR a := by
  have a0 : 0 < a := by linarith only [ha]
  have h1 := ei_step (by linarith only [ha] : 1 < a)
  have h2 := ei_nonneg (by linarith only [ha] : 4 ≤ a - 1)
  have h3 : Real.exp (a - 1) ≤ Real.exp a / 2 := by
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by have := Real.exp_one_gt_d9; linarith only [this])
  have h4 : Real.exp a / (2 * a) ≤ (Real.exp a - Real.exp (a - 1)) / a := by
    rw [← div_div]; exact div_le_div_of_nonneg_right (by linarith only [h3]) a0.le
  linarith only [h1, h2, h4]

private theorem kCh : Fin64 (d64 wCh) ∧ val (d64 wCh) = 2 ^ (14 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := wCh) (q := 2 ^ 14) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wCh) = _ from v]; push_cast; norm_num⟩

/-- `2·F(a)·e^(-a)`, times `2^16`, against `Φ`. -/
private theorem phi_hyp {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {a : ℝ} (h0 : 22 ≤ a) (h1 : a ≤ 740) :
    2 ≤ 2 ^ (16 : ℤ) * phi 1 a ∧
      |2 ^ (16 : ℤ) * (2 * hypR ε a * Real.exp (-a)) - 2 ^ (16 : ℤ) * phi 1 a| ≤ 1 / 2 ^ 61 * (2 ^ (16 : ℤ) * phi 1 a) := by
  have a0 : 0 < a := by linarith only [h0]
  have e0 := Real.exp_pos a
  have en := Real.exp_pos (-a)
  have ee : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have g := ei_ge (by linarith only [h0] : 5 ≤ a)
  have hp : phi 1 a = expintR a * Real.exp (-a) := by unfold phi; push_cast; rw [one_mul, one_mul]
  have p1 : 1 / (2 * a) ≤ phi 1 a := by
    rw [hp]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right g en.le)
    rw [div_mul_eq_mul_div, ee]
  have p2 : 1 / 1480 ≤ phi 1 a :=
    (one_div_le_one_div_of_le (by linarith only [a0]) (by linarith only [h1])).trans p1
  have x1 : Real.exp (-a) ≤ 1 / 2 ^ 31 := by
    rw [show (1 / 2 ^ 31 : ℝ) = (2 ^ 31)⁻¹ by norm_num, ← Real.log_le_log_iff en (by positivity), Real.log_exp, Real.log_inv,
      Real.log_pow]
    have := Mathri.Real.log2_lt
    push_cast; linarith only [this, h0]
  have hf := hyp_far hε a0
  refine ⟨by norm_num at p2 ⊢; linarith only [p2], ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos (two_zpow_pos 16), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (two_zpow_pos 16).le
  rw [hp, show 2 * hypR ε a * Real.exp (-a) - expintR a * Real.exp (-a) = 2 * Real.exp (-a) * (hypR ε a - expintR a / 2) by ring,
    abs_mul, abs_of_pos (by linarith only [en] : 0 < 2 * Real.exp (-a)), ← hp]
  have h5 := mul_le_mul_of_nonneg_left hf (by linarith only [en] : 0 ≤ 2 * Real.exp (-a))
  refine h5.trans ?_
  have h6 : 2 * Real.exp (-a) * (Real.exp (-a) / a / 2) = (Real.exp (-a) * Real.exp (-a)) * (2 * (1 / (2 * a))) := by field_simp
  rw [h6]
  have h7 : Real.exp (-a) * Real.exp (-a) ≤ 1 / 2 ^ 62 := by
    refine (mul_le_mul x1 x1 en.le (by positivity)).trans (by norm_num)
  refine (mul_le_mul h7 (mul_le_mul_of_nonneg_left p1 (by norm_num)) (by positivity) (by positivity)).trans (le_of_eq (by ring))

/-- **`Shi` and `Chi` for large `x`.** -/
theorem hyp_large (b : Bool) {T : List (BitVec 64)} (H : FarSame T) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {K : Ker64} (hK : ChKerGood K)
    {a : Binary64} (fa : Fin64 a) (h0 : 22 ≤ val a) (h1 : val a ≤ 718) : Close64 (hypFar b T K a) (hypR ε (val a)) 0 := by
  unfold hypFar
  rw [far_same b H fa h0 (h1.trans (by norm_num))]
  dsimp only
  obtain ⟨f1, f2, e1, e2, e3, e4⟩ := p_p b fa (by linarith only [h0]) (h1.trans (by norm_num))
  obtain ⟨g1, g2⟩ := phi_hyp hε h0 (h1.trans (by norm_num))
  obtain ⟨l1, l2⟩ := log2_bd
  obtain ⟨fy, vy⟩ := sub_lh fa (by linarith only [h0]) (h1.trans (by norm_num))
  obtain ⟨fd, d1, d2⟩ := ll
  have vL : 214 / 10 ≤ val (d64 wLh) ∧ val (d64 wLh) ≤ 215 / 10 := by rw [lh.2]; norm_num
  set P := farP b Expint.F64.Table.T wM7 161#32 (d64 wKp) (d64 wKp) a
  set Φ := 2 ^ (16 : ℤ) * phi 1 (val a)
  set Ψ := 2 ^ (16 : ℤ) * (2 * hypR ε (val a) * Real.exp (-val a))
  obtain ⟨g3, g4⟩ := abs_le.1 g2
  have hv : Ψ * Real.exp (val a - 31 * Real.log 2) * 2 ^ (14 : ℤ) = hypR ε (val a) := by
    have h2 : Real.exp (31 * Real.log 2) = 2 ^ 31 := by
      rw [show 31 * Real.log 2 = Real.log (2 ^ 31) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    have ee : Real.exp (val a) * Real.exp (-val a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.exp_sub, h2]
    calc _ = hypR ε (val a) * (Real.exp (val a) * Real.exp (-val a)) := by norm_num; ring
      _ = _ := by rw [ee, mul_one]
  rw [← hv]
  refine expTimesL_spec b hK kCh.1 kCh.2 (by norm_num) f1 f2 fy fd (by rw [vy]; linarith only [h0, l1, vL.2])
    (by rw [vy]; linarith only [h1, l1, vL.1])
    (by rw [vy]; push_cast; linarith only [h0, l1, vL.2]) (by rw [vy]; push_cast; linarith only [h1, l1, vL.1])
    (by norm_num at g3 ⊢; linarith only [g3, g1]) (by norm_num at g4 e4 ⊢; linarith only [g4, e4]) ?_ ?_ d1
    (by rw [vy, show val a - 31 * Real.log 2 - (val a - val (d64 wLh)) = val (d64 wLh) - 31 * Real.log 2 by ring]; exact d2)
  · have t := abs_sub_le (val P.1 + val P.2) Φ Ψ
    rw [abs_sub_comm Φ] at t
    norm_num at t e1 g2 g3 ⊢; linarith only [t, e1, g2, g3, g1]
  · refine e2.trans ?_
    norm_num at g3 ⊢; linarith only [g3, g1]

/-- `Shi` and `Chi` beyond the finite numbers. -/
theorem hyp_big {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {x : ℝ} (hx : 718 ≤ x) : 2 ^ 1024 ≤ hypR ε x := by
  have x0 : 0 < x := by linarith only [hx]
  have m1 := expintR_sub_ge (by norm_num) hx
  have m2 := ei_step (a := 718) (by norm_num)
  have m3 := ei_nonneg (x := 717) (by norm_num)
  have hf := (abs_le.1 (hyp_far hε x0)).1
  have h4 : Real.exp (-x) / x / 2 ≤ 1 := by
    rw [div_div, div_le_one (by linarith only [x0])]
    exact (Real.exp_le_one_iff.2 (by linarith only [x0])).trans (by linarith only [hx])
  rw [show (718 : ℝ) - 1 = 717 by norm_num] at m2
  have e2 : Real.exp 717 * 2.718 ≤ Real.exp 718 := by
    rw [show (718 : ℝ) = 717 + 1 by norm_num, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this]) (Real.exp_pos _).le
  have e3 : 2 ^ 1034 * 1.28 ≤ Real.exp 717 := by
    have hl := Real.log_two_lt_d9
    rw [show (717 : ℝ) = 1034 * Real.log 2 + (717 - 1034 * Real.log 2) by ring, Real.exp_add]
    refine mul_le_mul ?_ ?_ (by norm_num) (Real.exp_pos _).le
    · rw [← Real.exp_log (show (0 : ℝ) < 2 ^ 1034 by positivity), Real.log_pow]; norm_num
    · have := Real.add_one_le_exp (717 - 1034 * Real.log 2)
      norm_num at hl ⊢; linarith only [this, hl]
  have p : (2 : ℝ) ^ 1034 = 2 ^ 1024 * 1024 := by rw [show 1034 = 1024 + 10 by norm_num, pow_add]; norm_num
  rw [p] at e3
  have p0 : (1024 : ℝ) ≤ 2 ^ 1024 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 10 ≤ 1024))
  generalize (2 : ℝ) ^ 1024 = q at *
  norm_num at m1 m2 e2 e3 ⊢
  linarith only [m1, m2, m3, e2, e3, p0, hx, hf, h4]

end Mathri.Special.Shi.F64
