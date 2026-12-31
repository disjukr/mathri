/-
The large arguments of `acothf`, `acschf` and `acscf` in any rounding mode: from `|x| = 2^14` on
`acoth x`, `acsch x` and `acsc x` are within `2^-27` of `1/x`, relatively, so `1/x` in binary64,
rounded to nearest on its words, serves them all (`large`); at `±∞` it gives `±0`.
-/
module

public import Mathri.Special.F32.AnyRel
public import Mathri.F32.RndW
public import Mathri.F32.Special
import Mathri.Asinh.Spec
import Mathri.Asinh.F64.AtanhCore

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.AnyRel

open Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

/-- An odd function near the identity on `[0, 2^-14]` is near it on `[-2^-14, 2^-14]`. -/
private theorem of_nonneg {f : ℝ → ℝ} (odd : ∀ t, f (-t) = -f t)
    (h : ∀ t, 0 ≤ t → t ≤ 1 / 2 ^ 14 → |f t - t| ≤ 1 / 2 ^ 27 * t) {y : ℝ}
    (hy : |y| ≤ 1 / 2 ^ 14) : |f y - y| ≤ 1 / 2 ^ 27 * |y| := by
  rcases le_total 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy ⊢; exact h y h0 hy
  · rw [abs_of_nonpos h0] at hy ⊢
    have := h (-y) (by linarith only [h0]) hy
    rwa [odd, show -f y - -y = -(f y - y) by ring, abs_neg] at this

private theorem sq_small {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2 ^ 14) : t ^ 3 ≤ 1 / 2 ^ 28 * t := by
  have := mul_le_mul h h h0 (by positivity)
  have e : t * t ≤ 1 / 2 ^ 28 := this.trans (by norm_num)
  have := mul_le_mul_of_nonneg_right e h0
  rw [show t ^ 3 = t * t * t by ring]; exact this

theorem artanh_near {y : ℝ} (hy : |y| ≤ 1 / 2 ^ 14) : |artanh y - y| ≤ 1 / 2 ^ 27 * |y| := by
  refine of_nonneg Mathri.Asinh.artanh_odd (fun t h0 h => ?_) hy
  have h1 : t < 1 := h.trans_lt (by norm_num)
  have at1 : |t| < 1 := by rwa [abs_of_nonneg h0]
  have a := Real.abs_log_sub_add_sum_range_le at1 2
  have b := Real.abs_log_sub_add_sum_range_le (x := -t) (by rwa [abs_neg]) 2
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at b
  rw [abs_of_nonneg h0] at a
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add,
    pow_one, div_one] at a b
  norm_num only at a b
  rw [show (-t) ^ 2 = t ^ 2 by ring] at b
  have d : (1 : ℝ) / 2 ≤ 1 - t := by
    have : (1 : ℝ) / 2 ^ 14 ≤ 1 / 2 := by norm_num
    linarith only [h, this]
  have t3 : (0 : ℝ) ≤ t ^ 3 := pow_nonneg h0 3
  have q : t ^ 3 / (1 - t) ≤ 2 * t ^ 3 := by
    rw [div_le_iff₀ (by linarith only [d])]
    have := mul_le_mul_of_nonneg_left d t3
    linarith only [this]
  have e : artanh t = (log (1 + t) - log (1 - t)) / 2 :=
    Mathri.Asinh.artanh_half h0 h1 |>.trans (by
      rw [log_div (by linarith only [h0]) (by linarith only [d])])
  obtain ⟨a1, a2⟩ := abs_le.1 (a.trans q)
  obtain ⟨b1, b2⟩ := abs_le.1 (b.trans q)
  have s := sq_small h0 h
  have c : (1 : ℝ) / 2 ^ 27 * t = 2 * (1 / 2 ^ 28 * t) := by ring
  rw [e, abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, s, c]

private theorem sinh_sub_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : sinh u - u ≤ u ^ 3 / 4 := by
  have a := Real.exp_bound (x := u) (by rwa [abs_of_nonneg h0]) (n := 3) (by norm_num)
  have b := Real.exp_bound (x := -u) (by rwa [abs_neg, abs_of_nonneg h0]) (n := 3) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at b
  rw [abs_of_nonneg h0] at a
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at a b
  norm_num at a b
  have := (abs_le.1 a).2
  have := (abs_le.1 b).1
  have t3 : (0 : ℝ) ≤ u ^ 3 := pow_nonneg h0 3
  rw [Real.sinh_eq]
  linarith only [t3, ‹exp u - (1 + u + u ^ 2 / 2) ≤ u ^ 3 * (2 / 9)›,
    ‹-(u ^ 3 * (2 / 9)) ≤ exp (-u) - (1 + -u + u ^ 2 / 2)›]

theorem arsinh_near {y : ℝ} (hy : |y| ≤ 1 / 2 ^ 14) : |arsinh y - y| ≤ 1 / 2 ^ 27 * |y| := by
  refine of_nonneg Real.arsinh_neg (fun t h0 h => ?_) hy
  set v := arsinh t with hv
  have sv : sinh v = t := Real.sinh_arsinh t
  have v0 : 0 ≤ v := Real.arsinh_nonneg_iff.2 h0
  have vt : v ≤ t := by
    have := Real.self_le_sinh_iff.2 v0
    rwa [sv] at this
  have v1 : v ≤ 1 := vt.trans (h.trans (by norm_num))
  have k := sinh_sub_le v0 v1
  rw [sv] at k
  have p := pow_le_pow_left₀ v0 vt 3
  have s := sq_small h0 h
  have t3 : (0 : ℝ) ≤ t ^ 3 := pow_nonneg h0 3
  have c : (1 : ℝ) / 2 ^ 27 * t = 2 * (1 / 2 ^ 28 * t) := by ring
  have nn : (0 : ℝ) ≤ 1 / 2 ^ 28 * t := mul_nonneg (by positivity) h0
  rw [abs_le]
  constructor <;> linarith only [k, p, s, t3, c, vt, nn]

theorem arcsin_near {y : ℝ} (hy : |y| ≤ 1 / 2 ^ 14) : |arcsin y - y| ≤ 1 / 2 ^ 27 * |y| := by
  refine of_nonneg Real.arcsin_neg (fun t h0 h => ?_) hy
  set v := arcsin t with hv
  have t1 : t ≤ 1 := h.trans (by norm_num)
  have sv : sin v = t := Real.sin_arcsin (by linarith only [h0]) t1
  have v0 : 0 ≤ v := Real.arcsin_nonneg.2 h0
  have tv : t ≤ v := by
    have := Real.sin_le v0
    rwa [sv] at this
  have vh : v ≤ 1 := by
    have s1 : t ≤ sin 1 := by
      have := Real.sin_gt_sub_cube (x := 1) one_pos
      norm_num at this
      exact h.trans (le_trans (by norm_num) this.le)
    have := Real.monotone_arcsin s1
    rwa [Real.arcsin_sin (by linarith only [Real.pi_gt_three])
      (by linarith only [Real.pi_gt_three])] at this
  have v3 : (0 : ℝ) ≤ v ^ 3 := pow_nonneg v0 3
  have k : v - v ^ 3 / 6 ≤ t := by
    rcases eq_or_lt_of_le v0 with e | e
    · rw [← e]; norm_num; exact h0
    · have := Real.sin_gt_sub_cube e
      rw [sv] at this; exact this.le
  have v2 : v ≤ 2 * t := by
    have : v ^ 3 ≤ v := by
      have := mul_le_mul_of_nonneg_right (pow_le_one₀ v0 vh (n := 2)) v0
      rw [one_mul] at this
      rwa [show v ^ 3 = v ^ 2 * v by ring]
    linarith only [this, k, v0]
  have p := pow_le_pow_left₀ v0 v2 3
  have s := sq_small h0 h
  have c : (2 * t) ^ 3 = 8 * t ^ 3 := by ring
  have c' : (1 : ℝ) / 2 ^ 27 * t = 2 * (1 / 2 ^ 28 * t) := by ring
  have nn : (0 : ℝ) ≤ 1 / 2 ^ 28 * t := mul_nonneg (by positivity) h0
  rw [abs_le]
  constructor <;> linarith only [k, p, s, c, c', nn, tv]

/-- A nonzero binary32 is at least `2^-149`. -/
theorem abs_lo {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨n, e, hn, -, he⟩ := F32.onGrid_val hx
  have hg : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
  have n0 : n ≠ 0 := by rintro rfl; apply h0; rw [hn]; simp
  have np : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  have h3 := mul_le_mul_of_nonneg_right np hg.le
  rw [hn, abs_mul, abs_of_pos hg]
  norm_num at h2 ⊢; linarith only [h2, h3]

/-- `1/x` in binary64 in the mode `m`, rounded to binary32. -/
noncomputable def invM (m : Mode) (x : Binary32) : Binary32 :=
  F32.rndWF (ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (extM m x) m)

/-- **The large arguments**: `1/x` is within an ulp of a value within `2^-27` of it. -/
theorem large (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hX : 2 ^ 14 ≤ |F32.val x|) {F : ℝ}
    (hF : |F - (F32.val x)⁻¹| ≤ 1 / 2 ^ 27 * |(F32.val x)⁻¹|) :
    F32.Fin32 (invM m x) ∧ |F32.val (invM m x) - F| ≤ F32.ulp F := by
  obtain ⟨xf, xv⟩ := extM_spec m hx
  set X := F32.val x
  have X0 : 0 < |X| := lt_of_lt_of_le (by positivity) hX
  have XN : X ≠ 0 := abs_pos.1 X0
  have Xhi : |X| ≤ 2 ^ 128 := by
    have := F32.abs_val_lt x hx
    exact_mod_cast this.le
  have one := rel_one
  have rx : Rel (extM m x) X 0 := .exact xf xv
  have ilo : 1 / 2 ^ 128 ≤ |1 / X| := by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le X0 Xhi
  have ihi : |1 / X| ≤ 1 := by
    rw [abs_div, abs_one, div_le_one X0]; exact le_trans (by norm_num) hX
  have q := Rel.div m (e := 1 / 2 ^ 50) one rx le_rfl le_rfl (by positivity) (by positivity) XN
    ⟨le_trans (by norm_num) ilo, ihi.trans (one_le_pow₀ (by norm_num))⟩ (by norm_num)
  rw [inv_eq_one_div] at hF
  set I := 1 / X
  have I0 := abs_nonneg I
  have h1 := abs_sub_abs_le_abs_sub I F
  rw [abs_sub_comm] at h1
  have h2 := hF.trans (mul_le_mul_of_nonneg_right
    (show (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 by norm_num) I0)
  have h3 := abs_sub_abs_le_abs_sub F I
  have r : Rel (ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (extM m x) m)
      F (1 / 2 ^ 25) := by
    refine ⟨q.fin, ?_⟩
    have g := abs_sub_le (val (ExecFloat.Binary.div
      (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (extM m x) m)) I F
    rw [abs_sub_comm I F] at g
    have c : |I| / 2 ≤ |F| := by linarith only [h1, h2]
    have c' := mul_le_mul_of_nonneg_left c (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 25)
    have c'' := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 27 ≤ 1 / 2 ^ 26 by norm_num) I0
    have e : (1 : ℝ) / 2 ^ 25 * (|I| / 2) = 1 / 2 ^ 26 * |I| := by ring
    linarith only [g, q.err, hF, c', c'', e]
  refine r.faithful le_rfl ?_
  have : |I| / 2 * 2 ≤ 1 := by linarith only [ihi]
  exact le_trans (show |F| ≤ 2 by linarith only [h3, h2, ihi, I0]) (le_self_pow₀ (by norm_num) (by norm_num))

theorem inv_inf (m : Mode) : invM m F32.inf32 = F32.zero32 := by cases m <;> decide +kernel

theorem inv_ninf (m : Mode) :
    invM m F32.ninf32 = ExecFloat.Binary.ofNatBits 0x80000000 := by cases m <;> decide +kernel

end Mathri.Special.AnyRel
