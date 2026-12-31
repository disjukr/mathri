/-
Relative errors of binary64 operations in any rounding mode (`Rel`), for the programs of `acothf`,
`acschf`, `asechf` and `acscf` outside round-to-nearest, whose binary64 value only needs `2^-25`: an
operation adds `2^-50` to the errors of its operands, and the logarithm of every mode (`LogAt`)
loses the factor `1/|log W|` of its argument's.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.ModeDiv
public import Mathri.F64.ModeSqrt
public import Mathri.Special.F32.LogAt
public import Mathri.Special.F32.AnyRnd
public import Mathri.Special.IR.Call1
public import Mathri.IR.Mode64
import Mathri.F64.Class

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.AnyRel

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- `v` is finite and within the relative error `e` of `Z`. -/
structure Rel (v : Binary64) (Z e : ℝ) : Prop where
  fin : Fin64 v
  err : |val v - Z| ≤ e * |Z|

/-- The size of the values the lemmas take. -/
structure Mid (Z : ℝ) : Prop where
  lo : 1 / 2 ^ 500 ≤ |Z|
  hi : |Z| ≤ 2 ^ 500

/-- `1` and `1/2`. -/
theorem rel_one : Rel (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1 0 := by
  have h : decodes 0x3ff0000000000000 1 = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [v, Rat.cast_one, sub_self, abs_zero, zero_mul]⟩

theorem Rel.mono {v : Binary64} {Z e e' : ℝ} (h : Rel v Z e) (he : e ≤ e') : Rel v Z e' :=
  ⟨h.fin, h.err.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))⟩

theorem Rel.exact {v : Binary64} {Z : ℝ} (f : Fin64 v) (h : val v = Z) : Rel v Z 0 :=
  ⟨f, by rw [h, sub_self, abs_zero, zero_mul]⟩

/-- A constant. -/
theorem Rel.word {w : ℕ} {q : ℚ} (h : decodes w q = true) {Z : ℝ} (e : (q : ℝ) = Z) :
    Rel (ExecFloat.Binary.ofNatBits w) Z 0 := by
  obtain ⟨f, v⟩ := of_decodes h
  exact .exact f (v.trans e)

private theorem big : (2 : ℝ) ^ 600 ≤ 2 ^ (1023 : ℤ) :=
  le_trans (by norm_num : (2 : ℝ) ^ 600 ≤ 2 ^ (600 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

private theorem eta_le : 2 * η ≤ 1 / 2 ^ 900 := by
  unfold η
  have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-901 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / 2 ^ 900 = 2 * 2 ^ (-901 : ℤ) by norm_num]
  linarith only [this]

private theorem pre {z Z d : ℝ} (hz : |z - Z| ≤ d * |Z|) (hd : d ≤ 1 / 2 ^ 2) (hZ : Mid Z) :
    1 / 2 ^ 600 ≤ |z| ∧ |z| ≤ 2 ^ 600 := by
  have P := abs_nonneg Z
  have h := hz.trans (mul_le_mul_of_nonneg_right hd P)
  have h1 := abs_sub_abs_le_abs_sub z Z
  have h2 := abs_sub_abs_le_abs_sub Z z
  rw [abs_sub_comm] at h2
  have c : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 501 := by norm_num
  have c' : (2 : ℝ) * 2 ^ 500 ≤ 2 ^ 600 := by norm_num
  have c'' : (1 : ℝ) / 2 ^ 501 = (1 / 2 ^ 500) / 2 := by norm_num
  have := hZ.lo
  have := hZ.hi
  constructor
  · linarith only [h, h2, c, c'', hZ.lo, P]
  · linarith only [h, h1, c', hZ.hi, P]

/-- One rounding of `z`, itself within `d` of `Z`. -/
theorem Rel.round {r : Binary64} {z Z d e : ℝ} (f : Fin64 r) (h : |val r - z| ≤ 2 * u * |z| + 2 * η)
    (hz : |z - Z| ≤ d * |Z|) (hd : d ≤ 1 / 2 ^ 2) (hZ : Mid Z) (he : d + 1 / 2 ^ 50 ≤ e) :
    Rel r Z e := by
  obtain ⟨l, -⟩ := pre hz hd hZ
  have P := abs_nonneg Z
  have h1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 52 * |z| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by positivity))
    norm_num
  have h2 : |z| ≤ 5 / 4 * |Z| := by
    have := abs_sub_abs_le_abs_sub z Z
    have := hz.trans (mul_le_mul_of_nonneg_right hd P)
    norm_num at this ⊢; linarith only [this, ‹|z| - |Z| ≤ |z - Z|›, P]
  rw [u2] at h
  have hη := eta_le
  refine (Rel.mono ⟨f, ?_⟩ he)
  have g := abs_sub_le (val r) z Z
  have c : (1 : ℝ) / 2 ^ 51 * (5 / 4 * |Z|) ≤ 1 / 2 ^ 50 * |Z| := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) P
  have c' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
  have e2 : (1 : ℝ) / 2 ^ 51 * |z| = 1 / 2 ^ 52 * |z| + 1 / 2 ^ 52 * |z| := by
    rw [← add_mul]; norm_num
  linarith only [g, h, hz, hη, h1, c, c', e2]

private theorem ok {z Z d : ℝ} (hz : |z - Z| ≤ d * |Z|) (hd : d ≤ 1 / 2 ^ 2) (hZ : Mid Z) :
    |z| ≤ 2 ^ (1023 : ℤ) :=
  (pre hz hd hZ).2.trans big

theorem Rel.mul (m : Mode) {a b : Binary64} {A B e1 e2 e : ℝ} (ha : Rel a A e1) (hb : Rel b B e2)
    (h1 : 0 ≤ e1) (h1' : e1 ≤ 1 / 2 ^ 20) (h2' : e2 ≤ 1 / 2 ^ 20) (hZ : Mid (A * B))
    (he : e1 + e2 + 1 / 2 ^ 20 * e1 + 1 / 2 ^ 50 ≤ e) : Rel (mul64M m a b) (A * B) e := by
  have hp : |val a * val b - A * B| ≤ (e1 + e2 + 1 / 2 ^ 20 * e1) * |A * B| := by
    have av : |val a| ≤ (1 + e1) * |A| := by
      have := abs_sub_abs_le_abs_sub (val a) A
      linarith only [this, ha.err]
    rw [show val a * val b - A * B = val a * (val b - B) + (val a - A) * B by ring, abs_mul A B]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 := mul_le_mul av hb.err (abs_nonneg _) (by positivity)
    have t2 := mul_le_mul_of_nonneg_right ha.err (abs_nonneg B)
    have t3 : e1 * e2 * (|A| * |B|) ≤ 1 / 2 ^ 20 * e1 * (|A| * |B|) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_comm (1 / 2 ^ 20 : ℝ)]
      exact mul_le_mul_of_nonneg_left h2' h1
    linarith only [t1, t2, t3]
  have hd : e1 + e2 + 1 / 2 ^ 20 * e1 ≤ 1 / 2 ^ 2 := by norm_num at h1' h2' ⊢; linarith only [h1', h2']
  obtain ⟨f, v⟩ := mulM_err m ha.fin hb.fin (ok hp hd hZ)
  exact .round f v hp hd hZ he

theorem Rel.div (m : Mode) {a b : Binary64} {A B e1 e2 e : ℝ} (ha : Rel a A e1) (hb : Rel b B e2)
    (h1 : 0 ≤ e1) (h2 : 0 ≤ e2) (h1' : e1 ≤ 1 / 2 ^ 20) (h2' : e2 ≤ 1 / 2 ^ 20) (hB : B ≠ 0)
    (hZ : Mid (A / B)) (he : e1 + 2 * e2 + 1 / 2 ^ 50 ≤ e) :
    Rel (ExecFloat.Binary.div a b m) (A / B) e := by
  have Bp : 0 < |B| := abs_pos.2 hB
  have bl : (1 - e2) * |B| ≤ |val b| := by
    have := abs_sub_abs_le_abs_sub B (val b)
    rw [abs_sub_comm] at this
    linarith only [this, hb.err]
  have c2 : e2 ≤ 1 / 2 := h2'.trans (by norm_num)
  have bp : 0 < |val b| := lt_of_lt_of_le (mul_pos (by linarith only [c2]) Bp) bl
  have b0 : val b ≠ 0 := abs_pos.1 bp
  have hp : |val a / val b - A / B| ≤ (e1 + 2 * e2) * |A / B| := by
    have e3 : val a / val b - A / B = ((val a - A) * B - A * (val b - B)) / (val b * B) := by
      field_simp; ring
    have n : |(val a - A) * B - A * (val b - B)| ≤ (e1 + e2) * (|A| * |B|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 := mul_le_mul_of_nonneg_right ha.err (abs_nonneg B)
      have t2 := mul_le_mul_of_nonneg_left hb.err (abs_nonneg A)
      linarith only [t1, t2]
    rw [e3, abs_div, abs_mul (val b), abs_div, div_le_iff₀ (mul_pos bp Bp)]
    refine n.trans ?_
    have k : (e1 + e2) ≤ (e1 + 2 * e2) * (1 - e2) := by
      have c4 : e2 ≤ 1 / 4 := h2'.trans (by norm_num)
      have c4' : e1 ≤ 1 / 4 := h1'.trans (by norm_num)
      have t1 := mul_le_mul_of_nonneg_left c4 h2
      have t2 := mul_le_mul_of_nonneg_right c4' h2
      linarith only [t1, t2, h2]
    have s' : (e1 + 2 * e2) * (|A| / |B|) * (|val b| * |B|) = (e1 + 2 * e2) * |val b| * |A| := by
      field_simp
    rw [s']
    have t3 := mul_le_mul_of_nonneg_left bl (by positivity : (0 : ℝ) ≤ e1 + 2 * e2)
    have t4 := mul_le_mul_of_nonneg_right k (abs_nonneg B)
    have t5 := mul_le_mul_of_nonneg_right (t4.trans ((mul_assoc _ _ _).le.trans t3)) (abs_nonneg A)
    linarith only [t5]
  have hd : e1 + 2 * e2 ≤ 1 / 2 ^ 2 := by norm_num at h1' h2' ⊢; linarith only [h1', h2']
  obtain ⟨f, v⟩ := divM_err m ha.fin hb.fin b0 (ok hp hd hZ)
  exact .round f v hp hd hZ he

/-- A sum of operands of one sign. -/
theorem Rel.add (m : Mode) {a b : Binary64} {A B e1 e : ℝ} (ha : Rel a A e1) (hb : Rel b B e1)
    (h1' : e1 ≤ 1 / 2 ^ 20) (hA : 0 ≤ A) (hB : 0 ≤ B) (hZ : Mid (A + B))
    (he : e1 + 1 / 2 ^ 50 ≤ e) : Rel (add64M m a b) (A + B) e := by
  have hp : |val a + val b - (A + B)| ≤ e1 * |A + B| := by
    rw [show val a + val b - (A + B) = (val a - A) + (val b - B) by ring,
      abs_of_nonneg (add_nonneg hA hB), mul_add]
    have h1 := ha.err
    have h2 := hb.err
    rw [abs_of_nonneg hA] at h1
    rw [abs_of_nonneg hB] at h2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hd : e1 ≤ 1 / 2 ^ 2 := h1'.trans (by norm_num)
  obtain ⟨f, v⟩ := addM_err m ha.fin hb.fin (ok hp hd hZ)
  exact .round f v hp hd hZ he

/-- A sum of exact operands. -/
theorem Rel.addx (m : Mode) {a b : Binary64} {A B e : ℝ} (ha : Rel a A 0) (hb : Rel b B 0)
    (hZ : Mid (A + B)) (he : 1 / 2 ^ 50 ≤ e) : Rel (add64M m a b) (A + B) e := by
  have va : val a = A := by
    have := ha.err; rw [zero_mul] at this; exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have vb : val b = B := by
    have := hb.err; rw [zero_mul] at this; exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hp : |val a + val b - (A + B)| ≤ 0 * |A + B| := by rw [va, vb, sub_self, abs_zero, zero_mul]
  obtain ⟨f, v⟩ := addM_err m ha.fin hb.fin (ok hp (by norm_num) hZ)
  exact .round f v hp (by norm_num) hZ (by rwa [zero_add])

/-- A difference of exact operands. -/
theorem Rel.subx (m : Mode) {a b : Binary64} {A B e : ℝ} (ha : Rel a A 0) (hb : Rel b B 0)
    (hZ : Mid (A - B)) (he : 1 / 2 ^ 50 ≤ e) : Rel (sub64M m a b) (A - B) e := by
  have va : val a = A := by
    have := ha.err; rw [zero_mul] at this; exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have vb : val b = B := by
    have := hb.err; rw [zero_mul] at this; exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hp : |val a - val b - (A - B)| ≤ 0 * |A - B| := by rw [va, vb, sub_self, abs_zero, zero_mul]
  obtain ⟨f, v⟩ := subM_err m ha.fin hb.fin (ok hp (by norm_num) hZ)
  exact .round f v hp (by norm_num) hZ (by rwa [zero_add])

theorem Rel.sqrt (m : Mode) {a : Binary64} {A e1 e : ℝ} (ha : Rel a A e1) (h1' : e1 ≤ 1 / 2 ^ 20)
    (hA : 0 ≤ A) (hZ : Mid (Real.sqrt A)) (he : e1 + 1 / 2 ^ 50 ≤ e) :
    Rel (ExecFloat.Binary.sqrt a m) (Real.sqrt A) e := by
  have c1 : e1 ≤ 1 := h1'.trans (by norm_num)
  have h := ha.err
  rw [abs_of_nonneg hA] at h
  have a0 : 0 ≤ val a := by
    have := (abs_le.1 h).1
    have := mul_le_mul_of_nonneg_right c1 hA
    linarith only [this, ‹-(e1 * A) ≤ val a - A›]
  have s0 := Real.sqrt_nonneg A
  have t0 := Real.sqrt_nonneg (val a)
  have hp : |Real.sqrt (val a) - Real.sqrt A| ≤ e1 * |Real.sqrt A| := by
    rw [abs_of_nonneg s0]
    rcases eq_or_lt_of_le hA with hz | hz
    · rw [← hz, mul_zero] at h
      have : val a = A := sub_eq_zero.1 (abs_nonpos_iff.1 (hz ▸ h))
      rw [this, sub_self, abs_zero, ← hz, Real.sqrt_zero, mul_zero]
    have sp : 0 < Real.sqrt A := Real.sqrt_pos.2 hz
    have e3 : (Real.sqrt (val a) - Real.sqrt A) * (Real.sqrt (val a) + Real.sqrt A) = val a - A := by
      have h1 := Real.mul_self_sqrt a0
      have h2 := Real.mul_self_sqrt hA
      linear_combination h1 - h2
    have h3 : |Real.sqrt (val a) - Real.sqrt A| * (Real.sqrt (val a) + Real.sqrt A) = |val a - A| := by
      rw [← e3, abs_mul, abs_of_nonneg (add_nonneg t0 s0)]
    have h4 : |Real.sqrt (val a) - Real.sqrt A| * Real.sqrt A ≤ e1 * Real.sqrt A * Real.sqrt A := by
      rw [mul_assoc, Real.mul_self_sqrt hA]
      refine le_trans ?_ h
      rw [← h3]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left t0) (abs_nonneg _)
    exact le_of_mul_le_mul_right h4 sp
  have hd : e1 ≤ 1 / 2 ^ 2 := h1'.trans (by norm_num)
  obtain ⟨f, v⟩ := sqrtM_err m ha.fin a0
  exact .round f v hp hd hZ he

private theorem ulp_le {y : ℝ} (h : 1 / 2 ^ 500 ≤ |y|) : ulp y ≤ |y| / 2 ^ 52 := by
  have h0 : 0 < |y| := lt_of_lt_of_le (by positivity) h
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow h0 (by norm_num : (1 : ℝ) < 2)
  have hn : -1021 ≤ n + 1 := by
    have c : (2 : ℝ) ^ (-500 : ℤ) = 1 / 2 ^ 500 := by norm_num
    have := (c.le.trans h).trans_lt h2
    rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at this
    omega
  refine (ulp_le_of_lt (abs_pos.1 h0) hn h2).trans ?_
  rw [show n + 1 - 53 = n - 52 by ring, zpow_sub₀ (by norm_num),
    show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- The logarithm of an argument within `2^-45` of `W`, away from `W = 1`. -/
theorem Rel.log {L : Binary64 → Binary64} (hL : Mathri.Special.F32.LogAt L) {w : Binary64}
    {W e : ℝ} (h : Rel w W e) (he : e ≤ 1 / 2 ^ 45) (hW : 1 / 2 ^ 100 ≤ W)
    (hl : 1 / 2 ^ 16 ≤ |Real.log W|) : Rel (L w) (Real.log W) (1 / 2 ^ 27) := by
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have he' : e ≤ 1 / 2 := he.trans (by norm_num)
  have hw := h.err
  rw [abs_of_pos W0] at hw
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hw) W0
  obtain ⟨d1, d2⟩ := abs_le.1 hw
  have half : W / 2 ≤ val w := by
    have := mul_le_mul_of_nonneg_right he' W0.le
    linarith only [d1, this]
  have w0 : 0 < val w := lt_of_lt_of_le (by linarith only [W0]) half
  have wlo : 1 / 2 ^ 149 ≤ val w := by
    have : (1 : ℝ) / 2 ^ 149 ≤ (1 / 2 ^ 100) / 2 := by norm_num
    linarith only [this, hW, half]
  have dlog : |Real.log (val w) - Real.log W| ≤ 2 * e := by
    have r0 : 0 < val w / W := div_pos w0 W0
    rw [← Real.log_div w0.ne' W0.ne', abs_le]
    constructor
    · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos r0)
      rw [inv_div, le_sub_comm, div_le_iff₀ w0]
      have t1 := mul_le_mul_of_nonneg_left (show (1 - e) * W ≤ val w by linarith only [d1])
        (show (0 : ℝ) ≤ 1 - -(2 * e) by linarith only [e0])
      have t2 := mul_nonneg (mul_nonneg e0 W0.le) (show 0 ≤ 1 - 2 * e by linarith only [he'])
      linarith only [t1, t2]
    · refine (Real.log_le_sub_one_of_pos r0).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ W0]
      have t := mul_nonneg e0 W0.le
      linarith only [d2, t]
  obtain ⟨f, v⟩ := hL w h.fin wlo
  set y := Real.log (val w)
  set Y := Real.log W
  have Y0 := abs_nonneg Y
  have c1 : 2 * e ≤ 1 / 2 ^ 28 * |Y| := by
    have t := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 28)
    have : (2 : ℝ) * (1 / 2 ^ 45) ≤ 1 / 2 ^ 28 * (1 / 2 ^ 16) := by norm_num
    linarith only [t, this, he]
  have ylo : |Y| / 2 ≤ |y| := by
    have := abs_sub_abs_le_abs_sub Y y
    rw [abs_sub_comm] at this
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 by norm_num) Y0
    linarith only [dlog, c1, this, ‹|Y| - |y| ≤ |y - Y|›]
  have yhi : |y| ≤ 2 * |Y| := by
    have := abs_sub_abs_le_abs_sub y Y
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 28 ≤ 1 by norm_num) Y0
    linarith only [dlog, c1, this, ‹|y| - |Y| ≤ |y - Y|›]
  have yn : 1 / 2 ^ 500 ≤ |y| := by
    have : (1 : ℝ) / 2 ^ 500 ≤ (1 / 2 ^ 16) / 2 := by norm_num
    linarith only [this, hl, ylo]
  have u1 := v.trans (mul_le_mul_of_nonneg_left (ulp_le yn) (by positivity))
  refine ⟨f, ?_⟩
  have g := abs_sub_le (val (L w)) y Y
  have c2 : (2 : ℝ) ^ 4 * (|y| / 2 ^ 52) ≤ 1 / 2 ^ 28 * |Y| := by
    have t := mul_le_mul_of_nonneg_left yhi (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
    have t' := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 48 * 2 ≤ 1 / 2 ^ 28 by norm_num) Y0
    have e4 : (2 : ℝ) ^ 4 * (|y| / 2 ^ 52) = 1 / 2 ^ 48 * |y| := by ring
    linarith only [t, t', e4]
  have e5 : (1 : ℝ) / 2 ^ 27 * |Y| = 1 / 2 ^ 28 * |Y| + 1 / 2 ^ 28 * |Y| := by
    rw [← add_mul]; norm_num
  linarith only [g, u1, c1, c2, dlog, e5]

/-- The last rounding of a value within `2^-25` of `F`. -/
theorem Rel.faithful {y : Binary64} {F e : ℝ} (h : Rel y F e) (he : e ≤ 1 / 2 ^ 25)
    (hF : |F| ≤ 2 ^ 126) :
    F32.Fin32 (F32.rndWF y) ∧ |F32.val (F32.rndWF y) - F| ≤ F32.ulp F :=
  Mathri.Special.F32.rndW_faithful h.fin hF (h.mono he).err

theorem call1_evalM (m : Mode) (name : String) (f : Mathri.IR.Fn1D) {Γ : List Mathri.IR.Ty}
    (a : Mathri.IR.Exp Γ .f64) (ρ : Mathri.IR.Env Γ) :
    (Mathri.IR.call1 name f a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      f.runM m (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [Mathri.IR.call1, Mathri.IR.Exp.evalM, Mathri.IR.Env.pushT, Mathri.IR.Fn1D.runM,
    List.reverseAux]

end Mathri.Special.AnyRel
