/-
The real side of the binary64 `invgd`, `gd⁻¹ a = arsinh(tan a)` (`Mathri.Special.Invgd.invgd`):

* `approx`: `a + a³·P(a²)` on `0 ≤ a ≤ 0.79`, within `2^-58·a`: the derivative of the difference is
  `1/cos a - Q(a²) = (1 - Q(a²)·cos a)/cos a`;
* `invgd_eq_neg_log`: `gd⁻¹ a = -log(tan(u/2))`, `u = π/2 - a`;
* `approxH`: `tan(u/2)/(u/2) = 1 + u²·H(u²)` on `0 < u`, `u² ≤ 5/8`, within `2^-62`;
* `tan_lin`: `tan(x + d) = tan x + d·(1 + tan² x)` up to `4·d²`.
-/
module

public import Mathri.Special.Invgd.F64.Data
public import Mathri.Special.Invgd.Spec
public import Mathri.Special.Logcosh.F64.Poly
import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Invgd.F64

open Mathri.Real Mathri.Real.Cheb Finset Mathri.Special.Logcosh.F64 Mathri.Special.Invgd

/-- `P`. -/
def Pc : List ℚ := [Data.pq0, Data.pq1, Data.pq2, Data.pq3, Data.pq4, Data.pq5, Data.pq6, Data.pq7, Data.pq8, Data.pq9, Data.pq10, Data.pq11, Data.pq12, Data.pq13, Data.pq14, Data.pq15]

/-- `H`. -/
def Hc : List ℚ := [Data.hq0, Data.hq1, Data.hq2, Data.hq3, Data.hq4, Data.hq5, Data.hq6, Data.hq7, Data.hq8, Data.hq9]

private theorem Qc_eq (w : ℝ) : pv Data.Qc w = 1 + 3 * w * pv Pc w + 2 * w ^ 2 * pv (pd Pc) w := by
  simp only [Data.Qc, Pc, pd, padd, pv_cons, pv_nil]; push_cast; ring

private theorem resP_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 5 / 8) :
    |1 - pv Data.Qc w * pv Data.Cs w| ≤ 1 / 2 ^ 60 := by
  have ht : |16 / 5 * w - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h0, h1]
  have h := cheb_bound _ _ Data.chebOKP ht
  rw [pv_pshift, pv_pdil] at h
  rw [show ((5 / 16 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) + (16 / 5 * w - 1)) = w by push_cast; ring] at h
  rw [show ((1 : ℚ) : ℝ) = 1 by norm_num, one_mul, Data.resP, pv_psub, pv_pmul] at h
  rw [show pv [1] w = 1 by simp [pv]] at h
  refine h.trans ?_
  have := (Rat.cast_le (K := ℝ)).2 Data.phiP_le
  push_cast at this ⊢
  exact this

private theorem Qc_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 5 / 8) : |pv Data.Qc w| ≤ 2 := by
  have h := abs_pv_le (r := 5 / 8) (s := w) (by rw [abs_of_nonneg h0]; push_cast; exact h1) Data.Qc
  have c : pabs Data.Qc (5 / 8) ≤ 2 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 c
  push_cast at this
  exact h.trans this

private theorem cos_Cs {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1581 / 2000) :
    |Real.cos a - pv Data.Cs (a ^ 2)| ≤ 1 / 2 ^ 66 := by
  have h := abs_cos_sub_taylor_le a 19
  rw [show 19 + 1 = 2 * 9 + 2 by norm_num, cos_taylor_even] at h
  have e : ∑ j ∈ range (9 + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * a ^ (2 * j) =
      pv Data.Cs (a ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, Data.Cs, pv_cons, pv_nil]
    norm_num [Nat.factorial]; ring
  rw [e, abs_of_nonneg h0] at h
  refine h.trans ?_
  have p : a ^ (2 * 9 + 2) ≤ (1581 / 2000) ^ (2 * 9 + 2) := pow_le_pow_left₀ h0 h1 _
  refine le_trans (div_le_div_of_nonneg_right p (by positivity)) ?_
  norm_num [Nat.factorial]

theorem cos_ge {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1581 / 2000) : 16 / 25 ≤ Real.cos a := by
  have := Real.one_sub_sq_div_two_le_cos (x := a)
  have s : a ^ 2 ≤ (1581 / 2000) ^ 2 := pow_le_pow_left₀ h0 h1 2
  linarith only [this, s]

private theorem deriv_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1581 / 2000) :
    |1 / Real.cos a - pv Data.Qc (a ^ 2)| ≤ 1 / 2 ^ 58 := by
  have hw0 : 0 ≤ a ^ 2 := sq_nonneg a
  have hw1 : a ^ 2 ≤ 5 / 8 := (pow_le_pow_left₀ h0 h1 2).trans (by norm_num)
  have t := cos_Cs h0 h1
  have r := resP_le hw0 hw1
  have q := Qc_le hw0 hw1
  have hc := cos_ge h0 h1
  have hc0 : 0 < Real.cos a := lt_of_lt_of_le (by norm_num) hc
  have e : 1 / Real.cos a - pv Data.Qc (a ^ 2) =
      (1 - pv Data.Qc (a ^ 2) * Real.cos a) / Real.cos a := by field_simp
  rw [e, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  have e2 : 1 - pv Data.Qc (a ^ 2) * Real.cos a =
      (1 - pv Data.Qc (a ^ 2) * pv Data.Cs (a ^ 2)) -
      pv Data.Qc (a ^ 2) * (Real.cos a - pv Data.Cs (a ^ 2)) := by ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have b : |pv Data.Qc (a ^ 2)| * |Real.cos a - pv Data.Cs (a ^ 2)| ≤ 2 * (1 / 2 ^ 66) :=
    mul_le_mul q t (abs_nonneg _) (by norm_num)
  have c : (1 : ℝ) / 2 ^ 60 + 2 * (1 / 2 ^ 66) ≤ 1 / 2 ^ 58 * (16 / 25) := by norm_num
  linarith only [r, b, c]

theorem invgd_neg (a : ℝ) : invgd (-a) = -invgd a := by
  unfold invgd; rw [Real.tan_neg, Real.arsinh_neg]

theorem invgd_zero : invgd 0 = 0 := by simp [invgd]

theorem hasDerivAt_invgd {a : ℝ} (hc : 0 < Real.cos a) : HasDerivAt invgd (1 / Real.cos a) a := by
  have h := (Real.hasDerivAt_arsinh (Real.tan a)).comp a (Real.hasDerivAt_tan hc.ne')
  refine h.congr_deriv ?_
  rw [Real.inv_sqrt_one_add_tan_sq hc]; field_simp

/-- **The approximation below `0.79`.** -/
theorem approx {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1581 / 2000) :
    |invgd a - (a + a ^ 3 * pv Pc (a ^ 2))| ≤ a / 2 ^ 58 := by
  set g : ℝ → ℝ := fun x => invgd x - (x + x ^ 3 * pv Pc (x ^ 2)) with hg
  have hd : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1581 / 2000) →
      HasDerivAt g (1 / Real.cos x - pv Data.Qc (x ^ 2)) x := by
    intro x hx
    have c0 : 0 < Real.cos x := lt_of_lt_of_le (by norm_num) (cos_ge hx.1 hx.2)
    have h2 := (hasDerivAt_pv Pc (x ^ 2)).comp x (hasDerivAt_pow 2 x)
    have h3 := (hasDerivAt_id x).add ((hasDerivAt_pow 3 x).mul h2)
    refine ((hasDerivAt_invgd c0).sub h3).congr_deriv ?_
    rw [Qc_eq]
    simp only [Function.comp_apply]
    push_cast; ring
  have g0 : g 0 = 0 := by simp [hg, invgd_zero]
  have mono : ∀ s : ℝ, |s| = 1 → MonotoneOn (fun x => x / 2 ^ 58 + s * g x) (Set.Icc 0 (1581 / 2000)) := by
    intro s hs
    have hh : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1581 / 2000) → HasDerivAt (fun x => x / 2 ^ 58 + s * g x)
        (1 / 2 ^ 58 + s * (1 / Real.cos x - pv Data.Qc (x ^ 2))) x := by
      intro x hx
      exact ((hasDerivAt_id x).div_const (2 ^ 58)).add ((hd x hx).const_mul s)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hh x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hh x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hh x hx').deriv]
    have d := deriv_le hx'.1 hx'.2
    have : |s * (1 / Real.cos x - pv Data.Qc (x ^ 2))| ≤ 1 / 2 ^ 58 := by
      rw [abs_mul, hs, one_mul]; exact d
    have := (abs_le.1 this).1
    linarith only [this]
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1581 / 2000) := ⟨le_refl _, by norm_num⟩
  have p := mono 1 (by norm_num) m0 ⟨h0, h1⟩ h0
  have n := mono (-1) (by norm_num) m0 ⟨h0, h1⟩ h0
  simp only [g0] at p n
  change |g a| ≤ _
  rw [abs_le]; constructor <;> linarith only [p, n]

theorem le_invgd {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1581 / 2000) : a ≤ invgd a := by
  have hh : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1581 / 2000) →
      HasDerivAt (fun x => invgd x - x) (1 / Real.cos x - 1) x := by
    intro x hx
    have c0 : 0 < Real.cos x := lt_of_lt_of_le (by norm_num) (cos_ge hx.1 hx.2)
    exact (hasDerivAt_invgd c0).sub (hasDerivAt_id x)
  have mono : MonotoneOn (fun x => invgd x - x) (Set.Icc 0 (1581 / 2000)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hh x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hh x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hh x hx').deriv]
    have c0 : 0 < Real.cos x := lt_of_lt_of_le (by norm_num) (cos_ge hx'.1 hx'.2)
    have : 1 ≤ 1 / Real.cos x := by rw [le_div_iff₀ c0, one_mul]; exact Real.cos_le_one x
    linarith only [this]
  have := mono (a := 0) ⟨le_refl _, by norm_num⟩ ⟨h0, h1⟩ h0
  simp only [invgd_zero, sub_zero] at this
  linarith only [this]

/-- **The other end**: `gd⁻¹ (π/2 - u) = -log(tan(u/2))`. -/
theorem invgd_eq_neg_log {u : ℝ} (u0 : 0 < u) (u1 : u < Real.pi) :
    invgd (Real.pi / 2 - u) = -Real.log (Real.tan (u / 2)) := by
  have hs : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [u0])
    (by linarith only [u1, Real.pi_pos])
  have hc : 0 < Real.cos (u / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [u0, Real.pi_pos], by linarith only [u1]⟩
  have su : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi u0 u1
  have e1 : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have e2 : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  unfold invgd Real.arsinh
  rw [← Real.log_inv, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    inv_div, inv_div]
  have r : √(1 + (Real.cos u / Real.sin u) ^ 2) = 1 / Real.sin u := by
    have : 1 + (Real.cos u / Real.sin u) ^ 2 = (1 / Real.sin u) ^ 2 := by
      have := Real.sin_sq_add_cos_sq u
      field_simp; linarith only [this]
    rw [this, Real.sqrt_sq (by positivity)]
  rw [r]; congr 1
  rw [← add_div, div_eq_div_iff su.ne' hs.ne', e1, e2]
  ring

private theorem resH_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 5 / 8) :
    |pv Data.Gc w * pv Data.Ch w - pv Data.Sh w| ≤ 3 / 4 / 2 ^ 62 := by
  have ht : |16 / 5 * w - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h0, h1]
  have h := cheb_bound _ _ Data.chebOKH ht
  rw [pv_pshift, pv_pdil] at h
  rw [show ((5 / 16 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) + (16 / 5 * w - 1)) = w by push_cast; ring] at h
  rw [show ((1 : ℚ) : ℝ) = 1 by norm_num, one_mul, Data.resH, pv_psub, pv_pmul] at h
  refine h.trans ?_
  have := (Rat.cast_le (K := ℝ)).2 Data.phiH_le
  push_cast at this ⊢
  exact this

theorem Gc_eq (w : ℝ) : pv Data.Gc w = 1 + w * pv Hc w := by
  simp only [Data.Gc, Hc, pv_cons, pv_nil]; push_cast; ring

private theorem Gc_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 5 / 8) : |pv Data.Gc w| ≤ 2 := by
  have h := abs_pv_le (r := 5 / 8) (s := w) (by rw [abs_of_nonneg h0]; push_cast; exact h1) Data.Gc
  have c : pabs Data.Gc (5 / 8) ≤ 2 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 c
  push_cast at this
  exact h.trans this

private theorem cos_Ch {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 2 / 5) :
    |Real.cos v - pv Data.Ch ((2 * v) ^ 2)| ≤ 1 / 2 ^ 80 := by
  have h := abs_cos_sub_taylor_le v 19
  rw [show 19 + 1 = 2 * 9 + 2 by norm_num, cos_taylor_even] at h
  have e : ∑ j ∈ range (9 + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * v ^ (2 * j) =
      pv Data.Ch ((2 * v) ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, Data.Ch, pv_cons, pv_nil]
    norm_num [Nat.factorial]; ring
  rw [e, abs_of_nonneg h0] at h
  refine h.trans ?_
  have p : v ^ (2 * 9 + 2) ≤ (2 / 5) ^ (2 * 9 + 2) := pow_le_pow_left₀ h0 h1 _
  refine le_trans (div_le_div_of_nonneg_right p (by positivity)) ?_
  norm_num [Nat.factorial]

private theorem sin_Sh {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 2 / 5) :
    |Real.sin v - v * pv Data.Sh ((2 * v) ^ 2)| ≤ v / 2 ^ 80 := by
  have h := abs_sin_sub_taylor_le v 19
  rw [show 19 + 1 = 2 * 9 + 2 by norm_num, Mathri.Kernel.sin_taylor_odd] at h
  have e : ∑ j ∈ range (9 + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * v ^ (2 * j + 1) =
      v * pv Data.Sh ((2 * v) ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, Data.Sh, pv_cons, pv_nil]
    norm_num [Nat.factorial]; ring
  rw [e, abs_of_nonneg h0] at h
  refine h.trans ?_
  have p : v ^ (2 * 9 + 1) ≤ (2 / 5) ^ (2 * 9 + 1) := pow_le_pow_left₀ h0 h1 _
  rw [show (2 * 9 + 2) = (2 * 9 + 1) + 1 by norm_num, pow_succ, mul_comm (v ^ _), mul_div_assoc,
    div_eq_mul_one_div v (2 ^ 80)]
  refine mul_le_mul_of_nonneg_left ?_ h0
  refine le_trans (div_le_div_of_nonneg_right p (by positivity)) ?_
  norm_num [Nat.factorial]

/-- **`tan(u/2)/(u/2)`.** -/
theorem approxH {u : ℝ} (u0 : 0 < u) (u1 : u ^ 2 ≤ 5 / 8) :
    |Real.tan (u / 2) - u / 2 * (1 + u ^ 2 * pv Hc (u ^ 2))| ≤ u / 2 / 2 ^ 62 := by
  set v := u / 2 with hv
  have v0 : 0 < v := by positivity
  have v1 : v ≤ 2 / 5 := by
    have : u ≤ 4 / 5 := by nlinarith only [u0, u1]
    linarith only [this, hv]
  have eu : (2 * v) ^ 2 = u ^ 2 := by rw [hv]; ring
  have hc : 9 / 10 ≤ Real.cos v := by
    have := Real.one_sub_sq_div_two_le_cos (x := v)
    have s : v ^ 2 ≤ (2 / 5) ^ 2 := pow_le_pow_left₀ v0.le v1 2
    linarith only [this, s]
  have hc0 : 0 < Real.cos v := lt_of_lt_of_le (by norm_num) hc
  have r := resH_le (sq_nonneg u) u1
  have g := Gc_le (sq_nonneg u) u1
  have c := cos_Ch v0.le v1
  have s := sin_Sh v0.le v1
  rw [eu] at c s
  rw [← Gc_eq]
  set G := pv Data.Gc (u ^ 2)
  set C := pv Data.Ch (u ^ 2)
  set S := pv Data.Sh (u ^ 2)
  have e : Real.tan v - v * G =
      ((Real.sin v - v * S) - v * (G * C - S) - v * G * (Real.cos v - C)) / Real.cos v := by
    rw [Real.tan_eq_sin_div_cos]; field_simp; ring
  rw [e, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  refine (abs_sub _ _).trans (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
  have a2 : |v * (G * C - S)| ≤ v * (3 / 4 / 2 ^ 62) := by
    rw [abs_mul, abs_of_pos v0]; exact mul_le_mul_of_nonneg_left r v0.le
  have a3 : |v * G * (Real.cos v - C)| ≤ v * (2 / 2 ^ 80) := by
    rw [abs_mul, abs_mul, abs_of_pos v0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ v0.le
    exact (mul_le_mul g c (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have n : (1 : ℝ) / 2 ^ 80 + 3 / 4 / 2 ^ 62 + 2 / 2 ^ 80 ≤ 1 / 2 ^ 62 * (9 / 10) := by norm_num
  have := mul_le_mul_of_nonneg_left n v0.le
  have s' : |Real.sin v - v * S| ≤ v * (1 / 2 ^ 80) := s.trans_eq (by ring)
  have f : v / 2 ^ 62 * (9 / 10) = v * (1 / 2 ^ 62 * (9 / 10)) := by ring
  linarith only [s', a2, a3, this, f]

/-- `tan` is its tangent line up to `4·d²` near `0`. -/
theorem tan_lin {x d : ℝ} (hx : |x| ≤ 2 / 5) (hd : |d| ≤ 1 / 10) :
    |Real.tan (x + d) - Real.tan x - d * (1 + Real.tan x ^ 2)| ≤ 4 * d ^ 2 := by
  have hcos : ∀ y : ℝ, |y| ≤ 1 / 2 → 7 / 8 ≤ Real.cos y := by
    intro y hy
    have := Real.one_sub_sq_div_two_le_cos (x := y)
    have s : y ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith only [this, s]
  have htan : ∀ y : ℝ, |y| ≤ 1 / 2 → |Real.tan y| ≤ 3 / 5 ∧ HasDerivAt Real.tan (1 + Real.tan y ^ 2) y := by
    intro y hy
    have c := hcos y hy
    have c0 : 0 < Real.cos y := lt_of_lt_of_le (by norm_num) c
    have sn : |Real.sin y| ≤ 1 / 2 := Real.abs_sin_le_abs.trans hy
    refine ⟨?_, ?_⟩
    · rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos c0, div_le_iff₀ c0]
      linarith only [sn, c]
    · refine (Real.hasDerivAt_tan c0.ne').congr_deriv ?_
      have := Real.inv_one_add_tan_sq c0.ne'
      rw [one_div, ← this, inv_inv]
  have near : ∀ t : ℝ, |t| ≤ |d| → |x + t| ≤ 1 / 2 := by
    intro t ht
    exact (abs_add_le _ _).trans (le_trans (add_le_add hx (ht.trans hd)) (by norm_num))
  have mem : ∀ t : ℝ, t ∈ Set.Icc (-|d|) |d| → |t| ≤ |d| := fun t ht => abs_le.2 ht
  have z : (0 : ℝ) ∈ Set.Icc (-|d|) |d| := ⟨by simp, abs_nonneg _⟩
  have dm : d ∈ Set.Icc (-|d|) |d| := ⟨neg_abs_le _, le_abs_self _⟩
  have lip : ∀ t ∈ Set.Icc (-|d|) |d|, |Real.tan (x + t) - Real.tan x| ≤ 3 / 2 * |d| := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => Real.tan (x + t)) (f' := fun t => 1 + Real.tan (x + t) ^ 2) (C := 3 / 2)
      (s := Set.Icc (-|d|) |d|)
      (fun s hs => ((htan (x + s) (near s (mem s hs))).2.comp_const_add x s).hasDerivWithinAt)
      (fun s hs => by
        have b := (htan (x + s) (near s (mem s hs))).1
        have : Real.tan (x + s) ^ 2 ≤ (3 / 5) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith only [this])
      (convex_Icc _ _) z ht
    simp only [add_zero, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem t ht) (by norm_num))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Real.tan (x + t) - t * (1 + Real.tan x ^ 2))
    (f' := fun t => (1 + Real.tan (x + t) ^ 2) - (1 + Real.tan x ^ 2)) (C := 4 * |d|)
    (s := Set.Icc (-|d|) |d|)
    (fun s hs => by
      have a := (htan (x + s) (near s (mem s hs))).2.comp_const_add x s
      have b : HasDerivAt (fun t => t * (1 + Real.tan x ^ 2)) (1 + Real.tan x ^ 2) s := by
        simpa using (hasDerivAt_id s).mul_const (1 + Real.tan x ^ 2)
      exact (a.sub b).hasDerivWithinAt)
    (fun s hs => by
      have l := lip s hs
      have b1 := (htan (x + s) (near s (mem s hs))).1
      have b2 := (htan x (hx.trans (by norm_num))).1
      rw [Real.norm_eq_abs, show (1 + Real.tan (x + s) ^ 2) - (1 + Real.tan x ^ 2) =
        (Real.tan (x + s) - Real.tan x) * (Real.tan (x + s) + Real.tan x) by ring, abs_mul]
      have sm : |Real.tan (x + s) + Real.tan x| ≤ 6 / 5 :=
        (abs_add_le _ _).trans (le_trans (add_le_add b1 b2) (by norm_num))
      refine (mul_le_mul l sm (abs_nonneg _) (by positivity)).trans ?_
      linarith only [abs_nonneg d])
    (convex_Icc _ _) z dm
  simp only [add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at h
  rw [show Real.tan (x + d) - Real.tan x - d * (1 + Real.tan x ^ 2) =
    Real.tan (x + d) - d * (1 + Real.tan x ^ 2) - Real.tan x by ring, ← sq_abs d]
  exact h.trans_eq (by ring)

end Mathri.Special.Invgd.F64
