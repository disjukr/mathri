/-
`Y₀` and `Y₁` near zero by polynomials with rational coefficients in `s = x²`, `0 < x ≤ 1/2`: with `c`, `g` near `2/π` and `gK`,

    Y₀(x) = log x·c·pv n0 s + pv (yB 0 c g) s,   x·Y₁(x) = s·(log x·(c/2)·pv n1 s + pv (yB 1 c g) s) - 2/π

(`y0_small`, `y1_small`), and lower bounds of both (`y0_low`, `y1_low`).
-/
module

public import Mathri.Special.BesselJ.Real
public import Mathri.Special.BesselK.Small
import Mathlib.Analysis.Real.Pi.Bounds
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselJ

open Finset Mathri.Real Mathri.Special.BesselI Mathri.Special.BesselK

/-- The coefficients in `s = -4·(-s/4)`. -/
def serN (f : ℕ → ℚ) : List ℚ := (List.range 8).map fun k => f k * (-1 / 4) ^ k

theorem pv_serN {f : ℕ → ℚ} {a : ℕ → ℝ} (h : ∀ k, (f k : ℝ) = a k) (s : ℝ) :
    pv (serN f) s = ∑ k ∈ range 8, a k * (-(s / 4)) ^ k := by
  rw [serN, pv_map_range]
  refine sum_congr rfl fun k _ => ?_
  push_cast; rw [h, mul_assoc, ← mul_pow]; congr 2; ring

def n0 : List ℚ := serN (icQ 0)
def n1 : List ℚ := serN (icQ 1)
def nt : List ℚ := serN fun k => hQ k * icQ 0 k
def nd : List ℚ := serN fun k => hQ (k + 1) * icQ 1 k

private theorem tail {a : ℕ → ℝ} (ha : Small a) (hw : ∀ k, 8 ≤ k → |a k| ≤ k * ic 0 k) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    |E a (-(s / 4)) - ∑ k ∈ range 8, a k * (-(s / 4)) ^ k| ≤ 1 / 2 ^ 56 := by
  have t0 : 0 ≤ s / 4 := by positivity
  have t1 : s / 4 ≤ 1 / 16 := by linarith only [h1]
  refine (E_tail ha (-(s / 4)) (N := 8) (w := fun k => k * (ic 0 k * (s / 4) ^ k)) (fun k hk => ?_) fun k hk => ?_).trans ?_
  · rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg t0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw k hk) (by positivity)
  · have hk0 : (8 : ℝ) ≤ k := by exact_mod_cast hk
    have h7 : 0 ≤ ic 0 k * (s / 4) ^ k := mul_nonneg (ic_pos 0 k).le (by positivity)
    have h6 : s / 4 / (k + 1) ≤ k / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (8 : ℝ) * 1 ≤ k * (k + 1) := mul_le_mul hk0 (by linarith only [hk0]) zero_le_one (by linarith only [hk0])
      linarith only [this, t1]
    have := mul_le_mul_of_nonneg_left h6 h7
    rw [ic_succ, pow_succ]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · push_cast; field_simp; ring
    · ring
  · have a : (s / 4) ^ 8 ≤ (1 / 16) ^ 8 := pow_le_pow_left₀ t0 t1 8
    have b := mul_le_mul_of_nonneg_left a (ic_pos 0 8).le
    have e : ic 0 8 = 1 / 1625702400 := by norm_num [ic, Nat.factorial]
    rw [e] at b
    push_cast; rw [e]; norm_num at b ⊢; linarith only [b]

private theorem ic_le {k n : ℕ} (hk : 8 ≤ k) (h : ic n k ≤ ic 0 k) : |ic n k| ≤ k * ic 0 k := by
  rw [abs_of_pos (ic_pos n k)]
  have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  exact h.trans (le_mul_of_one_le_left (ic_pos 0 k).le this)

private theorem ic1_le (k : ℕ) : ic 1 k ≤ ic 0 k := by
  rw [show ic 1 k = ic 0 k / (k + (0 : ℕ) + 1) from ic_up 0 k]
  exact div_le_self (ic_pos 0 k).le (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) k])

theorem n0_ok {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |E (ic 0) (-(s / 4)) - pv n0 s| ≤ 1 / 2 ^ 56 := by
  rw [n0, pv_serN (a := ic 0) fun k => by rw [icQ, ic]; push_cast; rfl]
  exact tail (ic_small 0) (fun k hk => ic_le hk le_rfl) h0 h1

theorem n1_ok {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |E (ic 1) (-(s / 4)) - pv n1 s| ≤ 1 / 2 ^ 56 := by
  rw [n1, pv_serN (a := ic 1) fun k => by rw [icQ, ic]; push_cast; rfl]
  exact tail (ic_small 1) (fun k hk => ic_le hk (ic1_le k)) h0 h1

theorem nt_ok {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |E tc (-(s / 4)) - pv nt s| ≤ 1 / 2 ^ 56 := by
  rw [nt, pv_serN (a := tc) fun k => by rw [icQ, tc]; push_cast; rw [hQ_cast, add_zero]; ring]
  exact tail tc_small (fun k _ => by rw [abs_of_nonneg (tc_le k).1]; exact (tc_le k).2) h0 h1

theorem nd_ok {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |E (der tc) (-(s / 4)) - pv nd s| ≤ 1 / 2 ^ 56 := by
  rw [nd, pv_serN (a := der tc) fun k => by rw [icQ, der_tc]; push_cast; rw [hQ_cast]; ring]
  refine tail tc_small.der (fun k hk => ?_) h0 h1
  rw [abs_of_nonneg (der_tc_le k).1]
  have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  exact (der_tc_le k).2.trans (le_mul_of_one_le_left (ic_pos 0 k).le this)

/-- The rest of `Y₀`, and that of `(Y₁ + (2/π)/x)/x`. -/
def yB0 (c g : ℚ) : List ℚ := psmul (-c) (padd (psmul g n0) nt)
def yB1 (c g : ℚ) : List ℚ := psmul (-c) (padd (psmul (g / 2) n1) (padd n0.tail (psmul (1 / 2) nd)))

theorem pv_n0 (s : ℝ) : pv n0 s = 1 + s * pv n0.tail s := by
  have : n0 = 1 :: n0.tail := by decide +kernel
  rw [this, pv_cons]; simp

private theorem bnd_c {c : ℚ} (hc : |2 / Real.pi - c| ≤ 1 / 2 ^ 50) : |(c : ℝ)| ≤ 2 / 3 ∧ 3 / 5 ≤ (c : ℝ) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have a : 2 / Real.pi ≤ 64 / 100 := by rw [div_le_iff₀ Real.pi_pos]; norm_num at h1 ⊢; linarith only [h1]
  have b : 63 / 100 ≤ 2 / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; norm_num at h2 ⊢; linarith only [h2]
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  norm_num at c1 c2
  exact ⟨abs_le.2 ⟨by linarith only [c2, b], by linarith only [c1, a]⟩, by linarith only [c2, b]⟩

/-- The sizes of the polynomials. -/
theorem ser_bnd {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |pv n0 s| ≤ 11 / 10 ∧ 93 / 100 ≤ pv n0 s ∧ |pv n1 s| ≤ 11 / 10 ∧
    9 / 10 ≤ pv n1 s ∧ |pv nt s| ≤ 65 / 1000 ∧ |pv nd s| ≤ 11 / 10 := by
  have hs : |s| ≤ ((1 / 4 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have go : ∀ (p : List ℚ) (b : ℚ), pabs p (1 / 4) ≤ b → |pv p s| ≤ b := fun p b h =>
    (abs_pv_le hs p).trans ((Rat.cast_le (K := ℝ)).2 h)
  have b1 := go n0 (11 / 10) (by decide +kernel)
  have b2 := go n1 (11 / 10) (by decide +kernel)
  have b3 := go nt (65 / 1000) (by decide +kernel)
  have b4 := go nd (11 / 10) (by decide +kernel)
  have b5 := go (padd n0 [-1]) (7 / 100) (by decide +kernel)
  have b6 := go (padd n1 [-1]) (1 / 10) (by decide +kernel)
  rw [pv_padd, pv_cons, pv_nil, mul_zero, add_zero] at b5 b6
  push_cast at b1 b2 b3 b4 b5 b6
  exact ⟨b1, by linarith only [(abs_le.1 b5).1], b2, by linarith only [(abs_le.1 b6).1], b3, b4⟩

private theorem mul_le' {a d e f : ℝ} (h : |d| ≤ e) (ha : |a| ≤ f) : |a * d| ≤ f * e := by
  rw [abs_mul]; exact mul_le_mul ha h (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- What is known of the constants and of `x`. -/
structure Near (x : ℝ) (c g : ℚ) : Prop where
  x0 : 0 < x
  x1 : x ≤ 1 / 2
  c : |2 / Real.pi - c| ≤ 1 / 2 ^ 50
  g : |gK - g| ≤ 1 / 2 ^ 50
  g0 : 11 / 100 ≤ gK
  g1 : gK ≤ 12 / 100

theorem Near.s {x : ℝ} {c g : ℚ} (h : Near x c g) : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 / 4 := by
  refine ⟨sq_nonneg x, ?_⟩
  have := pow_le_pow_left₀ h.x0.le h.x1 2; norm_num at this ⊢; exact this

theorem Near.l {x : ℝ} {c g : ℚ} (h : Near x c g) : Real.log x ≤ -(69 / 100) := by
  have a := Real.log_le_log h.x0 h.x1
  have b := Real.log_two_gt_d9
  rw [one_div, Real.log_inv] at a
  norm_num at b; linarith only [a, b]

theorem y0_small {x : ℝ} {c g : ℚ} (h : Near x c g) :
    |yR 0 x - (Real.log x * (c * pv n0 (x ^ 2)) + pv (yB0 c g) (x ^ 2))| ≤ 1 / 2 ^ 46 * (|Real.log x| + 1) := by
  obtain ⟨s0, s1⟩ := h.s
  obtain ⟨b1, -, -, -, b3, -⟩ := ser_bnd s0 s1
  have a1 := n0_ok s0 s1
  have a2 := nt_ok s0 s1
  obtain ⟨c1, -⟩ := bnd_c h.c
  have hc := h.c
  have hg := h.g
  rw [yR_zero h.x0, jR_zero, yB0, pv_psmul, pv_padd, pv_psmul]
  have hl : |Real.log x - gK| ≤ |Real.log x| + 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by linarith only [h.g0] : 0 < gK)]; linarith only [h.g1]
  have l0 := abs_nonneg (Real.log x)
  set l := Real.log x
  set s := x ^ 2
  set J := E (ic 0) (-(s / 4))
  set T := E tc (-(s / 4))
  set κ := 2 / Real.pi
  push_cast
  have J1 : |J| ≤ 6 / 5 := by have := Mathri.F64.abs_le_of_sub a1; norm_num at this; linarith only [this, b1]
  have T1 : |T| ≤ 1 := by have := Mathri.F64.abs_le_of_sub a2; norm_num at this; linarith only [this, b3]
  have e1 : |(l - gK) * J - T| ≤ 6 / 5 * (|l| + 1) + 1 := by
    refine (abs_sub _ _).trans (add_le_add ?_ T1)
    rw [abs_mul, mul_comm]; exact mul_le_mul J1 hl (abs_nonneg _) (by norm_num)
  have e2 := mul_le' e1 hc
  have e3 : |(l - gK) * (J - pv n0 s) - (gK - g) * pv n0 s - (T - pv nt s)| ≤
      (|l| + 1) * (1 / 2 ^ 56) + 1 / 2 ^ 50 * (11 / 10) + 1 / 2 ^ 56 :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (mul_le' a1 hl) (mul_le' b1 hg))) a2)
  have e4 := mul_le' e3 c1
  rw [show κ * ((l - gK) * J - T) - (l * (c * pv n0 s) + -c * (g * pv n0 s + pv nt s)) =
    (κ - c) * ((l - gK) * J - T) + c * ((l - gK) * (J - pv n0 s) - (gK - g) * pv n0 s - (T - pv nt s)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add e2 e4).trans ?_)
  norm_num; linarith only [l0]

theorem y1_small {x : ℝ} {c g : ℚ} (h : Near x c g) :
    |x * yR 1 x + 2 / Real.pi - x ^ 2 * (Real.log x * (c / 2 * pv n1 (x ^ 2)) + pv (yB1 c g) (x ^ 2))| ≤
      1 / 2 ^ 46 * (|Real.log x| + 1) := by
  obtain ⟨s0, s1⟩ := h.s
  obtain ⟨b1, -, b2, -, -, b4⟩ := ser_bnd s0 s1
  have a1 := n0_ok s0 s1
  have a2 := n1_ok s0 s1
  have a3 := nd_ok s0 s1
  obtain ⟨c1, -⟩ := bnd_c h.c
  have hc := h.c
  have hg := h.g
  have hx := h.x0
  have k : x * yR 1 x = 2 / Real.pi * (x ^ 2 * ((Real.log x - gK) * (E (ic 1) (-(x ^ 2 / 4)) / 2)) - E (ic 0) (-(x ^ 2 / 4)) -
      x ^ 2 * (E (der tc) (-(x ^ 2 / 4)) / 2)) := by
    rw [yR_one hx, jR_zero, jR_one]; field_simp
  rw [k, yB1, pv_psmul, pv_padd, pv_psmul, pv_padd, pv_psmul]
  have hl : |Real.log x - gK| ≤ |Real.log x| + 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by linarith only [h.g0] : 0 < gK)]; linarith only [h.g1]
  have l0 := abs_nonneg (Real.log x)
  have b5 := pv_n0 (x ^ 2)
  set l := Real.log x
  set s := x ^ 2
  set J := E (ic 0) (-(s / 4))
  set A := E (ic 1) (-(s / 4))
  set D := E (der tc) (-(s / 4))
  set κ := 2 / Real.pi
  push_cast
  have hs : |s| ≤ 1 / 4 := by rw [abs_of_nonneg s0]; exact s1
  have J1 : |J| ≤ 6 / 5 := by have := Mathri.F64.abs_le_of_sub a1; norm_num at this; linarith only [this, b1]
  have A1 : |A| ≤ 6 / 5 := by have := Mathri.F64.abs_le_of_sub a2; norm_num at this; linarith only [this, b2]
  have D1 : |D| ≤ 6 / 5 := by have := Mathri.F64.abs_le_of_sub a3; norm_num at this; linarith only [this, b4]
  have half : ∀ {u e : ℝ}, |u| ≤ e → |u / 2| ≤ e / 2 := fun {u e} h => by rw [abs_div, abs_two]; linarith only [h]
  have e1 : |s * ((l - gK) * (A / 2)) - (J - 1) - s * (D / 2)| ≤ 1 / 4 * ((|l| + 1) * (6 / 5 / 2)) + (6 / 5 + 1) + 1 / 4 * (6 / 5 / 2) := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (mul_le' (mul_le' (half A1) hl) hs) ?_)) (mul_le' (half D1) hs))
    refine (abs_sub _ _).trans ?_; rw [abs_one]; linarith only [J1]
  have e2 := mul_le' e1 hc
  have e3 : |s * ((l - gK) * ((A - pv n1 s) / 2) - (gK - g) * (pv n1 s / 2) - (D - pv nd s) / 2) - (J - pv n0 s)| ≤
      1 / 4 * ((|l| + 1) * (1 / 2 ^ 56 / 2) + 1 / 2 ^ 50 * (11 / 10 / 2) + 1 / 2 ^ 56 / 2) + 1 / 2 ^ 56 :=
    (abs_sub _ _).trans (add_le_add (mul_le' ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (mul_le' (half a2) hl) (mul_le' (half b2) hg))) (half a3))) hs) a1)
  have e4 := mul_le' e3 c1
  rw [show κ * (s * ((l - gK) * (A / 2)) - J - s * (D / 2)) + κ - s * (l * (c / 2 * pv n1 s) +
      -c * (g / 2 * pv n1 s + (pv n0.tail s + 1 / 2 * pv nd s))) =
    (κ - c) * (s * ((l - gK) * (A / 2)) - (J - 1) - s * (D / 2)) +
      c * (s * ((l - gK) * ((A - pv n1 s) / 2) - (gK - g) * (pv n1 s / 2) - (D - pv nd s) / 2) - (J - pv n0 s)) by
    linear_combination (-(c : ℝ)) * b5]
  refine (abs_add_le _ _).trans ((add_le_add e2 e4).trans ?_)
  norm_num; linarith only [l0]

private theorem two_div_pi : 63 / 100 ≤ 2 / Real.pi := by
  have h2 := Real.pi_lt_d2
  rw [le_div_iff₀ Real.pi_pos]; norm_num at h2 ⊢; linarith only [h2]

theorem y0_low {x : ℝ} {c g : ℚ} (h : Near x c g) : |Real.log x| / 2 ≤ |yR 0 x| := by
  obtain ⟨s0, s1⟩ := h.s
  obtain ⟨-, b1, -, -, b3, -⟩ := ser_bnd s0 s1
  have a1 := n0_ok s0 s1
  have a2 := nt_ok s0 s1
  have hl := h.l
  have g0 := h.g0
  rw [yR_zero h.x0, jR_zero, abs_of_neg (by linarith only [hl] : Real.log x < 0)]
  refine le_trans ?_ (neg_le_abs _)
  set l := Real.log x
  have J1 : 9 / 10 ≤ E (ic 0) (-(x ^ 2 / 4)) := by have := (abs_le.1 a1).1; norm_num at this; linarith only [this, b1]
  have T1 : -(7 / 100) ≤ E tc (-(x ^ 2 / 4)) := by
    have := (abs_le.1 a2).1; norm_num at this; linarith only [this, (abs_le.1 b3).1]
  have h1 := mul_le_mul_of_nonneg_left J1 (by linarith only [hl, g0] : 0 ≤ gK - l)
  have h2 : 9 / 10 * -l ≤ -((l - gK) * E (ic 0) (-(x ^ 2 / 4)) - E tc (-(x ^ 2 / 4))) := by linarith only [h1, T1, g0]
  have h3 := mul_le_mul two_div_pi h2 (by linarith only [hl]) (by positivity)
  linarith only [h3, hl]

theorem y1_low {x : ℝ} {c g : ℚ} (h : Near x c g) : 3 / 8 ≤ x * |yR 1 x| := by
  obtain ⟨s0, s1⟩ := h.s
  obtain ⟨-, b1, -, b2, -, b4⟩ := ser_bnd s0 s1
  have a1 := n0_ok s0 s1
  have a2 := n1_ok s0 s1
  have a3 := nd_ok s0 s1
  have hl := h.l
  have g0 := h.g0
  have hx := h.x0
  have k : x * yR 1 x = 2 / Real.pi * (x ^ 2 * ((Real.log x - gK) * (E (ic 1) (-(x ^ 2 / 4)) / 2)) - E (ic 0) (-(x ^ 2 / 4)) -
      x ^ 2 * (E (der tc) (-(x ^ 2 / 4)) / 2)) := by
    rw [yR_one hx, jR_zero, jR_one]; field_simp
  rw [← abs_of_pos hx, ← abs_mul, abs_of_pos hx, k]
  refine le_trans ?_ (neg_le_abs _)
  have J1 : 9 / 10 ≤ E (ic 0) (-(x ^ 2 / 4)) := by have := (abs_le.1 a1).1; norm_num at this; linarith only [this, b1]
  have A1 : 0 ≤ E (ic 1) (-(x ^ 2 / 4)) := by have := (abs_le.1 a2).1; norm_num at this; linarith only [this, b2]
  have D1 : -(6 / 5) ≤ E (der tc) (-(x ^ 2 / 4)) := by
    have := (abs_le.1 a3).1; norm_num at this; linarith only [this, (abs_le.1 b4).1]
  have h1 : 0 ≤ x ^ 2 * ((gK - Real.log x) * (E (ic 1) (-(x ^ 2 / 4)) / 2)) :=
    mul_nonneg s0 (mul_nonneg (by linarith only [hl, g0]) (by linarith only [A1]))
  have h2 := mul_le_mul_of_nonneg_left D1 s0
  have h3 : 3 / 5 ≤ -(x ^ 2 * ((Real.log x - gK) * (E (ic 1) (-(x ^ 2 / 4)) / 2)) - E (ic 0) (-(x ^ 2 / 4)) -
      x ^ 2 * (E (der tc) (-(x ^ 2 / 4)) / 2)) := by linarith only [h1, h2, J1, s1]
  have h4 := mul_le_mul two_div_pi h3 (by norm_num) (by positivity)
  norm_num at h4 ⊢; linarith only [h4]

/-- `J_0² + J_1²` decreases. -/
theorem jR_anti : AntitoneOn (fun x => jR 0 x ^ 2 + jR 1 x ^ 2) (Set.Ici (1 / 2)) := by
  have d : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => jR 0 x ^ 2 + jR 1 x ^ 2) (-(2 * jR 1 x ^ 2 / x)) x := fun x hx => by
    have a := ((sol_j.1 x hx).pow 2).add ((sol_j.2 x hx).pow 2)
    refine a.congr_deriv ?_
    field_simp; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x hx => (d x ?_).continuousAt.continuousWithinAt)
    (fun x hx => (d x ?_).differentiableAt.differentiableWithinAt) fun x hx => ?_
  · have : (1 / 2 : ℝ) ≤ x := hx
    linarith only [this]
  · rw [interior_Ici, Set.mem_Ioi] at hx; linarith only [hx]
  · rw [interior_Ici, Set.mem_Ioi] at hx
    have x0 : 0 < x := by linarith only [hx]
    rw [(d x x0).deriv, neg_nonpos]; positivity

theorem jR_bnd {n : ℕ} (hn : n ≤ 1) {x : ℝ} (h0 : 0 ≤ x) : |jR n x| ≤ 2 := by
  have low : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → |jR 0 x| ≤ 5 / 4 ∧ |jR 1 x| ≤ 1 / 2 := fun x h0 h1 => by
    have s1 : x ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ h0 h1 2).trans (by norm_num)
    obtain ⟨b1, -, b2, -⟩ := ser_bnd (sq_nonneg x) s1
    have a1 := Mathri.F64.abs_le_of_sub (n0_ok (sq_nonneg x) s1)
    have a2 := Mathri.F64.abs_le_of_sub (n1_ok (sq_nonneg x) s1)
    refine ⟨by rw [jR_zero]; norm_num at a1 ⊢; linarith only [a1, b1], ?_⟩
    rw [jR_one, abs_mul, abs_of_nonneg (by linarith only [h0] : 0 ≤ x / 2)]
    have a3 : |E (ic 1) (-(x ^ 2 / 4))| ≤ 2 := by norm_num at a2 ⊢; linarith only [a2, b2]
    have := mul_le_mul (by linarith only [h1] : x / 2 ≤ 1 / 4) a3 (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases le_total x (1 / 2) with h | h
  · obtain ⟨a, b⟩ := low x h0 h
    rcases hn' with rfl | rfl <;> linarith only [a, b]
  · obtain ⟨a, b⟩ := low (1 / 2) (by norm_num) le_rfl
    have c := jR_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
    simp only [] at c
    have a' := pow_le_pow_left₀ (abs_nonneg _) a 2
    have b' := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at a' b'
    have p0 := sq_nonneg (jR 0 x)
    have p1 := sq_nonneg (jR 1 x)
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    norm_num at a' b' c
    rcases hn' with rfl | rfl <;> linarith only [a', b', c, p0, p1]

end Mathri.Special.BesselJ
