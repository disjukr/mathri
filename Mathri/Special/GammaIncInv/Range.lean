/-
Path L of the inverses of the incomplete gamma functions: `t` stays in the domain `(0, T]` of the row of `a`. `pOf a T` is above `1/2` for `a ≥ 1`,
on each `[n, n + 1]` as `log Γ` is below its chord and `a·log((a+1)·T)` above a tangent, and above `1 - a·φ(a)` for `a ≤ 1`, `φ` the quadratic at which
the tail takes over.
-/
module

public import Mathri.Special.GammaIncInv.Low
public import Mathri.Special.GammaIncInv.F32.Data
public import Mathri.Special.GammaIncInv.LGCert
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Real
open Mathri.Erf (dq)

theorem pOf_exp {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : pOf a t = Real.exp (a * Real.log ((a + 1) * t) - Real.log (Real.Gamma (a + 1))) := by
  have g := Real.Gamma_pos_of_pos (by linarith only [ha] : 0 < a + 1)
  rw [pOf, Real.exp_sub, Real.exp_log g, Real.rpow_def_of_pos (by positivity), mul_comm a]

/-- `pOf a` rises. -/
theorem lt_of_pOf {a t T : ℝ} (ha : 0 < a) (hT : 0 < T) (h : pOf a t < pOf a T) : t < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have g := Real.Gamma_pos_of_pos (by linarith only [ha] : 0 < a + 1)
  refine absurd h (not_lt.2 (div_le_div_of_nonneg_right ?_ g.le))
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hc (by linarith only [ha])) ha.le

/-! ## `a ≥ 1` -/

/-- Above `exp u` for `|u| ≤ 1`. -/
def expU (u : ℚ) : ℚ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + |u| ^ 6 * (7 / 4320)

theorem exp_le_expU {u : ℚ} (h : |u| ≤ 1) : Real.exp u ≤ expU u := by
  have h' : |(u : ℝ)| ≤ 1 := by exact_mod_cast h
  have k := (abs_le.1 (Real.exp_bound h' (n := 6) (by norm_num))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at k
  rw [expU]; push_cast; linarith only [k]

/-- The tangent at `c` at the end `k`. -/
def endOK (k : ℕ) (c T : ℚ) : Bool :=
  decide (|c * (c - k) / (c + 1)| ≤ 1) && decide (501 / 1000 * k.factorial * expU (c * (c - k) / (c + 1)) ≤ ((c + 1) * T) ^ k)

theorem endOK_spec {k : ℕ} {c T : ℚ} (h : endOK k c T = true) (c0 : 0 < c) (T0 : 0 < T) :
    Real.log (501 / 1000) + Real.log (Real.Gamma (k + 1)) ≤ k * Real.log ((c + 1) * T) + c * (k - c) / (c + 1) := by
  simp only [endOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have e := exp_le_expU h.1
  have h2 := (Rat.cast_le (K := ℝ)).2 h.2
  push_cast at h2 e
  have c0' : (0 : ℝ) < c := by exact_mod_cast c0
  have T0' : (0 : ℝ) < T := by exact_mod_cast T0
  have f0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h3 := (mul_le_mul_of_nonneg_left e (by positivity : (0 : ℝ) ≤ 501 / 1000 * k.factorial)).trans h2
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp, Real.log_mul (by norm_num) f0.ne', Real.log_pow] at h4
  rw [Real.Gamma_nat_eq_factorial]
  have : (c : ℝ) * (k - c) / (c + 1) = -(c * (c - k) / (c + 1)) := by ring
  linarith only [h4, this]

theorem pOf_unit {n : ℕ} {c T : ℚ} (h0 : endOK n c T = true) (h1 : endOK (n + 1) c T = true) (c0 : 0 < c) (T0 : 0 < T) (n0 : 0 < n) {a : ℝ}
    (ha : (n : ℝ) ≤ a) (ha1 : a ≤ n + 1) : 501 / 1000 ≤ pOf a T := by
  have k0 := endOK_spec h0 c0 T0
  have k1 := endOK_spec h1 c0 T0
  have c0' : (0 : ℝ) < c := by exact_mod_cast c0
  have T0' : (0 : ℝ) < T := by exact_mod_cast T0
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have a0 : 0 < a := n0'.trans_le ha
  have C := Real.convexOn_log_Gamma.2 (show (n : ℝ) + 1 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; positivity)
    (show ((n + 1 : ℕ) : ℝ) + 1 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; positivity)
    (show 0 ≤ (n : ℝ) + 1 - a by linarith only [ha1]) (show 0 ≤ a - n by linarith only [ha]) (by ring)
  simp only [smul_eq_mul, Function.comp] at C
  rw [show ((n : ℝ) + 1 - a) * (n + 1) + (a - n) * (((n + 1 : ℕ) : ℝ) + 1) = a + 1 by push_cast; ring] at C
  have m0 := mul_le_mul_of_nonneg_left k0 (by linarith only [ha1] : 0 ≤ n + 1 - a)
  have m1 := mul_le_mul_of_nonneg_left k1 (by linarith only [ha] : 0 ≤ a - n)
  have e : ((n : ℝ) + 1 - a) * (n * Real.log ((c + 1) * T) + c * (n - c) / (c + 1)) +
      (a - n) * (((n + 1 : ℕ) : ℝ) * Real.log ((c + 1) * T) + c * (((n + 1 : ℕ) : ℝ) - c) / (c + 1)) =
      a * Real.log ((c + 1) * T) + c * (a - c) / (c + 1) := by push_cast; ring
  -- the tangent
  have t1 : a * Real.log ((c + 1) * T) + c * (a - c) / (c + 1) ≤ a * Real.log ((a + 1) * T) := by
    have l := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (a + 1) / ((c : ℝ) + 1))
    have e1 : Real.log ((a + 1) * T) = Real.log ((c + 1) * T) + Real.log ((a + 1) / (c + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have l2 := mul_le_mul_of_nonneg_left l a0.le
    have e2 : a * (1 - ((a + 1) / ((c : ℝ) + 1))⁻¹) - c * (a - c) / (c + 1) = (a - c) ^ 2 / ((a + 1) * (c + 1)) := by field_simp; ring
    have e3 : 0 ≤ (a - c) ^ 2 / ((a + 1) * ((c : ℝ) + 1)) := by positivity
    rw [e1, mul_add]; linarith only [l2, e2, e3]
  have fin : Real.log (501 / 1000) ≤ a * Real.log ((a + 1) * T) - Real.log (Real.Gamma (a + 1)) := by linarith only [C, m0, m1, e, t1]
  rw [pOf_exp a0 T0', ← Real.log_le_iff_le_exp (by norm_num)]; exact fin

theorem pOf_T1 {a : ℝ} (h0 : 1 ≤ a) (h1 : a ≤ 2) : 501 / 1000 ≤ pOf a (43 / 128) := by
  have := pOf_unit (n := 1) (c := 2) (T := 43 / 128) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; exact h0) (by push_cast; linarith only [h1])
  push_cast at this; exact this

theorem pOf_T2 {a : ℝ} (h0 : 2 ≤ a) (h1 : a ≤ 4) : 501 / 1000 ≤ pOf a (3 / 8) := by
  rcases le_total a 3 with h | h
  · have := pOf_unit (n := 2) (c := 14 / 5) (T := 3 / 8) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
      (by push_cast; exact h0) (by push_cast; linarith only [h])
    push_cast at this; exact this
  · have := pOf_unit (n := 3) (c := 15 / 4) (T := 3 / 8) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
      (by push_cast; exact h) (by push_cast; linarith only [h1])
    push_cast at this; exact this

private theorem ends3 : ((List.range 8).all fun k => endOK (k + 4) (k + 23 / 5) (6335 / 16384) && endOK (k + 4 + 1) (k + 23 / 5) (6335 / 16384)) = true := by decide +kernel
private theorem ends5 : ((List.range 4).all fun k => endOK (k + 12) (k + 251 / 20) (197 / 512) && endOK (k + 12 + 1) (k + 251 / 20) (197 / 512)) = true := by
  decide +kernel

/-- Just below the end 99/256 of the pieces, where the program's scaled argument is within `[-1, 1]`. -/
theorem pOf_T3 {a : ℝ} (h0 : 4 ≤ a) (h1 : a ≤ 12) : 501 / 1000 ≤ pOf a (6335 / 16384) := by
  have key : ∀ k : ℕ, k < 8 → (k : ℝ) + 4 ≤ a → a ≤ k + 5 → 501 / 1000 ≤ pOf a (6335 / 16384) := fun k hk l u => by
    have e := List.all_eq_true.1 ends3 k (List.mem_range.2 hk)
    rw [Bool.and_eq_true] at e
    have := pOf_unit e.1 e.2 (by positivity) (by norm_num) (by omega) (a := a) (by push_cast; exact l) (by push_cast; linarith only [u])
    push_cast at this; exact this
  obtain ⟨m0, m1⟩ := And.intro (Nat.floor_le (by linarith only [h0] : 0 ≤ a - 4)) (Nat.lt_floor_add_one (a - 4))
  rcases lt_or_ge (⌊a - 4⌋₊) 8 with h | h
  · exact key _ h (by linarith only [m0]) (by linarith only [m1])
  · have : (8 : ℝ) ≤ ⌊a - 4⌋₊ := by exact_mod_cast h
    exact key 7 (by norm_num) (by push_cast; linarith only [this, m0]) (by push_cast; linarith only [h1])

theorem pOf_T5 {a : ℝ} (h0 : 12 ≤ a) (h1 : a ≤ 16) : 501 / 1000 ≤ pOf a (197 / 512) := by
  have key : ∀ k : ℕ, k < 4 → (k : ℝ) + 12 ≤ a → a ≤ k + 13 → 501 / 1000 ≤ pOf a (197 / 512) := fun k hk l u => by
    have e := List.all_eq_true.1 ends5 k (List.mem_range.2 hk)
    rw [Bool.and_eq_true] at e
    have := pOf_unit e.1 e.2 (by positivity) (by norm_num) (by omega) (a := a) (by push_cast; exact l) (by push_cast; linarith only [u])
    push_cast at this; exact this
  obtain ⟨m0, m1⟩ := And.intro (Nat.floor_le (by linarith only [h0] : 0 ≤ a - 12)) (Nat.lt_floor_add_one (a - 12))
  rcases lt_or_ge (⌊a - 12⌋₊) 4 with h | h
  · exact key _ h (by linarith only [m0]) (by linarith only [m1])
  · have : (4 : ℝ) ≤ ⌊a - 12⌋₊ := by exact_mod_cast h
    exact key 3 (by norm_num) (by push_cast; linarith only [this, m0]) (by push_cast; linarith only [h1])

/-! ## `a ≤ 1` -/

open F32.Data in
/-- The program's `φ`, `Q(a, a+1)/a` about. -/
noncomputable def phi (a : ℝ) : ℝ := (dq wPhi2 * a + dq wPhi1) * a + dq wPhi0

open F32.Data in
/-- `(2 + a)·(φ(a) - 1/1000 - 0.792 - L(a) - 2^-32) + 2·a`. -/
def q0 : List ℚ := padd (pmul [2, 1] (padd [dq wPhi0 - 1 / 1000 - 99 / 125 - 1 / 2 ^ 32, dq wPhi1, dq wPhi2] (psmul (-1) (plin 2 (-1) (lgW0.map dq))))) [0, 2]

private theorem q0_ok : pbnd (padd q0 [-(3 / 100)]) 0 (1 / 64) 64 ≤ 3 / 100 := by decide +kernel

theorem pOf_T0 {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) : 1 - a * (phi a - 1 / 1000) ≤ pOf a (29 / 64) := by
  have L := (abs_le.1 (lg_row0 h0 h1)).1
  have k := abs_pv_le_pbnd (padd q0 [-(3 / 100)]) (w := 1 / 64) (by norm_num) 64 0 (s := a) (by simpa using h0.le) (by push_cast; linarith only [h1])
  have k2 := (abs_le.1 (k.trans ((Rat.cast_le (K := ℝ)).2 q0_ok))).1
  rw [pv_padd, q0, pv_padd, pv_pmul, pv_padd, pv_psmul, pv_plin] at k2
  simp only [pv_cons, pv_nil] at k2
  push_cast at k2 L
  rw [show (2 : ℝ) * a + -1 = 2 * a - 1 by ring] at k2
  have T : -(99 / 125 : ℝ) ≤ Real.log (29 / 64) := by
    rw [show (29 / 64 : ℝ) = (64 / 29)⁻¹ by norm_num, Real.log_inv, neg_le_neg_iff, Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have g : 2 * a / (a + 2) ≤ Real.log (a + 1) := by
    have := Real.le_log_one_add_of_nonneg h0.le
    rwa [add_comm 1 a] at this
  have g2 : 2 * a / (a + 2) * (2 + a) = 2 * a := by field_simp; ring
  rw [pOf_exp h0 (by norm_num), Real.log_mul (by positivity) (by norm_num)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  set Λ := Real.log (Real.Gamma (a + 1)) / a with hΛ
  have eΛ : Real.log (Real.Gamma (a + 1)) = a * Λ := by rw [hΛ]; field_simp
  rw [eΛ]
  have main : 0 ≤ Real.log (a + 1) + Real.log (29 / 64) - Λ + (phi a - 1 / 1000) := by
    refine nonneg_of_mul_nonneg_left (b := 2 + a) ?_ (by positivity)
    have g3 := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ 2 + a)
    have T3 := mul_le_mul_of_nonneg_right T (by positivity : 0 ≤ 2 + a)
    have L3 := mul_le_mul_of_nonneg_right L (by positivity : 0 ≤ 2 + a)
    have a2 : 0 < 2 + a := by positivity
    rw [phi]
    rw [g2] at g3
    linarith only [g3, T3, L3, k2, a2]
  have := mul_nonneg h0.le main
  linarith only [this]

end Mathri.Special.GammaIncInv
