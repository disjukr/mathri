/-
The asymptotic series of the modified Bessel functions as polynomials in `t = 1/a` with rational coefficients: with
`c(i, k) = b_k·(2(k + i) - 1)!!·2^i/4^(k + i)` (`cq`),

    √a·a^i·lapI 0 i a = (2π)^(-1/2)·Σ_{k<N} c(i, k)·t^k      (`asyI`)
    √a·a^i·lapK 0 i a = (π/2)^(1/2)·Σ_{k<N} (-1)^k·c(i, k)·t^k      (`asyK`)

with bounds of the rest, and the combinations of them that are `e^(-a)·I_n(a)` and `e^a·K_n(a)` (`gI`, `gK'`; three times
the first for `n = 2`): `farI`, `farK`.
-/
module

public import Mathri.Special.BesselI.Far
public import Mathri.Special.BesselK.Far
public import Mathri.Real.ListPoly
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselI

open Finset Mathri.Real Mathri.Special.SqrtSer Mathri.Special.BesselK

/-! ## The coefficients -/

/-- `b_k`. -/
def binQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => binQ k * ((2 * k + 1) / (2 * k + 2))

/-- `(2k - 1)!!`. -/
def dfQ : ℕ → ℕ
  | 0 => 1
  | k + 1 => dfQ k * (2 * k + 1)

theorem binQ_cast (k : ℕ) : (binQ k : ℝ) = bin k := by
  induction k with
  | zero => simp [binQ, bin]
  | succ k ih => rw [binQ, bin, ← ih]; push_cast; rfl

theorem dfQ_cast (k : ℕ) : (dfQ k : ℝ) = dfac k := by
  induction k with
  | zero => simp [dfQ, dfac]
  | succ k ih => rw [dfQ, dfac, ← ih]; push_cast; rfl

/-- `c(i, k)`. -/
def cq (i k : ℕ) : ℚ := binQ k * dfQ (k + i) * 2 ^ i / 4 ^ (k + i)

theorem cq_cast (i k : ℕ) : (cq i k : ℝ) = bin k * dfac (k + i) * 2 ^ i / 4 ^ (k + i) := by
  rw [cq]; push_cast; rw [binQ_cast, dfQ_cast]

/-- `Σ_{k<N} s^k·c(i, k)·t^k`. -/
def aL (s : ℚ) (i N : ℕ) : List ℚ := (List.range N).map fun k => s ^ k * cq i k

theorem pv_aL (s : ℚ) (i N : ℕ) (t : ℝ) : pv (aL s i N) t = ∑ k ∈ range N, (s : ℝ) ^ k * cq i k * t ^ k := by
  rw [aL, pv_map_range]
  exact sum_congr rfl fun k _ => by push_cast; ring

/-! ## The series -/

theorem kapI : √(Real.pi / 2) / Real.pi = (√(2 * Real.pi))⁻¹ := by
  have h : √(Real.pi / 2) * √(2 * Real.pi) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity), show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring,
      Real.sqrt_sq Real.pi_pos.le]
  have h2 : √(2 * Real.pi) ≠ 0 := by positivity
  have := Real.pi_ne_zero
  rw [div_eq_iff this, eq_comm, inv_mul_eq_iff_eq_mul₀ h2, mul_comm]; exact h.symm

private theorem term_eq {a : ℝ} (ha : 0 < a) (i k : ℕ) :
    2 ^ i * a ^ i * (bin k * (gM (k + i) / (4 * a) ^ (k + i))) = √(Real.pi / 2) * (cq i k * (1 / a) ^ k) := by
  rw [cq_cast, gM_eq, mul_pow, pow_add a, one_div, inv_pow]
  have : a ≠ 0 := ha.ne'
  field_simp

theorem asyI {a : ℝ} (ha : 0 < a) (i : ℕ) {N : ℕ} (hN : 0 < N) :
    |√a * (a ^ i * lapI 0 i a) - (√(2 * Real.pi))⁻¹ * pv (aL 1 i N) (1 / a)| ≤
      (8 + N) * ((√(2 * Real.pi))⁻¹ * (cq i N * (1 / a) ^ N) / bin N) + 2 ^ i * a ^ i * (√a * Real.exp (-(7 / 4 * a))) := by
  have h := mul_le_mul_of_nonneg_left (lapI_ser ha i hN) (by positivity : 0 ≤ 2 ^ i * a ^ i / Real.pi)
  have hpi := Real.pi_pos
  rw [← abs_of_nonneg (by positivity : 0 ≤ 2 ^ i * a ^ i / Real.pi), ← abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 ^ i * a ^ i / Real.pi)] at h
  have e1 : 2 ^ i * a ^ i / Real.pi * (√a * (Real.pi * lapI 0 i a / 2 ^ i) -
      ∑ k ∈ range N, bin k * (gM (k + i) / (4 * a) ^ (k + i))) =
      √a * (a ^ i * lapI 0 i a) - (√(2 * Real.pi))⁻¹ * pv (aL 1 i N) (1 / a) := by
    rw [mul_sub, pv_aL, ← kapI, mul_sum, mul_sum]
    congr 1
    · field_simp
    · refine sum_congr rfl fun k _ => ?_
      have := term_eq ha i k
      rw [div_mul_eq_mul_div, this]; push_cast; ring
  rw [e1] at h
  refine h.trans (le_trans ?_ (le_of_eq (add_comm _ _)))
  rw [mul_add, add_comm]
  refine add_le_add (le_of_eq (by field_simp)) ?_
  have hb := bin_pos N
  have hb1 := bin_le_one N
  have hg : 0 ≤ gM (N + i) / (4 * a) ^ (N + i) := by
    rw [gM_eq]; exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (dfac_pos _).le) (by positivity)
  have e2 : (8 + (N : ℝ)) * ((√(2 * Real.pi))⁻¹ * (cq i N * (1 / a) ^ N) / bin N) =
      2 ^ i * a ^ i / Real.pi * ((8 + N) * (gM (N + i) / (4 * a) ^ (N + i))) := by
    have := term_eq ha i N
    rw [← kapI, div_mul_eq_mul_div, ← this]
    have := (bin_pos N).ne'
    field_simp
  rw [e2]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hg) (by positivity)
  linarith only [hb1]

theorem asyK {a : ℝ} (ha : 0 < a) (i : ℕ) {N : ℕ} (hN : 0 < N) :
    |√a * (a ^ i * lapK 0 i a) - √(Real.pi / 2) * pv (aL (-1) i N) (1 / a)| ≤
      √(Real.pi / 2) * (cq i N * (1 / a) ^ N) := by
  have h := mul_le_mul_of_nonneg_left (lapK_ser ha i hN) (by positivity : 0 ≤ 2 ^ i * a ^ i)
  rw [← abs_of_nonneg (by positivity : 0 ≤ 2 ^ i * a ^ i), ← abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 ^ i * a ^ i)] at h
  have e1 : 2 ^ i * a ^ i * (√a * (lapK 0 i a / 2 ^ i) -
      ∑ k ∈ range N, (-1) ^ k * bin k * (gM (k + i) / (4 * a) ^ (k + i))) =
      √a * (a ^ i * lapK 0 i a) - √(Real.pi / 2) * pv (aL (-1) i N) (1 / a) := by
    rw [mul_sub, pv_aL, mul_sum, mul_sum]
    congr 1
    · field_simp
    · refine sum_congr rfl fun k _ => ?_
      have := term_eq ha i k
      rw [show 2 ^ i * a ^ i * ((-1) ^ k * bin k * (gM (k + i) / (4 * a) ^ (k + i))) =
        (-1) ^ k * (2 ^ i * a ^ i * (bin k * (gM (k + i) / (4 * a) ^ (k + i)))) by ring, this]
      push_cast; ring
  rw [e1, term_eq ha i N] at h
  exact h

/-! ## The rest from `A` on -/

theorem exp_tail {A a : ℝ} (hA : 5 ≤ A) (ha : A ≤ a) :
    a ^ 5 * Real.exp (-(7 / 4 * a)) ≤ A ^ 5 * Real.exp (-(7 / 4 * A)) := by
  have hA0 : 0 < A := by linarith only [hA]
  have ha0 : 0 < a := by linarith only [hA, ha]
  have h1 : a / A ≤ Real.exp (a / A - 1) := by have := Real.add_one_le_exp (a / A - 1); linarith only [this]
  have h2 := pow_le_pow_left₀ (by positivity) h1 5
  rw [← Real.exp_nat_mul, div_pow, div_le_iff₀ (by positivity)] at h2
  have h3 : ((5 : ℕ) : ℝ) * (a / A - 1) ≤ 7 / 4 * a - 7 / 4 * A := by
    rw [show a / A - 1 = (a - A) / A by field_simp, ← mul_div_assoc, div_le_iff₀ hA0]
    push_cast; nlinarith only [hA, ha]
  have h4 := mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h3) (by positivity)))
    (Real.exp_pos (-(7 / 4 * a))).le
  refine h4.trans (le_of_eq ?_)
  rw [mul_assoc, mul_comm (A ^ 5), ← mul_assoc, ← Real.exp_add, mul_comm]
  congr 2; ring

/-- `t·p`. -/
def sh (p : List ℚ) : List ℚ := 0 :: p

theorem pv_sh (p : List ℚ) (t : ℝ) : pv (sh p) t = t * pv p t := by rw [sh, pv_cons, Rat.cast_zero, zero_add]

/-- `m·√(2πa)·e^(-a)·I_n(a)`, `m = 1`, `1`, `3`. -/
def gI (N : ℕ) : ℕ → List ℚ
  | 0 => aL 1 0 N
  | 1 => padd (psmul 2 (aL 1 1 N)) (psmul (-1) (sh (aL 1 2 N)))
  | _ => padd (psmul 4 (aL 1 2 N)) (padd (psmul (-4) (sh (aL 1 3 N))) (sh (sh (aL 1 4 N))))

/-- `√(2a/π)·e^a·K_n(a)`. -/
def gK' (N : ℕ) : ℕ → List ℚ
  | 0 => aL (-1) 0 N
  | 1 => padd (aL (-1) 0 N) (sh (aL (-1) 1 N))
  | _ => padd (aL (-1) 0 N) (padd (psmul 4 (sh (aL (-1) 1 N))) (psmul 2 (sh (sh (aL (-1) 2 N)))))

/-- `1` or `3`. -/
def mI (n : ℕ) : ℕ := if n = 2 then 3 else 1

theorem combI {a T κ : ℝ} {N : ℕ} {e : ℕ → ℝ} (ha : 0 < a) (hT : 1 / a ≤ T)
    (h : ∀ i ≤ 4, |√a * (a ^ i * lapI 0 i a) - κ * pv (aL 1 i N) (1 / a)| ≤ e i) {n : ℕ} (hn : n ≤ 2) :
    |mI n * (√a * (a ^ n * lapI n 0 a)) - κ * pv (gI N n) (1 / a)| ≤
      if n = 0 then e 0 else if n = 1 then 2 * e 1 + T * e 2 else 4 * e 2 + 4 * (T * e 3) + T * (T * e 4) := by
  have t0 : 0 < 1 / a := by positivity
  have hta : 1 / a * a = 1 := by field_simp
  have T0 : 0 ≤ T := t0.le.trans hT
  have e0 := fun i hi => (abs_nonneg _).trans (h i hi)
  generalize 1 / a = t at *
  have sc : ∀ {d E : ℝ}, |d| ≤ E → |t * d| ≤ T * E := fun {d E} hd => by
    rw [abs_mul, abs_of_pos t0]; exact mul_le_mul hT hd (abs_nonneg _) T0
  interval_cases n
  · simp only [mI, gI, ite_true]
    have := h 0 (by norm_num)
    norm_num at this ⊢; exact this
  · have h1 := h 1 (by norm_num)
    have h2 := sc (h 2 (by norm_num))
    simp only [mI, gI, pv_padd, pv_psmul, pv_sh]
    rw [lapI_one_mom]
    norm_num
    rw [show √a * (a * (2 * lapI 0 1 a - lapI 0 2 a)) - κ * (2 * pv (aL 1 1 N) t + -(t * pv (aL 1 2 N) t)) =
      2 * (√a * (a ^ 1 * lapI 0 1 a) - κ * pv (aL 1 1 N) t) - t * (√a * (a ^ 2 * lapI 0 2 a) - κ * pv (aL 1 2 N) t) by
        linear_combination √a * a * lapI 0 2 a * hta]
    refine (abs_sub _ _).trans (add_le_add ?_ h2)
    rw [abs_mul, abs_two]; linarith only [h1]
  · have h2 := h 2 (by norm_num)
    have h3 := sc (h 3 (by norm_num))
    have h4 := sc (sc (h 4 (by norm_num)))
    simp only [mI, gI, pv_padd, pv_psmul, pv_sh]
    rw [lapI_two_mom]
    norm_num
    rw [show 3 * (√a * (a ^ 2 * ((4 * lapI 0 2 a - 4 * lapI 0 3 a + lapI 0 4 a) / 3))) -
        κ * (4 * pv (aL 1 2 N) t + (-(4 * (t * pv (aL 1 3 N) t)) + t * (t * pv (aL 1 4 N) t))) =
      4 * (√a * (a ^ 2 * lapI 0 2 a) - κ * pv (aL 1 2 N) t) -
        4 * (t * (√a * (a ^ 3 * lapI 0 3 a) - κ * pv (aL 1 3 N) t)) +
        t * (t * (√a * (a ^ 4 * lapI 0 4 a) - κ * pv (aL 1 4 N) t)) by
        linear_combination (4 * √a * a ^ 2 * lapI 0 3 a - √a * a ^ 2 * lapI 0 4 a * (t * a + 1)) * hta]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) h4)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [h2]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [h3]

theorem combK {a T κ : ℝ} {N : ℕ} {e : ℕ → ℝ} (ha : 0 < a) (hT : 1 / a ≤ T)
    (h : ∀ i ≤ 2, |√a * (a ^ i * lapK 0 i a) - κ * pv (aL (-1) i N) (1 / a)| ≤ e i) {n : ℕ} (hn : n ≤ 2) :
    |√a * lapK n 0 a - κ * pv (gK' N n) (1 / a)| ≤
      if n = 0 then e 0 else if n = 1 then e 0 + T * e 1 else e 0 + 4 * (T * e 1) + 2 * (T * (T * e 2)) := by
  have t0 : 0 < 1 / a := by positivity
  have hta : 1 / a * a = 1 := by field_simp
  have T0 : 0 ≤ T := t0.le.trans hT
  generalize 1 / a = t at *
  have sc : ∀ {d E : ℝ}, |d| ≤ E → |t * d| ≤ T * E := fun {d E} hd => by
    rw [abs_mul, abs_of_pos t0]; exact mul_le_mul hT hd (abs_nonneg _) T0
  have h0 := h 0 (by norm_num)
  have h1 := sc (h 1 (by norm_num))
  interval_cases n
  · simp only [gK', ite_true]
    norm_num at h0 ⊢; exact h0
  · simp only [gK', pv_padd, pv_sh]
    rw [lapK_one ha]
    norm_num
    rw [show √a * (lapK 0 0 a + lapK 0 1 a) - κ * (pv (aL (-1) 0 N) t + t * pv (aL (-1) 1 N) t) =
      (√a * (a ^ 0 * lapK 0 0 a) - κ * pv (aL (-1) 0 N) t) + t * (√a * (a ^ 1 * lapK 0 1 a) - κ * pv (aL (-1) 1 N) t) by
        linear_combination -(√a * lapK 0 1 a) * hta]
    exact (abs_add_le _ _).trans (add_le_add h0 h1)
  · have h2 := sc (sc (h 2 (by norm_num)))
    simp only [gK', pv_padd, pv_psmul, pv_sh]
    rw [lapK_two ha]
    norm_num
    rw [show √a * (lapK 0 0 a + 4 * lapK 0 1 a + 2 * lapK 0 2 a) -
        κ * (pv (aL (-1) 0 N) t + (4 * (t * pv (aL (-1) 1 N) t) + 2 * (t * (t * pv (aL (-1) 2 N) t)))) =
      (√a * (a ^ 0 * lapK 0 0 a) - κ * pv (aL (-1) 0 N) t) +
        4 * (t * (√a * (a ^ 1 * lapK 0 1 a) - κ * pv (aL (-1) 1 N) t)) +
        2 * (t * (t * (√a * (a ^ 2 * lapK 0 2 a) - κ * pv (aL (-1) 2 N) t))) by
        linear_combination (-(4 * √a * lapK 0 1 a) - 2 * √a * lapK 0 2 a * (t * a + 1)) * hta]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 ?_)) ?_)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [h1]
    · rw [abs_mul, abs_two]; linarith only [h2]

end Mathri.Special.BesselI
