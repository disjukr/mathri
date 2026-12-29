/-
`J_ν` and `Y_ν`, `ν ≤ 1`, at a large `x` as an amplitude and a phase: with `y = 1/x`, `A = √(2/(πx))` and
`θ = x + φ - (2ν + 1)π/4`,

    J_ν(x) ≈ A·β·cos θ,   Y_ν(x) ≈ A·β·sin θ

for any polynomials `φ(y)`, `β(y)` that match the asymptotic series.

* `hF_ser`: the integral `hF ν x` of `Mathri.Special.BesselJ.Cont` over `√(π/2)` is `Σ_{k<N} r_k·(-iy)^k` within `e_N·y^N`;
* `amp_phase`: the values from the real and the imaginary part of that sum times `e^(-iφ)`;
* `asyOK`, `asyOK_spec`: the check of `φ` and `β` for `0 ≤ y ≤ Y`, by integer polynomials.
-/
module

public import Mathri.Special.BesselJ.Cont
public import Mathri.Special.Real.PolyIv
public import Mathri.Special.BesselJ.Phase
public import Mathri.Special.F64.LogRow
import Mathri.Sin.F32.CR.Poly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Special.BesselJ

open Complex Finset Mathri.Special.SqrtSer Mathri.Real Mathri.Poly Mathri.Special.F64.LogRow

/-! ## The series -/

/-- `bin k·(2k - 1)!!/4^k`. -/
def bQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => bQ k * ((2 * k + 1) * (2 * k + 1) / (8 * (k + 1)))

theorem bQ_cast (k : ℕ) : (bQ k : ℝ) * 4 ^ k = bin k * dfac k := by
  induction k with
  | zero => simp [bQ, bin, dfac]
  | succ k ih =>
    rw [bQ, bin, dfac, pow_succ]; push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show bin k * ((2 * k + 1) / (2 * k + 2)) * (dfac k * (2 * k + 1)) =
      bin k * dfac k * ((2 * (k : ℝ) + 1) * (2 * k + 1) / (2 * k + 2)) by ring, ← ih]
    field_simp; ring

/-- `r_k`. -/
def rQ (ν k : ℕ) : ℚ := if ν = 0 then bQ k else bQ k * ((2 * k + 1) / (1 - 2 * k))

/-- `e_N`. -/
def eQ (ν N : ℕ) : ℚ := if ν = 0 then bQ N else bQ N * (1 + 4 * N / (2 * N - 1))

/-- `√(π/2)`. -/
noncomputable def kap : ℝ := √(Real.pi / 2)

theorem kap_pos : 0 < kap := Real.sqrt_pos.2 (by positivity)

private theorem term0 (a : ℂ) (k : ℕ) :
    (bin k : ℂ) * a ^ k * gM k = kap * (((bQ k : ℚ) : ℝ) * (4 * a) ^ k) := by
  have h := congrArg (fun t : ℝ => (t : ℂ)) (bQ_cast k)
  push_cast at h
  rw [gM_eq, mul_pow, kap]; push_cast
  linear_combination (-(√(Real.pi / 2) : ℂ) * a ^ k) * h

private theorem term1 (a : ℂ) (k : ℕ) :
    2 * a * ((bin k : ℂ) * a ^ k * gM (k + 1)) = kap * (((bQ (k + 1) * (4 * (k + 1) / (2 * k + 1)) : ℚ) : ℝ) * (4 * a) ^ (k + 1)) := by
  have h : bin k * dfac (k + 1) * 2 = (bQ (k + 1) * (4 * (k + 1) / (2 * k + 1)) : ℚ) * 4 ^ (k + 1) := by
    have h1 := bQ_cast (k + 1)
    rw [bin, dfac] at h1
    push_cast
    rw [show (bQ (k + 1) : ℝ) * (4 * (k + 1) / (2 * k + 1)) * 4 ^ (k + 1) =
      (bQ (k + 1) : ℝ) * 4 ^ (k + 1) * (4 * (k + 1) / (2 * k + 1)) by ring, h1, dfac]
    field_simp; ring
  have h := congrArg (fun t : ℝ => (t : ℂ)) h
  push_cast at h
  rw [gM_eq, mul_pow, kap]; push_cast
  linear_combination ((√(Real.pi / 2) : ℂ) * a ^ (k + 1)) * h

theorem hF_ser {ν : ℕ} (hν : ν ≤ 1) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖hF ν x - kap * ∑ k ∈ range (N + 1), ((rQ ν k : ℚ) : ℝ) * (-I * ((1 / x : ℝ) : ℂ)) ^ k‖ ≤
      kap * (eQ ν (N + 1) * (1 / x) ^ (N + 1)) := by
  have ha : 0 < 1 / (4 * x) := by positivity
  have h4 : 4 * (-I * ((1 / (4 * x) : ℝ) : ℂ)) = -I * ((1 / x : ℝ) : ℂ) := by push_cast; field_simp
  have h0 := gF_ser 0 (N + 1) ha
  simp only [add_zero] at h0
  have b0 : bin (N + 1) * (1 / (4 * x)) ^ (N + 1) * gM (N + 1) = kap * (bQ (N + 1) * (1 / x) ^ (N + 1)) := by
    rw [gM_eq, kap, show (1 : ℝ) / x = 4 * (1 / (4 * x)) by field_simp, mul_pow]
    linear_combination (-√(Real.pi / 2) * (1 / (4 * x)) ^ (N + 1)) * bQ_cast (N + 1)
  rw [b0, sum_congr rfl fun k _ => term0 _ k, h4, ← mul_sum] at h0
  interval_cases ν
  · simp only [hF, rQ, eQ, ite_true]; exact h0
  · have h1 := gF_ser 1 N ha
    have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (2 * (I * ((1 / (4 * x) : ℝ) : ℂ))))
    rw [← norm_mul, mul_sub, mul_sum] at h2
    have e1 : ∀ k ∈ range N, 2 * (I * ((1 / (4 * x) : ℝ) : ℂ)) * ((bin k : ℂ) * (-I * ((1 / (4 * x) : ℝ) : ℂ)) ^ k * gM (k + 1)) =
        -(kap * (((bQ (k + 1) * (4 * (k + 1) / (2 * k + 1)) : ℚ) : ℝ) * (-I * ((1 / x : ℝ) : ℂ)) ^ (k + 1))) := fun k _ => by
      rw [← h4, ← term1]; ring
    rw [sum_congr rfl e1, sum_neg_distrib, ← mul_sum, sub_neg_eq_add] at h2
    have b1 : ‖2 * (I * ((1 / (4 * x) : ℝ) : ℂ))‖ * (bin N * (1 / (4 * x)) ^ N * gM (N + 1)) =
        kap * (bQ (N + 1) * (4 * (N + 1) / (2 * N + 1)) * (1 / x) ^ (N + 1)) := by
      have h := term1 ((1 / (4 * x) : ℝ) : ℂ) N
      rw [show (4 : ℂ) * ((1 / (4 * x) : ℝ) : ℂ) = ((1 / x : ℝ) : ℂ) by push_cast; field_simp] at h
      have h : 2 * (1 / (4 * x)) * (bin N * (1 / (4 * x)) ^ N * gM (N + 1)) =
          kap * (((bQ (N + 1) * (4 * (N + 1) / (2 * N + 1)) : ℚ) : ℝ) * (1 / x) ^ (N + 1)) := by exact_mod_cast h
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg ha.le, Complex.norm_two, h]
      push_cast; ring
    rw [b1] at h2
    simp only [hF, rQ, eQ, one_ne_zero, ite_false]
    have e2 : ∑ k ∈ range (N + 1), ((bQ k * ((2 * k + 1) / (1 - 2 * k)) : ℚ) : ℝ) * (-I * ((1 / x : ℝ) : ℂ)) ^ k =
        ∑ k ∈ range (N + 1), ((bQ k : ℚ) : ℝ) * (-I * ((1 / x : ℝ) : ℂ)) ^ k -
          ∑ k ∈ range N, ((bQ (k + 1) * (4 * (k + 1) / (2 * k + 1)) : ℚ) : ℝ) * (-I * ((1 / x : ℝ) : ℂ)) ^ (k + 1) := by
      rw [sum_range_succ', sum_range_succ' (fun k => ((bQ k : ℚ) : ℝ) * (-I * ((1 / x : ℝ) : ℂ)) ^ k), add_sub_right_comm,
        ← sum_sub_distrib]
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        rw [← sub_mul]; congr 1
        have hk : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
        have : bQ (k + 1) * ((2 * ((k + 1 : ℕ) : ℚ) + 1) / (1 - 2 * ((k + 1 : ℕ) : ℚ))) =
            bQ (k + 1) - bQ (k + 1) * (4 * (k + 1) / (2 * k + 1)) := by
          push_cast
          rw [show (1 : ℚ) - 2 * (k + 1) = -(2 * k + 1) by ring]; field_simp; ring
        rw [this]; push_cast; ring
      · simp
    rw [e2, mul_sub]
    refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans ((add_le_add h0 h2).trans (le_of_eq ?_)))
    · congr 1; ring
    · push_cast
      rw [show 2 * ((N : ℝ) + 1) - 1 = 2 * N + 1 by ring]; ring

/-! ## Amplitude and phase -/

theorem amp_phase {ν : ℕ} (hν : ν ≤ 1) {x : ℝ} (hx : 0 < x) {φ β u v e₁ e₂ δ : ℝ}
    (hm : ‖hF ν x - kap * ((u + v * I) * exp (φ * I))‖ ≤ kap * δ) (hu : |u - β| ≤ e₁) (hv : |v| ≤ e₂) :
    |jR ν x - √(2 / (Real.pi * x)) * (β * Real.cos (x + φ - (2 * ν + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (e₁ * |Real.cos (x + φ - (2 * ν + 1) * Real.pi / 4)| + (e₂ + δ)) ∧
      |yR ν x - √(2 / (Real.pi * x)) * (β * Real.sin (x + φ - (2 * ν + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (e₁ * |Real.sin (x + φ - (2 * ν + 1) * Real.pi / 4)| + (e₂ + δ)) := by
  set A := √(2 / (Real.pi * x)) with hA
  have hA0 : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.2 hx
  have eA : 2 / (Real.pi * √x) * kap = A := by
    have h : (2 / (Real.pi * √x) * √(Real.pi / 2)) ^ 2 = 2 / (Real.pi * x) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity)]; field_simp
    rw [hA, kap, ← h, Real.sqrt_sq (by positivity)]
  set χ := x - (2 * ν + 1) * Real.pi / 4 with hχ
  have eθ : x + φ - (2 * ν + 1) * Real.pi / 4 = χ + φ := by rw [hχ]; ring
  rw [eθ]
  set θ := χ + φ
  have h := jy_eq hν hx
  rw [← hχ] at h
  have e : (jR ν x : ℂ) + yR ν x * I - A * ((u + v * I) * exp (θ * I)) =
      2 / (Real.pi * √x) * exp (χ * I) * (hF ν x - kap * ((u + v * I) * exp (φ * I))) := by
    rw [h, ← eA, show ((θ : ℝ) : ℂ) * I = χ * I + φ * I by simp only [θ]; push_cast; ring, exp_add]
    push_cast; ring
  have hN : ‖(jR ν x : ℂ) + yR ν x * I - A * ((u + v * I) * exp (θ * I))‖ ≤ A * δ := by
    rw [e, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
    have : ‖(2 : ℂ) / (Real.pi * √x)‖ = 2 / (Real.pi * √x) := by
      rw [show (2 : ℂ) / (Real.pi * √x) = ((2 / (Real.pi * √x) : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
    rw [this, ← eA, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have key : (jR ν x : ℂ) + yR ν x * I - A * ((u + v * I) * exp (θ * I)) =
      ((jR ν x - A * (u * Real.cos θ - v * Real.sin θ) : ℝ) : ℂ) + ((yR ν x - A * (u * Real.sin θ + v * Real.cos θ) : ℝ) : ℂ) * I := by
    rw [exp_mul_I]; push_cast
    linear_combination (-(A : ℂ) * v * sin (θ : ℂ)) * I_mul_I
  rw [key] at hN
  have fin : ∀ F a b : ℝ, |F| ≤ A * δ → |b| ≤ 1 → |F + A * ((u - β) * a + v * b)| ≤ A * (e₁ * |a| + (e₂ + δ)) := fun F a b hF hb => by
    have k1 : |(u - β) * a + v * b| ≤ e₁ * |a| + e₂ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
      · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hv
    have k2 := mul_le_mul_of_nonneg_left k1 hA0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul A, abs_of_pos hA0]; linarith only [hF, k2]
  constructor
  · have hr := (abs_re_le_norm _).trans hN
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_self, add_zero] at hr
    refine le_trans (le_of_eq (congrArg abs ?_)) (fin _ (Real.cos θ) (-Real.sin θ) hr (by rw [abs_neg]; exact Real.abs_sin_le_one θ))
    ring
  · have hi := (abs_im_le_norm _).trans hN
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add, add_zero] at hi
    refine le_trans (le_of_eq (congrArg abs ?_)) (fin _ (Real.sin θ) (Real.cos θ) hi (Real.abs_cos_le_one θ))
    ring

/-! ## The check -/

/-- The real and minus the imaginary part of `(-i)^k`. -/
def pq : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (-(pq k).2, (pq k).1)

theorem pq_spec (k : ℕ) : (-I) ^ k = ((pq k).1 : ℂ) - (pq k).2 * I := by
  induction k with
  | zero => simp [pq]
  | succ k ih => rw [pow_succ, ih, pq]; push_cast; linear_combination ((pq k).2 : ℂ) * I_mul_I

/-- `2^S·r_k·c_k` for `n` coefficients from the `k`th on. -/
def serL (S ν : ℕ) (c : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, k => (2 ^ S * rQ ν k).num * c k :: serL S ν c n (k + 1)

/-- Whether `2^S·r_k` are integers. -/
def serOK (S ν : ℕ) (N : ℕ) : Bool := (List.range N).all fun k => (2 ^ S * rQ ν k).den = 1

theorem serL_ev {S ν : ℕ} (c : ℕ → ℤ) {N : ℕ} (h : serOK S ν N = true) (y : ℝ) : ∀ n k, k + n ≤ N →
    ev (serL S ν c n k) y = 2 ^ S * ∑ i ∈ range n, ((rQ ν (k + i) : ℚ) : ℝ) * c (k + i) * y ^ i
  | 0, k, _ => by simp [serL, ev]
  | n + 1, k, hk => by
    have h1 := of_decide_eq_true (List.all_eq_true.1 h k (List.mem_range.2 (by omega)))
    have h2 : ((2 ^ S * rQ ν k).num : ℝ) = 2 ^ S * rQ ν k := by
      have := congrArg (Rat.cast (K := ℝ)) ((Rat.den_eq_one_iff _).1 h1)
      push_cast at this; exact this
    have h3 : ∀ i, k + 1 + i = k + (i + 1) := fun i => by ring
    rw [serL, ev, serL_ev c h y n (k + 1) (by omega), sum_range_succ', Int.cast_mul, h2, add_zero, pow_zero, mul_one, mul_add,
      mul_left_comm, mul_sum, add_comm]
    refine congrArg₂ (· + ·) (congrArg _ (sum_congr rfl fun i _ => ?_)) (by ring)
    rw [h3]; ring

theorem ser_split {S ν N : ℕ} (h : serOK S ν N = true) (y : ℝ) :
    ∑ k ∈ range N, ((rQ ν k : ℚ) : ℝ) * (-I * (y : ℂ)) ^ k =
      ((ev (serL S ν (fun k => (pq k).1) N 0) y / 2 ^ S : ℝ) : ℂ) - ((ev (serL S ν (fun k => (pq k).2) N 0) y / 2 ^ S : ℝ) : ℂ) * I := by
  have hS : (2 : ℝ) ^ S ≠ 0 := by positivity
  rw [serL_ev _ h y N 0 (by omega), serL_ev _ h y N 0 (by omega), mul_div_cancel_left₀ _ hS, mul_div_cancel_left₀ _ hS]
  push_cast
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_pow, pq_spec, zero_add]; ring

/-- `y·p(y²)`. -/
def od : List ℤ → List ℤ
  | [] => []
  | c :: p => 0 :: c :: od p

/-- `p(y²)`. -/
def en : List ℤ → List ℤ
  | [] => []
  | c :: p => c :: 0 :: en p

theorem ev_od (y : ℝ) : ∀ p : List ℤ, ev (od p) y = y * ev p (y ^ 2)
  | [] => by simp [od, ev]
  | c :: p => by simp only [od, ev, ev_od y p]; push_cast; ring

theorem ev_en (y : ℝ) : ∀ p : List ℤ, ev (en p) y = ev p (y ^ 2)
  | [] => by simp [en, ev]
  | c :: p => by simp only [en, ev, ev_en y p]; push_cast; ring

/-- `p·q`, with `q` evaluated first. -/
def mulF (p q : List ℤ) : List ℤ := force q fun q => mul p q

@[simp] theorem mulF_eq (p q : List ℤ) : mulF p q = mul p q := by rw [mulF, force_eq]

/-- `5040·M⁷·sin(F/M)` to degree 7, by Horner's scheme in `F2 = F²`. -/
def snL (M : ℤ) (F F2 : List ℤ) : List ℤ :=
  mulF F (add [5040 * M ^ 6] (mulF F2 (add [-840 * M ^ 4] (mulF F2 (add [42 * M ^ 2] (smul (-1) F2))))))

/-- `5040·M⁶·cos(F/M)` to degree 6. -/
def csL (M : ℤ) (F2 : List ℤ) : List ℤ :=
  add [5040 * M ^ 6] (mulF F2 (add [-2520 * M ^ 4] (mulF F2 (add [210 * M ^ 2] (smul (-7) F2)))))

private theorem ev_one (c : ℤ) (y : ℝ) : ev [c] y = c := by simp [ev]

theorem snL_ev {M : ℤ} (hM : (0 : ℝ) < M) (F : List ℤ) (y : ℝ) :
    |ev (snL M F (mul F F)) y - 5040 * M ^ 7 * Real.sin (ev F y / M)| ≤ 5040 * M ^ 7 * (|ev F y / M| ^ 9 / 362880) := by
  have h := mul_le_mul_of_nonneg_left (Mathri.Sin.sin_taylor7 (ev F y / M)) (by positivity : (0 : ℝ) ≤ 5040 * M ^ 7)
  have e : ev (snL M F (mul F F)) y - 5040 * M ^ 7 * Real.sin (ev F y / M) = -(5040 * M ^ 7 * (Real.sin (ev F y / M) -
      (ev F y / M - (ev F y / M) ^ 3 / 6 + (ev F y / M) ^ 5 / 120 - (ev F y / M) ^ 7 / 5040))) := by
    simp only [snL, mulF_eq, ev_mul, ev_add, ev_smul, ev_one]; push_cast; field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5040 * M ^ 7)]; exact h

theorem csL_ev {M : ℤ} (hM : (0 : ℝ) < M) (F : List ℤ) (y : ℝ) :
    |ev (csL M (mul F F)) y - 5040 * M ^ 6 * Real.cos (ev F y / M)| ≤ 5040 * M ^ 6 * (|ev F y / M| ^ 8 / 40320) := by
  have h := mul_le_mul_of_nonneg_left (Mathri.Sin.cos_taylor6 (ev F y / M)) (by positivity : (0 : ℝ) ≤ 5040 * M ^ 6)
  have e : ev (csL M (mul F F)) y - 5040 * M ^ 6 * Real.cos (ev F y / M) = -(5040 * M ^ 6 * (Real.cos (ev F y / M) -
      (1 - (ev F y / M) ^ 2 / 2 + (ev F y / M) ^ 4 / 24 - (ev F y / M) ^ 6 / 720))) := by
    simp only [csL, mulF_eq, ev_mul, ev_add, ev_smul, ev_one]; push_cast; field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5040 * M ^ 6)]; exact h

/-- The coefficients of the even and of the odd powers. -/
def evs : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evs l
def ods : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | _ :: b :: l => b :: ods l

theorem ev_split (y : ℝ) : ∀ l : List ℤ, ev l y = ev (evs l) (y ^ 2) + y * ev (ods l) (y ^ 2)
  | [] => by simp [evs, ods, ev]
  | [a] => by simp [evs, ods, ev]
  | a :: b :: l => by simp only [evs, ods, ev, ev_split y l]; ring

theorem ev_zeros {l : List ℤ} (h : l.all (· = 0) = true) (y : ℝ) : ev l y = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ev, h.1, ih h.2]; simp

theorem ev_take_drop (t : ℝ) : ∀ (k : ℕ) (p : List ℤ), ev p t = ev (p.take k) t + t ^ k * ev (p.drop k) t
  | 0, p => by simp [ev]
  | k + 1, [] => by simp [ev]
  | k + 1, a :: p => by rw [List.take_succ_cons, List.drop_succ_cons, ev, ev, ev_take_drop t k p]; ring

/-- `supIv` for `t` of `[0, 2a/2^s]`, `|t| ≤ 1/2^q`: the coefficients from the 14th on by their magnitudes. -/
def supTail (s q : ℕ) (a : ℤ) (p : List ℤ) (E : ℕ) : Bool :=
  force (p.take 14) fun l => force (p.drop 14) fun r => forceN (ab q r / 2 ^ (q * 14) + 1) fun e =>
    Nat.ble e E && supIv s a a l (Nat.sub E e)

theorem supTail_spec {s q : ℕ} {a : ℤ} {p : List ℤ} {E : ℕ} (h : supTail s q a p E = true) {t : ℝ}
    (h1 : (a - a : ℝ) / 2 ^ s ≤ t) (h2 : t ≤ (a + a : ℝ) / 2 ^ s) (h3 : |t| ≤ 1 / 2 ^ q) : |ev p t| ≤ E := by
  simp only [supTail, force_eq, forceN_eq, Bool.and_eq_true] at h
  obtain ⟨he, h⟩ := h
  have he := Nat.le_of_ble_eq_true he
  set e := ab q (p.drop 14) / 2 ^ (q * 14) + 1 with e_def
  have k1 := supIv_spec h h1 h2
  have k2 := ab_spec h3 (p.drop 14)
  have k3 : (ab q (p.drop 14) : ℝ) ≤ 2 ^ (q * 14) * e := by
    have := (Nat.lt_mul_div_succ (ab q (p.drop 14)) (Nat.two_pow_pos (q * 14))).le
    exact_mod_cast this
  have k4 : |t ^ 14 * ev (p.drop 14) t| ≤ e := by
    rw [abs_mul, abs_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) h3 14) (k2.trans k3) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [div_pow, one_pow, ← pow_mul]; field_simp
  rw [ev_take_drop t 14 p]
  refine (abs_add_le _ _).trans ((add_le_add k1 k4).trans (le_of_eq ?_))
  rw [show Nat.sub E e = E - e from rfl, Nat.cast_sub he]; ring

/-- The check of the phase `p/2^D` and the amplitude `b/2^Db` for `1/x ≤ Y = h/2^(s - 1)`, by `N` terms of the series in
`2^-S`: `|φ| ≤ 1/2^f`, `Ev`, `Eu` are the bounds of the two polynomials (the odd one over `y`), both in `y²`, `E1`, `E2` those of the
whole errors. -/
def asyOK (S N D Db ν : ℕ) (p b : List ℤ) (s h q f Ev Eu : ℕ) (E1 E2 : ℚ) : Bool :=
  serOK S ν N && decide (1 ≤ N) && decide (Db ≤ S) && decide (2 * h * 2 ^ q ≤ 2 ^ s) &&
  force (serL S ν (fun k => (pq k).1) N 0) fun P => force (serL S ν (fun k => (pq k).2) N 0) fun Q =>
  force (od p) fun F => force (evs P) fun P2 => force (ods Q) fun Q2 => force (0 :: mul p p) fun F2 =>
  force (snL (2 ^ D) p F2) fun sn => force (csL (2 ^ D) F2) fun cs =>
    decide (ab q F * 2 ^ f ≤ 2 ^ D) && decide (ab q P ≤ 2 * 2 ^ S) &&
    ((ods P).all (· = 0) && (evs Q).all (· = 0)) &&
    (force (add (mul P2 sn) (smul (2 ^ D) (mul Q2 cs))) fun u => supTail (2 * s) (2 * q) (2 * h ^ 2 : ℕ) u Ev) &&
    (force (add (smul (2 ^ D) (mul P2 cs)) (add (smul (-1) (0 :: mul Q2 sn)) (smul (-(5040 * 2 ^ (7 * D) * 2 ^ (S - Db))) b)))
      fun u => supTail (2 * s) (2 * q) (2 * h ^ 2 : ℕ) u Eu) &&
    decide ((Eu : ℚ) / (5040 * 2 ^ (7 * D) * 2 ^ S) + 2 * (1 / 2 ^ f) ^ 8 / 40320 + ab q Q / 2 ^ S * (1 / 2 ^ f) ^ 9 / 362880 ≤ E1) &&
    decide ((Ev * (2 * h / 2 ^ s) : ℚ) / (5040 * 2 ^ (7 * D) * 2 ^ S) + 2 * (1 / 2 ^ f) ^ 9 / 362880 +
      ab q Q / 2 ^ S * (1 / 2 ^ f) ^ 8 / 40320 + eQ ν N * (2 * h / 2 ^ s) ^ N ≤ E2)

/-- The errors of a product of sums. -/
private theorem comb {K M P Q sn cs s c es ec EP EQ : ℝ} (hM : 0 < M) (h1 : |sn - K * M * s| ≤ K * M * es)
    (h2 : |cs - K * c| ≤ K * ec) (hP : |P| ≤ EP) (hQ : |Q| ≤ EQ) :
    |P * sn + M * (Q * cs) - K * M * (P * s + Q * c)| ≤ K * M * (EP * es + EQ * ec) ∧
      |M * (P * cs) - Q * sn - K * M * (P * c - Q * s)| ≤ K * M * (EP * ec + EQ * es) := by
  have a1 : |P * (sn - K * M * s)| ≤ EP * (K * M * es) := by rw [abs_mul]; exact mul_le_mul hP h1 (abs_nonneg _) ((abs_nonneg _).trans hP)
  have a2 : |Q * (sn - K * M * s)| ≤ EQ * (K * M * es) := by rw [abs_mul]; exact mul_le_mul hQ h1 (abs_nonneg _) ((abs_nonneg _).trans hQ)
  have a3 : |M * (P * (cs - K * c))| ≤ M * (EP * (K * ec)) := by
    rw [abs_mul, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hP h2 (abs_nonneg _) ((abs_nonneg _).trans hP)) hM.le
  have a4 : |M * (Q * (cs - K * c))| ≤ M * (EQ * (K * ec)) := by
    rw [abs_mul, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hQ h2 (abs_nonneg _) ((abs_nonneg _).trans hQ)) hM.le
  constructor
  · rw [show P * sn + M * (Q * cs) - K * M * (P * s + Q * c) = P * (sn - K * M * s) + M * (Q * (cs - K * c)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add a1 a4).trans (le_of_eq (by ring)))
  · rw [show M * (P * cs) - Q * sn - K * M * (P * c - Q * s) = M * (P * (cs - K * c)) - Q * (sn - K * M * s) by ring]
    exact (abs_sub _ _).trans ((add_le_add a3 a2).trans (le_of_eq (by ring)))

/-- **The asymptotic form.** -/
theorem asyOK_spec {S N D Db ν : ℕ} {p b : List ℤ} {s h q f Ev Eu : ℕ} {E1 E2 : ℚ}
    (hk : asyOK S N D Db ν p b s h q f Ev Eu E1 E2 = true) (hν : ν ≤ 1) {x : ℝ} (hx0 : 0 < x) (hx : 1 / x ≤ 2 * h / 2 ^ s) :
    |jR ν x - √(2 / (Real.pi * x)) * (ev b ((1 / x) ^ 2) / 2 ^ Db * Real.cos (x + ph D p x - (2 * ν + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (E1 * |Real.cos (x + ph D p x - (2 * ν + 1) * Real.pi / 4)| + E2) ∧
      |yR ν x - √(2 / (Real.pi * x)) * (ev b ((1 / x) ^ 2) / 2 ^ Db * Real.sin (x + ph D p x - (2 * ν + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (E1 * |Real.sin (x + ph D p x - (2 * ν + 1) * Real.pi / 4)| + E2) := by
  simp only [asyOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, ⟨⟨⟨⟨⟨k5, k6⟩, k0, k0'⟩, k7⟩, k8⟩, k9⟩, k10⟩ := hk
  set y := 1 / x with hy
  have y0 : 0 < y := by positivity
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have yq : |y| ≤ 1 / 2 ^ q := by
    rw [abs_of_pos y0]; refine hx.trans ?_
    rw [div_le_div_iff₀ hs (by positivity), one_mul]; exact_mod_cast k4
  set F := od p
  set P := serL S ν (fun k => (pq k).1) N 0
  set Q := serL S ν (fun k => (pq k).2) N 0
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hD' : (0 : ℝ) < ((2 ^ D : ℤ) : ℝ) := by push_cast; exact hD
  have eφ : ph D p x = ev F y / ((2 ^ D : ℤ) : ℝ) := by rw [ev_od]; push_cast; rfl
  rw [eφ]
  set φ := ev F y / ((2 ^ D : ℤ) : ℝ) with hφ
  have fφ : |φ| ≤ 1 / 2 ^ f := by
    have h1 := ab_spec yq F
    have h2 : (ab q F : ℝ) * 2 ^ f ≤ 2 ^ D := by exact_mod_cast k5
    rw [hφ, abs_div, abs_of_pos hD', div_le_div_iff₀ hD' (by positivity), one_mul]; push_cast
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  have hP : |ev P y / 2 ^ S| ≤ 2 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]; exact (ab_spec yq P).trans (by exact_mod_cast k6)
  have hQ : |ev Q y / 2 ^ S| ≤ ab q Q / 2 ^ S := by
    rw [abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right (ab_spec yq Q) hS.le
  have r0 : (((2 * h ^ 2 : ℕ) : ℤ) - ((2 * h ^ 2 : ℕ) : ℤ) : ℝ) / 2 ^ (2 * s) ≤ y ^ 2 := by rw [sub_self, zero_div]; positivity
  have r1 : y ^ 2 ≤ (((2 * h ^ 2 : ℕ) : ℤ) + ((2 * h ^ 2 : ℕ) : ℤ) : ℝ) / 2 ^ (2 * s) := by
    refine (pow_le_pow_left₀ y0.le hx 2).trans (le_of_eq ?_)
    rw [div_pow, ← pow_mul, mul_comm s 2]; push_cast; ring
  have r2 : |y ^ 2| ≤ 1 / 2 ^ (2 * q) := by
    rw [abs_pow]; refine (pow_le_pow_left₀ (abs_nonneg y) yq 2).trans (le_of_eq ?_)
    rw [div_pow, one_pow, ← pow_mul, mul_comm q 2]
  have s1' := supTail_spec k7 r0 r1 r2
  have s2' := supTail_spec k8 r0 r1 r2
  have eP : ev P y = ev (evs P) (y ^ 2) := by rw [ev_split y P, ev_zeros k0, mul_zero, add_zero]
  have eQ' : ev Q y = y * ev (ods Q) (y ^ 2) := by rw [ev_split y Q, ev_zeros k0', zero_add]
  have eF : ev F y = y * ev p (y ^ 2) := ev_od y p
  have eF2 : ev (mul F F) y = ev (0 :: mul p p) (y ^ 2) := by rw [ev_mul, eF, ev, ev_mul]; push_cast; ring
  have es : ev (snL (2 ^ D) F (mul F F)) y = y * ev (snL (2 ^ D) p (0 :: mul p p)) (y ^ 2) := by
    simp only [snL, mulF_eq, ev_mul, ev_add, ev_smul, ev_one] at eF2 ⊢; rw [eF2, eF]; ring
  have ec : ev (csL (2 ^ D) (mul F F)) y = ev (csL (2 ^ D) (0 :: mul p p)) (y ^ 2) := by
    simp only [csL, mulF_eq, ev_mul, ev_add, ev_smul, ev_one] at eF2 ⊢; rw [eF2]
  have s1 : |ev (add (mul P (snL (2 ^ D) F (mul F F))) (smul (2 ^ D) (mul Q (csL (2 ^ D) (mul F F))))) y| ≤ Ev * (2 * h / 2 ^ s) := by
    have e : ev (add (mul P (snL (2 ^ D) F (mul F F))) (smul (2 ^ D) (mul Q (csL (2 ^ D) (mul F F))))) y =
        ev (add (mul (evs P) (snL (2 ^ D) p (0 :: mul p p))) (smul (2 ^ D) (mul (ods Q) (csL (2 ^ D) (0 :: mul p p))))) (y ^ 2) * y := by
      rw [ev_add, ev_smul, ev_mul, ev_mul, eP, eQ', es, ec, ev_add, ev_smul, ev_mul, ev_mul]; ring
    rw [e, abs_mul, abs_of_pos y0]; exact mul_le_mul s1' hx y0.le (Nat.cast_nonneg _)
  have s2 : |ev (add (smul (2 ^ D) (mul P (csL (2 ^ D) (mul F F)))) (add (smul (-1) (mul Q (snL (2 ^ D) F (mul F F))))
      (smul (-(5040 * 2 ^ (7 * D) * 2 ^ (S - Db))) (en b)))) y| ≤ Eu := by
    refine le_trans (le_of_eq (congrArg abs ?_)) s2'
    rw [ev_add, ev_add, ev_smul, ev_smul, ev_smul, ev_mul, ev_mul, ev_en, eP, eQ', es, ec, ev_add, ev_add, ev_smul, ev_smul, ev_smul,
      ev_mul, ev, ev_mul]; push_cast; ring
  have t1 := snL_ev hD' F y
  have t2 := csL_ev hD' F y
  rw [← hφ] at t1 t2
  set sn := ev (snL (2 ^ D) F (mul F F)) y
  set cs := ev (csL (2 ^ D) (mul F F)) y
  set M : ℝ := ((2 ^ D : ℤ) : ℝ) with hM
  have pw : ∀ k, |φ| ^ k ≤ (1 / 2 ^ f) ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) fφ k
  have c0 := comb (K := 5040 * M ^ 6) (M := M) (P := ev P y / 2 ^ S) (Q := ev Q y / 2 ^ S) (sn := sn) (cs := cs) (s := Real.sin φ)
    (c := Real.cos φ) (es := (1 / 2 ^ f) ^ 9 / 362880) (ec := (1 / 2 ^ f) ^ 8 / 40320) hD'
    (by refine le_trans (le_of_eq (by ring_nf)) (t1.trans ?_)
        rw [show 5040 * M ^ 6 * M = 5040 * M ^ 7 by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pw 9) (by norm_num)) (by positivity))
    (t2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pw 8) (by norm_num)) (by positivity))) hP hQ
  obtain ⟨c1, c2⟩ := c0
  set K : ℝ := 5040 * M ^ 6 * M with hK
  have hK0 : 0 < K := by positivity
  have eK : (5040 : ℝ) * 2 ^ (7 * D) * 2 ^ S = K * 2 ^ S := by
    rw [hK, hM]; push_cast; rw [mul_comm 7 D, pow_mul]; ring
  have hKS : 0 < K * 2 ^ S := by positivity
  have k9' := (Rat.cast_le (K := ℝ)).2 k9
  have k10' := (Rat.cast_le (K := ℝ)).2 k10
  push_cast at k9' k10'
  rw [eK] at k9' k10'
  -- the two parts
  set u := ev P y / 2 ^ S * Real.cos φ - ev Q y / 2 ^ S * Real.sin φ with hu
  set v := -(ev P y / 2 ^ S * Real.sin φ + ev Q y / 2 ^ S * Real.cos φ) with hv
  have hv' : |v| ≤ Ev * (2 * h / 2 ^ s) / (K * 2 ^ S) + (2 * ((1 / 2 ^ f) ^ 9 / 362880) + ab q Q / 2 ^ S * ((1 / 2 ^ f) ^ 8 / 40320)) := by
    have e : ev (add (mul P (snL (2 ^ D) F (mul F F))) (smul (2 ^ D) (mul Q (csL (2 ^ D) (mul F F))))) y =
        2 ^ S * (ev P y / 2 ^ S * sn + M * (ev Q y / 2 ^ S * cs)) := by
      have k : ∀ a b : ℝ, a * sn + M * (b * cs) = 2 ^ S * (a / 2 ^ S * sn + M * (b / 2 ^ S * cs)) := fun a b => by field_simp
      rw [ev_add, ev_smul, ev_mul, ev_mul]; exact k _ _
    rw [e, abs_mul, abs_of_pos hS] at s1
    refine le_of_mul_le_mul_left ?_ hK0
    rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, mul_add]
    have a := abs_sub_abs_le_abs_sub (K * (ev P y / 2 ^ S * Real.sin φ + ev Q y / 2 ^ S * Real.cos φ))
      (ev P y / 2 ^ S * sn + M * (ev Q y / 2 ^ S * cs))
    rw [abs_sub_comm] at a
    have a2 : |ev P y / 2 ^ S * sn + M * (ev Q y / 2 ^ S * cs)| ≤ K * (Ev * (2 * h / 2 ^ s) / (K * 2 ^ S)) := by
      rw [show K * (Ev * (2 * h / 2 ^ s) / (K * 2 ^ S)) = Ev * (2 * h / 2 ^ s) / 2 ^ S by field_simp, le_div_iff₀ hS]; linarith only [s1]
    rw [hv, mul_neg, abs_neg]; linarith only [a, a2, c1]
  have hu' : |u - ev b (y ^ 2) / 2 ^ Db| ≤ Eu / (K * 2 ^ S) + (2 * ((1 / 2 ^ f) ^ 8 / 40320) + ab q Q / 2 ^ S * ((1 / 2 ^ f) ^ 9 / 362880)) := by
    have e : ev (add (smul (2 ^ D) (mul P (csL (2 ^ D) (mul F F)))) (add (smul (-1) (mul Q (snL (2 ^ D) F (mul F F))))
        (smul (-(5040 * 2 ^ (7 * D) * 2 ^ (S - Db))) (en b)))) y =
        2 ^ S * (M * (ev P y / 2 ^ S * cs) - ev Q y / 2 ^ S * sn - K * (ev b (y ^ 2) / 2 ^ Db)) := by
      have e2 : (2 : ℝ) ^ S = 2 ^ (S - Db) * 2 ^ Db := by rw [← pow_add]; congr 1; omega
      have e3 : K = 5040 * 2 ^ (7 * D) := by rw [hK, hM]; push_cast; rw [mul_comm 7 D, pow_mul]; ring
      rw [ev_add, ev_add, ev_smul, ev_smul, ev_smul, ev_mul, ev_mul, ev_en, e3]
      push_cast
      rw [show (2 : ℝ) ^ D = M by rw [hM]; push_cast; rfl]
      generalize ev P y = P'
      generalize ev Q y = Q'
      generalize ev b (y ^ 2) = b'
      have : (0 : ℝ) < 2 ^ Db := by positivity
      rw [mul_sub, mul_sub, show (2 : ℝ) ^ S * (M * (P' / 2 ^ S * cs)) = M * (P' * cs) by field_simp,
        show (2 : ℝ) ^ S * (Q' / 2 ^ S * sn) = Q' * sn by field_simp, e2]
      field_simp; ring
    rw [e, abs_mul, abs_of_pos hS] at s2
    refine le_of_mul_le_mul_left ?_ hK0
    rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, mul_add]
    have a := abs_sub_le (K * u) (M * (ev P y / 2 ^ S * cs) - ev Q y / 2 ^ S * sn) (K * (ev b (y ^ 2) / 2 ^ Db))
    rw [abs_sub_comm (K * u) (M * _ - _)] at a
    have a2 : |M * (ev P y / 2 ^ S * cs) - ev Q y / 2 ^ S * sn - K * (ev b (y ^ 2) / 2 ^ Db)| ≤ K * (Eu / (K * 2 ^ S)) := by
      rw [show K * (Eu / (K * 2 ^ S)) = Eu / 2 ^ S by field_simp, le_div_iff₀ hS]; linarith only [s2]
    rw [mul_sub]; linarith only [a, a2, c2]
  -- the rest of the series
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k2
  have hr := hF_ser hν n hx0
  rw [ser_split k1] at hr
  have hm : ‖hF ν x - kap * ((u + v * I) * exp (φ * I))‖ ≤ kap * (eQ ν (n + 1) * y ^ (n + 1)) := by
    refine le_trans (le_of_eq (congrArg norm ?_)) hr
    congr 2
    have cc : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq φ
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp only [hu, hv, ofReal_sub, ofReal_neg, ofReal_add, ofReal_mul]
    linear_combination (((ev P y / 2 ^ S : ℝ) : ℂ) - ((ev Q y / 2 ^ S : ℝ) : ℂ) * I) * cc -
      (Real.sin φ : ℂ) * (((ev P y / 2 ^ S : ℝ) : ℂ) * Real.sin φ + ((ev Q y / 2 ^ S : ℝ) : ℂ) * Real.cos φ) * I_mul_I
  have hq0 : (0 : ℝ) ≤ eQ ν (n + 1) := by
    by_contra hc
    have := mul_neg_of_pos_of_neg kap_pos (mul_neg_of_neg_of_pos (not_le.1 hc) (pow_pos y0 (n + 1)))
    linarith only [this, (norm_nonneg _).trans hm]
  have hyN := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0.le hx (n + 1)) hq0
  obtain ⟨g1, g2⟩ := amp_phase hν hx0 hm hu' hv'
  have hA := Real.sqrt_nonneg (2 / (Real.pi * x))
  have fin : ∀ t : ℝ, √(2 / (Real.pi * x)) * ((Eu / (K * 2 ^ S) + (2 * ((1 / 2 ^ f) ^ 8 / 40320) + ab q Q / 2 ^ S * ((1 / 2 ^ f) ^ 9 / 362880))) * |t| +
      (Ev * (2 * h / 2 ^ s) / (K * 2 ^ S) + (2 * ((1 / 2 ^ f) ^ 9 / 362880) + ab q Q / 2 ^ S * ((1 / 2 ^ f) ^ 8 / 40320)) + eQ ν (n + 1) * y ^ (n + 1))) ≤
      √(2 / (Real.pi * x)) * (E1 * |t| + E2) := fun t => by
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) ?_) hA
    · linarith only [k9']
    · linarith only [k10', hyN]
  exact ⟨g1.trans (fin _), g2.trans (fin _)⟩

end Mathri.Special.BesselJ
