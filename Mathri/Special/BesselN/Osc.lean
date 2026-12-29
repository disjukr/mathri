/-
The oscillating form of a solution of Bessel's equation of order `n` for `x > n`. With `r = √(x² - n²)`, `u = 1/r`, `g = n²·u³`,

    y = √u·(P·cos θ - Q·sin θ),    θ = r - n·arccos(n/x) + δ,

and polynomials `P`, `Q` in `u` and `g`, `x·(x·y')' + (x² - n²)·y` is `√u·x²·u·(R·cos θ - S·sin θ)`, where with
`E = u·∂/∂u + 3g·∂/∂g`

    R = (u+g)·E²P + (u+3g)·EP + 2·EQ + (u+5g)/4·P,    S = (u+g)·E²Q + (u+3g)·EQ - 2·EP + (u+5g)/4·Q.
-/
module

public import Mathri.Special.BesselN.Var
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.BesselN

/-- A polynomial in `u` and `g`: coefficients with their two exponents. -/
abbrev Pol := List (ℚ × ℕ × ℕ)

/-- `E^k p` at `(u, g)`. -/
noncomputable def pe (k : ℕ) (p : Pol) (u g : ℝ) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * ((t.2.1 : ℝ) + 3 * t.2.2) ^ k * u ^ t.2.1 * g ^ t.2.2).sum

/-- `n²·u³`. -/
noncomputable def gN (N x : ℝ) : ℝ := N * uN N x ^ 3

/-- The phase. -/
noncomputable def thN (n : ℕ) (δ x : ℝ) : ℝ := √(x ^ 2 - (n : ℝ) ^ 2) - n * Real.arccos (n / x) + δ

/-- `R = rs 2 P Q` and `S = rs (-2) Q P`. -/
noncomputable def rs (s : ℝ) (p q : Pol) (u g : ℝ) : ℝ :=
  (u + g) * pe 2 p u g + (u + 3 * g) * pe 1 p u g + s * pe 1 q u g + (u + 5 * g) / 4 * pe 0 p u g

/-- `y`. -/
noncomputable def yO (n : ℕ) (δ : ℝ) (p q : Pol) (x : ℝ) : ℝ :=
  √(uN (n ^ 2) x) * (pe 0 p (uN (n ^ 2) x) (gN (n ^ 2) x) * Real.cos (thN n δ x) - pe 0 q (uN (n ^ 2) x) (gN (n ^ 2) x) * Real.sin (thN n δ x))

/-- `x·y'`, of `u`, `g`, the cosine and the sine. -/
noncomputable def dF (p q : Pol) (u g c s : ℝ) : ℝ :=
  √u * (-((u + g) / u) * ((pe 0 p u g / 2 + pe 1 p u g) * c - (pe 0 q u g / 2 + pe 1 q u g) * s) - 1 / u * (pe 0 p u g * s + pe 0 q u g * c))

noncomputable def dO (n : ℕ) (δ : ℝ) (p q : Pol) (x : ℝ) : ℝ :=
  dF p q (uN (n ^ 2) x) (gN (n ^ 2) x) (Real.cos (thN n δ x)) (Real.sin (thN n δ x))

theorem gN_has {N x : ℝ} (h : N < x ^ 2) : HasDerivAt (gN N) (-(3 * x * gN N x * uN N x ^ 2)) x := by
  refine (((uN_has h).pow 3).const_mul N).congr_deriv ?_
  rw [gN]; push_cast; ring

/-- `x²·u³ = u + g`. -/
theorem x_sq {N x : ℝ} (h : N < x ^ 2) : x ^ 2 * uN N x ^ 3 = uN N x + gN N x := by
  have := uN_sq h
  rw [gN]; linear_combination uN N x * this

theorem pe_has (k : ℕ) {N x : ℝ} (h : N < x ^ 2) : ∀ p : Pol,
    HasDerivAt (fun x => pe k p (uN N x) (gN N x)) (-(x * uN N x ^ 2) * pe (k + 1) p (uN N x) (gN N x)) x
  | [] => by simpa [pe] using hasDerivAt_const x (0 : ℝ)
  | (c, i, j) :: p => by
    have ih := pe_has k h p
    have hi : ∀ (y : ℝ) (i : ℕ), (i : ℝ) * y ^ (i - 1) * y = i * y ^ i := fun y i => by
      cases i with
      | zero => simp
      | succ i => rw [Nat.add_sub_cancel, pow_succ]; ring
    have m := (((((uN_has h).pow i).const_mul ((c : ℝ) * ((i : ℝ) + 3 * j) ^ k))).mul ((gN_has h).pow j)).add ih
    refine (m.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
    · simp [pe]
    · simp only [pe, List.map_cons, List.sum_cons, Pi.pow_apply]
      have a := hi (uN N x) i
      have b := hi (gN N x) j
      rw [pow_succ]
      linear_combination -(c : ℝ) * ((i : ℝ) + 3 * j) ^ k * x * uN N x ^ 2 * gN N x ^ j * a -
        3 * (c : ℝ) * ((i : ℝ) + 3 * j) ^ k * x * uN N x ^ 2 * uN N x ^ i * b

theorem thN_has {n : ℕ} {x : ℝ} (δ : ℝ) (hx : 0 < x) (h : (n : ℝ) ^ 2 < x ^ 2) : HasDerivAt (thN n δ) (1 / (x * uN (n ^ 2) x)) x := by
  have h0 := sub_pos.2 h
  have hn : (n : ℝ) < x := lt_of_pow_lt_pow_left₀ 2 hx.le h
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have a : HasDerivAt (fun x : ℝ => x ^ 2 - (n : ℝ) ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).sub_const ((n : ℝ) ^ 2)
  have s := Real.sqrt_pos.2 h0
  have q1 : (n : ℝ) / x < 1 := (div_lt_one hx).2 hn
  have q0 : (0 : ℝ) ≤ n / x := by positivity
  have hq : HasDerivAt (fun x : ℝ => (n : ℝ) / x) (-(n / x ^ 2)) x :=
    ((hasDerivAt_const x (n : ℝ)).div (hasDerivAt_id x) hx.ne').congr_deriv (by simp only [id]; ring)
  have c := (Real.hasDerivAt_arccos (by linarith only [q0]) q1.ne).comp x hq
  have e : √(1 - ((n : ℝ) / x) ^ 2) = √(x ^ 2 - (n : ℝ) ^ 2) / x := by
    rw [show 1 - ((n : ℝ) / x) ^ 2 = (x ^ 2 - (n : ℝ) ^ 2) / x ^ 2 by field_simp, Real.sqrt_div h0.le, Real.sqrt_sq hx.le]
  refine (((a.sqrt h0.ne').sub (c.const_mul (n : ℝ))).add_const δ).congr_deriv ?_
  rw [e, uN]
  have s2 := Real.sq_sqrt h0.le
  generalize √(x ^ 2 - (n : ℝ) ^ 2) = r at *
  field_simp
  linear_combination -s2

private theorem sqrt_has {N x : ℝ} (h : N < x ^ 2) : HasDerivAt (fun x => √(uN N x)) (-(x * uN N x ^ 2) * (√(uN N x) / 2)) x := by
  have u0 := uN_pos h
  refine ((uN_has h).sqrt u0.ne').congr_deriv ?_
  have s := (Real.sqrt_pos.2 u0).ne'
  have s2 := Real.sq_sqrt u0.le
  field_simp
  rw [s2]

theorem yO_has {n : ℕ} {x : ℝ} (δ : ℝ) (p q : Pol) (hx : 0 < x) (h : (n : ℝ) ^ 2 < x ^ 2) :
    HasDerivAt (yO n δ p q) (dO n δ p q x / x) x := by
  have t := thN_has δ hx h
  refine ((sqrt_has h).mul (((pe_has 0 h p).mul t.cos).sub ((pe_has 0 h q).mul t.sin))).congr_deriv ?_
  have u0 := uN_pos h
  have e := x_sq h
  simp only [dO, dF, zero_add, Pi.sub_apply, Pi.mul_apply]
  generalize uN ((n : ℝ) ^ 2) x = u at *
  generalize gN ((n : ℝ) ^ 2) x = g at *
  rw [← e]
  field_simp
  ring

theorem dO_has {n : ℕ} {x : ℝ} (δ : ℝ) (p q : Pol) (hx : 0 < x) (h : (n : ℝ) ^ 2 < x ^ 2) :
    HasDerivAt (dO n δ p q) (((n ^ 2 - x ^ 2) * yO n δ p q x + √(uN (n ^ 2) x) * (x ^ 2 * uN (n ^ 2) x) *
      (rs 2 p q (uN (n ^ 2) x) (gN (n ^ 2) x) * Real.cos (thN n δ x) - rs (-2) q p (uN (n ^ 2) x) (gN (n ^ 2) x) * Real.sin (thN n δ x))) / x) x := by
  have t := thN_has δ hx h
  have u0 := uN_pos h
  have hu := uN_has h
  have hg := gN_has h
  have P0 := pe_has 0 h p
  have P1 := pe_has 1 h p
  have Q0 := pe_has 0 h q
  have Q1 := pe_has 1 h q
  refine ((sqrt_has h).mul (((((hu.add hg).div hu u0.ne').neg).mul ((((P0.div_const 2).add P1).mul t.cos).sub
    (((Q0.div_const 2).add Q1).mul t.sin))).sub (((hasDerivAt_const x (1 : ℝ)).div hu u0.ne').mul
      ((P0.mul t.sin).add (Q0.mul t.cos))))).congr_deriv ?_
  have e := x_sq h
  have e2 : (n : ℝ) ^ 2 - x ^ 2 = -(1 / uN (n ^ 2) x ^ 2) := by
    have := uN_sq h
    field_simp; linear_combination -this
  simp only [yO, rs, zero_add, one_add_one_eq_two, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, e2]
  generalize uN ((n : ℝ) ^ 2) x = u at *
  generalize gN ((n : ℝ) ^ 2) x = g at *
  obtain rfl : g = x ^ 2 * u ^ 3 - u := by linear_combination -e
  field_simp
  ring

end Mathri.Special.BesselN
