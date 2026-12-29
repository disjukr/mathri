/-
The continued fraction of the regularized incomplete beta function (DLMF 8.17.22 contracted, Didonato and Morris 1992):
its convergents `p_n/q_n`, `y_(n+2) = β_(n+1)·y_(n+1) + α_(n+1)·y_n`. With `r = a + b`, `λ = a - r·x` (`frac_der`)

    x·(1-x)·(p_n/q_n)' + λ·p_n/q_n - 1 = -c_n/q_n²,     c_n = Π_{1 ≤ k ≤ n} (-α_k),

while `F = I_x(a, b)/D`, `D = x^a·(1-x)^b/B(a, b)`, solves `x·(1-x)·F' + λ·F = 1`. The rest `|c_n|/q_n²` has the
logarithmic derivative `(2n·(1 + x·(b-n)/(a+2n-1)) + 2·α_n·q_(n-1)/q_n)/(x·(1-x))` (`qn_der`).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BetaincReg

/-- `β_n`. -/
noncomputable def bt (a b x n : ℝ) : ℝ :=
  n + n * (b - n) * x / (a + 2 * n - 1) + (a + n) / (a + 2 * n + 1) * (a - (a + b) * x + 1 + n * (2 - x))

/-- `α_n`. -/
noncomputable def al (a b x n : ℝ) : ℝ := (a + (n - 1)) * (a + b + (n - 1)) * n * (b - n) * x ^ 2 / (a + 2 * n - 1) ^ 2

/-- The recurrence, from `y0` and `y1`. -/
noncomputable def rc (a b x y0 y1 : ℝ) : ℕ → ℝ
  | 0 => y0
  | 1 => y1
  | n + 2 => bt a b x (n + 1) * rc a b x y0 y1 (n + 1) + al a b x (n + 1) * rc a b x y0 y1 n

/-- The denominators and the numerators. -/
noncomputable def qn (a b x : ℝ) : ℕ → ℝ := rc a b x 1 (bt a b x 0)
noncomputable def pn (a b x : ℝ) : ℕ → ℝ := rc a b x 0 1

/-- `c_n`. -/
noncomputable def cn (a b x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => -al a b x (n + 1) * cn a b x n

/-- `x·(1-x)·q_n' = s_n·q_n - α_n·q_(n-1)`. -/
noncomputable def sn (a b x n : ℝ) : ℝ := -(n * (a + b + (n - 1)) / (a + 2 * n - 1) * x)

section
variable {a b : ℝ}

theorem qn_two (a b x : ℝ) (n : ℕ) : qn a b x (n + 2) = bt a b x (n + 1) * qn a b x (n + 1) + al a b x (n + 1) * qn a b x n := rfl
theorem pn_two (a b x : ℝ) (n : ℕ) : pn a b x (n + 2) = bt a b x (n + 1) * pn a b x (n + 1) + al a b x (n + 1) * pn a b x n := rfl
theorem qn_zero (a b x : ℝ) : qn a b x 0 = 1 := rfl
theorem qn_one (a b x : ℝ) : qn a b x 1 = bt a b x 0 := rfl
theorem pn_zero (a b x : ℝ) : pn a b x 0 = 0 := rfl
theorem pn_one (a b x : ℝ) : pn a b x 1 = 1 := rfl

/-- The derivative of `β_n`. -/
noncomputable def bt' (a b n : ℝ) : ℝ := n * (b - n) / (a + 2 * n - 1) + (a + n) / (a + 2 * n + 1) * (-(a + b) - n)

theorem bt_der (a b x n : ℝ) : HasDerivAt (fun x => bt a b x n) (bt' a b n) x := by
  have h1 : HasDerivAt (fun x : ℝ => n * (b - n) * x / (a + 2 * n - 1)) (n * (b - n) * 1 / (a + 2 * n - 1)) x :=
    ((hasDerivAt_id x).const_mul _).div_const _
  have h2 : HasDerivAt (fun x : ℝ => a - (a + b) * x + 1 + n * (2 - x)) (-((a + b) * 1) + n * -1) x :=
    ((((hasDerivAt_id x).const_mul (a + b)).const_sub a).add_const 1).add (((hasDerivAt_id x).const_sub 2).const_mul n)
  refine ((h1.const_add n).add (h2.const_mul ((a + n) / (a + 2 * n + 1)))).congr_deriv ?_
  unfold bt'; ring

theorem al_der (a b x n : ℝ) : ∃ d, HasDerivAt (fun x => al a b x n) d x ∧ x * d = 2 * al a b x n := by
  refine ⟨_, ((hasDerivAt_pow 2 x).const_mul ((a + (n - 1)) * (a + b + (n - 1)) * n * (b - n))).div_const ((a + 2 * n - 1) ^ 2), ?_⟩
  unfold al; push_cast; ring

private theorem coef0 (ha : 0 < a) (b x : ℝ) {n : ℝ} (hn : 0 ≤ n) (hn1 : n = 0 ∨ 1 ≤ n) :
    sn a b x n + bt a b x n + 2 * (1 - x) - bt a b x (n + 1) = sn a b x (n + 2) := by
  have h2 : a + 2 * n + 1 ≠ 0 := by positivity
  have h3 : a + 2 * n + 3 ≠ 0 := by positivity
  unfold sn bt
  rw [show a + 2 * (n + 1) - 1 = a + 2 * n + 1 by ring, show a + 2 * (n + 1) + 1 = a + 2 * n + 3 by ring,
    show a + 2 * (n + 2) - 1 = a + 2 * n + 3 by ring]
  rcases hn1 with h | h
  · subst h; field_simp; ring
  · obtain ⟨d, hd⟩ : ∃ d, d = a + 2 * n - 1 := ⟨_, rfl⟩
    have h1 : d ≠ 0 := by have : 0 < d := by linarith only [ha, h, hd]
                          exact this.ne'
    obtain rfl : a = d + 1 - 2 * n := by linarith only [hd]
    rw [show d + 1 - 2 * n + 2 * n + 1 = d + 2 by ring] at h2
    rw [show d + 1 - 2 * n + 2 * n + 3 = d + 4 by ring] at h3
    rw [show d + 1 - 2 * n + 2 * n - 1 = d by ring, show d + 1 - 2 * n + 2 * n + 1 = d + 2 by ring,
      show d + 1 - 2 * n + 2 * n + 3 = d + 4 by ring]
    field_simp; ring

private theorem coef1 (ha : 0 < a) (b x : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    x * (1 - x) * bt' a b (n + 1) + bt a b x (n + 1) * sn a b x (n + 1) - al a b x (n + 1) =
      sn a b x (n + 2) * bt a b x (n + 1) - al a b x (n + 2) := by
  have h2 : a + 2 * n + 1 ≠ 0 := by positivity
  have h3 : a + 2 * n + 3 ≠ 0 := by positivity
  unfold sn bt bt' al
  rw [show a + 2 * (n + 1) - 1 = a + 2 * n + 1 by ring, show a + 2 * (n + 1) + 1 = a + 2 * n + 3 by ring,
    show a + 2 * (n + 2) - 1 = a + 2 * n + 3 by ring]
  field_simp; ring

private theorem nat01 : ∀ n : ℕ, (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ)
  | 0 => .inl Nat.cast_zero
  | n + 1 => .inr (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n])

private theorem one_der (ha : 0 < a) (b x : ℝ) : x * (1 - x) * bt' a b 0 = (sn a b x 1 + bt a b x 1) * bt a b x 0 - (bt a b x 1 * bt a b x 0 + al a b x 1) := by
  have h2 : a + 1 ≠ 0 := by positivity
  have h3 : a + 3 ≠ 0 := by positivity
  unfold sn bt bt' al
  rw [show a + 2 * 1 - 1 = a + 1 by ring, show a + 2 * 0 + 1 = a + 1 by ring, show a + 2 * 1 + 1 = a + 3 by ring]
  field_simp; ring

/-- The derivatives of `q_n` and `p_n`. -/
theorem qn_der (ha : 0 < a) (b x : ℝ) : ∀ n : ℕ, ∃ d, HasDerivAt (fun x => qn a b x n) d x ∧
    x * (1 - x) * d = (sn a b x n + bt a b x n) * qn a b x n - qn a b x (n + 1)
  | 0 => ⟨0, hasDerivAt_const x 1, by rw [qn_one, qn_zero]; push_cast; unfold sn; ring⟩
  | 1 => ⟨_, bt_der a b x 0, by
      rw [qn_two, qn_one, qn_zero]; push_cast; rw [zero_add, one_der ha]; ring⟩
  | n + 2 => by
    obtain ⟨d0, h0, e0⟩ := qn_der ha b x n
    obtain ⟨d1, h1, e1⟩ := qn_der ha b x (n + 1)
    obtain ⟨da, ha', ea⟩ := al_der a b x (n + 1)
    refine ⟨_, ((bt_der a b x (n + 1)).mul h1).add (ha'.mul h0), ?_⟩
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have c0 := coef0 ha b x n0 (nat01 n)
    have c1 := coef1 ha b x n0
    have r1 := qn_two a b x n
    have r2 := qn_two a b x (n + 1)
    push_cast at e0 e1 r2 ⊢
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at r2
    change x * (1 - x) * (bt' a b (n + 1) * qn a b x (n + 1) + bt a b x (n + 1) * d1 + (da * qn a b x n + al a b x (n + 1) * d0)) = _
    change _ = _ * qn a b x (n + 1) - qn a b x (n + 2) at e1
    change _ = _ * qn a b x (n + 2) + _ at r2
    linear_combination bt a b x (n + 1) * e1 + al a b x (n + 1) * e0 + (1 - x) * qn a b x n * ea + qn a b x (n + 1) * c1 +
      al a b x (n + 1) * qn a b x n * c0 + r2 - (sn a b x (n + 2) + bt a b x (n + 1)) * r1

theorem pn_der (ha : 0 < a) (b x : ℝ) : ∀ n : ℕ, ∃ d, HasDerivAt (fun x => pn a b x n) d x ∧
    x * (1 - x) * d = (sn a b x n + bt a b x n - (a - (a + b) * x)) * pn a b x n - pn a b x (n + 1) + qn a b x n
  | 0 => ⟨0, hasDerivAt_const x 0, by rw [pn_one, pn_zero, qn_zero]; ring⟩
  | 1 => ⟨0, hasDerivAt_const x 1, by
      rw [pn_two, pn_one, pn_zero, qn_one]; push_cast; rw [zero_add]
      have h2 : a + 1 ≠ 0 := by positivity
      unfold sn bt; rw [show a + 2 * 1 - 1 = a + 1 by ring, show a + 2 * 0 + 1 = a + 1 by ring]
      field_simp; ring⟩
  | n + 2 => by
    obtain ⟨d0, h0, e0⟩ := pn_der ha b x n
    obtain ⟨d1, h1, e1⟩ := pn_der ha b x (n + 1)
    obtain ⟨da, ha', ea⟩ := al_der a b x (n + 1)
    refine ⟨_, ((bt_der a b x (n + 1)).mul h1).add (ha'.mul h0), ?_⟩
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have c0 := coef0 ha b x n0 (nat01 n)
    have c1 := coef1 ha b x n0
    have r1 := pn_two a b x n
    have r2 := pn_two a b x (n + 1)
    have r3 := qn_two a b x n
    push_cast at e0 e1 r2 ⊢
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at r2
    change x * (1 - x) * (bt' a b (n + 1) * pn a b x (n + 1) + bt a b x (n + 1) * d1 + (da * pn a b x n + al a b x (n + 1) * d0)) = _
    change _ = _ * pn a b x (n + 1) - pn a b x (n + 2) + _ at e1
    change _ = _ * pn a b x (n + 2) + _ at r2
    linear_combination bt a b x (n + 1) * e1 + al a b x (n + 1) * e0 + (1 - x) * pn a b x n * ea + pn a b x (n + 1) * c1 +
      al a b x (n + 1) * pn a b x n * c0 + r2 - (sn a b x (n + 2) + bt a b x (n + 1) - (a - (a + b) * x)) * r1 - r3

/-- The determinant. -/
theorem det (a b x : ℝ) : ∀ n, pn a b x (n + 1) * qn a b x n - pn a b x n * qn a b x (n + 1) = cn a b x n
  | 0 => by rw [pn_one, pn_zero, qn_zero]; simp [cn]
  | n + 1 => by
    have ih := det a b x n
    rw [pn_two, qn_two, cn]
    linear_combination (-al a b x (n + 1)) * ih

/-- **The rest of the convergents.** -/
theorem frac_der (ha : 0 < a) (b : ℝ) {x : ℝ} (n : ℕ) (hq : qn a b x n ≠ 0) :
    ∃ d, HasDerivAt (fun x => pn a b x n / qn a b x n) d x ∧
      x * (1 - x) * d + (a - (a + b) * x) * (pn a b x n / qn a b x n) = 1 - cn a b x n / qn a b x n ^ 2 := by
  obtain ⟨d0, h0, e0⟩ := pn_der ha b x n
  obtain ⟨d1, h1, e1⟩ := qn_der ha b x n
  refine ⟨_, h0.div h1 hq, ?_⟩
  rw [← det a b x n]
  field_simp
  linear_combination qn a b x n * e0 - pn a b x n * e1

end

end Mathri.Special.BetaincReg
