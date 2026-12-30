/-
`Res` (`Mathri.Special.BesselN.OscErr`) for polynomials with integer coefficients over `2^(50 + s)` (`polS`), from bounds of the two parts of the residual
`u·R₁(u, g) + g·R₂(g)` on a box (`res_box`): the matrix of the residual is `(0 :: r) :: M`.
-/
module

public import Mathri.Special.BesselN.OscRes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

/-- `p/2^s`. -/
def scP (s : ℕ) (p : Pol) : Pol := p.map fun t => (t.1 / 2 ^ s, t.2.1, t.2.2)

theorem scP_pe (s k : ℕ) (u g : ℝ) : ∀ p : Pol, pe k (scP s p) u g = pe k p u g / 2 ^ s
  | [] => by simp [scP, pe]
  | t :: p => by
    have ih := scP_pe s k u g p
    rw [scP] at ih ⊢
    rw [List.map_cons, pe_cons, pe_cons, ih]; push_cast; ring

/-- The polynomial of a matrix over `2^(50 + s)`. -/
def polS (s : ℕ) (α β : ℚ) (M : List (List ℤ)) : Pol := scP s (polM α β 0 M)

theorem polS_pe (s : ℕ) (α β : ℚ) (k : ℕ) (M : List (List ℤ)) (u g : ℝ) :
    pe k (polS s α β M) u g = ev2 (α * u) (β * g) (matF (fun e => (e : ℤ) ^ k) 0 M) / 2 ^ (50 + s) := by
  have := polM_pe α β k u g M 0
  rw [pow_zero, one_mul] at this
  rw [polS, scP_pe, ← this, pow_add]; field_simp

theorem polS_zero (s : ℕ) (α β : ℚ) (M : List (List ℤ)) (c : ℤ) (r : List ℤ) : pe 0 (polS s α β ((c :: r) :: M)) 0 0 = c / 2 ^ (50 + s) := by
  rw [polS, scP_pe, ← pe_zero α β M c r, pow_add]; field_simp

private theorem part {α β : ℚ} {cu cg X : ℤ} (h1 : α * cu = X) (h2 : β * cg = X) (hα : 0 < α) (hβ : 0 < β) (hX : 0 < X) {s : ℕ} {σ : ℤ}
    {P Q M : List (List ℤ)} {r : List ℤ} {m : ℕ} (hz : (zM cu cg X σ P Q).map (pad m) = (0 :: r) :: M) {K₁ K₂ : ℝ} {e u g : ℝ} (u0 : 0 ≤ u) (g0 : 0 ≤ g)
    (b1 : |ev1 (β * g) r| ≤ K₁) (b2 : |ev2 (α * u) (β * g) M| ≤ K₂) (k1 : β * K₁ ≤ e * (4 * X * 2 ^ (50 + s)))
    (k2 : α * K₂ ≤ e * (4 * X * 2 ^ (50 + s))) : |rs σ (polS s α β P) (polS s α β Q) u g| ≤ e * (u + g) := by
  have a0 : (0 : ℝ) < α := by exact_mod_cast hα
  have b0 : (0 : ℝ) < β := by exact_mod_cast hβ
  have X0 : (0 : ℝ) < 4 * X * 2 ^ (50 + s) := mul_pos (mul_pos (by norm_num) (by exact_mod_cast hX)) (by positivity)
  have z := zM_ev h1 h2 σ P Q u g
  have q : rs σ (polS s α β P) (polS s α β Q) u g = rs σ (polM α β 0 P) (polM α β 0 Q) u g / 2 ^ s := by
    simp only [rs, polS, scP_pe]; ring
  have z' : 4 * X * 2 ^ (50 + s) * rs σ (polS s α β P) (polS s α β Q) u g = β * g * ev1 (β * g) r + α * u * ev2 (α * u) (β * g) M := by
    rw [q, pow_add, show 4 * (X : ℝ) * (2 ^ 50 * 2 ^ s) * (rs σ (polM α β 0 P) (polM α β 0 Q) u g / 2 ^ s) =
      4 * X * (2 ^ 50 * rs σ (polM α β 0 P) (polM α β 0 Q) u g) by field_simp, ← z, ← pad2_ev m, hz, ev2, ev1]
    push_cast; ring
  refine le_of_mul_le_mul_left ?_ X0
  rw [← abs_of_pos X0, ← abs_mul, abs_of_pos X0, z']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul ((β : ℝ) * g), abs_mul ((α : ℝ) * u), abs_of_nonneg (by positivity : 0 ≤ (β : ℝ) * g), abs_of_nonneg (by positivity : 0 ≤ (α : ℝ) * u)]
  have c1 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ (β : ℝ) * g)
  have c2 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ (α : ℝ) * u)
  have c3 := mul_le_mul_of_nonneg_right k1 g0
  have c4 := mul_le_mul_of_nonneg_right k2 u0
  linarith only [c1, c2, c3, c4]

theorem res_box {α β : ℚ} {cu cg X : ℤ} (h1 : α * cu = X) (h2 : β * cg = X) (hα : 0 < α) (hβ : 0 < β) (hX : 0 < X) {s : ℕ}
    {P Q M N : List (List ℤ)} {r t : List ℤ} {m : ℕ} (hz : (zM cu cg X 2 P Q).map (pad m) = (0 :: r) :: M) (hw : (zM cu cg X (-2) Q P).map (pad m) = (0 :: t) :: N)
    {K₁ K₂ e u₀ g₀ a₀ b₀ : ℝ} (ha : α * u₀ ≤ a₀) (hb : β * g₀ ≤ b₀)
    (H : ∀ a b : ℝ, 0 ≤ a → a ≤ a₀ → 0 ≤ b → b ≤ b₀ → |ev1 b r| ≤ K₁ ∧ |ev2 a b M| ≤ K₂ ∧ |ev1 b t| ≤ K₁ ∧ |ev2 a b N| ≤ K₂)
    (k1 : β * K₁ ≤ e * (4 * X * 2 ^ (50 + s))) (k2 : α * K₂ ≤ e * (4 * X * 2 ^ (50 + s))) :
    Res e u₀ g₀ (polS s α β P) (polS s α β Q) := by
  intro u g u0 u1 g0 g1
  have a0 : (0 : ℝ) < α := by exact_mod_cast hα
  have b0 : (0 : ℝ) < β := by exact_mod_cast hβ
  obtain ⟨q1, q2, q3, q4⟩ := H (α * u) (β * g) (by positivity) ((mul_le_mul_of_nonneg_left u1 a0.le).trans ha) (by positivity)
    ((mul_le_mul_of_nonneg_left g1 b0.le).trans hb)
  have := part h1 h2 hα hβ hX hz u0 g0 q1 q2 k1 k2
  have := part h1 h2 hα hβ hX hw u0 g0 q3 q4 k1 k2
  push_cast at *
  exact ⟨by assumption, by assumption⟩

end Mathri.Special.BesselN
