/-
The end of `Mathri.Special.CompEllint3.F64.Pair` for large `|n|`, `n < 1`: `(π/2)/√((1 - n) X)` and `(k²/n) J`, a sum in which nothing
cancels (`Mathri.Real.compPi_part`).
-/
module

public import Mathri.Special.CompEllint3.F64.EndP
import Mathri.Special.CompEllint3.F64.EndKNd
import Mathri.Special.F64.DqDiv
import Mathri.Special.Real.CelPi
import Mathri.Special.Real.CelFar
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k n : Binary64} {σ e : ℝ} {j : ℤ} {b : Bool} {N Y p n₁ m : Pair}

/-- The first part, `(π/2)/√((1 - n) X)` by the scaled `1 - n`. -/
theorem part_one {U X : ℝ} (w : Wp 0 (5 / 4) 54 n₁ U) (hp : Wp (2 ^ 18) (11 / 2) 55 p X) (U0 : 0 < U) (X0 : 0 < X) :
    Wp (2 ^ 19) 8 110 (pDiv b pPio2 (pSqrt b (pMul b n₁ p))) (Real.pi / 2 / √(U * X)) := by
  have UX := mul_pos U0 X0
  have a := w.mul b hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => by rcases h with h | h; exacts [absurd h U0.ne', absurd h X0.ne'])
  have c := a.sqrt b UX (by norm_num) (by norm_num) (by norm_num)
  exact (pPio2_wp.div b c (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (Real.sqrt_pos.2 UX).ne').mono
    (by norm_num) (by norm_num) (by norm_num)

/-- What the second part satisfies, by the size `V` of the result. -/
def Part (e V T : ℝ) (q : Pair) : Prop :=
  Fin64 q.1 ∧ Fin64 q.2 ∧ |val q.1| ≤ 3 * V ∧ |val q.2| ≤ 1 / 2 ^ 48 * V ∧ |val q.1 + val q.2 - T| ≤ e / 2 ^ 100 * V

/-- The second part, where `k²` counts. -/
theorem part_two {X J H M V : ℝ} (S : ScOk n σ j) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 54) (wN : Wp (2 ^ 15) (5 / 4) 143 N (H * X))
    (wY : Wp (e * 2 ^ 100) (9 / 8) 83 Y (X * J)) (wm : Wp 0 (5 / 4) 181 m M) (X0 : 0 < X) (H0 : 1 / 2 ^ 90 ≤ H) (H8 : H ≤ 8)
    (M0 : 1 / 2 ^ 180 ≤ M) (M1 : M ≤ 1) (J0 : 3 / 8 ≤ J) (J1 : J ≤ 2 ^ 56) (hV : 3 / 8 ≤ V) (hT : M * J / H * 2 ^ j ≤ V) :
    Part (e * 2 ^ 100 + 2 ^ 20) V (-σ * (M * J / H * 2 ^ j)) ((pDiv b (pMul b Y m) N).1 * (cSc n).j, (pDiv b (pMul b Y m) N).2 * (cSc n).j) := by
  have Hp : 0 < H := lt_of_lt_of_le (by positivity) H0
  have Mp : 0 < M := lt_of_lt_of_le (by positivity) M0
  have Jp : 0 < J := by linarith only [J0]
  have E : e * 2 ^ 100 ≤ 2 ^ 47 := by norm_num at e1 ⊢; linarith only [e1]
  have E' : 0 ≤ e * 2 ^ 100 := by positivity
  have w1 := wY.pmul b wm (by norm_num at e1 ⊢; linarith only [e1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => by rcases h with h | h; exacts [absurd h (mul_pos X0 Jp).ne', absurd h Mp.ne'])
  have w2 := w1.div b wN (by norm_num at e1 ⊢; linarith only [e1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
  rw [show X * J * M / (H * X) = M * J / H by field_simp] at w2
  have Z0 : 1 / 2 ^ 190 ≤ M * J / H := by
    rw [le_div_iff₀ Hp]
    have := mul_le_mul M0 J0 (by norm_num) Mp.le
    norm_num at this ⊢; linarith only [this, H8]
  have Z1 : M * J / H ≤ 2 ^ 190 := by
    rw [div_le_iff₀ Hp]
    have := mul_le_mul M1 J1 Jp.le zero_le_one
    norm_num at this H0 ⊢; linarith only [this, H0]
  have Zp : 0 < M * J / H := by positivity
  have az := abs_of_pos Zp
  have w3 := w2.size (n' := 190) (.inr (by rw [az]; exact Z0)) (by rw [az]; exact Z1)
  obtain ⟨f1, f2, c1, c2⟩ := scale_pair (σ := -σ) (m := j) w3 Zp.ne' le_rfl (by norm_num at E ⊢; linarith only [E]) (by norm_num) S.sj.1
    (by rcases S.σ1 with s | s <;> rw [s] <;> norm_num) (by rw [S.sj.2]; ring) S.j0 S.j1
  rw [az] at c1 c2
  have t0 : 0 < M * J / H * 2 ^ j := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * V := by
    linarith only [hV, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (3 / 8))]
  have aT : |-σ * (M * J / H * 2 ^ j)| = M * J / H * 2 ^ j := by
    have : |-σ * (M * J / H * 2 ^ j)| = |M * J / H * 2 ^ j| := by rcases S.σ1 with s | s <;> rw [s] <;> simp
    rw [this, abs_of_pos t0]
  generalize M * J / H * 2 ^ j = T at *
  have Vp : 0 < V := by linarith only [hV]
  have k1 : (e * 2 ^ 100 + 0 + 2 ^ 15 + 2 ^ 15 + 2 ^ 17 + 1) / 2 ^ 100 * T ≤ (e * 2 ^ 100 + 2 ^ 19) / 2 ^ 100 * V := by
    refine mul_le_mul (div_le_div_of_nonneg_right ?_ (by positivity)) hT t0.le (by positivity)
    norm_num; linarith only []
  have c1' : |val ((pDiv b (pMul b Y m) N).1 * (cSc n).j) + val ((pDiv b (pMul b Y m) N).2 * (cSc n).j) - -σ * T| ≤ (e * 2 ^ 100 + 2 ^ 20) / 2 ^ 100 * V := by
    refine c1.trans ?_
    have : (e * 2 ^ 100 + 2 ^ 20) / 2 ^ 100 * V = (e * 2 ^ 100 + 2 ^ 19) / 2 ^ 100 * V + 2 ^ 19 / 2 ^ 100 * V := by ring
    rw [this]; linarith only [k1, t1, Vp]
  have c2' : |val ((pDiv b (pMul b Y m) N).2 * (cSc n).j)| ≤ 1 / 2 ^ 48 * V := by linarith only [c2, t1, hT, Vp]
  refine ⟨f1, f2, ?_, c2', c1'⟩
  have g : (e * 2 ^ 100 + 2 ^ 20) / 2 ^ 100 * V ≤ 1 / 2 ^ 10 * V :=
    mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; norm_num at E ⊢; linarith only [E]) Vp.le
  have a := abs_le.1 (c1'.trans g)
  have c := abs_le.1 c2'
  have t := abs_le.1 aT.le
  exact abs_le.2 ⟨by linarith only [a.1, c.2, t.1, hT, Vp], by linarith only [a.2, c.1, t.2, hT, Vp]⟩

/-- The second part, where `k²` does not count. -/
theorem part_zero {X J H M V : ℝ} (S : ScOk n σ j) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 54) (wN : Wp (2 ^ 15) (5 / 4) 143 N (H * X))
    (wY : Wp (e * 2 ^ 100) (9 / 8) 83 Y (X * J)) (f1 : Fin64 m.1) (f2 : Fin64 m.2) (z1 : val m.1 = 0) (z2 : val m.2 = 0) (X0 : 0 < X) (X2 : X ≤ 2)
    (H0 : 1 / 2 ^ 90 ≤ H) (H8 : H ≤ 8) (M0 : 0 ≤ M) (M1 : M ≤ 1 / 2 ^ 180) (J0 : 0 ≤ J) (J1 : J ≤ 16) (hV : 3 / 8 ≤ V) :
    Part (e * 2 ^ 100 + 2 ^ 20) V (-σ * (M * J / H * 2 ^ j)) ((pDiv b (pMul b Y m) N).1 * (cSc n).j, (pDiv b (pMul b Y m) N).2 * (cSc n).j) := by
  have Hp : 0 < H := lt_of_lt_of_le (by positivity) H0
  have HX := mul_pos Hp X0
  have Vp : 0 < V := by linarith only [hV]
  have wm : Wp 0 0 1 m 0 := ⟨f1, f2, .inl rfl, by rw [abs_zero]; positivity, by rw [z2, abs_zero, mul_zero], by rw [z1, z2]; simp⟩
  have w1 := wY.pmul b wm (by norm_num at e1 ⊢; linarith only [e1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => ⟨by
      rw [abs_of_nonneg (by positivity)]
      have := mul_le_mul X2 J1 J0 zero_le_two
      exact this.trans (by norm_num), by rw [abs_zero]; positivity⟩)
  rw [mul_zero] at w1
  have y2 : val (pMul b Y m).2 = 0 := abs_eq_zero.1 (le_antisymm (by have := w1.ln; rwa [abs_zero, mul_zero] at this) (abs_nonneg _))
  have y1 : val (pMul b Y m).1 = 0 := by
    have := w1.err; rw [abs_zero, mul_zero, y2, add_zero, sub_zero] at this; exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  obtain ⟨g1, g2, d1, d2⟩ := div_zero_ok b w1.fh w1.fl y1 y2 wN HX.ne'
    (by rw [abs_of_pos HX]; have := mul_le_mul H8 X2 X0.le (by norm_num); linarith only [this]) (by norm_num) (by norm_num)
  have r0 : (0 : ℝ) < 2 ^ j := by positivity
  have r2 : (2 : ℝ) ^ j ≤ 2 := by
    calc (2 : ℝ) ^ j ≤ 2 ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) S.j1
      _ = 2 := by norm_num
  have aj : |val (cSc n).j| ≤ 2 := by
    rw [S.sj.2, abs_neg]
    have : |σ * 2 ^ j| = |2 ^ j| := by rcases S.σ1 with s | s <;> rw [s] <;> simp
    rw [this, abs_of_pos r0]; exact r2
  obtain ⟨h1, h2, -⟩ := op_mul g1 S.sj.1 (by rw [d1, zero_mul, abs_zero]; positivity)
  rw [d1, zero_mul, roundAt_of_onGrid onGrid_zero] at h2
  have a : |val (pDiv b (pMul b Y m) N).2 * val (cSc n).j| ≤ 1 / 2 ^ 150 * 2 := by
    rw [abs_mul]; exact mul_le_mul d2 aj (abs_nonneg _) (by positivity)
  obtain ⟨h3, -, h4⟩ := op_mul g2 S.sj.1 (a.trans (by norm_num))
  have c2 : |val ((pDiv b (pMul b Y m) N).2 * (cSc n).j)| ≤ 1 / 2 ^ 140 := by
    have := abs_sub_abs_le_abs_sub (val ((pDiv b (pMul b Y m) N).2 * (cSc n).j)) (val (pDiv b (pMul b Y m) N).2 * val (cSc n).j)
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 := by norm_num
    norm_num at *; linarith only [this, h4, a, t]
  have T0 : 0 ≤ M * J / H * 2 ^ j := by positivity
  have T1 : M * J / H * 2 ^ j ≤ 1 / 2 ^ 85 := by
    have a := mul_le_mul M1 J1 J0 (by positivity)
    have c : M * J / H ≤ 1 / 2 ^ 86 := by
      rw [div_le_iff₀ Hp]; norm_num at a H0 ⊢; linarith only [a, H0]
    refine (mul_le_mul c r2 r0.le (by positivity)).trans (by norm_num)
  refine ⟨h1, h3, by change |val ((pDiv b (pMul b Y m) N).1 * (cSc n).j)| ≤ _; rw [h2, abs_zero]; positivity, ?_, ?_⟩
  · change |val ((pDiv b (pMul b Y m) N).2 * (cSc n).j)| ≤ _; norm_num at *; linarith only [c2, hV]
  · change |val ((pDiv b (pMul b Y m) N).1 * (cSc n).j) + val ((pDiv b (pMul b Y m) N).2 * (cSc n).j) - _| ≤ _
    rw [h2, zero_add]
    have aT : |-σ * (M * J / H * 2 ^ j)| = M * J / H * 2 ^ j := by
      have : |-σ * (M * J / H * 2 ^ j)| = |M * J / H * 2 ^ j| := by rcases S.σ1 with s | s <;> rw [s] <;> simp
      rw [this, abs_of_nonneg T0]
    have c := abs_sub (val ((pDiv b (pMul b Y m) N).2 * (cSc n).j)) (-σ * (M * J / H * 2 ^ j))
    rw [aT] at c
    have eV : 2 ^ 20 / 2 ^ 100 * V ≤ (e * 2 ^ 100 + 2 ^ 20) / 2 ^ 100 * V :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [mul_nonneg e0 (by positivity : (0 : ℝ) ≤ 2 ^ 100)]) (by positivity)) Vp.le
    refine le_trans ?_ eV
    norm_num at *; linarith only [c, c2, T1, hV]

/-- The two parts with the scale `R = 2^j`. -/
theorem part_sum {ν μ M J R q ν' X U : ℝ} (R0 : 0 < R) (hq : q = R * R) (hσ : σ = 1 ∨ σ = -1) (hν : ν = σ * ν') (N0 : 0 < ν') (hU : U = q * μ) :
    (Real.pi / 2 / √(μ * X) - M / ν * J) / R = Real.pi / 2 / √(U * X) + -σ * (M * J / (ν' * q) * R) := by
  have e : √(U * X) = R * √(μ * X) := by
    rw [hU, hq, show R * R * μ * X = R ^ 2 * (μ * X) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq R0.le]
  have i : M / ν * J / R = σ * (M * J / (ν' * q) * R) := by
    rw [hν, hq]
    rcases hσ with h | h <;> rw [h] <;> field_simp
  rw [e, sub_div, i]
  ring

/-- The size of the integral for large `|n|`. -/
theorem far_size {X P B J : ℝ} (s0 : 0 < P) (hP : P ^ 2 = X) (X2 : X ≤ 2) (l : Real.pi / 2 / (P * (1 + P)) ≤ J)
    (u : J ≤ Real.pi / 2 / (P * (1 + P)) / B) :
    3 / 8 ≤ J ∧ (1 / 2 ^ 27 ≤ P → 1 / 2 ^ 27 ≤ B → J ≤ 2 ^ 56) ∧ (1 / 4 ≤ X → 1 / 2 ≤ B → J ≤ 16) := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have c0 : 0 < P * (1 + P) := by positivity
  have g : ∀ {t w : ℝ}, 0 < t → 0 < w → t ≤ P * (1 + P) → w ≤ B → J ≤ 2 / t / w := fun {t w} t0 w0 ht hw => by
    refine u.trans ?_
    have a : Real.pi / 2 / (P * (1 + P)) ≤ 2 / t := div_le_div₀ zero_le_two (by linarith only [p4]) t0 ht
    exact div_le_div₀ (by positivity) a w0 hw
  have hP2 : P ≤ 3 / 2 := le_of_sq_le_sq (by rw [hP]; linarith only [X2]) (by norm_num)
  refine ⟨?_, fun hp hb => ?_, fun hx hb => ?_⟩
  · refine le_trans ?_ l
    have := mul_le_mul hP2 (by linarith only [hP2] : 1 + P ≤ 5 / 2) (by positivity) (by norm_num)
    rw [le_div_iff₀ c0]; linarith only [this, p3]
  · refine (g (t := 1 / 2 ^ 27) (w := 1 / 2 ^ 27) (by positivity) (by positivity) ?_ hb).trans (by norm_num)
    have := mul_le_mul_of_nonneg_left (by linarith only [s0] : 1 ≤ 1 + P) s0.le
    linarith only [this, hp]
  · refine (g (t := 1 / 4) (w := 1 / 2) (by norm_num) (by norm_num) ?_ hb).trans (by norm_num)
    rw [mul_add, mul_one, ← sq, hP]; linarith only [hx, s0]

/-- **`Π` for large `|n|`, `n < 1`.** -/
theorem end_far (k0 : 0 ≤ val k) (k1 : val k < 1) (n1 : val n < 1) (S : ScOk n σ j) (h1 : val k < |val n|) (h2 : 1 / 2 ^ 90 < |val n|) (z : Binary64)
    (hβ : 1 / 2 ^ 27 ≤ √(1 - val k ^ 2)) (hX : 1 / 2 ^ 27 ≤ √(1 - val k ^ 2 / val n)) (X0 : 0 < 1 - val k ^ 2 / val n)
    (X1 : 1 - val k ^ 2 ≤ 2 * (1 - val k ^ 2 / val n)) (X2 : 1 - val k ^ 2 / val n ≤ 2) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 54)
    (hm : (Wp 0 (5 / 4) 181 m (val k ^ 2) ∧ 1 / 2 ^ 180 ≤ val k ^ 2) ∨ (val k ≤ 1 / 2 ^ 90 ∧ Fin64 m.1 ∧ Fin64 m.2 ∧ val m.1 = 0 ∧ val m.2 = 0))
    (wU : Wp 0 (5 / 4) 54 n₁ (2 ^ (2 * j) * (1 - val n))) (U0 : 1 / 2 ^ 53 ≤ 2 ^ (2 * j) * (1 - val n)) (U1 : 2 ^ (2 * j) * (1 - val n) ≤ 12)
    (wp : Wp (2 ^ 18) (11 / 2) 55 p (1 - val k ^ 2 / val n))
    (wN : Wp (2 ^ 15) (5 / 4) 143 N (|val n| * 2 ^ (2 * j) * (1 - val k ^ 2 / val n)))
    (wY : Wp (e * 2 ^ 100) (9 / 8) 83 Y ((1 - val k ^ 2 / val n) * cJ 1 √(1 - val k ^ 2) √(1 - val k ^ 2 / val n) 0 (√(1 - val k ^ 2 / val n))⁻¹)) :
    Near (e + 1 / 2 ^ 78) (cEnd b true false k (cSc n).r (cSc n).j z m p N n₁ Y) (incP (val n) (val k ^ 2) (Real.pi / 2)) := by
  have M0 := sq_nonneg (val k)
  have M1 : val k ^ 2 < 1 := by have := mul_lt_mul'' k1 k1 k0 k0; rw [sq]; linarith only [this]
  have N0 : 0 < |val n| := lt_of_lt_of_le (by positivity) h2.le
  have nz : val n ≠ 0 := abs_pos.1 N0
  have hN : val k ^ 2 / val n < 1 := by linarith only [X0]
  have hnm : val k ^ 2 ≤ val n ^ 2 := by rw [← sq_abs (val n)]; exact pow_le_pow_left₀ k0 h1.le 2
  obtain ⟨H0, H8, -, -⟩ := num_sizes S h1 h2
  have part := compPi_part M0 M1 n1 nz hN hnm
  obtain ⟨pl, pu⟩ := compPi_size M0 M1 n1
  have β0 : 0 < √(1 - val k ^ 2) := lt_of_lt_of_le (by positivity) hβ
  have s0 : 0 < √(1 - val k ^ 2 / val n) := Real.sqrt_pos.2 X0
  obtain ⟨jl, ju⟩ := cJ0_size β0 (Real.sqrt_le_one.2 (by linarith only [M0])) s0
  have F := compPi_far M0 M1 n1 nz hN
  obtain ⟨J0, J1, J2⟩ := far_size s0 (Real.sq_sqrt X0.le) X2 jl ju
  replace J1 := J1 hX hβ
  have hβ2 : val k ≤ 1 / 2 ^ 90 → 1 / 2 ≤ √(1 - val k ^ 2) := fun h => Real.le_sqrt_of_sq_le (by
    have := mul_le_mul h h k0 (by positivity); norm_num at this ⊢; linarith only [this, sq (val k)])
  generalize cJ 1 √(1 - val k ^ 2) √(1 - val k ^ 2 / val n) 0 (√(1 - val k ^ 2 / val n))⁻¹ = J at *
  generalize incP (val n) (val k ^ 2) (Real.pi / 2) = Q at *
  have R0 : (0 : ℝ) < 2 ^ j := by positivity
  have qq : (2 : ℝ) ^ (2 * j) = 2 ^ j * 2 ^ j := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have Up : 0 < 2 ^ (2 * j) * (1 - val n) := lt_of_lt_of_le (by positivity) U0
  have μ0 : 0 < 1 - val n := by linarith only [n1]
  have w1 := part_one (b := b) wU wp Up X0
  have sum := part_sum (σ := σ) (M := val k ^ 2) (J := J) (X := 1 - val k ^ 2 / val n) R0 qq S.σ1 S.sn N0 (rfl : 2 ^ (2 * j) * (1 - val n) = _)
  rw [← F] at sum
  -- the root of the scaled `1 - n`
  have eU : √(2 ^ (2 * j) * (1 - val n)) = 2 ^ j * √(1 - val n) := by
    rw [qq, ← sq, Real.sqrt_mul (by positivity), Real.sqrt_sq R0.le]
  have u0 : 0 < √(1 - val n) := Real.sqrt_pos.2 μ0
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have V0 : 3 / 8 ≤ Q / 2 ^ j := by
    have a : √(2 ^ (2 * j) * (1 - val n)) ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [U1]⟩
    rw [eU] at a
    have c : 3 / 8 * (2 ^ j * √(1 - val n)) ≤ Real.pi / 2 := by linarith only [a, p3]
    rw [le_div_iff₀ R0]
    refine le_trans ?_ pl
    rw [le_div_iff₀ u0]; linarith only [c]
  have V1 : Q / 2 ^ j ≤ 2 ^ 70 := by
    have a : 1 / 2 ^ 27 ≤ √(2 ^ (2 * j) * (1 - val n)) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) U0)
    have c := mul_le_mul (mul_le_mul (by linarith only [p4] : Real.pi / 2 ≤ 2) (inv27 a) (by positivity) (by norm_num)) (inv27 hβ) (by positivity) (by positivity)
    rw [eU] at c
    rw [div_le_iff₀ R0]
    refine pu.trans ?_
    have g : Real.pi / 2 / √(1 - val n) / √(1 - val k ^ 2) = Real.pi / 2 * (1 / (2 ^ j * √(1 - val n))) * (1 / √(1 - val k ^ 2)) * 2 ^ j := by
      field_simp
    rw [g]
    exact mul_le_mul_of_nonneg_right (c.trans (by norm_num)) R0.le
  have Vp : 0 < Q / 2 ^ j := by linarith only [V0]
  have Hp : 0 < |val n| * 2 ^ (2 * j) := lt_of_lt_of_le (by positivity) H0
  have T0 : 0 ≤ val k ^ 2 * J / (|val n| * 2 ^ (2 * j)) * 2 ^ j := by
    have : 0 ≤ J := by linarith only [J0]
    positivity
  have aT : |-σ * (val k ^ 2 * J / (|val n| * 2 ^ (2 * j)) * 2 ^ j)| = val k ^ 2 * J / (|val n| * 2 ^ (2 * j)) * 2 ^ j := by
    have : ∀ t : ℝ, |-σ * t| = |t| := fun t => by rcases S.σ1 with s | s <;> rw [s] <;> simp
    rw [this, abs_of_nonneg T0]
  have hT : val k ^ 2 * J / (|val n| * 2 ^ (2 * j)) * 2 ^ j ≤ Q / 2 ^ j := by
    have c : (Real.pi / 2 / √((1 - val n) * (1 - val k ^ 2 / val n)) - Q) / 2 ^ j = Real.pi / 2 / √(2 ^ (2 * j) * (1 - val n) * (1 - val k ^ 2 / val n)) - Q / 2 ^ j := by
      have := part_sum (σ := 1) (M := 0) (J := 0) (X := 1 - val k ^ 2 / val n) R0 qq (.inl rfl) (one_mul (1 : ℝ)).symm one_pos (rfl : 2 ^ (2 * j) * (1 - val n) = _)
      rw [sub_div]; congr 1; simpa using this
    have d : val k ^ 2 / val n * J = Real.pi / 2 / √((1 - val n) * (1 - val k ^ 2 / val n)) - Q := by rw [F]; ring
    rw [← aT, ← sub_eq_iff_eq_add'.2 sum, ← neg_sub, abs_neg, ← c, ← d, abs_div, abs_of_pos R0]
    exact div_le_div_of_nonneg_right part R0.le
  -- the two parts
  have P2 : Part (e * 2 ^ 100 + 2 ^ 20) (Q / 2 ^ j) (-σ * (val k ^ 2 * J / (|val n| * 2 ^ (2 * j)) * 2 ^ j))
      ((pDiv b (pMul b Y m) N).1 * (cSc n).j, (pDiv b (pMul b Y m) N).2 * (cSc n).j) := by
    rcases hm with ⟨wm, m1⟩ | ⟨hk, f1, f2, z1, z2⟩
    · exact part_two S e0 e1 wN wY wm X0 H0 H8 m1 M1.le J0 J1 V0 hT
    · have m2 : val k ^ 2 ≤ 1 / 2 ^ 180 := by
        have := mul_le_mul hk hk k0 (by positivity); rw [sq]; norm_num at this ⊢; exact this
      exact part_zero S e0 e1 wN wY f1 f2 z1 z2 X0 X2 H0 H8 M0 m2 (by linarith only [J0]) (J2 (by norm_num at m2 ⊢; linarith only [X1, m2]) (hβ2 hk)) V0
  rw [cEnd_far]
  generalize val k ^ 2 * J / (|val n| * 2 ^ (2 * j)) * 2 ^ j = T at *
  have C0 : 0 < Real.pi / 2 / √(2 ^ (2 * j) * (1 - val n) * (1 - val k ^ 2 / val n)) := by have := Real.sqrt_pos.2 (mul_pos Up X0); positivity
  generalize Real.pi / 2 / √(2 ^ (2 * j) * (1 - val n) * (1 - val k ^ 2 / val n)) = C at *
  generalize pDiv b pPio2 (pSqrt b (pMul b n₁ p)) = c at *
  generalize ((pDiv b (pMul b Y m) N).1 * (cSc n).j, (pDiv b (pMul b Y m) N).2 * (cSc n).j) = d at *
  have eQ : Q = Q / 2 ^ j * val (cSc n).r * val (d64 0x3ff0000000000000) := by rw [S.r.2, dq_one_ok.2]; field_simp
  generalize Q / 2 ^ j = V at *
  obtain ⟨g1, g2, g3, g4, g5⟩ := P2
  have C2 : C ≤ 2 * V := by linarith only [sum, (abs_le.1 aT.le).1, hT]
  have aC := abs_of_pos C0
  have l1 := w1.ln
  have r1 := w1.err
  rw [aC] at l1 r1
  have s1 : |val c.1| ≤ 3 * V := by
    have a := abs_le.1 l1; have b' := abs_le.1 r1
    exact abs_le.2 ⟨by linarith only [a.1, a.2, b'.1, C0, C2], by linarith only [a.1, a.2, b'.2, C0, C2]⟩
  have E : e * 2 ^ 100 ≤ 2 ^ 46 := by norm_num at e1 ⊢; linarith only [e1]
  have A := add_any (n := 70) (e₁ := 2 ^ 20) w1.fh w1.fl g1 g2 Vp (le_trans (by norm_num) V0) V1 (by norm_num) s1 g3 (by linarith only [l1, C2, C0]) g4
    (by linarith only [r1, C2, C0]) g5 sum.symm (by norm_num at E ⊢; linarith only [E])
  exact near_of (i := j) (j := 0) A (by norm_num) (by norm_num; linarith only []) (le_trans (by norm_num) V0) V1 S.r.1 dq_one_ok.1 (by have := S.j0; omega) S.j1
    (by norm_num) le_rfl (by rw [S.r.2]; exact abs_of_pos R0) (by rw [dq_one_ok.2]; norm_num) eQ

end Mathri.Special.CompEllint3.F64
