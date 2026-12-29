/-
The sine of the binary64 Bessel functions of large arguments: `sin(X + Φ + jπ/128)` from the reduction `X = Kπ/128 + rh + rl` and the
phase `Φ = f + f'` (`wavF`), with its absolute error (`wavF_spec`), for `K + j` no multiple of 128.
-/
module

public import Mathri.Special.BesselJ.F64.FarTab
public import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.Sin Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The row `i` of the table, the reduction `rh + rl`, the phase `f + f'`. -/
def wavF (b : Bool) (i : ℕ) (rh rl f f' : Binary64) : Binary64 × Binary64 :=
  farKer b (scF i 0) (scF i 1) (scF i 2) (scF i 3) (t2s rh f).1 ((t2s rh f).2 + (rl + f'))

/-- **The sine.** -/
theorem wavF_spec (b : Bool) {i : ℕ} {k : ℤ} (hi : (i : ℤ) = k % 256) (hk : k % 128 ≠ 0) {rh rl f f' : Binary64} {R Φ E1 E2 : ℝ}
    (f1 : Fin64 rh) (f2 : Fin64 rl) (f3 : Fin64 f) (f4 : Fin64 f') (h1 : |val rh| ≤ 1229 / 100000) (h2 : |val rl| ≤ 1 / 2 ^ 57)
    (h3 : |val f| ≤ 853 / 100000) (h4 : |val f'| ≤ 1 / 2 ^ 58)
    (hR : |val rh + val rl - R| ≤ E1) (hΦ : |val f + val f' - Φ| ≤ E2) :
    Fin64 (wavF b i rh rl f f').1 ∧ Fin64 (wavF b i rh rl f f').2 ∧
      ∀ j B : ℕ, (j = 256 ∧ B = 2 ^ 193 ∨ j = 251 ∧ B = 2 ^ 189 ∧ |val (scF i 0)| ≤ 1 / 32) →
      |val (wavF b i rh rl f f').1 + val (wavF b i rh rl f f').2 - Real.sin (k * Real.pi / 128 + R + Φ)| ≤
        3 / 2 ^ 60 * |Real.sin (k * Real.pi / 128)| + 1 / 2 ^ 66 + B / 2 ^ 256 + (E1 + E2 + 1 / 2 ^ 107) ∧
      |val (wavF b i rh rl f f').2| ≤ 1 / 2 ^ 12 ∧ (|val (scF i 0)| ≤ 1 / 16 → |val (wavF b i rh rl f f').2| ≤ 1 / 2 ^ 15) := by
  have hi' : i < 256 := by omega
  obtain ⟨m1, m2⟩ := sincos_mod256 k
  rw [show (k % 256).toNat = i by omega] at m1 m2
  have T := tab_ok hi'
  rw [← m1, ← m2] at T
  have c9 : (2 : ℝ) ^ 0 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2, v1, v2⟩ := t2s_spec f1 f3 (by linarith only [h1, c9]) (by linarith only [h3, c9])
  have c10 : (2 : ℝ) ^ 0 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have s0 := abs_add_le (val rh) (val f)
  have e1 := round_err (val rh + val f)
  rw [← v1, show u = 1 / 2 ^ 53 by norm_num [u]] at e1
  have hη : η ≤ 1 / 2 ^ 1000 := by show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
  have a2 : |val (t2s rh f).2| ≤ 3 / 2 ^ 60 := by
    rw [show val (t2s rh f).2 = -(val (t2s rh f).1 - (val rh + val f)) by linarith only [v2], abs_neg]
    norm_num at e1 z ⊢; linarith only [e1, hη, z, s0, h1, h3]
  have a1 : |val (t2s rh f).1| ≤ 1 / 48 := by
    have := abs_le_of_sub e1
    norm_num at z this ⊢; linarith only [this, hη, z, s0, h1, h3]
  -- the low part
  have t1 := abs_add_le (val rl) (val f')
  obtain ⟨g3, -, e3⟩ := op_add f2 f4 (by norm_num at h2 h4 c10 ⊢; linarith only [t1, h2, h4, c10])
  have b3 := abs_le_of_sub e3
  have t2 := abs_add_le (val (t2s rh f).2) (val (rl + f'))
  have b4 : |val (rl + f')| ≤ 3 / 2 ^ 58 + 1 / 2 ^ 100 := by norm_num at h2 h4 b3 z ⊢; linarith only [t1, h2, h4, b3, z]
  obtain ⟨g4, -, e4⟩ := op_add g2 g3 (by norm_num at a2 b4 c10 ⊢; linarith only [t2, a2, b4, c10])
  have b5 := abs_le_of_sub e4
  have hl : |val ((t2s rh f).2 + (rl + f'))| ≤ 1 / 2 ^ 56 := by norm_num at a2 b4 b5 z ⊢; linarith only [t2, a2, b4, b5, z]
  obtain ⟨F1, F2, K⟩ := farKer_spec b T (sin_low hk) g1 g4 a1 hl
  refine ⟨F1, F2, fun j B hj => ?_⟩
  obtain ⟨K, Kl⟩ := K j B hj
  refine ⟨?_, Kl⟩
  -- the argument
  have L : |val (t2s rh f).1 + val ((t2s rh f).2 + (rl + f')) - (R + Φ)| ≤ E1 + E2 + 1 / 2 ^ 107 := by
    have q := abs_add_le (val ((t2s rh f).2 + (rl + f')) - (val (t2s rh f).2 + val (rl + f'))) (val (rl + f') - (val rl + val f'))
    have q1 := abs_add_le (val rh + val rl - R) (val f + val f' - Φ)
    have q2 := abs_add_le (val ((t2s rh f).2 + (rl + f')) - (val (t2s rh f).2 + val (rl + f')) + (val (rl + f') - (val rl + val f')))
      (val rh + val rl - R + (val f + val f' - Φ))
    rw [show val ((t2s rh f).2 + (rl + f')) - (val (t2s rh f).2 + val (rl + f')) + (val (rl + f') - (val rl + val f')) +
      (val rh + val rl - R + (val f + val f' - Φ)) = val (t2s rh f).1 + val ((t2s rh f).2 + (rl + f')) - (R + Φ) by linarith only [v2]] at q2
    norm_num at z e3 e4 h2 h4 a2 b4 ⊢
    linarith only [q, q1, q2, e3, e4, hR, hΦ, t1, t2, h2, h4, a2, b4, z]
  have D := (Real.abs_sin_sub_sin_le (k * Real.pi / 128 + (val (t2s rh f).1 + val ((t2s rh f).2 + (rl + f')))) (k * Real.pi / 128 + R + Φ)).trans
    ((le_of_eq (by congr 1; ring)).trans L)
  have q := abs_add_le (val (wavF b i rh rl f f').1 + val (wavF b i rh rl f f').2 -
      Real.sin (k * Real.pi / 128 + (val (t2s rh f).1 + val ((t2s rh f).2 + (rl + f')))))
    (Real.sin (k * Real.pi / 128 + (val (t2s rh f).1 + val ((t2s rh f).2 + (rl + f')))) - Real.sin (k * Real.pi / 128 + R + Φ))
  rw [sub_add_sub_cancel] at q
  exact q.trans (add_le_add K D)

/-- The sine at `kπ/128 + t` from below. -/
private theorem sin_near {θ t τ : ℝ} (ht : |t| ≤ τ) (hτ : τ ≤ 2081 / 100000) : |Real.sin θ| * (999 / 1000) - τ ≤ |Real.sin (θ + t)| := by
  have c1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have t2 : t ^ 2 ≤ (2081 / 100000) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ht.trans hτ) 2
  have c2 : 999 / 1000 ≤ Real.cos t := by norm_num at t2; linarith only [c1, t2]
  have a := abs_sub_abs_le_abs_sub (Real.sin θ * Real.cos t) (-(Real.cos θ * Real.sin t))
  rw [sub_neg_eq_add, ← Real.sin_add, abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith only [c2] : 0 < Real.cos t)] at a
  have b := mul_le_mul (Real.abs_cos_le_one θ) ((Real.abs_sin_le_abs (x := t)).trans ht) (abs_nonneg _) zero_le_one
  have c := mul_le_mul_of_nonneg_left c2 (abs_nonneg (Real.sin θ))
  linarith only [a, b, c]

/-- The sine from below, the low part, and the error for a small and for any other entry of the table. -/
private theorem wavF_core (b : Bool) {i : ℕ} {k : ℤ} (hi : (i : ℤ) = k % 256) (hk : k % 128 ≠ 0) {rh rl f f' : Binary64} {R Φ E1 E2 τ : ℝ}
    (f1 : Fin64 rh) (f2 : Fin64 rl) (f3 : Fin64 f) (f4 : Fin64 f') (h1 : |val rh| ≤ 1229 / 100000) (h2 : |val rl| ≤ 1 / 2 ^ 57)
    (h3 : |val f| ≤ 853 / 100000) (h4 : |val f'| ≤ 1 / 2 ^ 58) (hR : |val rh + val rl - R| ≤ E1) (hΦ : |val f + val f' - Φ| ≤ E2)
    (hT : |R + Φ| ≤ τ) (hτ : τ ≤ 2081 / 100000) {s S : ℝ} (es : |Real.sin (k * Real.pi / 128)| = s)
    (eS : |Real.sin (k * Real.pi / 128 + R + Φ)| = S) :
    Fin64 (wavF b i rh rl f f').1 ∧ Fin64 (wavF b i rh rl f f').2 ∧ 7 / 2 ^ 11 ≤ S ∧
      |val (wavF b i rh rl f f').2| ≤ 1 / 2 ^ 6 * (63 / 64 * S) ∧ s * (999 / 1000) ≤ S + τ ∧
      ((1 / 41 ≤ s ∧ |val (wavF b i rh rl f f').1 + val (wavF b i rh rl f f').2 - Real.sin (k * Real.pi / 128 + R + Φ)| ≤
          3 / 2 ^ 60 * s + 1 / 2 ^ 66 + 1 / 2 ^ 67 + (E1 + E2 + 1 / 2 ^ 107)) ∨
       (3 / 100 ≤ s ∧ |val (wavF b i rh rl f f').1 + val (wavF b i rh rl f f').2 - Real.sin (k * Real.pi / 128 + R + Φ)| ≤
          3 / 2 ^ 60 * s + 1 / 2 ^ 66 + 1 / 2 ^ 63 + (E1 + E2 + 1 / 2 ^ 107))) := by
  obtain ⟨F1, F2, K⟩ := wavF_spec b hi hk f1 f2 f3 f4 h1 h2 h3 h4 hR hΦ
  have N := sin_near (θ := k * Real.pi / 128) hT hτ
  have S1 := sin_low hk
  -- the entry of the table
  have T := (tab_ok (i := i) (by omega)).s'
  rw [← show (k % 256).toNat = i by omega, ← (sincos_mod256 k).1, show (k % 256).toNat = i by omega] at T
  have T1 := (tab_ok (i := i) (by omega)).s.2.1
  have q1 := abs_sub_abs_le_abs_sub (val (scF i 0)) (Real.sin (k * Real.pi / 128) - val (scF i 1))
  have q2 := abs_sub (Real.sin (k * Real.pi / 128)) (val (scF i 1))
  rw [show val (scF i 0) - (Real.sin (k * Real.pi / 128) - val (scF i 1)) = val (scF i 0) + val (scF i 1) - Real.sin (k * Real.pi / 128) by ring] at q1
  rw [← add_assoc] at N
  rw [es] at N S1 T q2 K
  rw [eS] at N
  have hsh : |val (scF i 0)| * (1 - 1 / 2 ^ 52) ≤ s * (1 + 1 / 2 ^ 100) := by linarith only [q1, q2, T, T1]
  have hS : 7 / 2 ^ 11 ≤ S := by norm_num at N S1 ⊢; linarith only [N, S1, hτ]
  obtain ⟨-, l1, l2⟩ := K 256 (2 ^ 193) (.inl ⟨rfl, rfl⟩)
  refine ⟨F1, F2, hS, ?_, by linarith only [N], ?_⟩
  · by_cases h : |val (scF i 0)| ≤ 1 / 16
    · refine (l2 h).trans ?_
      norm_num at hS ⊢; linarith only [hS]
    · have := not_le.1 h
      refine l1.trans ?_
      norm_num at hsh N ⊢; linarith only [this, hsh, N, hτ]
  by_cases h : |val (scF i 0)| ≤ 1 / 32
  · refine .inl ⟨S1, (K 251 (2 ^ 189) (.inr ⟨rfl, rfl, h⟩)).1.trans (le_of_eq ?_)⟩
    push_cast; norm_num
  · have := not_le.1 h
    refine .inr ⟨by norm_num at hsh ⊢; linarith only [this, hsh], (K 256 (2 ^ 193) (.inl ⟨rfl, rfl⟩)).1.trans (le_of_eq ?_)⟩
    push_cast; norm_num

/-- **The sine, relatively.** -/
theorem wavF_rel (b : Bool) {i : ℕ} {k : ℤ} (hi : (i : ℤ) = k % 256) (hk : k % 128 ≠ 0) {rh rl f f' : Binary64} {R Φ E1 E2 : ℝ}
    (f1 : Fin64 rh) (f2 : Fin64 rl) (f3 : Fin64 f) (f4 : Fin64 f') (h1 : |val rh| ≤ 1229 / 100000) (h2 : |val rl| ≤ 1 / 2 ^ 57)
    (h3 : |val f| ≤ 853 / 100000) (h4 : |val f'| ≤ 1 / 2 ^ 58) (hR : |val rh + val rl - R| ≤ E1) (hΦ : |val f + val f' - Φ| ≤ E2)
    (hT : |R + Φ| ≤ 2081 / 100000) (hE : E1 + E2 ≤ 7 / 2 ^ 67) :
    Fin64 (wavF b i rh rl f f').1 ∧ Fin64 (wavF b i rh rl f f').2 ∧ 7 / 2 ^ 11 ≤ |Real.sin (k * Real.pi / 128 + R + Φ)| ∧
      |val (wavF b i rh rl f f').2| ≤ 1 / 2 ^ 6 * (63 / 64 * |Real.sin (k * Real.pi / 128 + R + Φ)|) ∧
      |val (wavF b i rh rl f f').1 + val (wavF b i rh rl f f').2 - Real.sin (k * Real.pi / 128 + R + Φ)| ≤
        22 / 2 ^ 59 * |Real.sin (k * Real.pi / 128 + R + Φ)| := by
  generalize es : |Real.sin (k * Real.pi / 128)| = s
  generalize eS : |Real.sin (k * Real.pi / 128 + R + Φ)| = S
  obtain ⟨F1, F2, hS, hl, N, D⟩ := wavF_core b hi hk f1 f2 f3 f4 h1 h2 h3 h4 hR hΦ hT le_rfl es eS
  refine ⟨F1, F2, hS, hl, ?_⟩
  rcases D with ⟨hs, d⟩ | ⟨hs, d⟩ <;> refine d.trans ?_ <;> clear d <;> norm_num at hE N hs hS ⊢ <;> linarith only [hE, N, hs, hS]

/-- The same for a tiny phase. -/
theorem wavF_rel' (b : Bool) {i : ℕ} {k : ℤ} (hi : (i : ℤ) = k % 256) (hk : k % 128 ≠ 0) {rh rl f f' : Binary64} {R Φ E1 E2 : ℝ}
    (f1 : Fin64 rh) (f2 : Fin64 rl) (f3 : Fin64 f) (f4 : Fin64 f') (h1 : |val rh| ≤ 1229 / 100000) (h2 : |val rl| ≤ 1 / 2 ^ 57)
    (h3 : |val f| ≤ 853 / 100000) (h4 : |val f'| ≤ 1 / 2 ^ 58) (hR : |val rh + val rl - R| ≤ E1) (hΦ : |val f + val f' - Φ| ≤ E2)
    (hT : |R + Φ| ≤ 13 / 1000) (hE : E1 + E2 ≤ 4 / 2 ^ 67) :
    |val (wavF b i rh rl f f').1 + val (wavF b i rh rl f f').2 - Real.sin (k * Real.pi / 128 + R + Φ)| ≤
      8 / 2 ^ 59 * |Real.sin (k * Real.pi / 128 + R + Φ)| := by
  generalize es : |Real.sin (k * Real.pi / 128)| = s
  generalize eS : |Real.sin (k * Real.pi / 128 + R + Φ)| = S
  obtain ⟨F1, F2, hS, hl, N, D⟩ := wavF_core b hi hk f1 f2 f3 f4 h1 h2 h3 h4 hR hΦ hT (by norm_num) es eS
  rcases D with ⟨hs, d⟩ | ⟨hs, d⟩ <;> refine d.trans ?_ <;> clear d <;> norm_num at hE N hs hS ⊢ <;> linarith only [hE, N, hs, hS]

end Mathri.Special.BesselJ.F64
