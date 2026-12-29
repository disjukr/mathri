/-
Sums and scalings of pairs of doubles for `Mathri.Special.Ellint3.F64.Join`, by absolute errors: `pAd2` of pairs of any signs (`add_abs`), and
a pair times a power of two (`scl_near`, `Wp.scl`).
-/
module

public import Mathri.Special.F64.Wp
import Mathri.Special.CompEllint3.F64.Num
import Mathri.Special.F64.RootScale
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.RootFaithful (onGrid_scale_down)
open Mathri.Special.CompEllint3.F64 (scale_sgn)

set_option exponentiation.threshold 2000

variable {k l M X σ : ℝ} {n n' : ℕ} {e : ℤ} {p q : Pair}

/-- **A sum of pairs of any signs**, `M` their size: the sum itself can be much smaller. -/
theorem add_abs (fp : Fin64 p.1) (fp' : Fin64 p.2) (fq : Fin64 q.1) (fq' : Fin64 q.2) (lo : 1 / 2 ^ 850 ≤ M)
    (p1 : |val p.1| ≤ 2 * M) (q1 : |val q.1| ≤ 2 * M) (p2 : |val p.2| ≤ 1 / 2 ^ 44 * M) (q2 : |val q.2| ≤ 1 / 2 ^ 44 * M)
    (P1 : |val p.1| ≤ 2 ^ 890) (Q1 : |val q.1| ≤ 2 ^ 890) (P2 : |val p.2| ≤ 2 ^ 890) (Q2 : |val q.2| ≤ 2 ^ 890) :
    Fin64 (pAd2 p q).1 ∧ Fin64 (pAd2 p q).2 ∧
      |val (pAd2 p q).1 + val (pAd2 p q).2 - (val p.1 + val p.2 + (val q.1 + val q.2))| ≤ 1 / 2 ^ 90 * M ∧ |val (pAd2 p q).2| ≤ 1 / 2 ^ 49 * M := by
  have b9 : (2 : ℝ) ^ 890 * 2 ^ 6 ≤ 2 ^ 900 := by norm_num
  have b10 : (2 : ℝ) ^ 890 * 2 ^ 6 + 1 ≤ 2 ^ 1000 := by norm_num
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 * M := by linarith only [lo, (by norm_num : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 150 * (1 / 2 ^ 850))]
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 10 := by norm_num
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) lo
  have B0 : (0 : ℝ) < 2 ^ 890 := by positivity
  obtain ⟨f1, f2, v1, v2⟩ := t2s_spec fp fq (by linarith only [P1, b9, B0]) (by linarith only [Q1, b9, B0])
  have r := rerr (val p.1 + val q.1)
  rw [← v1] at r
  have s1 := abs_add_le (val p.1) (val q.1)
  have t : |val (t2s p.1 q.1).2| ≤ 1 / 2 ^ 53 * |val p.1 + val q.1| + 1 / 2 ^ 1000 := by
    rw [show val (t2s p.1 q.1).2 = -(val (t2s p.1 q.1).1 - (val p.1 + val q.1)) by linarith only [v2], abs_neg]; exact r
  have hs := abs_sub_abs_le_abs_sub (val (t2s p.1 q.1).1) (val p.1 + val q.1)
  have a2 := abs_add_le (val p.2) (val q.2)
  obtain ⟨g1, -, e1⟩ := op_add fp' fq' (by linarith only [a2, P2, Q2, b10, B0])
  have w := abs_sub_abs_le_abs_sub (val (p.2 + q.2)) (val p.2 + val q.2)
  have a3 := abs_add_le (val (t2s p.1 q.1).2) (val (p.2 + q.2))
  obtain ⟨g2, -, e2⟩ := op_add f2 g1 (by linarith only [a3, w, e1, a2, P2, Q2, t, s1, P1, Q1, b10, B0, t1])
  have c := abs_sub_abs_le_abs_sub (val ((t2s p.1 q.1).2 + (p.2 + q.2))) (val (t2s p.1 q.1).2 + val (p.2 + q.2))
  have eS : val (t2s p.1 q.1).2 = val p.1 + val q.1 - val (t2s p.1 q.1).1 := by linarith only [v2]
  show Fin64 (pF2 _ _).1 ∧ Fin64 (pF2 _ _).2 ∧ |val (pF2 _ _).1 + val (pF2 _ _).2 - _| ≤ _ ∧ |val (pF2 _ _).2| ≤ _
  unfold pF2
  generalize (t2s p.1 q.1).1 = s at *
  generalize (t2s p.1 q.1).2 + (p.2 + q.2) = y at *
  -- sizes
  have cM : |val y| ≤ 1 / 2 ^ 42 * M := by linarith only [c, e2, a3, w, e1, a2, p2, q2, t, s1, p1, q1, t0, M0]
  have cB : |val y| ≤ 2 ^ 890 * 4 := by linarith only [c, e2, a3, w, e1, a2, P2, Q2, t, s1, P1, Q1, t1, B0, (by norm_num : (1 : ℝ) ≤ 2 ^ 890)]
  have sM : |val s| ≤ 5 * M := by linarith only [hs, r, s1, p1, q1, t0, M0]
  have sB : |val s| ≤ 2 ^ 890 * 4 := by linarith only [hs, r, s1, P1, Q1, t1, B0, (by norm_num : (1 : ℝ) ≤ 2 ^ 890)]
  have ey : |val y - (val (t2s p.1 q.1).2 + (val p.2 + val q.2))| ≤ 1 / 2 ^ 94 * M := by
    have := abs_add_le (val y - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) (val (p.2 + q.2) - (val p.2 + val q.2))
    rw [show val y - (val (t2s p.1 q.1).2 + val (p.2 + q.2)) + (val (p.2 + q.2) - (val p.2 + val q.2)) = val y - (val (t2s p.1 q.1).2 + (val p.2 + val q.2)) by ring] at this
    linarith only [this, e2, a3, w, e1, a2, p2, q2, t, s1, p1, q1, t0, M0]
  have a4 := abs_add_le (val s) (val y)
  obtain ⟨h1, -, e3⟩ := op_add f1 g2 (by linarith only [a4, sB, cB, b10, B0])
  have d3 : |val (s + y) - (val s + val y)| ≤ 1 / 2 ^ 50 * M := by linarith only [e3, a4, sM, cM, t0, M0]
  have d3B : |val (s + y) - (val s + val y)| ≤ 2 ^ 890 := by linarith only [e3, a4, sB, cB, t1, B0, (by norm_num : (1 : ℝ) ≤ 2 ^ 890)]
  have a5 := abs_add_le (val (s + y) - (val s + val y)) (val y)
  rw [show val (s + y) - (val s + val y) + val y = val (s + y) - val s by ring] at a5
  obtain ⟨h2, -, e4⟩ := op_sub h1 f1 (by linarith only [a5, d3B, cB, b10, B0])
  have d4 : |val (s + y - s) - (val (s + y) - val s)| ≤ 1 / 2 ^ 94 * M := by linarith only [e4, a5, d3, cM, t0, M0]
  have a6 := abs_add_le (val (s + y) - (val s + val y)) (val (s + y - s) - (val (s + y) - val s))
  rw [show val (s + y) - (val s + val y) + (val (s + y - s) - (val (s + y) - val s)) = -(val y - val (s + y - s)) by ring, abs_neg] at a6
  have d4B : |val (s + y - s) - (val (s + y) - val s)| ≤ 2 ^ 890 := by linarith only [e4, a5, d3B, cB, t1, B0, (by norm_num : (1 : ℝ) ≤ 2 ^ 890)]
  obtain ⟨h3, -, e5⟩ := op_sub g2 h2 (by linarith only [a6, d3B, d4B, b10, B0])
  have a7 := abs_sub_abs_le_abs_sub (val (y - (s + y - s))) (val y - val (s + y - s))
  refine ⟨h1, h3, ?_, by linarith only [a7, e5, a6, d3, d4, t0, M0]⟩
  rw [show val (s + y) + val (y - (s + y - s)) - (val p.1 + val p.2 + (val q.1 + val q.2)) =
    (val (y - (s + y - s)) - (val y - val (s + y - s))) + -(val (s + y - s) - (val (s + y) - val s)) + (val y - (val (t2s p.1 q.1).2 + (val p.2 + val q.2))) by
      rw [eS]; ring]
  have a8 := abs_add_le ((val (y - (s + y - s)) - (val y - val (s + y - s))) + -(val (s + y - s) - (val (s + y) - val s))) (val y - (val (t2s p.1 q.1).2 + (val p.2 + val q.2)))
  have a9 := abs_add_le (val (y - (s + y - s)) - (val y - val (s + y - s))) (-(val (s + y - s) - (val (s + y) - val s)))
  rw [abs_neg] at a9
  linarith only [a8, a9, e5, a6, d3, d4, ey, t0, M0]

/-- A binary64 number times a power of two, exact where the result is normal. -/
private theorem scale_exact {R : ℝ} (g : OnGrid R) (k : ℤ) (h : 1 / 2 ^ 1022 ≤ |R * 2 ^ k|) : OnGrid (R * 2 ^ k) := by
  obtain ⟨m, e, rfl, hm, he⟩ := g
  have p : (2 : ℝ) ^ e * 2 ^ k = 2 ^ (e + k) := (zpow_add₀ (by norm_num) e k).symm
  refine ⟨m, e + k, by rw [mul_assoc, p], hm, ?_⟩
  by_contra hc
  have hm' : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
  have z : (2 : ℝ) ^ (e + k) ≤ 1 / 2 ^ 1075 := by
    refine (zpow_le_zpow_right₀ one_le_two (by omega : e + k ≤ -1075)).trans (le_of_eq ?_)
    rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [mul_assoc, p, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (e + k))] at h
  have := mul_lt_mul_of_pos_right hm' (by positivity : (0 : ℝ) < 2 ^ (e + k))
  have := mul_le_mul_of_nonneg_left z (by positivity : (0 : ℝ) ≤ 2 ^ 53)
  have n : (2 : ℝ) ^ 53 * (1 / 2 ^ 1075) = 1 / 2 ^ 1022 := by norm_num
  linarith only [this, ‹|(m : ℝ)| * 2 ^ (e + k) < _›, h, n]

/-- A double times a signed power of two down to `2^-600`: exact unless it is tiny. -/
theorem scl_near {v s : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 2 ^ 890) (fs : Fin64 s) (hσ : σ = 1 ∨ σ = -1) (vs : val s = σ * 2 ^ e) (e0 : -600 ≤ e) (e1 : e ≤ 0) :
    Fin64 (s * v) ∧ |val (s * v) - σ * (val v * 2 ^ e)| ≤ 1 / 2 ^ 460 * 2 ^ e := by
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  have E1 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) e1
  have El : (1 : ℝ) / 2 ^ 600 ≤ 2 ^ e := by
    rw [show (1 : ℝ) / 2 ^ 600 = 2 ^ (-600 : ℤ) by rw [zpow_neg, one_div]; rfl]; exact zpow_le_zpow_right₀ (by norm_num) e0
  have aσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by rcases hσ with h | h <;> rw [h] <;> simp
  have a : |val s * val v| = |val v| * 2 ^ e := by rw [vs, mul_right_comm, mul_assoc, aσ, abs_mul, abs_of_pos E0]
  have B : |val v| * 2 ^ e ≤ 2 ^ 890 := (mul_le_mul hv E1 E0.le (by positivity)).trans (mul_one _).le
  have big : (2 : ℝ) ^ 890 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f, ev, -⟩ := op_mul fs fv (by rw [a]; exact B.trans big)
  refine ⟨f, ?_⟩
  rcases le_or_gt (1 / 2 ^ 420) |val v| with c | c
  · have g : OnGrid (val v * 2 ^ e) := onGrid_scale_down (k := -420) (onGrid_val fv) (by
      rw [show (2 : ℝ) ^ (-420 : ℤ) = 1 / 2 ^ 420 by rw [zpow_neg, one_div]; rfl]; exact c) (by omega)
    have g' : OnGrid (val s * val v) := by
      rw [show val s * val v = σ * (val v * 2 ^ e) by rw [vs]; ring]
      rcases hσ with h | h <;> rw [h]
      · rwa [one_mul]
      · rw [neg_one_mul]; exact onGrid_neg g
    rw [ev, roundAt_of_onGrid g', vs, show σ * 2 ^ e * val v - σ * (val v * 2 ^ e) = 0 by ring, abs_zero]; positivity
  · rw [show σ * (val v * 2 ^ e) = val s * val v by rw [vs]; ring]
    have er := roundAt_err (val s * val v)
    have η1 : η ≤ 1 / 2 ^ 1070 := by norm_num [η]
    have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
    rw [← ev, a, u0] at er
    have := mul_le_mul_of_nonneg_right c.le E0.le
    norm_num at this El η1 er ⊢
    linarith only [er, η1, this, El, E0]

/-- **A pair times a signed power of two**, of any size as long as the product is not tiny. -/
theorem _root_.Mathri.Special.F64.Wp.scl (h : Wp k l n p X) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 5) {s : Binary64} (fs : Fin64 s) (hσ : σ = 1 ∨ σ = -1)
    (vs : val s = σ * 2 ^ e) (lo : 1 / 2 ^ 850 ≤ |X| * 2 ^ e) (hn' : n' ≤ 850) (n0 : 1 / 2 ^ n' ≤ |X| * 2 ^ e) (n1 : |X| * 2 ^ e ≤ 2 ^ n') :
    Wp (k + 2) (l + 1) n' (p.1 * s, p.2 * s) (σ * (X * 2 ^ e)) := by
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  have aσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by rcases hσ with h | h <;> rw [h] <;> simp
  have aX : |σ * (X * 2 ^ e)| = |X| * 2 ^ e := by rw [aσ, abs_mul, abs_of_pos E0]
  have Z0 : 0 < |X| * 2 ^ e := lt_of_lt_of_le (by positivity) lo
  have ln := mul_le_mul_of_nonneg_right h.ln E0.le
  have er := mul_le_mul_of_nonneg_right h.err E0.le
  rw [mul_assoc] at ln er
  have hl' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by positivity) : l / 2 ^ 53 ≤ 2 ^ 5 / 2 ^ 53) Z0.le
  have hk' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk (by positivity) : k / 2 ^ 100 ≤ 2 ^ 47 / 2 ^ 100) Z0.le
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 * (|X| * 2 ^ e) := by linarith only [lo, (by norm_num : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 150 * (1 / 2 ^ 850))]
  have big : (2 : ℝ) ^ 850 * 2 + 1 ≤ 2 ^ 1000 := by norm_num
  have Z1 : |X| * 2 ^ e ≤ 2 ^ 850 := n1.trans (pow_le_pow_right₀ (by norm_num) hn')
  -- the head
  have hd : |val p.1 * 2 ^ e - X * 2 ^ e| ≤ 1 / 2 ^ 40 * (|X| * 2 ^ e) := by
    rw [show val p.1 * 2 ^ e - X * 2 ^ e = (val p.1 + val p.2 - X) * 2 ^ e - val p.2 * 2 ^ e by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos E0]
    norm_num at hl' hk' ⊢
    linarith only [ln, er, hl', hk', Z0]
  have h1 := abs_sub_abs_le_abs_sub (X * 2 ^ e) (val p.1 * 2 ^ e)
  have h2 := abs_sub_abs_le_abs_sub (val p.1 * 2 ^ e) (X * 2 ^ e)
  rw [abs_sub_comm, abs_mul X, abs_of_pos E0] at h1
  rw [abs_mul X, abs_of_pos E0] at h2
  have big' : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 2 * (1 / 2 ^ 850) := by norm_num
  obtain ⟨f1, v1⟩ := scale_sgn h.fh fs hσ vs (scale_exact (onGrid_val h.fh) e (by linarith only [h1, hd, lo, big'])) (by linarith only [h2, hd, Z1, big, Z0])
  have e2 : val p.2 * val s = σ * (val p.2 * 2 ^ e) := by rw [vs]; ring
  have a2 : |val p.2 * 2 ^ e| ≤ l / 2 ^ 53 * (|X| * 2 ^ e) := by rw [abs_mul, abs_of_pos E0]; exact ln
  have hl2 := a2.trans hl'
  obtain ⟨f2, -, r2⟩ := op_mul h.fl fs (by rw [e2, aσ]; norm_num at hl2 ⊢; linarith only [hl2, Z1, big, Z0])
  rw [e2, aσ] at r2
  have r3 : |val (p.2 * s) - σ * (val p.2 * 2 ^ e)| ≤ 1 / 2 ^ 100 * (|X| * 2 ^ e) := by norm_num at hl2 r2 t0 ⊢; linarith only [r2, hl2, t0, Z0]
  refine ⟨f1, f2, .inr (by rw [aX]; exact n0), by rw [aX]; exact n1, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (p.2 * s)) (σ * (val p.2 * 2 ^ e))
    rw [aσ] at this
    show |val (p.2 * s)| ≤ _
    rw [aX, add_div, add_mul]
    linarith only [this, r3, a2, Z0]
  · show |val (p.1 * s) + val (p.2 * s) - _| ≤ _
    rw [v1, aX, show σ * (val p.1 * 2 ^ e) + val (p.2 * s) - σ * (X * 2 ^ e) = σ * ((val p.1 + val p.2 - X) * 2 ^ e) + (val (p.2 * s) - σ * (val p.2 * 2 ^ e)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [aσ, abs_mul, abs_of_pos E0, add_div, add_mul]
    linarith only [er, r3, Z0]

end Mathri.Special.Ellint3.F64
