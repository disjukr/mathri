/-
The pieces in the tails, which only the proof uses: `λ = c(1 + t)`, `|t| ≤ r`, with a polynomial `S_0` in `t`. There
`2φ(λ) = 2(λ - 1 - log c - log(1 + t))` is away from `0`, and `p = 1 - (λ-1)·S_0` is compared with `g(λ)` by
`p²·2φ ≈ (λ-1)²`.
-/
module

public import Mathri.Special.GammaInc.Piece
public import Mathri.Special.GammaInc.Root

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Mathri.Real

/-- `λ - 1 = (c - 1) + c·t`. -/
def tN (c : ℚ) : List ℚ := [c - 1, c]
def tθ : List ℚ := [1, 1]
def tP (c : ℚ) (S0 : List ℚ) : List ℚ := padd [1] (psmul (-1) (pmul (tN c) S0))
/-- `2φ`, with `lc ≈ log c`. -/
def tH (c lc : ℚ) : List ℚ := psmul 2 (padd (tN c) (psmul (-1) (lc :: logT 40)))

/-- The bound of `|g - 1 + (λ-1)·S_0|`: `elc` bounds `|log c - lc|`, `h0` and `p0` are below `2φ` and `p`. -/
def tb0 (c r lc elc h0 p0 : ℚ) (S0 : List ℚ) : ℚ :=
  (pabs (padd (pmul (pmul (tP c S0) (tP c S0)) (tH c lc)) (psmul (-1) (pmul (tN c) (tN c)))) r +
    pabs (tP c S0) r ^ 2 * (2 * (elc + r ^ 41 / (1 - r)))) / (h0 * p0)

/-- The conditions on the data. -/
def tOK (c r lc elc h0 p0 ch cp : ℚ) (S0 : List ℚ) : Bool :=
  decide (0 < c ∧ 0 ≤ r ∧ r < 1 ∧ 0 < h0 ∧ 0 < p0 ∧ h0 ≤ plow (tH c lc) ch r 8 - 2 * (elc + r ^ 41 / (1 - r)) ∧
    p0 ≤ plow (tP c S0) cp r 8)

theorem tail_near {c r lc elc h0 p0 ch cp : ℚ} {S0 : List ℚ} (hk : tOK c r lc elc h0 p0 ch cp S0 = true)
    (hlc : |Real.log c - lc| ≤ elc) {l t : ℝ} (ht : |t| ≤ r) (hl : l = c * (1 + t)) :
    |gg l - 1 + pv (tN c) t * pv S0 t| ≤ tb0 c r lc elc h0 p0 S0 := by
  obtain ⟨c0, r0, r1, hh0, hp0, hh, hp⟩ := of_decide_eq_true hk
  have c0' : (0 : ℝ) < c := by exact_mod_cast c0
  have r1' : (r : ℝ) < 1 := by exact_mod_cast r1
  have hh0' : (0 : ℝ) < h0 := by exact_mod_cast hh0
  have hp0' : (0 : ℝ) < p0 := by exact_mod_cast hp0
  have t1 : 0 < 1 + t := by linarith only [(abs_le.1 ht).1, r1']
  have l0 : 0 < l := by rw [hl]; exact mul_pos c0' t1
  have hN : pv (tN c) t = l - 1 := by simp only [tN, pv_cons, pv_nil]; push_cast; rw [hl]; ring
  have hP : pv (tP c S0) t = 1 - (l - 1) * pv S0 t := by
    simp only [tP, pv_padd, pv_psmul, pv_pmul, hN, pv_cons, pv_nil]; push_cast; ring
  -- `2φ`
  have hφ : |2 * phi l - pv (tH c lc) t| ≤ 2 * (elc + r ^ 41 / (1 - r)) := by
    have h1 := log1p_near 40 ht r1'
    have e : 2 * phi l - pv (tH c lc) t =
        -(2 * ((Real.log c - lc) + (Real.log (1 + t) - t * pv (logT 40) t))) := by
      simp only [tH, pv_psmul, pv_padd, hN, pv_cons, phi]
      rw [hl, Real.log_mul c0'.ne' t1.ne']; push_cast; ring
    rw [e, abs_neg, abs_mul, abs_two]
    have h2 := abs_add_le (Real.log c - lc) (Real.log (1 + t) - t * pv (logT 40) t)
    linarith only [h1, h2, hlc]
  set δ : ℝ := 2 * (elc + r ^ 41 / (1 - r)) with hδ
  have hφ0 : (h0 : ℝ) ≤ 2 * phi l := by
    have h1 := plow_le (p := tH c lc) (c := ch) (m := 8) r0 (by norm_num) ht
    have h2 : (h0 : ℝ) ≤ plow (tH c lc) ch r 8 - δ := by rw [hδ]; exact_mod_cast hh
    linarith only [h1, h2, (abs_le.1 hφ).1]
  have hφp : 0 < 2 * phi l := hh0'.trans_le hφ0
  have hpp : (p0 : ℝ) ≤ pv (tP c S0) t :=
    le_trans (by exact_mod_cast hp) (plow_le (p := tP c S0) (c := cp) (m := 8) r0 (by norm_num) ht)
  have hg : gg l ^ 2 * (2 * phi l) = (l - 1) ^ 2 := by
    unfold gg
    rw [div_pow, Real.sq_sqrt hφp.le, sq_abs, div_mul_cancel₀ _ hφp.ne']
  have h3 := abs_pv_le ht (padd (pmul (pmul (tP c S0) (tP c S0)) (tH c lc)) (psmul (-1) (pmul (tN c) (tN c))))
  have h4 := abs_pv_le ht (tP c S0)
  simp only [pv_padd, pv_pmul, pv_psmul, hN] at h3
  set p := pv (tP c S0) t
  have hd : |p ^ 2 * (2 * phi l) - gg l ^ 2 * (2 * phi l)| ≤
      pabs (padd (pmul (pmul (tP c S0) (tP c S0)) (tH c lc)) (psmul (-1) (pmul (tN c) (tN c)))) r +
        (pabs (tP c S0) r : ℝ) ^ 2 * δ := by
    rw [hg]
    have e : p ^ 2 * (2 * phi l) - (l - 1) ^ 2 =
        (p * p * pv (tH c lc) t + ((-1 : ℚ) : ℝ) * ((l - 1) * (l - 1))) + p ^ 2 * (2 * phi l - pv (tH c lc) t) := by
      push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add h3 ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h4 2) hφ (abs_nonneg _) (by positivity)
  have key := root_near (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _) : 0 ≤ gg l) hp0' hpp hh0' hφ0 hd
  have e2 : gg l - 1 + pv (tN c) t * pv S0 t = -(p - gg l) := by rw [hN, hP]; ring
  rw [e2, abs_neg]
  refine key.trans (le_of_eq ?_)
  unfold tb0
  push_cast
  rfl

/-- The variable of the piece from `lo` to `hi`. -/
theorem tail_coord {lo hi c r : ℚ} (h0 : 0 < lo) (h1 : lo ≤ hi) (hc : 0 < c) (h2 : c * (1 - r) ≤ lo) (h3 : hi ≤ c * (1 + r)) :
    Coord (tN c) [1] tθ r 1 lo hi (fun l => l / c - 1) := by
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have h2' : (c : ℝ) * (1 - r) ≤ lo := by exact_mod_cast h2
  have h3' : (hi : ℝ) ≤ c * (1 + r) := by exact_mod_cast h3
  refine ⟨by exact_mod_cast h0, by exact_mod_cast h1, one_pos, fun l hl => ?_, fun l hl => ?_, fun l _ => ?_, fun l _ => by simp⟩
  · rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ c0, div_le_iff₀ c0]
    constructor <;> linarith only [hl.1, hl.2, h2', h3']
  · have l0 : 0 < l := lt_of_lt_of_le (by exact_mod_cast h0) hl.1
    refine (((hasDerivAt_id l).div_const (c : ℝ)).sub_const 1).congr_deriv ?_
    simp only [tθ, pv_cons, pv_nil]
    push_cast
    field_simp
    ring
  · simp only [tN, pv_cons, pv_nil]
    push_cast
    field_simp
    ring

end Mathri.Special.GammaInc
