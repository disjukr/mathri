/-
The piece around `λ = 1`, which the programs evaluate: `w = (λ-1)/(λ+1)`, so that `λ = (1+w)/(1-w)` and
`log λ = 2w + 2w³·A(w)`, `A = 1/3 + w²/5 + …` (`atA`). With `H = 1 - (1-w)·w·A`,

    φ(λ) = 2w²·H/(1-w)          (`phi_centre`)
    ((1-w)·g)²·H = 1 - w        (`gg_centre`)

without cancellation at `w = 0`.
-/
module

public import Mathri.Special.GammaInc.Piece
public import Mathri.Special.GammaInc.Root

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Mathri.Real

/-- `(λ-1)/(λ+1)`. -/
noncomputable def cw (l : ℝ) : ℝ := (l - 1) / (l + 1)

noncomputable def cH (w : ℝ) : ℝ := 1 - (1 - w) * (w * atA w)

theorem phi_centre {l : ℝ} (hl : 0 < l) (h1 : l ≠ 1) :
    phi l = 2 * cw l ^ 2 * cH (cw l) / (1 - cw l) ∧ l - 1 = 2 * cw l / (1 - cw l) ∧ cw l ≠ 0 ∧ 0 < 1 - cw l := by
  have p1 : 0 < l + 1 := by linarith only [hl]
  have e1 : 1 - cw l = 2 / (l + 1) := by unfold cw; field_simp; ring
  have e2 : 1 + cw l = 2 * l / (l + 1) := by unfold cw; field_simp; ring
  have hw : cw l ≠ 0 := div_ne_zero (sub_ne_zero.2 h1) p1.ne'
  have p2 : 0 < 1 - cw l := by rw [e1]; positivity
  have p3 : 0 < 1 + cw l := by rw [e2]; positivity
  have e3 : l - 1 = 2 * cw l / (1 - cw l) := by rw [e1]; unfold cw; field_simp
  have e4 : Real.log l = 2 * cw l + 2 * cw l ^ 3 * atA (cw l) := by
    rw [← log_atA hw, ← Real.log_div p3.ne' p2.ne', e1, e2]
    congr 1; field_simp
  refine ⟨?_, e3, hw, p2⟩
  unfold phi cH
  rw [e4, e3]
  field_simp
  ring

theorem gg_centre {l : ℝ} (hl : 0 < l) (h1 : l ≠ 1) : ((1 - cw l) * gg l) ^ 2 * cH (cw l) = 1 - cw l ∧ 0 < cH (cw l) := by
  obtain ⟨h2, h3, h4, h5⟩ := phi_centre hl h1
  have hp := phi_pos hl h1
  have w2 : 0 < cw l ^ 2 := by positivity
  have hH : 0 < cH (cw l) := by
    by_contra hc
    rw [not_lt] at hc
    have : 2 * cw l ^ 2 * cH (cw l) / (1 - cw l) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc) h5.le
    linarith only [this, h2, hp]
  refine ⟨?_, hH⟩
  unfold gg
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), sq_abs, h2, h3]
  field_simp

def pN : List ℚ := [0, 2]
def cM : List ℚ := [1, -1]
def cθ : List ℚ := [1 / 2, 0, -1 / 2]

theorem centre_coord : Coord pN cM cθ (1 / 3) (2 / 3) (1 / 2) 2 cw := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  all_goals
    obtain ⟨h1, h2⟩ := hl
    have p1 : 0 < l + 1 := by linarith only [h1]
  · unfold cw
    push_cast
    rw [abs_le, le_div_iff₀ p1, div_le_iff₀ p1]
    constructor <;> linarith only [h1, h2]
  · have l0 : 0 < l := by linarith only [h1]
    refine (((hasDerivAt_id l).sub_const 1).div ((hasDerivAt_id l).add_const 1) p1.ne').congr_deriv ?_
    simp only [cθ, pv_cons, pv_nil, id, cw]
    push_cast
    field_simp
    ring
  · simp only [pN, cM, pv_cons, pv_nil, cw]
    push_cast
    field_simp
    ring
  · simp only [cM, pv_cons, pv_nil, cw]
    push_cast
    have : (l - 1) / (l + 1) ≤ 1 / 3 := by rw [div_le_iff₀ p1]; linarith only [h2]
    linarith only [this]

/-- The first 20 coefficients of `A(w)` in `w`, as those of `w²`. -/
def dbl : List ℚ → List ℚ
  | [] => []
  | c :: cs => c :: 0 :: dbl cs

theorem pv_dbl : ∀ (p : List ℚ) (x : ℝ), pv (dbl p) x = pv p (x ^ 2)
  | [], _ => rfl
  | c :: cs, x => by simp only [dbl, pv_cons, pv_dbl cs x]; push_cast; ring

def cQ (S0 : List ℚ) : List ℚ := padd cM (psmul (-1) (pmul pN S0))
def cHp : List ℚ := padd [1] (psmul (-1) (pmul cM (0 :: dbl (atT 20))))
/-- The bound of `|H - cHp|`. -/
def cHe : ℚ := 4 / 9 * ((1 / 9) ^ 20 / (1 - 1 / 9))

theorem cH_near {w : ℝ} (h0 : w ≠ 0) (hw : |w| ≤ 1 / 3) : |cH w - pv cHp w| ≤ cHe := by
  have h := atA_near 20 h0 hw (by norm_num)
  have e : cH w - pv cHp w = -((1 - w) * w * (atA w - pv (atT 20) (w ^ 2))) := by
    simp only [cH, cHp, cM, pv_padd, pv_psmul, pv_pmul, pv_cons, pv_nil, pv_dbl]; push_cast; ring
  rw [e, abs_neg, abs_mul, abs_mul]
  have h1 : |1 - w| ≤ 4 / 3 := by
    obtain ⟨a, b⟩ := abs_le.1 hw
    rw [abs_le]; constructor <;> linarith only [a, b]
  have h2 : |1 - w| * |w| ≤ 4 / 3 * (1 / 3) := mul_le_mul h1 hw (abs_nonneg _) (by norm_num)
  refine (mul_le_mul h2 h (abs_nonneg _) (by norm_num)).trans (le_of_eq ?_)
  unfold cHe; push_cast; norm_num

/-- The bound of `|(1-w)·g - (1-w) + 2w·S_0|`. -/
def cb0 (h0 q0 : ℚ) (S0 : List ℚ) : ℚ :=
  (pabs (padd (pmul (pmul (cQ S0) (cQ S0)) cHp) (psmul (-1) cM)) (1 / 3) + pabs (cQ S0) (1 / 3) ^ 2 * cHe) / (h0 * q0)

def cOK (h0 q0 : ℚ) (S0 : List ℚ) : Bool :=
  decide (0 < h0 ∧ 0 < q0 ∧ h0 ≤ plow cHp 1 (1 / 3) 8 - cHe ∧ q0 ≤ plow (cQ S0) 1 (1 / 3) 8)

theorem centre_near {h0 q0 : ℚ} {S0 : List ℚ} (hk : cOK h0 q0 S0 = true) {l : ℝ} (hl : l ∈ Icc (1 / 2 : ℝ) 2)
    (h1 : l ≠ 1) : |pv cM (cw l) * gg l - pv cM (cw l) + pv pN (cw l) * pv S0 (cw l)| ≤ cb0 h0 q0 S0 := by
  obtain ⟨hh0, hq0, hh, hq⟩ := of_decide_eq_true hk
  have hw : |cw l| ≤ ((1 / 3 : ℚ) : ℝ) := centre_coord.abs l hl
  have hw' : |cw l| ≤ 1 / 3 := by push_cast at hw; exact hw
  have l0 : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  obtain ⟨g1, g2⟩ := gg_centre l0 h1
  obtain ⟨-, -, w0, w1⟩ := phi_centre l0 h1
  have hM : pv cM (cw l) = 1 - cw l := by simp only [cM, pv_cons, pv_nil]; push_cast; ring
  have hH := cH_near w0 hw'
  have hH0 : (h0 : ℝ) ≤ cH (cw l) := by
    have a := plow_le (p := cHp) (c := 1) (m := 8) (by norm_num) (by norm_num) hw
    have b : (h0 : ℝ) ≤ plow cHp 1 (1 / 3) 8 - cHe := by exact_mod_cast hh
    linarith only [a, b, (abs_le.1 hH).1]
  have hQ : (q0 : ℝ) ≤ pv (cQ S0) (cw l) :=
    le_trans (by exact_mod_cast hq) (plow_le (p := cQ S0) (c := 1) (m := 8) (by norm_num) (by norm_num) hw)
  have h3 := abs_pv_le hw (padd (pmul (pmul (cQ S0) (cQ S0)) cHp) (psmul (-1) cM))
  have h4 := abs_pv_le hw (cQ S0)
  have eQ : pv (cQ S0) (cw l) = pv cM (cw l) - pv pN (cw l) * pv S0 (cw l) := by
    simp only [cQ, pv_padd, pv_psmul, pv_pmul]; push_cast; ring
  simp only [pv_padd, pv_pmul, pv_psmul, hM] at h3
  set q := pv (cQ S0) (cw l)
  have hd : |q ^ 2 * cH (cw l) - ((1 - cw l) * gg l) ^ 2 * cH (cw l)| ≤
      pabs (padd (pmul (pmul (cQ S0) (cQ S0)) cHp) (psmul (-1) cM)) (1 / 3) + (pabs (cQ S0) (1 / 3) : ℝ) ^ 2 * cHe := by
    rw [g1]
    have e : q ^ 2 * cH (cw l) - (1 - cw l) =
        (q * q * pv cHp (cw l) + ((-1 : ℚ) : ℝ) * (1 - cw l)) + q ^ 2 * (cH (cw l) - pv cHp (cw l)) := by push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add h3 ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h4 2) hH (abs_nonneg _) (by positivity)
  have key := root_near (mul_nonneg w1.le (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) : 0 ≤ (1 - cw l) * gg l)
    (by exact_mod_cast hq0) hQ (by exact_mod_cast hh0) hH0 hd
  have e2 : pv cM (cw l) * gg l - pv cM (cw l) + pv pN (cw l) * pv S0 (cw l) = -(q - (1 - cw l) * gg l) := by
    rw [eQ, hM]; ring
  rw [e2, abs_neg]
  refine key.trans (le_of_eq ?_)
  unfold cb0
  push_cast
  rfl

end Mathri.Special.GammaInc
