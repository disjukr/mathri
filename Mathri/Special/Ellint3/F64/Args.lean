/-
**The parameters that the program replaces**: `m = k²` by `2^-80` below that and by `1 - 2^-201` where it is 1 (`rm`), `ν` by `2^-80`
where `|ν|` is below that and by `1 - 2^-200` where it is 1 (`rn`). `Π` changes by a relative `2^-70` for `ν ≤ 1`, and by `2^-70·|φ·∂Π/∂φ|`
(`gD`) for `ν > 1` (`repl_ok`). In the first quadrant `gG` does in place of `gD` (`repl_quad`). For `ν > 1` past `π/2` it would not: the
complete integrals change absolutely, while `sin φ` may be as small as it likes.
-/
module

public import Mathri.Special.Ellint3.F64.ArgsPole
import Mathri.Special.Ellint3.F64.ArgsInt
import Mathri.Special.Ellint3.F32.Size
import Mathri.Special.Real.EllPRed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real Filter Topology

noncomputable def rm (m : ℝ) : ℝ := if m < 1 / 2 ^ 80 then 1 / 2 ^ 80 else if m = 1 then 1 - 1 / 2 ^ 201 else m
noncomputable def rn (ν : ℝ) : ℝ := if |ν| < 1 / 2 ^ 80 then 1 / 2 ^ 80 else if ν = 1 then 1 - 1 / 2 ^ 200 else ν

/-- `|φ·∂Π/∂φ|`. -/
noncomputable def gD (ν m φ : ℝ) : ℝ := |φ| / (|1 - ν * sin φ ^ 2| * dl m φ)

variable {ν ν' m m' X r ε : ℝ}

theorem gD_nn (ν m φ : ℝ) : 0 ≤ gD ν m φ := div_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

theorem gG_le (ν m φ : ℝ) : gG ν m φ ≤ gD ν m φ :=
  div_le_div_of_nonneg_right abs_sin_le_abs (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-- `X = jπ + r`. -/
theorem red_ex (X0 : 0 < X) (hc : cos X ≠ 0) : ∃ (j : ℕ) (r : ℝ), X = j * π + r ∧ |r| < π / 2 ∧ (j = 0 → r = X) ∧ (X < π / 2 → j = 0) := by
  have pp := pi_pos
  have q0 : 0 < X / π := by positivity
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ round (X / π) by rw [round_eq]; exact Int.floor_nonneg.2 (by linarith only [q0]))
  have a := abs_sub_round (X / π)
  rw [hj, show X / π - ((j : ℕ) : ℤ) = (X - j * π) / π by push_cast; field_simp, abs_div, abs_of_pos pp, div_le_iff₀ pp] at a
  have b : |X - j * π| ≠ π / 2 := fun t => hc (by
    have e : cos (X - j * π) = 0 := by rw [← cos_abs, t, cos_pi_div_two]
    rw [cos_sub_nat_mul_pi] at e
    rcases mul_eq_zero.1 e with e | e
    · exact absurd e (pow_ne_zero _ (by norm_num))
    · exact e)
  have c := lt_of_le_of_ne (a.trans (by linarith only)) b
  refine ⟨j, X - j * π, by ring, c, fun h => by rw [h]; simp, fun h => ?_⟩
  by_contra t
  have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 t
  have := mul_le_mul_of_nonneg_right this pp.le
  linarith only [this, (abs_lt.1 c).1, h]

theorem sin_red {j : ℕ} (h : X = j * π + r) : sin X ^ 2 = sin |r| ^ 2 ∧ cos X ^ 2 = cos |r| ^ 2 := by
  have k : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have s : sin |r| ^ 2 = sin r ^ 2 := by rcases abs_choice r with t | t <;> rw [t]; simp
  constructor
  · rw [h, add_comm, sin_add_nat_mul_pi, mul_pow, k, one_mul, s]
  · rw [h, add_comm, cos_add_nat_mul_pi, mul_pow, k, one_mul, cos_abs]

/-- `Π(r)` for either sign of `r`. -/
theorem lim_odd (h : In0 m |r|) (hw : 1 - ν * sin |r| ^ 2 ≠ 0) :
    Tendsto (cutP ν m r) (𝓝[>] 0) (𝓝 (SignType.sign r * incP ν m |r|)) := by
  have l := lim0 h hw
  have r0 : r ≠ 0 := fun t => by have := h.S0; rw [t, abs_zero, sin_zero] at this; exact this.false
  rcases lt_or_gt_of_ne r0 with q | q
  · rw [sign_neg q, abs_of_neg q] at *
    have := l.neg.congr fun ε => (cutP_neg ν m (-r) ε).symm
    rw [neg_neg] at this
    simpa using this
  · rw [sign_pos q, abs_of_pos q] at *
    simpa using l

theorem gG_red {j : ℕ} (h : X = j * π + r) : gG ν m X = gG ν m |r| := by
  have e := (sin_red h).1
  unfold gG dl
  rw [e, (sq_eq_sq_iff_abs_eq_abs _ _).1 e]

/-- A change small enough. -/
structure Chg (ε ν m ν' m' σ : ℝ) : Prop where
  e0 : 0 ≤ ε
  e1 : ε ≤ 1 / 16
  hm : |m' - m| ≤ ε * (1 - m * σ)
  hn : |ν' - ν| ≤ ε * (1 - ν * σ) ∨ ν' = ν
  hN : 1 < ν → ν' = ν ∧ |m' - m| ≤ ε * (1 - m / ν)

theorem in_red {j : ℕ} (h : X = j * π + r) (hr : |r| < π / 2) (m0 : 0 ≤ m) (m1 : m ≤ 1) (hs : sin X ≠ 0) : In0 m |r| := by
  have C0 := cos_pos_of_mem_Ioo ⟨by linarith only [abs_nonneg r, pi_pos], hr⟩
  have s2 := (sin_red h).1
  have S0 : 0 < sin |r| := lt_of_le_of_ne (sin_nonneg_of_nonneg_of_le_pi (abs_nonneg r) (by linarith only [hr, pi_pos])) fun t => by
    rw [← t] at s2; exact hs (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by rw [s2]; norm_num))
  have := mul_le_mul_of_nonneg_right m1 (sq_nonneg (sin |r|))
  exact ⟨⟨m0, m1, abs_nonneg r, hr.le, by linarith only [this, sin_sq_add_cos_sq |r|, pow_pos C0 2]⟩, S0, C0⟩

private theorem below_ne (hν : ν ≤ 1) (h : In0 m X) : ν * sin X ^ 2 < 1 := by
  have := mul_le_mul_of_nonneg_right hν (sq_nonneg (sin X))
  linarith only [this, sin_sq_add_cos_sq X, pow_pos h.C0 2]

/-- The first quadrant. -/
private theorem quad (h : In0 m X) (h' : In0 m' X) (c : Chg ε ν m ν' m' (sin X ^ 2)) (hw : 1 - ν * sin X ^ 2 ≠ 0) :
    1 - ν' * sin X ^ 2 ≠ 0 ∧ (ν ≤ 1 → |incP ν' m' X - incP ν m X| ≤ 3 * ε * incP ν m X) ∧
      (1 < ν → |incP ν' m' X - incP ν m X| ≤ 24 * ε * gG ν m X) := by
  have σ1 := sin_sq_le_one X
  rcases le_or_gt ν 1 with q | q
  · have b := below_ne q h
    have hn : |ν' - ν| * sin X ^ 2 ≤ ε * (1 - ν * sin X ^ 2) := by
      rcases c.hn with t | t
      · exact (mul_le_of_le_one_right (abs_nonneg _) σ1).trans t
      · rw [t, sub_self, abs_zero, zero_mul]; exact mul_nonneg c.e0 (by linarith only [b])
    obtain ⟨a1, a2⟩ := int_near h.toAng h'.toAng c.e0 c.e1 b hn ((mul_le_of_le_one_right (abs_nonneg _) σ1).trans c.hm)
    exact ⟨by linarith only [a1], fun _ => a2, fun t => absurd q (not_le.2 t)⟩
  · obtain ⟨e, hN⟩ := c.hN q
    rw [e]
    exact ⟨hw, fun t => absurd q (not_lt.2 t), fun _ => pole_near h h' q c.e0 c.e1 hw c.hm hN⟩

/-- The complete integral and its limit. -/
theorem comp_lim (m0 : 0 ≤ m) (m1 : m < 1) (hν : ν ≠ 1) : Tendsto (cutP ν m (π / 2)) (𝓝[>] 0) (𝓝 (incP ν m (π / 2))) := by
  rcases lt_or_gt_of_ne hν with q | q
  · exact (incP_int (ang_top m0 m1) (by rw [sin_pi_div_two]; linarith only [q])).2.2
  · exact (comp_gt m0 m1 q).2

/-- **Past `π/2`.** -/
private theorem far (m0 : 0 ≤ m) (m1 : m < 1) (m0' : 0 ≤ m') (m1' : m' < 1) (hν : ν ≠ 1) (hν' : ν' ≠ 1) {j : ℕ} (j1 : 1 ≤ j) (e : X = j * π + r)
    (hr : |r| < π / 2) (h : In0 m |r|) (h' : In0 m' |r|) (c : Chg ε ν m ν' m' (sin |r| ^ 2)) (c1 : Chg ε ν m ν' m' 1) (hs : m' = m ∨ m ≤ 1 / 16)
    (hw : 1 - ν * sin |r| ^ 2 ≠ 0) :
    (ν ≤ 1 → |incP ν' m' X - incP ν m X| ≤ 9 * ε * incP ν m X) ∧ (1 < ν → |incP ν' m' X - incP ν m X| ≤ 36 * ε * gD ν m X) := by
  obtain ⟨hw', q1, q2⟩ := quad h h' c hw
  have E := incP_shift m1 (comp_lim m0 m1 hν) (lim_odd h hw) j
  have E' := incP_shift m1' (comp_lim m0' m1' hν') (lim_odd h' hw') j
  have J : (1 : ℝ) ≤ j := by exact_mod_cast j1
  push_cast at E E'
  rw [← e] at E E'
  have sg : |((SignType.sign r : SignType) : ℝ)| ≤ 1 := by rcases lt_trichotomy r 0 with t | t | t <;> simp [t]
  have e0 := c.e0
  have dif : incP ν' m' X - incP ν m X = 2 * j * (incP ν' m' (π / 2) - incP ν m (π / 2)) + SignType.sign r * (incP ν' m' |r| - incP ν m |r|) := by
    rw [E, E']; ring
  have db : |incP ν' m' X - incP ν m X| ≤ 2 * j * |incP ν' m' (π / 2) - incP ν m (π / 2)| + abs (incP ν' m' |r| - incP ν m |r|) := by
    rw [dif]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (2 * (j : ℝ)), abs_mul (SignType.sign r : ℝ), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * j)]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) sg) _
  constructor
  · intro q
    have q' := lt_of_le_of_ne q hν
    have t := (int_near (ang_top m0 m1) (ang_top m0' m1') e0 c.e1 (by rw [sin_pi_div_two]; linarith only [q'])
      (by rw [sin_pi_div_two]; rcases c1.hn with t | t
          · linarith only [t]
          · rw [t, sub_self, abs_zero, zero_mul]; exact mul_nonneg e0 (by linarith only [q'])) (by rw [sin_pi_div_two]; linarith only [c1.hm])).2
    have B0 := incP_nn h.toAng (below_ne q h)
    have BA := comp_ge m0 m1 q' h.toAng
    have lo : 2 * j * incP ν m (π / 2) - incP ν m |r| ≤ incP ν m X := by
      rw [E]
      have := (abs_le.1 (show abs ((SignType.sign r : ℝ) * incP ν m |r|) ≤ incP ν m |r| by
        rw [abs_mul, abs_of_nonneg B0]; exact mul_le_of_le_one_left B0 sg)).1
      linarith only [this]
    have t1 := mul_le_mul_of_nonneg_left t (by positivity : (0 : ℝ) ≤ 2 * j)
    have t2 := q1 q
    have JA := mul_le_mul_of_nonneg_right J (B0.trans BA)
    have u := mul_le_mul_of_nonneg_left (show 2 * j * incP ν m (π / 2) + incP ν m |r| ≤ 3 * incP ν m X by linarith only [lo, JA, BA]) e0
    linarith only [db, t1, t2, u]
  · intro q
    obtain ⟨eν, -⟩ := c.hN q
    subst ν'
    have n0 : 0 < ν := by linarith only [q]
    have pp := pi_pos
    have X0 : j * π / 2 ≤ X := by linarith only [e, (abs_lt.1 hr).1, mul_le_mul_of_nonneg_right J pp.le]
    have t : |incP ν m' (π / 2) - incP ν m (π / 2)| ≤ 6 * ε * (π / 2 / ν) := by
      rcases hs with s | s
      · rw [s, sub_self, abs_zero]; positivity
      · rw [(comp_gt m0 m1 q).1, (comp_gt m0' m1' q).1, neg_sub_neg, abs_sub_comm]
        exact X_small (ang_top m0 m1) (ang_top m0' m1') q e0 c.e1 (by rw [sin_pi_div_two, one_pow]; exact c1.hm) s
    have g1 : X / ν ≤ gD ν m X := by
      have XX : 0 ≤ X := le_trans (by positivity) X0
      unfold gD
      rw [abs_of_nonneg XX, (sin_red e).1]
      have D1 : dl m X ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg m0 (sq_nonneg (sin X))])
      have D0 : 0 < dl m X := by unfold dl; rw [(sin_red e).1]; exact h.D0
      have w : |1 - ν * sin |r| ^ 2| ≤ ν := by
        rw [abs_le]
        exact ⟨by linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one |r|) n0.le], by linarith only [mul_nonneg n0.le (sq_nonneg (sin |r|)), q]⟩
      exact div_le_div_of_nonneg_left XX (mul_pos (abs_pos.2 hw) D0) ((mul_le_mul w D1 D0.le n0.le).trans (mul_one ν).le)
    have g2 := (gG_red (ν := ν) (m := m) e).symm.le.trans (gG_le ν m X)
    have t1 := mul_le_mul_of_nonneg_left t (by positivity : (0 : ℝ) ≤ 2 * j)
    have t2 := q2 q
    have t3 : j * π / ν ≤ 2 * gD ν m X := by
      have := div_le_div_of_nonneg_right X0 n0.le
      have e1 : j * π / 2 / ν = j * π / ν / 2 := by ring
      linarith only [this, g1, e1]
    have u1 := mul_le_mul_of_nonneg_left t3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) e0)
    have u2 := mul_le_mul_of_nonneg_left g2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) e0)
    have e2 : 2 * j * (6 * ε * (π / 2 / ν)) = 6 * ε * (j * π / ν) := by ring
    linarith only [db, t1, t2, u1, u2, e2]

/-- What the replacement is used for: `X` off the zeros of `sin` and `cos`, and not near `π/2` where `m = 1` or `ν = 1`. -/
structure Rep (ν m X : ℝ) : Prop where
  m0 : 0 ≤ m
  m1 : m ≤ 1
  X0 : 0 < X
  hs : sin X ≠ 0
  hc : cos X ≠ 0
  hν : ν ≤ 1 ∨ 1 + 1 / 2 ^ 52 ≤ ν
  dom : (X < π / 2 ∧ 1 / 2 ^ 60 ≤ cos X) ∨ (m < 1 ∧ ν ≠ 1)
  hw : 1 - ν * sin X ^ 2 ≠ 0

theorem rm_01 (m1 : m ≤ 1) : 1 / 2 ^ 80 ≤ rm m ∧ rm m ≤ 1 - 1 / 2 ^ 201 ∨ rm m = m ∧ 1 / 2 ^ 80 ≤ m ∧ m < 1 := by
  unfold rm
  by_cases a : m < 1 / 2 ^ 80
  · rw [ite_eq_left a]; exact .inl ⟨le_rfl, by norm_num⟩
  · rw [ite_eq_right a]
    by_cases b : m = 1
    · rw [ite_eq_left b]; exact .inl ⟨by norm_num, le_rfl⟩
    · rw [ite_eq_right b]; exact .inr ⟨rfl, not_lt.1 a, lt_of_le_of_ne m1 b⟩

theorem rm_pos (m1 : m ≤ 1) : 1 / 2 ^ 80 ≤ rm m ∧ rm m < 1 := by
  rcases rm_01 m1 with h | h
  · exact ⟨h.1, h.2.trans_lt (by norm_num)⟩
  · rw [h.1]; exact h.2

theorem rn_gt (hν : 1 < ν) : rn ν = ν := by
  unfold rn
  rw [ite_eq_right (not_lt.2 (le_trans (by norm_num) (hν.le.trans (le_abs_self ν)))), ite_eq_right hν.ne']

theorem rn_ne (ν : ℝ) : rn ν ≠ 1 := by
  unfold rn
  by_cases a : |ν| < 1 / 2 ^ 80
  · rw [ite_eq_left a]; norm_num
  · rw [ite_eq_right a]
    by_cases b : ν = 1
    · rw [ite_eq_left b]; norm_num
    · rw [ite_eq_right b]; exact b

theorem rn_lt (hν : ν ≤ 1) : rn ν < 1 := by
  refine lt_of_le_of_ne ?_ (rn_ne ν)
  unfold rn
  split_ifs
  · norm_num
  · norm_num
  · exact hν

/-- `σ = 1` stands for the complete integral. -/
private theorem chg {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (m0 : 0 ≤ m) (m1 : m ≤ 1) (hν : ν ≤ 1 ∨ 1 + 1 / 2 ^ 52 ≤ ν)
    (hd : 1 / 2 ^ 120 ≤ 1 - σ ∨ (m < 1 ∧ ν ≠ 1)) : Chg (1 / 2 ^ 77) ν m (rn ν) (rm m) σ := by
  have mσ : m * σ ≤ m := mul_le_of_le_one_right m0 h1
  have mσ' : m * σ ≤ σ := mul_le_of_le_one_left h0 m1
  refine ⟨by positivity, by norm_num, ?_, ?_, fun q => ⟨rn_gt q, ?_⟩⟩
  · unfold rm
    by_cases a : m < 1 / 2 ^ 80
    · rw [ite_eq_left a, abs_of_nonneg (by linarith only [a])]
      norm_num at a ⊢; linarith only [a, mσ, m0]
    · rw [ite_eq_right a]
      by_cases b : m = 1
      · rw [ite_eq_left b, b]
        have := hd.resolve_right fun t => t.1.ne b
        norm_num at this ⊢; linarith only [this]
      · rw [ite_eq_right b, sub_self, abs_zero]; exact mul_nonneg (by positivity) (by linarith only [mσ, m1])
  · unfold rn
    by_cases a : |ν| < 1 / 2 ^ 80
    · rw [ite_eq_left a]
      have b := abs_lt.1 a
      have c : ν * σ ≤ 1 / 2 ^ 80 := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_of_le_one_right (abs_nonneg ν) h1).trans a.le)
      left
      rw [abs_of_nonneg (by linarith only [b.2])]
      norm_num at b c ⊢; linarith only [b.1, c]
    · rw [ite_eq_right a]
      by_cases b : ν = 1
      · rw [ite_eq_left b, b]
        have := hd.resolve_right fun t => t.2 b
        left; norm_num at this ⊢; linarith only [this]
      · rw [ite_eq_right b]; exact .inr rfl
  · have n1 := hν.resolve_left (not_le.2 q)
    have n0 : 0 < ν := by linarith only [q]
    have k : 1 - m / ν = (ν - m) / ν := by field_simp
    unfold rm
    by_cases a : m < 1 / 2 ^ 80
    · rw [ite_eq_left a, abs_of_nonneg (by linarith only [a])]
      have : m / ν ≤ m := div_le_self m0 q.le
      norm_num at a ⊢; linarith only [a, this, m0]
    · rw [ite_eq_right a]
      by_cases b : m = 1
      · rw [ite_eq_left b, b, show 1 / ν = ν⁻¹ from one_div ν]
        have := inv_anti₀ (by norm_num) n1
        have := this.trans (show (1 + 1 / 2 ^ 52 : ℝ)⁻¹ ≤ 1 - 1 / 2 ^ 53 by norm_num)
        norm_num at this ⊢; linarith only [this]
      · rw [ite_eq_right b, sub_self, abs_zero, k]; exact mul_nonneg (by positivity) (div_nonneg (by linarith only [m1, q]) n0.le)

/-- The bounds of `gD` and `gG` have the same denominator. -/
private theorem den_near {W W' D D' S : ℝ} (S0 : 0 ≤ S) (W0 : 0 < W) (D0 : 0 < D) (hW : |W' - W| ≤ 1 / 2 ^ 77 * W) (hD : |D' - D| ≤ 1 / 2 ^ 77 * D) :
    S / (W' * √D') ≤ (1 + 1 / 2 ^ 70) * (S / (W * √D)) := by
  obtain ⟨-, -, k⟩ := inv_near (by positivity) (by norm_num) W0 D0 hW hD
  have p : 0 < (W * √D)⁻¹ := inv_pos.2 (mul_pos W0 (Real.sqrt_pos.2 D0))
  rw [div_eq_mul_inv S, div_eq_mul_inv S]
  generalize (W * √D)⁻¹ = g at *
  generalize (W' * √D')⁻¹ = g' at *
  have a : g' ≤ (1 + 1 / 2 ^ 70) * g := by
    have := (abs_le.1 k).2
    norm_num at this ⊢; linarith only [this, p]
  exact (mul_le_mul_of_nonneg_left a S0).trans (le_of_eq (by ring))

private theorem Rep.sig (h : Rep ν m X) : 1 / 2 ^ 120 ≤ 1 - sin X ^ 2 ∨ (m < 1 ∧ ν ≠ 1) :=
  h.dom.imp_left fun t => by
    have := pow_le_pow_left₀ (by positivity) t.2 2
    rw [← cos_sq']; exact le_trans (by norm_num) this

private theorem Rep.c (h : Rep ν m X) : Chg (1 / 2 ^ 77) ν m (rn ν) (rm m) (sin X ^ 2) :=
  chg (sq_nonneg _) (sin_sq_le_one X) h.m0 h.m1 h.hν h.sig

/-- What is common to both signs of `ν - 1`. -/
theorem repl_ends (h : Rep ν m X) : 1 - rn ν * sin X ^ 2 ≠ 0 ∧ Tendsto (cutP ν m X) (𝓝[>] 0) (𝓝 (incP ν m X)) ∧
    Tendsto (cutP (rn ν) (rm m) X) (𝓝[>] 0) (𝓝 (incP (rn ν) (rm m) X)) ∧
    gD (rn ν) (rm m) X ≤ (1 + 1 / 2 ^ 70) * gD ν m X ∧ gG (rn ν) (rm m) X ≤ (1 + 1 / 2 ^ 70) * gG ν m X := by
  obtain ⟨j, r, e, hr, j0, jq⟩ := red_ex h.X0 h.hc
  obtain ⟨m0', m1'⟩ := rm_pos h.m1
  have i := in_red e hr h.m0 h.m1 h.hs
  have i' := in_red e hr (le_trans (by positivity) m0') m1'.le h.hs
  have c := h.c
  have hw := h.hw
  have s := (sin_red e).1
  have w' : 1 - rn ν * sin X ^ 2 ≠ 0 := by rw [s] at c hw ⊢; exact (quad i i' c hw).1
  have lims : ∀ {n k : ℝ}, 0 ≤ k → k ≤ 1 → In0 k |r| → 1 - n * sin X ^ 2 ≠ 0 → (X < π / 2 ∨ (k < 1 ∧ n ≠ 1)) →
      Tendsto (cutP n k X) (𝓝[>] 0) (𝓝 (incP n k X)) := fun {n k} k0 k1 ik hn hd => by
    rcases hd with t | t
    · have : r = X := j0 (jq t)
      rw [this, abs_of_pos h.X0] at ik
      exact lim0 ik hn
    · have q := cutP_shift t.1 (comp_lim k0 t.1 t.2) (lim_odd ik (by rw [← s]; exact hn)) j
      push_cast at q
      rw [← e] at q
      rwa [incP_eq q]
  have hD := ch_le (sq_nonneg (sin X)) le_rfl c.e0 ((mul_le_of_le_one_right (abs_nonneg _) (sin_sq_le_one X)).trans c.hm)
  have hW : |(|1 - rn ν * sin X ^ 2| - |1 - ν * sin X ^ 2|)| ≤ 1 / 2 ^ 77 * |1 - ν * sin X ^ 2| := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rcases c.hn with t | t
    · exact (ch_le (sq_nonneg (sin X)) le_rfl c.e0 ((mul_le_of_le_one_right (abs_nonneg _) (sin_sq_le_one X)).trans t)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) c.e0)
    · rw [t, sub_self, abs_zero]; positivity
  have D0 : 0 < 1 - m * sin X ^ 2 := by rw [s]; exact i.d
  exact ⟨w', lims h.m0 h.m1 i hw (h.dom.imp_left And.left), lims (le_trans (by positivity) m0') m1'.le i' w' (.inr ⟨m1', rn_ne ν⟩),
    den_near (abs_nonneg _) (abs_pos.2 hw) D0 hW hD, den_near (abs_nonneg _) (abs_pos.2 hw) D0 hW hD⟩

/-- **`Π` with the parameters of the program.** -/
theorem repl_ok (h : Rep ν m X) : (ν ≤ 1 → |incP (rn ν) (rm m) X - incP ν m X| ≤ 1 / 2 ^ 70 * incP ν m X) ∧
    (1 < ν → |incP (rn ν) (rm m) X - incP ν m X| ≤ 1 / 2 ^ 70 * gD ν m X) ∧
    (1 < ν → X < π / 2 → |incP (rn ν) (rm m) X - incP ν m X| ≤ 1 / 2 ^ 70 * gG ν m X) := by
  obtain ⟨j, r, e, hr, j0, jq⟩ := red_ex h.X0 h.hc
  obtain ⟨m0', m1'⟩ := rm_pos h.m1
  have m0'' : 0 ≤ rm m := le_trans (by positivity) m0'
  have i := in_red e hr h.m0 h.m1 h.hs
  have i' := in_red e hr m0'' m1'.le h.hs
  have c := h.c
  have hw := h.hw
  rcases Nat.eq_zero_or_pos j with q | q
  · have t : r = X := j0 q
    rw [t, abs_of_pos h.X0] at i i'
    obtain ⟨-, a, b⟩ := quad i i' c hw
    have G0 := gG_nn ν m X
    have b' : 1 < ν → |incP (rn ν) (rm m) X - incP ν m X| ≤ 1 / 2 ^ 70 * gG ν m X := fun n => (b n).trans (by norm_num; linarith only [G0])
    refine ⟨fun n => (a n).trans ?_, fun n => (b' n).trans (mul_le_mul_of_nonneg_left (gG_le ν m X) (by positivity)), fun n _ => b' n⟩
    have := incP_nn i.toAng (below_ne n i)
    norm_num; linarith only [this]
  · have nq : ¬ X < π / 2 := fun t => q.ne' (jq t)
    obtain ⟨k1, k2⟩ := h.dom.resolve_left fun t => nq t.1
    have hs : rm m = m ∨ m ≤ 1 / 16 := by
      by_cases a : m < 1 / 2 ^ 80
      · exact .inr (a.le.trans (by norm_num))
      · left; unfold rm; rw [ite_eq_right a, ite_eq_right k1.ne]
    have s := (sin_red e).1
    rw [s] at c hw
    obtain ⟨a, b⟩ := far h.m0 k1 m0'' m1' k2 (rn_ne ν) q e hr i i' c
      (chg zero_le_one le_rfl h.m0 h.m1 h.hν (.inr ⟨k1, k2⟩)) hs hw
    refine ⟨fun n => (a n).trans ?_, fun n => (b n).trans ?_, fun _ t => absurd t nq⟩
    · have := (abs_nonneg _).trans (a n)
      norm_num at this ⊢; linarith only [this]
    · have := gD_nn ν m X
      norm_num; linarith only [this]

end Mathri.Special.Ellint3.F64
