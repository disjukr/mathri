/-
How the function of a row of path U changes with `η` (`URow.step`): the slope of its logarithm times `s + |η|` is at most `c`, checked on every
piece (`UP.lip`).
-/
module

public import Mathri.Special.GammaIncInv.UNear
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb Set

/-- `0 < R`, `0 ≤ R'` and `R'·(s + |η|) ≤ c·R` on a piece, for `s = sn/sd` and `c = cn/cd`. -/
def UP.lip (sn sd cn cd : ℕ) (S : UP) : Bool :=
  decide (0 < (Ex.poly S.Q).lo) && decide (0 ≤ (Ex.poly (pmap rder S.Q)).lo) &&
    decide (((Ex.poly (pmap rder S.Q)).hi * (sn * S.q0 + sd * (S.tm.natAbs + 2 * S.th)) * cd : Int) ≤ cn * (Ex.poly S.Q).lo * S.th * sd)

theorem UP.lip_ok {sn sd cn cd : ℕ} {S : UP} (h : S.lip sn sd cn cd = true) (hd : 0 < sd) (hc : 0 < cd) (h0 : 0 < S.th) (hq : 0 < S.q0) {w t : ℝ}
    (hw : |w| ≤ 2) (ht : t ∈ Icc S.lo S.hi) : 0 < S.R w t ∧ 0 ≤ S.R1 w t ∧ S.R1 w t * (sn / sd + |t|) ≤ cn / cd * S.R w t := by
  simp only [UP.lip, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hz := UP.abs_z h0 hq ht
  have l1 := Ex.lo_le hw hz (Ex.poly S.Q)
  have l2 := Ex.lo_le hw hz (Ex.poly (pmap rder S.Q))
  have l3 := (abs_le.1 (Ex.abs_le hw hz (Ex.poly (pmap rder S.Q)))).2
  simp only [Ex.ev] at l1 l2 l3
  have h1' : (0 : ℝ) < (Ex.poly S.Q).lo := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ (Ex.poly (pmap rder S.Q)).lo := by exact_mod_cast h2
  have h3' : ((Ex.poly (pmap rder S.Q)).hi * (sn * S.q0 + sd * (|(S.tm : ℝ)| + 2 * S.th)) * cd : ℝ) ≤ cn * (Ex.poly S.Q).lo * S.th * sd := by
    have k := (Int.cast_le (R := ℝ)).2 h3
    push_cast at k; exact k
  have t0 : (0 : ℝ) < S.th := by exact_mod_cast h0
  have q0 : (0 : ℝ) < S.q0 := by exact_mod_cast hq
  have sd0 : (0 : ℝ) < sd := by exact_mod_cast hd
  have cd0 : (0 : ℝ) < cd := by exact_mod_cast hc
  have K : (0 : ℝ) < 2 ^ S.k := by positivity
  have tb : |t| * S.q0 ≤ |(S.tm : ℝ)| + 2 * S.th := by
    have e := UP.t_eq h0 hq t
    have e' : t * S.q0 = S.tm + S.th * S.z t := by rw [e]; field_simp; rw [← e]
    have a := abs_add_le (S.tm : ℝ) (S.th * S.z t)
    rw [← e', abs_mul, abs_mul, abs_of_pos q0, abs_of_pos t0] at a
    linarith only [a, mul_le_mul_of_nonneg_left hz t0.le]
  set E := ev S.Q w (S.z t)
  set E1 := ev (pmap rder S.Q) w (S.z t)
  have E0 : 0 < E := h1'.trans_le l1
  have E10 : 0 ≤ E1 := h2'.trans l2
  refine ⟨div_pos E0 K, mul_nonneg (div_nonneg E10 K.le) (by positivity), ?_⟩
  change E1 / 2 ^ S.k * (S.q0 / S.th) * (sn / sd + |t|) ≤ cn / cd * (E / 2 ^ S.k)
  have m1 : (sn * S.q0 + sd * (|t| * S.q0)) ≤ sn * S.q0 + sd * (|(S.tm : ℝ)| + 2 * S.th) := by
    linarith only [mul_le_mul_of_nonneg_left tb sd0.le]
  have m0 : 0 ≤ sn * S.q0 + sd * (|t| * S.q0) := by positivity
  have m2 := mul_le_mul_of_nonneg_right (mul_le_mul l3 m1 m0 (E10.trans l3)) cd0.le
  have m3 := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ cn * S.th * sd)
  have m4 : E1 * (sn * S.q0 + sd * (|t| * S.q0)) * cd ≤ cn * E * S.th * sd := by linarith only [m2, m3, h3']
  rw [show E1 / 2 ^ S.k * (S.q0 / S.th) * (sn / sd + |t|) = E1 * (sn * S.q0 + sd * (|t| * S.q0)) / (2 ^ S.k * S.th * sd) by field_simp,
    show (cn : ℝ) / cd * (E / 2 ^ S.k) = cn * E / (cd * 2 ^ S.k) by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left m4 K.le]

/-- The function of a row. -/
noncomputable def URow.f (r : URow) (w : ℝ) : ℝ → ℝ := spl (fun P => P.R w) r.P r.Ps

theorem URow.joins_ok {r : URow} (h : r.ok = true) : joins r.P r.Ps = true := by
  simp only [URow.ok, Bool.and_eq_true] at h; exact h.1.1.1.1

theorem URow.f_eq {r : URow} (h : r.ok = true) (w : ℝ) {S : UP} (hS : S ∈ r.P :: r.Ps) {t : ℝ} (ht : t ∈ Icc S.lo S.hi) : r.f w t = S.R w t :=
  (spl_eq w (r.joins_ok h) hS ht).1

theorem pos_of_mem : ∀ {P : UP} {Ps : List UP}, joins P Ps = true → ∀ {S : UP}, S ∈ P :: Ps → 0 < S.th ∧ 0 < S.q0
  | P, [], h, S, m => by rw [List.mem_singleton.1 m]; exact joins_pos h
  | P, Q :: Ps, h, S, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact joins_pos h
    · simp only [joins, Bool.and_eq_true] at h; exact pos_of_mem h.2 m

/-- From `p` to `q`; the check is for the pieces that reach `p`. -/
theorem URow.step {r : URow} (h : r.ok = true) {sn sd cn cd : ℕ} (hd : 0 < sd) (hc : 0 < cd) {w : ℝ} (hw : |w| ≤ 2) {p q m : ℝ}
    (hl : ∀ S ∈ r.P :: r.Ps, S.lip sn sd cn cd = true ∨ S.hi < p) (hp : r.P.lo ≤ p) (hpq : p ≤ q) (hq : q ≤ endOf r.P r.Ps) (m0 : 0 < m)
    (hm : ∀ u ∈ Icc p q, m ≤ sn / sd + |u|) : 0 < r.f w p ∧ r.f w p ≤ r.f w q ∧ r.f w q ≤ r.f w p * Real.exp (cn / cd / m * (q - p)) := by
  have hj := r.joins_ok h
  set f' := spl (fun P => P.R1 w) r.P r.Ps
  have hder : ∀ t, HasDerivAt (r.f w) (f' t) t := hasDerivAt_spl w hj
  have key : ∀ u ∈ Icc p q, 0 < r.f w u ∧ 0 ≤ f' u ∧ f' u ≤ cn / cd / m * r.f w u := fun u hu => by
    obtain ⟨S, mS, i, H⟩ := spl_mem hj (hp.trans hu.1) (hu.2.trans hq)
    obtain ⟨h1, h2⟩ := pos_of_mem hj mS
    obtain ⟨a, b, c⟩ := UP.lip_ok ((hl S mS).resolve_right (not_lt.2 (hu.1.trans i.2))) hd hc h1 h2 hw i
    have e1 : r.f w u = S.R w u := H _
    have e2 : f' u = S.R1 w u := H _
    rw [e1, e2]
    refine ⟨a, b, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ m0]
    exact (mul_le_mul_of_nonneg_left (hm u hu) b).trans c
  refine ⟨(key p (left_mem_Icc.2 hpq)).1, ?_, exp_step hpq (fun t _ => hder t) (fun t ht => (key t ht).2.2)⟩
  have mono : MonotoneOn (r.f w) (Icc p q) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun u _ => (hder u).continuousAt.continuousWithinAt) (fun u _ => (hder u).differentiableAt.differentiableWithinAt) fun u hu => by
      rw [(hder u).deriv]; exact (key u (interior_subset hu)).2.1
  exact mono (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq) hpq

end Mathri.Special.GammaIncInv
