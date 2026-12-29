/-
The steps of the proof for the program's tables below the transition region (`Mathri.Special.BesselJV.ExpAll`) that do not depend on its numbers.
-/
module

public import Mathri.Special.BesselJV.ExpCmp
public import Mathri.Special.BesselJV.ExpRel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN hiding along_of y_join y_step cell_y edge_val evOK ezOK teOK_spec evOK_spec ezOK_spec bC aC rowF S1 phT eF eV phase_near sumR hdR sumR_ev hdR_ev joinOK join_of vM pT pV pR EB vM_ev pT_has pV_has edge_u edge_g edge_sq th_edge K0 K0_pos cs phOK phOK_spec eFL eVL edgeOK edgeOK_spec szOK stepOK step join xT fT vT xT_pos xT_sq xT_has

private theorem a_e {c : Cl} (hW : 0 < c.W) : ((59049 * c.W : ℤ) : ℝ) * aC c (-sA ^ 2) = ((-231200 - 59049 * c.L : ℤ) : ℝ) := by
  have w : (c.W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  rw [aC, sA]; push_cast; field_simp; norm_num

/-- The values of `T`'s polynomial at the edge are at most 4. -/
theorem si_spec {c : Cl} {T : List (List ℤ)} (W0 : 0 < c.W) (h : (cOZ (4 * 2 ^ 54 * (59049 * c.W) ^ T.length) (rT c T) &&
    cOZ (4 * 2 ^ 54 * (10692 * c.W) * (59049 * c.W) ^ (vM c T).length) (rT c (vM c T))) = true) {q : ℝ} (b0 : 0 ≤ bC c q) (b1 : bC c q ≤ 1) :
    |pT c T q (-sA ^ 2)| ≤ 4 ∧ |pV c T q (-sA ^ 2)| ≤ 4 := by
  rw [Bool.and_eq_true] at h
  have u := cOZ_spec h.1 b0 b1
  have v := cOZ_spec h.2 b0 b1
  rw [rT, rowE_ev (a_e W0)] at u v
  have wR : (0 : ℝ) < c.W := by exact_mod_cast W0
  push_cast at u v
  constructor
  · rw [abs_mul, abs_of_pos (by positivity)] at u
    rw [pT, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54), div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (59049 * c.W) ^ T.length)
    linarith only [u]
  · rw [abs_mul, abs_of_pos (by positivity)] at v
    rw [pV, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10692 * c.W * 2 ^ 54), div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (59049 * c.W) ^ (vM c T).length)
    linarith only [v]

variable {n x : ℝ}

/-- `Y_v` and `x·Y_v'` over `Y`'s constant. -/
noncomputable def yE (n x : ℝ) : ℝ := yV n x / cEY
noncomputable def dE (n x : ℝ) : ℝ := yD n x / cEY

theorem yE_has (hn : 6 ≤ n) (x : ℝ) (hx : 0 < x) : HasDerivAt (yE n) (dE n x / x) x :=
  (((yV_eq (.inl (by linarith only [hn])) hx).1).div_const cEY).congr_deriv (by rw [dE]; ring)

theorem dE_has (hn : 6 ≤ n) (x : ℝ) (hx : 0 < x) : HasDerivAt (dE n) ((n ^ 2 - x ^ 2) * yE n x / x) x :=
  (((yV_eq (.inl (by linarith only [hn])) hx).2).div_const cEY).congr_deriv (by rw [yE]; ring)

/-- The edge of the region: where `g = 1/s³`. -/
theorem edge_e (hn : 6 ≤ n) : ∃ q : ℝ, (0 < q ∧ q ≤ 10 / 33 ∧ q ^ 3 * n ^ 2 = 1) ∧ (0 < xT n q (-sA ^ 2) ∧ xT n q (-sA ^ 2) < n) ∧
    gE n (xT n q (-sA ^ 2)) = 19683 / 39304 ∧ 4 ≤ rE n (xT n q (-sA ^ 2)) := by
  obtain ⟨q, hq, hq1, h3⟩ := exists_qA hn
  obtain ⟨e, r, g, -, -⟩ := edgeA (by linarith only [hn] : 0 < n) hq hq1 h3
  refine ⟨q, ⟨hq, hq1, h3⟩, e, by rw [g, sA_g], ?_⟩
  rw [r, le_div_iff₀ hq, sA]; linarith only [hq1]

/-- The left end of a cell of `Y` from its right. -/
theorem border_e (hn : 6 ≤ n) (hx : 0 < x) (hx1 : x < n) {G : ℝ} (hG : G ≤ 19683 / 39304) (h : gE n x ≤ G) : ∃ b, x ≤ b ∧ b < n ∧ gE n b = G := by
  obtain ⟨q, -, ⟨e0, en⟩, g, -⟩ := edge_e hn
  obtain ⟨b, xb, be, gb⟩ := border hx (x_le hx hx1 e0 en (by rw [g]; exact h.trans hG)) en h (by rw [g]; exact hG)
  exact ⟨b, xb, be.trans_lt en, gb⟩

/-- What a cell's state says of the sizes. -/
def sizeOK (c : Ec) (z : ℤ) (r r₁ : ℕ) (Ψ ρ : ℚ) : Bool :=
  decide (0 < c.lo z r ∧ 0 < c.mu z r ∧ Ψ ≤ 1 / 2 ∧ 1 / 8 ≤ ρ ∧ ρ ≤ 1 - c.g / 2 - c.g * (r₁ / (c.B * c.H * 2 ^ 54)) / c.lo z r - 2 * (c.mu z r * Ψ) / c.lo z r ^ 2)

theorem y_size {c : Ec} {M : List (List ℤ)} {z : ℤ} {r r₁ : ℕ} {Ψ ρ : ℚ} (hc : c.ok = true) (hz : Sz c M z r r₁) (ok : sizeOK c z r r₁ Ψ ρ = true)
    (hx : 0 < x) (hx1 : x < n) (i : InE c n x) (hr : 4 ≤ rE n x) (h : Ps Ψ (c.mu z r) n (yE n) (dE n) (eW c M n) (eW₁ c M n) x) :
    yV n x < 0 ∧ 1 / 2 * -yV n x ≤ yD n x ∧ ρ * rE n x * -yV n x ≤ yD n x := by
  obtain ⟨m0, μ0, hE, h8, hρ⟩ := of_decide_eq_true ok
  obtain ⟨⟨w0, -⟩, w2⟩ := hz.le hc hx hx1 i
  have hρ := (Rat.cast_le (K := ℝ)).2 hρ
  have h8 := (Rat.cast_le (K := ℝ)).2 h8
  have hE := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hρ hE h8
  obtain ⟨y0, d⟩ := h.d_ge hx hx1 (m := c.lo z r) (M₁ := r₁ / (c.B * c.H * 2 ^ 54)) (G := c.g) (ρ := ρ) (by exact_mod_cast m0) (by exact_mod_cast μ0)
    (by rw [Ec.lo]; push_cast; exact w0) w2 (by rw [Ec.g]; push_cast; exact i.b1) hE hρ
  have c0 := cEY_neg
  have y1 : yV n x < 0 := by
    by_contra k
    exact absurd y0 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 k) c0.le))
  have e1 : yV n x = cEY * yE n x := by rw [yE, mul_div_cancel₀ _ c0.ne]
  have e2 : yD n x = cEY * dE n x := by rw [dE, mul_div_cancel₀ _ c0.ne]
  have k := mul_le_mul_of_nonneg_left d (neg_nonneg.2 c0.le)
  have r0 := rE_pos hx hx1
  have yy := mul_nonneg (neg_nonneg.2 c0.le) y0.le
  have k2 : 1 / 2 ≤ ρ * rE n x := by
    have := mul_le_mul h8 hr (by norm_num) (by linarith only [h8])
    linarith only [this]
  have k3 := mul_le_mul_of_nonneg_right k2 yy
  refine ⟨y1, ?_, ?_⟩ <;> rw [e1, e2]
  · linarith only [k, k3]
  · linarith only [k]

/-- The table of `Y` on a cell. -/
theorem y_tab (hn : 6 ≤ n) {c : Ec} {M : List (List ℤ)} {z : ℤ} {r r₁ : ℕ} {Ψ ρ gl gh ε : ℚ} {κ s : ℤ} {N : List (List ℤ)} (hc : c.ok = true) (hz : Sz c M z r r₁)
    (hx : 0 < x) (hx1 : x < n) (i : InE c n x) (h : Ps Ψ (c.mu z r) n (yE n) (dE n) (eW c M n) (eW₁ c M n) x) (hP : Pe c M κ s N gl gh ρ)
    (ok : decide (0 < c.lo z r ∧ 0 < c.mu z r ∧ ρ / c.lo z r + Ψ ≤ ε * (1 - Ψ) ∧ Ψ < 1) = true) (g0 : (gl : ℝ) ≤ gE n x) (g1 : gE n x ≤ gh) :
    |cEY * aE 1 n x * (ev2 (240 / 31 * (1 / rE n x) - 1) (κ * gE n x - s) N / 2 ^ 120) - yV n x| ≤ ε * |yV n x| := by
  obtain ⟨m0, μ0, hε, h1⟩ := of_decide_eq_true ok
  have hε := (Rat.cast_le (K := ℝ)).2 hε
  push_cast at hε
  exact rel_tab cEY_neg.ne (aE_pos 1 hx hx1) (by exact_mod_cast m0) (by rw [Ec.lo]; push_cast; exact (hz.le hc hx hx1 i).1.1)
    (h.nn hx hx1 (by exact_mod_cast μ0)).2 (hP n x hn hx hx1 i g0 g1) hε (by exact_mod_cast h1)

/-- From a relative error, a lower bound. -/
theorem low_tab {y c' a w E m k : ℝ} (a0 : 0 < a) (m0 : 0 < m) (hw : m ≤ w) (h1 : |y / c' / (a * w) - 1| ≤ E) (h2 : k ≤ m * (1 - E)) (hE : E ≤ 1) :
    k * a ≤ y / c' := by
  have aw : 0 < a * w := mul_pos a0 (m0.trans_le hw)
  have h := (abs_le.1 h1).1
  have g : (1 - E) * (a * w) ≤ y / c' := (le_div_iff₀ aw).1 (by linarith only [h])
  have u := mul_le_mul_of_nonneg_right h2 a0.le
  have v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw a0.le) (by linarith only [hE] : 0 ≤ 1 - E)
  linarith only [g, u, v]

/-- From a relative error, an upper bound. -/
theorem up_tab {y c' a w E m k : ℝ} (a0 : 0 < a) (w0 : 0 < w) (hw : w ≤ m) (h1 : |y / c' / (a * w) - 1| ≤ E) (h2 : m * (1 + E) ≤ k) : y / c' ≤ k * a := by
  have aw : 0 < a * w := mul_pos a0 w0
  have h := (abs_le.1 h1).2
  have g : y / c' ≤ (1 + E) * (a * w) := (div_le_iff₀ aw).1 (by linarith only [h])
  have E0 := (abs_nonneg _).trans h1
  have u := mul_le_mul_of_nonneg_right h2 a0.le
  have v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw a0.le) (by linarith only [E0] : 0 ≤ 1 + E)
  linarith only [g, u, v]

/-- `|Y|` is not below its first term, but for a thousandth, and at most half as much again. -/
theorem y_lo {c : Ec} {M : List (List ℤ)} {z : ℤ} {r r₁ : ℕ} {Ψ : ℚ} (hc : c.ok = true) (hz : Sz c M z r r₁) (hx : 0 < x) (hx1 : x < n) (i : InE c n x)
    (h : Ps Ψ (c.mu z r) n (yE n) (dE n) (eW c M n) (eW₁ c M n) x) (ok : decide (0 < c.lo z r ∧ 0 < c.mu z r ∧ 999 / 1000 ≤ c.lo z r * (1 - Ψ) ∧ c.hi z r * (1 + Ψ) ≤ 3 / 2 ∧ Ψ < 1) = true) :
    999 / 1000 * aE 1 n x ≤ yV n x / cEY ∧ yV n x / cEY ≤ 3 / 2 * aE 1 n x := by
  obtain ⟨m0, μ0, hk, hl, h1⟩ := of_decide_eq_true ok
  have hk := (Rat.cast_le (K := ℝ)).2 hk
  have hl := (Rat.cast_le (K := ℝ)).2 hl
  push_cast at hk hl
  have w := (hz.le hc hx hx1 i).1
  have m0' : (0 : ℝ) < c.lo z r := by exact_mod_cast m0
  refine ⟨?_, up_tab (aE_pos 1 hx hx1) (m0'.trans_le (by rw [Ec.lo]; push_cast; exact w.1)) (by rw [Ec.hi]; push_cast; exact w.2) (h.nn hx hx1 (by exact_mod_cast μ0)).2 hl⟩
  exact low_tab (aE_pos 1 hx hx1) (by exact_mod_cast m0) (by rw [Ec.lo]; push_cast; exact (hz.le hc hx hx1 i).1.1) (h.nn hx hx1 (by exact_mod_cast μ0)).2 hk (by exact_mod_cast h1.le)

end Mathri.Special.BesselJV
