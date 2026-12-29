/-
The region below the transition put together: with errors `εJ·J` and `εY·|Y|` of the two forms, every `c·J - s·Y` has one of at most `ε·aL`,
`ε ≥ (εJ + εY)/2`, `εY` (`refl_half`, `e_fin`), for `x·Y'/|Y| ≤ x·J'/J`: at the right end by the polynomials of the transition region
(`hfOK`), from there on by `prod_anti`.
-/
module

public import Mathri.Special.BesselJV.ExpStartPol
public import Mathri.Special.BesselJV.ExpRel
public import Mathri.Special.BesselJV.Refl
public import Mathri.Special.BesselJV.Half
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN hiding along_of edge_val evOK ezOK xT fT vT K0 K0_pos pT pV vM bC aC rowF
open Mathri.Poly (mul)

theorem refl_half {J dj Y dy c s eJ eY εJ εY ε : ℝ} (hJ : 0 < J) (hY : Y < 0) (rj : J ≤ dj) (ry : 1 / 2 * -Y ≤ dy)
    (h : 0 ≤ -Y * dj - J * dy) (e1 : |eJ| ≤ εJ * J) (e2 : |eY| ≤ εY * -Y) (h1 : εJ + εY ≤ 2 * ε) (h2 : εY ≤ ε) :
    |c * eJ - s * eY| ≤ ε * aL (c * J - s * Y) (c * dj - s * dy) := by
  have y0 : 0 < -Y := by linarith only [hY]
  have dj0 : 0 < dj := by linarith only [hJ, rj]
  have dy0 : 0 < dy := by linarith only [y0, ry]
  have E1 : 0 ≤ εJ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans e1) hJ
  have E2 : 0 ≤ εY := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans e2) y0
  have E0 : 0 ≤ ε := E2.trans h2
  have t := abs_sub (c * eJ) (s * eY)
  rw [abs_mul, abs_mul] at t
  have a := mul_le_mul_of_nonneg_left e1 (abs_nonneg c)
  have b := mul_le_mul_of_nonneg_left e2 (abs_nonneg s)
  have k1 := mul_le_mul_of_nonneg_left (aL_1 (c * J - s * Y) (c * dj - s * dy)) E0
  have k2 := mul_le_mul_of_nonneg_left (aL_2 (c * J - s * Y) (c * dj - s * dy)) E0
  have A0 : 0 ≤ |c| * J := by positivity
  have B0 : 0 ≤ |s| * -Y := by positivity
  rcases signs c s with g | g
  · -- `|f|` is the sum of its parts, and `|x·f'|` at least their difference if the part of `J` is the larger
    have f : |c * J - s * Y| = |c| * J + |s| * -Y := by rw [← g J (-Y) hJ.le y0.le]; congr 1; ring
    have d := abs_sub_abs_le_abs_sub (c * dj) (s * dy)
    rw [abs_mul, abs_mul, abs_of_pos dj0, abs_of_pos dy0] at d
    rw [f] at k1
    rcases le_total (|c| * J) (|s| * -Y) with u | u
    · have m := mul_nonneg E0 (abs_nonneg (c * dj - s * dy))
      have n1 := mul_le_mul_of_nonneg_right h1 A0
      have n2 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 u)
      linarith only [t, a, b, k1, m, n1, n2]
    · -- `dy/|Y| ≤ dj/J`
      have v : |c| * J - |s| * -Y ≤ |c * dj - s * dy| := by
        refine le_trans ?_ d
        have w1 := mul_nonneg (abs_nonneg s) h
        have w2 := mul_nonneg (sub_nonneg.2 u) (sub_nonneg.2 rj)
        refine le_of_mul_le_mul_left ?_ hJ
        linarith only [w1, w2]
      have n1 := mul_le_mul_of_nonneg_left v E0
      have n2 := mul_le_mul_of_nonneg_right h1 A0
      have n3 := mul_nonneg E2 (sub_nonneg.2 u)
      linarith only [t, a, b, k1, n1, n2, n3]
  · have d : |c * dj - s * dy| = |c| * dj + |s| * dy := g dj dy dj0.le dy0.le
    rw [d] at k2
    have n1 := mul_le_mul_of_nonneg_right h1 A0
    have n2 := mul_le_mul_of_nonneg_right h2 B0
    have n3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rj (abs_nonneg c)) E0
    have n4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ry (abs_nonneg s)) E0
    have n5 := mul_nonneg E2 A0
    linarith only [t, a, b, k2, n1, n2, n3, n4, n5]

/-! ## The right end -/

/-- `-(Φ_Y·V_J) - Φ_J·V_Y` at `S = -s²` by the polynomials: near `z/2^54`, up to `r/2^54`. -/
def hfOK (z r : ℤ) (c c' : Cl) (T T' : List (List ℤ)) : Bool :=
  decide (0 < c.W ∧ 0 < c'.W ∧ c'.A = c.A ∧ c'.B = c.B) &&
    cOZ (r * ((59049 * c.W) ^ T.length * (59049 * c.W) ^ (vM c T).length * (59049 * c'.W) ^ T'.length * (59049 * c'.W) ^ (vM c' T').length *
        (10692 * c.W) * (10692 * c'.W) * 2 ^ 54))
      (ad1 (-1) (ad1 (-((59049 * c.W) ^ (vM c T).length * (59049 * c'.W) ^ T'.length * (10692 * c.W)))
          [-(z * ((59049 * c.W) ^ T.length * (59049 * c.W) ^ (vM c T).length * (59049 * c'.W) ^ T'.length * (59049 * c'.W) ^ (vM c' T').length *
        (10692 * c.W) * (10692 * c'.W) * 2 ^ 54))]
          (mul (rT c T) (rT c' (vM c' T'))))
        ((mul (rT c' T') (rT c (vM c T))).map ((59049 * c.W) ^ T.length * (59049 * c'.W) ^ (vM c' T').length * (10692 * c'.W) * ·)))

private theorem a_e {c : Cl} (hW : 0 < c.W) : ((59049 * c.W : ℤ) : ℝ) * aC c (-sA ^ 2) = ((-231200 - 59049 * c.L : ℤ) : ℝ) := by
  have w : (c.W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  rw [aC, sA]; push_cast; field_simp; norm_num

theorem hfOK_spec {z r : ℤ} {c c' : Cl} {T T' : List (List ℤ)} (h : hfOK z r c c' T T' = true) {q : ℝ} (b0 : 0 ≤ bC c q) (b1 : bC c q ≤ 1) :
    |-(pT c' T' q (-sA ^ 2) * pV c T q (-sA ^ 2)) - pT c T q (-sA ^ 2) * pV c' T' q (-sA ^ 2) - z / 2 ^ 54| ≤ (r : ℝ) / 2 ^ 54 := by
  rw [hfOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨W0, W0', eA, eB⟩, h⟩ := h
  have bb : bC c' q = bC c q := by rw [bC, bC, eA, eB]
  have L := cOZ_spec h b0 b1
  rw [ad1_ev, ad1_ev, smul_ev, mul_ev1, mul_ev1, rT, rT, rT, rT, rowE_ev (a_e W0), rowE_ev (a_e W0), rowE_ev (a_e W0'), rowE_ev (a_e W0')] at L
  simp only [ev1] at L
  have w0 : (0 : ℝ) < c.W := by exact_mod_cast W0
  have w0' : (0 : ℝ) < c'.W := by exact_mod_cast W0'
  rw [pT, pT, pV, pV, bb]
  push_cast at L
  have q1 : 0 < (59049 * (c.W : ℝ)) ^ T.length := by positivity
  have q2 : 0 < (59049 * (c.W : ℝ)) ^ (vM c T).length := by positivity
  have q3 : 0 < (59049 * (c'.W : ℝ)) ^ T'.length := by positivity
  have q4 : 0 < (59049 * (c'.W : ℝ)) ^ (vM c' T').length := by positivity
  generalize (59049 * (c.W : ℝ)) ^ T.length = c₁ at *
  generalize (59049 * (c.W : ℝ)) ^ (vM c T).length = c₂ at *
  generalize (59049 * (c'.W : ℝ)) ^ T'.length = c₃ at *
  generalize (59049 * (c'.W : ℝ)) ^ (vM c' T').length = c₄ at *
  generalize ev2 _ _ T = t at *
  generalize ev2 _ _ (vM c T) = v at *
  generalize ev2 _ _ T' = t' at *
  generalize ev2 _ _ (vM c' T') = v' at *
  have pp : 0 < c₁ * c₂ * c₃ * c₄ * (10692 * c.W) * (10692 * c'.W) * (2 : ℝ) ^ 108 := by positivity
  refine le_of_mul_le_mul_left ?_ pp
  rw [← abs_of_pos pp, ← abs_mul, abs_of_pos pp]
  refine (le_of_eq ?_).trans (L.trans_eq ?_)
  · congr 1; field_simp; ring
  · field_simp; norm_num

/-- With errors `d₁, …, d₄` of `Φ_J`, `V_J`, `Φ_Y`, `V_Y`, all at most 4. -/
theorem half_edge {n q : ℝ} (hq : 0 < q) {F D F' D' : ℝ → ℝ} {S a b a' b' δ v : ℝ} (h1 : |fT n q F S - a| ≤ δ) (h2 : |vT n q D S - b| ≤ δ)
    (h3 : |fT n q F' S - a'| ≤ δ) (h4 : |vT n q D' S - b'| ≤ δ) (n1 : |fT n q F S| ≤ 4) (n2 : |vT n q D S| ≤ 4) (n3 : |a'| ≤ 4) (n4 : |b'| ≤ 4)
    (h : v ≤ -(a' * b) - a * b') (hv : 16 * δ ≤ v) : 0 ≤ -F' (xT n q S) * D (xT n q S) - F (xT n q S) * D' (xT n q S) := by
  have k0 := K0_pos
  have sq := Real.sqrt_pos.2 hq
  have s2 := Real.sq_sqrt hq.le
  have mm : ∀ {x y e : ℝ}, |x| ≤ 4 → |y| ≤ e → |x * y| ≤ 4 * e := fun {x y e} hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  have t1 := abs_le.1 (mm n2 h3)
  have t2 := abs_le.1 (mm n3 h2)
  have t3 := abs_le.1 (mm n1 h4)
  have t4 := abs_le.1 (mm n4 h1)
  have k : 0 ≤ -(fT n q F' S * vT n q D S) - fT n q F S * vT n q D' S := by linarith only [t1.2, t2.2, t3.2, t4.2, h, hv]
  have e : -F' (xT n q S) * D (xT n q S) - F (xT n q S) * D' (xT n q S) = K0 ^ 2 * (-(fT n q F' S * vT n q D S) - fT n q F S * vT n q D' S) := by
    simp only [fT, vT]; field_simp; rw [s2]
  rw [e]; positivity

/-- `J·x·Y' ≤ -Y·x·J'` left of `e`. -/
theorem e_prod {n : ℝ} (hn : 0 < n) {e : ℝ} (en : e < n) (hJ : ∀ t, 0 < t → t ≤ e → 0 < jV n t ∧ rE n t * jV n t ≤ jD n t)
    (hY : ∀ t, 0 < t → t ≤ e → yV n t < 0) (hf : 0 ≤ -yV n e * jD n e - jV n e * yD n e) {x : ℝ} (hx : 0 < x) (hxe : x ≤ e) :
    0 ≤ -yV n x * jD n x - jV n x * yD n x :=
  prod_anti (f := jV n) (df := jD n) (g := yV n) (dg := yD n) (R := fun t => n ^ 2 - t ^ 2) (e := e) (fun t a _ => jV_has n a)
    (fun t a _ => (jD_has n a).congr_deriv (by ring)) (fun t a _ => (yV_eq (.inl hn.le) a).1)
    (fun t a _ => (yV_eq (.inl hn.le) a).2.congr_deriv (by ring)) (fun t a b => (hJ t a b).1) (fun t a b => (hY t a b).le)
    (fun t a b => by
      have tn := b.trans_lt en
      rw [← rE_sq a tn, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (rE_pos a tn).le (hJ t a b).1.le) (hJ t a b).2 2) hf hx hxe

/-- **The region**: `e` its right end. -/
theorem e_fin {n : ℝ} (hn : 0 < n) {e : ℝ} (en : e < n) (r1 : 1 ≤ rE n e) (hJ : ∀ t, 0 < t → t ≤ e → 0 < jV n t ∧ rE n t * jV n t ≤ jD n t)
    (hY : ∀ t, 0 < t → t ≤ e → yV n t < 0 ∧ 1 / 2 * -yV n t ≤ yD n t) (hf : 0 ≤ -yV n e * jD n e - jV n e * yD n e) {x : ℝ} (hx : 0 < x) (hxe : x ≤ e)
    {eJ eY εJ εY ε : ℝ} (e1 : |eJ| ≤ εJ * jV n x) (e2 : |eY| ≤ εY * -yV n x) (h1 : εJ + εY ≤ 2 * ε) (h2 : εY ≤ ε) (c s : ℝ) :
    |c * eJ - s * eY| ≤ ε * aL (c * jV n x - s * yV n x) (c * jD n x - s * yD n x) := by
  have p := e_prod hn en hJ (fun t a b => (hY t a b).1) hf hx hxe
  have rr := r1.trans (gE_mono hx hxe en).2
  have j := (hJ x hx hxe).1
  have k := (mul_le_mul_of_nonneg_right rr j.le).trans (hJ x hx hxe).2
  rw [one_mul] at k
  exact refl_half j (hY x hx hxe).1 k (hY x hx hxe).2 p e1 e2 h1 h2

end Mathri.Special.BesselJV
