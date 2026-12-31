/-
The pieces of `LowCell.lean` for one interval of `a`, one after another (`LP.Chain`), and the inverse from them: where `P(a, x) = p` with
`p = u^a/Γ(a+1)`, `u = (a+1)·t`, `x` is within `2^-e` relatively of `u·R(t)` (`LP.inv`).
-/
module

public import Mathri.Special.GammaIncInv.LowCell
import Mathri.Special.GammaIncInv.Inv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set

/-- From `Near` to the inverse, for a `p` with `log p` within `η·a` of that of `t`. -/
theorem Near.inv {δ η a t R S e p x : ℝ} (ha : 0 < a) (ha16 : a ≤ 16) (t0 : 0 < t) (hR : 0 < R) (hS : 0 < S) (X1 : (a + 1) * t * R ≤ 128)
    (e0 : 0 < e) (e20 : e ≤ 1 / 2 ^ 20) (hδ : 0 ≤ δ) (hd : δ * t ≤ 1 / 100) (N : Near δ a t R S) (key : 103 / 100 * ((δ * t + η * (a + 1)) * S) ≤ e * ((a + 1) * R))
    (hη : 0 ≤ η) (hpt : |p - pOf a t| ≤ η * (a * pOf a t)) (hx : 0 < x) (hp : igamma a x = p) : |x - (a + 1) * t * R| ≤ e * ((a + 1) * t * R) := by
  obtain ⟨n1, n2⟩ := N
  have a1 : 0 < a + 1 := by linarith only [ha]
  have X0 : 0 < (a + 1) * t * R := by positivity
  have n3 : |igamma a ((a + 1) * t * R) - p| ≤ 101 / 100 * δ * (a / (a + 1)) * (t * pOf a t) + η * (a * pOf a t) := by
    have := abs_sub_le (igamma a ((a + 1) * t * R)) (pOf a t) p
    rw [abs_sub_comm (pOf a t) p] at this
    linarith only [this, n2, hpt]
  refine near_of_igamma ha ha16 X0 X1 e0 e20 (n3.trans ?_) hx hp
  have D0 := dens_pos ha X0
  set D := dens a ((a + 1) * t * R)
  have m1 := dens_mul ha t0 hR hS
  have m2 := t_mul_dpt ha t0
  set dp := (a + 1) * ((a + 1) * t) ^ (a - 1) / Real.Gamma a
  have ex : Real.exp (-psi a t R S) ≤ 1011 / 1000 := by
    have := (abs_le.1 (abs_exp_sub_one (y := -psi a t R S) (by rw [abs_neg]; exact n1) hd)).2
    linarith only [this, hd]
  have m3 : dp = D * ((a + 1) * S) * Real.exp (-psi a t R S) := by
    rw [m1, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have m4 : a / (a + 1) * (t * pOf a t) = t * t * (D * S) * Real.exp (-psi a t R S) := by
    rw [div_mul_eq_mul_div, div_eq_iff a1.ne']
    calc a * (t * pOf a t) = t * (a * pOf a t) := by ring
      _ = t * (t * dp) := by rw [← m2]
      _ = _ := by rw [m3]; ring
  have m5 : a * pOf a t = t * ((a + 1) * (D * S)) * Real.exp (-psi a t R S) := by rw [← m2, m3]; ring
  have k1 := mul_le_mul_of_nonneg_left ex (by positivity : 0 ≤ 101 / 100 * δ * (t * t * (D * S)) + η * (t * ((a + 1) * (D * S))))
  have k2 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ (1 - 1 / 2 ^ 12 : ℝ) * (t * D))
  have k3 : 0 ≤ δ * (t * t * (D * S)) := by positivity
  have k4 : 0 ≤ η * (t * ((a + 1) * (D * S))) := by positivity
  calc 101 / 100 * δ * (a / (a + 1)) * (t * pOf a t) + η * (a * pOf a t) =
        101 / 100 * δ * (a / (a + 1) * (t * pOf a t)) + η * (a * pOf a t) := by ring
    _ = (101 / 100 * δ * (t * t * (D * S)) + η * (t * ((a + 1) * (D * S)))) * Real.exp (-psi a t R S) := by rw [m4, m5]; ring
    _ ≤ _ := by linarith only [k1, k2, k3, k4]

namespace LP

/-- `(t/(a+1)·2^-d + 2^-32)·S/R` is below `2^-e`, and `x ≤ 128`. -/
def err (I : AI) (d e : ℕ) (P : LP) : Bool :=
  let r := plow (pE P.Q)
  let A : ℤ := I.am - 2 * I.ah + I.q1
  decide (2 * I.ah ≤ I.am) && decide (I.am + 2 * I.ah ≤ 16 * I.q1) &&
  decide ((103 * (((P.tm + 2 * P.th) * I.q1 * 2 ^ 32 + A * P.q0 * 2 ^ d) * pmag (pE P.S) * 2 ^ e) : ℤ) ≤
    100 * (2 ^ d * 2 ^ 32 * P.q0 * P.th * A * r)) &&
  decide ((I.am + 2 * I.ah + I.q1) * (P.tm + 2 * P.th) * pmag (pE P.Q) ≤ 128 * (I.q1 * P.q0 * 2 ^ P.k)) &&
  decide (2 ^ 7 * (P.tm + 2 * P.th) ≤ 2 ^ d * P.q0)

variable {I : AI} {P P' : LP} {d m e : ℕ}

theorem z_lo (h0 : 0 < P.th) (hq : 0 < P.q0) : P.z P.lo = -2 := by
  have h0' : (0 : ℝ) < P.th := by exact_mod_cast h0
  have hq' : (0 : ℝ) < P.q0 := by exact_mod_cast hq
  rw [z, lo]; field_simp; ring

theorem z_hi (h0 : 0 < P.th) (hq : 0 < P.q0) : P.z P.hi = 2 := by
  have h0' : (0 : ℝ) < P.th := by exact_mod_cast h0
  have hq' : (0 : ℝ) < P.q0 := by exact_mod_cast hq
  rw [z, hi]; field_simp; ring

/-- The first piece. -/
theorem near_first (h : P.first = true) (hq : 0 < P.q0) (h0 : 0 < P.th) {a : ℝ} (ha : 0 < a) (δ w : ℝ) :
    P.lo = 0 ∧ Near δ a P.lo (P.R w P.lo) (P.R w P.lo + P.lo * P.R1 w P.lo) := by
  simp only [first, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e0 : P.lo = 0 := by rw [lo, h1]; push_cast; simp
  have tl : ∀ q : Poly, (∀ r ∈ q, rat (-2) r = 0) → ev q w (-2) = 0 := by
    intro q
    induction q with
    | nil => intro _; rfl
    | cons r q ih =>
      intro hq
      have := rv_rat (-2) r
      push_cast at this
      simp only [ev, this, hq r (by simp), ih (fun s hs => hq s (List.mem_cons_of_mem _ hs))]; simp
  have e1 : P.R w P.lo = 1 := by
    rw [R, z_lo h0 hq]
    cases hQ : P.Q with
    | nil => rw [hQ] at h3; exact absurd h3 (by simp; exact (by positivity : (2 : ℤ) ^ P.k ≠ 0).symm)
    | cons r q =>
      rw [hQ] at h2 h3
      have := rv_rat (-2) r
      push_cast at this
      simp only [List.headI, List.tail] at h2 h3
      simp only [ev, this, h3, tl q h2]; push_cast; field_simp; ring
  refine ⟨e0, ?_⟩
  rw [e1, e0, zero_mul, add_zero]; exact near_zero δ ha

private theorem ev_at (c k : Int) (w : ℝ) : ∀ p : Poly, ev (pmap (fun r => [c * rat k r]) p) w 0 = c * ev p w k
  | [] => by simp [pmap, ev]
  | r :: p => by simp only [pmap, ev, rv, ev_at c k w p, rv_rat]; push_cast; ring

private theorem ev_at' (c k : Int) (w : ℝ) : ∀ p : Poly, ev (pmap (fun r => [c * rat k (rder r)]) p) w 0 = c * ev (pmap rder p) w k
  | [] => by simp [pmap, ev]
  | r :: p => by simp only [pmap, ev, rv, ev_at' c k w p, rv_rat]; push_cast; ring

/-- The next piece. -/
theorem near_join (h : join P' P e = true) (hq' : 0 < P'.q0) (h0' : 0 < P'.th) (hq : 0 < P.q0) (h0 : 0 < P.th) (h2t : 2 * P.th ≤ P.tm) (w : ℝ) :
    P'.hi = P.lo ∧ P'.R w P'.hi = P.R w P.lo ∧ P'.R1 w P'.hi = P.R1 w P.lo := by
  simp only [join, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have q' : (0 : ℝ) < P'.q0 := by exact_mod_cast hq'
  have q : (0 : ℝ) < P.q0 := by exact_mod_cast hq
  have t' : (0 : ℝ) < P'.th := by exact_mod_cast h0'
  have t : (0 : ℝ) < P.th := by exact_mod_cast h0
  have h3' : pmap (fun r => [2 ^ e * rat 2 r]) P'.Q = pmap (fun r => [1 * rat (-2) r]) P.Q := by simpa only [one_mul] using h3
  have e3 := congrArg (fun p => ev p w 0) h3'
  have e4 := congrArg (fun p => ev p w 0) h4
  simp only [ev_at, ev_at'] at e3 e4
  push_cast at e3 e4
  refine ⟨?_, ?_, ?_⟩
  · rw [hi, lo, div_eq_div_iff q'.ne' q.ne']
    have h2' : ((P'.tm + 2 * P'.th : ℕ) * P.q0 : ℝ) = (P.tm - 2 * P.th : ℕ) * P'.q0 := by exact_mod_cast h2
    rw [Nat.cast_sub h2t] at h2'; push_cast at h2'; exact h2'
  · rw [R, R, z_hi h0' hq', z_lo h0 hq, h1, pow_add, ← one_mul (ev P.Q w (-2)), ← e3]; field_simp
  · rw [R1, R1, z_hi h0' hq', z_lo h0 hq, h1, pow_add]
    field_simp
    linear_combination e4

/-- `Near` on a whole piece, for every `a` of the interval. -/
def Holds (I : AI) (d : ℕ) (P : LP) : Prop := ∀ a w : ℝ, 0 < a → |w| ≤ 2 → a = (I.am + I.ah * w) / I.q1 →
  ∀ t ∈ Icc P.lo P.hi, Near (1 / 2 ^ d) a t (P.R w t) (P.R w t + t * P.R1 w t)

theorem hd_of (h : P.err I d e = true) (hq : 0 < P.q0) : (1 / 2 ^ d : ℝ) * P.hi ≤ 1 / 100 := by
  simp only [err, Bool.and_eq_true, decide_eq_true_eq] at h
  have h5 : (2 ^ 7 * (P.tm + 2 * P.th) : ℝ) ≤ 2 ^ d * P.q0 := by exact_mod_cast h.2
  have q : (0 : ℝ) < P.q0 := by exact_mod_cast hq
  rw [hi, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ P.tm + 2 * P.th := by positivity
  linarith only [h5, this]

theorem holds_first (h : P.ok I d m = true) (he : P.err I d e = true) (hf : P.first = true) : P.Holds I d := by
  obtain ⟨h1, -, h3, -⟩ := of_ok h
  intro a w ha hw e t ht
  exact near h ha hw e (hd_of he h3) (near_first hf h3 h1 ha _ w).2 ht

theorem lo_le_hi (P : LP) : P.lo ≤ P.hi := by
  rw [lo, hi]
  exact div_le_div_of_nonneg_right (by linarith only [(Nat.cast_nonneg P.th : (0 : ℝ) ≤ P.th)]) (Nat.cast_nonneg _)

theorem Holds.next {j : ℕ} (H : P'.Holds I d) (h' : 0 < P'.th ∧ 0 < P'.q0) (h : P.ok I d m = true) (he : P.err I d e = true) (hj : join P' P j = true) :
    P.Holds I d := by
  obtain ⟨h1, h2, h3, -⟩ := of_ok h
  intro a w ha hw e t ht
  obtain ⟨j1, j2, j3⟩ := near_join hj h'.2 h'.1 h3 h1 h2 w
  have k := H a w ha hw e P'.hi (right_mem_Icc.2 (lo_le_hi P'))
  rw [j2, j3, j1] at k
  exact near h ha hw e (hd_of he h3) k ht

/-- **The inverse on a piece.** -/
theorem Holds.inv (H : P.Holds I d) (h : P.ok I d m = true) (he : P.err I d e = true) (e20 : 20 ≤ e) {a w t p x : ℝ} (ha : 0 < a) (hw : |w| ≤ 2)
    (ea : a = (I.am + I.ah * w) / I.q1) (t0 : 0 < t) (ht : t ∈ Icc P.lo P.hi) (hpt : |p - pOf a t| ≤ 1 / 2 ^ 32 * (a * pOf a t))
    (hx : 0 < x) (hp : igamma a x = p) :
    |x - (a + 1) * t * P.R w t| ≤ 1 / 2 ^ e * ((a + 1) * t * P.R w t) := by
  obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := of_ok h
  have hdd := hd_of he h3
  simp only [err, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, -⟩ := he
  obtain ⟨n1, n2⟩ := H a w ha hw ea t ht
  have th0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q00 : (0 : ℝ) < P.q0 := by exact_mod_cast h3
  have q10 : (0 : ℝ) < I.q1 := by exact_mod_cast h4
  have K0 : (0 : ℝ) < 2 ^ P.k := by positivity
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have ah0 : (0 : ℝ) ≤ I.ah := Nat.cast_nonneg _
  have a_hi : a * I.q1 ≤ I.am + 2 * I.ah := by
    rw [ea, div_mul_cancel₀ _ q10.ne']; have := mul_le_mul_of_nonneg_left w2 ah0; linarith only [this]
  have a_lo : I.am - 2 * I.ah ≤ a * I.q1 := by
    rw [ea, div_mul_cancel₀ _ q10.ne']; have := mul_le_mul_of_nonneg_left w1 ah0; linarith only [this]
  have a16 : a ≤ 16 := by
    have : (I.am + 2 * I.ah : ℝ) ≤ 16 * I.q1 := by exact_mod_cast e2
    exact le_of_mul_le_mul_right (a_hi.trans this) q10
  have t_hi : t * P.q0 ≤ P.tm + 2 * P.th := (le_div_iff₀ q00).1 ht.2
  have hz := abs_z h1 h3 ht
  have r1 : (plow (pE P.Q) : ℝ) ≤ ev P.Q w (P.z t) := plow_le hw hz _
  have r2 : ev P.Q w (P.z t) ≤ pmag (pE P.Q) := (le_abs_self _).trans (abs_ev_le hw hz _)
  have s1 : (plow (pE P.S) : ℝ) ≤ ev P.S w (P.z t) := plow_le hw hz _
  have s2 : ev P.S w (P.z t) ≤ pmag (pE P.S) := (le_abs_self _).trans (abs_ev_le hw hz _)
  have r0 : (0 : ℝ) < plow (pE P.Q) := by exact_mod_cast h5
  have s0 : (0 : ℝ) < plow (pE P.S) := by exact_mod_cast h6
  have hR : 0 < P.R w t := div_pos (r0.trans_le r1) K0
  have eS := S_eq h1 w t
  have hS : 0 < P.R w t + t * P.R1 w t := by rw [eS]; exact div_pos (s0.trans_le s1) (by positivity)
  set R := P.R w t
  set S := P.R w t + t * P.R1 w t
  have a1 : 0 < a + 1 := by linarith only [ha]
  have X0 : 0 < (a + 1) * t * R := by positivity
  have X1 : (a + 1) * t * R ≤ 128 := by
    have f1 : (a + 1) * I.q1 ≤ I.am + 2 * I.ah + I.q1 := by linarith only [a_hi]
    have f2 : R * 2 ^ P.k ≤ pmag (pE P.Q) := by
      have : R * 2 ^ P.k = ev P.Q w (P.z t) := div_mul_cancel₀ _ K0.ne'
      rw [this]; exact r2
    have f3 : ((I.am + 2 * I.ah + I.q1) * (P.tm + 2 * P.th) * pmag (pE P.Q) : ℝ) ≤ 128 * (I.q1 * P.q0 * 2 ^ P.k) := by exact_mod_cast e4
    have f4 := mul_le_mul (mul_le_mul f1 t_hi (by positivity) (by positivity)) f2 (by positivity) (by positivity)
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < I.q1 * P.q0 * 2 ^ P.k)
    linarith only [f3, f4]
  -- `t·S` against `R`
  have key : 103 / 100 * ((1 / 2 ^ d * t + 1 / 2 ^ 32 * (a + 1)) * S) ≤ 1 / 2 ^ e * ((a + 1) * R) := by
    set A : ℝ := I.am - 2 * I.ah + I.q1 with hA
    have f1 : A ≤ (a + 1) * I.q1 := by rw [hA]; linarith only [a_lo]
    have f0 : 0 < A := by
      have : (2 * I.ah : ℝ) ≤ I.am := by exact_mod_cast e1
      rw [hA]; linarith only [this, q10]
    have f2 : (103 * (((P.tm + 2 * P.th) * I.q1 * 2 ^ 32 + A * P.q0 * 2 ^ d) * pmag (pE P.S) * 2 ^ e) : ℝ) ≤
      100 * (2 ^ d * 2 ^ 32 * P.q0 * P.th * A * plow (pE P.Q)) := by rw [hA]; exact_mod_cast e3
    set s := ev P.S w (P.z t)
    set r := ev P.Q w (P.z t)
    have s00 : 0 < s := s0.trans_le s1
    -- divided by `A`, the left side only falls when `A` grows to `(a+1)·q1`
    have g1 : 103 * (((t * P.q0) * I.q1 * 2 ^ 32 + A * P.q0 * 2 ^ d) * s * 2 ^ e) ≤ 100 * (2 ^ d * 2 ^ 32 * P.q0 * P.th * A * r) := by
      have u1 : ((t * P.q0) * I.q1 * 2 ^ 32 + A * P.q0 * 2 ^ d) ≤ (P.tm + 2 * P.th) * I.q1 * 2 ^ 32 + A * P.q0 * 2 ^ d := by
        have := mul_le_mul_of_nonneg_right t_hi (by positivity : (0 : ℝ) ≤ I.q1 * 2 ^ 32)
        linarith only [this]
      have u2 := mul_le_mul_of_nonneg_right (mul_le_mul u1 s2 s00.le (by positivity)) (by positivity : (0 : ℝ) ≤ 2 ^ e)
      have u3 := mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 2 ^ d * 2 ^ 32 * P.q0 * P.th * A)
      linarith only [u2, u3, f2]
    have g2 : 103 * ((t * I.q1 * 2 ^ 32 + (a + 1) * I.q1 * 2 ^ d) * s * 2 ^ e) * A ≤
        100 * (2 ^ d * 2 ^ 32 * P.th * ((a + 1) * I.q1) * r) * A := by
      have u1 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ (a + 1) * I.q1)
      have u2 := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ 103 * (t * P.q0 * I.q1 * 2 ^ 32 * s * 2 ^ e))
      refine le_of_mul_le_mul_right ?_ q00
      linarith only [u1, u2]
    have g3 : 103 * ((t * 2 ^ 32 + (a + 1) * 2 ^ d) * s * 2 ^ e) ≤ 100 * (2 ^ d * 2 ^ 32 * P.th * (a + 1) * r) := by
      refine le_of_mul_le_mul_right ?_ q10
      linarith only [le_of_mul_le_mul_right g2 f0]
    have eR : R = r / 2 ^ P.k := rfl
    rw [eS, eR]
    have l1 : 103 / 100 * ((1 / 2 ^ d * t + 1 / 2 ^ 32 * (a + 1)) * (s / (P.th * 2 ^ P.k))) =
      103 * ((t * 2 ^ 32 + (a + 1) * 2 ^ d) * s * 2 ^ e) * (1 / (100 * 2 ^ d * 2 ^ 32 * P.th * 2 ^ P.k * 2 ^ e)) := by field_simp
    have l2 : 1 / 2 ^ e * ((a + 1) * (r / 2 ^ P.k)) =
      100 * (2 ^ d * 2 ^ 32 * P.th * (a + 1) * r) * (1 / (100 * 2 ^ d * 2 ^ 32 * P.th * 2 ^ P.k * 2 ^ e)) := by field_simp
    rw [l1, l2]
    exact mul_le_mul_of_nonneg_right g3 (by positivity)
  exact Near.inv ha a16 t0 hR hS X1 (by positivity) (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) e20))
    (by positivity) ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans hdd) ⟨n1, n2⟩ key (by positivity) hpt hx hp

end LP

end Mathri.Special.GammaIncInv
