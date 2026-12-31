/-
The certificate of a piece of the uniform path. `x = a·λ(η, I)`, `I = 1/a`, `η = z/√a`, `P(a, x) = Φ(z)`; `λ = R` or `λ = R^4`, `R` a polynomial
with integer coefficients in two variables `w, z ∈ [-2, 2]`, `I = (am + ah·w)/q₁` and `η = (tm + th·z)/q₀`. The kernel bounds
`N = (1-I)·λ'/λ - λ' + η + I·λ''/λ'`, which is `I` times the derivative of `Ψ` (`UReal.lean`), by `2^-d·(|η| + I)` (`UP.ok`). Where the box
touches `η = I = 0`, `N` has to be `0` there, and the bound comes from the derivatives.
-/
module

public import Mathri.Special.GammaIncInv.UEx
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb Set

/-- A piece: `R = Q(w, z)/2^k`, `w` the outer variable. -/
structure UP where
  k : ℕ
  tm : Int
  th : ℕ
  q0 : ℕ
  Q : Poly

/-- `I·dΨ/dη` by `R` and its derivatives; `λ = R^4` if `un`. -/
noncomputable def resid (un : Bool) (I η r r1 r2 : ℝ) : ℝ :=
  if un then (1 - I) * (4 * r1 / r) - 4 * r ^ 3 * r1 + η + I * (3 * r1 / r + r2 / r1) else (1 - I) * (r1 / r) - r1 + η + I * (r2 / r1)

namespace UP

noncomputable section
def z (P : UP) (t : ℝ) : ℝ := (P.q0 * t - P.tm) / P.th
def R (P : UP) (w t : ℝ) : ℝ := ev P.Q w (P.z t) / 2 ^ P.k
def R1 (P : UP) (w t : ℝ) : ℝ := ev (pmap rder P.Q) w (P.z t) / 2 ^ P.k * (P.q0 / P.th)
def R2 (P : UP) (w t : ℝ) : ℝ := ev (pmap rder (pmap rder P.Q)) w (P.z t) / 2 ^ P.k * (P.q0 / P.th) * (P.q0 / P.th)
/-- The ends. -/
def lo (P : UP) : ℝ := (P.tm - 2 * P.th) / P.q0
def hi (P : UP) : ℝ := (P.tm + 2 * P.th) / P.q0
end

open Ex in
/-- `th·2^k·q₀·q₁·R·R'·N` (`2^(4k)` if `un`), but for the scales of `R` and `R'`. -/
def num (un : Bool) (I : AI) (P : UP) : Ex :=
  let r := poly P.Q
  let d := poly (pmap rder P.Q)
  let e := poly (pmap rder (pmap rder P.Q))
  let i := poly [[I.am], [I.ah]]
  let j := poly [[I.q1 - I.am], [-I.ah]]
  let t := poly [[P.tm, P.th]]
  if un then
    let r2 := mul r r
    add (mul (cst (P.q0 ^ 2)) (add (mul (cst (2 ^ (4 * P.k))) (add (mul (cst 4) (mul j (mul d d))) (mul i (add (mul (cst 3) (mul d d)) (mul r e)))))
      (mul (cst (-(4 * I.q1))) (mul (mul r2 r2) (mul d d))))) (mul (cst (I.q1 * P.th * 2 ^ (4 * P.k))) (mul t (mul r d)))
  else
    add (mul (cst (P.q0 ^ 2)) (add (mul (cst (2 ^ P.k)) (add (mul j (mul d d)) (mul i (mul r e)))) (mul (cst (-I.q1)) (mul r (mul d d)))))
      (mul (cst (I.q1 * P.th * 2 ^ P.k)) (mul t (mul r d)))

/-- The constants of a row: `λ'/λ ≤ b/4` and `λ/λ' ≤ c`. -/
structure Cst where
  b : ℕ
  c : ℕ

open Ex in
/-- The check of a piece. -/
def ok (un : Bool) (I : AI) (C : Cst) (d : ℕ) (P : UP) : Bool :=
  let l := (poly P.Q).lo
  let m := (poly (pmap rder P.Q)).lo
  let s := l * m * P.th * 2 ^ (if un then 4 * P.k else P.k)
  let n := num un I P
  let f := if un then 4 else 1
  decide (0 < P.th) && decide (0 < P.q0) && decide (0 < I.q1) && decide (0 < I.ah) && decide (2 * I.ah ≤ I.am) && decide (0 < l) && decide (0 < m) &&
  decide (0 ≤ (add (mul (cst (C.b * P.th)) (poly P.Q)) (mul (cst (-(4 * f * P.q0))) (poly (pmap rder P.Q)))).lo) &&
  decide (0 ≤ (add (mul (cst (C.c * f * P.q0)) (poly (pmap rder P.Q))) (mul (cst (-P.th)) (poly P.Q))).lo) &&
  bif decide (I.am = 2 * I.ah) && (decide (P.tm = 2 * P.th) || decide (P.tm = -(2 * P.th))) then
    let c : Int := if P.tm = 2 * P.th then -2 else 2
    decide (n.at' c (-2) = 0) && decide (2 ^ d * (n.dz.hi : Int) ≤ s * P.th * I.q1) && decide (2 ^ d * ((n.at_z c).dz.hi : Int) ≤ s * I.ah * P.q0)
  else decide (2 ^ d * (n.hi : Int) ≤ s * (max 0 (|P.tm| - 2 * P.th) * I.q1 + (I.am - 2 * I.ah) * P.q0))

/-- `R` and `R'` at `z = 2` are those of the next piece at `z = -2`. -/
def join (P P' : UP) : Bool :=
  decide (P.k = P'.k) && decide ((P.tm + 2 * P.th) * P'.q0 = (P'.tm - 2 * P'.th) * P.q0) &&
  decide (pmap (fun r => [rat 2 r]) P.Q = pmap (fun r => [rat (-2) r]) P'.Q) &&
  decide (pmap (fun r => [(P.q0 * P'.th : ℕ) * rat 2 (rder r)]) P.Q = pmap (fun r => [(P'.q0 * P.th : ℕ) * rat (-2) (rder r)]) P'.Q)

section
variable {I : AI} {P : UP} {d : ℕ} {un : Bool} {C : Cst}

theorem abs_z (h0 : 0 < P.th) (hq : 0 < P.q0) {t : ℝ} (ht : t ∈ Icc P.lo P.hi) : |P.z t| ≤ 2 := by
  have h0' : (0 : ℝ) < P.th := by exact_mod_cast h0
  have hq' : (0 : ℝ) < P.q0 := by exact_mod_cast hq
  have h1 := (div_le_iff₀ hq').1 ht.1
  have h2 := (le_div_iff₀ hq').1 ht.2
  rw [z, abs_div, abs_of_pos h0', div_le_iff₀ h0', abs_le]
  constructor <;> linarith only [h1, h2]

theorem hasDerivAt_z (P : UP) (t : ℝ) : HasDerivAt P.z (P.q0 / P.th) t := by
  have h := (((hasDerivAt_id t).const_mul (P.q0 : ℝ)).sub_const (P.tm : ℝ)).div_const (P.th : ℝ)
  exact h.congr_deriv (by simp)

theorem hasDerivAt_R (P : UP) (w t : ℝ) : HasDerivAt (P.R w) (P.R1 w t) t := by
  have h := ((hasDerivAt_ev w P.Q (P.z t)).comp t (P.hasDerivAt_z t)).div_const ((2 : ℝ) ^ P.k)
  exact h.congr_deriv (by simp only [R1]; ring)

theorem hasDerivAt_R1 (P : UP) (w t : ℝ) : HasDerivAt (P.R1 w) (P.R2 w t) t := by
  have h := (((hasDerivAt_ev w (pmap rder P.Q) (P.z t)).comp t (P.hasDerivAt_z t)).div_const ((2 : ℝ) ^ P.k)).mul_const ((P.q0 : ℝ) / P.th)
  exact h.congr_deriv (by simp only [R2]; ring)

theorem t_eq (h0 : 0 < P.th) (hq : 0 < P.q0) (t : ℝ) : t = (P.tm + P.th * P.z t) / P.q0 := by
  have h0' : (0 : ℝ) < P.th := by exact_mod_cast h0
  have hq' : (0 : ℝ) < P.q0 := by exact_mod_cast hq
  rw [z]; field_simp; ring

/-- The numerator. -/
theorem ev_num (h0 : 0 < P.th) (hq : 0 < P.q0) (h1 : 0 < I.q1) (w t : ℝ) (r0 : ev P.Q w (P.z t) ≠ 0) (d0 : ev (pmap rder P.Q) w (P.z t) ≠ 0) :
    resid un ((I.am + I.ah * w) / I.q1) t (P.R w t) (P.R1 w t) (P.R2 w t) = (num un I P).ev w (P.z t) /
      (ev P.Q w (P.z t) * ev (pmap rder P.Q) w (P.z t) * P.th * 2 ^ (if un then 4 * P.k else P.k) * (P.q0 * I.q1)) := by
  have h0' : (P.th : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have hq' : (P.q0 : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1' : (I.q1 : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have ht := t_eq h0 hq t
  have K0 : (2 : ℝ) ^ P.k ≠ 0 := by positivity
  cases un
  · simp only [resid, num, Ex.ev, ev, rv, R, R1, R2, Bool.false_eq_true, ite_false]
    push_cast
    generalize ev P.Q w (P.z t) = r at *
    generalize ev (pmap rder P.Q) w (P.z t) = d at *
    generalize ev (pmap rder (pmap rder P.Q)) w (P.z t) = e at *
    generalize P.z t = x at *
    generalize (2 : ℝ) ^ P.k = K at *
    subst ht
    field_simp; ring
  · simp only [resid, num, Ex.ev, ev, rv, R, R1, R2, ite_true, pow_mul']
    push_cast
    generalize ev P.Q w (P.z t) = r at *
    generalize ev (pmap rder P.Q) w (P.z t) = d at *
    generalize ev (pmap rder (pmap rder P.Q)) w (P.z t) = e at *
    generalize P.z t = x at *
    generalize (2 : ℝ) ^ P.k = K at *
    subst ht
    field_simp; ring

/-- What the check gives at a point. -/
structure Good (un : Bool) (C : Cst) (δ I η r r1 r2 : ℝ) : Prop where
  r0 : 0 < r
  d0 : 0 < r1
  res : |resid un I η r r1 r2| ≤ δ * (|η| + I)
  up : 4 * ((if un then 4 else 1) * r1) ≤ C.b * r
  dn : r ≤ C.c * ((if un then 4 else 1) * r1)

theorem corner (n : Ex) {c : Int} (hc : c = -2 ∨ c = 2) (h0 : n.at' c (-2) = 0) {w x : ℝ} (hw : |w| ≤ 2) (hx : |x| ≤ 2) :
    |n.ev w x| ≤ n.dz.hi * |x - c| + (n.at_z c).dz.hi * |w + 2| := by
  have c2 : |(c : ℝ)| ≤ 2 := by rcases hc with rfl | rfl <;> norm_num
  have g1 := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le (f := n.ev w) (f' := n.dz.ev w) (C := n.dz.hi)
    (fun y _ => (n.hasDerivAt_z w y).hasDerivWithinAt) (fun y hy => Ex.abs_le hw (abs_le.2 hy) _) (abs_le.1 c2) (abs_le.1 hx)
  have g2 := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le (f := (n.at_z c).ev 0) (f' := (n.at_z c).dz.ev 0)
    (C := (n.at_z c).dz.hi) (fun y _ => ((n.at_z c).hasDerivAt_z 0 y).hasDerivWithinAt) (fun y hy => Ex.abs_le (by norm_num) (abs_le.2 hy) _)
    (show (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 by constructor <;> norm_num) (abs_le.1 hw)
  have e0 : n.ev (-2) c = 0 := by have := Ex.at'_cast c (-2) n; rw [h0] at this; push_cast at this; exact this.symm
  rw [Ex.ev_at_z, Ex.ev_at_z, e0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_neg_eq_add] at g2
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at g1
  have := abs_add_le (n.ev w x - n.ev w c) (n.ev w c)
  rw [sub_add_cancel] at this
  linarith only [this, g1, g2]

private theorem posfin {n δ' s r d th K q0 q1 l m e : ℝ} (l0 : 0 < l) (m0 : 0 < m) (hl : l ≤ r) (hm : m ≤ d) (t0 : 0 < th) (K0 : 0 < K) (q00 : 0 < q0)
    (q10 : 0 < q1) (δ0 : 0 < δ') (e0 : 0 ≤ e) (hs : s = l * m * th * K) (h : δ' * |n| ≤ s * (e * (q0 * q1))) :
    |n / (r * d * th * K * (q0 * q1))| ≤ 1 / δ' * e := by
  have r0 := l0.trans_le hl
  have d0 := m0.trans_le hm
  have D0 : 0 < r * d * th * K * (q0 * q1) := by positivity
  rw [abs_div, abs_of_pos D0, div_le_iff₀ D0]
  have k1 : l * m ≤ r * d := mul_le_mul hl hm m0.le r0.le
  have k2 : l * m * (th * K * (e * (q0 * q1))) ≤ r * d * (th * K * (e * (q0 * q1))) := mul_le_mul_of_nonneg_right k1 (by positivity)
  have k3 : δ' * |n| ≤ r * d * (th * K * (e * (q0 * q1))) := by
    refine h.trans (le_trans (le_of_eq ?_) k2)
    rw [hs]; ring
  have : |n| ≤ (r * d * (th * K * (e * (q0 * q1)))) / δ' := by rw [le_div_iff₀ δ0]; linarith only [k3]
  refine this.trans (le_of_eq ?_)
  ring

/-- **A piece.** -/
private theorem good_res (h : P.ok un I C d = true) {w t : ℝ} (hw : |w| ≤ 2) (ht : t ∈ Icc P.lo P.hi) :
    |resid un ((I.am + I.ah * w) / I.q1) t (P.R w t) (P.R1 w t) (P.R2 w t)| ≤ 1 / 2 ^ d * (|t| + (I.am + I.ah * w) / I.q1) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, hN⟩ := h
  have hz := abs_z h1 h2 ht
  have t0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q0 : (0 : ℝ) < P.q0 := by exact_mod_cast h2
  have q1 : (0 : ℝ) < I.q1 := by exact_mod_cast h3
  have a0 : (0 : ℝ) < I.ah := by exact_mod_cast h4
  have a1 : (2 : ℝ) * I.ah ≤ I.am := by exact_mod_cast h5
  have l0 : (0 : ℝ) < (Ex.poly P.Q).lo := by exact_mod_cast h6
  have m0 : (0 : ℝ) < (Ex.poly (pmap rder P.Q)).lo := by exact_mod_cast h7
  have hl : ((Ex.poly P.Q).lo : ℝ) ≤ ev P.Q w (P.z t) := Ex.lo_le hw hz _
  have hm : ((Ex.poly (pmap rder P.Q)).lo : ℝ) ≤ ev (pmap rder P.Q) w (P.z t) := Ex.lo_le hw hz _
  have r0 := l0.trans_le hl
  have d0 := m0.trans_le hm
  have K0 : (0 : ℝ) < 2 ^ P.k := by positivity
  have K1 : (0 : ℝ) < 2 ^ (if un then 4 * P.k else P.k) := by positivity
  have δ0 : (0 : ℝ) < 2 ^ d := by positivity
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have i0 : (I.am - 2 * I.ah : ℝ) / I.q1 ≤ (I.am + I.ah * w) / I.q1 := by
    refine div_le_div_of_nonneg_right ?_ q1.le
    have := mul_le_mul_of_nonneg_left w1 a0.le
    linarith only [this]
  have i1 : (0 : ℝ) ≤ (I.am - 2 * I.ah) / I.q1 := div_nonneg (by linarith only [a1]) q1.le
  rw [ev_num h1 h2 h3 w t r0.ne' d0.ne']
  refine posfin l0 m0 hl hm t0 K1 q0 q1 δ0 (add_nonneg (abs_nonneg t) (i1.trans i0)) rfl ?_
  set l := (Ex.poly P.Q).lo with hl'
  set m := (Ex.poly (pmap rder P.Q)).lo with hm'
  set n := num un I P with hn
  set e := (if un then 4 * P.k else P.k) with he
  clear_value l m n e
  have S0 : (0 : ℝ) < l * m * P.th * 2 ^ e := by positivity
  have T := t_eq h1 h2 t
  cases hc : (decide (I.am = 2 * I.ah) && (decide (P.tm = 2 * P.th) || decide (P.tm = -(2 * P.th)))) with
  | true =>
    rw [hc, Bool.cond_true] at hN
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc hN
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨⟨n0, n1⟩, n2⟩ := hN
    set c : Int := if P.tm = 2 * P.th then -2 else 2 with hc'
    have e1 : (P.tm : ℝ) = -(P.th * c) := by
      have : P.tm = -(P.th * c) := by
        rw [hc']; split_ifs with hh
        · rw [hh]; ring
        · rcases c2 with c2 | c2
          · exact absurd c2 hh
          · rw [c2]; ring
      rw [this]; push_cast; ring
    have hcc : c = -2 ∨ c = 2 := by rw [hc']; split_ifs <;> simp
    have k := corner n hcc n0 hw hz
    have e2 : |t| * P.q0 = P.th * |P.z t - c| := by
      have : t * P.q0 = P.th * (P.z t - c) := by
        have : t * P.q0 = P.tm + P.th * P.z t := by nth_rw 1 [T]; field_simp
        rw [this, e1]; ring
      rw [show |t| * (P.q0 : ℝ) = |t * P.q0| by rw [abs_mul, abs_of_pos q0], this, abs_mul, abs_of_pos t0]
    have e3 : (I.am + I.ah * w : ℝ) = I.ah * |w + 2| := by
      rw [abs_of_nonneg (by linarith only [w1]), show (I.am : ℝ) = 2 * I.ah by exact_mod_cast c1]; ring
    have n1' : (2 ^ d * n.dz.hi : ℝ) ≤ l * m * P.th * 2 ^ e * P.th * I.q1 := by exact_mod_cast n1
    have n2' : (2 ^ d * (n.at_z c).dz.hi : ℝ) ≤ l * m * P.th * 2 ^ e * I.ah * P.q0 := by exact_mod_cast n2
    have g1 := mul_le_mul_of_nonneg_right n1' (abs_nonneg (P.z t - c))
    have g2 := mul_le_mul_of_nonneg_right n2' (abs_nonneg (w + 2))
    have g3 := mul_le_mul_of_nonneg_left k δ0.le
    refine g3.trans (le_trans (le_of_eq (by ring)) ((add_le_add g1 g2).trans (le_of_eq ?_)))
    rw [e3]
    calc _ = l * m * P.th * 2 ^ e * (P.th * |P.z t - c|) * I.q1 + l * m * P.th * 2 ^ e * I.ah * P.q0 * |w + 2| := by ring
      _ = _ := by rw [← e2]; field_simp
  | false =>
    rw [hc, Bool.cond_false] at hN
    rw [decide_eq_true_eq] at hN
    have hN' : (2 ^ d * n.hi : ℝ) ≤ l * m * P.th * 2 ^ e * (max 0 (|(P.tm : ℝ)| - 2 * P.th) * I.q1 + (I.am - 2 * I.ah) * P.q0) := by exact_mod_cast hN
    have k := mul_le_mul_of_nonneg_left (Ex.abs_le hw hz n) δ0.le
    refine (k.trans hN').trans (mul_le_mul_of_nonneg_left ?_ S0.le)
    have e1 : max 0 (|(P.tm : ℝ)| - 2 * P.th) ≤ |t| * P.q0 := by
      refine max_le (by positivity) ?_
      have : |t| * P.q0 = |P.tm + P.th * P.z t| := by
        have : t * P.q0 = P.tm + P.th * P.z t := by nth_rw 1 [T]; field_simp
        rw [← this, abs_mul, abs_of_pos q0]
      rw [this]
      have h1 := abs_sub_abs_le_abs_sub (P.tm : ℝ) (-(P.th * P.z t))
      rw [abs_neg, abs_mul, abs_of_pos t0, sub_neg_eq_add] at h1
      have h2 := mul_le_mul_of_nonneg_left hz t0.le
      linarith only [h1, h2]
    have e2 := mul_le_mul_of_nonneg_right e1 q1.le
    have e3 : (I.am - 2 * I.ah : ℝ) * P.q0 ≤ (I.am + I.ah * w) * P.q0 := by
      refine mul_le_mul_of_nonneg_right ?_ q0.le
      have := mul_le_mul_of_nonneg_left w1 a0.le
      linarith only [this]
    calc _ ≤ |t| * P.q0 * I.q1 + (I.am + I.ah * w) * P.q0 := add_le_add e2 e3
      _ = _ := by field_simp

private theorem good_up (h : P.ok un I C d = true) {w t : ℝ} (hw : |w| ≤ 2) (ht : t ∈ Icc P.lo P.hi) :
    4 * ((if un then 4 else 1) * P.R1 w t) ≤ C.b * P.R w t := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩, -⟩ := h
  have hz := abs_z h1 h2 ht
  have t0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q0 : (0 : ℝ) < P.q0 := by exact_mod_cast h2
  have K0 : (0 : ℝ) < 2 ^ P.k := by positivity
  have k := le_trans (by exact_mod_cast h8 : (0 : ℝ) ≤ _) (Ex.lo_le hw hz _)
  simp only [Ex.ev] at k
  push_cast at k
  rw [R, R1, ← sub_nonneg]
  have e : ∀ f r d K : ℝ, K ≠ 0 → (C.b : ℝ) * (r / K) - 4 * (f * (d / K * (P.q0 / P.th))) = (C.b * P.th * r + -(4 * f * P.q0) * d) / (P.th * K) := by
    intro f r d K hK
    field_simp; ring
  rw [e _ _ _ _ K0.ne']
  refine div_nonneg ?_ (by positivity)
  cases un <;> simpa using k

private theorem good_dn (h : P.ok un I C d = true) {w t : ℝ} (hw : |w| ≤ 2) (ht : t ∈ Icc P.lo P.hi) :
    P.R w t ≤ C.c * ((if un then 4 else 1) * P.R1 w t) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩, -⟩ := h
  have hz := abs_z h1 h2 ht
  have t0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q0 : (0 : ℝ) < P.q0 := by exact_mod_cast h2
  have K0 : (0 : ℝ) < 2 ^ P.k := by positivity
  have k := le_trans (by exact_mod_cast h9 : (0 : ℝ) ≤ _) (Ex.lo_le hw hz _)
  simp only [Ex.ev] at k
  push_cast at k
  rw [R, R1, ← sub_nonneg]
  have e : ∀ f r d K : ℝ, K ≠ 0 → (C.c : ℝ) * (f * (d / K * (P.q0 / P.th))) - r / K = (C.c * f * P.q0 * d + -P.th * r) / (P.th * K) := by
    intro f r d K hK
    field_simp; ring
  rw [e _ _ _ _ K0.ne']
  refine div_nonneg ?_ (by positivity)
  cases un <;> simpa using k

theorem good (h : P.ok un I C d = true) {w t : ℝ} (hw : |w| ≤ 2) (ht : t ∈ Icc P.lo P.hi) :
    Good un C (1 / 2 ^ d) ((I.am + I.ah * w) / I.q1) t (P.R w t) (P.R1 w t) (P.R2 w t) := by
  have k1 := good_res h hw ht
  have k2 := good_up h hw ht
  have k3 := good_dn h hw ht
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩, -⟩ := h
  have hz := abs_z h1 h2 ht
  have t0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q0 : (0 : ℝ) < P.q0 := by exact_mod_cast h2
  have K0 : (0 : ℝ) < 2 ^ P.k := by positivity
  have r0 : (0 : ℝ) < ev P.Q w (P.z t) := lt_of_lt_of_le (by exact_mod_cast h6) (Ex.lo_le hw hz (.poly P.Q))
  have d0 : (0 : ℝ) < ev (pmap rder P.Q) w (P.z t) := lt_of_lt_of_le (by exact_mod_cast h7) (Ex.lo_le hw hz (.poly (pmap rder P.Q)))
  exact ⟨div_pos r0 K0, mul_pos (div_pos d0 K0) (div_pos q0 t0), k1, k2, k3⟩

end
end UP

end Mathri.Special.GammaIncInv
