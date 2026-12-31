/-
Path T of the program: `x = R(y, a)`, `y = -(log(Q/a) + log Γ(a+1))` as it is computed (`far_ok`). The exact inverse at that `y` is within the error of
`y` of the true `x` (`gc_exp_anti`), and `x ≥ 1/2`.
-/
module

public import Mathri.Special.GammaIncInv.F32.RatCert
public import Mathri.Special.GammaIncInv.F32.LowF
public import Mathri.Special.GammaIncInv.TReal
import Mathri.Special.GammaIncInv.F32.LowRows
import Mathri.Special.GammaIncInv.F32.RatAt
import Mathri.Special.GammaIncInv.SqCert
import Mathri.Special.GammaIncInv.Exist
import Mathri.Special.GammaIncInv.TRow
import Mathri.Special.GammaIncInv.LGCert
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data Mathri.Special.GammaInc
open Mathri.Erf (dq)

/-! ## Real numbers -/

private theorem gc_igammac (a x : ℝ) : gc a x = Real.Gamma a * igammac a x := rfl

/-- `Γ(a, x) < 2/9` only from `x = 1/2` on. -/
theorem half_le_x {a x : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hx : 0 < x) (h : gc a x ≤ 238 / 1000) : 1 / 2 ≤ x := by
  by_contra hc
  have hc := not_le.1 hc
  -- `e^-t - gc a t` grows up to 1
  have mono : MonotoneOn (fun t => Real.exp (-t) - gc a t) (Set.Icc x 1) := by
    have d : ∀ t, 0 < t → HasDerivAt (fun t => Real.exp (-t) - gc a t) (Real.exp (-t) * -1 - -gd a t) t := fun t ht =>
      ((hasDerivAt_neg t).exp).sub (hasDerivAt_gc ha ht)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (d t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (d t (hx.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have t0 := hx.trans_le (interior_subset ht).1
    rw [(d t t0).deriv]
    have : 1 ≤ t ^ (a - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos t0 (interior_subset ht).2 (by linarith only [h1])
    have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-t)).le
    unfold gd; linarith only [this]
  have k := mono (Set.left_mem_Icc.2 (by linarith only [hc])) (Set.right_mem_Icc.2 (by linarith only [hc])) (by linarith only [hc])
  simp only at k
  have g := gc_nonneg ha one_pos
  have e1 : Real.exp (-(1 / 2)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith only [hc])
  have e2 : 6065 / 10000 ≤ Real.exp (-(1 / 2)) := by
    have := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have e3 : Real.exp (-1) ≤ 3679 / 10000 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith only [this]
  linarith only [k, g, e1, e2, e3, h]

/-- The inverse moves less than `y`. -/
theorem x_move {a x x' y y' : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hx : 0 < x) (hx' : 0 < x') (h : gc a x = Real.exp (-y)) (h' : gc a x' = Real.exp (-y')) :
    |x - x'| ≤ |y - y'| := by
  have key : ∀ {u v s t : ℝ}, 0 < u → u ≤ v → gc a u = Real.exp (-s) → gc a v = Real.exp (-t) → v - u ≤ t - s := fun {u v s t} hu huv hs ht => by
    have := gc_exp_anti ha h1 hu huv
    rw [hs, ht, ← Real.exp_add, Real.exp_le_exp] at this; linarith only [this]
  rcases le_total x x' with o | o
  · have k := key hx o h h'
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [o]), abs_sub_comm]; exact k.trans (le_abs_self _)
  · have k := key hx' o h' h
    rw [abs_of_nonneg (by linarith only [o])]; exact k.trans (le_abs_self _)

theorem gamma_le_one {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : Real.Gamma (a + 1) ≤ 1 := by
  have C := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by simp) (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by simp)
    (show 0 ≤ 1 - a by linarith only [h1]) ha.le (by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at C
  rw [show (1 - a) * 1 + a * 2 = a + 1 by ring] at C; linarith only [C]

theorem gamma_ge {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : -(7 / 10) ≤ Real.log (Real.Gamma (a + 1)) := by
  have d : 0 < 2 - a := by linarith only [h1]
  have C := Real.convexOn_log_Gamma.2 (show a + 1 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; positivity) (show (3 : ℝ) ∈ Set.Ioi (0 : ℝ) by simp)
    (show 0 ≤ 1 / (2 - a) by positivity) (show 0 ≤ (1 - a) / (2 - a) from div_nonneg (by linarith only [h1]) d.le) (by field_simp; ring)
  simp only [smul_eq_mul, Function.comp] at C
  rw [show 1 / (2 - a) * (a + 1) + (1 - a) / (2 - a) * 3 = 2 by field_simp; ring, Real.Gamma_two, Real.log_one,
    show Real.Gamma 3 = 2 by rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]] at C
  have k := mul_le_mul_of_nonneg_right C d.le
  rw [show (1 / (2 - a) * Real.log (Real.Gamma (a + 1)) + (1 - a) / (2 - a) * Real.log 2) * (2 - a) = Real.log (Real.Gamma (a + 1)) + (1 - a) * Real.log 2 by
    field_simp] at k
  have l2 := Real.log_two_lt_d9
  have l0 := Real.log_two_gt_d9
  have := mul_nonneg ha.le (by linarith only [l0] : 0 ≤ Real.log 2)
  linarith only [k, l2, this]

theorem phi_le {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) : phi a ≤ 2185 / 10000 := by
  have e : dq wPhi0 ≤ 2185 / 10000 ∧ dq wPhi1 ≤ -(1 / 10) ∧ dq wPhi2 ≤ 1 / 10 := by decide +kernel
  have e0 : (dq wPhi0 : ℝ) ≤ 2185 / 10000 := by have := (Rat.cast_le (K := ℝ)).2 e.1; push_cast at this; exact this
  have e1 : (dq wPhi1 : ℝ) ≤ -(1 / 10) := by have := (Rat.cast_le (K := ℝ)).2 e.2.1; push_cast at this; exact this
  have e2 : (dq wPhi2 : ℝ) ≤ 1 / 10 := by have := (Rat.cast_le (K := ℝ)).2 e.2.2; push_cast at this; exact this
  have k : (dq wPhi2 : ℝ) * a ≤ 1 / 10 := by have := mul_le_mul e2 h1 ha (by norm_num); linarith only [this]
  have k2 : ((dq wPhi2 : ℝ) * a + dq wPhi1) * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [k, e1]) ha
  unfold phi; linarith only [k2, e0]

/-! ## The program -/

section
variable {A P Q : Binary64} {a p q x : ℝ}

/-- `y` in the program. -/
noncomputable def yT (a q : ℝ) : ℝ := -Real.log (q / a) - Real.log (Real.Gamma (a + 1))

theorem y_near {K : Ker} (hK : KerOK K) (h : In A P Q a p q) (h1 : a < 1) (hq : q ≤ a) :
    Fin64 (Neg.neg (K.lg.run (Q * (cN 1 / A)) + A * lgaF A)) ∧
      |val (Neg.neg (K.lg.run (Q * (cN 1 / A)) + A * lgaF A)) - yT a q| ≤ 9 / 10 / 2 ^ 32 + 1 / 2 ^ 41 := by
  obtain ⟨em, hK⟩ := hK
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) h.q0
  have ia0 : 1 ≤ 1 / a := (one_le_div a0).2 h1.le
  have ia1 : 1 / a ≤ 2 ^ 149 := by rw [div_le_iff₀ a0]; have := h.a0; rw [div_le_iff₀ (by positivity)] at this; linarith only [this]
  have ip : 0 < 1 / a := by positivity
  have U : Nr 1 (cN 1 / A) (1 / a) := by
    have hA : Nr 0 A a := by have := Nr.exact h.fA (by rw [h.eA]; exact a0.le) 0; rwa [h.eA] at this
    have := Ab.div (cN_nr (n := 1) (by norm_num) 0) hA a0 (by
      rw [Nat.cast_one]; exact mid_of (n := 149) (by norm_num) (le_trans (by norm_num) ia0) ia1) (by norm_num)
    rwa [Nat.cast_one] at this
  have NQ : Nr 1 Q q := ⟨h.fQ, (abs_of_pos q0).le, by push_cast; exact h.hQ⟩
  have e : q * (1 / a) = q / a := by ring
  have u0 : 1 / 2 ^ 149 ≤ q / a := by
    rw [le_div_iff₀ a0]; have := h.q0; have k := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 149); linarith only [this, k]
  have u1 : q / a ≤ 1 := (div_le_one a0).2 hq
  have M := NQ.mul U (by rw [e]; exact mid_of (n := 149) (by norm_num) u0 (u1.trans (one_le_pow₀ (by norm_num)))) (by norm_num)
  rw [e] at M
  obtain ⟨fM, -, eM⟩ := M
  push_cast at eM
  set m := q / a
  set X := Q * (cN 1 / A)
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) u0
  obtain ⟨c1, c2⟩ := abs_le.1 eM
  have X0 : 0 < val X := by linarith only [c1, m0]
  obtain ⟨fL, eL⟩ := Mathri.Special.GammaInc.F32.lg_ab hK fM X0
  have lm : |Real.log (val X) - Real.log m| ≤ 1 / 2 ^ 49 := by
    set u := val X / m with hu
    have k1 : 1 - 3 / 2 ^ 52 ≤ u := by rw [hu, le_div_iff₀ m0]; linarith only [c1]
    have k2 : u ≤ 1 + 3 / 2 ^ 52 := by rw [hu, div_le_iff₀ m0]; linarith only [c2]
    have k0 : 0 < u := by linarith only [k1]
    have g1 := Real.log_le_sub_one_of_pos k0
    have g2 := Real.one_sub_inv_le_log_of_pos k0
    have g3 : u⁻¹ ≤ 1 + 1 / 2 ^ 49 := by rw [inv_le_comm₀ k0 (by positivity)]; refine le_trans ?_ k1; norm_num
    rw [← Real.log_div X0.ne' m0.ne', ← hu, abs_le]; constructor <;> linarith only [g1, g2, g3, k2]
  have l104 := Mathri.Special.GammaInc.F32.log104 (x := val X) (by
      have : (1 : ℝ) / 2 ^ 149 = 2 * (1 / 2 ^ 150) := by norm_num
      rw [this] at u0; linarith only [c1, u0, m0]) (by have : (1 : ℝ) ≤ 2 ^ 100 := one_le_pow₀ (by norm_num); norm_num; linarith only [c2, u1])
  -- `a·L(a)`
  have r := (rowF_eq h.fA).1 (by rw [h.eA]; exact h1)
  obtain ⟨fG, eG, bG⟩ := L0.lga_near h.fA h.eA r a0 (by push_cast; exact a0.le) (by push_cast; exact h1.le)
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have eg : a * lga a = Real.log (Real.Gamma (a + 1)) := by unfold lga; field_simp
  have bG' : |val (lgaF A)| ≤ 6 := by
    have := abs_sub_abs_le_abs_sub (val (lgaF A)) (lga a)
    linarith only [this, eG, bG]
  have p1 : |a * val (lgaF A)| ≤ 6 := by
    rw [abs_mul, abs_of_pos a0]; have := mul_le_mul h1.le bG' (abs_nonneg _) (by norm_num); linarith only [this]
  have p2 : |a * val (lgaF A) - a * lga a| ≤ 9 / 10 / 2 ^ 32 + 1 / 2 ^ 42 := by
    rw [← mul_sub, abs_mul, abs_of_pos a0]; have := mul_le_mul h1.le eG (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fP, eP⟩ := mul_r h.fA fG (by rw [h.eA]; linarith only [p1, big])
  rw [h.eA] at eP
  obtain ⟨a1, a2⟩ := abs_le.1 eP
  obtain ⟨a3, a4⟩ := abs_le.1 eL
  obtain ⟨a5, a6⟩ := abs_le.1 l104
  obtain ⟨a7, a8⟩ := abs_le.1 p1
  have s1 : |val (K.lg.run X) + val (A * lgaF A)| ≤ 112 := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, a5, a6, a7, a8, sm, l104, p1]
  obtain ⟨fS, eS⟩ := add_r fL fP (by linarith only [s1, big])
  refine ⟨neg_fin fS, ?_⟩
  rw [val_neg fS, yT, ← eg]
  obtain ⟨b1, b2⟩ := abs_le.1 eS
  obtain ⟨b3, b4⟩ := abs_le.1 lm
  obtain ⟨b5, b6⟩ := abs_le.1 p2
  rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, l104, p1, s1, b1, b2, b3, b4, b5, b6, sm]

/-- **Path T.** -/
theorem far_ok {K : Ker} (hK : KerOK K) (h : In A P Q a p q) (h1 : a < 1) (hq : q ≤ a * (phi a + 1 / 2 ^ 20)) (hx : 0 < x) (e : igammac a x = q) :
    Close (farF K A Q) x := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) h.q0
  have ph := phi_le a0.le h1.le
  have qa : q / a ≤ 2186 / 10000 := by rw [div_le_iff₀ a0]; have := mul_le_mul_of_nonneg_left ph a0.le; linarith only [this, hq, a0]
  have q1 : q ≤ a := by rw [div_le_iff₀ a0] at qa; linarith only [qa, a0]
  obtain ⟨fY, eY⟩ := y_near hK h h1 q1
  set Y := Neg.neg (K.lg.run (Q * (cN 1 / A)) + A * lgaF A) with hY
  have ey : gc a x = Real.exp (-yT a q) := by have := gc_eq_exp a0 (x := x) (by rw [e]; exact q0); rwa [e] at this
  have qp : 0 < q / a := by positivity
  have G0 := Real.Gamma_pos_of_pos (show 0 < a + 1 by linarith only [a0])
  have ey' : Real.exp (-yT a q) = q / a * Real.Gamma (a + 1) := by
    rw [yT, show -(-Real.log (q / a) - Real.log (Real.Gamma (a + 1))) = Real.log (q / a) + Real.log (Real.Gamma (a + 1)) by ring, Real.exp_add,
      Real.exp_log qp, Real.exp_log G0]
  have eb : Real.exp (-yT a q) ≤ 2186 / 10000 := by
    rw [ey']; have := mul_le_mul qa (gamma_le_one a0 h1.le) G0.le (by norm_num); linarith only [this]
  have xh := half_le_x a0 h1.le hx (by rw [ey]; linarith only [eb])
  have y0 : 1515 / 1000 ≤ yT a q := by
    have : Real.exp (-yT a q) ≤ Real.exp (-(1515 / 1000)) := eb.trans (by
      have l : Real.exp (1515 / 1000) ≤ 10000 / 2186 := by
        have h2 : Real.exp (1515 / 1000) = Real.exp 1 * Real.exp (515 / 1000) := by rw [← Real.exp_add]; norm_num
        have h3 := Real.exp_one_lt_d9
        have h4 : Real.exp (515 / 1000) ≤ 16737 / 10000 := (Real.exp_bound' (x := 515 / 1000) (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans (by
          norm_num [Finset.sum_range_succ, Nat.factorial])
        rw [h2]; have := mul_le_mul h3.le h4 (Real.exp_pos _).le (by norm_num); refine this.trans (by norm_num)
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; refine l.trans (by norm_num))
    linarith only [Real.exp_le_exp.1 this]
  have y1 : yT a q ≤ 1045 / 10 := by
    have g1 : Real.log (1 / 2 ^ 149) ≤ Real.log (q / a) := Real.log_le_log (by positivity) (by
      rw [le_div_iff₀ a0]; have := h.q0; have k := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 149); linarith only [this, k])
    rw [one_div, Real.log_inv, Real.log_pow] at g1; push_cast at g1
    have l2 := Real.log_two_lt_d9
    have g2 := gamma_ge a0 h1.le
    unfold yT; linarith only [g1, g2, l2]
  obtain ⟨b1, b2⟩ := abs_le.1 eY
  have xx : ∀ t : ℝ, 1505 / 1000 ≤ t → ∃ x', 0 < x' ∧ gc a x' = Real.exp (-t) := fun t t0 => by
    have Gp := Real.Gamma_pos_of_pos a0
    have g1 : 2 / 5 ≤ Real.Gamma (a + 1) := by
      rw [← Real.log_le_log_iff (by norm_num) G0]
      refine le_trans ?_ (gamma_ge a0 h1.le)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 5 by norm_num)
      have l2 := Real.log_two_gt_d9
      have : Real.log (2 / 5) = -Real.log 2 + Real.log (4 / 5) := by rw [← Real.log_inv, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have k := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 5 by norm_num)
      linarith only [this, k, l2]
    have g2 : Real.Gamma (a + 1) ≤ Real.Gamma a := by
      rw [Real.Gamma_add_one a0.ne']; have := mul_le_mul_of_nonneg_right h1.le Gp.le; linarith only [this]
    have e1 : Real.exp (-t) < 2 / 5 := by
      have := Real.add_one_le_exp t
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith only [this, t0]
    have p1 : Real.exp (-t) / Real.Gamma a < 1 := by rw [div_lt_one Gp]; linarith only [e1, g1, g2]
    have p0 : 0 < Real.exp (-t) / Real.Gamma a := div_pos (Real.exp_pos _) Gp
    obtain ⟨x', h0, hx'⟩ := exists_igamma a0 (p := 1 - Real.exp (-t) / Real.Gamma a) (by linarith only [p1]) (by linarith only [p0])
    refine ⟨x', h0, ?_⟩
    rw [gc_igammac, igammac, hx']; field_simp; ring
  -- the end of both rows
  have fin : ∀ {F : RatP} {r : BitVec 32} {t : ℝ}, 1505 / 1000 ≤ t → |t - yT a q| ≤ 91 / 100 / 2 ^ 32 → (∀ x', 0 < x' → gc a x' = Real.exp (-t) → TGood F a x' t) →
      (0 < F.den (F.argx t) (F.argv a) ∧ Fin64 (ratF Y A r) ∧ |val (ratF Y A r) - F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a)| ≤
        ((90 : ℕ) * 40000 + 1) / 2 ^ 52 * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a)) ∧
        1 / 2 ^ 25 ≤ F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a) ∧ F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a) ≤ 2 ^ 25) →
      Close (ratF Y A r) x := fun {F r t} t0 ht T H => by
    obtain ⟨-, fR, eR, l, -⟩ := H
    obtain ⟨x', x'0, hx'⟩ := xx t t0
    have G := (T x' x'0 hx').2.2
    have m := x_move a0 h1.le hx x'0 ey hx'
    rw [abs_sub_comm (yT a q)] at m
    set g := F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a)
    have g0 : 0 < g := lt_of_lt_of_le (by positivity) l
    refine ⟨fR, ?_⟩
    push_cast at eR
    obtain ⟨g1, g2⟩ := abs_le.1 G
    obtain ⟨m1, m2⟩ := abs_le.1 (m.trans ht)
    obtain ⟨r1, r2⟩ := abs_le.1 eR
    have e0 : (0 : ℝ) < 1 / 2 ^ 152 := by positivity
    rw [abs_le]; constructor <;> linarith only [g1, g2, m1, m2, r1, r2, e0, xh, g0]
  have hA : |val A - a| ≤ 1 / 2 ^ 52 * |a| := by rw [h.eA]; simp
  obtain ⟨fw, vw⟩ : Fin64 (c64 wCut) ∧ val (c64 wCut) = 61 / 8 := by
    obtain ⟨f, v⟩ := of_decodes (w := wCut) (q := 61 / 8) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  rw [farF]
  change Close (ratF Y A (if c64 wCut < Y then 640#32 else 576#32)) x
  by_cases hc : c64 wCut < Y
  · rw [ite_eq_left hc]
    rw [lt_iff fw fY, vw] at hc
    -- the scaled argument is within `[-1, 1]` from a little above the cut on
    set t := max (val Y) (61 / 8 + 1 / 2 ^ 47) with ht
    have t1 : val Y ≤ t := le_max_left _ _
    have t2 : 61 / 8 + 1 / 2 ^ 47 ≤ t := le_max_right _ _
    have t3 : t ≤ val Y + 1 / 2 ^ 47 := max_le (by linarith only []) (by linarith only [hc])
    have t4 : t ≤ 105 := by linarith only [t3, b2, y1]
    refine fin (t := t) (by linarith only [t2]) (by rw [abs_le]; constructor <;> linarith only [b1, b2, t1, t3])
      (fun x' h0 hx' => (t_row a0 h1.le h0 hx' (by linarith only [t2]) t4).2 (by linarith only [t2]))
      (rat_at row10 rb10 sq10 (B := 3) (Bv := 2) (e := 1) (lo := 61 / 8 + 1 / 2 ^ 47) (hi := 105) (lo' := 0) (hi' := 1) (by decide +kernel) (by decide +kernel)
        (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) fY h.fA ?_ hA (by push_cast; exact t2) (by push_cast; exact t4)
        (by push_cast; exact a0.le) (by push_cast; exact h1.le))
    have k : |val Y - t| ≤ 1 / 2 ^ 47 := by rw [abs_le]; constructor <;> linarith only [t1, t3]
    refine (mul_le_mul_of_nonneg_right k (abs_nonneg _)).trans ?_
    simp only [RatDataT.F10]; push_cast; norm_num
  · rw [ite_eq_right hc]
    rw [lt_iff fw fY, vw] at hc
    have hc := not_lt.1 hc
    have t0 : 385 / 256 ≤ val Y := by linarith only [b1, y0]
    exact fin (t := val Y) (by linarith only [b1, y0]) (by rw [abs_le]; constructor <;> linarith only [b1, b2])
      (fun x' h0 hx' => (t_row a0 h1.le h0 hx' t0 (by linarith only [hc])).1 hc)
      (rat_at row9 rb9 sq9 (B := 3) (Bv := 2) (e := 1) (lo := 385 / 256) (hi := 61 / 8) (lo' := 0) (hi' := 1) (by decide +kernel) (by decide +kernel)
        (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) fY h.fA (by rw [sub_self, abs_zero, zero_mul]; positivity) hA
        (by push_cast; exact t0) (by push_cast; exact hc) (by push_cast; exact a0.le) (by push_cast; exact h1.le))

end

end Mathri.Special.GammaIncInv.F32
