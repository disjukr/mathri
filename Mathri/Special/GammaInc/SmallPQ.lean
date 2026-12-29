/-
`P` and `Q` for `0 < a ≤ 1` from a certificate `SC` (`Mathri.Special.GammaInc.SmallC`): `P = x^a·(1 + a·H)` for `x ≤ 1`, to within `2^-57·a·x^a`
(`SC.P`), and `Q = a·x^(a-1)·e^-x·C` for `x ≥ 1`, relatively within `2^-58` (`SC.Q4`, `SC.Q5`).
-/
module

public import Mathri.Special.GammaInc.SmallC
import Mathri.Special.GammaInc.Top
import Mathri.Special.GammaInc.Low
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Cheb

variable {D : SC} {t : ℝ}

/-- The change of variables of `resC`. -/
private theorem res_eq {m p q N n0 n1 k σ κ : ℝ} {y t c C C' : ℝ} (y0 : 0 < y) (s0 : 0 < y + σ) (hm : 0 < m) (hN : 0 < N) (z : ℝ) (hz : p + q * z = N / (y + σ)) (h1 : n0 + n1 * z = k * (N - σ * (p + q * z)))
    (h2 : κ * m = N ^ 2) :
    (n0 + n1 * z) * (4 * m * C + 4 * ((p + q * z) * ((p + q * z) * C')) - m * (4 * c)) + k * m * ((2 - t) * ((p + q * z) * C)) =
      4 * m * (n0 + n1 * z) * ((1 + (1 - (2 + t) / 4) / y) * C - -(κ / (y + σ) ^ 2 * C') - c) := by
  have e : N - σ * (N / (y + σ)) = N * y / (y + σ) := by field_simp; ring
  rw [h1, hz, e]
  have : κ = N ^ 2 / m := by rw [eq_div_iff hm.ne', h2]
  rw [this]; field_simp; ring

/-- The bound of the residual. -/
private theorem res_le {W m n nl R ε : ℝ} (hm : 0 < m) (nl0 : 0 < nl) (hn : nl ≤ n) (hW : |4 * m * n * R| ≤ W) (h : W ≤ 4 * m * nl * ε) : |R| ≤ ε := by
  have n0 : 0 < n := nl0.trans_le hn
  rw [abs_mul, abs_of_pos (by positivity)] at hW
  by_contra hh
  have hh := not_le.1 hh
  have R0 := abs_nonneg R
  have k1 : 4 * m * nl * ε < 4 * m * nl * |R| := mul_lt_mul_of_pos_left hh (by positivity)
  have k2 : 4 * m * nl * |R| ≤ 4 * m * n * |R| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) R0
  linarith only [k1, k2, hW, h]

theorem SC.d4 (D : SC) (t : ℝ) {y : ℝ} (y0 : 0 < y) : HasDerivAt (D.C4 t) (-(55 / 3 / (y + 3 / 2) ^ 2 * (ev (pmap rder D.c4) t ((55 / (y + 3 / 2) - 16) / 3) / 2 ^ 86))) y := by
  have s0 : y + 3 / 2 ≠ 0 := by positivity
  have d1 : HasDerivAt (fun y : ℝ => (55 / (y + 3 / 2) - 16) / 3) (-(55 / 3 / (y + 3 / 2) ^ 2)) y := by
    refine ((((((hasDerivAt_id y).add_const (3 / 2)).inv s0).const_mul 55).sub_const 16).div_const 3).congr_deriv ?_
    simp only [id]; ring
  refine (((hasDerivAt_ev t D.c4 _).comp y d1).div_const (2 ^ 86)).congr_deriv ?_
  ring

theorem SC.d5 (D : SC) (t : ℝ) {y : ℝ} (y0 : 0 < y) : HasDerivAt (D.C5 t) (-(28 / (y + 3) ^ 2 * (ev (pmap rder D.c5) t (28 / (y + 3) - 2) / 2 ^ 86))) y := by
  have s0 : y + 3 ≠ 0 := by positivity
  have d1 : HasDerivAt (fun y : ℝ => 28 / (y + 3) - 2) (-(28 / (y + 3) ^ 2)) y := by
    refine ((((((hasDerivAt_id y).add_const 3).inv s0).const_mul 28).sub_const 2)).congr_deriv ?_
    simp only [id]; ring
  refine (((hasDerivAt_ev t D.c5 _).comp y d1).div_const (2 ^ 86)).congr_deriv ?_
  ring

theorem z4 {y : ℝ} (h1 : 1 ≤ y) (h4 : y ≤ 4) : |(55 / (y + 3 / 2) - 16) / 3| ≤ 2 := by
  have s0 : 0 < y + 3 / 2 := by linarith only [h1]
  have u : 55 / (y + 3 / 2) ≤ 22 := by rw [div_le_iff₀ s0]; linarith only [h1]
  have l : 10 ≤ 55 / (y + 3 / 2) := by rw [le_div_iff₀ s0]; linarith only [h4]
  rw [abs_le]; constructor <;> linarith only [u, l]

theorem z5 {y : ℝ} (h4 : 4 ≤ y) : |28 / (y + 3) - 2| ≤ 2 := by
  have s0 : 0 < y + 3 := by linarith only [h4]
  have u : 28 / (y + 3) ≤ 4 := by rw [div_le_iff₀ s0]; linarith only [h4]
  have l : 0 ≤ 28 / (y + 3) := by positivity
  rw [abs_le]; constructor <;> linarith only [u, l]

theorem SC.r4 (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) {y : ℝ} (h1 : 1 ≤ y) (h4 : y ≤ 4) :
    |(1 + (1 - (2 + t) / 4) / y) * D.C4 t y - -(55 / 3 / (y + 3 / 2) ^ 2 * (ev (pmap rder D.c4) t ((55 / (y + 3 / 2) - 16) / 3) / 2 ^ 86)) - D.c t| ≤ 1 / 2 ^ 60 * D.c t := by
  have H := of_decide_eq_true K.h1
  have hz := z4 h1 h4
  have b := (abs_ev_le (abs_le.2 ⟨t0.le, t2⟩) hz (resC 165 16 3 62 (-9) 2 D.h D.c4)).trans (show _ ≤ (4 : ℝ) * 165 * 2 ^ 86 * 44 / 2 ^ 61 by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast H.2.1)
  have c1 := (SC.c_range K t0 t2).1
  rw [ev_resC, D.c_eq] at b
  unfold SC.C4
  generalize hzz : (55 / (y + 3 / 2) - 16) / 3 = z at *
  have z2 := (abs_le.1 hz).2
  have e := res_eq (m := 165) (p := 16) (q := 3) (N := 55) (n0 := 62) (n1 := -9) (k := 2) (σ := 3 / 2) (κ := 55 / 3) (y := y) (t := t) (c := D.c t) (C := ev D.c4 t z / 2 ^ 86)
    (C' := ev (pmap rder D.c4) t z / 2 ^ 86) (by linarith only [h1]) (by linarith only [h1]) (by norm_num) (by norm_num) z (by rw [← hzz]; ring) (by ring) (by norm_num)
  have w := res_le (W := (4 : ℝ) * 165 * 44 / 2 ^ 61) (m := 165) (n := 62 + -9 * z) (nl := 44) (ε := 1 / 2 ^ 61) (by norm_num) (by norm_num) (by linarith only [z2]) (by
    rw [← e]
    push_cast at b
    generalize ev D.c4 t z = C at *
    generalize ev (pmap rder D.c4) t z = C' at *
    rw [show ((62 : ℝ) + -9 * z) * (4 * 165 * (C / 2 ^ 86) + 4 * ((16 + 3 * z) * ((16 + 3 * z) * (C' / 2 ^ 86))) - 165 * (4 * D.c t)) + 2 * 165 * ((2 - t) * ((16 + 3 * z) * (C / 2 ^ 86))) =
      ((62 + -9 * z) * (4 * 165 * C + 4 * ((16 + 3 * z) * ((16 + 3 * z) * C')) - 165 * (2 ^ 88 * D.c t)) + 2 * 165 * ((2 - t) * ((16 + 3 * z) * C))) / 2 ^ 86 by ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86), div_le_iff₀ (by positivity)]
    exact b.trans (le_of_eq (by ring))) (le_of_eq (by ring))
  refine w.trans ?_
  have := mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
  exact le_trans (by norm_num) this

theorem SC.r5 (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) {y : ℝ} (h4 : 4 ≤ y) :
    |(1 + (1 - (2 + t) / 4) / y) * D.C5 t y - -(28 / (y + 3) ^ 2 * (ev (pmap rder D.c5) t (28 / (y + 3) - 2) / 2 ^ 86)) - D.c t| ≤ 1 / 2 ^ 61 * D.c t := by
  have H := of_decide_eq_true K.h1
  have hz := z5 h4
  have b := (abs_ev_le (abs_le.2 ⟨t0.le, t2⟩) hz (resC 28 2 1 22 (-3) 1 D.h D.c5)).trans (show _ ≤ (4 : ℝ) * 28 * 2 ^ 86 * 16 / 2 ^ 62 by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast H.2.2)
  have c1 := (SC.c_range K t0 t2).1
  rw [ev_resC, D.c_eq] at b
  unfold SC.C5
  generalize hzz : 28 / (y + 3) - 2 = z at *
  have z2 := (abs_le.1 hz).2
  have e := res_eq (m := 28) (p := 2) (q := 1) (N := 28) (n0 := 22) (n1 := -3) (k := 1) (σ := 3) (κ := 28) (y := y) (t := t) (c := D.c t) (C := ev D.c5 t z / 2 ^ 86)
    (C' := ev (pmap rder D.c5) t z / 2 ^ 86) (by linarith only [h4]) (by linarith only [h4]) (by norm_num) (by norm_num) z (by rw [← hzz]; ring) (by ring) (by norm_num)
  have w := res_le (W := (4 : ℝ) * 28 * 16 / 2 ^ 62) (m := 28) (n := 22 + -3 * z) (nl := 16) (ε := 1 / 2 ^ 62) (by norm_num) (by norm_num) (by linarith only [z2]) (by
    rw [← e]
    push_cast at b
    generalize ev D.c5 t z = C at *
    generalize ev (pmap rder D.c5) t z = C' at *
    rw [show ((22 : ℝ) + -3 * z) * (4 * 28 * (C / 2 ^ 86) + 4 * ((2 + 1 * z) * ((2 + 1 * z) * (C' / 2 ^ 86))) - 28 * (4 * D.c t)) + 1 * 28 * ((2 - t) * ((2 + 1 * z) * (C / 2 ^ 86))) =
      ((22 + -3 * z) * (4 * 28 * C + 4 * ((2 + 1 * z) * ((2 + 1 * z) * C')) - 28 * (2 ^ 88 * D.c t)) + 1 * 28 * ((2 - t) * ((2 + 1 * z) * C))) / 2 ^ 86 by ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86), div_le_iff₀ (by positivity)]
    exact b.trans (le_of_eq (by ring))) (le_of_eq (by ring))
  refine w.trans ?_
  have := mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 61)
  exact le_trans (by norm_num) this

/-- `Q` for `x ≥ 4`, up to `k`. -/
theorem SC.q5 (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) {x : ℝ} (h4 : 4 ≤ x) :
    |dens ((2 + t) / 4) x * (D.C5 t x / D.c t) - igammac ((2 + t) / 4) x| ≤ 1 / 2 ^ 61 * igammac ((2 + t) / 4) x := by
  have H := of_decide_eq_true K.h2
  refine large_top (M := 4) (by linarith only [t0]) (by linarith only [(SC.c_range K t0 t2).1]) (by linarith only [h4]) (fun y hy => D.d5 t (by linarith only [h4, mem_Ici.1 hy]))
    (fun y hy => D.r5 K t0 t2 (h4.trans hy)) (fun y hy => ?_)
  unfold SC.C5
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86), div_le_iff₀ (by positivity)]
  exact (abs_ev_le (abs_le.2 ⟨t0.le, t2⟩) (z5 (h4.trans hy)) D.c5).trans (le_trans (by exact_mod_cast H.2.2.2.2.2.2.2.1) (by norm_num : (2 : ℝ) ^ 88 ≤ 4 * 2 ^ 86))

/-- `Q` for `1 ≤ x ≤ 4`, up to `k`. -/
theorem SC.q4 (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) {x : ℝ} (h1 : 1 ≤ x) (h4 : x ≤ 4) :
    |dens ((2 + t) / 4) x * (D.C4 t x / D.c t) - igammac ((2 + t) / 4) x| ≤ (1 / 2 ^ 60 + 1 / 2 ^ 64) * igammac ((2 + t) / 4) x := by
  have H := of_decide_eq_true K.h2
  have ht : |t| ≤ 2 := abs_le.2 ⟨t0.le, t2⟩
  have a0 : 0 < (2 + t) / 4 := by linarith only [t0]
  have c1 := SC.c_range K t0 t2
  have c0 : 0 < D.c t := by linarith only [c1.1]
  have s := large_step (ε := 1 / 2 ^ 60) a0 c0 (by linarith only [h1]) h4 (fun y hy => D.d4 t (by linarith only [h1, hy.1])) (fun y hy => D.r4 K t0 t2 (h1.trans hy.1) hy.2)
  have q := D.q5 K t0 t2 (x := 4) le_rfl
  have qm : igammac ((2 + t) / 4) 4 ≤ igammac ((2 + t) / 4) x := igammac_anti a0 (by linarith only [h1]) h4
  have q0 : 0 < igammac ((2 + t) / 4) 4 := igammac_pos a0 (by norm_num)
  -- the jump
  have e4 : D.C4 t 4 = rv (pat (-2) D.c4) t / 2 ^ 86 := by unfold SC.C4; rw [show ((55 : ℝ) / (4 + 3 / 2) - 16) / 3 = ((-2 : Int) : ℝ) by norm_num, ← rv_pat]
  have e5 : D.C5 t 4 = rv (pat 2 D.c5) t / 2 ^ 86 := by unfold SC.C5; rw [show (28 : ℝ) / (4 + 3) - 2 = ((2 : Int) : ℝ) by norm_num, ← rv_pat]
  have j := (abs_rv_le ht (radd (pat (-2) D.c4) (rsc (-1) (pat 2 D.c5)))).trans (show _ ≤ (2 : ℝ) ^ 86 / 2 ^ 66 by rw [le_div_iff₀ (by positivity)]; exact_mod_cast H.1)
  rw [rv_radd, rv_rsc] at j
  have l5 : (2 ^ 85 : ℝ) ≤ rv (pat 2 D.c5) t := le_trans (by exact_mod_cast H.2.2.2.2.1) (rlow_le ht _)
  have jj : |D.C4 t 4 - D.C5 t 4| ≤ 1 / 2 ^ 65 * D.C5 t 4 := by
    rw [e4, e5, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left l5 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 65)
    refine le_trans (le_of_eq (by push_cast; ring_nf)) (j.trans (le_trans (by norm_num) this))
  have d0 := dens_pos a0 (by norm_num : (0 : ℝ) < 4)
  have q' := abs_le.1 q
  have j2 : |dens ((2 + t) / 4) 4 * (D.C4 t 4 / D.c t) - dens ((2 + t) / 4) 4 * (D.C5 t 4 / D.c t)| ≤ 1 / 2 ^ 65 * (dens ((2 + t) / 4) 4 * (D.C5 t 4 / D.c t)) := by
    rw [show ∀ d u v c : ℝ, d * (u / c) - d * (v / c) = d / c * (u - v) by intros; ring, abs_mul, abs_of_pos (div_pos d0 c0)]
    refine (mul_le_mul_of_nonneg_left jj (div_pos d0 c0).le).trans (le_of_eq (by ring))
  have f : 1 / 2 ^ 65 * (dens ((2 + t) / 4) 4 * (D.C5 t 4 / D.c t)) ≤ 1 / 2 ^ 65 * (2 * igammac ((2 + t) / 4) 4) := mul_le_mul_of_nonneg_left (by
    have : 1 / 2 ^ 61 * igammac ((2 + t) / 4) 4 ≤ 1 * igammac ((2 + t) / 4) 4 := mul_le_mul_of_nonneg_right (by norm_num) q0.le
    linarith only [q'.2, this]) (by positivity)
  have u := abs_le.1 (j2.trans f)
  have v := abs_le.1 s
  have n1 : (1 : ℝ) / 2 ^ 65 * (2 * igammac ((2 + t) / 4) 4) = 1 / 2 ^ 64 * igammac ((2 + t) / 4) 4 := by ring
  rw [n1] at u
  have m1 := mul_le_mul_of_nonneg_left qm (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 64)
  have n2 : (1 : ℝ) / 2 ^ 61 * igammac ((2 + t) / 4) 4 ≤ 1 / 2 ^ 60 * igammac ((2 + t) / 4) 4 := mul_le_mul_of_nonneg_right (by norm_num) q0.le
  rw [abs_le]; constructor <;> linarith only [u.1, u.2, v.1, v.2, m1, n2, q'.1, q'.2]

theorem dens_k {a x C c : ℝ} (a0 : 0 < a) (c0 : 0 < c) : dens a x * (C / c) = a * (x ^ (a - 1) * Real.exp (-x) * C) / (c * Real.Gamma (a + 1)) := by
  have := Real.Gamma_pos_of_pos (show 0 < a + 1 by linarith only [a0])
  rw [dens_small a0]; field_simp

theorem SC.norm (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) : |D.c t * Real.Gamma ((2 + t) / 4 + 1) - 1| ≤ 4 / 3 * (1 / 2 ^ 60) * ((2 + t) / 4) := by
  have H := of_decide_eq_true K.h2
  have ht : |t| ≤ 2 := abs_le.2 ⟨t0.le, t2⟩
  have a0 : 0 < (2 + t) / 4 := by linarith only [t0]
  have c1 := SC.c_range K t0 t2
  have c0 : 0 < D.c t := by linarith only [c1.1]
  have G0 := Real.Gamma_pos_of_pos (show 0 < (2 + t) / 4 + 1 by linarith only [a0])
  have hP := D.small K t0 t2 (x := 1) one_pos le_rfl
  have hQ := D.q4 K t0 t2 (x := 1) le_rfl (by norm_num)
  have Q0 : 0 < igammac ((2 + t) / 4) 1 := igammac_pos a0 zero_le_one
  rw [Real.one_rpow, one_mul, mul_one] at hP
  rw [dens_k a0 c0, Real.one_rpow, one_mul] at hQ
  have hC : D.C4 t 1 = rv (pat 2 D.c4) t / 2 ^ 86 := by unfold SC.C4; rw [show ((55 : ℝ) / (1 + 3 / 2) - 16) / 3 = ((2 : Int) : ℝ) by norm_num, ← rv_pat]
  have hH : D.H t 1 = (rv D.h t + 4 * rv (pat 2 D.g) t) / 2 ^ 86 := by
    unfold SC.H; rw [show (4 : ℝ) * 1 - 2 = ((2 : Int) : ℝ) by norm_num, ← rv_pat]; push_cast; ring
  have C0 : 0 ≤ D.C4 t 1 := by rw [hC]; exact div_nonneg (le_trans (by positivity) (le_trans (by exact_mod_cast H.2.2.1 : (2 ^ 85 : ℝ) ≤ _) (rlow_le ht _))) (by positivity)
  have C1 : D.C4 t 1 ≤ 5 / 4 := by rw [hC, div_le_iff₀ (by positivity)]; exact (le_abs_self _).trans ((abs_rv_le ht _).trans (le_trans (by exact_mod_cast H.2.2.2.1 : _ ≤ (5 : ℝ) * 2 ^ 84) (by norm_num)))
  have ex : Real.exp (-1) ≤ 2 / 5 := by have := Real.exp_neg_one_lt_d9; linarith only [this]
  have e := eR_near (z := 2) (by norm_num) le_rfl
  rw [show ((2 : ℝ) + 2) / 4 = 1 by norm_num, one_mul, mul_one] at e
  have s0 : (0 : ℝ) < eS 22 1 := by exact_mod_cast eS_pos 22 1
  have n := (abs_rv_le ht D.nrm).trans (show _ ≤ (2 : ℝ) ^ 86 * eS 22 1 / 2 ^ 66 by rw [le_div_iff₀ (by positivity)]; exact_mod_cast H.2.1)
  have en : rv D.nrm t = eS 22 1 * (rv D.h t + 4 * rv (pat 2 D.g) t) + (eS 22 1 - rv (eR 22 1) 2) * rv (pat 2 D.c4) t := by
    rw [SC.nrm, rv_radd, rv_rsc, rv_radd, rv_rsc, rv_rsc, show (2 : ℝ) = ((2 : Int) : ℝ) by norm_num, rv_rat]; push_cast; ring
  have n3 : |D.H t 1 + Real.exp (-1) * D.C4 t 1| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 77 := by
    have e1 : D.H t 1 + (1 - rv (eR 22 1) 2 / eS 22 1) * D.C4 t 1 = rv D.nrm t / (2 ^ 86 * eS 22 1) := by rw [en, hC, hH]; field_simp
    rw [show D.H t 1 + Real.exp (-1) * D.C4 t 1 = (D.H t 1 + (1 - rv (eR 22 1) 2 / eS 22 1) * D.C4 t 1) + (Real.exp (-1) - (1 - rv (eR 22 1) 2 / eS 22 1)) * D.C4 t 1 by ring, e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86 * eS 22 1), div_le_iff₀ (by positivity)]; exact n.trans (le_of_eq (by ring))
    · rw [abs_mul, abs_of_nonneg C0]; exact (mul_le_mul e C1 C0 (by positivity)).trans (by norm_num)
  have k := small_k a0 (mul_pos c0 G0) Q0 (by unfold igammac; ring) (by norm_num) (by positivity) hP hQ (mul_nonneg (Real.exp_pos _).le C0)
    ((mul_le_mul ex C1 C0 (by norm_num)).trans (by norm_num)) n3
  exact k.trans (mul_le_mul_of_nonneg_right (by norm_num) a0.le)

/-- **`P` for `x ≤ 1`.** -/
theorem SC.P (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) :
    |x ^ ((2 + t) / 4) * (1 + (2 + t) / 4 * D.H t x) - igamma ((2 + t) / 4) x| ≤ 1 / 2 ^ 57 * ((2 + t) / 4 * x ^ ((2 + t) / 4)) := by
  have a0 : 0 < (2 + t) / 4 := by linarith only [t0]
  have a1 : (2 + t) / 4 ≤ 1 := by linarith only [t2]
  have c1 := SC.c_range K t0 t2
  have h := D.small K t0 t2 x0 x1
  have n := D.norm K t0 t2
  have G0 := Real.Gamma_pos_of_pos (show 0 < (2 + t) / 4 + 1 by linarith only [a0])
  have P0 := igamma_pos a0 x0
  have PG : Real.Gamma ((2 + t) / 4 + 1) * igamma ((2 + t) / 4) x ≤ x ^ ((2 + t) / 4) := by
    have := P_le_pow a0 x0; rwa [le_div_iff₀ G0, mul_comm] at this
  have X0 : 0 < x ^ ((2 + t) / 4) := Real.rpow_pos_of_pos x0 _
  generalize (2 + t) / 4 = a at *
  generalize x ^ a = X at *
  generalize igamma a x = p at *
  generalize Real.Gamma (a + 1) = g at *
  generalize D.c t = c at *
  have kp : c * g * p ≤ 3 * X := by
    rw [mul_assoc]; exact mul_le_mul c1.2 PG (mul_pos G0 P0).le (by norm_num)
  have k1 : 99 / 100 ≤ c * g := by
    have := (abs_le.1 n).1
    have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 4 / 3 * (1 / 2 ^ 60))
    have n0 : (4 : ℝ) / 3 * (1 / 2 ^ 60) * 1 ≤ 1 / 100 := by norm_num
    linarith only [this, n0, ‹-(4 / 3 * (1 / 2 ^ 60) * a) ≤ c * g - 1›]
  have p3 : p ≤ 304 / 100 * X := by
    have := mul_le_mul_of_nonneg_right k1 P0.le; linarith only [this, kp, X0]
  have b : |(c * g - 1) * p| ≤ 4 / 3 * (1 / 2 ^ 60) * a * (304 / 100 * X) := by
    rw [abs_mul, abs_of_pos P0]; exact mul_le_mul n p3 P0.le (by positivity)
  have f : (1 / 2 ^ 62 + 3 / 2 ^ 78) * a * X + 4 / 3 * (1 / 2 ^ 60) * a * (304 / 100 * X) ≤ 1 / 2 ^ 57 * (a * X) := by
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 62 + 3 / 2 ^ 78 + 4 / 3 * (1 / 2 ^ 60) * (304 / 100) ≤ 1 / 2 ^ 57) (mul_pos a0 X0).le
    linarith only [this]
  have u := abs_le.1 h; have v := abs_le.1 b
  rw [abs_le]; constructor <;> linarith only [u.1, u.2, v.1, v.2, f]

private theorem q_last {a x C k Q ε : ℝ} (a1 : a ≤ 1) (Q0 : 0 < Q) (k0 : 0 < k) (n : |k - 1| ≤ 4 / 3 * (1 / 2 ^ 60) * a) (_e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 60 + 1 / 2 ^ 64)
    (h : |a * (x ^ (a - 1) * Real.exp (-x) * C) / k - Q| ≤ ε * Q) : |a * (x ^ (a - 1) * Real.exp (-x) * C) - Q| ≤ 1 / 2 ^ 58 * Q := by
  generalize a * (x ^ (a - 1) * Real.exp (-x) * C) = E at *
  have n' : |k - 1| ≤ 4 / 3 * (1 / 2 ^ 60) := n.trans (mul_le_of_le_one_right (by positivity) a1)
  have k2 : k ≤ 101 / 100 := by have := (abs_le.1 n').2; have m : (4 : ℝ) / 3 * (1 / 2 ^ 60) ≤ 1 / 100 := by norm_num
                                linarith only [this, m]
  have b : |E - k * Q| ≤ 101 / 100 * (ε * Q) := by
    rw [show E - k * Q = k * (E / k - Q) by field_simp, abs_mul, abs_of_pos k0]
    exact mul_le_mul k2 h (abs_nonneg _) (by norm_num)
  have b2 : |(k - 1) * Q| ≤ 4 / 3 * (1 / 2 ^ 60) * Q := by rw [abs_mul, abs_of_pos Q0]; exact mul_le_mul_of_nonneg_right n' Q0.le
  have f := mul_le_mul_of_nonneg_right (show 101 / 100 * ε + 4 / 3 * (1 / 2 ^ 60) ≤ 1 / 2 ^ 58 by
    have : (101 : ℝ) / 100 * (1 / 2 ^ 60 + 1 / 2 ^ 64) + 4 / 3 * (1 / 2 ^ 60) ≤ 1 / 2 ^ 58 := by norm_num
    linarith only [this, e1]) Q0.le
  have u := abs_le.1 b; have v := abs_le.1 b2
  rw [abs_le]; constructor <;> linarith only [u.1, u.2, v.1, v.2, f]

/-- **`Q` for `1 ≤ x ≤ 4`.** -/
theorem SC.Q4 (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) {x : ℝ} (h1 : 1 ≤ x) (h4 : x ≤ 4) :
    |(2 + t) / 4 * (x ^ ((2 + t) / 4 - 1) * Real.exp (-x) * D.C4 t x) - igammac ((2 + t) / 4) x| ≤ 1 / 2 ^ 58 * igammac ((2 + t) / 4) x := by
  have a0 : 0 < (2 + t) / 4 := by linarith only [t0]
  have c0 : 0 < D.c t := by linarith only [(SC.c_range K t0 t2).1]
  have h := D.q4 K t0 t2 h1 h4
  rw [dens_k a0 c0] at h
  exact q_last (by linarith only [t2]) (igammac_pos a0 (by linarith only [h1])) (mul_pos c0 (Real.Gamma_pos_of_pos (by linarith only [a0]))) (D.norm K t0 t2) (by positivity) le_rfl h

/-- **`Q` for `x ≥ 4`.** -/
theorem SC.Q5 (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) {x : ℝ} (h4 : 4 ≤ x) :
    |(2 + t) / 4 * (x ^ ((2 + t) / 4 - 1) * Real.exp (-x) * D.C5 t x) - igammac ((2 + t) / 4) x| ≤ 1 / 2 ^ 58 * igammac ((2 + t) / 4) x := by
  have a0 : 0 < (2 + t) / 4 := by linarith only [t0]
  have c0 : 0 < D.c t := by linarith only [(SC.c_range K t0 t2).1]
  have h := D.q5 K t0 t2 h4
  rw [dens_k a0 c0] at h
  exact q_last (by linarith only [t2]) (igammac_pos a0 (by linarith only [h4])) (mul_pos c0 (Real.Gamma_pos_of_pos (by linarith only [a0]))) (D.norm K t0 t2) (by positivity) (by norm_num) h

end Mathri.Special.GammaInc
