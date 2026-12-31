/-
**The step's check** (`step_ok`): from an evaluation `Ev` at a point and the computed windows, the root is within `19/10/2^26` of the computed step in `log(x/(1-x))`.
-/
module

public import Mathri.Special.BetaincInv.F32.StepSz
public import Mathri.Special.BetaincInv.F32.StepWn
import Mathri.Special.F64.CallD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange St
open Mathri.Erf (dq)

/-- What the error is in an interval `D`, `w` the error of the first order step. -/
noncomputable def epsF (Q K Qb D w : ℝ) : ℝ :=
  (1 / 3400 * ((1 / 2 ^ 12 + 1 / 2 ^ 26) * D + (w + 1 / 2 ^ 25 * (9 / 8 * D + 2 * w))) +
    11 / 10 * (1 / 2 ^ 36 * D + (9200 / 2 ^ 40 * D + (w + 1 / 2 ^ 25 * (9 / 8 * D + 2 * w))) * Qb) + K * D) / (1 - Q)

theorem epsF_le {Q K Qb D w : ℝ} (D0 : 0 ≤ D) (w0 : 0 ≤ w) (Q1 : Q ≤ 1 / 20) (K1 : K ≤ 1 / 2 ^ 23) (Qb1 : Qb ≤ 21 / 20) :
    epsF Q K Qb D w ≤ 1 / 2 ^ 20 * D + 3 / 2 * w := by
  unfold epsF
  rw [div_le_iff₀ (by linarith only [Q1])]
  have a := mul_le_mul_of_nonneg_left Qb1 (by positivity : 0 ≤ 9200 / 2 ^ 40 * D + (w + 1 / 2 ^ 25 * (9 / 8 * D + 2 * w)))
  have b := mul_le_mul_of_nonneg_right K1 D0
  have c := mul_le_mul_of_nonneg_left Q1 (by positivity : 0 ≤ 1 / 2 ^ 20 * D + 3 / 2 * w)
  generalize (9200 / 2 ^ 40 * D + (w + 1 / 2 ^ 25 * (9 / 8 * D + 2 * w))) * Qb = A at *
  norm_num at a b c ⊢; linarith only [a, b, c, D0, w0]

section
variable {f g n m s : ℝ → ℝ} {U G H M Sg : Binary64} {u v : ℝ} {S0 γ η μ : ℚ} {Q K Qb : ℝ}

/-- **A window.** -/
theorem win_ok (Fl : ∀ D, Flow f g n m s D) (hu : u = (v - f 0) / g 0) (I : StepIn U G H M Sg u (g 0) (n 0 - g 0) (m 0) (s 0))
    (W : Win' S0 γ η μ Q K) (S1 : S0 ≤ 1)
    (o1 : (resE.ok S0 (env S0 (111 / 100) γ η μ 1 1) && (resE.bd S0 (env S0 (111 / 100) γ η μ 1 1)).le 1 3 (9200 / 2 ^ 40)) = true)
    (o2 : (dlE.ok S0 (env S0 (111 / 100) γ η μ 1 (1 / 2000)) && (dlE.bd S0 (env S0 (111 / 100) γ η μ 1 (1 / 2000))).le 1 3 (1 / 2 ^ 36)) = true)
    (hQb : 1 + (η + (η ^ 2 + γ * η + μ) / 2) + (η + (η ^ 2 + γ * η + μ) / 2) ^ 2 ≤ Qb) (Qb1 : Qb ≤ 21 / 20) (K1 : K ≤ 1 / 2 ^ 23) (Q1 : Q ≤ 1 / 20)
    (hs : Sized U G H M) {d F dl : Binary64} (ed : d = d1F U G H M) (eF : F = resF U G H M Sg d) (el : dl = dlF F G H M d) {D N : ℝ}
    (N0 : 1 / 2 ^ 148 ≤ N) (hw : wE (g 0) ≤ 1 / 32 * N) (hN : |val dl| + 1 / 2 ^ 10 * |val dl| + N ≤ D) (hF : |val F| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 50) * D)
    (d1 : D ≤ S0) (d2 : g 0 * D ≤ γ) (d3 : |n 0 - g 0| * D ≤ η) (d4 : m 0 * D ^ 2 ≤ μ) :
    ∃ t, |t| ≤ D ∧ |t - val dl| ≤ epsF Q K Qb D (wE (g 0)) ∧ f t = v := by
  have g0 : 0 < g 0 := lt_of_lt_of_le (by positivity) I.g0
  have w0 : 0 ≤ wE (g 0) := le_min (by norm_num) (by positivity)
  have l0 := abs_nonneg (val dl)
  have D0 : 0 < D := by
    have : (0 : ℝ) < 1 / 2 ^ 148 := by positivity
    linarith only [this, N0, hN, l0]
  have DN : 1 / 2 ^ 148 ≤ D := by linarith only [N0, hN, l0]
  have Sc : Scale D S0 := ⟨le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) DN, d1, S1⟩
  obtain ⟨f1, f2, f3, bU, bd, -, e3⟩ := crude (size I hs).2.2.2
  obtain ⟨z1, z2, z3, z4⟩ := size I hs
  rw [← ed] at f1 f2 f3 bU bd e3
  rw [← eF] at f2 f3 e3
  rw [← el] at f3 e3
  set S' := max |val U| (1 / 2 ^ 150) with hS'
  have s1 : S' ≤ |val U| + 1 / 2 ^ 150 := max_le (by linarith only [show (0 : ℝ) < 1 / 2 ^ 150 by positivity]) (by linarith only [abs_nonneg (val U)])
  have s2 : (1 : ℝ) / 2 ^ 150 = 1 / 4 * (1 / 2 ^ 148) := by norm_num
  have a0 := abs_nonneg (val U)
  have ad := abs_nonneg (val d)
  have h1 := abs_nonneg (n 0 - g 0)
  have q := q_near (γ := 13 / 50) (η := 13 / 100) (μ := 1 / 250) z4.sc z2 (by rw [abs_of_pos g0]; exact z1) (by rw [abs_of_nonneg I.m0]; exact z3) bd _ rfl
  set w := (n 0 - g 0) * val d + r3 (g 0) (n 0 - g 0) (m 0) * val d ^ 2 / 2 with hw'
  clear_value S'
  have q' : |val F * (1 - w + w ^ 2)| ≤ 61 / 50 * ((1 / 2 ^ 12 + 1 / 2 ^ 50) * D) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (q.trans (by norm_num)) hF (abs_nonneg _) (by norm_num)
  have dD : |val d| ≤ D := by
    have t := abs_add_le (val dl) (val F * (1 - w + w ^ 2))
    have t2 := abs_sub_abs_le_abs_sub (val d) (val dl + val F * (1 - w + w ^ 2))
    rw [show val d - (val dl + val F * (1 - w + w ^ 2)) = -(val dl - (val d - val F * (1 - w + w ^ 2))) by ring, abs_neg] at t2
    have dn : 0 < (1 : ℝ) / 2 ^ 148 := by positivity
    generalize (1 : ℝ) / 2 ^ 148 = z at *
    generalize |val F * (1 - w + w ^ 2)| = p at *
    norm_num at q' e3 bU s1 s2 ⊢; linarith only [t, t2, q', e3, bU, s1, s2, hN, N0, DN, D0, l0, dn, a0]
  have uD : |val U| ≤ 111 / 100 * D := by
    generalize (1 : ℝ) / 2 ^ 148 = z at *
    norm_num at bU s1 s2 ⊢; linarith only [bU, s1, s2, dD, DN, D0]
  clear q q' e3 bU bd s1 s2 z1 z2 z3 z4 f3
  have A := I.scale Sc (υ := 111 / 100) (by push_cast; exact uD) d2 d3 d4
  have FD : |val F| ≤ 1 / 2000 * D := by norm_num at hF ⊢; linarith only [hF, D0]
  have eR := (ScB.box1 (res_near (d := d) A (ScB.self1 f1 (by push_cast; linarith only [dD])) o1)).2.2
  have eL := (ScB.box1 (dl_near (d := d) (F := F) A (ScB.self1 f1 (by push_cast; linarith only [dD])) (ScB.self1 f2 (by push_cast; exact FD)) o2 hw')).2.2
  rw [← eF] at eR
  rw [← el] at eL
  push_cast at eR eL
  have q := q_near (γ := γ) (η := η) (μ := μ) Sc d3 (by rw [abs_of_pos g0]; exact d2) (by rw [abs_of_nonneg I.m0]; exact d4) (ω := 1) (by rw [one_mul]; exact dD) _ hw'
  have q : |1 - w + w ^ 2| ≤ Qb := by
    refine q.trans (le_trans (le_of_eq ?_) hQb); ring
  have IU := I.U
  change _ ≤ wE (g 0) + _ at IU
  have δ : |val U - u| ≤ wE (g 0) + 1 / 2 ^ 25 * (9 / 8 * D + 2 * wE (g 0)) := by
    have t := abs_sub_abs_le_abs_sub u (val U)
    rw [abs_sub_comm] at t
    norm_num at IU ⊢; linarith only [IU, t, uD, D0, w0]
  have eps := epsF_le D0.le w0 Q1 K1 Qb1
  set T := tay (n 0 - g 0) (r3 (g 0) (n 0 - g 0) (m 0)) (r4 (g 0) (n 0 - g 0) (m 0) (s 0)) (r5 (g 0) (n 0 - g 0) (m 0) (s 0)) (val d) with hT
  set δ' := wE (g 0) + 1 / 2 ^ 25 * (9 / 8 * D + 2 * wE (g 0)) with hδ
  have δ0 : 0 ≤ δ' := by positivity
  have Fu : |val F - (T - u)| ≤ 9200 / 2 ^ 40 * D + δ' := by
    rw [show val F - (T - u) = (val F - (T - val U)) + (u - val U) by ring]
    refine (abs_add_le _ _).trans (add_le_add eR ?_); rw [abs_sub_comm]; exact δ
  refine step (φ := (1 / 2 ^ 12 + 1 / 2 ^ 26) * D + δ') (τ := 1 / 2 ^ 36 * D + (9200 / 2 ^ 40 * D + δ') * Qb) (e := val d) (d := val dl) W (Fl D) D0 d1 d2 d3 d4
    hu rfl rfl rfl dD ?_ hw' rfl ?_ ?_ (le_refl _) ?_
  · rw [← hT]
    have t := abs_sub_abs_le_abs_sub (T - u) (val F)
    rw [abs_sub_comm (T - u)] at t
    norm_num at hF Fu ⊢; linarith only [t, hF, Fu, D0]
  · rw [← hT, show val dl - (val d - (T - u) * (1 - w + w ^ 2)) = (val dl - (val d - val F * (1 - w + w ^ 2))) - (val F - (T - u)) * (1 - w + w ^ 2) by ring]
    refine (abs_sub _ _).trans (add_le_add eL ?_)
    rw [abs_mul]; exact mul_le_mul Fu q (abs_nonneg _) ((abs_nonneg _).trans Fu)
  · rw [show val dl - val d = (val dl - (val d - val F * (1 - w + w ^ 2))) - val F * (1 - w + w ^ 2) by ring]
    refine (abs_sub _ _).trans ((add_le_add eL ((abs_mul _ _).le.trans (mul_le_mul hF (q.trans Qb1) (abs_nonneg _) (by positivity)))).trans ?_)
    norm_num; linarith only [D0]
  · have : (0 : ℝ) < 1 / 2 ^ 148 := by positivity
    generalize (1 : ℝ) / 2 ^ 148 = z at *
    norm_num at eps ⊢; linarith only [eps, hN, hw, N0, l0, this]
end

/-- **The run-time check.** -/
def StepChk (U G H M Sg : Binary64) : Prop :=
  let d := d1F U G H M
  let F := resF U G H M Sg d
  let DD := ddF (dlF F G H M d) G
  Sized U G H M ∧ (Wn a1 a1 a3 a4 DD G H M ∨ Wn b1 b2 b3 b4 DD G H M) ∧ ab F ≤ f64w e12 * DD

section
variable {f g n m s : ℝ → ℝ} {U G H M Sg : Binary64} {u v : ℝ}

/-- **The step.** -/
theorem step_ok (Fl : ∀ D, Flow f g n m s D) (hu : u = (v - f 0) / g 0) (I : StepIn U G H M Sg u (g 0) (n 0 - g 0) (m 0) (s 0)) (hc : StepChk U G H M Sg) :
    let d := d1F U G H M
    let dl := dlF (resF U G H M Sg d) G H M d
    Fin64 dl ∧ |val dl| ≤ 3 / 64 ∧ ∃ t, |t| ≤ 3 / 64 ∧ |t - val dl| ≤ 19 / 10 / 2 ^ 26 ∧ f t = v := by
  intro d dl
  obtain ⟨hs, hw, hF⟩ := hc
  obtain ⟨f1, f2, f3, -, -, l1, -⟩ := crude (size I hs).2.2.2
  obtain ⟨fD, D2, N, N0, wN, hN⟩ := dd_ok f3 l1 I.fG I.G I.g0 I.g1
  change ab (resF U G H M Sg d) ≤ f64w e12 * ddF dl G at hF
  change Wn a1 a1 a3 a4 (ddF dl G) G H M ∨ Wn b1 b2 b3 b4 (ddF dl G) G H M at hw
  change Fin64 (ddF dl G) at fD
  change val (ddF dl G) ≤ 2 at D2
  change |val dl| + 1 / 2 ^ 10 * |val dl| + N ≤ val (ddF dl G) at hN
  generalize ddF dl G = DD at *
  have l0 := abs_nonneg (val dl)
  have Dl : 1 / 2 ^ 148 ≤ val DD := by linarith only [N0, hN, l0]
  have D0 : 0 < val DD := lt_of_lt_of_le (by positivity) Dl
  have g0 : 0 < g 0 := lt_of_lt_of_le (by positivity) I.g0
  have w0 : 0 ≤ wE (g 0) := le_min (by norm_num) (by positivity)
  have w1 := wE_le (g 0)
  have ld : |val dl| ≤ val DD := by
    have : (0 : ℝ) < 1 / 2 ^ 148 := by positivity
    linarith only [this, N0, hN, l0]
  -- the residual
  have hF : |val (resF U G H M Sg d)| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 50) * val DD := by
    obtain ⟨fe, ve⟩ := of_decodes (w := e12) (q := 1 / 2 ^ 12) (by decide +kernel)
    push_cast at ve
    change val (f64w e12) = _ at ve
    have fm := mul_fin fe fD (by
      rw [ve, abs_of_pos (by positivity)]
      refine le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num : (0 : ℤ) ≤ 1023)); norm_num; linarith only [D2])
    have l := (ExecFloat.Binary.le_iff_toReal_le (abs_fin f2) fm).1 hF
    change val (ExecFloat.Binary.abs (resF U G H M Sg d)) ≤ val (f64w e12 * DD) at l
    rw [val_abs f2] at l
    have r := rn64 (val (f64w e12) * val DD)
    rw [← mul_val fm, ve, abs_of_pos (by positivity : 0 < 1 / 2 ^ 12 * val DD)] at r
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 148) := by
      rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have r := (abs_le.1 r).2
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    generalize (1 : ℝ) / 2 ^ 148 = z' at *
    norm_num at r t ⊢; linarith only [l, r, t, Dl, D0]
  refine ⟨f3, ?_⟩
  rcases hw with h | h
  · obtain ⟨c1, c2, c3, c4⟩ := wn_ok I fD D0 D2 (q1 := dq a1) (q2 := dq a1) (q3 := dq a3) (q4 := dq a4) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) h
    have k1 : dq a1 ≤ 9 / 256 ∧ |dq a1| + 1 / 2 ^ 22 ≤ 9 / 256 ∧ |dq a3| + 1 / 2 ^ 21 ≤ 9 / 224 ∧ |dq a4| + 1 / 2 ^ 40 ≤ 81 / 64000 := by decide +kernel
    have k2 : (dq a1 : ℝ) ≤ 9 / 256 := by have := (Rat.cast_le (K := ℝ)).2 k1.1; push_cast at this; exact this
    have k3 : |(dq a1 : ℝ)| + 1 / 2 ^ 22 ≤ 9 / 256 := by have := (Rat.cast_le (K := ℝ)).2 k1.2.1; push_cast at this; exact this
    have k4 : |(dq a3 : ℝ)| + 1 / 2 ^ 21 ≤ 9 / 224 := by have := (Rat.cast_le (K := ℝ)).2 k1.2.2.1; push_cast at this; exact this
    have k5 : |(dq a4 : ℝ)| + 1 / 2 ^ 40 ≤ 81 / 64000 := by have := (Rat.cast_le (K := ℝ)).2 k1.2.2.2; push_cast at this; exact this
    have DS := c1.trans k2
    obtain ⟨t, t1, t2, t3⟩ := win_ok (S0 := 9 / 256) (γ := 9 / 256) (η := 9 / 224) (μ := 81 / 64000) (Q := 1 / 20) (K := 1 / 2 ^ 24) (Qb := 1045 / 1000) Fl hu I
      (by push_cast; exact win1) (by norm_num) (by decide +kernel) (by decide +kernel) (by push_cast; norm_num) (by norm_num) (by norm_num) (by norm_num) hs
      rfl rfl rfl N0 wN hN hF (by push_cast; exact DS) (by push_cast; exact c2.trans k3) (by push_cast; exact c3.trans k4) (by push_cast; exact c4.trans k5)
    refine ⟨ld.trans (DS.trans (by norm_num)), t, t1.trans (DS.trans (by norm_num)), t2.trans ?_, t3⟩
    unfold epsF; rw [div_le_iff₀ (by norm_num)]
    norm_num at w1 ⊢; linarith only [w1, w0, DS, D0]
  · obtain ⟨c1, c2, c3, c4⟩ := wn_ok I fD D0 D2 (q1 := dq b1) (q2 := dq b2) (q3 := dq b3) (q4 := dq b4) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) h
    have k1 : dq b1 ≤ 3 / 64 ∧ |dq b2| + 1 / 2 ^ 22 ≤ 1 / 8 ∧ |dq b3| + 1 / 2 ^ 21 ≤ 1 / 80 ∧ |dq b4| + 1 / 2 ^ 40 ≤ 1 / 1150 := by decide +kernel
    have k2 : (dq b1 : ℝ) ≤ 3 / 64 := by have := (Rat.cast_le (K := ℝ)).2 k1.1; push_cast at this; exact this
    have k3 : |(dq b2 : ℝ)| + 1 / 2 ^ 22 ≤ 1 / 8 := by have := (Rat.cast_le (K := ℝ)).2 k1.2.1; push_cast at this; exact this
    have k4 : |(dq b3 : ℝ)| + 1 / 2 ^ 21 ≤ 1 / 80 := by have := (Rat.cast_le (K := ℝ)).2 k1.2.2.1; push_cast at this; exact this
    have k5 : |(dq b4 : ℝ)| + 1 / 2 ^ 40 ≤ 1 / 1150 := by have := (Rat.cast_le (K := ℝ)).2 k1.2.2.2; push_cast at this; exact this
    have DS := c1.trans k2
    obtain ⟨t, t1, t2, t3⟩ := win_ok (S0 := 3 / 64) (γ := 1 / 8) (η := 1 / 80) (μ := 1 / 1150) (Q := 1 / 40) (K := 1 / 2 ^ 23) (Qb := 1015 / 1000) Fl hu I
      (by push_cast; exact win2) (by norm_num) (by decide +kernel) (by decide +kernel) (by push_cast; norm_num) (by norm_num) (by norm_num) (by norm_num) hs
      rfl rfl rfl N0 wN hN hF (by push_cast; exact DS) (by push_cast; exact c2.trans k3) (by push_cast; exact c3.trans k4) (by push_cast; exact c4.trans k5)
    refine ⟨ld.trans DS, t, t1.trans DS, t2.trans ?_, t3⟩
    unfold epsF; rw [div_le_iff₀ (by norm_num)]
    norm_num at w1 ⊢; linarith only [w1, w0, DS, D0]
end

end Mathri.Special.BetaincInv.F32
