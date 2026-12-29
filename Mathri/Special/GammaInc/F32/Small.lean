/-
`Q` for `a < 1` and `x ≤ 4` (`smallF_ok`): `Q = -(t + g + t·g)`, `t = x^a/Γ(a+1) - 1`. An error `τ` of `t` counts `τ·(1 + g)`,
`0 ≤ 1 + g ≤ 1`, and an error `γ` of `g` counts `γ·x^a/Γ(a+1)`; all are compared with `Q ≥ 0.0036·4^a·a`.
-/
module

public import Mathri.Special.GammaInc.F32.Kern
public import Mathri.Special.GammaInc.F32.SmallG
public import Mathri.Special.GammaInc.F32.LCert
public import Mathri.Special.GammaInc.Words
import Mathri.Special.GammaInc.Low
import Mathri.Real.GammaBounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq)

private theorem wL_ok : wsOK 1 wL = true ∧ pabs (wL.map dq) 1 ≤ 5 := by decide +kernel

/-- The exponent `y = a·(log x - L(a))`. -/
private theorem y_near {K : Ker} (hK : KerOK K) {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a0 : 1 / 2 ^ 150 ≤ val A) (a1 : val A ≤ 1)
    (x0 : 1 / 2 ^ 150 ≤ val X) (x4 : val X ≤ 4) :
    Fin64 (A * (K.lg.run X - estF (sqs A 4) (cs64 wL))) ∧
      |val (A * (K.lg.run X - estF (sqs A 4) (cs64 wL))) - (val A * Real.log (val X) - Real.log (Real.Gamma (1 + val A)))| ≤
        val A * (1 / 2 ^ 36 + 1 / 2 ^ 40) ∧
      |val A * Real.log (val X) - Real.log (Real.Gamma (1 + val A))| ≤ val A * 111 := by
  have ap : 0 < val A := lt_of_lt_of_le (by positivity) a0
  have xp : 0 < val X := lt_of_lt_of_le (by positivity) x0
  obtain ⟨w1, w2⟩ := wL_ok
  have hA : Ab 0 A (val A) ((1 : ℚ) : ℝ) := Ab.exact fA (by rw [abs_of_pos ap]; push_cast; exact a1) 0
  have hP := est_words (l := 4) w1 (by decide) (by decide) hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  rw [show estC 4 0 0 = 19 by decide] at hP
  have w2' : ((pabs (wL.map dq) 1 : ℚ) : ℝ) ≤ 5 := by exact_mod_cast w2
  have hP2 := hP.mono (m := 19) le_rfl w2'
  have l1 := log104 x0 (x4.trans (by norm_num))
  obtain ⟨fL, hL⟩ := lg_ab hK fX xp
  have L : Ab 19 (K.lg.run X) (Real.log (val X)) 104 := ⟨fL, l1, by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at hL this ⊢; linarith only [hL, this, l1]⟩
  have M := L.subK (K := 1) (e := 110) hP2 (mid_ge (by norm_num) (by norm_num)) (by
    have := (abs_sub _ _).trans (add_le_add l1 hP2.2.1)
    exact this.trans (by norm_num)) (by norm_num) (by norm_num)
  have mA : Mid (val A * 110) := by
    refine ⟨le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 150 ≤ 2 ^ 900)) ?_,
      le_trans (by linarith only [a1] : val A * 110 ≤ 110) (by norm_num)⟩
    linarith only [a0, ap]
  have N := (Ab.exact fA (b := val A) (by rw [abs_of_pos ap]) 0).mul M mA (by norm_num)
  have hl := lpoly_near ap a1
  have e : val A * (Real.log (val X) - pv (wL.map dq) (val A)) - (val A * Real.log (val X) - Real.log (Real.Gamma (1 + val A))) =
      Real.log (Real.Gamma (1 + val A)) - val A * pv (wL.map dq) (val A) := by ring
  obtain ⟨f, n1, n2⟩ := N
  refine ⟨f, ?_, ?_⟩
  · have s := abs_sub_le (val (A * (K.lg.run X - estF (sqs A 4) (cs64 wL)))) (val A * (Real.log (val X) - pv (wL.map dq) (val A)))
      (val A * Real.log (val X) - Real.log (Real.Gamma (1 + val A)))
    rw [e] at s
    norm_num at n2 hl s ⊢; linarith only [n2, hl, s, ap]
  · have s := abs_sub_abs_le_abs_sub (val A * Real.log (val X) - Real.log (Real.Gamma (1 + val A)))
      (val A * (Real.log (val X) - pv (wL.map dq) (val A)))
    rw [abs_sub_comm _ (val A * (Real.log (val X) - pv (wL.map dq) (val A))), e] at s
    norm_num at n1 hl s ⊢; linarith only [n1, hl, s, ap]

/-- `t = e^y - 1`, `e^y ≤ F`. -/
private theorem t_near {K : Ker} (hK : KerOK K) {Y : Binary64} {a y F : ℝ} (fY : Fin64 Y) (a0 : 1 / 2 ^ 150 ≤ a) (a1 : a ≤ 1)
    (hY : |val Y - y| ≤ a * (1 / 2 ^ 36 + 1 / 2 ^ 40)) (hy : |y| ≤ a * 111) (hF : Real.exp y ≤ F) (F1 : 1 ≤ F) :
    Fin64 (K.em.run Y) ∧ |val (K.em.run Y) - (Real.exp y - 1)| ≤ F * a * (1 / 2 ^ 36 + 1 / 2 ^ 39) ∧ |Real.exp y - 1| ≤ F * a * 111 := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have p := Real.exp_pos y
  have em1 : ∀ z : ℝ, |Real.exp z - 1| ≤ |z| * max 1 (Real.exp z) := fun z => by
    rcases le_or_gt 0 z with h | h
    · have := Real.add_one_le_exp (-z)
      have q := Real.exp_pos z
      have r : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
      have s := mul_le_mul_of_nonneg_left this q.le
      rw [abs_of_nonneg (by linarith only [Real.add_one_le_exp z, h]), abs_of_nonneg h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) h)
      linarith only [r, s]
    · rw [abs_of_nonpos (by linarith only [Real.exp_le_one_iff.2 h.le]), abs_of_neg h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith only [h]))
      linarith only [Real.add_one_le_exp z]
  have hd : |val Y - y| ≤ 1 / 2 ^ 35 := by
    refine hY.trans ?_
    norm_num; linarith only [a1]
  have k1 := em1 (val Y - y)
  have k2 : max 1 (Real.exp (val Y - y)) ≤ 1 + 1 / 2 ^ 34 := by
    refine max_le (by norm_num) ?_
    have := (abs_le.1 (Real.abs_exp_sub_one_le (hd.trans (by norm_num)))).2
    norm_num at this hd ⊢; linarith only [this, hd]
  have k3 : |Real.exp (val Y) - Real.exp y| ≤ F * a * (1 / 2 ^ 36 + 1 / 2 ^ 40 + 1 / 2 ^ 60) := by
    have e : Real.exp (val Y) - Real.exp y = Real.exp y * (Real.exp (val Y - y) - 1) := by
      rw [mul_sub, ← Real.exp_add]; ring_nf
    rw [e, abs_mul, abs_of_pos p]
    have h1 := k1.trans (mul_le_mul hY k2 (by positivity) (by positivity))
    have h2 := mul_le_mul hF h1 (abs_nonneg _) (by linarith only [F1])
    refine h2.trans ?_
    have : 0 ≤ F * a := by positivity
    norm_num; linarith only [this]
  have k4 : |Real.exp y - 1| ≤ F * a * 111 := by
    refine (em1 y).trans ?_
    have := mul_le_mul hy (max_le F1 hF) (by positivity) (by positivity)
    linarith only [this]
  have yb : val Y ≤ 200 := by
    have h1 := (abs_le.1 hd).2
    have h2 := (abs_le.1 hy).2
    norm_num at h1; linarith only [h1, h2, a1]
  obtain ⟨f, g⟩ := hK.em.1 Y fY (by linarith only [yb, Real.log_two_gt_d9])
  refine ⟨f, ?_, k4⟩
  rw [zpow_zero, one_mul] at g
  have u := ulp64_le (Real.exp (val Y) - 1)
  have Fa : a ≤ F * a := le_mul_of_one_le_left ap.le F1
  have z1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 60 * a := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 210 ≤ 2 ^ 1074)) ?_
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by norm_num))
  have s1 := abs_sub_le (val (K.em.run Y)) (Real.exp (val Y) - 1) (Real.exp y - 1)
  have s2 := abs_sub_le (Real.exp (val Y) - 1) (Real.exp y - 1) 0
  rw [show Real.exp (val Y) - 1 - (Real.exp y - 1) = Real.exp (val Y) - Real.exp y by ring] at s1 s2
  rw [sub_zero, sub_zero] at s2
  generalize (1 : ℝ) / 2 ^ 1074 = z at *
  generalize |val (K.em.run Y) - (Real.exp y - 1)| = b1 at *
  generalize |val (K.em.run Y) - (Real.exp (val Y) - 1)| = b2 at *
  generalize |Real.exp (val Y) - Real.exp y| = b3 at *
  generalize |Real.exp (val Y) - 1| = b4 at *
  generalize |Real.exp y - 1| = b5 at *
  norm_num at g u k3 k4 z1 s1 s2 ⊢
  linarith only [g, u, k3, k4, z1, s1, s2, Fa, ap]

/-- The sum at the end, with `s = t + g + t·g`. -/
private theorem comb {T G : Binary64} {t g a F : ℝ} (a0 : 1 / 2 ^ 150 ≤ a) (a1 : a ≤ 1) (F1 : 1 ≤ F) (F8 : F ≤ 8)
    (hT : Fin64 T ∧ |val T - t| ≤ F * a * (1 / 2 ^ 36 + 1 / 2 ^ 39) ∧ |t| ≤ F * a * 111) (hG : Ab 202 G g (a * 18))
    (t1 : |1 + t| ≤ F) (g1 : |1 + g| ≤ 1 + 1 / 2 ^ 40) :
    Fin64 (T + (G + T * G)) ∧ |val (T + (G + T * G)) - (t + (g + t * g))| ≤ F * a * (1 / 2 ^ 36 + 1 / 2 ^ 37) := by
  obtain ⟨fT, T1, T2⟩ := hT
  obtain ⟨fG, G1, G2⟩ := hG
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have Fa : a ≤ F * a := le_mul_of_one_le_left ap.le F1
  have Fa8 : F * a ≤ 8 := (mul_le_mul F8 a1 ap.le (by norm_num)).trans (by norm_num)
  have z1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (F * a) := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 210 ≤ 2 ^ 1000)) ?_
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left (a0.trans Fa) (by norm_num))
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 20 → |z| ≤ 2 ^ (1023 : ℤ) := fun z h => h.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have T3 : |val T| ≤ F * a * 112 := by
    have := abs_sub_abs_le_abs_sub (val T) t
    norm_num at T1; linarith only [this, T1, T2, ap, Fa]
  have G3 : |val G| ≤ a * 19 := by
    have := abs_sub_abs_le_abs_sub (val G) g
    norm_num at G2; linarith only [this, G1, G2, ap]
  have M : |val T * val G| ≤ F * a * 2128 := by
    rw [abs_mul]
    refine (mul_le_mul T3 (G3.trans (by linarith only [a1] : a * 19 ≤ 19)) (abs_nonneg _) (by positivity)).trans ?_
    linarith only []
  have fP := mul_fin fT fG (big _ (M.trans (by linarith only [Fa8])))
  have r1 := rn64 (val T * val G)
  rw [← mul_val fP] at r1
  have P3 : |val (T * G)| ≤ F * a * 2129 := by
    have := abs_sub_abs_le_abs_sub (val (T * G)) (val T * val G)
    generalize |val T * val G| = q at *
    norm_num at r1 z1; linarith only [this, r1, z1, M, ap, Fa]
  have S1 : |val G + val (T * G)| ≤ F * a * 2148 := (abs_add_le _ _).trans (by linarith only [G3, P3, Fa])
  have fS := add_fin fG fP (big _ (S1.trans (by linarith only [Fa8])))
  have r2 := rn64 (val G + val (T * G))
  rw [← add_val fS] at r2
  have S2 : |val (G + T * G)| ≤ F * a * 2149 := by
    have := abs_sub_abs_le_abs_sub (val (G + T * G)) (val G + val (T * G))
    norm_num at r2 z1; linarith only [this, r2, z1, S1, ap, Fa]
  have R1 : |val T + val (G + T * G)| ≤ F * a * 2261 := (abs_add_le _ _).trans (by linarith only [T3, S2])
  have fR := add_fin fT fS (big _ (R1.trans (by linarith only [Fa8])))
  have r3 := rn64 (val T + val (G + T * G))
  rw [← add_val fR] at r3
  refine ⟨fR, ?_⟩
  have e : val (T + (G + T * G)) - (t + (g + t * g)) = (val (T + (G + T * G)) - (val T + val (G + T * G))) +
      (val (G + T * G) - (val G + val (T * G))) + (val (T * G) - val T * val G) + ((val T - t) * (1 + g) + (val G - g) * (1 + t) +
        (val T - t) * (val G - g)) := by ring
  have q1 : |(val T - t) * (1 + g)| ≤ F * a * (1 / 2 ^ 36 + 1 / 2 ^ 39) * (1 + 1 / 2 ^ 40) := by
    rw [abs_mul]; exact mul_le_mul T1 g1 (abs_nonneg _) (by positivity)
  have q2 : |(val G - g) * (1 + t)| ≤ (202 : ℕ) / 2 ^ 52 * (a * 18) * F := by
    rw [abs_mul]; exact mul_le_mul G2 t1 (abs_nonneg _) (by positivity)
  have q3 : |(val T - t) * (val G - g)| ≤ F * a * (1 / 2 ^ 36 + 1 / 2 ^ 39) * (1 / 2 ^ 30) := by
    rw [abs_mul]; refine mul_le_mul T1 (G2.trans ?_) (abs_nonneg _) (by positivity)
    norm_num; linarith only [a1]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_three _ _ _) (abs_add_three _ _ _)).trans ?_
  have Fp : 0 ≤ F * a := by positivity
  generalize |val T * val G| = b1 at *
  generalize |val (T * G) - val T * val G| = b2 at *
  generalize |val G + val (T * G)| = b3 at *
  generalize |val (G + T * G) - (val G + val (T * G))| = b4 at *
  generalize |val T + val (G + T * G)| = b5 at *
  generalize |val (T + (G + T * G)) - (val T + val (G + T * G))| = b6 at *
  generalize |(val T - t) * (1 + g)| = b7 at *
  generalize |(val G - g) * (1 + t)| = b8 at *
  generalize |(val T - t) * (val G - g)| = b9 at *
  generalize (1 : ℝ) / 2 ^ 1000 = z at *
  push_cast at q2
  norm_num at r1 r2 r3 q1 q2 q3 z1 M S1 R1 ⊢
  linarith only [r1, r2, r3, q1, q2, q3, z1, M, S1, R1, Fp]

/-- **`Q` for `a < 1`, `x ≤ 4`.** -/
theorem smallF_ok {K : Ker} (hK : KerOK K) {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a0 : 1 / 2 ^ 150 ≤ val A) (a1 : val A < 1)
    (x0 : 1 / 2 ^ 150 ≤ val X) (x4 : val X ≤ 4) : Rt (1 / 2 ^ 26) 3 (smallF K A X) (igammac (val A) (val X)) := by
  have ap : 0 < val A := lt_of_lt_of_le (by positivity) a0
  have xp : 0 < val X := lt_of_lt_of_le (by positivity) x0
  obtain ⟨fY, y1, y2⟩ := y_near hK fA fX a0 a1.le x0 x4
  have ga := gF_near fA fX a0 a1.le x0 x4
  have ps := P_series ap xp x4
  have pl := P_le_pow ap xp
  have ql := Q_low1 ap a1 xp x4
  have P0 := igamma_nonneg ap xp.le
  have Q0 := (igammac_pos ap xp.le).le
  have g0 := Real.Gamma_pos_of_pos (by linarith only [ap] : 0 < val A + 1)
  have gh := gamma_ge_half (by linarith only [ap] : 1 ≤ val A + 1)
  have p4 : 1 ≤ (4 : ℝ) ^ val A := Real.one_le_rpow (by norm_num) ap.le
  have p8 : (4 : ℝ) ^ val A ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) a1.le; rwa [Real.rpow_one] at this
  set y := val A * Real.log (val X) - Real.log (Real.Gamma (1 + val A)) with hy
  have ey : Real.exp y = val X ^ val A / Real.Gamma (val A + 1) := by
    rw [hy, Real.exp_sub, add_comm 1, Real.exp_log g0, Real.rpow_def_of_pos xp, mul_comm]
  have hF : Real.exp y ≤ 2 * 4 ^ val A := by
    rw [ey, div_le_iff₀ g0]
    have k1 := Real.rpow_le_rpow xp.le x4 ap.le
    have k2 := mul_le_mul_of_nonneg_left gh (by positivity : 0 ≤ 2 * (4 : ℝ) ^ val A)
    linarith only [k1, k2]
  have T := t_near hK (F := 2 * 4 ^ val A) fY a0 a1.le y1 y2 hF (by linarith only [p4])
  have E0 := Real.exp_pos y
  rw [← ey] at ps pl
  set g := val A * gS (val A) (-val X) 25
  have g1 : |1 + g| ≤ 1 + 1 / 2 ^ 40 := by
    obtain ⟨s1, s2⟩ := abs_le.1 ps
    have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1.le (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 40)) E0.le
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ E0
      linarith only [s1, s2, m1, P0, E0]
    · refine le_of_mul_le_mul_left ?_ E0
      linarith only [s1, s2, m1, pl]
  have C := comb (T := K.em.run (A * (K.lg.run X - estF (sqs A 4) (cs64 wL)))) (G := gF A X) (t := Real.exp y - 1) (g := g) a0 a1.le
    (F := 2 * 4 ^ val A) (by linarith only [p4]) (by linarith only [p8]) T ga (by rw [add_sub_cancel, abs_of_pos E0]; exact hF) g1
  obtain ⟨f, c⟩ := C
  refine ⟨neg_fin f, Q0, ?_⟩
  unfold smallF
  rw [val_neg f]
  have m2 := mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ val A * (1 / 2 ^ 40))
  have n0 := eta_pos 3
  have w : 0 < 4 ^ val A * val A := by positivity
  obtain ⟨c1, c2⟩ := abs_le.1 c
  obtain ⟨s1, s2⟩ := abs_le.1 ps
  unfold igammac at ql ⊢
  rw [abs_le]
  constructor
  · norm_num at c1 c2 s1 s2 m2 ql ⊢
    linarith only [c1, c2, s1, s2, m2, ql, n0, w]
  · norm_num at c1 c2 s1 s2 m2 ql ⊢
    linarith only [c1, c2, s1, s2, m2, ql, n0, w]

end Mathri.Special.GammaInc.F32
