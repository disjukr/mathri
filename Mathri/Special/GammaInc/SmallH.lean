/-
`P` and `Q` for `a ≤ 1`, `x ≤ 1`: `P = e^(-W)·(1 + m)`, `W = -a·ln x`, `m = a·H`, with `H` from its polynomial. `P` takes the last step of the
other paths, with the pair `1 + m` (`pH_near`). `Q` is `1 - P` for `W ≥ 1`; below, `1 - e^(-W)` and `m·e^(-W)` are subtracted as pairs (`qH_near`):
`Q` may be as small as `a/6`.
-/
module

public import Mathri.Special.GammaInc.Tem
public import Mathri.Special.GammaInc.ExpS
public import Mathri.Special.GammaInc.MulTiny
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `m = a·H`. -/
theorem mPair_near (b : Bool) {a z Sh Sl : Binary64} {H η : ℝ} (fa : Fin64 a) (fz : Fin64 z) (vz : val z = 0) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1)
    (f1 : Fin64 Sh) (f2 : Fin64 Sl) (s1 : |val Sh| ≤ 1) (s2 : |val Sl| ≤ 1 / 2 ^ 49) (hS : |val Sh + val Sl - H| ≤ η / 2 ^ 53) :
    Fin64 (pMul b Sh Sl a z).1 ∧ Fin64 (pMul b Sh Sl a z).2 ∧ |val (pMul b Sh Sl a z).1 + val (pMul b Sh Sl a z).2 - val a * H| ≤ (η + 1 / 1000) / 2 ^ 53 * val a ∧
      |val (pMul b Sh Sl a z).2| ≤ 9 / 8 / 2 ^ 49 * val a ∧ |val (pMul b Sh Sl a z).1| ≤ 1002 / 1000 * val a := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have aa : |val a| = val a := abs_of_pos ap
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 460 * val a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 460))
  obtain ⟨g1, g2, e1, e2⟩ := mulE_abs b f1 fa s1 (by rw [aa]; exact le_trans (by norm_num) a0) (by rw [aa]; exact a1)
  have w1 : |val Sh * val a| ≤ val a := by rw [abs_mul, aa]; exact mul_le_of_le_one_left ap.le s1
  have w2 : |val Sl * val a| ≤ 1 / 2 ^ 49 * val a := by rw [abs_mul, aa]; exact mul_le_mul_of_nonneg_right s2 ap.le
  obtain ⟨g3, v3, -⟩ := op_mul f1 fz (by rw [vz, mul_zero, abs_zero]; positivity)
  obtain ⟨g4, -, e4⟩ := op_mul f2 fa (w2.trans ((mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by norm_num)))
  have v3 : val (Sh * z) = 0 := by rw [v3, vz, mul_zero]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
  rw [aa] at e2
  have hH : |(val Sh + val Sl) * val a - val a * H| ≤ η / 2 ^ 53 * val a := by
    rw [show (val Sh + val Sl) * val a - val a * H = (val Sh + val Sl - H) * val a by ring, abs_mul, aa]; exact mul_le_mul_of_nonneg_right hS ap.le
  have B : val a ≤ 2 ^ 900 := a1.trans (by norm_num)
  have B' : (2 : ℝ) ^ 900 * 2 ≤ 2 ^ 1000 := by norm_num
  simp only [pMul]
  generalize Sh * a = h at *
  generalize mulE b Sh a h = e at *
  generalize Sh * z = z' at *
  generalize Sl * a = w at *
  rw [add_mul] at hH
  generalize val Sh * val a = P at *
  generalize val Sl * val a = R at *
  have c1 : |P - val h| ≤ 1001 / 1000 / 2 ^ 53 * val a := by rw [abs_sub_comm]; linarith only [e1, w1, t, ap]
  have c2 : |val e| ≤ 1002 / 1000 / 2 ^ 53 * val a := by have := abs_le_of_sub e2; linarith only [this, c1, ap]
  have ez : Fin64 (e + z') ∧ val (e + z') = val e := by
    obtain ⟨f, v, -⟩ := op_add g2 g3 (by rw [v3, add_zero]; linarith only [c2, B, B', ap])
    exact ⟨f, by rw [v, v3, add_zero]; exact roundAt_of_onGrid (onGrid_val g2)⟩
  obtain ⟨g5, v5⟩ := ez
  generalize e + z' = e' at *
  have c3 : |val w| ≤ 1001 / 1000 / 2 ^ 49 * val a := by have := abs_le_of_sub e4; linarith only [this, w2, t, ap]
  have c4 : |val e' + val w| ≤ 1001 / 1000 / 2 ^ 49 * val a + 1 / 15 / 2 ^ 49 * val a := (abs_add_le _ _).trans (by rw [v5]; linarith only [c2, c3, ap])
  obtain ⟨g6, -, e6⟩ := op_add g5 g4 (c4.trans (by linarith only [B, B', ap]))
  refine ⟨g1, g6, ?_, ?_, ?_⟩
  · have k1 := abs_add_le (val (e' + w) - (val e' + val w)) (val e - (P - val h))
    have k2 := abs_add_le (val (e' + w) - (val e' + val w) + (val e - (P - val h))) (val w - R)
    have k3 := abs_add_le (val (e' + w) - (val e' + val w) + (val e - (P - val h)) + (val w - R)) (P + R - val a * H)
    rw [show val (e' + w) - (val e' + val w) + (val e - (P - val h)) + (val w - R) + (P + R - val a * H) = val h + val (e' + w) - val a * H by rw [v5]; ring] at k3
    linarith only [k1, k2, k3, e6, c4, e2, c1, e4, w2, hH, t, ap]
  · have := abs_le_of_sub e6; linarith only [this, c4, t, ap]
  · have := abs_le_of_sub e1; linarith only [this, w1, t, ap]

/-- `1 + m` as a pair. -/
def onePair (h l : Binary64) : Binary64 × Binary64 :=
  let p := d64 4607182418800017408 + h
  (p, (h - (p - d64 4607182418800017408)) + l)

theorem onePair_near {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l) (h1 : |val h| ≤ 3 / 4) (l1 : |val l| ≤ 1 / 2 ^ 48) :
    Fin64 (onePair h l).1 ∧ Fin64 (onePair h l).2 ∧ |val (onePair h l).1 + val (onePair h l).2 - (1 + (val h + val l))| ≤ 1 / 2 ^ 100 ∧
      |val (onePair h l).2| ≤ 1 / 2 ^ 47 := by
  obtain ⟨fo, vo⟩ : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
    have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); exact_mod_cast this
  unfold onePair
  generalize d64 4607182418800017408 = o at *
  have s : |val o + val h| ≤ 2 := (abs_add_le _ _).trans (by rw [vo, abs_one]; linarith only [h1])
  obtain ⟨g1, v1, e1⟩ := op_add fo fh (s.trans (by norm_num))
  have n0 : (1 : ℝ) / 2 ^ 53 * 2 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 51 := by norm_num
  have G1 := f2s_first_onGrid .nearest (onGrid_val fo) (onGrid_val fh) (by rw [vo, abs_one]; linarith only [h1]) (by rw [vo, abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
  rw [← v1] at G1
  have G2 := add_err_onGrid (onGrid_val fo) (onGrid_val fh)
  rw [← v1] at G2
  simp only
  generalize o + h = p at *
  have e2 : |val p - (val o + val h)| ≤ 1 / 2 ^ 51 := by linarith only [e1, s, n0]
  have p1 : |val p - val o| ≤ 1 := by
    have := abs_add_le (val p - (val o + val h)) (val h)
    rw [show val p - (val o + val h) + val h = val p - val o by ring] at this
    have n : (1 : ℝ) / 2 ^ 51 ≤ 1 / 4 := by norm_num
    linarith only [this, e2, h1, n]
  obtain ⟨g2, v2, -⟩ := op_sub g1 fo (p1.trans (by norm_num))
  have v2 : val (p - o) = val p - val o := by
    rw [v2]; refine roundAt_of_onGrid ?_
    have := onGrid_neg G1; rwa [neg_sub] at this
  have q1 : |val h - val (p - o)| ≤ 1 / 2 ^ 51 := by
    rw [v2, show val h - (val p - val o) = -(val p - (val o + val h)) by ring, abs_neg]; exact e2
  obtain ⟨g3, v3, -⟩ := op_sub fh g2 (q1.trans (by norm_num))
  have v3 : val (h - (p - o)) = val h - val (p - o) := by
    rw [v3]; refine roundAt_of_onGrid ?_
    rw [v2]
    have := G2
    rwa [show val o + val h - val p = val h - (val p - val o) by ring] at this
  have q2 : |val (h - (p - o)) + val l| ≤ 9 / 8 / 2 ^ 48 := (abs_add_le _ _).trans (by
    rw [v3]; have n : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 48 ≤ 9 / 8 / 2 ^ 48 := by norm_num
    linarith only [q1, l1, n])
  obtain ⟨g4, -, e4⟩ := op_add g3 fl (q2.trans (by norm_num))
  have n4 : (1 : ℝ) / 2 ^ 53 * (9 / 8 / 2 ^ 48) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have e5 : |val (h - (p - o) + l) - (val (h - (p - o)) + val l)| ≤ 1 / 2 ^ 100 := by linarith only [e4, q2, n4]
  refine ⟨g1, g4, ?_, ?_⟩
  · rw [show val p + val (h - (p - o) + l) - (1 + (val h + val l)) = val (h - (p - o) + l) - (val (h - (p - o)) + val l) by rw [v3, v2, vo]; ring]
    exact e5
  · have := abs_le_of_sub e5
    have n : (1 : ℝ) / 2 ^ 100 + 9 / 8 / 2 ^ 48 ≤ 1 / 2 ^ 47 := by norm_num
    linarith only [this, q2, n]

/-- `P = e^(-W)·(1 + m)`. -/
def pH (b : Bool) (K : Ker64) (E El m1 m2 : Binary64) : Binary64 :=
  let q := onePair m1 m2
  tailE b K E El q.1 q.2

theorem pH_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {E El m1 m2 : Binary64} {W a x H P η ρ : ℝ} (hE : ENear E El W) (E7 : val E ≤ 745) (a0 : 0 < a) (a1 : a ≤ 1)
    (x0 : 0 < x) (x1 : x ≤ 1) (hW : W = -(a * Real.log x)) (f1 : Fin64 m1) (f2 : Fin64 m2) (hm : |val m1 + val m2 - a * H| ≤ η / 2 ^ 53 * a) (hm2 : |val m2| ≤ 1 / 2 ^ 48 * a)
    (H0 : -(2 / 5) ≤ a * H) (H1 : a * H ≤ 3 / 10) (hρ : η * a + 1 / 1000 ≤ ρ * (1 + a * H)) (ρ7 : ρ + W * (33 / 16384) + 63 / 100 ≤ 6999 / 1000)
    (hP : |x ^ a * (1 + a * H) - P| ≤ 1 / 2 ^ 57 * (a * x ^ a)) :
    Close64 (pH b K E El m1 m2) P 3 ∧ (99 / 100 ≤ W → Close64 (comp (pH b K E El m1 m2)) (1 - P) 3) := by
  have W0 : 0 ≤ W := by
    rw [hW]; have := mul_nonneg a0.le (neg_nonneg.2 (Real.log_nonpos x0.le x1)); linarith only [this]
  have ex : Real.exp (-W) = x ^ a := by rw [hW, Real.rpow_def_of_pos x0]; ring_nf
  have X0 : 0 < x ^ a := by positivity
  have Gp : 0 < 1 + a * H := by linarith only [H0]
  have ρ1 : ρ ≤ 7 := by have := mul_nonneg W0 (by norm_num : (0 : ℝ) ≤ 33 / 16384); linarith only [this, ρ7]
  have ρG := mul_le_mul_of_nonneg_right ρ1 Gp.le
  have hη : η * a ≤ 10 := by linarith only [hρ, ρG, H1]
  have e0 : η / 2 ^ 53 * a ≤ 1 / 1000 := by
    have := div_le_div_of_nonneg_right hη (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    have n : (10 : ℝ) / 2 ^ 53 ≤ 1 / 1000 := by norm_num
    have e : η / 2 ^ 53 * a = η * a / 2 ^ 53 := by ring
    linarith only [this, n, e]
  have m2' : |val m2| ≤ 1 / 2 ^ 48 := hm2.trans ((mul_le_mul_of_nonneg_left a1 (by positivity)).trans (le_of_eq (mul_one _)))
  have m1' : |val m1| ≤ 3 / 4 := by
    have h := abs_le.1 (hm.trans e0)
    have h2 := abs_le.1 (m2'.trans (by norm_num : (1 : ℝ) / 2 ^ 48 ≤ 1 / 100))
    exact abs_le.2 ⟨by linarith only [h.1, h2.2, H0], by linarith only [h.2, h2.1, H1]⟩
  obtain ⟨g1, g2, e1, e2⟩ := onePair_near f1 f2 m1' m2'
  unfold pH
  simp only
  generalize (onePair m1 m2).1 = p at *
  generalize (onePair m1 m2).2 = q at *
  -- against `P`
  have aX : a * x ^ a ≤ x ^ a := mul_le_of_le_one_left X0.le a1
  have hP' := abs_le.1 hP
  have GX := mul_le_mul_of_nonneg_left (show 3 / 5 ≤ 1 + a * H by linarith only [H0]) X0.le
  have GX' := mul_le_mul_of_nonneg_left (show 1 + a * H ≤ 13 / 10 by linarith only [H1]) X0.le
  have PX : x ^ a / 2 ≤ P := by
    have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 57 ≤ 1 / 100) X0.le
    linarith only [hP'.2, aX, GX, n]
  have P0 : 0 < P := by linarith only [PX, X0]
  have hY : |(1 + a * H) * Real.exp (-W) - P| ≤ 1 / 8 / 2 ^ 53 * P := by
    rw [ex, mul_comm]; linarith only [hP, aX, PX]
  have ρ0 : 0 < ρ := by
    by_contra h
    have t := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) Gp.le
    have η0 := (abs_nonneg _).trans hm
    have e : η / 2 ^ 53 * a = η * a / 2 ^ 53 := by ring
    rw [e] at η0
    have := mul_nonneg η0 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith only [t, hρ, this]
  obtain ⟨r1, r2⟩ := finishW b hK (C := ρ) (τ := 1 / 8) hE W0 E7 (le_trans (by norm_num) (show 3 / 5 ≤ 1 + a * H by linarith only [H0])) (by linarith only [H1]) g1 g2
    (e2.trans (by have n : (1 : ℝ) / 2 ^ 47 ≤ 1 / 2 ^ 40 * (3 / 5) := by norm_num
                  linarith only [n, mul_le_mul_of_nonneg_left (show 3 / 5 ≤ 1 + a * H by linarith only [H0]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 40)])) (by
      have k := abs_add_le (val p + val q - (1 + (val m1 + val m2))) (val m1 + val m2 - a * H)
      rw [show val p + val q - (1 + (val m1 + val m2)) + (val m1 + val m2 - a * H) = val p + val q - (1 + a * H) by ring] at k
      have m := div_le_div_of_nonneg_right hρ (by positivity : (0 : ℝ) ≤ 2 ^ 53)
      have n : (1 : ℝ) / 2 ^ 100 ≤ 1 / 1000 / 2 ^ 53 := by norm_num
      linarith only [k, e1, hm, m, n]) (by norm_num) (by norm_num) hY (by linarith only [ρ7])
  refine ⟨r1, fun W1 => ?_⟩
  have P1 : P ≤ 1 / 2 := by
    have e : Real.exp (-W) ≤ 376 / 1000 := by
      have h : Real.exp (-W) ≤ Real.exp (-1) * Real.exp (1 / 100) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [W1])
      have h2 : Real.exp (1 / 100) ≤ 102 / 100 := by
        have := Real.abs_exp_sub_one_sub_id_le (x := 1 / 100) (by norm_num [abs_le])
        have k := (abs_le.1 this).2
        norm_num at k ⊢; linarith only [k]
      have h3 := mul_le_mul Real.exp_neg_one_lt_d9.le h2 (Real.exp_pos _).le (by norm_num)
      exact h.trans (h3.trans (by norm_num))
    rw [ex] at e
    have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 57 ≤ 1 / 100) X0.le
    linarith only [hP'.1, aX, GX', n, e]
  obtain ⟨f, k⟩ := abs_close (e := 5) P0 (P1.trans (by norm_num)) r1 r2 (by
    have := mul_le_mul (show ρ + W * (33 / 16384) + 1 / 8 + 1511 / 1000 ≤ 9 by linarith only [ρ7]) P1 P0.le (by norm_num); linarith only [this]) (by norm_num)
  exact comp_near f P0.le k (.inl ⟨P1, by norm_num⟩)

/-- `hh + ll - T·(1 + m) - g·m - f`, the terms in a good order. -/
def combo (T f g hh ll m1 m2 : Binary64) : Binary64 :=
  let z := t2s hh (-(T * m1))
  z.1 + ((z.2 + ll) - ((T * m2 + g * m1) + f))

theorem combo_near {T f g hh ll m1 m2 : Binary64} {eA φ μ : ℝ} (fT : Fin64 T) (ff : Fin64 f) (fg : Fin64 g) (fh : Fin64 hh) (fl : Fin64 ll) (f1 : Fin64 m1) (f2 : Fin64 m2)
    (T1 : |val T| ≤ 2) (h1 : |val hh| ≤ 2) (m1' : |val m1| ≤ 1) (hA : |val (T * m1) - val T * val m1| ≤ eA) (eA1 : eA ≤ 1) (hf : |val f| ≤ φ) (φ1 : φ ≤ 1)
    (u1 : |val T * val m2| ≤ μ) (u2 : |val g * val m1| ≤ μ) (u3 : |val ll| ≤ μ) (u4 : 1 / 2 ^ 53 * |val hh - val (T * m1)| ≤ μ) (μ1 : μ ≤ 1) (μ0 : 1 / 2 ^ 900 ≤ μ) :
    let R := val hh + val ll - val T * val m1 - val T * val m2 - val g * val m1 - val f
    Fin64 (combo T f g hh ll m1 m2) ∧ |val (combo T f g hh ll m1 m2) - R| ≤ 1 / 2 ^ 53 * |R| + (1 + 1 / 2 ^ 50) * eA + 1 / 2 ^ 53 * (201 / 100 * φ + 15 * μ) := by
  intro R
  have B : (1000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have μp : 0 < μ := lt_of_lt_of_le (by positivity) μ0
  have φ0 := (abs_nonneg _).trans hf
  have eA0 := (abs_nonneg _).trans hA
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 10 * μ := le_trans (by norm_num) (mul_le_mul_of_nonneg_left μ0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 10))
  have t53 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 100 * μ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left μ0 (by norm_num : (0 : ℝ) ≤ 1 / 100)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)); norm_num
  have Tm : |val T * val m1| ≤ 2 := by rw [abs_mul]; exact (mul_le_mul T1 m1' (abs_nonneg _) zero_le_two).trans (by norm_num)
  obtain ⟨a1, -, -⟩ := op_mul fT f1 (Tm.trans (by norm_num))
  obtain ⟨a2, -, e2⟩ := op_mul fT f2 (u1.trans (by linarith only [μ1, B]))
  obtain ⟨a3, -, e3⟩ := op_mul fg f1 (u2.trans (by linarith only [μ1, B]))
  simp only [combo]
  generalize T * m1 = A at *
  generalize T * m2 = w at *
  generalize g * m1 = v at *
  have A3 : |val A| ≤ 3 := by have := abs_le_of_sub hA; linarith only [this, Tm, eA1]
  have vn : val (-A) = -val A := val_neg a1
  have n9 : (3 : ℝ) ≤ 2 ^ 900 := by norm_num
  obtain ⟨z1, z2, zv, zs⟩ := t2s_spec fh (neg_fin a1) (by linarith only [h1, n9]) (by rw [vn, abs_neg]; linarith only [A3, n9])
  have ze := rerr (val hh + val (-A))
  rw [← zv, vn, ← sub_eq_add_neg] at ze
  rw [vn, ← sub_eq_add_neg] at zs
  clear zv
  generalize (t2s hh (-A)).1 = z at *
  generalize (t2s hh (-A)).2 = zl at *
  have k1 : |val zl| ≤ 1001 / 1000 * μ := by
    rw [show val zl = -(val z - (val hh - val A)) by linarith only [zs], abs_neg]; linarith only [ze, u4, t, μp]
  have w1 : |val w| ≤ 1001 / 1000 * μ := by have := abs_le_of_sub e2; linarith only [this, u1, t, μp]
  have v1 : |val v| ≤ 1001 / 1000 * μ := by have := abs_le_of_sub e3; linarith only [this, u2, t, μp]
  have c1 : |val w + val v| ≤ 2002 / 1000 * μ := (abs_add_le _ _).trans (by linarith only [w1, v1])
  obtain ⟨a4, -, e4⟩ := op_add a2 a3 (c1.trans (by linarith only [μ1, B]))
  generalize w + v = s at *
  have s1 : |val s| ≤ 2004 / 1000 * μ := by have := abs_le_of_sub e4; linarith only [this, c1, t, μp]
  have c2 : |val s + val f| ≤ 2004 / 1000 * μ + φ := (abs_add_le _ _).trans (by linarith only [s1, hf])
  obtain ⟨a5, -, e5⟩ := op_add a4 ff (c2.trans (by linarith only [μ1, φ1, B]))
  generalize s + f = s' at *
  have s2 : |val s'| ≤ 2005 / 1000 * μ + 1001 / 1000 * φ := by have := abs_le_of_sub e5; linarith only [this, c2, t, μp, φ0]
  have c3 : |val zl + val ll| ≤ 2001 / 1000 * μ := (abs_add_le _ _).trans (by linarith only [k1, u3])
  obtain ⟨a6, -, e6⟩ := op_add z2 fl (c3.trans (by linarith only [μ1, B]))
  generalize zl + ll = y at *
  have y1 : |val y| ≤ 2003 / 1000 * μ := by have := abs_le_of_sub e6; linarith only [this, c3, t, μp]
  have c4 : |val y - val s'| ≤ 4008 / 1000 * μ + 1001 / 1000 * φ := (abs_sub _ _).trans (by linarith only [y1, s2])
  obtain ⟨a7, -, e7⟩ := op_sub a6 a5 (c4.trans (by linarith only [μ1, φ1, B]))
  generalize y - s' = r at *
  -- before the last rounding
  have S : |val z + val r - R| ≤ eA + 1 / 2 ^ 53 * (2003 / 1000 * φ + 14 * μ) := by
    have j1 := abs_add_le (val r - (val y - val s')) (val y - (val zl + val ll))
    have j2 := abs_add_le (-(val s' - (val s + val f))) (-(val s - (val w + val v)))
    have j3 := abs_add_le (-(val w - val T * val m2)) (-(val v - val g * val m1))
    have j4 := abs_add_le (val r - (val y - val s') + (val y - (val zl + val ll))) (-(val s' - (val s + val f)) + -(val s - (val w + val v)))
    have j5 := abs_add_le (-(val w - val T * val m2) + -(val v - val g * val m1)) (-(val A - val T * val m1))
    have j6 := abs_add_le (val r - (val y - val s') + (val y - (val zl + val ll)) + (-(val s' - (val s + val f)) + -(val s - (val w + val v))))
      (-(val w - val T * val m2) + -(val v - val g * val m1) + -(val A - val T * val m1))
    rw [abs_neg, abs_neg] at j2 j3
    rw [abs_neg] at j5
    rw [show val r - (val y - val s') + (val y - (val zl + val ll)) + (-(val s' - (val s + val f)) + -(val s - (val w + val v))) +
      (-(val w - val T * val m2) + -(val v - val g * val m1) + -(val A - val T * val m1)) = val z + val r - R by simp only [R]; linear_combination (-1 : ℝ) * zs] at j6
    linarith only [j1, j2, j3, j4, j5, j6, e7, c4, e6, c3, e5, c2, e4, c1, e2, u1, e3, u2, hA, t53, μp, φ0]
  have zz : |val z + val r| ≤ |R| + (eA + 1 / 2 ^ 53 * (2003 / 1000 * φ + 14 * μ)) := abs_le_of_sub S
  have R1 : |val z + val r| ≤ 100 := by
    have q := abs_sub (val hh) (val A)
    have q1 := abs_le_of_sub ze
    have q2 := abs_le_of_sub e7
    have q3 := abs_add_le (val z) (val r)
    linarith only [q, q1, q2, q3, c4, h1, A3, μ1, φ1, t]
  obtain ⟨a8, -, e8⟩ := op_add z1 a7 (R1.trans (by linarith only [B]))
  refine ⟨a8, ?_⟩
  have := abs_sub_le (val (z + r)) (val z + val r) R
  linarith only [this, e8, S, zz, t53, μp, φ0, eA0]

end Mathri.Special.GammaInc
