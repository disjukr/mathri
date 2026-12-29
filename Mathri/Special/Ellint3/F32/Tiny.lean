/-
`|φ| < 2^-12`: `φ` itself where `|ν|·φ² ≤ 2^-26` (`id_err`); otherwise, for `|φ| < 2^-26`, so `|ν| > 2^26`, `φ·T` with `cos φ` and `Δ` taken
as 1 (`tnD`, `tn_err`).
-/
module

public import Mathri.Special.Ellint3.F32.Main
import Mathri.Special.Ellint3.F32.TauAt
import Mathri.Special.Ellint3.F32.TauLg
import Mathri.F32.Bits
import Mathri.F32.Dual
import Mathri.F64.Exact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats _root_.Real

set_option exponentiation.threshold 2000

variable {ν m : ℝ}

/-- Sine and cosine of a small angle. -/
private theorem small {φ : ℝ} (h0 : 0 < φ) (h : φ ≤ 1 / 2 ^ 12) :
    0 < sin φ ∧ sin φ ≤ φ ∧ φ * (1 - φ ^ 2 / 4) ≤ sin φ ∧ 1 - φ ^ 2 / 2 ≤ cos φ ∧ 0 < cos φ := by
  have h1 : φ ≤ 1 := h.trans (by norm_num)
  have a : φ - φ ^ 3 / 4 < sin φ := lt_of_le_of_lt (by linarith only [pow_pos h0 3]) (sin_gt_sub_cube h0)
  have b := one_sub_sq_div_two_le_cos (x := φ)
  have c : φ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have d : φ * (1 - φ ^ 2 / 4) = φ - φ ^ 3 / 4 := by ring
  refine ⟨lt_of_lt_of_le (mul_pos h0 (by linarith only [c])) (d.le.trans a.le), sin_le h0.le, d.le.trans a.le, b, by linarith only [b, c]⟩

private theorem in0 {φ : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (h0 : 0 < φ) (h : φ ≤ 1 / 2 ^ 12) : In0 m φ := by
  obtain ⟨a, -, -, -, b⟩ := small h0 h
  refine ⟨⟨m0, m1, h0.le, h.trans (le_trans (by norm_num) (show (3 : ℝ) / 2 ≤ _ by linarith only [pi_gt_three])), ?_⟩, a, b⟩
  have := pow_pos b 2
  linarith only [this, mul_le_mul_of_nonneg_right m1 (sq_nonneg (sin φ)), sin_sq_add_cos_sq φ]

theorem tiny_in0 {X : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (h0 : 1 / 2 ^ 78 ≤ |X|) (h : |X| ≤ 1 / 2 ^ 26) : In0 m |X| ∧ 1 / 2 ^ 79 ≤ |sin X| := by
  have p0 : 0 < |X| := lt_of_lt_of_le (by positivity) h0
  have i := in0 m0 m1 p0 (h.trans (by norm_num))
  refine ⟨i, ?_⟩
  have s := (small p0 (h.trans (by norm_num))).2.2.1
  have es : sin |X| ^ 2 = sin X ^ 2 := by rcases abs_choice X with t | t <;> rw [t]; rw [sin_neg, neg_sq]
  rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 es.symm, abs_of_pos i.S0]
  clear es i
  generalize |X| = a at *
  have p2 := pow_le_pow_left₀ p0.le h 2
  have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - a ^ 2 / 4 by norm_num at p2 ⊢; linarith only [p2]) p0.le
  norm_num at h0 this ⊢
  linarith only [h0, this, s]

/-- **`φ`.** -/
private theorem id0 {φ : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (h0 : 0 < φ) (h : φ ≤ 1 / 2 ^ 12) (hν : |ν| * φ ^ 2 ≤ 101 / 100 / 2 ^ 26) :
    ν * sin φ ^ 2 < 1 ∧ |φ - incP ν m φ| ≤ 1 / 2 ^ 24 * |incP ν m φ| := by
  have i := in0 m0 m1 h0 h
  obtain ⟨s0, s1, s2, c1, -⟩ := small h0 h
  have p2 := pow_le_pow_left₀ h0.le h 2
  have x : ∀ θ, 0 ≤ θ → θ ≤ φ → sin θ ^ 2 ≤ φ ^ 2 := fun θ a b => ((sin_le_of a b i.p1).2).trans (pow_le_pow_left₀ s0.le s1 2)
  have w : ∀ θ, 0 ≤ θ → θ ≤ φ → abs (ν * sin θ ^ 2) ≤ 101 / 100 / 2 ^ 26 := fun θ a b => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (sin θ))]; exact (mul_le_mul_of_nonneg_left (x θ a b) (abs_nonneg _)).trans hν
  have hb : ν * sin φ ^ 2 < 1 := by have := (abs_le.1 (w φ h0.le le_rfl)).2; norm_num at this; linarith only [this]
  refine ⟨hb, ?_⟩
  obtain ⟨e, ii, -⟩ := incP_int i.toAng hb
  have g : ∀ θ ∈ Set.Icc 0 φ, 1 - 1 / 2 ^ 25 ≤ piI ν m θ ∧ piI ν m θ ≤ 1 + 77 / 100 / 2 ^ 24 := fun θ ht => by
    have a := abs_le.1 (w θ ht.1 ht.2)
    have q1 : m * sin θ ^ 2 ≤ 1 / 2 ^ 24 := (mul_le_mul m1 ((x θ ht.1 ht.2).trans p2) (sq_nonneg _) zero_le_one).trans (by norm_num)
    have q0 := mul_nonneg m0 (sq_nonneg (sin θ))
    have d1 : √(1 - m * sin θ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [q0])
    have d0 : 1 - 501 / 1000 / 2 ^ 24 ≤ √(1 - m * sin θ ^ 2) := Real.le_sqrt_of_sq_le (by norm_num at q1 ⊢; linarith only [q1])
    have r0 : 0 < 1 - ν * sin θ ^ 2 := by have := a.2; norm_num at this; linarith only [this]
    have dp : 0 < √(1 - m * sin θ ^ 2) := lt_of_lt_of_le (by norm_num) d0
    unfold piI
    constructor
    · rw [le_inv_comm₀ (by norm_num) (mul_pos r0 dp)]
      refine (mul_le_mul (show 1 - ν * sin θ ^ 2 ≤ 1 + 101 / 100 / 2 ^ 26 by linarith only [a.1]) d1 dp.le (by positivity)).trans (by norm_num)
    · rw [inv_le_comm₀ (mul_pos r0 dp) (by positivity)]
      exact le_trans (by norm_num) (mul_le_mul (show 1 - 101 / 100 / 2 ^ 26 ≤ 1 - ν * sin θ ^ 2 by linarith only [a.2]) d0 (by norm_num) r0.le)
  have u := intervalIntegral.integral_mono_on h0.le ii intervalIntegrable_const fun θ ht => (g θ ht).2
  have l := intervalIntegral.integral_mono_on h0.le intervalIntegrable_const ii fun θ ht => (g θ ht).1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← e] at u l
  rw [abs_of_nonneg (incP_nn i.toAng hb), abs_le]
  norm_num at u l ⊢
  constructor <;> linarith only [u, l, h0]

theorem id_err {φ : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (h0 : φ ≠ 0) (h : |φ| ≤ 1 / 2 ^ 12) (hν : |ν| * φ ^ 2 ≤ 101 / 100 / 2 ^ 26) :
    |φ - incP ν m φ| ≤ 1 / 2 ^ 24 * |incP ν m φ| := by
  obtain ⟨hb, e⟩ := id0 (φ := |φ|) m0 m1 (abs_pos.2 h0) h (by rwa [sq_abs])
  rcases abs_choice φ with t | t
  · rwa [t] at e
  · have l := lim0 (in0 m0 m1 (abs_pos.2 h0) h) (by linarith only [hb] : 1 - ν * sin |φ| ^ 2 ≠ 0)
    have k := incP_neg l
    rw [show -|φ| = φ by linarith only [t]] at k
    rw [k, abs_neg, show φ - -incP ν m |φ| = -(|φ| - incP ν m |φ|) by rw [t]; ring, abs_neg]; exact e

/-- `φ·T`. -/
def tnD (v m X : Binary64) : Binary64 := X * tauB one one (X * X) (v - one) (pO v m) (pP one (X * X) v m)

/-- `X` is negligible. -/
private theorem X_tiny {φ : ℝ} (i : In0 m φ) (h : φ ≤ 1 / 2 ^ 26) (hν : 2 ^ 25 ≤ |ν|) :
    |incX (m / ν) m φ| ≤ 1 / 2 ^ 70 * (sin φ / (1 + |ν| * sin φ ^ 2)) := by
  have p2 : sin φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ i.S0.le ((sin_le i.p0).trans h) 2).trans (by norm_num)
  have σ0 := sq_nonneg (sin φ)
  have ν0 : 0 < |ν| := lt_of_lt_of_le (by positivity) hν
  have hN : |m / ν| ≤ 1 / |ν| := by rw [abs_div, abs_of_nonneg i.m0]; exact div_le_div_of_nonneg_right i.m1 ν0.le
  have hN1 : |m / ν| ≤ 1 / 2 := hN.trans (by rw [div_le_div_iff₀ ν0 two_pos]; norm_num at hν ⊢; linarith only [hν])
  have N1 : m / ν < 1 := by linarith only [le_abs_self (m / ν), hN1]
  have s2 : φ ≤ 2 * sin φ := by
    have := (small (by rcases i.p0.lt_or_eq with t | t; exact t; have := i.S0; rw [← t, sin_zero] at this; exact absurd this (lt_irrefl _)) (h.trans (by norm_num))).2.2.1
    have q : φ ^ 2 ≤ 1 := pow_le_one₀ i.p0 (h.trans (by norm_num))
    have := mul_le_mul_of_nonneg_left q i.p0
    nlinarith only [this, ‹φ * (1 - φ ^ 2 / 4) ≤ sin φ›, i.p0]
  have b : |incX (m / ν) m φ| ≤ 4 * (|m / ν| * sin φ ^ 2) * φ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := φ) (C := 4 * (|m / ν| * sin φ ^ 2))
      (f := fun θ => m / ν * sin θ ^ 2 * ((1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) fun θ ht => by
        rw [Set.uIoc_of_le i.p0] at ht
        have x1 := (sin_le_of ht.1.le ht.2 i.p1).2
        have x0 := sq_nonneg (sin θ)
        have y : abs (m / ν * sin θ ^ 2) ≤ |m / ν| * sin φ ^ 2 := by rw [abs_mul, abs_of_nonneg x0]; exact mul_le_mul_of_nonneg_left x1 (abs_nonneg _)
        have y1 : |m / ν| * sin φ ^ 2 ≤ 1 / 4 := (mul_le_mul hN1 p2 σ0 (by norm_num)).trans (by norm_num)
        have a : 1 / 2 ≤ 1 - m / ν * sin θ ^ 2 := by linarith only [(abs_le.1 y).2, y1]
        have d : 1 / 2 ≤ √(1 - m * sin θ ^ 2) := Real.le_sqrt_of_sq_le (by
          have := mul_le_mul i.m1 (x1.trans p2) x0 zero_le_one
          norm_num at this ⊢; linarith only [this])
        have k : 1 / 4 ≤ (1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2) := le_trans (by norm_num) (mul_le_mul a d (by norm_num) (by linarith only [a]))
        have k' : ((1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ (by linarith only [k]) (by norm_num)]; norm_num at k ⊢; exact k
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (by linarith only [k] : 0 < (1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2))), mul_comm (4 : ℝ)]
        exact mul_le_mul y k' (inv_nonneg.2 (by linarith only [k])) (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg i.p0] at this
    exact this
  refine b.trans ?_
  have q : |m / ν| * sin φ ^ 2 * (1 + |ν| * sin φ ^ 2) ≤ 1 / 2 ^ 73 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN σ0) (by positivity)).trans ?_
    rw [show 1 / |ν| * sin φ ^ 2 * (1 + |ν| * sin φ ^ 2) = sin φ ^ 2 / |ν| + sin φ ^ 2 * sin φ ^ 2 by field_simp]
    have a := div_le_div₀ (by positivity) p2 (by positivity) hν
    have c := mul_le_mul p2 p2 σ0 (by positivity)
    norm_num at a c ⊢; linarith only [a, c]
  have c0 : 0 < 1 + |ν| * sin φ ^ 2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ c0]
  have := mul_le_mul q s2 i.p0 (by positivity)
  norm_num at this ⊢
  linarith only [this]

private theorem tin_tn {φ : ℝ} {v mf X : Binary64} (hp : PI ν m v mf) (fX : Fin64 X) (eX : |val X| = φ) (h0 : 1 / 2 ^ 78 ≤ φ) (h : φ ≤ 1 / 2 ^ 26)
    (hν : 2 ^ 25 ≤ |ν|) : In0 m φ ∧ TIn ν m (sin φ ^ 2) (cos φ) (dl m φ) one one (X * X) (v - one) (pO v mf) (pP one (X * X) v mf) := by
  have p0 : 0 < φ := lt_of_lt_of_le (by positivity) h0
  have h12 : φ ≤ 1 / 2 ^ 12 := h.trans (by norm_num)
  have i := in0 hp.m0 hp.m1 p0 h12
  obtain ⟨-, s1, s2, c1, c0⟩ := small p0 h12
  have p2 : φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ p0.le h 2).trans (by norm_num)
  have pl : 1 / 2 ^ 156 ≤ φ ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) h0 2)
  have σ1 : sin φ ^ 2 ≤ φ ^ 2 := pow_le_pow_left₀ i.S0.le s1 2
  have σ2 : φ ^ 2 * (1 - 1 / 2 ^ 53) ≤ sin φ ^ 2 := by
    have a := pow_le_pow_left₀ (mul_nonneg p0.le (by linarith only [p2, show (1 : ℝ) / 2 ^ 52 ≤ 1 by norm_num])) s2 2
    refine le_trans ?_ a
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    norm_num at p2 ⊢; nlinarith only [p2, sq_nonneg (φ ^ 2)]
  have o1 : Ap 0 0 one 1 := Ap.exact one_v.1 one_v.2 zero_le_one (.inr (by norm_num)) (by norm_num)
  have cc : Ap 1024 64 one (cos φ) := by
    refine ⟨one_v.1, c0.le, .inr (le_trans ?_ c1), (cos_le_one φ).trans (by norm_num), ?_⟩
    · norm_num at p2 ⊢; linarith only [p2]
    · rw [one_v.2, abs_of_nonneg (by linarith only [cos_le_one φ])]; norm_num at p2 ⊢; linarith only [p2, c1]
  have D2 := i.hD
  have D1 : dl m φ ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg i.m0 (sq_nonneg (sin φ))])
  have Dl : 1 - φ ^ 2 ≤ dl m φ := by
    have a := mul_le_mul i.m1 σ1 (sq_nonneg _) zero_le_one
    refine Real.le_sqrt_of_sq_le ?_
    norm_num at p2 ⊢; nlinarith only [a, p2, sq_nonneg (φ ^ 2), pl]
  have DD : Ap 4098 64 one (dl m φ) := by
    refine ⟨one_v.1, i.D0.le, .inr (le_trans ?_ Dl), D1.trans (by norm_num), ?_⟩
    · norm_num at p2 ⊢; linarith only [p2]
    · rw [one_v.2, abs_of_nonneg (by linarith only [D1])]; norm_num at p2 ⊢; linarith only [p2, Dl]
  have xx : Ap 2050 160 (X * X) (sin φ ^ 2) := by
    have xr : Rp 0 78 X (val X) := ⟨fX, .inr (by rw [eX]; exact h0), by rw [eX]; exact h.trans (by norm_num), by rw [sub_self, abs_zero]; positivity⟩
    have x := xr.mul xr le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    have e : val X * val X = φ ^ 2 := by rw [← eX, sq_abs, sq]
    rw [e] at x
    have := x.err
    rw [abs_of_nonneg (sq_nonneg φ)] at this
    refine ⟨x.fin, sq_nonneg _, .inr (le_trans ?_ σ2), (σ1.trans p2).trans (by norm_num), ?_⟩
    · norm_num at pl ⊢; linarith only [pl]
    · rw [abs_le] at this ⊢
      norm_num at this σ2 ⊢; constructor <;> linarith only [this.1, this.2, σ1, σ2, sq_nonneg φ]
  have hf : m < ν ^ 2 := by
    rw [← sq_abs]; refine i.m1.trans_lt (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hν 2)); norm_num
  obtain ⟨n0, a, b, -⟩ := hp.far hf
  have e : nR ν m = m / ν := ite_eq_left hf
  have o := hp.par.2.1
  rw [e] at o
  have hν1 : 2 ^ 24 ≤ |ν - 1| := by
    have := abs_sub_abs_le_abs_sub ν 1; rw [abs_one] at this; norm_num at this hν ⊢; linarith only [this, hν]
  have σl : 1 / 2 ^ 157 ≤ sin φ ^ 2 := le_trans (by norm_num at pl ⊢; linarith only [pl]) σ2
  have P : Ap 8192 140 (pP one (X * X) v mf) (1 - m / ν * sin φ ^ 2) := by
    have c2 := cc.mul cc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have os := o.mul xx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have r := (c2.mono (by norm_num : _ ≤ (2060 : ℝ)) (by norm_num : 64 + 64 ≤ 190)).add (os.mono (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    have e : cos φ * cos φ + (1 - m / ν) * sin φ ^ 2 = 1 - m / ν * sin φ ^ 2 := by linear_combination i.hC
    rw [e] at r
    have q : abs (m / ν * sin φ ^ 2) ≤ 1 / 2 := by
      have := mul_le_mul (show |m / ν| ≤ 2 by rw [abs_le]; constructor <;> linarith only [a, b, show (0 : ℝ) < 1 / 2 ^ 25 by positivity]) (σ1.trans p2) (sq_nonneg _) (by norm_num)
      rw [abs_mul, abs_of_nonneg (sq_nonneg (sin φ))]; exact this.trans (by norm_num)
    have q := abs_le.1 q
    exact (r.range (l := 140) (le_trans (by norm_num) (show (1 : ℝ) / 2 ≤ _ by linarith only [q.2])) (le_trans (show _ ≤ (2 : ℝ) by linarith only [q.1]) (by norm_num))).mono (by norm_num) le_rfl
  refine ⟨i, i.C0, i.hC, i.D0, D2, i.m0, i.m1, pow_pos i.S0 2, hp.νh, cc, DD, xx, hp.n1.1, o.mono le_rfl (by norm_num), P, ?_, b, le_trans (by norm_num) a, .inr ?_, fun t => ?_⟩
  · refine le_trans ?_ (mul_le_mul Dl c1 ?_ i.D0.le)
    · norm_num at p2 ⊢; nlinarith only [p2, pl]
    · norm_num at p2 ⊢; linarith only [p2]
  · rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) a : 0 < 1 - m / ν)]
    exact le_trans (by norm_num) (mul_le_mul hν1 a (by positivity) (abs_nonneg _))
  · rw [t, abs_one] at hν; norm_num at hν

/-- **`2^-78 ≤ |φ| ≤ 2^-26`, `|ν| ≥ 2^25`.** -/
theorem tn_err {v mf X : Binary64} (hp : PI ν m v mf) (fX : Fin64 X) (h0 : 1 / 2 ^ 78 ≤ |val X|) (h : |val X| ≤ 1 / 2 ^ 26) (hν : 2 ^ 25 ≤ |ν|) :
    Fin64 (tnD v mf X) ∧ (1 - ν * sin (val X) ^ 2 ≠ 0 →
      (ν ≤ 1 → |val (tnD v mf X) - incP ν m (val X)| ≤ 145 / 10 ^ 10 * |incP ν m (val X)| + 1 / 2 ^ 190) ∧
      (1 < ν → |val (tnD v mf X) - incP ν m (val X)| ≤ 3 / 10 ^ 9 * (|incP ν m (val X)| + gR ν m (val X)) + 1 / 2 ^ 190) ∧
      (1 < ν → cos (val X) ^ 2 ≤ 2 ^ 9 * (1 - ν * sin (val X) ^ 2) → |val (tnD v mf X) - incP ν m (val X)| ≤ 145 / 10 ^ 10 * |incP ν m (val X)| + 1 / 2 ^ 190)) := by
  obtain ⟨i, T⟩ := tin_tn hp fX rfl h0 h hν
  obtain ⟨fT, bT⟩ := tau_fin T
  have x := X_tiny i h hν
  unfold tnD
  have k1 := fun t : ν < 1 => (tauB_at T t).err
  have k2 := fun t : 1 < ν => tauB_lg T t
  clear T
  generalize tauB one one (X * X) (v - one) (pO v mf) (pP one (X * X) v mf) = τ at *
  generalize hφ : |val X| = φ at *
  have p0 : 0 < φ := lt_of_lt_of_le (by positivity) h0
  have h12 : φ ≤ 1 / 2 ^ 12 := h.trans (by norm_num)
  obtain ⟨-, s1, s2, c1, -⟩ := small p0 h12
  have p2 : φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ p0.le h 2).trans (by norm_num)
  have es : sin φ ^ 2 = sin (val X) ^ 2 := by rw [← hφ]; rcases abs_choice (val X) with t | t <;> rw [t]; rw [sin_neg, neg_sq]
  have as : |sin (val X)| = sin φ := by rw [← abs_of_pos i.S0]; exact ((sq_eq_sq_iff_abs_eq_abs _ _).1 es).symm
  have ec : cos φ = cos (val X) := by rw [← hφ, cos_abs]
  have S0 := i.S0
  have C0 := i.C0
  have D0 := i.D0
  have hs : |val X - sin (val X)| ≤ 1 / 2 ^ 42 * |sin (val X)| := by
    have k : |φ - sin φ| ≤ 1 / 2 ^ 42 * sin φ := by
      rw [abs_of_nonneg (by linarith only [s1])]
      have := mul_le_mul_of_nonneg_left p2 p0.le
      norm_num at this ⊢; linarith only [this, s2, p0]
    rw [as]
    rcases abs_choice (val X) with t | t
    · rw [show val X = φ by rw [← t, hφ]]; exact k
    · rw [show val X = -φ by rw [← hφ, t, neg_neg], sin_neg, show -φ - -sin φ = -(φ - sin φ) by ring, abs_neg]; exact k
  have go : ∀ {V e : ℝ}, |sin (val X)| * |val τ - V| ≤ e → _ := fun {V e} t =>
    smV_spec fX hs (Real.abs_sin_le_one _) fT (bT.trans (pow_le_pow_right₀ one_le_two (by norm_num))) t
  refine ⟨(go (V := 0) le_rfl).1, fun hw => ?_⟩
  have hw' : 1 - ν * sin φ ^ 2 ≠ 0 := by rw [es]; exact hw
  have νp : 0 < |ν| := lt_of_lt_of_le (by positivity) hν
  have n0 := abs_pos.1 νp
  have hN : m / ν < 1 := by
    have a : |m / ν| ≤ 1 / 2 ^ 25 := by rw [abs_div, abs_of_nonneg i.m0]; exact div_le_div₀ zero_le_one i.m1 (by positivity) hν
    linarith only [le_abs_self (m / ν), a, show (1 : ℝ) / 2 ^ 25 < 1 by norm_num]
  have e := piT i n0 hN hw'
  have T0 := T_nn (ν := ν) i hN
  have eG : gR ν m (val X) = sin φ / (|1 - ν * sin φ ^ 2| * dl m φ) := by
    rw [← gR_abs, hφ]; unfold gR; rw [abs_of_pos S0]
  have V1 : incP ν m φ = sin φ * (tR ν m (sin φ ^ 2) (cos φ) (dl m φ) - incX (m / ν) m φ / sin φ) := by rw [e]; field_simp
  have o := (odd_at (r := val X) (by rw [hφ]; exact i) hw (by rw [hφ]; exact V1)).1
  have ap : |incP ν m φ| = |incP ν m (val X)| := by rw [V1, o, abs_mul, abs_mul, as, abs_of_pos S0]
  have sp : ∀ {δ : ℝ}, |val τ - tR ν m (sin φ ^ 2) (cos φ) (dl m φ)| ≤ δ →
      |val (X * τ) - incP ν m (val X)| ≤ 101 / 100 * (sin φ * δ + |incX (m / ν) m φ|) + 1 / 2 ^ 41 * |incP ν m (val X)| + 1 / 2 ^ 200 := fun {δ} t => by
    rw [o]
    refine (go ?_).2.2
    rw [as]
    have a : |val τ - (tR ν m (sin φ ^ 2) (cos φ) (dl m φ) - incX (m / ν) m φ / sin φ)| ≤ δ + |incX (m / ν) m φ| / sin φ := by
      rw [show val τ - (tR ν m (sin φ ^ 2) (cos φ) (dl m φ) - incX (m / ν) m φ / sin φ) =
        val τ - tR ν m (sin φ ^ 2) (cos φ) (dl m φ) + incX (m / ν) m φ / sin φ by ring]
      refine (abs_add_le _ _).trans (add_le_add t ?_)
      rw [abs_div, abs_of_pos S0]
    refine (mul_le_mul_of_nonneg_left a S0.le).trans (le_of_eq ?_)
    field_simp
  have c200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 190 := by norm_num
  have q0 : 0 < 1 + |ν| * sin φ ^ 2 := by positivity
  have L0 : 0 ≤ sin φ / (1 + |ν| * sin φ ^ 2) := by positivity
  -- before the pole
  have lP : ν * sin φ ^ 2 < 1 → sin φ / (1 + |ν| * sin φ ^ 2) ≤ |incP ν m (val X)| := fun t => by
    rw [← ap]; exact (incP_ge i.toAng t (abs_nonneg ν) (neg_le_abs ν)).trans (le_abs_self _)
  have eT : sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) ≤ |incP ν m (val X)| + |incX (m / ν) m φ| := by
    rw [← ap]; linarith only [e, le_abs_self (incP ν m φ), le_abs_self (incX (m / ν) m φ)]
  have ST0 := mul_nonneg S0.le T0
  have P0 := abs_nonneg (incP ν m (val X))
  refine ⟨fun t => ?_, ?_⟩
  · have t' : ν < 1 := lt_of_le_of_ne t fun q => by rw [q, abs_one] at hν; norm_num at hν
    have l := lP (by
      have : ν ≤ 0 := by
        by_contra q
        rw [abs_of_pos (not_le.1 q)] at hν; norm_num at hν; linarith only [hν, t]
      linarith only [mul_nonneg (neg_nonneg.2 this) (sq_nonneg (sin φ))])
    have k := k1 t'
    rw [show arctan (bR ν m (sin φ ^ 2) / (dl m φ * cos φ)) / bR ν m (sin φ ^ 2) = tR ν m (sin φ ^ 2) (cos φ) (dl m φ) by
      unfold tR; rw [ite_eq_left t']] at k
    refine (sp k).trans ?_
    rw [mul_left_comm (sin φ)]
    generalize sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) = T at *
    norm_num at c200 x ⊢
    linarith only [c200, x, l, eT, ST0, P0, L0]
  · rw [← forall_and]
    intro t
    have k := k2 t hw'
    rw [show tL (bR ν m (sin φ ^ 2)) (dl m φ * cos φ) = tR ν m (sin φ ^ 2) (cos φ) (dl m φ) by unfold tR; rw [ite_eq_right t.not_gt, ite_eq_right t.ne']] at k
    have k := sp k
    have w0 := abs_pos.2 hw'
    have lG : sin φ / (1 + |ν| * sin φ ^ 2) ≤ gR ν m (val X) := by
      rw [eG]
      refine div_le_div_of_nonneg_left S0.le (mul_pos w0 D0) ?_
      have d1 : dl m φ ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg i.m0 (sq_nonneg (sin φ))])
      have d2 : |1 - ν * sin φ ^ 2| ≤ 1 + |ν| * sin φ ^ 2 := by
        refine (abs_sub _ _).trans ?_; rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg (sin φ))]
      exact (mul_le_mul d2 d1 D0.le q0.le).trans (mul_one _).le
    rw [show sin φ * (57000 / 2 ^ 52 * (tR ν m (sin φ ^ 2) (cos φ) (dl m φ) + cos φ / (|1 - ν * sin φ ^ 2| * dl m φ))) =
      57000 / 2 ^ 52 * (sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) + sin φ * cos φ / (|1 - ν * sin φ ^ 2| * dl m φ)) by ring] at k
    constructor
    · have g : sin φ * cos φ / (|1 - ν * sin φ ^ 2| * dl m φ) ≤ gR ν m (val X) := by
        rw [eG]; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right S0.le (cos_le_one φ)) (by positivity)
      refine k.trans ?_
      generalize sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) = T at *
      generalize sin φ * cos φ / (|1 - ν * sin φ ^ 2| * dl m φ) = K at *
      norm_num at c200 x ⊢
      linarith only [c200, x, lG, g, eT, ST0, P0, L0]
    · intro n
      rw [← ec, ← es] at n
      have wp : 0 < 1 - ν * sin φ ^ 2 := by have := pow_pos C0 2; linarith only [this, n]
      have l := lP (by linarith only [wp])
      have l' := (incP_ge i.toAng (by linarith only [wp] : ν * sin φ ^ 2 < 1) le_rfl (by linarith only [t])).trans (le_abs_self _)
      rw [zero_mul, add_zero, div_one, ap] at l'
      have DC : 99 / 100 ≤ dl m φ * cos φ := by
        have Dl : 1 - φ ^ 2 ≤ dl m φ := by
          have a := mul_le_mul i.m1 (pow_le_pow_left₀ S0.le s1 2) (sq_nonneg _) zero_le_one
          refine Real.le_sqrt_of_sq_le ?_
          norm_num at p2 ⊢; nlinarith only [a, p2, sq_nonneg (φ ^ 2), pow_pos p0 2]
        refine le_trans (by norm_num) (mul_le_mul (show 999 / 1000 ≤ _ from le_trans (by norm_num at p2 ⊢; linarith only [p2]) Dl)
          (show 999 / 1000 ≤ _ from le_trans (by norm_num at p2 ⊢; linarith only [p2]) c1) (by norm_num) D0.le)
      have g : sin φ * cos φ / (|1 - ν * sin φ ^ 2| * dl m φ) ≤ 2 ^ 9 * (100 / 99) * sin φ := by
        rw [abs_of_pos wp, div_le_iff₀ (mul_pos wp D0)]
        have a := mul_le_mul_of_nonneg_left n (mul_nonneg S0.le D0.le)
        have b := mul_le_mul_of_nonneg_left DC (mul_nonneg S0.le C0.le)
        norm_num at a ⊢
        linarith only [a, b]
      refine k.trans ?_
      generalize sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) = T at *
      generalize sin φ * cos φ / (|1 - ν * sin φ ^ 2| * dl m φ) = K at *
      norm_num at c200 x g ⊢
      linarith only [c200, x, l, l', g, eT, ST0, P0, L0]

end Mathri.Special.Ellint3.F32
