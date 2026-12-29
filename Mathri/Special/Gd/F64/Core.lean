/-
**The binary64 `gd` is faithful** (`gdF_spec`), with no axiom, around any kernel of `exp` that keeps its
promise (`Mathri.Sinh.ChKerGood`) and the core of the binary64 arctangent.

* `a < 2^-26`: `x` (`tiny_spec`);
* `a < 1/2`: `x + x³·P(x²)`, rounded once after an error of `2^-54·gd a` at most (`small_spec`);
* `1/2 ≤ a < 38`: `gd a = π/2 - 2·arctan(e^-a)`, with `e^-a` a pair within `2^-62` relatively
  (`expPair_spec`) and the arctangent within `2^-56` relatively (`Mathri.Atan.a64Ker_spec`), before the last
  rounding within `2^-55.4`, while `gd a ≥ 0.47` (`mid_spec`);
* from `38` on: `π/2` rounded to nearest, as `2·e^-38 < 2^-53` (`big_spec`).
-/
module

public import Mathri.Special.Gd.F64.Fn
public import Mathri.Special.Gd.F64.Spec
public import Mathri.Special.Gd.F64.Poly
public import Mathri.Atan.F64.P0.Core
public import Mathri.Sinh.F64.Spec
public import Mathri.Special.Logcosh.F64.Err
import Mathri.Atan.F64.SpecKer
import Mathri.Special.Sech.F64.Quot
import Mathri.Special.F64.NearU
import Mathri.Log1p.F64.P0.Spec
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Gd.F64

open Mathri.F64 Mathri.Real Mathri.Sinh Mathri.Exp2 Mathri.Atan Mathri.Special.Sech FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Logcosh.F64 (Near near_word near_add near_mul)

set_option exponentiation.threshold 2000

private theorem gd_neg (t : ℝ) : gd (-t) = -gd t := by
  unfold gd; rw [Real.sinh_neg, Real.arctan_neg]

/-- `gd a = π/2 - 2·arctan(e^-a)`. -/
theorem gd_exp {a : ℝ} (h : 0 ≤ a) : gd a = Real.pi / 2 - 2 * Real.arctan (Real.exp (-a)) := by
  set t := Real.exp (-a) with ht
  have t0 : 0 < t := Real.exp_pos _
  have t1 : t ≤ 1 := by rw [ht]; exact Real.exp_le_one_iff.2 (by linarith only [h])
  set θ := Real.arctan t with hθ
  have θ0 : 0 < θ := by rw [hθ]; exact Real.arctan_pos.2 t0
  have θ1 : θ ≤ Real.pi / 4 := by
    rw [hθ, ← Real.arctan_one]; exact Real.arctan_strictMono.monotone t1
  have tn : Real.tan (Real.pi / 2 - 2 * θ) = Real.sinh a := by
    rw [Real.tan_pi_div_two_sub, Real.tan_two_mul, hθ, Real.tan_arctan, inv_div, Real.sinh_eq,
      show Real.exp a = t⁻¹ by rw [ht, Real.exp_neg, inv_inv], ← ht]
    field_simp
  unfold gd
  rw [← tn, Real.arctan_tan]
  · linarith only [θ1, Real.pi_pos]
  · linarith only [θ0, Real.pi_pos]

/-- `gd` increases. -/
private theorem gd_mono {a b : ℝ} (h : a ≤ b) : gd a ≤ gd b :=
  Real.arctan_strictMono.monotone (Real.sinh_le_sinh.2 h)

/-- `q₀ ≤ P(s) ≤ 0` for `0 ≤ s ≤ 1/4`. -/
theorem Pc_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |pv Pc s| ≤ 16667 / 100000 := by
  have hs : |s| ≤ ((1 / 4 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have b := abs_pv_le hs Pc.tail.tail
  have c : pabs Pc.tail.tail (1 / 4) ≤ 5 / 100 := by decide +kernel
  have b' := b.trans ((Rat.cast_le (K := ℝ)).2 c)
  push_cast at b'
  have e : pv Pc s = (Data.q0 : ℝ) + s * ((Data.q1 : ℝ) + s * pv Pc.tail.tail s) := by
    simp only [Pc, List.tail, pv_cons]
  have q0 : (Data.q0 : ℝ) ≤ -(16666 / 100000) ∧ -(16667 / 100000) ≤ (Data.q0 : ℝ) := by
    norm_num [Data.q0]
  have q1 : 4 / 100 ≤ (Data.q1 : ℝ) ∧ (Data.q1 : ℝ) ≤ 5 / 100 := by norm_num [Data.q1]
  have m := mul_le_mul h1 b' (abs_nonneg _) (by norm_num)
  have ab : |s * pv Pc.tail.tail s| ≤ 1 / 4 * (5 / 100) := by rw [abs_mul, abs_of_nonneg h0]; exact m
  obtain ⟨l, r⟩ := abs_le.1 ab
  have t0 : 0 ≤ (Data.q1 : ℝ) + s * pv Pc.tail.tail s := by linarith only [l, q1.1]
  have t1 : (Data.q1 : ℝ) + s * pv Pc.tail.tail s ≤ 7 / 100 := by linarith only [r, q1.2]
  have u0 := mul_nonneg h0 t0
  have u1 := mul_le_mul h1 t1 t0 (by norm_num)
  rw [e, abs_le]; constructor <;> linarith only [u0, u1, q0.1, q0.2]

/-- `estP w (w·w)` against `P(a²)`, `w ≈ a² ≤ 1/4`. -/
theorem estP_spec {w w2 : Binary64} {s : ℝ} (hw : Near w s (1 / 4) (1 / 2 ^ 54))
    (hw2 : Near w2 (s ^ 2) (1 / 16) (1 / 2 ^ 55)) (hs0 : 0 ≤ s) :
    Near (estP w w2) (pv Pc s) (16667 / 100000) (8 / 10 / 2 ^ 53) := by
  have c0 := (near_word Data.q0_ok).mono (M' := 16667 / 100000) (e' := 0)
    (by norm_num [Data.q0, abs_of_neg]) le_rfl
  have c1 := (near_word Data.q1_ok).mono (M' := 5 / 100) (e' := 0)
    (by norm_num [Data.q1, abs_of_nonneg]) le_rfl
  have c2 := (near_word Data.q2_ok).mono (M' := 2 / 100) (e' := 0)
    (by norm_num [Data.q2, abs_of_neg]) le_rfl
  have c3 := (near_word Data.q3_ok).mono (M' := 1 / 100) (e' := 0)
    (by norm_num [Data.q3, abs_of_nonneg]) le_rfl
  have c4 := (near_word Data.q4_ok).mono (M' := 5 / 1000) (e' := 0)
    (by norm_num [Data.q4, abs_of_neg]) le_rfl
  have c5 := (near_word Data.q5_ok).mono (M' := 3 / 1000) (e' := 0)
    (by norm_num [Data.q5, abs_of_nonneg]) le_rfl
  have c6 := (near_word Data.q6_ok).mono (M' := 2 / 1000) (e' := 0)
    (by norm_num [Data.q6, abs_of_neg]) le_rfl
  have c7 := (near_word Data.q7_ok).mono (M' := 2 / 1000) (e' := 0)
    (by norm_num [Data.q7, abs_of_nonneg]) le_rfl
  have c8 := (near_word Data.q8_ok).mono (M' := 2 / 1000) (e' := 0)
    (by norm_num [Data.q8, abs_of_neg]) le_rfl
  have c9 := (near_word Data.q9_ok).mono (M' := 2 / 1000) (e' := 0)
    (by norm_num [Data.q9, abs_of_nonneg]) le_rfl
  have c10 := (near_word Data.q10_ok).mono (M' := 2 / 1000) (e' := 0)
    (by norm_num [Data.q10, abs_of_neg]) le_rfl
  have c11 := (near_word Data.q11_ok).mono (M' := 2 / 1000) (e' := 0)
    (by norm_num [Data.q11, abs_of_nonneg]) le_rfl
  have w4 := (near_mul hw2 hw2 (by norm_num) (by norm_num)).mono (M' := 1 / 256) (e' := 1 / 2 ^ 57)
    (by norm_num) (by norm_num)
  have t12 := (near_add c1 (near_mul hw c2 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 55 / 1000) (e' := 80 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t34 := (near_add c3 (near_mul hw c4 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 12 / 1000) (e' := 1 / 2 ^ 58) (by norm_num) (by norm_num)
  have t56 := (near_add c5 (near_mul hw c6 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 4 / 1000) (e' := 1 / 2 ^ 60) (by norm_num) (by norm_num)
  have t78 := (near_add c7 (near_mul hw c8 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 3 / 1000) (e' := 1 / 2 ^ 60) (by norm_num) (by norm_num)
  have t9a := (near_add c9 (near_mul hw c10 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 3 / 1000) (e' := 1 / 2 ^ 60) (by norm_num) (by norm_num)
  have t9b := (near_add t9a (near_mul hw2 c11 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 4 / 1000) (e' := 1 / 2 ^ 59) (by norm_num) (by norm_num)
  have u1 := (near_add t12 (near_mul hw2 t34 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 56 / 1000) (e' := 150 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have u2 := (near_add t56 (near_mul hw2 t78 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 5 / 1000) (e' := 1 / 2 ^ 59) (by norm_num) (by norm_num)
  have u3 := (near_add u2 (near_mul w4 t9b (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 6 / 1000) (e' := 1 / 2 ^ 58) (by norm_num) (by norm_num)
  have v1 := (near_add u1 (near_mul w4 u3 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 57 / 1000) (e' := 220 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have m := (near_mul hw v1 (by norm_num) (by norm_num)).mono
    (M' := 145 / 10000) (e' := 2 / 10 / 2 ^ 53) (by norm_num) (by norm_num)
  have r := (near_add c0 m (by norm_num)).mono
    (M' := 2 / 10) (e' := 4 / 10 / 2 ^ 53) (by norm_num) (by norm_num)
  have e : pv Pc s = (Data.q0 : ℝ) + s * (((Data.q1 + s * Data.q2) + s ^ 2 * (Data.q3 + s * Data.q4)) +
      s ^ 2 * s ^ 2 * (((Data.q5 + s * Data.q6) + s ^ 2 * (Data.q7 + s * Data.q8)) +
        s ^ 2 * s ^ 2 * ((Data.q9 + s * Data.q10) + s ^ 2 * Data.q11))) := by
    simp only [Pc, pv_cons, pv_nil]; ring
  refine ⟨r.1, ?_, Pc_le hs0 ((le_abs_self s).trans hw.2.2)⟩
  rw [e]; exact r.2.1.trans (by norm_num)

/-- **`|x| < 2^-26`**: `x`. -/
theorem tiny_spec {x : Binary64} (h : |val x| < 1 / 2 ^ 26) : |val x - gd (val x)| ≤ ulp (gd (val x)) := by
  have key : ∀ a : ℝ, 0 ≤ a → a < 1 / 2 ^ 26 → |a - gd a| ≤ ulp (gd a) := by
    intro a h0 h1
    have A := approx h0 (h1.le.trans (by norm_num))
    have s0 : 0 ≤ a ^ 2 := sq_nonneg a
    have s1 : a ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ h0 h1.le 2).trans (by norm_num)
    have p := Pc_le s0 (s1.trans (by norm_num))
    have q : |a ^ 3 * pv Pc (a ^ 2)| ≤ a * (1 / 2 ^ 52 * (16667 / 100000)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 3), show a ^ 3 = a * a ^ 2 by ring,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul s1 p (abs_nonneg _) (by positivity)) h0
    have d : |a - gd a| ≤ a * (52 / 100 / 2 ^ 53) := by
      have x1 := abs_le.1 A
      have x2 := abs_le.1 q
      rw [abs_le]; constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, h0]
    have low : a * (99 / 100) ≤ |gd a| := by
      have := abs_sub_abs_le_abs_sub a (gd a)
      rw [abs_of_nonneg h0] at this
      linarith only [this, d, h0]
    have u := ulp_ge (gd a)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
    linarith only [u, d, low, h0]
  rcases le_or_gt 0 (val x) with s | s
  · rw [abs_of_nonneg s] at h; exact key _ s h
  · rw [abs_of_neg s] at h
    have := key _ (neg_nonneg.2 s.le) h
    rwa [gd_neg, ulp_neg, show -val x - -gd (val x) = -(val x - gd (val x)) by ring, abs_neg] at this

/-- **`2^-26 ≤ |x| < 1/2`**. -/
theorem small_spec {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 26 ≤ |val x|) (h1 : |val x| < 1 / 2) :
    Fin64 (smallF x) ∧ |val (smallF x) - gd (val x)| ≤ ulp (gd (val x)) := by
  set a := val x with ha
  set b := |a| with hb
  have b0 : 0 < b := lt_of_lt_of_le (by norm_num) h0
  have s0 : 0 ≤ a ^ 2 := sq_nonneg a
  have sb : a ^ 2 = b ^ 2 := (sq_abs a).symm
  have s1 : a ^ 2 ≤ 1 / 4 := by rw [sb]; nlinarith only [b0, h1]
  have sl : 1 / 2 ^ 52 ≤ a ^ 2 := by
    rw [sb]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h0 2)
  have A : |gd a - (a + a ^ 3 * pv Pc (a ^ 2))| ≤ b / 2 ^ 56 := by
    rcases le_or_gt 0 a with s | s
    · have e : b = a := abs_of_nonneg s
      rw [e]; exact approx s (e ▸ h1.le)
    · have e : b = -a := abs_of_neg s
      have := approx (neg_nonneg.2 s.le) (e ▸ h1.le)
      rw [gd_neg, neg_sq, show (-a) ^ 3 = -a ^ 3 by ring, neg_mul] at this
      rw [e, show gd a - (a + a ^ 3 * pv Pc (a ^ 2)) =
        -(-gd a - (-a + -(a ^ 3 * pv Pc (a ^ 2)))) by ring, abs_neg]
      exact this
  have p := Pc_le s0 s1
  obtain ⟨fw, vw⟩ := mul_ok hx hx (by
    rw [← ha, ← pow_two, abs_of_nonneg s0]; exact s1.trans (by norm_num))
  rw [← ha, ← pow_two] at vw
  have rw1 := rn_err (a ^ 2)
  rw [← vw, abs_of_nonneg s0] at rw1
  have t200 : (1 : ℝ) / 2 ^ 200 ≤ a ^ 2 / 2 ^ 148 := by
    have := mul_le_mul_of_nonneg_right sl (show (0 : ℝ) ≤ 1 / 2 ^ 148 by positivity)
    refine le_trans (by norm_num) (this.trans_eq (by ring))
  have nw : Near (x * x) (a ^ 2) (1 / 4) (1 / 2 ^ 54) := by
    refine ⟨fw, rw1.trans ?_, by rw [abs_of_nonneg s0]; exact s1⟩
    have c : (1 : ℝ) / 4 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 54 := by norm_num
    linarith only [s1, c]
  have pw : |val (x * x)| ≤ a ^ 2 * (1 + 1 / 2 ^ 52) := by
    have k := abs_sub_abs_le_abs_sub (val (x * x)) (a ^ 2)
    rw [abs_of_nonneg s0] at k
    linarith only [k, rw1, t200, s0]
  obtain ⟨fw2, vw2⟩ := mul_ok fw fw (by
    refine (pm pw pw).trans (le_trans ?_ (show (1 : ℝ) ≤ 2 ^ 64 by norm_num))
    have := mul_le_mul_of_nonneg_right s1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by positivity)
    exact (mul_le_mul this this (by positivity) (by positivity)).trans (by norm_num))
  have nw2 : Near (x * x * (x * x)) ((a ^ 2) ^ 2) (1 / 16) (1 / 2 ^ 55) := by
    have h := near_mul (⟨fw, rw1.trans (le_rfl), le_of_eq (abs_of_nonneg s0)⟩ :
      Near (x * x) (a ^ 2) (a ^ 2) (a ^ 2 / 2 ^ 53 + 1 / 2 ^ 200))
      (⟨fw, rw1, le_of_eq (abs_of_nonneg s0)⟩ :
      Near (x * x) (a ^ 2) (a ^ 2) (a ^ 2 / 2 ^ 53 + 1 / 2 ^ 200))
      (by linarith only [s1]) (by linarith only [s1])
    have e0 : (a ^ 2 / 2 ^ 53 + 1 / 2 ^ 200) ≤ 1 / 4 / 2 ^ 53 + 1 / 2 ^ 200 := by
      linarith only [s1]
    have m2 := near_mul (⟨fw, rw1.trans e0, by rw [abs_of_nonneg s0]; exact s1⟩ :
      Near (x * x) (a ^ 2) (1 / 4) (1 / 4 / 2 ^ 53 + 1 / 2 ^ 200))
      (⟨fw, rw1.trans e0, by rw [abs_of_nonneg s0]; exact s1⟩ :
      Near (x * x) (a ^ 2) (1 / 4) (1 / 4 / 2 ^ 53 + 1 / 2 ^ 200)) (by norm_num) (by norm_num)
    rw [pow_two (a ^ 2)]
    exact m2.mono (by norm_num) (by norm_num)
  obtain ⟨fP, eP, mP⟩ := estP_spec nw nw2 s0
  set P := pv Pc (a ^ 2) with hP
  set Ph := val (estP (x * x) (x * x * (x * x))) with hPh
  set W := val (x * x) with hW
  have pPh : |Ph| ≤ 16668 / 100000 := by
    have := abs_sub_abs_le_abs_sub Ph P
    have c : (8 : ℝ) / 10 / 2 ^ 53 ≤ 1 / 100000 := by norm_num
    linarith only [this, eP, mP, c]
  have aa : |a| = b := rfl
  have b1 : b ≤ 1 := h1.le.trans (by norm_num)
  have m1 : |a * W| ≤ b * (a ^ 2 * (1 + 1 / 2 ^ 52)) := by
    rw [abs_mul, aa]; exact mul_le_mul_of_nonneg_left pw b0.le
  have s1' : a ^ 2 * (1 + 1 / 2 ^ 52) ≤ 251 / 1000 := by
    refine (mul_le_mul_of_nonneg_right s1 (by positivity)).trans (by norm_num)
  obtain ⟨fm, vm⟩ := mul_ok hx fw (by
    rw [← ha, ← hW]
    refine m1.trans ((mul_le_mul b1 s1' (by positivity) (by norm_num)).trans (by norm_num)))
  rw [← ha, ← hW] at vm
  have rm := rn_err (a * W)
  rw [← vm] at rm
  set M := val (x * (x * x)) with hM
  have b3 : b * a ^ 2 = |a ^ 3| := by
    rw [sb, abs_pow, aa]; ring
  have bl : 1 / 2 ^ 78 ≤ b * a ^ 2 := by
    refine le_trans (by norm_num) (mul_le_mul h0 sl (by norm_num) b0.le)
  have c0 : 0 ≤ b * a ^ 2 := mul_nonneg b0.le s0
  have t200b : (1 : ℝ) / 2 ^ 200 ≤ b * a ^ 2 / 2 ^ 122 := by
    have := mul_le_mul_of_nonneg_right bl (show (0 : ℝ) ≤ 1 / 2 ^ 122 by positivity)
    refine le_trans (by norm_num) (this.trans_eq (by ring))
  have mm : |M - a ^ 3| ≤ b * a ^ 2 * (2002 / 1000 / 2 ^ 53) := by
    have d : |a * W - a ^ 3| ≤ b * a ^ 2 * (10001 / 10000 / 2 ^ 53) := by
      rw [show a * W - a ^ 3 = a * (W - a ^ 2) by ring, abs_mul, aa, mul_assoc b]
      refine mul_le_mul_of_nonneg_left ?_ b0.le
      linarith only [rw1, t200, s0]
    have k : |a * W| ≤ b * a ^ 2 * (1 + 1 / 2 ^ 52) := by rw [mul_assoc]; exact m1
    have := abs_sub_le M (a * W) (a ^ 3)
    linarith only [this, rm, k, d, t200b, c0]
  have aM : |M| ≤ b * a ^ 2 * (10001 / 10000) := by
    have := abs_sub_abs_le_abs_sub M (a ^ 3)
    rw [← b3] at this
    linarith only [this, mm, c0]
  have mq : |M * Ph| ≤ b * a ^ 2 * (16672 / 100000) := by
    refine (pm aM pPh).trans ?_
    rw [mul_assoc (b * a ^ 2)]
    exact mul_le_mul_of_nonneg_left (by norm_num) c0
  have cb : b * a ^ 2 ≤ b / 4 := by
    have := mul_le_mul_of_nonneg_left s1 b0.le
    linarith only [this]
  obtain ⟨fq, vq⟩ := mul_ok fm fP (by
    rw [← hM, ← hPh]
    refine mq.trans (le_trans (mul_le_mul_of_nonneg_right cb (by positivity)) ?_)
    refine le_trans ?_ (show (1 : ℝ) ≤ 2 ^ 64 by norm_num)
    linarith only [b1])
  rw [← hM, ← hPh] at vq
  have rq := rn_err (M * Ph)
  rw [← vq] at rq
  set q := val (x * (x * x) * estP (x * x) (x * x * (x * x))) with hq
  have eq1 : |q - a ^ 3 * P| ≤ b * a ^ 2 * (132 / 100 / 2 ^ 53) := by
    have d1 : |(M - a ^ 3) * Ph| ≤ b * a ^ 2 * (2002 / 1000 / 2 ^ 53) * (16668 / 100000) := pm mm pPh
    have d2 : |a ^ 3 * (Ph - P)| ≤ b * a ^ 2 * (8 / 10 / 2 ^ 53) := pm (le_of_eq b3.symm) eP
    have x1 := abs_le.1 d1
    have x2 := abs_le.1 d2
    have x3 := abs_le.1 rq
    have x4 : |M * Ph| / 2 ^ 53 ≤ b * a ^ 2 * (16672 / 100000 / 2 ^ 53) := by linarith only [mq]
    have e : M * Ph - a ^ 3 * P = (M - a ^ 3) * Ph + a ^ 3 * (Ph - P) := by ring
    rw [abs_le]
    constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4, t200b, c0, e]
  have qa : |a ^ 3 * P| ≤ b * a ^ 2 * (16667 / 100000) := pm (le_of_eq b3.symm) mP
  have qb : |q| ≤ b * a ^ 2 * (16669 / 100000) := by
    have := abs_sub_abs_le_abs_sub q (a ^ 3 * P)
    linarith only [this, eq1, qa, c0]
  obtain ⟨fy, vy⟩ := add_ok hx fq (by
    rw [← ha, ← hq]
    refine (abs_add_le _ _).trans (le_trans (add_le_add (le_of_eq aa) qb) ?_)
    refine le_trans ?_ (show (2 : ℝ) ≤ 2 ^ 64 by norm_num)
    linarith only [b1, cb])
  rw [← ha, ← hq] at vy
  refine ⟨fy, ?_⟩
  change |val (x + x * (x * x) * estP (x * x) (x * x * (x * x))) - gd a| ≤ _
  rw [vy]
  refine Mathri.Log1p.rn_faith ?_
  have low : b * (95 / 100) ≤ |gd a| := by
    have h1 := abs_sub_abs_le_abs_sub a (gd a)
    have h2 := abs_sub_le a (a + a ^ 3 * P) (gd a)
    rw [abs_sub_comm (a + a ^ 3 * P) (gd a), show a - (a + a ^ 3 * P) = -(a ^ 3 * P) by ring,
      abs_neg] at h2
    rw [aa] at h1
    linarith only [h1, h2, A, qa, cb, b0]
  have x1 := abs_le.1 eq1
  have x2 := abs_le.1 A
  have x3 : b * a ^ 2 * (132 / 100 / 2 ^ 53) ≤ b * (33 / 100 / 2 ^ 53) := by linarith only [cb]
  have x4 : b * (92 / 100 / 2 ^ 54) ≤ |gd a| / 2 ^ 54 := by linarith only [low, b0]
  refine le_trans ?_ x4
  rw [abs_le]
  constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, x3, b0]

/-- The word of `2^ie` from the word `sb`. -/
private theorem scaleOne {sb : BitVec 64} {ie : ℤ}
    (hsb : (sb >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52)) (h1 : -1000 ≤ ie) (h2 : ie ≤ 1000) :
    Fin64 (scaleF (d64 wOne64) sb) ∧ val (scaleF (d64 wOne64) sb) = 2 ^ ie := by
  obtain ⟨fh, vh⟩ := Mathri.F64.wOne64_spec
  have e : val (d64 wOne64) * 2 ^ ie = 2 ^ ie := by rw [vh, one_mul]
  unfold scaleF
  rw [hsb]
  obtain ⟨f, v⟩ := scale_word fh ie
    (by rw [vh]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    (by rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by omega))
    (by rw [e]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega))
  exact ⟨f, by rw [v, e]⟩

/-- `e^-a` as a pair, within `2^-62` relatively. -/
theorem expPair_spec {ker : Ker64} (hK : ChKerGood ker) {A : Binary64} (fa : Fin64 A)
    (h0 : 0 ≤ val A) (h1 : val A < 38) :
    Fin64 (expPair ker A).1 ∧ Fin64 (expPair ker A).2 ∧
      |val (expPair ker A).1 + val (expPair ker A).2 - Real.exp (-val A)| ≤
        Real.exp (-val A) / 2 ^ 62 ∧
      |val (expPair ker A).2| ≤ |val (expPair ker A).1| / 2 ^ 52 := by
  set a := val A with ha
  have l0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have l2 := chLog2_gt
  have kn := hK _ (neg_fin fa) (by rw [val_neg fa, ← ha]; nlinarith only [h1, l2])
    (by rw [val_neg fa, ← ha]; nlinarith only [h0, l0])
  rw [val_neg fa, neg_div, ← ha] at kn
  obtain ⟨ie, k1, k2, hsb, fth, ffl, herr, hfl⟩ := kn
  obtain ⟨hT1, hT2, hX⟩ := e64T k1 k2
  have X1 : 0 ≤ a / Real.log 2 := div_nonneg h0 l0.le
  have X2 : a / Real.log 2 ≤ 55 := by
    rw [div_le_iff₀ l0]; linarith only [h1, l2]
  have ie1 : -100 ≤ ie := by
    have : (-100 : ℝ) < ie := by linarith only [k1, X2]
    have : (-100 : ℤ) < ie := by exact_mod_cast this
    omega
  have ie2 : ie ≤ 1 := by
    have : (ie : ℝ) < 1 := by linarith only [k2, X1]
    have : ie < 1 := by exact_mod_cast this
    omega
  obtain ⟨fq, vq⟩ := scaleOne hsb (by omega) (by omega)
  have eexp : (2 : ℝ) ^ (-(a / Real.log 2)) = Real.exp (-a) := by
    rw [Mathri.Real.exp_eq_two_rpow, neg_div]
  set T := (2 : ℝ) ^ (-(a / Real.log 2) - ie) with hT
  have qT : Real.exp (-a) = T * 2 ^ ie := by rw [← eexp]; exact hX
  unfold expPair
  simp only
  set r := ker (-A) with hr
  set Q := scaleF (d64 wOne64) r.2.2 with hQ
  have th := abs_le.1 herr
  have fl := abs_le.1 hfl
  obtain ⟨fP, vP⟩ := chMulExact fth fq vq (by linarith only [th.1, fl.2, hT1])
    (by linarith only [th.2, fl.1, hT2]) (by omega) (by omega)
  have q0 := two_zpow_pos ie
  have q1 : (2 : ℝ) ^ ie ≤ 2 := by
    exact (zpow_le_zpow_right₀ (by norm_num) ie2).trans (by norm_num)
  have ql : 1 / 2 ^ 100 ≤ (2 : ℝ) ^ ie := by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) ie1)
    norm_num
  obtain ⟨fF, eF, -⟩ := rn_mul ffl fq (A := 1) (B := 2)
    (by linarith only [hfl, hT2]) (by rw [vq, abs_of_pos q0]; exact q1) (by norm_num)
  replace eF := weaken_η eF
  rw [vq] at eF
  set F := val (r.2.1 * Q) with hF
  have Fm : |val r.2.1 * 2 ^ ie| ≤ T * 2 ^ ie / 2 ^ 12 := by
    rw [abs_mul, abs_of_pos q0]
    exact (mul_le_mul_of_nonneg_right hfl q0.le).trans_eq (by ring)
  have E0 : 0 < Real.exp (-a) := Real.exp_pos _
  have El : 1 / 2 ^ 101 ≤ Real.exp (-a) := by
    rw [qT]; exact le_trans (by norm_num) (mul_le_mul hT1 ql (by norm_num) (le_trans (by norm_num) hT1))
  have eF' : |F - val r.2.1 * 2 ^ ie| ≤ Real.exp (-a) / 2 ^ 64 := by
    refine eF.trans ?_
    rw [← qT] at Fm
    have m : |val r.2.1 * 2 ^ ie| / 9007199254740992 ≤ Real.exp (-a) / 2 ^ 65 := by
      linarith only [Fm]
    have t : (1 : ℝ) / 2 ^ 200 ≤ Real.exp (-a) / 2 ^ 99 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right El (by positivity))
      norm_num
    linarith only [m, t, E0]
  have bP : val (r.1 * Q) = val r.1 * 2 ^ ie := vP
  have main : |val (r.1 * Q) + val r.2.1 * 2 ^ ie - Real.exp (-a)| ≤ 44 / 2 ^ 69 * Real.exp (-a) := by
    rw [bP, qT, show val r.1 * 2 ^ ie + val r.2.1 * 2 ^ ie - T * 2 ^ ie =
      (val r.1 + val r.2.1 - T) * 2 ^ ie by ring, abs_mul, abs_of_pos q0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right herr q0.le
  have sum : |val (r.1 * Q) + F - Real.exp (-a)| ≤ Real.exp (-a) / 2 ^ 62 := by
    have x1 := abs_le.1 main
    have x2 := abs_le.1 eF'
    rw [abs_le]; constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, E0]
  have Fb : |F| ≤ Real.exp (-a) / 2 ^ 11 := by
    have := abs_sub_abs_le_abs_sub F (val r.2.1 * 2 ^ ie)
    rw [← qT] at Fm
    linarith only [this, Fm, eF', E0]
  have Pb : Real.exp (-a) * (99 / 100) ≤ val (r.1 * Q) ∧ val (r.1 * Q) ≤ Real.exp (-a) * (101 / 100) := by
    have x1 := abs_le.1 sum
    have x2 := abs_le.1 Fb
    constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, E0]
  have P0 : 0 < val (r.1 * Q) := lt_of_lt_of_le (mul_pos E0 (by norm_num)) Pb.1
  have E1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
  obtain ⟨f1, f2, e1, e2⟩ := f2sF_spec fP fF
    (by rw [abs_of_pos P0]; refine le_trans Pb.2 (le_trans (mul_le_mul_of_nonneg_right E1
          (by norm_num)) (by norm_num)))
    (by rw [abs_of_pos P0]; linarith only [Fb, Pb.1, E0])
  refine ⟨f1, f2, ?_, e2⟩
  rw [e1]; exact sum

/-- **`1/2 ≤ a < 38`**. -/
theorem mid_spec {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ} (hI : A64Inst W c3 c5 c7 c9 c11 c13 d)
    {ker : Ker64} (hK : ChKerGood ker) {A : Binary64} (fa : Fin64 A) (h0 : 1 / 2 ≤ val A)
    (h1 : val A < 38) :
    Fin64 (midF W ker A) ∧ |val (midF W ker A) - gd (val A)| ≤ ulp (gd (val A)) := by
  set a := val A with ha
  have a0 : 0 ≤ a := le_trans (by norm_num) h0
  obtain ⟨fh, fl, hs, hl⟩ := expPair_spec hK fa a0 h1
  rw [← ha] at hs
  set E := Real.exp (-a) with hE
  have E0 : 0 < E := Real.exp_pos _
  have El : 1 / 2 ^ 55 ≤ E := by
    have : E = (Real.exp a)⁻¹ := Real.exp_neg a
    rw [this, one_div]
    refine inv_anti₀ (Real.exp_pos a) ((Real.exp_le_exp.2 h1.le).trans ?_)
    rw [show (38 : ℝ) = ((38 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 38) (by norm_num)
  have Eh : E ≤ 6066 / 10000 := by
    have : E ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith only [h0])
    refine this.trans ?_
    rw [Real.exp_neg]
    have u := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at u
    exact (inv_anti₀ (by norm_num) u).trans (by norm_num)
  unfold midF
  generalize expPair ker A = p at *
  obtain ⟨qh, ql⟩ := p
  simp only at fh fl hs hl ⊢
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have ab : |val ql| ≤ |val qh| / 2 ^ 52 := hl
  have qh0 : 0 < val qh := by
    have k := abs_le.1 ab
    by_contra hc
    rw [abs_of_nonpos (not_lt.1 hc)] at k
    linarith only [k.2, s1, E0, not_lt.1 hc]
  rw [abs_of_pos qh0] at ab
  have k := abs_le.1 ab
  have qhE : E * (999 / 1000) ≤ val qh ∧ val qh ≤ E * (1001 / 1000) := by
    constructor <;> linarith only [s1, s2, k.1, k.2, E0, qh0]
  obtain ⟨fH, fL, H0, H1, Lb, ker_e⟩ := a64Ker_spec hI fh fl
    (le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right El (by norm_num))) qhE.1)
    (le_trans qhE.2 (le_trans (mul_le_mul_of_nonneg_right Eh (by norm_num)) (by norm_num)))
    (ab.trans (div_le_div_of_nonneg_left qh0.le (by positivity) (by norm_num)))
  generalize a64Ker W qh ql = k at *
  obtain ⟨H, L⟩ := k
  simp only at fH fL H0 H1 Lb ker_e ⊢
  set T := Real.arctan E with hT
  have T0 : 0 < T := Real.arctan_pos.2 E0
  -- the arctangent moves no more than its argument
  have lip : ∀ u v : ℝ, |Real.arctan u - Real.arctan v| ≤ |u - v| := by
    intro u v
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.arctan) (s := Set.univ)
      (C := 1) (fun x _ => Real.differentiableAt_arctan x) (fun x _ => by
        rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [div_le_one (by positivity)]; linarith only [sq_nonneg x]) convex_univ
      (Set.mem_univ v) (Set.mem_univ u)
    simpa using this
  have dT : |Real.arctan (val qh + val ql) - T| ≤ E / 2 ^ 62 := (lip _ _).trans hs
  have TE : E * (73 / 100) ≤ T := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan E0.le)
    rw [le_div_iff₀ (by positivity)]
    have : E ^ 2 ≤ (6066 / 10000) ^ 2 := pow_le_pow_left₀ E0.le Eh 2
    have := mul_le_mul_of_nonneg_left this E0.le
    linarith only [this, E0]
  have Th : T ≤ 546 / 1000 := by
    have m : T ≤ Real.arctan (6066 / 10000) := Real.arctan_strictMono.monotone Eh
    refine m.trans ?_
    have := Mathri.Real.atan_series_err (h := 6066 / 10000) (by norm_num [abs_of_pos]) 8
    have x := (abs_le.1 this).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at x
    norm_num [abs_of_pos] at x
    linarith only [x]
  have qlb : |val ql| ≤ E / 2 ^ 51 := ab.trans (by linarith only [qhE.2, E0])
  have sumb : |val H + val L - T| ≤ T * (104 / 100 / 2 ^ 56) := by
    have h1 := abs_le.1 ker_e
    have h2 := abs_le.1 dT
    have h3 : E / 2 ^ 62 ≤ T * (14 / 10 / 2 ^ 62) := by linarith only [TE, E0]
    have h4 : Real.arctan (val qh + val ql) ≤ T * (1001 / 1000) := by
      linarith only [h2.2, h3, T0]
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3, h4, T0]
  have Lb' : |val L| ≤ 96 / 10000 := by
    refine Lb.trans ?_
    linarith only [qhE.2, Eh]
  have Hb : val H ≤ 556 / 1000 := by
    have h1 := (abs_le.1 sumb).2
    have h2 := (abs_le.1 Lb').1
    linarith only [h1, h2, Th, T0]
  -- the combination
  obtain ⟨fc, fcl, pc1, pc2, pc3, pc4⟩ := sp64_PI2_ok
  unfold combF
  simp only
  set Ph := val (d64 wPI2h) with hPh
  set Pl := val (d64 wPI2l) with hPl
  have dH : OnGrid (val H + val H) := by
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fH
    refine ⟨m, e + 1, by rw [hv, zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩
  have dL : OnGrid (val L + val L) := by
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fL
    refine ⟨m, e + 1, by rw [hv, zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩
  obtain ⟨fD, vD⟩ := add_ex fH fH dH (by
    rw [abs_of_nonneg (by linarith only [H0])]; linarith only [Hb])
  obtain ⟨fM, vM⟩ := add_ex fL fL dL (by
    have := abs_add_le (val L) (val L); linarith only [this, Lb'])
  have fn : Fin64 (-(H + H)) := neg_fin fD
  have vn : val (-(H + H)) = -(val H + val H) := by rw [val_neg fD, vD]
  obtain ⟨g1, g2, e1, e2⟩ := f2sF_spec fc fn
    (by rw [← hPh, abs_of_pos (lt_of_lt_of_le (by norm_num) pc1)]; exact pc2.trans (by norm_num))
    (by
      rw [← hPh, vn, abs_neg, abs_of_nonneg (by linarith only [H0]),
        abs_of_pos (lt_of_lt_of_le (by norm_num) pc1)]
      linarith only [Hb, pc1])
  rw [vn, ← hPh] at e1
  generalize f2sF (d64 wPI2h, -(H + H)) = c at *
  obtain ⟨c1, c2⟩ := c
  simp only at g1 g2 e1 e2 ⊢
  have c1b : |val c1| ≤ 16 / 10 := by
    have k := abs_le.1 e2
    have Pb : Ph ≤ 1571 / 1000 := by rw [hPh, sp64_PI2h.2]; norm_num
    have low : 1 / 4 ≤ val c1 + val c2 := by rw [e1]; linarith only [Hb, pc1]
    have up : val c1 + val c2 ≤ 1571 / 1000 := by rw [e1]; linarith only [H0, Pb]
    rcases le_or_gt 0 (val c1) with s | s
    · rw [abs_of_nonneg s] at k ⊢
      linarith only [k.1, up]
    · rw [abs_of_neg s] at k
      linarith only [k.2, low, s]
  have c2b : |val c2| ≤ 16 / 10 / 2 ^ 52 := e2.trans (by linarith only [c1b])
  have PlM : |Pl - (val L + val L)| ≤ 2 / 100 := by
    have := abs_sub Pl (val L + val L)
    have := abs_add_le (val L) (val L)
    have c : (1 : ℝ) / 2 ^ 52 ≤ 1 / 10000 := by norm_num
    linarith only [this, ‹|Pl - (val L + val L)| ≤ |Pl| + |val L + val L|›, Lb', pc3, c]
  obtain ⟨fm, vm⟩ := sub_ok fcl fM (by rw [vM, ← hPl]; exact PlM.trans (by norm_num))
  rw [vM, ← hPl] at vm
  have rm := rn_err (Pl - (val L + val L))
  rw [← vm] at rm
  set m := val (d64 wPI2l - (L + L)) with hm
  have mb : |m| ≤ 21 / 1000 := by
    have := abs_sub_abs_le_abs_sub m (Pl - (val L + val L))
    have c : (2 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 1000 := by norm_num
    linarith only [this, rm, PlM, c]
  have s2m : |val c2 + m| ≤ 22 / 1000 := by
    have := abs_add_le (val c2) m
    have c : (16 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    linarith only [this, c2b, mb, c]
  obtain ⟨fn2, vn2⟩ := add_ok g2 fm (by rw [← hm]; exact s2m.trans (by norm_num))
  rw [← hm] at vn2
  have rn2 := rn_err (val c2 + m)
  rw [← vn2] at rn2
  set n := val (c2 + (d64 wPI2l - (L + L))) with hn
  have nb : |n| ≤ 23 / 1000 := by
    have := abs_sub_abs_le_abs_sub n (val c2 + m)
    have c : (22 : ℝ) / 1000 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 1000 := by norm_num
    linarith only [this, rn2, s2m, c]
  obtain ⟨fy, vy⟩ := add_ok g1 fn2 (by
    rw [← hn]; exact (abs_add_le _ _).trans ((add_le_add c1b nb).trans (by norm_num)))
  rw [← hn] at vy
  refine ⟨fy, ?_⟩
  rw [vy]
  have g : gd a = Real.pi / 2 - 2 * T := gd_exp a0
  refine Mathri.Log1p.rn_faith ?_
  have low : 47 / 100 ≤ gd a := by
    refine le_trans ?_ (gd_mono h0)
    have A := approx (a := 1 / 2) (by norm_num) le_rfl
    have p := Pc_le (s := (1 / 2) ^ 2) (by positivity) (by norm_num)
    have q : |(1 / 2 : ℝ) ^ 3 * pv Pc ((1 / 2) ^ 2)| ≤ (1 / 2) ^ 3 * (16667 / 100000) :=
      pm (le_of_eq (abs_of_pos (by norm_num))) p
    have x1 := (abs_le.1 A).1
    have x2 := (abs_le.1 q).1
    linarith only [x1, x2]
  rw [abs_of_nonneg (le_trans (by norm_num) low)]
  have x1 := abs_le.1 sumb
  have x2 := abs_le.1 pc4
  have x3 := abs_le.1 rm
  have x4 := abs_le.1 rn2
  have x5 : |Pl - (val L + val L)| / 2 ^ 53 ≤ 2 / 100 / 2 ^ 53 :=
    div_le_div_of_nonneg_right PlM (by positivity)
  have x6 : |val c2 + m| / 2 ^ 53 ≤ 22 / 1000 / 2 ^ 53 := div_le_div_of_nonneg_right s2m (by positivity)
  have x7 : (47 : ℝ) / 100 / 2 ^ 54 ≤ gd a / 2 ^ 54 := div_le_div_of_nonneg_right low (by positivity)
  have x8 : T * (104 / 100 / 2 ^ 56) ≤ 546 / 1000 * (104 / 100 / 2 ^ 56) :=
    mul_le_mul_of_nonneg_right Th (by positivity)
  have num : 2 * (546 / 1000 * (104 / 100 / 2 ^ 56)) + 2 / 100 / 2 ^ 53 + 22 / 1000 / 2 ^ 53 +
      2 / 2 ^ 200 + 1 / 2 ^ 90 ≤ (47 : ℝ) / 100 / 2 ^ 54 := by norm_num
  rw [abs_le]
  constructor <;>
    linarith only [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4.1, x4.2, x5, x6, x7, x8, num, e1, g]

/-- From `38` on: `π/2` rounded to nearest. -/
theorem big_spec {a : ℝ} (h0 : 38 ≤ a) :
    Fin64 (d64 wPI2h) ∧ |val (d64 wPI2h) - gd a| ≤ ulp (gd a) := by
  obtain ⟨fc, -, -, -, -, pc4⟩ := sp64_PI2_ok
  refine ⟨fc, ?_⟩
  have a0 : 0 ≤ a := le_trans (by norm_num) h0
  have g := gd_exp a0
  set E := Real.exp (-a) with hE
  have E0 : 0 < E := Real.exp_pos _
  have Eh : E ≤ 1 / 2 ^ 54 := by
    have : E = (Real.exp a)⁻¹ := Real.exp_neg a
    rw [this, one_div]
    refine inv_anti₀ (by positivity) (le_trans ?_ (Real.exp_le_exp.2 h0))
    rw [show (38 : ℝ) = ((38 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 38)
  have T1 : Real.arctan E ≤ E := Real.arctan_le_self E0.le
  have T0 : 0 ≤ Real.arctan E := (Real.arctan_pos.2 E0).le
  have low : 1 ≤ gd a := by
    have := Real.pi_gt_three
    have c : (1 : ℝ) / 2 ^ 54 ≤ 1 / 10 := by norm_num
    linarith only [g, this, T1, Eh, c]
  have u := ulp_ge_pow (v := gd a) (E := 0) (by rw [zpow_zero, abs_of_nonneg (le_trans (by norm_num) low)]; exact low)
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at u
  refine le_trans ?_ u
  have hl : val (d64 wPI2l) ≤ 62 / 10 / 10 ^ 17 ∧ 0 ≤ val (d64 wPI2l) := by
    rw [sp64_PI2l.2]; norm_num
  have x := abs_le.1 pc4
  have num : 62 / 10 / 10 ^ 17 + 1 / 2 ^ 90 + 2 * (1 / 2 ^ 54) ≤ (1 : ℝ) / 2 ^ 52 := by norm_num
  rw [abs_le]; constructor <;> linarith only [x.1, x.2, hl.1, hl.2, g, T0, T1, Eh, num]

private theorem abs_word (x : Binary64) : d64 (absW x).toNat = ExecFloat.Binary.abs x :=
  Mathri.F64.absW_eq x

/-- **The binary64 `gd` is faithful.** -/
theorem gdF_spec {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ} (hI : A64Inst W c3 c5 c7 c9 c11 c13 d)
    {ker : Ker64} (hK : ChKerGood ker) : Spec64 (gdF W ker) 0 := by
  have wH : wordAbs wHalfG = 1 / 2 := by unfold wordAbs wHalfG; norm_num
  have wT : wordAbs wTinyG = 1 / 2 ^ 26 := by unfold wordAbs wTinyG; norm_num
  have wB : wordAbs wBigG = 38 := by unfold wordAbs wBigG; norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have hfl := sp64_fin_lt hx
    have c1 := word_cmp hx (c := wHalfG) (by decide)
    have c2 := word_cmp hx (c := wTinyG) (by decide)
    have c3 := word_cmp hx (c := wBigG) (by decide)
    rw [wH] at c1; rw [wT] at c2; rw [wB] at c3
    unfold gdF
    simp only [sp64_absW]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wHalfG
    · rw [ite_eq_left h1]
      by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyG
      · rw [ite_eq_left h2, zpow_zero, one_mul]; exact ⟨hx, tiny_spec (c2.1 h2)⟩
      · rw [ite_eq_right h2, zpow_zero, one_mul]
        exact small_spec hx ((le_of_eq wT.symm).trans (word_ge hx (by decide) h2)) (c1.1 h1)
    · rw [ite_eq_right h1]
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
        unfold wHalfG at h1; omega
      obtain ⟨fa, -, va, vx⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa va
      have half := word_ge hx (c := wHalfG) (by decide) h1
      rw [wH, vx, ← va] at half
      by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBigG
      · rw [ite_eq_left h3]
        have up := c3.1 h3
        rw [vx, ← va] at up
        obtain ⟨f, e⟩ := mid_spec hI hK fa half up
        rw [va] at e
        exact sp64_odd gd_neg hx hn f e
      · have h4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000001 := by omega
        rw [ite_eq_right h3, ite_eq_left h4]
        have lo := word_ge hx (c := wBigG) (by decide) h3
        rw [wB, vx] at lo
        obtain ⟨f, e⟩ := big_spec lo
        exact sp64_odd gd_neg hx hn f e
  · unfold gdF
    have h := sp64_nan_word hx
    simp only [sp64_absW]
    rw [ite_eq_right (by unfold wHalfG; omega), ite_eq_right (by unfold wBigG; omega), ite_eq_right (by omega)]
    exact hx
  · have w : ExecFloat.Binary.toNatBits inf64 % 2 ^ 63 = 0x7ff0000000000000 := by decide +kernel
    unfold gdF
    rw [sp64_absW, w, ite_eq_right (by unfold wHalfG; omega), ite_eq_right (by unfold wBigG; omega),
      ite_eq_left (by omega)]
    decide +kernel
  · have w : ExecFloat.Binary.toNatBits ninf64 % 2 ^ 63 = 0x7ff0000000000000 := by decide +kernel
    unfold gdF
    rw [sp64_absW, w, ite_eq_right (by unfold wHalfG; omega), ite_eq_right (by unfold wBigG; omega),
      ite_eq_left (by omega)]
    decide +kernel
  · have w : ExecFloat.Binary.toNatBits zero64 % 2 ^ 63 = 0 := by decide +kernel
    unfold gdF
    rw [sp64_absW, w, ite_eq_left (by unfold wHalfG; omega), ite_eq_left (by unfold wTinyG; omega)]
  · have w : ExecFloat.Binary.toNatBits (d64 0x8000000000000000) % 2 ^ 63 = 0 := by decide +kernel
    unfold gdF
    rw [sp64_absW, w, ite_eq_left (by unfold wHalfG; omega), ite_eq_left (by unfold wTinyG; omega)]

end Mathri.Special.Gd.F64
