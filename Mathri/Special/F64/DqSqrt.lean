/-
The square root of a pair of `Mathri.Special.F64.Dq`.
-/
module

public import Mathri.Special.F64.DqHalf
public import Mathri.Special.F64.Dq
import Mathri.F64.Sqrt
import Mathri.Special.F64.NearU
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k j : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

/-- Two roots of nearby squares. -/
private theorem root_near {a c d : ℝ} (a0 : 0 ≤ a) (c0 : 0 < c) (h : |a * a - c * c| ≤ d * (c * c)) : |a - c| ≤ d * c := by
  have e : a * a - c * c = (a - c) * (a + c) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < a + c)] at h
  have h1 := mul_le_mul_of_nonneg_left (show c ≤ a + c by linarith only [a0]) (abs_nonneg (a - c))
  have h2 : |a - c| * c ≤ d * c * c := by linarith only [h, h1]
  exact le_of_mul_le_mul_right h2 c0

/-- The arithmetic of the root. -/
private theorem sqrt_real {x x2 X κ r s h L : ℝ} (X0 : 0 < X) (x0 : 0 < x) (hx2 : |x2| ≤ 1 / 2 ^ 48 * X)
    (hx : |x + x2 - X| ≤ κ * X) (hκ : κ ≤ 1 / 2 ^ 60) (κ0 : 0 ≤ κ) (hr : |r - √x| ≤ 9 / 8 / 2 ^ 53 * √x)
    (hs : |s - (x - r * r + x2)| ≤ 8 / 2 ^ 102 * x) (hh : |h - 1 / 2 / r| ≤ 9 / 8 / 2 ^ 53 * (1 / 2 / r))
    (hL : |L - s * h| ≤ 9 / 8 / 2 ^ 53 * |s * h| + 1 / 2 ^ 110 * √x) :
    |L| ≤ 1 / 2 ^ 48 * √X ∧ |r + L - √X| ≤ (κ / 2 + 32 / 2 ^ 100) * √X := by
  have R0 := Real.sqrt_pos.2 X0
  have q0 := Real.sqrt_pos.2 x0
  have hR := Real.mul_self_sqrt X0.le
  have hq := Real.mul_self_sqrt x0.le
  have kX : κ * X ≤ 1 / 2 ^ 60 * X := mul_le_mul_of_nonneg_right hκ X0.le
  have hx' := abs_le.1 hx
  have hx2' := abs_le.1 hx2
  have N0 : 0 < x + x2 := by linarith only [hx'.1, kX, X0]
  have M0 := Real.sqrt_pos.2 N0
  have hM := Real.mul_self_sqrt N0.le
  generalize √X = R at *
  generalize √x = q at *
  generalize √(x + x2) = M at *
  -- the roots of `x`, `x + x2`, `X`
  have qR : |q - R| ≤ 9 / 8 / 2 ^ 48 * R := by
    refine root_near q0.le R0 ?_
    rw [hq, hR, abs_le]; constructor <;> linarith only [hx'.1, hx'.2, hx2'.1, hx2'.2, kX, X0]
  have qR' := abs_le.1 qR
  have xX : X ≤ (1 + 1 / 2 ^ 40) * x := by linarith only [hx'.1, hx2'.2, kX, X0]
  have Mq : |M - q| ≤ 9 / 8 / 2 ^ 48 * q := by
    refine root_near M0.le q0 ?_
    rw [hq, hM, abs_le]; constructor <;> linarith only [hx2'.1, hx2'.2, xX, x0]
  have MR : |M - R| ≤ (κ / 2 + 1 / 2 ^ 100) * R := by
    have h0 : |M - R| ≤ κ * R := root_near M0.le R0 (by rw [hM, hR]; exact hx)
    have kR : κ * R ≤ 1 / 2 ^ 60 * R := mul_le_mul_of_nonneg_right hκ R0.le
    have a := abs_le.1 h0
    have e : (M - R) * (2 * R) = (x + x2 - X) - (M - R) * (M - R) := by rw [← hM, ← hR]; ring
    have h2 := congrArg abs e
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * R)] at h2
    have h3 := abs_sub (x + x2 - X) ((M - R) * (M - R))
    rw [abs_mul] at h3
    have h4 := mul_le_mul h0 h0 (abs_nonneg _) (by positivity)
    have h5 : κ * R * (κ * R) ≤ 1 / 2 ^ 100 * (R * R) := by
      rw [show κ * R * (κ * R) = κ * κ * (R * R) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (mul_le_mul hκ hκ κ0 (by positivity)).trans (by norm_num)
    have h6 : |M - R| * R ≤ (κ / 2 + 1 / 2 ^ 100) * R * R := by
      have p : 0 ≤ 1 / 2 ^ 100 * (R * R) := by positivity
      have hx4 : |x + x2 - X| ≤ κ * (R * R) := by rw [hR]; exact hx
      linarith only [h2, h3, h4, h5, hx4, p]
    exact le_of_mul_le_mul_right h6 R0
  have hr' := abs_le.1 hr
  have Mq' := abs_le.1 Mq
  have r0 : 0 < r := by linarith only [hr'.1, q0]
  have rM : |r - M| ≤ 5 / 4 / 2 ^ 48 * r := by
    rw [abs_le]; constructor <;> linarith only [hr'.1, hr'.2, Mq'.1, Mq'.2, q0]
  -- `s·h` against `(M² - r²)/(2r)`
  have e1 : r + (M * M - r * r) * (1 / 2 / r) - M = (r - M) * (r - M) * (1 / 2 / r) := by field_simp; ring
  have h2r : 0 < 1 / 2 / r := by positivity
  have rr : r * r * (1 / 2 / r) = r / 2 := by field_simp
  have b1 : |(r - M) * (r - M) * (1 / 2 / r)| ≤ 13 / 2 ^ 100 * r := by
    rw [abs_mul, abs_mul, abs_of_pos h2r]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul rM rM (abs_nonneg _) (by positivity)) h2r.le).trans ?_
    rw [show 5 / 4 / 2 ^ 48 * r * (5 / 4 / 2 ^ 48 * r) * (1 / 2 / r) = 5 / 4 / 2 ^ 48 * (5 / 4 / 2 ^ 48) * (r * r * (1 / 2 / r)) by ring, rr]
    linarith only [r0]
  have xr : x ≤ (1 + 1 / 2 ^ 40) * (r * r) := by
    rw [← hq]
    have : q ≤ (1 + 1 / 2 ^ 50) * r := by linarith only [hr'.1, q0]
    refine (mul_le_mul this this q0.le (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 50) * r * ((1 + 1 / 2 ^ 50) * r) = (1 + 1 / 2 ^ 50) * (1 + 1 / 2 ^ 50) * (r * r) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hs' : |s - (M * M - r * r)| ≤ 9 / 2 ^ 102 * (r * r) := by
    rw [hM, show s - (x + x2 - r * r) = s - (x - r * r + x2) by ring]
    have : 0 < r * r := by positivity
    linarith only [hs, xr, this]
  have MM : |(M * M - r * r) * (1 / 2 / r)| ≤ 11 / 8 / 2 ^ 48 * r := by
    have e : (M * M - r * r) * (1 / 2 / r) = (M - r) * ((M + r) * (1 / 2 / r)) := by ring
    have a := abs_le.1 rM
    have : (M + r) * (1 / 2 / r) ≤ 1 + 1 / 2 ^ 40 := by
      rw [show (M + r) * (1 / 2 / r) = (M + r) / (2 * r) by field_simp, div_le_iff₀ (by positivity)]; linarith only [a.1, r0]
    rw [e, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < (M + r) * (1 / 2 / r))]
    refine (mul_le_mul rM this (by positivity) (by positivity)).trans ?_
    linarith only [r0]
  have b2 : |s * (1 / 2 / r) - (M * M - r * r) * (1 / 2 / r)| ≤ 5 / 2 ^ 102 * r := by
    rw [← sub_mul, abs_mul, abs_of_pos h2r]
    refine (mul_le_mul_of_nonneg_right hs' h2r.le).trans ?_
    rw [mul_assoc, rr]; linarith only [r0]
  have b3 : |s * (1 / 2 / r)| ≤ 3 / 2 / 2 ^ 48 * r := by
    have := abs_sub_abs_le_abs_sub (s * (1 / 2 / r)) ((M * M - r * r) * (1 / 2 / r))
    linarith only [this, b2, MM, r0]
  have b4 : |s * h - s * (1 / 2 / r)| ≤ 9 / 8 / 2 ^ 53 * |s * (1 / 2 / r)| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos h2r]
    refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (le_of_eq (by ring))
  have b5 : |s * h| ≤ 7 / 4 / 2 ^ 48 * r := by
    have := abs_sub_abs_le_abs_sub (s * h) (s * (1 / 2 / r))
    linarith only [this, b4, b3, r0]
  have rR : r ≤ (1 + 1 / 2 ^ 40) * R := by linarith only [hr'.2, qR'.2, R0, q0]
  have qr : q ≤ 2 * r := by linarith only [hr'.1, q0]
  -- `|L|`, more sharply
  have MM2 : |(M * M - r * r) * (1 / 2 / r)| ≤ 5 / 8 / 2 ^ 48 * r := by
    have a := abs_le.1 hr
    have hx3 : |M * M - r * r| ≤ 19 / 16 / 2 ^ 48 * (r * r) := by
      have e : M * M - r * r = x2 + (q - r) * (q + r) := by rw [hM, ← hq]; ring
      have h1 : |(q - r) * (q + r)| ≤ 5 / 2 / 2 ^ 53 * (r * r) := by
        rw [abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < q + r)]
        have p1 : |r - q| ≤ 19 / 16 / 2 ^ 53 * r := by linarith only [hr, a.1, a.2, q0]
        have p2 : q + r ≤ (2 + 1 / 2 ^ 40) * r := by linarith only [a.1, a.2, q0]
        refine (mul_le_mul p1 p2 (by positivity) (by positivity)).trans ?_
        rw [show 19 / 16 / 2 ^ 53 * r * ((2 + 1 / 2 ^ 40) * r) = 19 / 16 / 2 ^ 53 * (2 + 1 / 2 ^ 40) * (r * r) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      rw [e]
      have p : 0 < r * r := by positivity
      linarith only [abs_add_le x2 ((q - r) * (q + r)), hx2, h1, xX, xr, p]
    rw [abs_mul, abs_of_pos h2r]
    refine (mul_le_mul_of_nonneg_right hx3 h2r.le).trans ?_
    rw [mul_assoc, rr]; linarith only [r0]
  have a1 := abs_le.1 hL
  have a2 := abs_le.1 b4
  have a3 := abs_le.1 b2
  have a4 := abs_le.1 b1
  have a5 := abs_le.1 MR
  have a6 := abs_le.1 MM2
  constructor
  · rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a6.1, a6.2, b3, b5, rR, qr, R0, r0]
  · rw [show (κ / 2 + 32 / 2 ^ 100) * R = (κ / 2 + 1 / 2 ^ 100) * R + 31 / 2 ^ 100 * R by ring, abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, e1, b3, b5, rR, qr, R0, r0]

/-- **The square root.** -/
theorem Pr.sqrt (b : Bool) (hp : Pr k (2 * n) p X) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 40) (hn : n ≤ 90) :
    Pr (k / 2 + 32) n (pSqrt b p) √X := by
  have X0 := hp.pos
  have R0 := Real.sqrt_pos.2 X0
  obtain ⟨x0, x1, x2⟩ := hp.head_bounds (hk.trans (by norm_num))
  obtain ⟨-, t2⟩ := pr_tiny hp (by omega)
  have tx : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 600 * val p.1 := by linarith only [t2, x2, X0]
  have q0 := Real.sqrt_pos.2 x0
  have hq := Real.mul_self_sqrt x0.le
  have x3 : val p.1 ≤ 64 := by linarith only [x1, hp.hi, X0]
  have x4 : (1 : ℝ) / 2 ^ 181 ≤ val p.1 := by
    have : (1 : ℝ) / 2 ^ 180 ≤ X := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))) hp.lo
    linarith only [this, x2, (by norm_num : (1 : ℝ) / 2 ^ 181 = 1 / 2 ^ 180 / 2)]
  have q1 : √(val p.1) ≤ 8 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [x3]
  have q2 : (1 : ℝ) / 2 ^ 91 ≤ √(val p.1) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact le_trans (by norm_num) x4
  have tq : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * √(val p.1) := by
    linarith only [q2, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * (1 / 2 ^ 91))]
  -- the root
  have fr := sqrt_fin hp.fh x0.le
  have er : |val (ExecFloat.Binary.sqrt p.1) - √(val p.1)| ≤ 9 / 8 / 2 ^ 53 * √(val p.1) := by
    rw [sqrt_val hp.fh x0.le]
    have := rerr √(val p.1)
    rw [abs_of_pos q0] at this
    linarith only [this, tq, q0]
  set r := ExecFloat.Binary.sqrt p.1 with hr
  have er' := abs_le.1 er
  have r0 : 0 < val r := by linarith only [er'.1, q0]
  have r1 : val r ≤ 9 := by linarith only [er'.2, q1, q0]
  have r2 : 1 / 2 ^ 92 ≤ val r := by linarith only [er'.1, q2, q0, (by norm_num : (1 : ℝ) / 2 ^ 92 = 1 / 2 ^ 91 / 2)]
  -- the residual
  have eR : |val p.1 - val r * val r| ≤ 3 / 2 ^ 53 * val p.1 := by
    have e : val p.1 - val r * val r = -((val r - √(val p.1)) * (val r + √(val p.1))) := by linear_combination -hq
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < val r + √(val p.1))]
    have p2 : val r + √(val p.1) ≤ (2 + 1 / 2 ^ 40) * √(val p.1) := by linarith only [er'.2, q0]
    refine (mul_le_mul er p2 (by positivity) (by positivity)).trans ?_
    rw [show 9 / 8 / 2 ^ 53 * √(val p.1) * ((2 + 1 / 2 ^ 40) * √(val p.1)) = 9 / 8 / 2 ^ 53 * (2 + 1 / 2 ^ 40) * (√(val p.1) * √(val p.1)) by ring, hq]
    exact mul_le_mul_of_nonneg_right (by norm_num) x0.le
  have r9 : |val r| ≤ 2 ^ 64 := by rw [abs_of_pos r0]; linarith only [r1, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)]
  obtain ⟨fR, hR⟩ := dq_res_ok b fr fr hp.fh r9 r9 x0 le_rfl x3 eR
    (by linarith only [x4, (by norm_num : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 181)])
  have a1 := abs_le.1 hR
  have a2 := abs_le.1 eR
  have l2 : |val p.2| ≤ 9 / 8 / 2 ^ 48 * val p.1 := by linarith only [hp.ln, x2, X0]
  have a3 := abs_le.1 l2
  have sb : |val (pRes b r r p.1) + val p.2| ≤ 40 / 2 ^ 53 * val p.1 := by
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, x0]
  obtain ⟨fs, -, es⟩ := op_add fR hp.fl (sb.trans (by linarith only [x3, x0, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)]))
  have a4 := abs_le.1 es
  have hs : |val (pRes b r r p.1 + p.2) - (val p.1 - val r * val r + val p.2)| ≤ 8 / 2 ^ 102 * val p.1 := by
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a4.1, a4.2, sb, tx, x0]
  -- the reciprocal
  obtain ⟨fh, vh⟩ := dq_half_ok
  have h2r : 0 < 1 / 2 / val r := by positivity
  have h3r : 1 / 2 / val r ≤ 2 ^ 92 := by
    rw [div_le_iff₀ r0]; linarith only [r2, (by norm_num : (2 : ℝ) ^ 92 * (1 / 2 ^ 92) = 1)]
  have h4r : 1 / 32 ≤ 1 / 2 / val r := by rw [le_div_iff₀ r0]; linarith only [r1]
  obtain ⟨fd, ed⟩ := op_quo fh fr r0.ne' (by rw [vh, abs_of_pos h2r]; linarith only [h3r, (by norm_num : (2 : ℝ) ^ 92 ≤ 2 ^ 1000)])
  rw [vh, abs_of_pos h2r] at ed
  have hd : |val (d64 0x3fe0000000000000 / r) - 1 / 2 / val r| ≤ 9 / 8 / 2 ^ 53 * (1 / 2 / val r) := by
    linarith only [ed, h4r, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 8 / 2 ^ 53 * (1 / 32))]
  set S := pRes b r r p.1 + p.2 with hS
  set h := d64 0x3fe0000000000000 / r with hh
  have Sh : |val S * val h| ≤ 1 := by
    have s1 : |val S| ≤ 1 / 2 ^ 40 * val p.1 := by
      have := abs_sub_abs_le_abs_sub (val S) (val (pRes b r r p.1) + val p.2)
      linarith only [this, es, sb, tx, x0]
    have h1 : |val h| ≤ 1 / val r := by
      have := abs_sub_abs_le_abs_sub (val h) (1 / 2 / val r)
      rw [abs_of_pos h2r] at this
      rw [show 1 / val r = 2 * (1 / 2 / val r) by ring]
      linarith only [this, hd, h2r]
    rw [abs_mul]
    refine (mul_le_mul s1 h1 (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one_div, div_le_one r0]
    have : val p.1 ≤ 8 * √(val p.1) := by nlinarith only [hq, q0, q1]
    linarith only [this, er'.1, q0]
  obtain ⟨fL, -, eL⟩ := op_mul fs fd (Sh.trans (by norm_num))
  obtain ⟨g1, g2⟩ := sqrt_real (κ := k / 2 ^ 100) X0 x0 hp.ln hp.err (by
      rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) (by positivity) er hs hd (L := val (S * h)) (by
      linarith only [eL, tq, q0, abs_nonneg (val S * val h)])
  refine ⟨fr, fL, ?_, ?_, g1, by rw [show (k / 2 + 32) / 2 ^ 100 = k / 2 ^ 100 / 2 + 32 / 2 ^ 100 by ring]; exact g2⟩
  · refine Real.le_sqrt_of_sq_le ?_
    rw [one_div, inv_pow, ← pow_mul, mul_comm n 2, ← one_div]; exact hp.lo
  · rw [Real.sqrt_le_left (by norm_num)]; linarith only [hp.hi]

end Mathri.Special.F64
