/-
The second step of `n^(-1/3)` (`cbS`): from a double `y` with `|1 - y³·n| ≤ 7e-8`, `r = 1 - y³·n` in pairs is exact to `2^-76`, and
`y + y·r·(1/3 + 2r/9)` leaves an error of `14/81·r³`: the pair is within `2^-73` relatively (`cbS_ok`).
-/
module

public import Mathri.Special.BesselN.F64.PairRel
import Mathri.Special.BesselN.F64.LomErr
import Mathri.F64.Quick
import Mathri.Special.F64.Wp
import Mathri.F64.FastSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- `1 - y³·n`. -/
def cbR (b : Bool) (n y : Binary64) : Binary64 :=
  let y2 := prdD b y y
  let y3 := prdD b y2.1 y
  let w := prdD b y3.1 n
  word 0x3ff0000000000000 - w.1 - maD b (maD b y2.2 y y3.2) n w.2

def cbS (b : Bool) (n y : Binary64) : Binary64 × Binary64 :=
  let r := cbR b n y
  fastD y (y * r * maD b (word 0x3fcc71c71c71c71c) r (word 0x3fd5555555555555))

/-! ## The second step on reals -/

/-- `y³·n = 1 - r`. -/
private theorem root_real {y n Y r : ℝ} (y0 : 0 < y) (Y0 : 0 < Y) (hY : Y ^ 3 * n = 1) (hr : y ^ 3 * n = 1 - r) (h : |r| ≤ 7 / 10 ^ 8) :
    |y * (1 + r / 3 + 2 * r ^ 2 / 9) - Y| ≤ Y / 2 ^ 73 * (57 / 100) := by
  obtain ⟨r0, r1⟩ := abs_le.1 h
  have r2 := sq_nonneg r
  obtain ⟨z, hz⟩ : ∃ z, z = y * (1 + r / 3 + 2 * r ^ 2 / 9) / Y := ⟨_, rfl⟩
  have q0 : 0 < 1 + r / 3 + 2 * r ^ 2 / 9 := by linarith only [r0, r2]
  have z0 : 0 < z := by rw [hz]; positivity
  have e : y * (1 + r / 3 + 2 * r ^ 2 / 9) = z * Y := by rw [hz]; field_simp
  have z3 : z ^ 3 = (1 - r) * (1 + r / 3 + 2 * r ^ 2 / 9) ^ 3 := by
    have h1 : z ^ 3 * (Y ^ 3 * n) = y ^ 3 * n * (1 + r / 3 + 2 * r ^ 2 / 9) ^ 3 := by
      have := congrArg (· ^ 3 * n) e
      simp only [mul_pow] at this
      linear_combination -this
    rwa [hY, mul_one, hr] at h1
  have d : z ^ 3 - 1 = r ^ 3 * (-(14 / 27) - r * (7 / 27 + r * (14 / 81 + r * (28 / 729 + r * (8 / 729))))) := by rw [z3]; ring
  have c3 : |r ^ 3| ≤ 343 / 10 ^ 24 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) h 3).trans (by norm_num)
  have m : ∀ {a B : ℝ}, |a| ≤ B → |r * a| ≤ B := fun {a B} ha => by
    rw [abs_mul]; exact (mul_le_mul (h.trans (by norm_num : (7 : ℝ) / 10 ^ 8 ≤ 1)) ha (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
  have a1 : |r * (8 / 729)| ≤ 1 := m (by norm_num [abs_of_pos])
  have a2 : |28 / 729 + r * (8 / 729)| ≤ 2 := (abs_add_le _ _).trans (by linarith only [a1, show |(28 / 729 : ℝ)| ≤ 1 by norm_num [abs_of_pos]])
  have a3 : |14 / 81 + r * (28 / 729 + r * (8 / 729))| ≤ 3 := (abs_add_le _ _).trans (by linarith only [m a2, show |(14 / 81 : ℝ)| ≤ 1 by norm_num [abs_of_pos]])
  have a4 : |7 / 27 + r * (14 / 81 + r * (28 / 729 + r * (8 / 729)))| ≤ 4 := (abs_add_le _ _).trans (by linarith only [m a3, show |(7 / 27 : ℝ)| ≤ 1 by norm_num [abs_of_pos]])
  have a5 : |r * (7 / 27 + r * (14 / 81 + r * (28 / 729 + r * (8 / 729))))| ≤ 1 / 10 ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul h a4 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have k : |z ^ 3 - 1| ≤ 343 / 10 ^ 24 * (52 / 100) := by
    rw [d, abs_mul]
    refine mul_le_mul c3 ?_ (abs_nonneg _) (by norm_num)
    obtain ⟨u, v⟩ := abs_le.1 a5
    rw [abs_le]; constructor <;> linarith only [u, v]
  have z1 : 999 / 1000 ≤ z := by
    by_contra hc
    have := pow_lt_pow_left₀ (not_le.1 hc) z0.le (by norm_num : (3 : ℕ) ≠ 0)
    have k := (abs_le.1 k).1
    norm_num at this k
    linarith only [this, k]
  have w : 299 / 100 ≤ z ^ 2 + z + 1 := by have := pow_le_pow_left₀ (by norm_num) z1 2; norm_num at this; linarith only [this, z1]
  have f : |z - 1| ≤ 1 / 2 ^ 73 * (57 / 100) := by
    have a : |z - 1| * (z ^ 2 + z + 1) = |z ^ 3 - 1| := by
      rw [show z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) by ring, abs_mul, abs_of_pos (by linarith only [w] : 0 < z ^ 2 + z + 1)]
    have b := mul_le_mul_of_nonneg_left w (abs_nonneg (z - 1))
    norm_num at k ⊢
    linarith only [a, b, k]
  rw [e, show z * Y - Y = (z - 1) * Y by ring, abs_mul, abs_of_pos Y0]
  have := mul_le_mul_of_nonneg_right f Y0.le
  linarith only [this]

/-! ## The second step on doubles -/

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (word w) ∧ val (word w) = q := of_decodes h

private theorem c1 : Fin64 (word 0x3ff0000000000000) ∧ val (word 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := cst (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem c29 : Fin64 (word 0x3fcc71c71c71c71c) ∧ |val (word 0x3fcc71c71c71c71c) - 2 / 9| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := cst (w := 0x3fcc71c71c71c71c) (q := 8006399337547548 / 2 ^ 55) (by decide +kernel)
  exact ⟨f, by rw [v, abs_le]; norm_num⟩

private theorem c13 : Fin64 (word 0x3fd5555555555555) ∧ |val (word 0x3fd5555555555555) - 1 / 3| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := cst (w := 0x3fd5555555555555) (q := 6004799503160661 / 2 ^ 54) (by decide +kernel)
  exact ⟨f, by rw [v, abs_le]; norm_num⟩

/-- `r`, from the errors of the pairs: `a = y²`, `c = a.1·y`, `w = c.1·n`. -/
private theorem res_real {y n a1 a2 c1 c2 w1 w2 q3 e3 q e s r T : ℝ} (y0 : 0 < y) (hT : T = y ^ 3) (n0 : 0 < n) (nT : T * n ≤ 11 / 10) (y1 : y ≤ 1) (n1 : n ≤ 2 ^ 31)
    (h1 : |a1 + a2 - y * y| ≤ 1 / 2 ^ 300) (h2 : |a2 * y| ≤ T / 2 ^ 53 + 1 / 2 ^ 299) (h3 : |c1 + c2 - a1 * y| ≤ 1 / 2 ^ 300)
    (h4 : |c2| ≤ T * (1 + 1 / 2 ^ 50) / 2 ^ 53 + 1 / 2 ^ 290) (h5 : |w1 + w2 - c1 * n| ≤ 1 / 2 ^ 300) (h6 : |w2| ≤ 6 / 5 / 2 ^ 53)
    (h7 : |q3 - a2 * y| ≤ 1 / 2 ^ 53 * |a2 * y| + 1 / 2 ^ 1000) (h8 : |e3 - (q3 + c2)| ≤ 1 / 2 ^ 53 * |q3 + c2| + 1 / 2 ^ 1000)
    (h9 : |q - e3 * n| ≤ 1 / 2 ^ 53 * |e3 * n| + 1 / 2 ^ 1000) (h10 : |e - (q + w2)| ≤ 1 / 2 ^ 53 * |q + w2| + 1 / 2 ^ 1000)
    (h11 : s = 1 - w1) (h12 : |r - (s - e)| ≤ 1 / 2 ^ 53 * |s - e| + 1 / 2 ^ 1000) (hr : |1 - T * n| ≤ 69 / 10 ^ 9 + 1 / 2 ^ 45) :
    |r - (1 - T * n)| ≤ 1 / 2 ^ 76 := by
  have t1 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 31 ≤ 1 / 2 ^ 200 := by norm_num
  have N : ∀ {a B : ℝ}, |a| ≤ B → |a * n| ≤ B * n := fun {a B} h => by rw [abs_mul, abs_of_pos n0]; exact mul_le_mul_of_nonneg_right h n0.le
  have ns : ∀ {c : ℝ}, 0 ≤ c → c * n ≤ c * 2 ^ 31 := fun h => mul_le_mul_of_nonneg_left n1 h
  have s1 := ns (c := 1 / 2 ^ 1000) (by positivity)
  have s2 := ns (c := 1 / 2 ^ 290) (by positivity)
  have b1 : |(a1 + a2 - y * y) * y| ≤ 1 / 2 ^ 300 := by
    rw [abs_mul, abs_of_pos y0]; exact (mul_le_mul h1 y1 y0.le (by positivity)).trans (by rw [mul_one])
  have B1 := N b1
  have B3 := N h3
  have B2 := N h2
  have B4 := N h4
  have B7 := N h7
  have k1 := (abs_add_le (q3 - a2 * y) (a2 * y)).trans (add_le_add_left h7 _)
  rw [sub_add_cancel] at k1
  have K1 := (N (abs_add_le q3 c2 |>.trans (add_le_add_left k1 _))) |>.trans (le_refl _)
  have B8 := N h8
  have e8 : |q3 + c2| * n = |(q3 + c2) * n| := by rw [abs_mul, abs_of_pos n0]
  have e2 : |a2 * y| * n = |a2 * y * n| := by rw [abs_mul (a2 * y), abs_of_pos n0]
  have e4 : |c2| * n = |c2 * n| := by rw [abs_mul c2, abs_of_pos n0]
  have k2 := abs_add_le (e3 * n - (q3 + c2) * n) ((q3 + c2) * n)
  rw [sub_add_cancel, ← sub_mul] at k2
  have k3 := abs_add_le (q - e3 * n) (e3 * n)
  rw [sub_add_cancel] at k3
  have k4 := abs_add_le q w2
  have K1' : |(q3 + c2) * n| ≤ 23 / 10 / 2 ^ 53 := by linarith only [K1, B2, B4, e2, e4, nT, s1, s2, t1, n0]
  have K7 : |(q3 - a2 * y) * n| ≤ 12 / 10 / 2 ^ 106 := by linarith only [B7, B2, e2, nT, s1, s2, t1, n0]
  have K8 : |(e3 - (q3 + c2)) * n| ≤ 24 / 10 / 2 ^ 106 := by linarith only [B8, K1', e8, s1, t1]
  have K9 : |e3 * n| ≤ 24 / 10 / 2 ^ 53 := by linarith only [k2, K8, K1']
  have s0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have K9' : |q - e3 * n| ≤ 25 / 10 / 2 ^ 106 := by linarith only [h9, K9, s0]
  have K10 : |e - (q + w2)| ≤ 4 / 2 ^ 106 := by linarith only [h10, k3, k4, K9', K9, h6, s0]
  obtain ⟨u1, v1⟩ := abs_le.1 B1
  obtain ⟨u3, v3⟩ := abs_le.1 B3
  obtain ⟨u5, v5⟩ := abs_le.1 h5
  obtain ⟨u7, v7⟩ := abs_le.1 K7
  obtain ⟨u8, v8⟩ := abs_le.1 K8
  obtain ⟨u9, v9⟩ := abs_le.1 K9'
  obtain ⟨u10, v10⟩ := abs_le.1 K10
  have E : |(s - e) - (1 - T * n)| ≤ 11 / 2 ^ 106 := by
    rw [show s - e - (1 - T * n) = -(e - (q + w2)) - (q - e3 * n) - (e3 - (q3 + c2)) * n - (q3 - a2 * y) * n - (w1 + w2 - c1 * n) - (c1 + c2 - a1 * y) * n -
      (a1 + a2 - y * y) * y * n by rw [h11, hT]; ring, abs_le]
    constructor <;> linarith only [u1, u3, u5, u7, u8, u9, u10, v1, v3, v5, v7, v8, v9, v10, s2, n0]
  have k5 := abs_add_le (s - e - (1 - T * n)) (1 - T * n)
  rw [sub_add_cancel] at k5
  have k6 := abs_add_le (r - (s - e)) (s - e - (1 - T * n))
  rw [sub_add_sub_cancel] at k6
  norm_num at E hr s0 h12 k5 k6 ⊢
  linarith only [k5, k6, E, hr, h12, s0]

/-- The factor `1/3 + 2/9·r` and the products. -/
private theorem fac_real {y r a c g m t d : ℝ} (y0 : 0 < y) (ha : |a - 2 / 9| ≤ 1 / 2 ^ 54) (hc : |c - 1 / 3| ≤ 1 / 2 ^ 54) (hr : |r| ≤ 7 / 10 ^ 8)
    (y1 : 1 / 2 ^ 12 ≤ y) (h1 : |m - a * r| ≤ 1 / 2 ^ 53 * |a * r| + 1 / 2 ^ 1000) (h2 : |g - (m + c)| ≤ 1 / 2 ^ 53 * |m + c| + 1 / 2 ^ 1000)
    (h3 : |t - y * r| ≤ 1 / 2 ^ 53 * |y * r| + 1 / 2 ^ 1000) (h4 : |d - t * g| ≤ 1 / 2 ^ 53 * |t * g| + 1 / 2 ^ 1000) :
    |d - y * (r / 3 + 2 * r ^ 2 / 9)| ≤ y / 2 ^ 76 * (94 / 100) := by
  have s0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  have a1 : |a| ≤ 1 / 4 := by obtain ⟨u, v⟩ := abs_le.1 ha; rw [abs_le]; constructor <;> linarith only [u, v]
  have c1 : |c| ≤ 34 / 100 := by obtain ⟨u, v⟩ := abs_le.1 hc; rw [abs_le]; constructor <;> linarith only [u, v]
  have b1 := mul_le' a1 hr
  have b2 := mul_le' ha hr
  have M : |m - 2 / 9 * r| ≤ 1 / 2 ^ 75 := by
    have := abs_add_le (m - a * r) ((a - 2 / 9) * r)
    rw [show m - a * r + (a - 2 / 9) * r = m - 2 / 9 * r by ring] at this
    norm_num at this h1 b1 b2 s0 ⊢; linarith only [this, h1, b1, b2, s0]
  have G : |g - (1 / 3 + 2 / 9 * r)| ≤ 17 / 10 / 2 ^ 54 := by
    have k := abs_add_le (m - 2 / 9 * r) (2 / 9 * r + c)
    have k' := abs_add_le (2 / 9 * r) c
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 9)] at k'
    rw [show m - 2 / 9 * r + (2 / 9 * r + c) = m + c by ring] at k
    have := tri3 h2 M hc
    rw [show g - (m + c) + (m - 2 / 9 * r) + (c - 1 / 3) = g - (1 / 3 + 2 / 9 * r) by ring] at this
    linarith only [this, k, k', M, c1, hr, s0]
  have G1 : |g| ≤ 334 / 1000 := by
    obtain ⟨u, v⟩ := abs_le.1 G; obtain ⟨u', v'⟩ := abs_le.1 hr
    rw [abs_le]; constructor <;> linarith only [u, v, u', v']
  have yr : |y * r| ≤ y * (7 / 10 ^ 8) := by rw [abs_mul, abs_of_pos y0]; exact mul_le_mul_of_nonneg_left hr y0.le
  have T1 : |t - y * r| ≤ y * (8 / 10 ^ 8 / 2 ^ 53) := by linarith only [h3, yr, y1, s0]
  have T2 : |t| ≤ y * (71 / 10 ^ 9) := by
    have := abs_add_le (t - y * r) (y * r); rw [sub_add_cancel] at this; linarith only [this, T1, yr, y0]
  have p1 := mul_le' T1 G1
  have p2 := mul_le' yr G
  have p3 := mul_le' T2 G1
  have := tri3 h4 p1 p2
  rw [show d - t * g + (t - y * r) * g + y * r * (g - (1 / 3 + 2 / 9 * r)) = d - y * (r / 3 + 2 * r ^ 2 / 9) by ring] at this
  linarith only [this, p3, y1, y0, s0]

/-- **The second step.** -/
theorem cbS_ok (b : Bool) {n y : Binary64} (fn : Fin64 n) (fy : Fin64 y) (n0 : 16 ≤ val n) (n1 : val n ≤ 2 ^ 31) (y0 : 1 / 2 ^ 12 ≤ val y) (y1 : val y ≤ 1 / 2)
    {Y : ℝ} (Y0 : 0 < Y) (hY : Y ^ 3 * val n = 1) (hr : |1 - val y ^ 3 * val n| ≤ 69 / 10 ^ 9 + 1 / 2 ^ 45) : Rb (cbS b n y) Y (1 / 2 ^ 73) (1 / 2 ^ 280) := by
  have y0' : 0 < val y := lt_of_lt_of_le (by positivity) y0
  have n0' : 0 < val n := lt_of_lt_of_le (by norm_num) n0
  have ay := abs_of_pos y0'
  have an := abs_of_pos n0'
  have T0 : 0 < val y ^ 3 := by positivity
  obtain ⟨g1, g2⟩ := abs_le.1 hr
  have nT0 : 9 / 10 ≤ val y ^ 3 * val n := by norm_num at g1 g2 ⊢; linarith only [g1, g2]
  have nT : val y ^ 3 * val n ≤ 11 / 10 := by norm_num at g1 g2 ⊢; linarith only [g1, g2]
  have T1 : 1 / 2 ^ 34 ≤ val y ^ 3 := by
    have := mul_le_mul_of_nonneg_left n1 T0.le
    norm_num at this ⊢; linarith only [this, nT0]
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := by norm_num
  have big9 : (2 : ℝ) ^ 40 ≤ 2 ^ 900 := by norm_num
  have s0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  have y21 : val y * val y ≤ 1 / 4 := (mul_le_mul y1 y1 y0'.le (by norm_num)).trans (by norm_num)
  -- the products
  have p2 := prd_err b fy fy (le_of_eq ay) (le_of_eq ay) (by linarith only [y1]) (by linarith only [y1])
  have h2 := p2.h
  have p3 := prd_err b p2.fh fy h2 (le_of_eq ay) (by norm_num at s0 ⊢; linarith only [y21, s0]) (by linarith only [y1])
  have T3 : (val y * val y + val y * val y / 2 ^ 53 + 1 / 2 ^ 1000) * val y ≤ val y ^ 3 * (1 + 1 / 2 ^ 51) := by
    have a := mul_le_mul_of_nonneg_left y1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
    norm_num at a s0 T1 ⊢; linarith only [a, s0, T1]
  have tT : val y ^ 3 ≤ 1 / 8 := by have := pow_le_pow_left₀ y0'.le y1 3; norm_num at this ⊢; exact this
  have H3 : |val (prdD b (prdD b y y).1 y).1| ≤ val y ^ 3 * (1 + 1 / 2 ^ 50) := p3.h.trans (by linarith only [T3, T1, s0])
  have L3 : |val (prdD b (prdD b y y).1 y).2| ≤ val y ^ 3 * (1 + 1 / 2 ^ 50) / 2 ^ 53 + 1 / 2 ^ 290 := p3.l.trans (by
    have : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 290 := by norm_num
    linarith only [T3, T0, this])
  have p4 := prd_err b p3.fh fn H3 (le_of_eq an) (by norm_num at tT ⊢; linarith only [tT]) (by linarith only [n1])
  have W : val y ^ 3 * (1 + 1 / 2 ^ 50) * val n ≤ 111 / 100 := by
    have := mul_le_mul_of_nonneg_right nT (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 50)
    norm_num at this ⊢; linarith only [this]
  have L4 : |val (prdD b (prdD b (prdD b y y).1 y).1 n).2| ≤ 6 / 5 / 2 ^ 53 := p4.l.trans (by
    have : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 290 := by norm_num
    norm_num at this W ⊢; linarith only [this, W])
  have yy : |val (prdD b y y).2 * val y| ≤ val y ^ 3 / 2 ^ 53 + 1 / 2 ^ 299 := by
    rw [abs_mul, ay]
    have := mul_le_mul_of_nonneg_right p2.l y0'.le
    have k := mul_le_mul_of_nonneg_left (y1.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 299)
    linarith only [this, k]
  -- the sums
  have s1 : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨s1, s2, s3⟩ := s1
  have C2 : |val (prdD b (prdD b y y).1 y).2| ≤ 1 := by norm_num at L3 s1 ⊢; linarith only [L3, tT, s1]
  have yy1 : |val (prdD b y y).2 * val y| ≤ 1 := by norm_num at s2 yy ⊢; linarith only [tT, s2, yy]
  have m3 := maD_ok b p2.fl fy p3.fl yy1 C2 (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  unfold cbS cbR
  dsimp only
  set a := prdD b y y
  set c := prdD b a.1 y
  set w := prdD b c.1 n
  set e3 := maD b a.2 y c.2
  obtain ⟨fe3, q3, h7, h8⟩ := m3
  have e3' : |val e3| ≤ 4 := by
    have k1 := abs_add_le (q3 - val a.2 * val y) (val a.2 * val y)
    have k2 := abs_add_le q3 (val c.2)
    have k3 := abs_add_le (val e3 - (q3 + val c.2)) (q3 + val c.2)
    rw [sub_add_cancel] at k1 k3
    norm_num at h7 h8 yy s0 s2 k1 k2 k3 ⊢
    linarith only [k1, k2, k3, h7, h8, yy, C2, tT, s0, s2]
  have m4 := maD_ok b fe3 fn p4.fl (mul_le' e3' (an.le.trans n1)) (L4.trans (by norm_num : _ ≤ (1 : ℝ))) (by norm_num) (one_le_pow₀ (by norm_num))
  set e := maD b e3 n w.2
  obtain ⟨fe, q, h9, h10⟩ := m4
  have ns : ∀ {c : ℝ}, 0 ≤ c → c * val n ≤ c * 2 ^ 31 := fun h => mul_le_mul_of_nonneg_left n1 h
  have N : ∀ {a B : ℝ}, |a| ≤ B → |a * val n| ≤ B * val n := fun {a B} h => by rw [abs_mul, an]; exact mul_le_mul_of_nonneg_right h n0'.le
  have W1 : |val w.1 - 1| ≤ 1 / 4 := by
    have b1 : |(val a.1 + val a.2 - val y * val y) * val y| ≤ 1 / 2 ^ 300 := by
      rw [abs_mul, ay]; exact (mul_le_mul p2.e (y1.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) y0'.le (by positivity)).trans (by rw [mul_one])
    have B1 := N b1; have B2 := N p3.e; have B3 := N yy; have B4 := N L3
    have t1 := ns (c := 1 / 2 ^ 300) (by positivity); have t2 := ns (c := 1 / 2 ^ 299) (by positivity); have t3 := ns (c := 1 / 2 ^ 290) (by positivity)
    have z : (1 : ℝ) / 2 ^ 300 * 2 ^ 31 ≤ 1 / 2 ^ 60 ∧ (1 : ℝ) / 2 ^ 299 * 2 ^ 31 ≤ 1 / 2 ^ 60 ∧ (1 : ℝ) / 2 ^ 290 * 2 ^ 31 ≤ 1 / 2 ^ 60 ∧ (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 60 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
    obtain ⟨z1, z2, z3, z4⟩ := z
    have E : val w.1 - 1 = (val w.1 + val w.2 - val c.1 * val n) - val w.2 + (val c.1 + val c.2 - val a.1 * val y) * val n - val c.2 * val n +
      (val a.1 + val a.2 - val y * val y) * val y * val n - val a.2 * val y * val n - (1 - val y ^ 3 * val n) := by ring
    have P := p4.e
    rw [E, abs_le]
    obtain ⟨u1, v1⟩ := abs_le.1 B1; obtain ⟨u2, v2⟩ := abs_le.1 B2; obtain ⟨u3, v3⟩ := abs_le.1 B3; obtain ⟨u4, v4⟩ := abs_le.1 B4
    obtain ⟨u5, v5⟩ := abs_le.1 P; obtain ⟨u6, v6⟩ := abs_le.1 L4
    constructor <;> linarith only [u1, v1, u2, v2, u3, v3, u4, v4, u5, v5, u6, v6, g1, g2, t1, t2, t3, z1, z2, z3, z4, nT]
  obtain ⟨w1, w1'⟩ := abs_le.1 W1
  obtain ⟨f1, v1⟩ := c1
  obtain ⟨fs, vs, -⟩ := op_sub f1 p4.fh (by rw [v1, abs_sub_comm]; exact W1.trans (le_trans (by norm_num) big))
  rw [sterbenz (onGrid_val f1) (onGrid_val p4.fh) (by rw [v1]; linarith only [w1]) (by rw [v1]; linarith only [w1']), v1] at vs
  set s := word 0x3ff0000000000000 - w.1
  have E' : |val e| ≤ 1 := by
    have K : |val e3 * val n| ≤ 1 / 2 := by
      have k1 := abs_add_le (q3 - val a.2 * val y) (val a.2 * val y)
      have k2 := abs_add_le q3 (val c.2)
      have k3 := abs_add_le (val e3 - (q3 + val c.2)) (q3 + val c.2)
      rw [sub_add_cancel] at k1 k3
      have k4 : |val e3| ≤ 5 / 2 ^ 53 * val y ^ 3 + 1 / 2 ^ 280 := by
        have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 290 ∧ (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 290 ∧ (1 : ℝ) / 2 ^ 290 = 1 / 2 ^ 280 / 1024 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
        linarith only [k1, k2, k3, h7, h8, yy, L3, this.1, this.2.1, this.2.2, T0]
      have k5 := N k4
      have k6 := ns (c := 1 / 2 ^ 280) (by positivity)
      have k7 : (1 : ℝ) / 2 ^ 280 * 2 ^ 31 ≤ 1 / 2 ^ 60 := by norm_num
      linarith only [k5, k6, k7, nT]
    have k1 := abs_add_le (q - val e3 * val n) (val e3 * val n)
    have k2 := abs_add_le q (val w.2)
    have k3 := abs_add_le (val e - (q + val w.2)) (q + val w.2)
    rw [sub_add_cancel] at k1 k3
    linarith only [k1, k2, k3, h9, h10, L4, K, s0, s3]
  have SE : |val s - val e| ≤ 2 := by
    rw [vs]; refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm]; linarith only [W1, E']
  obtain ⟨fr, -, h12⟩ := op_sub fs fe (SE.trans (le_trans (by norm_num) big))
  have R := res_real y0' rfl n0' nT (y1.trans (by norm_num)) n1 p2.e yy p3.e L3 p4.e L4 h7 h8 h9 h10 vs h12 hr
  set r := s - e
  -- the correction
  have hr1 : |1 - val y ^ 3 * val n| ≤ 7 / 10 ^ 8 := hr.trans (by norm_num)
  have hr2 : |val r| ≤ 7 / 10 ^ 8 := by
    have := abs_add_le (val r - (1 - val y ^ 3 * val n)) (1 - val y ^ 3 * val n)
    rw [sub_add_cancel] at this
    exact (this.trans (add_le_add R hr)).trans (by norm_num)
  obtain ⟨fa, ha⟩ := c29
  obtain ⟨fc, hc⟩ := c13
  have A1 : |val (word 0x3fcc71c71c71c71c)| ≤ 1 := by obtain ⟨u, v⟩ := abs_le.1 ha; rw [abs_le]; constructor <;> linarith only [u, v]
  have A2 : |val (word 0x3fd5555555555555)| ≤ 1 := by obtain ⟨u, v⟩ := abs_le.1 hc; rw [abs_le]; constructor <;> linarith only [u, v]
  have R1 : |val r| ≤ 1 := hr2.trans (by norm_num)
  obtain ⟨fg, m, h1, h2'⟩ := maD_ok b fa fr fc (mul_le' A1 R1) A2 (by norm_num) (by norm_num)
  set g := maD b (word 0x3fcc71c71c71c71c) r (word 0x3fd5555555555555)
  obtain ⟨ft, -, h3⟩ := op_mul fy fr ((mul_le' (ay.le.trans y1) R1).trans (by norm_num))
  have t1 : |val (y * r)| ≤ 1 := by
    have k1 := mul_le' (ay.le.trans y1) R1
    have k3 := abs_add_le (val (y * r) - val y * val r) (val y * val r)
    rw [sub_add_cancel] at k3; linarith only [k1, k3, h3, s0, s3]
  have G1 : |val g| ≤ 4 := by
    have k0 := mul_le' A1 R1
    have k1 := abs_add_le (m - val (word 0x3fcc71c71c71c71c) * val r) (val (word 0x3fcc71c71c71c71c) * val r)
    have k2 := abs_add_le m (val (word 0x3fd5555555555555))
    have k3 := abs_add_le (val g - (m + val (word 0x3fd5555555555555))) (m + val (word 0x3fd5555555555555))
    rw [sub_add_cancel] at k1 k3; linarith only [k0, k1, k2, k3, h1, h2', A2, s0, s3]
  obtain ⟨fd, -, h4⟩ := op_mul ft fg ((mul_le' t1 G1).trans (by norm_num))
  have D := fac_real y0' ha hc hr2 y0 h1 h2' h3 h4
  set d := y * r * g
  have D1 : |val d| ≤ val y / 1000 := by
    have r2 : val r ^ 2 ≤ 1 / 10 ^ 8 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hr2 2).trans (by norm_num)
    have a : |val y * (val r / 3 + 2 * val r ^ 2 / 9)| ≤ val y * (1 / 2000) := by
      rw [abs_mul, ay]; refine mul_le_mul_of_nonneg_left ?_ y0'.le
      obtain ⟨u, v⟩ := abs_le.1 hr2
      have := sq_nonneg (val r)
      rw [abs_le]; constructor <;> linarith only [u, v, r2, this]
    have k3 := abs_add_le (val d - val y * (val r / 3 + 2 * val r ^ 2 / 9)) (val y * (val r / 3 + 2 * val r ^ 2 / 9))
    rw [sub_add_cancel] at k3; linarith only [k3, a, D, y0']
  obtain ⟨o1, o2, o3, o4⟩ := Mathri.Special.F64.wp_f2s (a := y) (c := d) fy fd (by rw [ay]; exact y1.trans (le_trans (by norm_num) big9))
    (by rw [ay]; linarith only [D1, y0'])
  change Fin64 (fastD y d).1 at o1
  change Fin64 (fastD y d).2 at o2
  change val (fastD y d).1 + val (fastD y d).2 = _ at o3
  change |val (fastD y d).2| ≤ _ at o4
  -- the sum
  have Q := root_real y0' Y0 hY (r := 1 - val y ^ 3 * val n) (by ring) hr1
  set ρ := 1 - val y ^ 3 * val n
  have RR : |val r / 3 + 2 * val r ^ 2 / 9 - (ρ / 3 + 2 * ρ ^ 2 / 9)| ≤ 34 / 100 / 2 ^ 76 := by
    rw [show val r / 3 + 2 * val r ^ 2 / 9 - (ρ / 3 + 2 * ρ ^ 2 / 9) = (val r - ρ) * (1 / 3 + 2 / 9 * (val r + ρ)) by ring]
    refine (mul_le' (C := 34 / 100) R ?_).trans (le_of_eq (by ring))
    obtain ⟨u, v⟩ := abs_le.1 hr2; obtain ⟨u', v'⟩ := abs_le.1 hr1
    rw [abs_le]; constructor <;> linarith only [u, v, u', v']
  have yY : val y ≤ Y * (1001 / 1000) := by
    obtain ⟨u, -⟩ := abs_le.1 hr1
    have q2 := sq_nonneg ρ
    have := (abs_le.1 Q).2
    have k := mul_le_mul_of_nonneg_left (show 9999 / 10000 ≤ 1 + ρ / 3 + 2 * ρ ^ 2 / 9 by linarith only [u, q2]) y0'.le
    linarith only [this, k, Y0]
  have k1 := mul_le' (le_of_eq ay) RR
  have F := tri3 D k1 Q
  rw [show val d - val y * (val r / 3 + 2 * val r ^ 2 / 9) + val y * (val r / 3 + 2 * val r ^ 2 / 9 - (ρ / 3 + 2 * ρ ^ 2 / 9)) +
    (val y * (1 + ρ / 3 + 2 * ρ ^ 2 / 9) - Y) = val y + val d - Y by ring, ← o3] at F
  have F' : |val (fastD y d).1 + val (fastD y d).2 - Y| ≤ Y / 2 ^ 73 * (9 / 10) := F.trans (by linarith only [yY, Y0])
  have aY := abs_of_pos Y0
  have S : |val y + val d| ≤ Y * (1 + 1 / 2 ^ 70) := by
    have := abs_add_le (val (fastD y d).1 + val (fastD y d).2 - Y) Y
    rw [sub_add_cancel, o3, aY] at this; rw [o3] at F'; linarith only [this, F', Y0]
  have Y1 : 1 / 2 ^ 13 ≤ Y := by linarith only [yY, y0]
  have L : |val (fastD y d).2| ≤ Y / 2 ^ 52 := by linarith only [o4, S, Y1, s0, s3]
  have d0 : (0 : ℝ) ≤ 1 / 2 ^ 280 := by positivity
  refine ⟨o1, o2, ?_, ?_, ?_⟩ <;> rw [aY]
  · have := abs_sub (val (fastD y d).1 + val (fastD y d).2) (val (fastD y d).2)
    rw [add_sub_cancel_right, o3] at this; linarith only [this, S, L, Y0, d0]
  · linarith only [L, d0]
  · linarith only [F', Y0, d0]

end Mathri.Special.BesselN.F64
