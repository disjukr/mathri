/-
The amplitude `√(2/(πr))` of the oscillating region as a pair, for every `r` up to the largest doubles, within `2^-88` of itself (`osAm_ok`): the quotient `os_quo` and
the root `os_root` with errors relative to the results.
-/
module

public import Mathri.Special.BesselN.F64.OscGeo
import Mathri.Special.BesselN.F64.OscWide
import Mathri.Special.BesselN.F64.PairErr
import Mathri.Special.GammaInc.Quot
import Mathri.Special.F64.TwoProdWide
import Mathri.F64.TwoSum
import Mathri.F64.Sqrt
import Mathri.F64.Exact
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

private theorem T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
private theorem big : (2 : ℝ) ^ 600 ≤ 2 ^ 1000 := by norm_num

/-- The error of a product, relative to it. -/
theorem mulE_rel (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (x0 : 1 / 2 ^ 900 ≤ |val x|) (x1 : |val x| ≤ 2 ^ 900) (y0 : 1 / 2 ^ 900 ≤ |val y|)
    (y1 : |val y| ≤ 2 ^ 900) (p0 : 1 / 2 ^ 900 ≤ |val x * val y|) (p1 : |val x * val y| ≤ 2 ^ 900) :
    Fin64 (mulE b x y (x * y)) ∧ |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ |val x * val y| / 2 ^ 105 + 1 / 2 ^ 999 := by
  have e : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by norm_num
  have m : (2 : ℝ) ^ 900 * 2 ≤ 2 ^ 1000 := by norm_num
  cases b
  · obtain ⟨-, f, v⟩ := dkP_wide fx fy (e ▸ x0) (by exact_mod_cast x1) (e ▸ y0) (by exact_mod_cast y1) (e ▸ p0) (by exact_mod_cast p1.trans (by norm_num : (2 : ℝ) ^ 900 ≤ 2 ^ 1000))
    refine ⟨f, ?_⟩
    show |val (dkP x y (x * y)) - _| ≤ _
    rw [v, sub_self, abs_zero]; positivity
  · obtain ⟨fp, -, ep⟩ := op_mul fx fy (p1.trans (by linarith only [m, (by positivity : (0 : ℝ) < 2 ^ 900)]))
    have e1 : val x * val y + val (-(x * y)) = -(val (x * y) - val x * val y) := by rw [val_neg fp]; ring
    have k : |val x * val y + val (-(x * y))| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1000 := by rw [e1, abs_neg]; exact ep
    obtain ⟨f, v⟩ := GammaInc.fma_wide fx fy (neg_fin fp) (k.trans (by linarith only [p1, m, T, (by positivity : (0 : ℝ) < 2 ^ 900), (by norm_num : (1 : ℝ) ≤ 2 ^ 900)]))
    refine ⟨f, ?_⟩
    show |val (ExecFloat.Binary.fma x y (-(x * y))) - _| ≤ _
    rw [show val x * val y - val (x * y) = val x * val y + val (-(x * y)) by rw [val_neg fp]; ring]
    have t : (1 : ℝ) / 2 ^ 1000 * 2 = 1 / 2 ^ 999 := by norm_num
    linarith only [v, k, t, abs_nonneg (val x * val y), (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]

private theorem div_ok {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (y0 : 0 < val y) {M : ℝ} (h : |val x| ≤ M * val y) (hM : M ≤ 2 ^ 600) :
    Fin64 (x / y) ∧ |val (x / y) - val x / val y| ≤ M / 2 ^ 53 + 1 / 2 ^ 1000 := by
  have k : |val x / val y| ≤ M := by rw [abs_div, abs_of_pos y0, div_le_iff₀ y0]; exact h
  have f := div_fin fx fy y0.ne' ((k.trans (hM.trans big)).trans big900)
  have r := rerr (val x / val y)
  exact ⟨f, by rw [div_val fy f]; linarith only [r, k]⟩

/-- One rounding, from a bound of what is rounded. -/
private theorem r1 {r z M : ℝ} (h : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000) (hz : |z| ≤ M) : |r - z| ≤ M / 2 ^ 53 + 1 / 2 ^ 1000 := h.trans (by linarith only [hz])

/-- **The quotient** `c/ρ` of pairs, `c` about `2/3`. -/
theorem os_quo (b : Bool) {c r : Binary64 × Binary64} {C ρ : ℝ} (f1 : Fin64 c.1) (f2 : Fin64 c.2) (g1 : Fin64 r.1) (g2 : Fin64 r.2) (c0 : 6 / 10 ≤ val c.1) (c1 : val c.1 ≤ 7 / 10)
    (c2 : |val c.2| ≤ 1 / 2 ^ 53) (hC : |val c.1 + val c.2 - C| ≤ 1 / 2 ^ 100) (ρ0 : 1 / 2 ^ 50 ≤ ρ) (ρ1 : ρ ≤ 2 ^ 500) (r2 : |val r.2| ≤ ρ / 2 ^ 52) (hr : |val r.1 + val r.2 - ρ| ≤ ρ / 2 ^ 96) :
    Fin64 (divdD b c r).1 ∧ Fin64 (divdD b c r).2 ∧ |val (divdD b c r).1 - C / ρ| ≤ 1 / 2 ^ 50 / ρ ∧ |val (divdD b c r).2| ≤ 2 / 2 ^ 50 / ρ ∧
      |val (divdD b c r).1 + val (divdD b c r).2 - C / ρ| ≤ 1 / 2 ^ 94 / ρ := by
  have t0 := T; have b0 := big
  have p : 0 < ρ := lt_of_lt_of_le (by positivity) ρ0
  have hr' := abs_le.1 hr; have r2' := abs_le.1 r2; have hC' := abs_le.1 hC; have c2' := abs_le.1 c2
  have R1 : ρ * (1 - 1 / 2 ^ 51) ≤ val r.1 := by linarith only [hr'.1, r2'.2, p]
  have R2 : val r.1 ≤ ρ * (1 + 1 / 2 ^ 51) := by linarith only [hr'.2, r2'.1, p]
  have R0 : 0 < val r.1 := lt_of_lt_of_le (mul_pos p (by norm_num)) R1
  have i0 : 1 / ρ ≤ 2 ^ 50 := by rw [div_le_iff₀ p]; linarith only [ρ0]
  have i1 : 1 / 2 ^ 500 ≤ 1 / ρ := one_div_le_one_div_of_le p ρ1
  have ip : 0 < 1 / ρ := by positivity
  have e1 : 1 / ρ * ρ = 1 := by field_simp
  -- the first quotient
  obtain ⟨fq, eq⟩ := div_ok (M := 71 / 100 * (1 / ρ)) f1 g1 R0 (by
    rw [abs_of_pos (by linarith only [c0])]
    have := mul_le_mul_of_nonneg_left R1 ip.le
    rw [← mul_assoc, e1] at this; linarith only [this, c1]) (by linarith only [i0, (by norm_num : (2 : ℝ) ^ 50 ≤ 2 ^ 600)])
  set q := c.1 / r.1 with hq
  have eq : |val q * val r.1 - val c.1| ≤ 72 / 100 / 2 ^ 53 := by
    have h : val q * val r.1 - val c.1 = (val q - val c.1 / val r.1) * val r.1 := by field_simp
    rw [h, abs_mul, abs_of_pos R0]
    refine (mul_le_mul eq R2 R0.le (by positivity)).trans ?_
    have k : (1 : ℝ) / 2 ^ 1000 * ρ ≤ 1 / 2 ^ 200 := (mul_le_mul_of_nonneg_left ρ1 (by positivity)).trans (by norm_num)
    linarith only [k, e1]
  have eq' := abs_le.1 eq
  have q0 : 0 < val q := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) R0.le
    linarith only [this, eq'.1, c0]
  have aqr : |val q * val r.1| = val q * val r.1 := abs_of_pos (mul_pos q0 R0)
  -- the size of the quotient
  have qs : |val q * ρ - C| ≤ 1 / 2 ^ 51 := by
    have h : val q * ρ - C = (val q * val r.1 - val c.1) - val q * (val r.1 + val r.2 - ρ) + val q * val r.2 + (val c.1 + val c.2 - C) - val c.2 := by ring
    have s1 : val q * ρ ≤ 72 / 100 := by have := mul_le_mul_of_nonneg_left R1 q0.le; linarith only [this, eq'.2, c1]
    have a1 := mul_le_mul_of_nonneg_left hr'.1 q0.le; have a2 := mul_le_mul_of_nonneg_left hr'.2 q0.le
    have a3 := mul_le_mul_of_nonneg_left r2'.1 q0.le; have a4 := mul_le_mul_of_nonneg_left r2'.2 q0.le
    rw [h, abs_le]; constructor <;> linarith only [s1, a1, a2, a3, a4, eq'.1, eq'.2, hC'.1, hC'.2, c2'.1, c2'.2]
  have qs' := abs_le.1 qs
  have s1 : val q * ρ ≤ 71 / 100 := by linarith only [qs'.2, hC'.1, c1, c2'.2]
  have s0 : 59 / 100 ≤ val q * ρ := by linarith only [qs'.1, hC'.2, c0, c2'.1]
  have q1 : val q ≤ 2 ^ 51 := by
    have h : val q = val q * ρ * (1 / ρ) := by field_simp
    rw [h]; exact (mul_le_mul s1 i0 ip.le (by norm_num)).trans (by norm_num)
  have q2 : 1 / 2 ^ 501 ≤ val q := by
    have h : val q = val q * ρ * (1 / ρ) := by field_simp
    rw [h]; exact le_trans (by norm_num) (mul_le_mul s0 i1 (by positivity) (by linarith only [s0]))
  -- the rest
  obtain ⟨fp, -, ep⟩ := op_mul fq g1 (by rw [aqr]; linarith only [eq'.2, c1, b0, (by norm_num : (1 : ℝ) ≤ 2 ^ 600)])
  have ep := r1 ep (M := 71 / 100) (by rw [aqr]; linarith only [eq'.2, c1])
  obtain ⟨fe, ee⟩ := mulE_rel b fq g1 (by rw [abs_of_pos q0]; exact le_trans (by norm_num) q2) (by rw [abs_of_pos q0]; exact q1.trans (by norm_num))
    (by rw [abs_of_pos R0]; refine le_trans ?_ R1; linarith only [ρ0, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 51)])
    (by rw [abs_of_pos R0]; linarith only [R2, ρ1, (by norm_num : (2 : ℝ) ^ 500 * 2 ≤ 2 ^ 900), p])
    (by rw [aqr]; linarith only [eq'.1, c0, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2)]) (by rw [aqr]; linarith only [eq'.2, c1, (by norm_num : (1 : ℝ) ≤ 2 ^ 900)])
  have ee : |val (mulE b q r.1 (q * r.1)) - (val q * val r.1 - val (q * r.1))| ≤ 1 / 2 ^ 105 := ee.trans (by rw [aqr]; linarith only [eq'.2, c1, (by norm_num : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 200)])
  set P := q * r.1
  set E := mulE b q r.1 P
  have ep' := abs_le.1 ep; have ee' := abs_le.1 ee
  have h1 : |val c.1 - val P| ≤ 1 / 2 ^ 52 := by rw [abs_le]; constructor <;> linarith only [ep'.1, ep'.2, eq'.1, eq'.2, t0]
  obtain ⟨g3, -, e3⟩ := op_sub f1 fp (h1.trans (by linarith only [b0, (by norm_num : (1 : ℝ) ≤ 2 ^ 600)]))
  have e3 := r1 e3 h1; have e3' := abs_le.1 e3
  have h2 : |val (c.1 - P) - val E| ≤ 1 / 2 ^ 51 := by rw [abs_le]; constructor <;> linarith only [ep'.1, ep'.2, eq'.1, eq'.2, ee'.1, ee'.2, e3'.1, e3'.2, t0]
  obtain ⟨g4, -, e4⟩ := op_sub g3 fe (h2.trans (by linarith only [b0, (by norm_num : (1 : ℝ) ≤ 2 ^ 600)]))
  have e4 := r1 e4 h2; have e4' := abs_le.1 e4
  have h3 : |val q * val r.2| ≤ 1 / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos q0]
    have := mul_le_mul_of_nonneg_left r2 q0.le; linarith only [this, s1]
  obtain ⟨g5, -, e5⟩ := op_mul fq g2 (h3.trans (by linarith only [b0, (by norm_num : (1 : ℝ) ≤ 2 ^ 600)]))
  have e5 := r1 e5 h3; have e5' := abs_le.1 e5; have h3' := abs_le.1 h3
  have h4 : |val c.2 - val (q * r.2)| ≤ 1 / 2 ^ 51 := by rw [abs_le]; constructor <;> linarith only [e5'.1, e5'.2, h3'.1, h3'.2, c2'.1, c2'.2, t0]
  obtain ⟨g6, -, e6⟩ := op_sub f2 g5 (h4.trans (by linarith only [b0, (by norm_num : (1 : ℝ) ≤ 2 ^ 600)]))
  have e6 := r1 e6 h4; have e6' := abs_le.1 e6
  have h2' := abs_le.1 h2; have h4' := abs_le.1 h4
  have h5 : |val (c.1 - P - E) + val (c.2 - q * r.2)| ≤ 3 / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [e4'.1, e4'.2, e6'.1, e6'.2, ep'.1, ep'.2, eq'.1, eq'.2, ee'.1, ee'.2, e3'.1, e3'.2, e5'.1, e5'.2, h3'.1, h3'.2, c2'.1, c2'.2, t0]
  obtain ⟨g7, -, e7⟩ := op_add g4 g6 (h5.trans (by linarith only [b0, (by norm_num : (1 : ℝ) ≤ 2 ^ 600)]))
  have e7 := r1 e7 h5; have e7' := abs_le.1 e7; have h5' := abs_le.1 h5
  set N := c.1 - P - E + (c.2 - q * r.2) with hN
  have nb : |val N| ≤ 4 / 2 ^ 52 := by rw [abs_le]; constructor <;> linarith only [e7'.1, e7'.2, h5'.1, h5'.2, t0]
  have nv : |val N - (val c.1 + val c.2 - val q * (val r.1 + val r.2))| ≤ 1 / 2 ^ 100 := by
    rw [abs_le]; constructor <;> linarith only [e7'.1, e7'.2, e4'.1, e4'.2, e6'.1, e6'.2, ee'.1, ee'.2, e3'.1, e3'.2, e5'.1, e5'.2, t0]
  -- the second quotient
  obtain ⟨g8, e8⟩ := div_ok (M := 5 / 2 ^ 52 * (1 / ρ)) g7 g1 R0 (by
    have := mul_le_mul_of_nonneg_left R1 ip.le
    rw [← mul_assoc, e1] at this; linarith only [this, nb]) (by linarith only [i0, (by norm_num : (2 : ℝ) ^ 50 ≤ 2 ^ 600)])
  have D : divdD b c r = (q, N / r.1) := rfl
  rw [D]
  have e8' := abs_le.1 e8
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / ρ) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left i1 (by positivity))
  have nv' := abs_le.1 nv; have nb' := abs_le.1 nb
  have nr : |val N / val r.1| ≤ 9 / 2 ^ 53 * (1 / ρ) := by
    rw [abs_div, abs_of_pos R0, div_le_iff₀ R0]
    have := mul_le_mul_of_nonneg_left R1 ip.le
    rw [← mul_assoc, e1] at this; linarith only [this, nb]
  refine ⟨fq, g8, ?_, ?_, ?_⟩
  · rw [show val q - C / ρ = (val q * ρ - C) / ρ by field_simp, abs_div, abs_of_pos p]
    exact div_le_div_of_nonneg_right (qs.trans (by norm_num)) p.le
  · have := abs_add_le (val (N / r.1) - val N / val r.1) (val N / val r.1)
    rw [sub_add_cancel] at this
    rw [div_eq_mul_one_div _ ρ]
    show |val (N / r.1)| ≤ _
    linarith only [this, nr, e8, t1, ip]
  · show |val q + val (N / r.1) - C / ρ| ≤ _
    have k : |val q + val N / val r.1 - C / ρ| ≤ 1 / 2 ^ 95 * (1 / ρ) := by
      have h : val q + val N / val r.1 - C / ρ = ((val N - (val c.1 + val c.2 - val q * (val r.1 + val r.2))) + (val c.1 + val c.2 - C) - (val q * ρ - C) * (val r.2 * (1 / ρ)) -
        C * ((val r.1 + val r.2 - ρ) * (1 / ρ))) / val r.1 := by field_simp; ring
      rw [h, abs_div, abs_of_pos R0, div_le_iff₀ R0]
      have a1 : |val r.2 * (1 / ρ)| ≤ 1 / 2 ^ 52 := by
        rw [abs_mul, abs_of_pos ip]; have := mul_le_mul_of_nonneg_right r2 ip.le; linarith only [this, e1]
      have a2 : |(val r.1 + val r.2 - ρ) * (1 / ρ)| ≤ 1 / 2 ^ 96 := by
        rw [abs_mul, abs_of_pos ip]; have := mul_le_mul_of_nonneg_right hr ip.le; linarith only [this, e1]
      have a3 := abs_le.1 (mul_le' qs a1)
      have a4 := abs_le.1 (mul_le' (show |C| ≤ 71 / 100 by rw [abs_le]; constructor <;> linarith only [hC'.1, hC'.2, c0, c1, c2'.1, c2'.2]) a2)
      have := mul_le_mul_of_nonneg_left R1 ip.le
      rw [← mul_assoc, e1] at this
      rw [abs_le]; constructor <;> linarith only [a3.1, a3.2, a4.1, a4.2, nv'.1, nv'.2, hC'.1, hC'.2, this]
    have := abs_add_le (val (N / r.1) - val N / val r.1) (val q + val N / val r.1 - C / ρ)
    rw [show ∀ x y z w : ℝ, x - y + (z + y - w) = z + x - w from fun x y z w => by ring] at this
    rw [div_eq_mul_one_div (1 / 2 ^ 94) ρ]
    linarith only [this, k, e8, t1, ip]

/-- **The root** of a pair, relative to it. -/
theorem os_root (b : Bool) {q : Binary64 × Binary64} {Q : ℝ} (f1 : Fin64 q.1) (f2 : Fin64 q.2) (Q0 : 1 / 2 ^ 502 ≤ Q) (Q1 : Q ≤ 2 ^ 50) (q2 : |val q.2| ≤ Q / 2 ^ 48)
    (hq : |val q.1 + val q.2 - Q| ≤ Q / 2 ^ 93) :
    Fin64 (rootdD b q).1 ∧ Fin64 (rootdD b q).2 ∧ |val (rootdD b q).1 - √Q| ≤ √Q / 2 ^ 46 ∧ |val (rootdD b q).2| ≤ √Q / 2 ^ 46 ∧
      |val (rootdD b q).1 + val (rootdD b q).2 - √Q| ≤ √Q / 2 ^ 90 := by
  have t0 := T; have b0 := big
  have p : 0 < Q := lt_of_lt_of_le (by positivity) Q0
  have hq' := abs_le.1 hq; have q2' := abs_le.1 q2
  obtain ⟨S, hS⟩ : ∃ S, S = √Q := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have SS : S * S = Q := by rw [hS]; exact Real.mul_self_sqrt p.le
  have S1 : S ≤ 2 ^ 25 := by rw [hS]; exact Real.sqrt_le_iff.2 ⟨by norm_num, Q1.trans (by norm_num)⟩
  have S2 : 1 / 2 ^ 251 ≤ S := by rw [hS]; exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) Q0)
  have tS : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * S := le_trans (by norm_num) (mul_le_mul_of_nonneg_left S2 (by positivity))
  have tQ : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * Q := le_trans (by norm_num) (mul_le_mul_of_nonneg_left Q0 (by positivity))
  have one : (1 : ℝ) ≤ 2 ^ 50 := by norm_num
  have b1 : (2 : ℝ) ^ 50 * 2 ^ 50 ≤ 2 ^ 600 := by norm_num
  rw [← hS]
  have d1 : |val q.1 - Q| ≤ Q / 2 ^ 47 := by rw [abs_le]; constructor <;> linarith only [hq'.1, hq'.2, q2'.1, q2'.2, p]
  have d1' := abs_le.1 d1
  have q0 : 0 ≤ val q.1 := by linarith only [d1'.1, p]
  -- the first root
  have s1 : |√(val q.1) - S| ≤ S / 2 ^ 47 := by
    have u0 := Real.sqrt_nonneg (val q.1)
    have k : (√(val q.1) - S) * (√(val q.1) + S) = val q.1 - Q := by rw [← SS]; linear_combination Real.mul_self_sqrt q0
    have k2 : |√(val q.1) - S| * (√(val q.1) + S) ≤ S / 2 ^ 47 * S := by
      rw [← abs_of_pos (by positivity : 0 < √(val q.1) + S), ← abs_mul, k, div_mul_eq_mul_div, SS]; exact d1
    refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (by linarith only [u0]) (abs_nonneg _)).trans k2) S0
  have s1' := abs_le.1 s1
  have fr := sqrt_fin f1 q0
  have er := rerr √(val q.1)
  rw [← sqrt_val f1 q0, abs_of_nonneg (Real.sqrt_nonneg _)] at er
  set r := ExecFloat.Binary.sqrt q.1
  have er' := abs_le.1 er
  have d2 : |val r - S| ≤ 11 / 10 * S / 2 ^ 47 := by rw [abs_le]; constructor <;> linarith only [er'.1, er'.2, s1'.1, s1'.2, tS, S0]
  have d2' := abs_le.1 d2
  have r0 : S * (1 - 1 / 2 ^ 46) ≤ val r := by linarith only [d2'.1, S0]
  have r1' : val r ≤ S * (1 + 1 / 2 ^ 46) := by linarith only [d2'.2, S0]
  have rp : 0 < val r := lt_of_lt_of_le (mul_pos S0 (by norm_num)) r0
  have dd : |val r * val r - Q| ≤ 23 / 10 * Q / 2 ^ 47 := by
    have h : val r * val r - Q = (val r - S) * (val r + S) := by rw [← SS]; ring
    rw [h]
    refine (mul_le' d2 (show |val r + S| ≤ S * (201 / 100) by rw [abs_of_pos (by positivity)]; linarith only [r1', S0])).trans (le_of_le_of_eq ?_ (by rw [SS] : 23 / 10 * (S * S) / 2 ^ 47 = _))
    linarith only [mul_pos S0 S0]
  have dd' := abs_le.1 dd
  have ar : |val r| = val r := abs_of_pos rp
  have arr : |val r * val r| = val r * val r := abs_of_pos (mul_pos rp rp)
  -- the rest
  obtain ⟨fp, -, ep⟩ := op_mul fr fr (by rw [arr]; linarith only [dd'.2, Q1, b0, b1, one, p])
  have ep := r1 ep (M := 2 * Q) (by rw [arr]; linarith only [dd'.2, p])
  have rl : 1 / 2 ^ 900 ≤ val r := by linarith only [r0, S2, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 252)]
  have ru : val r ≤ 2 ^ 900 := by linarith only [r1', S1, S0, (by norm_num : (2 : ℝ) ^ 25 * 2 ≤ 2 ^ 900)]
  obtain ⟨fe, ee⟩ := mulE_rel b fr fr (by rwa [ar]) (by rwa [ar]) (by rwa [ar]) (by rwa [ar])
    (by rw [arr]; linarith only [dd'.1, Q0, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 503)]) (by rw [arr]; linarith only [dd'.2, p, Q1, (by norm_num : (2 : ℝ) ^ 50 * 2 ≤ 2 ^ 900)])
  have t9 : (1 : ℝ) / 2 ^ 999 = 2 * (1 / 2 ^ 1000) := by norm_num
  have ee : |val (mulE b r r (r * r)) - (val r * val r - val (r * r))| ≤ Q / 2 ^ 104 := ee.trans (by rw [arr, t9]; linarith only [dd'.2, tQ, p])
  set P := r * r
  set E := mulE b r r P
  have ep' := abs_le.1 ep; have ee' := abs_le.1 ee
  have sz : Q ≤ 2 ^ 600 := Q1.trans (by norm_num)
  have h1 : |val q.1 - val P| ≤ Q / 2 ^ 45 := by rw [abs_le]; constructor <;> linarith only [ep'.1, ep'.2, d1'.1, d1'.2, dd'.1, dd'.2, tQ, p]
  obtain ⟨g3, -, e3⟩ := op_sub f1 fp (h1.trans (by linarith only [b0, sz, p]))
  have e3 := r1 e3 h1; have e3' := abs_le.1 e3
  have h2 : |val (q.1 - P) - val E| ≤ Q / 2 ^ 45 := by rw [abs_le]; constructor <;> linarith only [ep'.1, ep'.2, ee'.1, ee'.2, e3'.1, e3'.2, d1'.1, d1'.2, dd'.1, dd'.2, tQ, p]
  obtain ⟨g4, -, e4⟩ := op_sub g3 fe (h2.trans (by linarith only [b0, sz, p]))
  have e4 := r1 e4 h2; have e4' := abs_le.1 e4; have h2' := abs_le.1 h2
  have h5 : |val (q.1 - P - E) + val q.2| ≤ Q / 2 ^ 44 := by rw [abs_le]; constructor <;> linarith only [e4'.1, e4'.2, h2'.1, h2'.2, q2'.1, q2'.2, tQ, p]
  obtain ⟨g7, -, e7⟩ := op_add g4 f2 (h5.trans (by linarith only [b0, sz, p]))
  have e7 := r1 e7 h5; have e7' := abs_le.1 e7; have h5' := abs_le.1 h5
  set N := q.1 - P - E + q.2 with hN
  have nb : |val N| ≤ 11 / 10 * Q / 2 ^ 44 := by rw [abs_le]; constructor <;> linarith only [e7'.1, e7'.2, h5'.1, h5'.2, tQ, p]
  have nv : |val N - (val q.1 + val q.2 - val r * val r)| ≤ Q / 2 ^ 95 := by
    rw [abs_le]; constructor <;> linarith only [e7'.1, e7'.2, e4'.1, e4'.2, ee'.1, ee'.2, e3'.1, e3'.2, tQ, p]
  -- the divisor
  obtain ⟨f3, v3⟩ := word_two'
  obtain ⟨fd, -, ed⟩ := op_mul f3 fr (by rw [v3, abs_of_pos (by positivity)]; linarith only [r1', S1, S0, b0, (by norm_num : (2 : ℝ) ^ 25 * 4 ≤ 2 ^ 600)])
  rw [v3, abs_of_pos (by positivity : 0 < 2 * val r)] at ed
  set d := word 0x4000000000000000 * r
  have ed' := abs_le.1 ed
  have D0 : 199 / 100 * S ≤ val d := by linarith only [ed'.1, r0, r1', tS, S0]
  have dp : 0 < val d := lt_of_lt_of_le (by positivity) D0
  obtain ⟨g8, e8⟩ := div_ok (M := 6 / 10 * S / 2 ^ 44) g7 fd dp (by
    have := mul_le_mul_of_nonneg_left D0 (by positivity : 0 ≤ 6 / 10 * S / 2 ^ 44)
    refine nb.trans (le_trans ?_ this); rw [← SS]; linarith only [mul_pos S0 S0]) (by linarith only [S1, (by norm_num : (2 : ℝ) ^ 25 ≤ 2 ^ 600), S0])
  have e8' := abs_le.1 e8
  have nr : |val N / val d - (S - val r)| ≤ S / 2 ^ 91 := by
    have h : val N / val d - (S - val r) = ((val N - (val q.1 + val q.2 - val r * val r)) + (val q.1 + val q.2 - Q) + (S - val r) * (S - val r) - (S - val r) * (val d - 2 * val r)) / val d := by
      rw [← SS]; field_simp; ring
    rw [h, abs_div, abs_of_pos dp, div_le_iff₀ dp]
    have d3 : |S - val r| ≤ 11 / 10 * S / 2 ^ 47 := by rw [abs_sub_comm]; exact d2
    have a1 := abs_le.1 (mul_le' d3 d3)
    have a2 := abs_le.1 (mul_le' d3 (show |val d - 2 * val r| ≤ S / 2 ^ 51 by rw [abs_le]; constructor <;> linarith only [ed'.1, ed'.2, r1', tS, S0]))
    have a3 := mul_le_mul_of_nonneg_left D0 (by positivity : 0 ≤ S / 2 ^ 91)
    have nv' := abs_le.1 nv
    rw [← SS] at nv' hq'
    rw [← SS, abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3, nv'.1, nv'.2, hq'.1, hq'.2, mul_pos S0 S0]
  have nr' := abs_le.1 nr
  have z2 : |val (N / d)| ≤ S / 2 ^ 46 := by rw [abs_le]; constructor <;> linarith only [e8'.1, e8'.2, nr'.1, nr'.2, d2'.1, d2'.2, tS, S0]
  have z2' := abs_le.1 z2
  have B : Pb (r, N / d) S (2 * S) S (S / 2 ^ 90) := by
    refine ⟨fr, g8, by rw [ar]; linarith only [r1', S0], by linarith only [z2, S0], ?_⟩
    show |val r + val (N / d) - S| ≤ _
    rw [abs_le]; constructor <;> linarith only [e8'.1, e8'.2, nr'.1, nr'.2, tS, S0]
  have W := (B.nrmW (S := S * (1 + 1 / 2 ^ 90)) (by show |val (N / d)| ≤ |val r|; rw [ar]; linarith only [z2, r0, S0]) (by show |val r| ≤ _; rw [ar]; exact ru.trans (by norm_num))
    (by rw [abs_of_pos S0]; exact le_of_eq (by ring))).1
  change Pb (rootdD b q) _ _ _ _ at W
  have l1 : |val (rootdD b q).2| ≤ S / 2 ^ 52 := W.l.trans (by linarith only [tS, S0])
  have w := abs_le.1 W.e; have l1' := abs_le.1 l1
  exact ⟨W.fh, W.fl, by rw [abs_le]; constructor <;> linarith only [w.1, w.2, l1'.1, l1'.2, S0], by linarith only [l1, S0], W.e⟩

end Mathri.Special.BesselN.F64
