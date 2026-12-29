/-
`log(ab/(a + b))` for `a < 1`, and `log b` for `b < 1 ≤ a`, as a pair (`lnY`, `lnY_ap`), for the binary64 `beta` and `lbeta`
(docs/beta64.md), with FMA (`f`) or without.
-/
module

public import Mathri.Special.Beta.F64.FarParts
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `ab/(a + b)` and the correction of its logarithm; or `b`. -/
def yOf (f : Bool) (x y : Binary64) : Binary64 × Binary64 :=
  if x < d64 w1P then
    let p := x * y
    let s := t2s x y
    let q := p / s.1
    (q, ((quoR f q p s.1 - q * s.2) + mulE f x y p) / p)
  else (y, d64 0)

/-- `log(ab/(a + b))` or `log b`. -/
def lnY (f : Bool) (T : List (BitVec 64)) (x y : Binary64) : Binary64 × Binary64 := addLo (lnF f T (yOf f x y).1) (yOf f x y).2

private theorem one_ok : Fin64 (d64 w1P) ∧ val (d64 w1P) = 1 := by
  have := of_decodes (w := w1P) (q := 1) (by decide +kernel); push_cast at this; exact this
private theorem nil_ok : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this

/-- The quotient and its correction. -/
private theorem yOf_ok (f : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : val x < 1) (hy : 1 / 2 ^ 70 ≤ val y)
    (hyx : val y ≤ val x) :
    Fin64 (yOf f x y).1 ∧ Fin64 (yOf f x y).2 ∧ 1 / 2 ^ 72 ≤ val (yOf f x y).1 ∧ val (yOf f x y).1 ≤ 51 / 100 ∧
      |val (yOf f x y).2| ≤ 1 / 2 ^ 51 ∧ ∃ w, |w| ≤ 1 / 2 ^ 50 ∧ |val (yOf f x y).2 - w| ≤ 1 / 2 ^ 97 ∧
        val x * val y / (val x + val y) = val (yOf f x y).1 * (1 + w) := by
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have x0 : 0 < val x := by linarith only [y0, hyx]
  have hx' : 1 / 2 ^ 70 ≤ val x := hy.trans hyx
  unfold yOf
  rw [ite_eq_left (show x < d64 w1P by rw [lt_iff fx one_ok.1, one_ok.2]; exact hx)]
  dsimp only
  have xy0 : 0 < val x * val y := mul_pos x0 y0
  have xyl : 1 / 2 ^ 140 ≤ val x * val y := le_trans (by norm_num) (mul_le_mul hx' hy (by positivity) x0.le)
  have xyu : val x * val y ≤ 1 := by
    have := mul_le_mul hx.le (hyx.trans hx.le) y0.le zero_le_one; linarith only [this]
  have t2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 140 / 2 ^ 58 := by norm_num
  have t9 : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 140 / 2 ^ 105 := by
    rw [div_div, ← pow_add]; exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t9' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 140 / 2 ^ 105 := by
    rw [div_div, ← pow_add]; exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have B : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  obtain ⟨fp, fm, ep, em⟩ := mulE_wide f fx fy (by rw [abs_of_pos x0]; exact le_trans (by norm_num) hx')
    (by rw [abs_of_pos x0]; exact hx.le.trans (by norm_num)) (by rw [abs_of_pos y0]; exact le_trans (by norm_num) hy)
    (by rw [abs_of_pos y0]; exact (hyx.trans hx.le).trans (by norm_num)) (by rw [abs_of_pos xy0]; exact xyu.trans (by norm_num))
  rw [abs_of_pos xy0] at ep em
  obtain ⟨fs, fe, vs, ve⟩ := t2s_spec fx fy (by rw [abs_of_pos x0]; linarith only [hx, B]) (by rw [abs_of_pos y0]; linarith only [hx, hyx, B])
  have rs := rerr (val x + val y)
  rw [← vs, abs_of_pos (by linarith only [x0, y0] : 0 < val x + val y)] at rs
  generalize mulE f x y (x * y) = m at *
  generalize x * y = p at *
  generalize t2s x y = s at *
  have ep' := abs_le.1 ep; have em' := abs_le.1 em; have rs' := abs_le.1 rs
  set P := val x * val y with hP
  have p0 : P * (1 - 1 / 2 ^ 52) ≤ val p := by linarith only [ep'.1, xyl, t9', xy0]
  have p1 : val p ≤ P * (1 + 1 / 2 ^ 52) := by linarith only [ep'.2, xyl, t9', xy0]
  have tS : (1 : ℝ) / 2 ^ 1000 ≤ (val x + val y) / 2 ^ 105 := by
    have : (1 : ℝ) / 2 ^ 140 / 2 ^ 105 ≤ 1 / 2 ^ 70 / 2 ^ 105 := by norm_num
    linarith only [t9', this, hx', y0]
  have s0 : (val x + val y) * (1 - 1 / 2 ^ 52) ≤ val s.1 := by linarith only [rs'.1, tS, x0, y0]
  have s1 : val s.1 ≤ (val x + val y) * (1 + 1 / 2 ^ 52) := by linarith only [rs'.2, tS, x0, y0]
  have sp : 0 < val s.1 := by linarith only [s0, x0, y0]
  have pp : 0 < val p := by linarith only [p0, xy0]
  have he : |val s.2| ≤ (val x + val y) * (1 / 2 ^ 53 + 1 / 2 ^ 105) := by
    rw [show val s.2 = -(val s.1 - (val x + val y)) by linarith only [ve], abs_neg]; linarith only [rs, tS]
  -- the size of the quotient
  have yS : val y * (val x + val y) ≤ 2 * P := by
    have := mul_le_mul_of_nonneg_left hyx y0.le; rw [hP]; linarith only [this]
  have PS : P ≤ val y * (val x + val y) := by have := mul_pos y0 y0; rw [hP]; linarith only [this]
  have q0 : val y / 2 * (1 - 1 / 2 ^ 50) ≤ val p / val s.1 := by
    rw [le_div_iff₀ sp]
    have := mul_le_mul_of_nonneg_left s1 (mul_nonneg (by linarith only [y0]) (by norm_num) : 0 ≤ val y / 2 * (1 - 1 / 2 ^ 50))
    linarith only [this, p0, yS, xy0]
  have q1 : val p / val s.1 ≤ 5051 / 10000 := by
    rw [div_le_iff₀ sp]
    have h4 : 4 * P ≤ (val x + val y) * (val x + val y) := by have := mul_self_nonneg (val x - val y); rw [hP]; linarith only [this]
    have h5 := mul_le_mul_of_nonneg_right (show val x + val y ≤ 2 by linarith only [hx, hyx]) (show 0 ≤ val x + val y by linarith only [x0, y0])
    linarith only [p1, h4, h5, s0, xy0, x0, y0]
  obtain ⟨fq, eq, fr, er, er2⟩ := quo_spec f fp fs (by linarith only [p0, xyl, show (1 : ℝ) / 2 ^ 160 ≤ 1 / 2 ^ 140 * (1 / 2) by norm_num, xy0])
    (by linarith only [p1, xyu, show (4 : ℝ) ≤ 2 ^ 80 by norm_num]) (by
      have : (1 : ℝ) / 2 ^ 484 ≤ 1 / 2 ^ 72 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
      linarith only [this, s0, hx', y0])
    (by linarith only [s1, hx, hyx, show (4 : ℝ) ≤ 2 ^ 500 by norm_num]) (by
      have : (1 : ℝ) / 2 ^ 483 ≤ 1 / 2 ^ 72 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
      linarith only [this, q0, hy])
    (q1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
  have t4 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 80 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have Qp : 0 < val p / val s.1 := div_pos pp sp
  have eq2 : |val (p / s.1) - val p / val s.1| ≤ val p / val s.1 * (1 / 2 ^ 53 + 1 / 2 ^ 80) :=
    eq.trans (mul_le_mul_of_nonneg_left (by linarith only [t4]) Qp.le)
  generalize quoR f (p / s.1) p s.1 = r at *
  generalize p / s.1 = q at *
  have eq' := abs_le.1 eq2
  have qpos : 0 < val q := by linarith only [eq'.1, Qp]
  have E := abs_le.1 er2
  have hqe : |val q * val s.2| ≤ P * (1 / 2 ^ 53 * (1 + 1 / 2 ^ 40)) := by
    rw [abs_mul, abs_of_pos qpos]
    refine (mul_le_mul_of_nonneg_left he qpos.le).trans ?_
    have h1 := mul_le_mul_of_nonneg_left s0 qpos.le
    linarith only [E.1, E.2, h1, p1, xy0]
  have hPt : (1 : ℝ) / 2 ^ 200 ≤ P / 2 ^ 58 := by linarith only [t2, xyl]
  have hPt' : (1 : ℝ) / 2 ^ 1000 ≤ P / 2 ^ 105 := by linarith only [t9', xyl]
  have big : (4 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 2 ≤ 1000 by norm_num))
  obtain ⟨g1, -, r1⟩ := op_mul fq fe (by linarith only [hqe, xyu, big, xy0])
  have r1' := abs_le.1 r1; have hqe' := abs_le.1 hqe; have er' := abs_le.1 er
  have h1 : |val r - val (q * s.2)| ≤ P * (9 / 4 / 2 ^ 53) := by
    rw [abs_le]; constructor <;> linarith only [er'.1, er'.2, r1'.1, r1'.2, hqe'.1, hqe'.2, E.1, E.2, hqe, xy0, hPt', p1]
  obtain ⟨g2, -, r2⟩ := op_sub fr g1 (by linarith only [h1, xyu, big, xy0])
  have r2' := abs_le.1 r2; have h1' := abs_le.1 h1
  have hm : |val m| ≤ P * (1 / 2 ^ 53 + 1 / 2 ^ 100) := by
    rw [abs_le]; constructor <;> linarith only [em'.1, em'.2, ep'.1, ep'.2, xy0, xyl, t9, t9']
  have hm' := abs_le.1 hm
  have h2 : |val (r - q * s.2) + val m| ≤ P * (7 / 2 / 2 ^ 53) := by
    rw [abs_le]; constructor <;> linarith only [r2'.1, r2'.2, h1, h1'.1, h1'.2, hm'.1, hm'.2, xy0, hPt']
  obtain ⟨g3, -, r3⟩ := op_add g2 fm (by linarith only [h2, xyu, big, xy0])
  have r3' := abs_le.1 r3
  -- the exact rest
  set N := P - val q * val s.1 - val q * val s.2 with hN
  have nN : |val (r - q * s.2 + m) - N| ≤ P * (1 / 2 ^ 100) := by
    rw [hN, abs_le]
    constructor <;> linarith only [er'.1, er'.2, r1'.1, r1'.2, r2'.1, r2'.2, r3'.1, r3'.2, em'.1, em'.2, h1, h2, hqe, hPt', t9, xyl, xy0, p1]
  have nN' := abs_le.1 nN
  have N1 : |N| ≤ P * (27 / 8 / 2 ^ 53) := by
    rw [hN, abs_le]; constructor <;> linarith only [hqe'.1, hqe'.2, E.1, E.2, ep'.1, ep'.2, xy0, p1, hPt']
  have N1' := abs_le.1 N1
  have N2 : |N / P| ≤ 27 / 8 / 2 ^ 53 := by rw [abs_div, abs_of_pos xy0, div_le_iff₀ xy0]; linarith only [N1]
  have d0 : |val (r - q * s.2 + m) / val p - N / P| ≤ 1 / 2 ^ 99 := by
    rw [show val (r - q * s.2 + m) / val p - N / P = ((val (r - q * s.2 + m) - N) + N / P * (P - val p)) / val p by field_simp; ring,
      abs_div, abs_of_pos pp, div_le_iff₀ pp]
    have a1 := abs_add_le (val (r - q * s.2 + m) - N) (N / P * (P - val p))
    have a2 : |N / P * (P - val p)| ≤ 27 / 8 / 2 ^ 53 * (P * (1 / 2 ^ 52)) := by
      rw [abs_mul]; refine mul_le_mul N2 ?_ (abs_nonneg _) (by positivity)
      rw [abs_le]; constructor <;> linarith only [p0, p1]
    linarith only [a1, a2, nN, p0, xy0]
  have d1 := abs_le_of_sub d0
  obtain ⟨fd, vd⟩ := div_ok g3 fp pp.ne' (d1.trans (by linarith only [N2, show (27 : ℝ) / 8 / 2 ^ 53 + 1 / 2 ^ 99 ≤ 2 ^ 64 by norm_num]))
  have rd := rn_err (val (r - q * s.2 + m) / val p)
  rw [← vd] at rd
  have t200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 110 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have d2 : |val ((r - q * s.2 + m) / p) - N / P| ≤ 5 / 4 / 2 ^ 99 := by
    have := abs_sub_le (val ((r - q * s.2 + m) / p)) (val (r - q * s.2 + m) / val p) (N / P)
    linarith only [this, rd, d0, d1, N2, t200]
  have hq : val q * (val x + val y) = P - N := by rw [hN, ← ve]; ring
  have P0 : 0 < P - N := by linarith only [N1'.2, xy0]
  have hw0 : |N / (P - N) - N / P| ≤ 1 / 2 ^ 100 := by
    rw [show N / (P - N) - N / P = (N / P) * (N / (P - N)) by field_simp; ring, abs_mul]
    have : |N / (P - N)| ≤ 7 / 2 / 2 ^ 53 := by
      rw [abs_div, abs_of_pos P0, div_le_iff₀ P0]; linarith only [N1, N1'.2, xy0]
    exact (mul_le_mul N2 this (abs_nonneg _) (by positivity)).trans (by norm_num)
  refine ⟨fq, fd, ?_, ?_, ?_, N / (P - N), ?_, ?_, ?_⟩
  · linarith only [eq'.1, q0, hy, y0, Qp, mul_le_mul_of_nonneg_right q1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 80 by positivity)]
  · linarith only [eq'.2, q1, Qp]
  · linarith only [abs_le_of_sub d2, N2]
  · linarith only [abs_le_of_sub hw0, N2]
  · have := abs_sub_le (val ((r - q * s.2 + m) / p)) (N / P) (N / (P - N))
    rw [abs_sub_comm (N / P)] at this
    linarith only [this, d2, hw0]
  · have S0 : val x + val y ≠ 0 := by linarith only [x0, y0]
    rw [div_eq_iff S0, show val q * (1 + N / (P - N)) * (val x + val y) = val q * (val x + val y) * (1 + N / (P - N)) by ring, hq]
    field_simp; ring

/-- `log y` for `b < 1`. -/
noncomputable def lnYR (X Y : ℝ) : ℝ := if X < 1 then Real.log (X * Y / (X + Y)) else Real.log Y

/-- **`log(ab/(a + b))`** for `a < 1`, `log b` for `b < 1 ≤ a`. -/
theorem lnY_ap (f : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hy : 1 / 2 ^ 70 ≤ val y) (hy1 : val y < 1) (hyx : val y ≤ val x) :
    Ap (lnY f T x y) (lnYR (val x) (val y)) (31 / 2 ^ 73) 53 := by
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have low : ∀ {q : ℝ}, 1 / 2 ^ 72 ≤ q → q ≤ 1 → |Real.log q| ≤ 50 := fun {q} h1 h2 => by
    have h3 := Real.log_le_log (by positivity) h1
    rw [one_div, Real.log_inv, Real.log_pow] at h3
    push_cast at h3
    rw [abs_of_nonpos (Real.log_nonpos (le_trans (by positivity) h1) h2)]
    linarith only [h3, Mathri.Real.log2_lt]
  have key : ∀ {X d : Binary64} {w : ℝ}, Fin64 X → Fin64 d → 1 / 2 ^ 72 ≤ val X → val X < 1 → |w| ≤ 1 / 2 ^ 50 → |val d - w| ≤ 1 / 2 ^ 97 →
      |val d| ≤ 1 / 2 ^ 51 → Ap (addLo (lnF f T X) d) (Real.log (val X * (1 + w))) (31 / 2 ^ 73) 53 := fun fX fd h1 h2 h3 h4 h5 =>
    (lnC_ap f hT fX fd ((one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans h1) h2.ne (M := 52) h3 h4
      (by linarith only [low h1 h2.le]) (by norm_num) (by norm_num) (h5.trans (by norm_num))).1.mono (by norm_num) (by norm_num)
  unfold lnY lnYR
  by_cases hx : val x < 1
  · rw [ite_eq_left hx]
    obtain ⟨g1, g2, a1, a2, a3, w, a4, a5, a6⟩ := yOf_ok f fx fy hx hy hyx
    rw [a6]
    exact key g1 g2 a1 (by linarith only [a2]) a4 a5 a3
  · rw [ite_eq_right hx]
    unfold yOf
    rw [ite_eq_right (show ¬ x < d64 w1P by rw [lt_iff fx one_ok.1, one_ok.2]; exact hx)]
    have := key (w := 0) fy nil_ok.1 (le_trans (by norm_num) hy) hy1 (by norm_num) (by rw [nil_ok.2]; norm_num) (by rw [nil_ok.2]; norm_num)
    rwa [add_zero, mul_one] at this

end Mathri.Special.Beta.F64
