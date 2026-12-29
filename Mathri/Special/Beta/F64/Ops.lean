/-
The arithmetic of pairs behind the binary64 `beta` and `lbeta` (docs/beta64.md), with FMA (`b`) or without. `Ap p v ε M`: the
pair `p` is within `ε` of `v`, its leading part at most `M`, the other at most `M/2^44`. Sums (`addP`, `addD`) and products by a
double (`mulD`).
-/
module

public import Mathri.Special.F64.PairSum
public import Mathri.F64.MulAdd
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

structure Ap (p : Binary64 × Binary64) (v ε M : ℝ) : Prop where
  f1 : Fin64 p.1
  f2 : Fin64 p.2
  err : |val p.1 + val p.2 - v| ≤ ε
  hi : |val p.1| ≤ M
  lo : |val p.2| ≤ M / 2 ^ 44

theorem Ap.mono {p : Binary64 × Binary64} {v ε M ε' M' : ℝ} (h : Ap p v ε M) (h1 : ε ≤ ε') (h2 : M ≤ M') : Ap p v ε' M' :=
  ⟨h.f1, h.f2, h.err.trans h1, h.hi.trans h2, h.lo.trans (div_le_div_of_nonneg_right h2 (by positivity))⟩

theorem Ap.of_near {p : Binary64 × Binary64} {v w ε δ M : ℝ} (h : Ap p v ε M) (h1 : |v - w| ≤ δ) : Ap p w (ε + δ) M :=
  ⟨h.f1, h.f2, by have := abs_add_le (val p.1 + val p.2 - v) (v - w); rw [sub_add_sub_cancel] at this; linarith only [this, h.err, h1],
    h.hi, h.lo⟩

theorem Ap.nonneg {p : Binary64 × Binary64} {v ε M : ℝ} (h : Ap p v ε M) : 0 ≤ M := (abs_nonneg _).trans h.hi

private theorem two900 : (2 : ℝ) ^ 80 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
private theorem two1000 : (2 : ℝ) ^ 85 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
private theorem tiny1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)

/-- `p` with its leading part rounded from the whole. -/
def normP (p : Binary64 × Binary64) : Binary64 × Binary64 := t2s p.1 p.2

/-- **A pair from any two doubles**. -/
theorem normP_ap {p : Binary64 × Binary64} {v ε M : ℝ} (f1 : Fin64 p.1) (f2 : Fin64 p.2) (he : |val p.1 + val p.2 - v| ≤ ε)
    (hM : (|val p.1| + |val p.2|) * (129 / 128) ≤ M) (h0 : 1 / 2 ^ 120 ≤ M) (h1 : M ≤ 2 ^ 80) : Ap (normP p) v ε M := by
  have a1 := abs_nonneg (val p.1); have a2 := abs_nonneg (val p.2)
  obtain ⟨g1, g2, v1, e⟩ := t2s_spec f1 f2 (by linarith only [hM, h1, two900, a2, a1]) (by linarith only [hM, h1, two900, a2, a1])
  have r := rn_err (val p.1 + val p.2)
  rw [← v1] at r
  have r1 := abs_le_of_sub r
  have s := abs_add_le (val p.1) (val p.2)
  refine ⟨g1, g2, by unfold normP; rw [e]; exact he, by unfold normP; linarith only [r1, s, hM, h0, a1, a2], ?_⟩
  unfold normP
  rw [show val (t2s p.1 p.2).2 = -(val (t2s p.1 p.2).1 - (val p.1 + val p.2)) by linarith only [e], abs_neg]
  linarith only [r, s, hM, h0, a1, a2]

/-- `p + q`. -/
def addP (p q : Binary64 × Binary64) : Binary64 × Binary64 :=
  ((t2s p.1 q.1).1, (t2s p.1 q.1).2 + (p.2 + q.2))

/-- `p + c`. -/
def addD (p : Binary64 × Binary64) (c : Binary64) : Binary64 × Binary64 :=
  ((t2s p.1 c).1, (t2s p.1 c).2 + p.2)

private theorem t2s_ap {x y : Binary64} {M N : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ M) (hy : |val y| ≤ N)
    (h1 : 1 / 2 ^ 120 ≤ M + N) (h2 : M + N ≤ 2 ^ 80) :
    Fin64 (t2s x y).1 ∧ Fin64 (t2s x y).2 ∧ val (t2s x y).1 + val (t2s x y).2 = val x + val y ∧
      |val (t2s x y).1| ≤ (M + N) * (129 / 128) ∧ |val (t2s x y).2| ≤ (M + N) / 2 ^ 52 := by
  have m0 := (abs_nonneg _).trans hx
  have n0 := (abs_nonneg _).trans hy
  obtain ⟨f1, f2, v1, e⟩ := t2s_spec fx fy (hx.trans (by linarith only [h2, n0, two900])) (hy.trans (by linarith only [h2, m0, two900]))
  have r := rn_err (val x + val y)
  rw [← v1] at r
  have s := (abs_add_le (val x) (val y)).trans (add_le_add hx hy)
  have r1 := abs_le_of_sub r
  refine ⟨f1, f2, e, by linarith only [r1, s, h1], ?_⟩
  rw [show val (t2s x y).2 = -(val (t2s x y).1 - (val x + val y)) by linarith only [e], abs_neg]
  linarith only [r, s, h1]

/-- **A sum**. -/
theorem addP_ap {p q : Binary64 × Binary64} {v w ε δ M N : ℝ} (hp : Ap p v ε M) (hq : Ap q w δ N)
    (h1 : 1 / 2 ^ 120 ≤ M + N) (h2 : M + N ≤ 2 ^ 80) :
    Ap (addP p q) (v + w) (ε + δ + (M + N) / 2 ^ 95) ((M + N) * (129 / 128)) := by
  obtain ⟨f1, f2, e, a1, a2⟩ := t2s_ap hp.f1 hq.f1 hp.hi hq.hi h1 h2
  have b0 := (abs_add_le (val p.2) (val q.2)).trans (add_le_add hp.lo hq.lo)
  obtain ⟨g1, -, r1⟩ := op_add hp.f2 hq.f2 (b0.trans (by linarith only [h2, two1000]))
  have r1' := abs_le_of_sub r1
  have b1 := abs_add_le (val (t2s p.1 q.1).2) (val (p.2 + q.2))
  have t := tiny1000
  obtain ⟨g2, -, r2⟩ := op_add f2 g1 (b1.trans (by linarith only [a2, r1', b0, h2, two1000, t]))
  have r2' := abs_le_of_sub r2
  refine ⟨f1, g2, ?_, a1, ?_⟩
  · unfold addP; dsimp only
    rw [show val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (v + w) =
      (val p.1 + val p.2 - v) + (val q.1 + val q.2 - w) + (val ((t2s p.1 q.1).2 + (p.2 + q.2)) -
        (val (t2s p.1 q.1).2 + val (p.2 + q.2))) + (val (p.2 + q.2) - (val p.2 + val q.2)) by linarith only [e]]
    have s1 := abs_add_le (val p.1 + val p.2 - v) (val q.1 + val q.2 - w)
    have s2 := abs_add_le ((val p.1 + val p.2 - v) + (val q.1 + val q.2 - w)) (val ((t2s p.1 q.1).2 + (p.2 + q.2)) -
        (val (t2s p.1 q.1).2 + val (p.2 + q.2)))
    have s3 := abs_add_le ((val p.1 + val p.2 - v) + (val q.1 + val q.2 - w) + (val ((t2s p.1 q.1).2 + (p.2 + q.2)) -
        (val (t2s p.1 q.1).2 + val (p.2 + q.2)))) (val (p.2 + q.2) - (val p.2 + val q.2))
    linarith only [s1, s2, s3, hp.err, hq.err, r1, r2, b0, b1, a2, r1', h1, t]
  · unfold addP; dsimp only
    linarith only [r2', b1, a2, r1', b0, h1, t]

/-- **A sum with a double**. -/
theorem addD_ap {p : Binary64 × Binary64} {c : Binary64} {v ε M N : ℝ} (hp : Ap p v ε M) (fc : Fin64 c) (hc : |val c| ≤ N)
    (h1 : 1 / 2 ^ 120 ≤ M + N) (h2 : M + N ≤ 2 ^ 80) :
    Ap (addD p c) (v + val c) (ε + (M + N) / 2 ^ 95) ((M + N) * (129 / 128)) := by
  obtain ⟨f1, f2, e, a1, a2⟩ := t2s_ap hp.f1 fc hp.hi hc h1 h2
  have b0 := hp.lo
  have n0 := (abs_nonneg _).trans hc
  have b1 := abs_add_le (val (t2s p.1 c).2) (val p.2)
  have t := tiny1000
  obtain ⟨g2, -, r2⟩ := op_add f2 hp.f2 (b1.trans (by linarith only [a2, b0, h2, two1000, n0]))
  have r2' := abs_le_of_sub r2
  refine ⟨f1, g2, ?_, a1, ?_⟩
  · unfold addD; dsimp only
    rw [show val (t2s p.1 c).1 + val ((t2s p.1 c).2 + p.2) - (v + val c) =
      (val p.1 + val p.2 - v) + (val ((t2s p.1 c).2 + p.2) - (val (t2s p.1 c).2 + val p.2)) by linarith only [e]]
    refine (abs_add_le _ _).trans ?_
    linarith only [hp.err, r2, b0, b1, a2, h1, t, n0]
  · unfold addD; dsimp only
    linarith only [r2', b1, a2, b0, h1, t, n0]

/-- `p + d`, `d` small. -/
def addLo (p : Binary64 × Binary64) (d : Binary64) : Binary64 × Binary64 := (p.1, p.2 + d)

theorem addLo_ap {p : Binary64 × Binary64} {d : Binary64} {v ε M : ℝ} (hp : Ap p v ε M) (fd : Fin64 d)
    (hd : |val d| ≤ M / 2 ^ 52) (hM0 : 1 / 2 ^ 120 ≤ M) (hM : M ≤ 2 ^ 80) :
    Ap (addLo p d) (v + val d) (ε + M / 2 ^ 96) (M * (129 / 128)) := by
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 250 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t' : (2 : ℝ) ^ 80 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have s := abs_add_le (val p.2) (val d)
  have l := hp.lo
  obtain ⟨g, -, e⟩ := op_add hp.f2 fd (s.trans (by linarith only [l, hd, hM, t', hM0]))
  have e' := abs_le_of_sub e
  refine ⟨hp.f1, g, ?_, by unfold addLo; linarith only [hp.hi, hM0], by unfold addLo; dsimp only; linarith only [e', s, l, hd, t, hM0]⟩
  unfold addLo; dsimp only
  rw [show val p.1 + val (p.2 + d) - (v + val d) = (val p.1 + val p.2 - v) + (val (p.2 + d) - (val p.2 + val d)) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [hp.err, e, s, l, hd, t, hM0]

/-- `-p`. -/
def negP (p : Binary64 × Binary64) : Binary64 × Binary64 := (-p.1, -p.2)

theorem negP_ap {p : Binary64 × Binary64} {v ε M : ℝ} (h : Ap p v ε M) : Ap (negP p) (-v) ε M := by
  refine ⟨neg_fin h.f1, neg_fin h.f2, ?_, ?_, ?_⟩
  · unfold negP; dsimp only
    rw [val_neg h.f1, val_neg h.f2, show -val p.1 + -val p.2 - -v = -(val p.1 + val p.2 - v) by ring, abs_neg]; exact h.err
  · unfold negP; dsimp only; rw [val_neg h.f1, abs_neg]; exact h.hi
  · unfold negP; dsimp only; rw [val_neg h.f2, abs_neg]; exact h.lo

/-! ## Products -/

/-- `mulE_spec` for wide factors. -/
theorem mulE_wide (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val x|)
    (hx1 : |val x| ≤ 2 ^ (500 : ℤ)) (hy0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val y|) (hy1 : |val y| ≤ 2 ^ (500 : ℤ))
    (hxy : |val x * val y| ≤ 2 ^ (900 : ℤ)) :
    Fin64 (x * y) ∧ Fin64 (mulE b x y (x * y)) ∧ |val (x * y) - val x * val y| ≤ |val x * val y| / 2 ^ 53 + 1 / 2 ^ 1000 ∧
      |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ |val x * val y| / 2 ^ 105 + 1 / 2 ^ 999 := by
  have t9 : (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 := by norm_cast
  have t1 : (2 : ℝ) ^ 900 * 4 ≤ 2 ^ 1000 := by norm_num
  have h0 := abs_nonneg (val x * val y)
  rw [t9] at hxy
  obtain ⟨fp, vp, ep⟩ := op_mul fx fy (hxy.trans (by linarith only [t1, h0, hxy]))
  have ep' : |val (x * y) - val x * val y| ≤ |val x * val y| / 2 ^ 53 + 1 / 2 ^ 1000 := by linarith only [ep]
  cases b
  · obtain ⟨-, f, v⟩ := dkP_spec fx fy hx0 hx1 hy0 hy1 (hxy.trans (by
      rw [show (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 by norm_cast]; linarith only [t1, h0, hxy]))
    refine ⟨fp, f, ep', ?_⟩
    simp only [mulE, Bool.false_eq_true, ite_false]
    rw [v, sub_self, abs_zero]; positivity
  · simp only [mulE, ite_true]
    have e1 : val x * val y + val (-(x * y)) = -(val (x * y) - val x * val y) := by rw [val_neg fp]; ring
    have hb : |val x * val y + val (-(x * y))| ≤ |val x * val y| / 2 ^ 53 + 1 / 2 ^ 1000 := by rwa [e1, abs_neg]
    have f : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin fp) (by
      have := big900
      have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have t3 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
      linarith only [hb, hxy, this, h0, t1, t2, t3])
    have e2 := rerr (val x * val y + val (-(x * y)))
    rw [← fma_val f] at e2
    refine ⟨fp, f, ep', ?_⟩
    rw [show val x * val y - val (x * y) = val x * val y + val (-(x * y)) by rw [val_neg fp]; ring]
    have t : (1 : ℝ) / 2 ^ 999 = 2 * (1 / 2 ^ 1000) := by norm_num
    have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
    rw [t]
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    linarith only [e2, hb, h0, t0]

/-- **`x·y + z`**, one rounding or two. -/
theorem ma_wide (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h1 : |val x * val y| ≤ 2 ^ 900)
    (h2 : |val z| ≤ 2 ^ 900) : Fin64 (ma b x y z) ∧
      |val (ma b x y z) - (val x * val y + val z)| ≤
        |val x * val y + val z| / 2 ^ 53 + |val x * val y| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + 1 / 2 ^ 998 := by
  have t1 : (2 : ℝ) ^ 900 * 8 ≤ 2 ^ 1000 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 998 = 4 * (1 / 2 ^ 1000) := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have t4 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have s := abs_add_le (val x * val y) (val z)
  have p0 := abs_nonneg (val x * val y)
  rw [t2]
  cases b
  · obtain ⟨f1, -, e1⟩ := op_mul fx fy (by linarith only [t1, h1, t4])
    have e1' := abs_le_of_sub e1
    have s2 := abs_add_le (val (x * y)) (val z)
    obtain ⟨f2, -, e2⟩ := op_add f1 fz (by linarith only [s2, e1', h1, h2, t1, t3, t4])
    refine ⟨f2, ?_⟩
    have s3 := abs_add_le (val (x * y) - val x * val y) (val x * val y + val z)
    rw [show val (x * y) - val x * val y + (val x * val y + val z) = val (x * y) + val z by ring] at s3
    have s4 := abs_add_le (val (x * y + z) - (val (x * y) + val z)) (val (x * y) - val x * val y)
    rw [show val (x * y + z) - (val (x * y) + val z) + (val (x * y) - val x * val y) =
      val (x * y + z) - (val x * val y + val z) by ring] at s4
    refine le_trans (by simpa [ma] using s4) ?_
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    linarith only [s3, e1, e2, p0, t0]
  · have f := fma_fin fx fy fz (by have := big900; linarith only [s, h1, h2, this, t1, t4])
    have e := rerr (val x * val y + val z)
    rw [← fma_val f] at e
    refine ⟨f, ?_⟩
    simp only [ma, ite_true]
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    linarith only [e, p0, t0]

/-- `k·p`. -/
def mulD (b : Bool) (k : Binary64) (p : Binary64 × Binary64) : Binary64 × Binary64 :=
  (k * p.1, ma b k p.2 (mulE b k p.1 (k * p.1)))

/-- **A product by a double**. -/
theorem mulD_ap (b : Bool) {p : Binary64 × Binary64} {k : Binary64} {v ε M : ℝ} (hp : Ap p v ε M) (fk : Fin64 k)
    (hk0 : 1 / 2 ^ 150 ≤ |val k|) (hk1 : |val k| ≤ 2 ^ 70) (hl : 1 / 2 ^ 80 ≤ |val p.1|) (hM : M ≤ 2 ^ 12) :
    Ap (mulD b k p) (val k * v) (|val k| * ε + |val k| * M / 2 ^ 95 + 1 / 2 ^ 190) (|val k| * M * (129 / 128)) := by
  have t1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 150 := by norm_num
  have t1' : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 80 := by norm_num
  have t2 : (2 : ℝ) ^ 70 ≤ 2 ^ (500 : ℤ) := by norm_num
  have t3 : (2 : ℝ) ^ 82 ≤ 2 ^ (900 : ℤ) := by norm_num
  have k0 := abs_nonneg (val k)
  have M0 := hp.nonneg
  have pr : |val k * val p.1| ≤ |val k| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp.hi k0
  have pl : |val k * val p.2| ≤ |val k| * M / 2 ^ 44 := by
    rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hp.lo k0
  have kM : |val k| * M ≤ 2 ^ 82 := (mul_le_mul hk1 hM M0 (by positivity)).trans (by norm_num)
  have kM0 : 1 / 2 ^ 230 ≤ |val k| * M := le_trans (by norm_num) (mul_le_mul hk0 (hl.trans hp.hi) (by positivity) k0)
  obtain ⟨g1, g2, e1, e2⟩ := mulE_wide b fk hp.f1 (t1.trans hk0) (hk1.trans t2) ((t1.trans t1').trans hl)
    ((hp.hi.trans hM).trans (le_trans (by norm_num) t2)) ((pr.trans kM).trans t3)
  have e2' := abs_le_of_sub e2
  have e1' := abs_sub_comm (val (k * p.1)) (val k * val p.1)
  have t : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 250 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 250 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t'' : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 250 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have b1 := abs_add_le (val k * val p.2) (val (mulE b k p.1 (k * p.1)))
  have sz : |val k * val p.2 + val (mulE b k p.1 (k * p.1))| ≤ |val k| * M / 2 ^ 44 * (1 + 1 / 2 ^ 8) := by
    linarith only [b1, e2', e1, e1', pr, pl, t, t', kM0]
  obtain ⟨g4, e4⟩ := ma_wide b fk hp.f2 g2 (pl.trans (by linarith only [kM, two900]))
    (e2'.trans (by linarith only [e1, e1', pr, t, t', kM0, kM, two900]))
  have e4' := abs_le_of_sub e4
  have hv : |val k * (val p.1 + val p.2 - v)| ≤ |val k| * ε := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp.err k0
  have e1'' := abs_le_of_sub e1
  refine ⟨g1, g4, ?_, by unfold mulD; dsimp only; linarith only [e1'', pr, t', kM0], by unfold mulD; dsimp only; linarith only [e4', sz, pl, t'', kM0]⟩
  unfold mulD; dsimp only
  rw [show val (k * p.1) + val (ma b k p.2 (mulE b k p.1 (k * p.1))) - val k * v = val k * (val p.1 + val p.2 - v) +
    (val (mulE b k p.1 (k * p.1)) - (val k * val p.1 - val (k * p.1))) +
    (val (ma b k p.2 (mulE b k p.1 (k * p.1))) - (val k * val p.2 + val (mulE b k p.1 (k * p.1)))) by ring]
  have s1 := abs_add_le (val k * (val p.1 + val p.2 - v)) (val (mulE b k p.1 (k * p.1)) - (val k * val p.1 - val (k * p.1)))
  have s2 := abs_add_le (val k * (val p.1 + val p.2 - v) + (val (mulE b k p.1 (k * p.1)) - (val k * val p.1 - val (k * p.1))))
    (val (ma b k p.2 (mulE b k p.1 (k * p.1))) - (val k * val p.2 + val (mulE b k p.1 (k * p.1))))
  linarith only [s1, s2, hv, e2, e4, sz, pr, pl, t, t', t'', kM0]

/-! ## The programs -/

section
variable {Γ : List Ty} (pool : Nat → Binary32) (ρ : Env Γ)

/-- `addP` on `[q2, q1, p2, p1, …]`. -/
def addPIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "S" (.add64 (v# 3) (v# 1)) <|
  .let_ "B" (.sub64 (v# 0) (v# 4)) <|
  .tcons (v# 1) (.tcons (.add64 (.add64 (.sub64 (v# 5) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 3) (v# 0)))
    (.add64 (v# 4) (v# 2))) .tnil)

theorem addPIR_eval (a b c d : Binary64) : (addPIR (Γ := Γ)).evalP pool (.cons d (.cons c (.cons b (.cons a ρ)))) =
    ((addP (a, b) (c, d)).1, (addP (a, b) (c, d)).2, ()) := by
  simp only [addPIR, addP, t2s, Exp.evalP, Env.get]

/-- `addD` on `[c, p2, p1, …]`. -/
def addDIR : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "S" (.add64 (v# 2) (v# 0)) <|
  .let_ "B" (.sub64 (v# 0) (v# 3)) <|
  .tcons (v# 1) (.tcons (.add64 (.add64 (.sub64 (v# 4) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))
    (v# 3)) .tnil)

theorem addDIR_eval (a b c : Binary64) : (addDIR (Γ := Γ)).evalP pool (.cons c (.cons b (.cons a ρ))) =
    ((addD (a, b) c).1, (addD (a, b) c).2, ()) := by
  simp only [addDIR, addD, t2s, Exp.evalP, Env.get]

theorem maIR_evalP (b : Bool) (x y z : Exp Γ .f64) :
    (maIR b x y z).evalP pool ρ = ma b (x.evalP pool ρ) (y.evalP pool ρ) (z.evalP pool ρ) := by cases b <;> rfl

/-- `mulD` on `[p2, p1, k, …]`. -/
def mulDIR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "P" (.mul64 (v# 2) (v# 1)) <|
  .tcons (v# 0) (.tcons (maIR b (v# 3) (v# 1) (mulEIR b (v# 3) (v# 2) (v# 0))) .tnil)

theorem mulDIR_eval (b : Bool) (k h l : Binary64) : (mulDIR (Γ := Γ) b).evalP pool (.cons l (.cons h (.cons k ρ))) =
    ((mulD b k (h, l)).1, (mulD b k (h, l)).2, ()) := by
  simp only [mulDIR, mulD, Exp.evalP, Env.get, maIR_evalP, mulEIR_eval]

end

end Mathri.Special.Beta.F64
