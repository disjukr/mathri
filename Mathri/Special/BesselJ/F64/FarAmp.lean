/-
The last product of the binary64 Bessel functions of large arguments: the pair of the amplitude times the pair of the sine (`mulW`),
with its relative error before the last sum (`mulW_spec`).
-/
module

public import Mathri.Special.BesselI.F64.Root
import Mathri.Special.F64.PairIv
import Mathri.F64.Exact
import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `(p + l)·(wh + wl)` less the rounded `p·wh`. -/
def mulW (b : Bool) (p l wh wl : Binary64) : Binary64 := mulE b p wh (p * wh) + ma b p wl (l * (wh + wl))

/-- The errors of `mulW`, `X = |V·W|`. -/
private theorem mulW_real {V W p l h k r m1 m2 m3 m4 e ε δ X : ℝ} (hV0 : 1 / 64 ≤ V) (hW : 1 / 2 ^ 80 ≤ |W|) (hX : X = V * |W|)
    (h1 : |p + l - V| ≤ ε * V) (h2 : |l| ≤ 1 / 2 ^ 8 * V) (h3 : |h + k - W| ≤ δ * |W|) (h4 : |k| ≤ 1 / 2 ^ 6 * |W|)
    (hε : ε ≤ 1 / 2 ^ 50) (hδ : δ ≤ 1 / 2 ^ 50) (ε0 : 0 ≤ ε)
    (g1 : |e - (p * h - r)| ≤ 1 / 2 ^ 300) (g2 : |m1 - (h + k)| ≤ 1 / 2 ^ 53 * |h + k| + 1 / 2 ^ 1000)
    (g3 : |m2 - l * m1| ≤ 1 / 2 ^ 53 * |l * m1| + 1 / 2 ^ 1000)
    (g4 : |m3 - (p * k + m2)| ≤ |p * k + m2| / 2 ^ 53 + |p * k| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + 1 / 2 ^ 998)
    (g5 : |m4 - (e + m3)| ≤ 1 / 2 ^ 53 * |e + m3| + 1 / 2 ^ 1000) (g6 : |r - p * h| ≤ 1 / 2 ^ 53 * |p * h| + 1 / 2 ^ 1000) :
    |r + m4 - V * W| ≤ (ε + δ + 5 / 2 ^ 59) * X ∧ |r| ≤ 5 / 4 * X ∧ |m4| ≤ 1 / 16 * X := by
  have V0 : 0 < V := by linarith only [hV0]
  have w0 := abs_nonneg W
  have hX0 : 1 / 2 ^ 90 ≤ X := by
    rw [hX]; exact le_trans (by norm_num) (mul_le_mul hV0 hW (by positivity) V0.le)
  have t0 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 300 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t2 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 * X := le_trans (by norm_num) (mul_le_mul_of_nonneg_left hX0 (by positivity))
  have p1 : |p| ≤ 65 / 64 * V := by
    have a := abs_add_le (p + l - V) (V - l)
    have b := abs_sub V l
    rw [show p + l - V + (V - l) = p by ring] at a
    rw [abs_of_pos V0] at b
    have := mul_le_mul_of_nonneg_right hε V0.le
    linarith only [a, b, h1, h2, this, V0]
  have p2 : |h + k| ≤ (1 + 1 / 2 ^ 50) * |W| := by
    have a := abs_le_of_sub h3
    have := mul_le_mul_of_nonneg_right hδ w0
    linarith only [a, this]
  have p3 : |h| ≤ 65 / 64 * |W| + 1 / 2 ^ 50 * |W| := by
    have a := abs_sub (h + k) k
    rw [add_sub_cancel_right] at a
    linarith only [a, p2, h4]
  have q : ∀ {a b A B : ℝ}, |a| ≤ A * V → |b| ≤ B * |W| → 0 ≤ A → |a * b| ≤ A * B * X := by
    intro a b A B ha hb hA
    rw [abs_mul, hX]
    exact (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hA V0.le)).trans (le_of_eq (by ring))
  have k1 := q p1 (h4) (by norm_num)
  have k2 := q p1 (p3.trans (le_of_eq (add_mul _ _ _).symm)) (by norm_num)
  have m1b : |m1| ≤ (1 + 1 / 2 ^ 48) * |W| := by
    have a := abs_le_of_sub g2
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * |W| := t1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hW (by positivity)))
    linarith only [a, p2, this, w0]
  have k3 := q h2 m1b (by norm_num)
  have d1 : |l * (m1 - (h + k))| ≤ 1 / 2 ^ 8 * (1 / 2 ^ 52) * X := by
    refine q h2 (g2.trans ?_) (by norm_num)
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * |W| := t1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hW (by positivity)))
    linarith only [p2, this, w0]
  have m2b := abs_le_of_sub g3
  have s3 := abs_add_le (p * k) m2
  have m3b := abs_le_of_sub g4
  have e0 := abs_le_of_sub g1
  rw [abs_sub_comm] at g6
  have s4 := abs_add_le e m3
  have m4b := abs_le_of_sub g5
  have rb := abs_sub (p * h) (p * h - r)
  rw [sub_sub_cancel] at rb
  have F : |(p + l) * (h + k) - V * W| ≤ (ε + δ + 1 / 2 ^ 90) * X := by
    rw [show (p + l) * (h + k) - V * W = (p + l - V) * (h + k) + V * (h + k - W) by ring]
    refine (abs_add_le _ _).trans ?_
    have a := q h1 p2 ε0
    have b := q (a := V) (A := 1) (by rw [abs_of_pos V0, one_mul]) h3 zero_le_one
    have c : ε * (1 / 2 ^ 50) * X ≤ 1 / 2 ^ 90 * X := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hX0, (by positivity : (0 : ℝ) < 1 / 2 ^ 84)])
      exact (mul_le_mul_of_nonneg_right hε (by positivity)).trans (by norm_num)
    linarith only [a, b, c]
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) hX0
  refine ⟨?_, by linarith only [rb, k2, g6, t1, t2, X0], by linarith only [m4b, s4, e0, m3b, s3, m2b, k3, k1, g6, k2, t0, t1, t2, X0]⟩
  rw [show r + m4 - V * W = (m4 - (e + m3)) + (e - (p * h - r)) + (m3 - (p * k + m2)) + (m2 - l * m1) + l * (m1 - (h + k)) +
    ((p + l) * (h + k) - V * W) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) F).trans ?_)
  linarith only [g1, g3, g4, g5, d1, s4, e0, m3b, s3, m2b, k3, k1, g6, k2, t0, t1, t2, X0]

/-- **The product**, before the last sum. -/
theorem mulW_spec (b : Bool) {p l wh wl : Binary64} {V W ε ν δ : ℝ} (P : Pr p l V ε ν) (fh : Fin64 wh) (fk : Fin64 wl)
    (hV0 : 1 / 64 ≤ V) (hV1 : V ≤ 4) (hν : ν ≤ 1 / 2 ^ 8) (ε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 50) (hW : 1 / 2 ^ 80 ≤ |W|) (hW1 : |W| ≤ 2)
    (h3 : |val wh + val wl - W| ≤ δ * |W|) (h4 : |val wl| ≤ 1 / 2 ^ 6 * |W|) (hδ : δ ≤ 1 / 2 ^ 50) :
    Fin64 (p * wh) ∧ Fin64 (mulW b p l wh wl) ∧ |val (p * wh) + val (mulW b p l wh wl)| ≤ 16 ∧
      |val (p * wh) + val (mulW b p l wh wl) - V * W| ≤ (ε + δ + 5 / 2 ^ 59) * |V * W| := by
  obtain ⟨fp, fl, h1, h2⟩ := P
  have V0 : 0 < V := by linarith only [hV0]
  have w0 := abs_nonneg W
  have h2' : |val l| ≤ 1 / 2 ^ 8 * V := h2.trans (mul_le_mul_of_nonneg_right hν V0.le)
  have bp : |val p| ≤ 8 := by
    have a := abs_add_le (val p + val l - V) (V - val l)
    have b := abs_sub V (val l)
    rw [show val p + val l - V + (V - val l) = val p by ring] at a
    rw [abs_of_pos V0] at b
    have := mul_le_mul_of_nonneg_right hε V0.le
    linarith only [a, b, h1, h2', this, V0, hV1]
  have bl : |val l| ≤ 1 := by linarith only [h2', hV1]
  have bk : |val wl| ≤ 1 := by linarith only [h4, hW1]
  have bs : |val wh + val wl| ≤ 3 := by
    have a := abs_le_of_sub h3
    have := mul_le_mul_of_nonneg_right hδ w0
    linarith only [a, this, hW1]
  have bh : |val wh| ≤ 4 := by
    have a := abs_sub (val wh + val wl) (val wl)
    rw [add_sub_cancel_right] at a
    linarith only [a, bs, bk]
  have pr : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → 0 ≤ A → |a * b| ≤ A * B := fun ha hb hA => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA
  have B : ∀ {x : ℝ}, x ≤ 2 ^ 11 → x ≤ 2 ^ 1000 := fun h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have z : (1 : ℝ) / 2 ^ 998 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have z' : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have bph := pr bp bh (by norm_num)
  obtain ⟨f1, g1⟩ := mulE_err300 b fp fh (bp.trans (by norm_num)) (bh.trans (by norm_num)) (bph.trans (by norm_num))
  obtain ⟨f6, -, g6⟩ := op_mul fp fh (B (bph.trans (by norm_num)))
  obtain ⟨f2, -, g2⟩ := op_add fh fk (B (bs.trans (by norm_num)))
  have b2 : |val (wh + wl)| ≤ 5 := by have := abs_le_of_sub g2; linarith only [this, bs, z']
  have b3 := pr bl b2 zero_le_one
  obtain ⟨f3, -, g3⟩ := op_mul fl f2 (B (b3.trans (by norm_num)))
  have b3' : |val (l * (wh + wl))| ≤ 11 := by have := abs_le_of_sub g3; linarith only [this, b3, z']
  have b4 := pr bp bk (by norm_num)
  have T : (2 : ℝ) ^ 11 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f4, g4⟩ := ma_wide b fp fk f3 (b4.trans (by linarith only [T])) (b3'.trans (by linarith only [T]))
  have b5 : |val (ma b p wl (l * (wh + wl)))| ≤ 40 := by
    have a := abs_le_of_sub g4
    have c := abs_add_le (val p * val wl) (val (l * (wh + wl)))
    linarith only [a, c, b3', b4, z]
  have b6 : |val (mulE b p wh (p * wh))| ≤ 100 := by
    have a := abs_le_of_sub g1
    have c := abs_sub (val p * val wh) (val (p * wh))
    have d := abs_le_of_sub g6
    have e : (1 : ℝ) / 2 ^ 300 ≤ 1 := by norm_num
    linarith only [a, c, d, bph, e, z']
  obtain ⟨f5, -, g5⟩ := op_add f1 f4 (B ((abs_add_le _ _).trans (by linarith only [b5, b6])))
  obtain ⟨r1, r2, r3⟩ := mulW_real hV0 hW rfl h1 h2' h3 h4 hε hδ ε0 g1 g2 g3 g4 g5 g6
  have X4 : V * |W| ≤ 8 := (mul_le_mul hV1 hW1 w0 (by norm_num)).trans (by norm_num)
  rw [abs_mul V W, abs_of_pos V0]
  exact ⟨f6, f5, (abs_add_le _ _).trans (by unfold mulW; linarith only [r2, r3, X4]), r1⟩

end Mathri.Special.BesselJ.F64
