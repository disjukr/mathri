/-
Products of the signed pairs of `Mathri.Special.F64.DqS`.
-/
module

public import Mathri.Special.F64.DqSSub
public import Mathri.Special.F64.DqDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k E B : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

/-- **The product with a positive pair.** -/
theorem Ps.mul (b : Bool) (hp : Pr k n p X) (hq : Ps E B q Y) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 40) (hE' : E ≤ 1 / 2 ^ 52 * B) (E0 : 0 ≤ E)
    (Bl : 1 / 2 ^ 190 ≤ X * B) (B1 : X * B ≤ 32) (B2 : B ≤ 32) :
    Ps (X * E * (1 + 1 / 2 ^ 50) + (k + 128) / 2 ^ 100 * (X * B)) (X * B) (pMul b p q) (X * Y) := by
  have X0 := hp.pos
  have hB0 := hq.B0
  have Z0 : 0 < X * B := lt_of_lt_of_le (by positivity) Bl
  have B0 : 0 < B := pos_of_mul_pos_right Z0 X0.le
  have hE : E ≤ 1 / 2 ^ 50 * B := by linarith only [hE', B0]
  have hk' : k ≤ 2 ^ 50 := hk.trans (by norm_num)
  obtain ⟨x0, x1, -⟩ := hp.head_bounds hk'
  have y1 := hq.head hE
  have tiny : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 105 * (X * B) := by
    linarith only [Bl, (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 105 * (1 / 2 ^ 190))]
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  have big : (64 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have xy1 : |val p.1 * val q.1| ≤ (1 + 1 / 2 ^ 45) * (X * B) := by
    rw [abs_mul, abs_of_pos x0]
    refine (mul_le_mul x1 y1 (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 47) * X * ((1 + 1 / 2 ^ 48) * B) = (1 + 1 / 2 ^ 47) * (1 + 1 / 2 ^ 48) * (X * B) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) Z0.le
  obtain ⟨f1, f2, e1, e2⟩ := mulE_near b hp.fh hq.fh (by rw [abs_of_pos x0]; linarith only [x1, hp.hi, X0, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)])
    (by linarith only [y1, B2, B0, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)]) (by linarith only [xy1, B1, Z0, (by norm_num : (64 : ℝ) ≤ 2 ^ 11)])
  have c1 : |val p.1 * val q.2| ≤ 17 / 16 / 2 ^ 49 * (X * B) := by
    rw [abs_mul, abs_of_pos x0]
    refine (mul_le_mul x1 hq.ln' (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 47) * X * (1 / 2 ^ 49 * B) = (1 + 1 / 2 ^ 47) * (1 / 2 ^ 49) * (X * B) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) Z0.le
  have c2 : |val p.2 * val q.1| ≤ 17 / 16 / 2 ^ 48 * (X * B) := by
    rw [abs_mul]
    refine (mul_le_mul hp.ln y1 (abs_nonneg _) (by positivity)).trans ?_
    rw [show 1 / 2 ^ 48 * X * ((1 + 1 / 2 ^ 48) * B) = (1 + 1 / 2 ^ 48) * (1 / 2 ^ 48) * (X * B) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) Z0.le
  have c3 : |val p.2 * val q.2| ≤ 1 / 2 ^ 97 * (X * B) := by
    rw [abs_mul]
    refine (mul_le_mul hp.ln hq.ln' (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  obtain ⟨f3, -, e3⟩ := op_mul hp.fl hq.fh (by linarith only [c2, B1, Z0, big])
  have c2' : |val (p.2 * q.1)| ≤ 9 / 8 / 2 ^ 48 * (X * B) := by
    have := abs_sub_abs_le_abs_sub (val (p.2 * q.1)) (val p.2 * val q.1)
    linarith only [this, e3, c2, tiny, t2, Z0]
  obtain ⟨f4, e4⟩ := pFm_spec b hp.fh hq.fl f3 (M := 9 / 8 / 2 ^ 48 * (X * B)) (by linarith only [c1, Z0]) c2'
    (by linarith only [B1, Z0, (by norm_num : (64 : ℝ) ≤ 2 ^ 100)])
  set P := val (p.1 * q.1)
  set F := val (mulE b p.1 q.1 (p.1 * q.1))
  set G := val (pFm b p.1 q.2 (p.2 * q.1))
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have a3 := abs_le.1 e3
  have a4 := abs_le.1 e4
  have d1 := abs_le.1 c1
  have d2 := abs_le.1 c2
  have d3 := abs_le.1 c3
  have eg : |F + G| ≤ 5 / 2 / 2 ^ 48 * (X * B) := by
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, d1.1, d1.2, d2.1, d2.2, c2, xy1, tiny, t2, Z0]
  obtain ⟨f5, -, e5⟩ := op_add f2 f4 (by linarith only [eg, B1, Z0, big])
  have a5 := abs_le.1 e5
  set L := val (mulE b p.1 q.1 (p.1 * q.1) + pFm b p.1 q.2 (p.2 * q.1))
  have k60 : k / 2 ^ 100 ≤ 1 / 2 ^ 60 := by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]
  have ep : |(val p.1 + val p.2) * (val q.1 + val q.2) - X * Y| ≤ X * E * (1 + 1 / 2 ^ 50) + k / 2 ^ 100 * (X * B) := by
    have h1 := hp.err
    have h2 := hq.err
    set x := val p.1 + val p.2
    set y := val q.1 + val q.2
    rw [show x * y - X * Y = (x - X) * (y - Y) + X * (y - Y) + Y * (x - X) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos X0]
    have i1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have i2 := mul_le_mul_of_nonneg_left h2 X0.le
    have i3 := mul_le_mul hq.hB h1 (abs_nonneg _) hB0
    have XE : 0 ≤ X * E := mul_nonneg X0.le E0
    have i4 := mul_le_mul_of_nonneg_right k60 XE
    linarith only [i1, i2, i3, i4, XE]
  have a6 := abs_le.1 ep
  have XE : 0 ≤ X * E := mul_nonneg X0.le E0
  have hXY : |X * Y| ≤ X * B := by rw [abs_mul, abs_of_pos X0]; exact mul_le_mul_of_nonneg_left hq.hB X0.le
  have hE2 : X * E * (1 + 1 / 2 ^ 50) + (k + 48) / 2 ^ 100 * (X * B) ≤ 1 / 2 ^ 50 * (X * B) := by
    have h1 := mul_le_mul_of_nonneg_left hE' X0.le
    have h2 := mul_le_mul_of_nonneg_right k60 Z0.le
    rw [show (k + 48) / 2 ^ 100 * (X * B) = k / 2 ^ 100 * (X * B) + 48 / 2 ^ 100 * (X * B) by ring]
    linarith only [h1, h2, XE, Z0]
  have := ps_f2 (X := X * Y) (B := X * B) (E := X * E * (1 + 1 / 2 ^ 50) + (k + 48) / 2 ^ 100 * (X * B)) f1 f5 hXY (by linarith only [B1]) Bl
      (by
        have := abs_sub_abs_le_abs_sub L (F + G)
        linarith only [this, e5, eg, tiny, t2, Z0]) hE2 (by
        have w : (val p.1 + val p.2) * (val q.1 + val q.2) = val p.1 * val q.1 + val p.1 * val q.2 + val p.2 * val q.1 + val p.2 * val q.2 := by ring
        rw [w] at a6
        rw [show (k + 48) / 2 ^ 100 * (X * B) = k / 2 ^ 100 * (X * B) + 48 / 2 ^ 100 * (X * B) by ring, abs_le]
        constructor <;> linarith only [a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, d3.1, d3.2, c2, xy1, tiny, t2, Z0, eg])
  refine ⟨this.fh, this.fl, this.hB, this.ln, this.err.trans (by linarith only [Z0])⟩

/-- **The half.** -/
theorem Ps.half (h : Ps E B p X) (Bl : 1 / 2 ^ 190 ≤ B) (B1 : B ≤ 32) (hE : E ≤ 1) : Ps (E / 2 + 1 / 2 ^ 998) (B / 2) (pHalf p) (X / 2) := by
  have B0 : 0 < B := lt_of_lt_of_le (by positivity) Bl
  have t : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 190) := by norm_num
  have hE : |val p.1| ≤ 64 := by
    have a := abs_le.1 h.hB
    have b := abs_le.1 h.ln
    have c := abs_le.1 h.err
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, hE, B1, B0]
  obtain ⟨f1, -, e1⟩ := half_low h.fh (B := 64) hE (by norm_num) le_rfl
  obtain ⟨f2, b2, e2⟩ := half_low h.fl h.ln (by linarith only [t, Bl]) (by linarith only [B1])
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have er := abs_le.1 h.err
  refine ⟨f1, f2, by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [h.hB], b2.trans (le_of_eq (by ring)), ?_⟩
  change |val (p.1 * _) + val (p.2 * _) - _| ≤ _
  rw [show (1 : ℝ) / 2 ^ 998 = 2 / 2 ^ 1000 + 2 / 2 ^ 1000 by norm_num, abs_le]
  constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, er.1, er.2]

end Mathri.Special.F64
