/-
The errors of a quotient of pairs of doubles (`divdD`), with and without FMA.
-/
module

public import Mathri.Special.BesselN.F64.PairErr
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem op_div {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (y0 : val y ≠ 0) (h : |val x / val y| ≤ 2 ^ 1000) :
    Fin64 (x / y) ∧ |val (x / y) - val x / val y| ≤ 1 / 2 ^ 53 * |val x / val y| + 1 / 2 ^ 1000 := by
  have f := div_fin fx fy y0 (h.trans big900)
  exact ⟨f, by rw [div_val fy f]; exact rerr _⟩

private theorem ng {a M : ℝ} (h : |a| ≤ M) : |-a| ≤ M := by rwa [abs_neg]

private theorem sw {a c M : ℝ} (h : |a - c| ≤ M) : |c - a| ≤ M := by rwa [abs_sub_comm]

/-- A rounding, seen after a division by `b`. -/
private theorem scale {b r z M : ℝ} (hb : 1 / 2 ^ 60 ≤ |b|) (h : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000) (hz : |z / b| ≤ M) :
    |r / b - z / b| ≤ M / 2 ^ 53 + 1 / 2 ^ 230 := by
  have b0 : 0 < |b| := lt_of_lt_of_le (by positivity) hb
  rw [← sub_div, abs_div, div_le_iff₀ b0]
  rw [abs_div, div_le_iff₀ b0] at hz
  have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 230 * (1 / 2 ^ 60) := by norm_num
  have k := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 230)
  rw [add_mul]
  linarith only [h, hz, this, k]

/-- The quotient, with everything divided by the head of the divisor. -/
private theorem div_real {a c d q P E r1 r2 t1 t2 r3 A ℓ μ W t : ℝ} (hA : |a| ≤ A) (hc : |c| ≤ ℓ) (hd : |d| ≤ μ) (hμ : μ ≤ 1 / 2 ^ 20)
    (t0 : 0 ≤ t) (hW : A * μ = W)
    (h1 : |q - a| ≤ A / 2 ^ 53 + t) (h2 : |P - q| ≤ (A + A / 2 ^ 53 + t) / 2 ^ 53 + t) (h3 : |E - (q - P)| ≤ t)
    (h4 : ∀ M, |a - P| ≤ M → |r1 - (a - P)| ≤ M / 2 ^ 53 + t) (h5 : ∀ M, |r1 - E| ≤ M → |r2 - (r1 - E)| ≤ M / 2 ^ 53 + t)
    (h6 : ∀ M, |q * d| ≤ M → |t1 - q * d| ≤ M / 2 ^ 53 + t) (h7 : ∀ M, |c - t1| ≤ M → |t2 - (c - t1)| ≤ M / 2 ^ 53 + t)
    (h8 : ∀ M, |r2 + t2| ≤ M → |r3 - (r2 + t2)| ≤ M / 2 ^ 53 + t) :
    |r3| ≤ 66 / 64 * (A / 2 ^ 53 + ℓ + W) + 10 * t ∧ ∀ l, (∀ M, |r3| ≤ M → |l - r3| ≤ M / 2 ^ 53 + t) →
    |l| ≤ (A / 2 ^ 53 + ℓ + W) * (1 + 1 / 64) + 20 * t ∧ |q + l - (a + c) / (1 + d)| ≤
      33 / 32 * (A / 2 ^ 53 + ℓ + W) * μ + 8 * (A / 2 ^ 53 + ℓ + W) / 2 ^ 53 + 40 * t := by
  have A0 := (abs_nonneg _).trans hA
  have l0 := (abs_nonneg _).trans hc
  have μ0 := (abs_nonneg _).trans hd
  have W0 : 0 ≤ W := hW ▸ mul_nonneg A0 μ0
  have hq : |q| ≤ A + A / 2 ^ 53 + t := by
    have := tri2 h1 hA; rw [sub_add_cancel] at this; linarith only [this]
  have m4 : |a - P| ≤ 17 / 8 * (A / 2 ^ 53) + 3 * t := by
    have := tri2 h1 h2; rw [show q - a + (P - q) = -(a - P) by ring, abs_neg] at this
    linarith only [this, A0, t0]
  have k4 := h4 _ m4
  have m5 : |r1 - E| ≤ 9 / 8 * (A / 2 ^ 53) + 4 * t := by
    have := tri3 k4 (ng h1) (ng h3)
    rw [show r1 - (a - P) + -(q - a) + -(E - (q - P)) = r1 - E by ring] at this
    linarith only [this, A0, t0]
  have k5 := h5 _ m5
  have m6 : |q * d| ≤ W + W / 2 ^ 53 + t := by
    refine (mul_le' hq hd).trans ?_
    have := mul_le_mul_of_nonneg_left (hμ.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1)) t0
    rw [add_mul, add_mul, div_mul_eq_mul_div, hW]; linarith only [this]
  have k6 := h6 _ m6
  have m7 : |c - t1| ≤ ℓ + W + 3 * (W / 2 ^ 53) + 3 * t := by
    have := tri3 hc (ng k6) (ng m6)
    rw [show c + -(t1 - q * d) + -(q * d) = c - t1 by ring] at this
    linarith only [this, W0, t0]
  have k7 := h7 _ m7
  -- what the exact rest is
  have S : |a - q + (c - q * d)| ≤ A / 2 ^ 53 + ℓ + W + W / 2 ^ 53 + 2 * t := by
    have := tri3 (ng h1) hc (ng m6)
    rw [show -(q - a) + c + -(q * d) = a - q + (c - q * d) by ring] at this
    linarith only [this]
  have T : |r2 + t2 - (a - q + (c - q * d))| ≤ (13 / 4 * (A / 2 ^ 53) + 9 / 8 * ℓ + 17 / 8 * W) / 2 ^ 53 + 11 / 2 * t := by
    have := tri3 (tri3 k5 k4 (ng h3)) k7 (ng k6)
    rw [show r2 - (r1 - E) + (r1 - (a - P)) + -(E - (q - P)) + (t2 - (c - t1)) + -(t1 - q * d) = r2 + t2 - (a - q + (c - q * d)) by ring] at this
    linarith only [this, A0, l0, W0, t0]
  have m8 : |r2 + t2| ≤ 65 / 64 * (A / 2 ^ 53 + ℓ + W) + 8 * t := by
    have := tri2 T S; rw [sub_add_cancel] at this; linarith only [this, A0, l0, W0, t0]
  have k8 := h8 _ m8
  have m9 : |r3| ≤ 66 / 64 * (A / 2 ^ 53 + ℓ + W) + 10 * t := by
    have := tri2 k8 m8; rw [sub_add_cancel] at this; linarith only [this, A0, l0, W0, t0]
  refine ⟨m9, fun l h9 => ?_⟩
  have k9 := h9 _ m9
  have F : |l - (a - q + (c - q * d))| ≤ (43 / 8 * (A / 2 ^ 53) + 13 / 4 * ℓ + 17 / 4 * W) / 2 ^ 53 + 8 * t := by
    have := tri3 k9 k8 T
    rw [show l - r3 + (r3 - (r2 + t2)) + (r2 + t2 - (a - q + (c - q * d))) = l - (a - q + (c - q * d)) by ring] at this
    linarith only [this, A0, l0, W0, t0]
  constructor
  · have := tri2 F S; rw [sub_add_cancel] at this; linarith only [this, A0, l0, W0, t0]
  · have d1 := abs_le.1 (hd.trans hμ)
    have p : (0 : ℝ) < 1 + d := by have := d1.1; norm_num at this ⊢; linarith only [this]
    set Q := (a + c) / (1 + d) with hQ
    have eQ : Q * (1 + d) = a + c := by rw [hQ]; field_simp
    have e1 : a - q + (c - q * d) = (Q - q) * (1 + d) := by linear_combination -eQ
    have b1 : |Q - q| ≤ 129 / 128 * (A / 2 ^ 53 + ℓ + W) + 3 * t := by
      rw [e1, abs_mul, abs_of_pos p] at S
      have g : (1 - 1 / 2 ^ 20) * |Q - q| ≤ |Q - q| * (1 + d) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith only [d1.1]) (abs_nonneg _)
      linarith only [S, g, A0, l0, W0, t0]
    have b2 := mul_le' b1 hd
    have b3 := tri2 F b2
    rw [e1, show l - (Q - q) * (1 + d) + (Q - q) * d = q + l - Q by ring] at b3
    refine b3.trans ?_
    have := mul_le_mul_of_nonneg_left (hμ.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1)) t0
    have D0 : 0 ≤ (A / 2 ^ 53 + ℓ + W) * μ := by positivity
    rw [add_mul]
    linarith only [this, D0, A0, l0, W0, t0]

variable {p q : Binary64 × Binary64} {X Y m A ℓ μ ε ε' H' : ℝ}

/-- The quotient of the real numbers of two pairs near those that they stand for. -/
private theorem quo_near {x y X Y m : ℝ} (m0 : 0 < m) (hx : |x - X| ≤ ε * m) (hy : |y - Y| ≤ ε' * m) (hy0 : m * (1 - 1 / 2 ^ 20) ≤ |y|)
    (hε : ε' ≤ 1 / 2 ^ 20) (hx1 : |x / y| ≤ 129 / 128 * A) : |x / y - X / Y| ≤ 33 / 32 * (ε + A * ε') := by
  have e0 : 0 ≤ ε' := le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans hy) m0
  have e0' : 0 ≤ ε := le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans hx) m0
  have A0 : 0 ≤ A := by linarith only [(abs_nonneg _).trans hx1]
  have k := mul_le_mul_of_nonneg_right hε m0.le
  have hY : m * (1 - 1 / 2 ^ 19) ≤ |Y| := by
    have := abs_sub_abs_le_abs_sub y Y
    linarith only [this, hy, hy0, k]
  have pY : 0 < |Y| := lt_of_lt_of_le (mul_pos m0 (by norm_num)) hY
  have Y0 : Y ≠ 0 := abs_pos.1 pY
  have y0 : y ≠ 0 := abs_pos.1 (lt_of_lt_of_le (mul_pos m0 (by norm_num)) hy0)
  have e : x / y - X / Y = (x - X - x / y * (y - Y)) / Y := by field_simp; ring
  rw [e, abs_div, div_le_iff₀ pY]
  have t := tri2 hx (ng (mul_le' hx1 hy))
  rw [← sub_eq_add_neg] at t
  refine t.trans ?_
  have P : 0 ≤ ε + A * ε' := by positivity
  have k2 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num : (0 : ℝ) ≤ 33 / 32) P)
  have k3 : 0 ≤ (ε + A * ε') * m := mul_nonneg P m0.le
  have k4 : 0 ≤ ε * m := mul_nonneg e0' m0.le
  have k5 : 0 ≤ A * ε' * m := by positivity
  nlinarith only [k2, k3, k4, k5]

/-- The quotient of two pairs. The bounds are in units of `m`, below the head of the divisor. -/
theorem Pb.divd (b : Bool) (hp : Pb p X (A * m) (ℓ * m) (ε * m)) (hq : Pb q Y H' (μ * m) (ε' * m)) (hm : m ≤ |val q.1|) (m0 : 1 / 2 ^ 60 ≤ m)
    (hA : A * m ≤ 2 ^ 998) (hl : ℓ * m ≤ 2 ^ 990) (hl' : ℓ ≤ 2 ^ 990) (hμ : μ ≤ 1 / 2 ^ 20) (hε : ε' ≤ 1 / 2 ^ 20)
    (hF : (A ≤ 2 ^ 62 ∧ H' ≤ 2 ^ 64) ∨ (1 / 2 ^ 399 ≤ |val p.1 / val q.1| ∧ A ≤ 2 ^ 899 ∧ H' ≤ 2 ^ 900)) :
    Pb (divdD b p q) (X / Y) (A + A / 2 ^ 53 + 1 / 2 ^ 230) ((A / 2 ^ 53 + ℓ + A * μ) * (1 + 1 / 64) + 1 / 2 ^ 220)
      (33 / 32 * (ε + (A + ℓ) * ε') + 33 / 32 * (A / 2 ^ 53 + ℓ + A * μ) * μ + 8 * (A / 2 ^ 53 + ℓ + A * μ) / 2 ^ 53 + 1 / 2 ^ 220) := by
  have mp : 0 < m := lt_of_lt_of_le (by positivity) m0
  have hb0 : 1 / 2 ^ 60 ≤ |val q.1| := m0.trans hm
  have bp : 0 < |val q.1| := lt_of_lt_of_le mp hm
  have b0 : val q.1 ≠ 0 := abs_pos.1 bp
  have down : ∀ {z K : ℝ}, |z| ≤ K * m → |z / val q.1| ≤ K := fun {z K} h => by
    have K0 : 0 ≤ K := le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans h) mp
    rw [abs_div, div_le_iff₀ bp]; exact h.trans (mul_le_mul_of_nonneg_left hm K0)
  have ha := down hp.h
  have hc := down hp.l
  have hd := down hq.l
  have A0 := (abs_nonneg _).trans ha
  have l0 := (abs_nonneg _).trans hc
  have μ0 := (abs_nonneg _).trans hd
  have A1 : A ≤ 2 ^ 899 := by rcases hF with h | h; exacts [h.1.trans (by norm_num), h.2.1]
  have H1 : |val q.1| ≤ 2 ^ 900 := hq.h.trans (by rcases hF with h | h; exacts [h.2.trans (by norm_num), h.2.2])
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 230 := by norm_num
  -- the head
  obtain ⟨fq, eq⟩ := op_div hp.fh hq.fh b0 (ha.trans (A1.trans (by norm_num)))
  have nq : |val (p.1 / q.1)| ≤ A + A / 2 ^ 53 + 1 / 2 ^ 230 := by
    have := tri2 eq ha; rw [sub_add_cancel] at this; linarith only [this, ha, T]
  have qb : |val (p.1 / q.1) * val q.1 - val p.1| ≤ 2 ^ 998 / 2 ^ 53 + 1 := by
    have e : val (p.1 / q.1) * val q.1 - val p.1 = (val (p.1 / q.1) - val p.1 / val q.1) * val q.1 := by field_simp
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_right eq bp.le).trans ?_
    rw [add_mul, mul_assoc, abs_div, div_mul_cancel₀ _ bp.ne']
    have k1 := mul_le_mul_of_nonneg_left H1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
    have k2 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 900 ≤ 1 := by norm_num
    linarith only [k1, k2, hp.h.trans hA]
  have qb' : |val (p.1 / q.1) * val q.1| ≤ 2 ^ 998 * (1 + 1 / 2 ^ 50) := by
    have := tri2 qb (hp.h.trans hA); rw [sub_add_cancel] at this
    refine this.trans (by norm_num)
  have fit : Fit (p.1 / q.1) q.1 := by
    rcases hF with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · refine .inl ⟨nq.trans ?_, hq.h.trans h2⟩
      have : (2 : ℝ) ^ 62 + 2 ^ 62 / 2 ^ 53 + 1 / 2 ^ 230 ≤ 2 ^ 64 := by norm_num
      linarith only [h1, this]
    · refine .inr ⟨?_, le_trans (by norm_num) hb0, nq.trans ?_, H1⟩
      · have := abs_sub_abs_le_abs_sub (val p.1 / val q.1) (val (p.1 / q.1))
        rw [abs_sub_comm] at this
        have k : (1 : ℝ) / 2 ^ 400 + 1 / 2 ^ 53 * (1 / 2 ^ 399) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 399 := by norm_num
        linarith only [this, eq, h1, k]
      · have : (2 : ℝ) ^ 899 + 2 ^ 899 / 2 ^ 53 + 1 / 2 ^ 230 ≤ 2 ^ 900 := by norm_num
        linarith only [h2, this]
  have qb1 : |val (p.1 / q.1) * val q.1| ≤ 2 ^ 1000 := qb'.trans (by norm_num)
  obtain ⟨fP, -, eP⟩ := op_mul fq hq.fh qb1
  obtain ⟨fE, eE⟩ := mulE_err b fq hq.fh fit qb1
  set Q := val (p.1 / q.1) with hQ
  -- magnitudes of what is rounded, only for the range
  have nP : |val (p.1 / q.1 * q.1)| ≤ 2 ^ 998 * (1 + 1 / 2 ^ 48) := by
    have := tri2 eP qb'; rw [sub_add_cancel] at this
    refine this.trans ((add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left qb' (by positivity)) _) _).trans (by norm_num))
  have nE : |val (mulE b (p.1 / q.1) q.1 (p.1 / q.1 * q.1))| ≤ 2 ^ 950 := by
    have := tri2 eE (sw eP)
    rw [sub_add_cancel] at this
    refine this.trans ((add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left qb' (by positivity)) _) _).trans (by norm_num))
  have n1 : |val p.1 - val (p.1 / q.1 * q.1)| ≤ 2 ^ 999 * (1 + 1 / 2 ^ 40) := by
    have := tri2 (hp.h.trans hA) (ng nP)
    rw [← sub_eq_add_neg] at this; exact this.trans (by norm_num)
  obtain ⟨f1, -, e1⟩ := op_sub hp.fh fP (n1.trans (by norm_num))
  have n1' : |val (p.1 - p.1 / q.1 * q.1)| ≤ 2 ^ 999 * (1 + 1 / 2 ^ 38) := by
    have := tri2 e1 n1; rw [sub_add_cancel] at this
    refine this.trans ((add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left n1 (by positivity)) _) _).trans (by norm_num))
  have n2 : |val (p.1 - p.1 / q.1 * q.1) - val (mulE b (p.1 / q.1) q.1 (p.1 / q.1 * q.1))| ≤ 2 ^ 999 * (1 + 1 / 2 ^ 30) := by
    have := tri2 n1' (ng nE)
    rw [← sub_eq_add_neg] at this; exact this.trans (by norm_num)
  obtain ⟨f2, -, e2⟩ := op_sub f1 fE (n2.trans (by norm_num))
  have n2' : |val (p.1 - p.1 / q.1 * q.1 - mulE b (p.1 / q.1) q.1 (p.1 / q.1 * q.1))| ≤ 2 ^ 999 * (1 + 1 / 2 ^ 28) := by
    have := tri2 e2 n2; rw [sub_add_cancel] at this
    refine this.trans ((add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left n2 (by positivity)) _) _).trans (by norm_num))
  have n3 : |Q * val q.2| ≤ 2 ^ 980 := by
    refine (mul_le' nq hq.l).trans ?_
    have m1 : m ≤ 2 ^ 900 := hm.trans H1
    have k1 := mul_le_mul_of_nonneg_left hμ (mul_nonneg A0 mp.le)
    have k2 := mul_le_mul_of_nonneg_left hμ mp.le
    have k3 : (2 : ℝ) ^ 998 * (1 / 2 ^ 20) * (1 + 1 / 2 ^ 53) + 2 ^ 900 * (1 / 2 ^ 20) ≤ 2 ^ 980 := by norm_num
    have k4 : 0 ≤ m * μ := mul_nonneg mp.le μ0
    have k5 : (1 : ℝ) / 2 ^ 230 ≤ 1 := by norm_num
    have k6 := mul_le_mul_of_nonneg_right k5 k4
    rw [show (A + A / 2 ^ 53 + 1 / 2 ^ 230) * (μ * m) = A * m * μ * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 230 * (m * μ) by ring]
    linarith only [k1, k2, k3, k6, hA, m1]
  obtain ⟨f3, -, e3⟩ := op_mul fq hq.fl (n3.trans (by norm_num))
  have n3' : |val (p.1 / q.1 * q.2)| ≤ 2 ^ 981 := by
    have := tri2 e3 n3; rw [sub_add_cancel] at this
    refine this.trans ((add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left n3 (by positivity)) _) _).trans (by norm_num))
  have n4 : |val p.2 - val (p.1 / q.1 * q.2)| ≤ 2 ^ 991 := by
    have := tri2 (hp.l.trans hl) (ng n3')
    rw [← sub_eq_add_neg] at this; exact this.trans (by norm_num)
  obtain ⟨f4, -, e4⟩ := op_sub hp.fl f3 (n4.trans (by norm_num))
  have n4' : |val (p.2 - p.1 / q.1 * q.2)| ≤ 2 ^ 992 := by
    have := tri2 e4 n4; rw [sub_add_cancel] at this
    refine this.trans ((add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left n4 (by positivity)) _) _).trans (by norm_num))
  obtain ⟨f5, -, e5⟩ := op_add f2 f4 ((tri2 n2' n4').trans (by norm_num))
  -- everything divided by the head of the divisor
  have R := div_real (P := val (p.1 / q.1 * q.1) / val q.1) (E := val (mulE b (p.1 / q.1) q.1 (p.1 / q.1 * q.1)) / val q.1)
    (r1 := val (p.1 - p.1 / q.1 * q.1) / val q.1) (r2 := val (p.1 - p.1 / q.1 * q.1 - mulE b (p.1 / q.1) q.1 (p.1 / q.1 * q.1)) / val q.1)
    (t1 := val (p.1 / q.1 * q.2) / val q.1) (t2 := val (p.2 - p.1 / q.1 * q.2) / val q.1)
    (r3 := val (p.1 - p.1 / q.1 * q.1 - mulE b (p.1 / q.1) q.1 (p.1 / q.1 * q.1) + (p.2 - p.1 / q.1 * q.2)) / val q.1) (t := 1 / 2 ^ 230) (q := Q)
    ha hc hd hμ (by positivity) rfl
    (eq.trans (by linarith only [ha, T]))
    (by have := scale (M := A + A / 2 ^ 53 + 1 / 2 ^ 230) hb0 eP (by rwa [mul_div_cancel_right₀ _ b0]); rwa [mul_div_cancel_right₀ _ b0] at this)
    (by
      have e : val (mulE b (p.1 / q.1) q.1 (p.1 / q.1 * q.1)) / val q.1 - (Q - val (p.1 / q.1 * q.1) / val q.1) =
        (val (mulE b (p.1 / q.1) q.1 (p.1 / q.1 * q.1)) - (Q * val q.1 - val (p.1 / q.1 * q.1))) / val q.1 := by field_simp
      rw [e, abs_div, div_le_iff₀ bp]
      refine eE.trans ?_
      have k := mul_le_mul_of_nonneg_left hb0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 230)
      have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 230 * (1 / 2 ^ 60) := by norm_num
      linarith only [k, this])
    (fun M h => by rw [← sub_div] at h ⊢; exact scale hb0 e1 h)
    (fun M h => by rw [← sub_div] at h ⊢; exact scale hb0 e2 h)
    (fun M h => by rw [← mul_div_assoc] at h ⊢; exact scale hb0 e3 h)
    (fun M h => by rw [← sub_div] at h ⊢; exact scale hb0 e4 h)
    (fun M h => by rw [← add_div] at h ⊢; exact scale hb0 e5 h)
  obtain ⟨R1, R⟩ := R
  have k9 : A * μ ≤ 2 ^ 899 := (mul_le_mul_of_nonneg_left (hμ.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1)) A0).trans (by rw [mul_one]; exact A1)
  obtain ⟨fl, el⟩ := op_div f5 hq.fh b0 (R1.trans (by
    have : (66 : ℝ) / 64 * (2 ^ 899 / 2 ^ 53 + 2 ^ 990 + 2 ^ 899) + 10 * (1 / 2 ^ 230) ≤ 2 ^ 1000 := by norm_num
    linarith only [this, k9, hl', A1]))
  obtain ⟨g1, g2⟩ := R _ fun M h => el.trans (by linarith only [h, T])
  have t20 : (20 : ℝ) * (1 / 2 ^ 230) ≤ 1 / 2 ^ 220 ∧ (40 : ℝ) * (1 / 2 ^ 230) ≤ 1 / 2 ^ 220 := by constructor <;> norm_num
  refine ⟨fq, fl, nq, g1.trans (by linarith only [t20.1]), ?_⟩
  have e6 : (val p.1 / val q.1 + val p.2 / val q.1) / (1 + val q.2 / val q.1) = (val p.1 + val p.2) / (val q.1 + val q.2) := by
    rw [← add_div, show 1 + val q.2 / val q.1 = (val q.1 + val q.2) / val q.1 by field_simp, div_div_div_cancel_right₀ b0]
  rw [e6] at g2
  have y1 : m * (1 - 1 / 2 ^ 20) ≤ |val q.1 + val q.2| := by
    have := abs_sub_abs_le_abs_sub (val q.1) (-val q.2)
    rw [abs_neg, sub_neg_eq_add] at this
    have k := mul_le_mul_of_nonneg_right hμ mp.le
    linarith only [this, hm, hq.l, k]
  have nr : |(val p.1 + val p.2) / (val q.1 + val q.2)| ≤ 129 / 128 * (A + ℓ) := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (mul_pos mp (by norm_num)) y1)]
    refine (tri2 hp.h hp.l).trans ?_
    have k := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ 129 / 128 * (A + ℓ))
    have k2 : 0 ≤ (A + ℓ) * m := by positivity
    linarith only [k, k2]
  have N := quo_near mp hp.e hq.e y1 hε nr
  have F := tri2 g2 N
  rw [sub_add_sub_cancel] at F
  exact F.trans (by linarith only [t20.2])

end Mathri.Special.BesselN.F64
