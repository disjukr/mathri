/-
The angle of the slow path of the incomplete elliptic integrals: `ς·(x - z + σθ)` in a pair, `z = σr` the reduced argument
and `θ` the last angle in pairs (`sTh`, `sTh_near`).
-/
module

public import Mathri.Special.F64.EllThFast
import Mathri.F64.TwoSum
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `xs - sc·z + τ·t`. -/
def sTh (xs sc τ : Binary64) (z t : Pair) : Pair :=
  let u := t2s xs (-(sc * z.1))
  let v := t2s u.1 (τ * t.1)
  (v.1, v.2 + ((u.2 - sc * z.2) + τ * t.2))

/-- The sums, over the sizes: `T = ςΘ`. -/
theorem sTh_sum {xs a1 a2 b1 b2 : Binary64} {A B x T e d : ℝ} (fx : Fin64 xs) (vx : val xs = x) (x0 : 0 < x) (xT : x ≤ 30 * T) (T0 : 1 / 2 ^ 700 ≤ T) (T1 : T ≤ 2 ^ 501)
    (fa1 : Fin64 a1) (fa2 : Fin64 a2) (fb1 : Fin64 b1) (fb2 : Fin64 b2) (hA : |val a1 + val a2 - A| ≤ e) (hB : |val b1 + val b2 - B| ≤ d) (e1 : e ≤ 1 / 2 ^ 40 * T) (d1 : d ≤ 1 / 2 ^ 40 * T)
    (ha : |val a2| ≤ 1 / 2 ^ 46 * T) (hb : |val b2| ≤ 1 / 2 ^ 49 * T) (A1 : |A| ≤ 30 * T) (B1 : |B| ≤ T) (hT : T = x - A + B) :
    Fin64 (t2s (t2s xs (-a1)).1 b1).1 ∧ Fin64 ((t2s (t2s xs (-a1)).1 b1).2 + (((t2s xs (-a1)).2 - a2) + b2)) ∧
      |val (t2s (t2s xs (-a1)).1 b1).1 + val ((t2s (t2s xs (-a1)).1 b1).2 + (((t2s xs (-a1)).2 - a2) + b2)) - T| ≤ e + d + 1 / 2 ^ 90 * T ∧
      |val ((t2s (t2s xs (-a1)).1 b1).2 + (((t2s xs (-a1)).2 - a2) + b2))| ≤ 1 / 2 ^ 44 * T := by
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * T := by linarith only [T0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 700))]
  have big : (2 : ℝ) ^ 501 * 200 ≤ 2 ^ 900 := by norm_num
  have big' : (2 : ℝ) ^ 501 * 200 ≤ 2 ^ 1000 := by norm_num
  have hA := abs_le.1 hA; have hB := abs_le.1 hB; have ha := abs_le.1 ha; have hb := abs_le.1 hb; have A1 := abs_le.1 A1; have B1 := abs_le.1 B1
  have fn := neg_fin fa1
  have vn := val_neg fa1
  obtain ⟨u1, u2, u3, u4⟩ := t2s_spec fx fn (by rw [vx, abs_of_pos x0]; linarith only [xT, T1, big, Tp])
    (by rw [vn, abs_neg, abs_le]; constructor <;> linarith only [hA.1, hA.2, ha.1, ha.2, A1.1, A1.2, e1, T1, big, Tp])
  have r1 := rerr (val xs + val (-a1))
  rw [← u3] at r1
  have S1 : |val xs + val (-a1)| ≤ 61 * T := by
    rw [vn, vx, abs_le]; constructor <;> linarith only [hA.1, hA.2, ha.1, ha.2, A1.1, A1.2, e1, x0, xT, Tp]
  have r1' := abs_le.1 r1
  have S1' := abs_le.1 S1
  have l1 : |val (t2s xs (-a1)).2| ≤ 62 / 2 ^ 53 * T := by rw [abs_le]; constructor <;> linarith only [r1'.1, r1'.2, u4, S1, t0, Tp]
  have l1' := abs_le.1 l1
  obtain ⟨v1, v2, v3, v4⟩ := t2s_spec u1 fb1 (by rw [abs_le]; constructor <;> linarith only [r1'.1, r1'.2, S1, S1'.1, S1'.2, t0, T1, big, Tp])
    (by rw [abs_le]; constructor <;> linarith only [hB.1, hB.2, hb.1, hb.2, B1.1, B1.2, d1, T1, big, Tp])
  have r2 := rerr (val (t2s xs (-a1)).1 + val b1)
  rw [← v3] at r2
  have S2 : |val (t2s xs (-a1)).1 + val b1| ≤ 64 * T := by
    rw [abs_le]; constructor <;> linarith only [hB.1, hB.2, hb.1, hb.2, B1.1, B1.2, r1'.1, r1'.2, S1, S1'.1, S1'.2, d1, t0, Tp]
  have r2' := abs_le.1 r2
  have l2 : |val (t2s (t2s xs (-a1)).1 b1).2| ≤ 65 / 2 ^ 53 * T := by rw [abs_le]; constructor <;> linarith only [r2'.1, r2'.2, v4, S2, t0, Tp]
  have l2' := abs_le.1 l2
  have c1 : |val (t2s xs (-a1)).2 - val a2| ≤ 191 / 2 ^ 53 * T := by rw [abs_le]; constructor <;> linarith only [l1'.1, l1'.2, ha.1, ha.2, Tp]
  obtain ⟨w1, -, w2⟩ := op_sub u2 fa2 (c1.trans (by linarith only [T1, big', Tp]))
  have w2' := abs_le.1 w2
  have c1' := abs_le.1 c1
  have c2 : |val ((t2s xs (-a1)).2 - a2) + val b2| ≤ 208 / 2 ^ 53 * T := by rw [abs_le]; constructor <;> linarith only [w2'.1, w2'.2, c1, c1'.1, c1'.2, hb.1, hb.2, t0, Tp]
  obtain ⟨x1, -, x2⟩ := op_add w1 fb2 (c2.trans (by linarith only [T1, big', Tp]))
  have x2' := abs_le.1 x2
  have c2' := abs_le.1 c2
  have c3 : |val (t2s (t2s xs (-a1)).1 b1).2 + val (((t2s xs (-a1)).2 - a2) + b2)| ≤ 274 / 2 ^ 53 * T := by
    rw [abs_le]; constructor <;> linarith only [x2'.1, x2'.2, c2, c2'.1, c2'.2, l2'.1, l2'.2, t0, Tp]
  obtain ⟨y1, -, y2⟩ := op_add v2 x1 (c3.trans (by linarith only [T1, big', Tp]))
  have y2' := abs_le.1 y2
  have c3' := abs_le.1 c3
  refine ⟨v1, y1, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [y2'.1, y2'.2, c3, x2'.1, x2'.2, c2, w2'.1, w2'.2, c1, v4, u4, vn, vx, hA.1, hA.2, hB.1, hB.2, hT, t0, Tp]
  · rw [abs_le]; constructor <;> linarith only [y2'.1, y2'.2, c3, c3'.1, c3'.2, t0, Tp]

/-- **The angle.** -/
theorem sTh_near {xs sc τ : Binary64} {z t : Pair} {ς σ X r θ Θ : ℝ} (hς : ς = 1 ∨ ς = 1 / 2 ^ 530) (hσ : σ = 1 ∨ σ = -1) (fx : Fin64 xs) (vx : val xs = ς * X)
    (X0 : 0 < X) (X1 : ς * X ≤ 2 ^ 500) (fs : Fin64 sc) (vs : val sc = ς) (fτ : Fin64 τ) (vτ : val τ = σ * ς) (fz : Fin64 z.1 ∧ Fin64 z.2)
    (hz : |val z.1 + val z.2 - σ * r| ≤ 1 / 2 ^ 68 * r + 1 / 2 ^ 125) (hz2 : |val z.2| ≤ 1 / 2 ^ 51 * r) (r0 : 0 < r) (r1 : r ≤ 2) (rX : r ≤ 30 * Θ)
    (ft : Fin64 t.1 ∧ Fin64 t.2) (ht : |val t.1 + val t.2 - θ| ≤ 23 / 100 / 2 ^ 53 * θ) (ht2 : |val t.2| ≤ 1 / 2 ^ 50 * θ) (θ0 : 0 < θ) (θ1 : θ ≤ 2) (θΘ : θ ≤ Θ)
    (hΘ : Θ = X - σ * r + σ * θ) (XΘ : X ≤ 30 * Θ) (Θ0 : 1 / 2 ^ 40 ≤ Θ) :
    Fin64 (sTh xs sc τ z t).1 ∧ Fin64 (sTh xs sc τ z t).2 ∧ |val (sTh xs sc τ z t).1 + val (sTh xs sc τ z t).2 - ς * Θ| ≤ ς * (2301 / 10000 / 2 ^ 53 * θ + 1 / 2 ^ 60 * Θ) ∧
      |val (sTh xs sc τ z t).2| ≤ 1 / 2 ^ 44 * (ς * Θ) := by
  have ς0 : 0 < ς ∧ ς ≤ 1 ∧ 1 / 2 ^ 530 ≤ ς := by rcases hς with q | q <;> rw [q] <;> norm_num
  have σ1 : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
  have Θp : 0 < Θ := lt_of_lt_of_le (by positivity) Θ0
  have T0 : 1 / 2 ^ 700 ≤ ς * Θ := le_trans (by norm_num) (mul_le_mul ς0.2.2 Θ0 (by positivity) ς0.1.le)
  have big : (2 : ℝ) ^ 500 + 4 ≤ 2 ^ 501 := by norm_num
  have abσ : ∀ y : ℝ, 0 ≤ y → |σ * y| = y := fun y y0 => by rw [abs_mul, σ1, one_mul, abs_of_nonneg y0]
  have ΘX : Θ ≤ X + 4 := by
    have a := abs_le.1 (le_of_eq (abσ r r0.le)); have c := abs_le.1 (le_of_eq (abσ θ θ0.le))
    linarith only [hΘ, a.1, c.2, r1, θ1]
  have T1 : ς * Θ ≤ 2 ^ 501 := by
    have := mul_le_mul_of_nonneg_left ΘX ς0.1.le; linarith only [this, X1, big, ς0.2.1]
  have z1 : |val z.1| ≤ 4 := by
    have a := abs_le.1 hz; have c := abs_le.1 hz2; have d := abs_le.1 (le_of_eq (abσ r r0.le))
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, d.1, d.2, r1, r0]
  have t1 : |val t.1| ≤ 4 := by
    have a := abs_le.1 ht; have c := abs_le.1 ht2
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, θ1, θ0]
  obtain ⟨p1, q1⟩ := tau_mul hς (.inl rfl) fs (by rw [vs, one_mul]) fz.1 (z1.trans (by norm_num))
  obtain ⟨p2, q2⟩ := tau_mul hς (.inl rfl) fs (by rw [vs, one_mul]) fz.2 (hz2.trans (by linarith only [r1]))
  obtain ⟨p3, q3⟩ := tau_mul hς hσ fτ vτ ft.1 (t1.trans (by norm_num))
  obtain ⟨p4, q4⟩ := tau_mul hς hσ fτ vτ ft.2 (ht2.trans (by linarith only [θ1]))
  rw [one_mul] at q1 q2
  have tT : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 150 * (ς * Θ) := by linarith only [T0, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 150 * (1 / 2 ^ 700))]
  have q1 := abs_le.1 q1; have q2 := abs_le.1 q2; have q3 := abs_le.1 q3; have q4 := abs_le.1 q4
  -- the scaled errors
  have sz : |ς * (val z.1 + val z.2 - σ * r)| ≤ 1 / 2 ^ 62 * (ς * Θ) := by
    rw [abs_mul, abs_of_pos ς0.1]
    have : 1 / 2 ^ 68 * r + 1 / 2 ^ 125 ≤ 1 / 2 ^ 62 * Θ := by linarith only [rX, Θ0, (by norm_num : (1 : ℝ) / 2 ^ 125 ≤ 1 / 2 ^ 64 * (1 / 2 ^ 40))]
    have := mul_le_mul_of_nonneg_left (hz.trans this) ς0.1.le; linarith only [this]
  have st : |σ * ς * (val t.1 + val t.2 - θ)| ≤ 23 / 100 / 2 ^ 53 * (ς * θ) := by
    rw [abs_mul, abs_mul, σ1, one_mul, abs_of_pos ς0.1]
    have := mul_le_mul_of_nonneg_left ht ς0.1.le; linarith only [this]
  have sz2 : |ς * val z.2| ≤ 30 / 2 ^ 51 * (ς * Θ) := by
    rw [abs_mul, abs_of_pos ς0.1]
    have := mul_le_mul_of_nonneg_left (hz2.trans (mul_le_mul_of_nonneg_left rX (by positivity))) ς0.1.le; linarith only [this]
  have st2 : |σ * ς * val t.2| ≤ 1 / 2 ^ 50 * (ς * Θ) := by
    rw [abs_mul, abs_mul, σ1, one_mul, abs_of_pos ς0.1]
    have := mul_le_mul_of_nonneg_left (ht2.trans (mul_le_mul_of_nonneg_left θΘ (by positivity))) ς0.1.le; linarith only [this]
  have hr : |ς * (σ * r)| ≤ 30 * (ς * Θ) := by
    rw [abs_mul, abσ r r0.le, abs_of_pos ς0.1]; have := mul_le_mul_of_nonneg_left rX ς0.1.le; linarith only [this]
  have hθ : |σ * ς * θ| ≤ ς * Θ := by
    rw [abs_mul, abs_mul, σ1, one_mul, abs_of_pos ς0.1, abs_of_pos θ0]; exact mul_le_mul_of_nonneg_left θΘ ς0.1.le
  have sz := abs_le.1 sz; have st := abs_le.1 st; have sz2 := abs_le.1 sz2; have st2 := abs_le.1 st2
  have xT : ς * X ≤ 30 * (ς * Θ) := by have := mul_le_mul_of_nonneg_left XΘ ς0.1.le; linarith only [this]
  have hT : ς * Θ = ς * X - ς * (σ * r) + σ * ς * θ := by rw [hΘ]; ring
  have Tp : 0 < ς * Θ := mul_pos ς0.1 Θp
  have tθ : ς * θ ≤ ς * Θ := mul_le_mul_of_nonneg_left θΘ ς0.1.le
  obtain ⟨g1, g2, g3, g4⟩ := sTh_sum (A := ς * (σ * r)) (B := σ * ς * θ) (e := 1 / 2 ^ 61 * (ς * Θ)) (d := 23 / 100 / 2 ^ 53 * (ς * θ) + 1 / 2 ^ 140 * (ς * Θ)) fx vx (mul_pos ς0.1 X0) xT T0 T1 p1 p2 p3 p4
    (by rw [abs_le]; constructor <;> linarith only [q1.1, q1.2, q2.1, q2.2, sz.1, sz.2, tT, Tp])
    (by rw [abs_le]; constructor <;> linarith only [q3.1, q3.2, q4.1, q4.2, st.1, st.2, tT, Tp])
    (mul_le_mul_of_nonneg_right (by norm_num) Tp.le) (by linarith only [tθ, Tp])
    (by rw [abs_le]; constructor <;> linarith only [q2.1, q2.2, sz2.1, sz2.2, tT, Tp])
    (by rw [abs_le]; constructor <;> linarith only [q4.1, q4.2, st2.1, st2.2, tT, Tp]) hr hθ hT
  exact ⟨g1, g2, g3.trans (by linarith only [Tp, mul_nonneg ς0.1.le θ0.le]), g4⟩

end Mathri.Special.F64
