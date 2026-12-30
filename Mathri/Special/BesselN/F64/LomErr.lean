/-
The rounding errors of the polynomials of Lommel's formula (`B.chorn`) and of `1/x`, `1/x²` as pairs, with and without FMA.
-/
module

public import Mathri.Special.BesselN.F64.Run
public import Mathri.Special.BesselN.F64.PairErr
public import Mathri.Special.BesselN.F64.SmallFn
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-! ## The values -/

/-- The steps of `chorn`: `h`, and what is left of it, if anything. -/
def chD (b : Bool) (t : Binary64 × Binary64) : List Binary64 → Binary64 → Option Binary64 → Binary64 × Binary64
  | [], h, e => fastD h (e.getD (word 0))
  | a :: l, h, e =>
    let p := prdD b h t.1
    let s := t2s p.1 a
    let d := h * t.2 + (p.2 + s.2)
    chD b t l s.1 (some (match e with | none => d | some e => maD b e t.1 d))

/-- `chorn`. -/
def polD (b : Bool) (c : List Binary64) (t : Binary64 × Binary64) : Binary64 × Binary64 := chD b t (c.take 7).reverse (c.getD 7 (word 0)) none

/-- `1/x`. -/
def recD (b : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let q := word 0x3ff0000000000000 / x
  fastD q ((word 0x3ff0000000000000 - q * x - mulE b q x (q * x)) / x)

/-! ## `1/x` and `1/x²` -/

theorem ng {a M : ℝ} (h : |a| ≤ M) : |-a| ≤ M := by rwa [abs_neg]

theorem one_ok : Fin64 (word 0x3ff0000000000000) ∧ val (word 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by have h := this.2; norm_num at h; exact h⟩

private theorem op_div {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (y0 : val y ≠ 0) (h : |val x / val y| ≤ 2 ^ 1000) :
    Fin64 (x / y) ∧ |val (x / y) - val x / val y| ≤ 1 / 2 ^ 53 * |val x / val y| + 1 / 2 ^ 1000 := by
  have f := div_fin fx fy y0 (h.trans big900)
  exact ⟨f, by rw [div_val fy f]; exact rerr _⟩

theorem recD_ok (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 7 / 8 ≤ val x) (h1 : val x ≤ 32) :
    Pb (recD b x) (1 / val x) (1 / val x * (1 + 1 / 2 ^ 50)) (1 / val x / 2 ^ 51) (1 / val x / 2 ^ 101) := by
  obtain ⟨f1, v1⟩ := one_ok
  have x0 : 0 < val x := by linarith only [h0]
  set r := 1 / val x with hr
  have r0 : 0 < r := by positivity
  have rx : r * val x = 1 := by rw [hr]; field_simp
  have r1 : r ≤ 8 / 7 := by rw [hr, div_le_iff₀ x0]; linarith only [h0]
  have r2 : 1 / 32 ≤ r := by rw [hr]; exact one_div_le_one_div_of_le x0 h1
  have T : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 200 * (1 / 32) := by norm_num
  have T1 : (1 : ℝ) / 2 ^ 300 * 1024 ≤ 1 / 2 ^ 290 := by norm_num
  have T2 : (1 : ℝ) / 2 ^ 1000 * 1024 ≤ 1 / 2 ^ 300 := by norm_num
  have T3 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  obtain ⟨fq, eq⟩ := op_div f1 fx x0.ne' (by rw [v1, ← hr, abs_of_pos r0]; linarith only [r1, show (2 : ℝ) ≤ 2 ^ 1000 by norm_num])
  rw [v1, ← hr, abs_of_pos r0] at eq
  set q := word 0x3ff0000000000000 / x with hqd
  have hq : |val q| ≤ r * (1 + 1 / 2 ^ 52) := by
    have := tri2 eq (le_of_eq (abs_of_pos r0)); rw [sub_add_cancel] at this; linarith only [this, r0, r2, T, T1, T2]
  have P := prd_err b fq fx (A := 2) (B := 32) (hq.trans (by linarith only [r1])) (by rw [abs_of_pos x0]; exact h1) (by norm_num) (by norm_num)
  have ep := P.e
  have fp := P.fh; have fe := P.fl
  change |val (q * x) + val (mulE b q x (q * x)) - val q * val x| ≤ _ at ep
  change Fin64 (q * x) at fp
  change Fin64 (mulE b q x (q * x)) at fe
  -- `1 - q x`
  have d : |1 - val q * val x| ≤ 1 / 2 ^ 53 + 32 / 2 ^ 1000 := by
    have e : 1 - val q * val x = -((val q - r) * val x) := by rw [← rx]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos x0]
    have := mul_le_mul_of_nonneg_right eq x0.le
    rw [add_mul, mul_assoc, rx] at this
    have t := mul_le_mul_of_nonneg_left h1 T3.le
    linarith only [this, t]
  have qx : |val q * val x| ≤ 1 + 1 / 2 ^ 50 := by
    have := tri2 (ng d) (le_of_eq (abs_one (α := ℝ)))
    rw [show -(1 - val q * val x) + 1 = val q * val x by ring] at this
    exact this.trans (by norm_num)
  have pl : |val (q * x) - val q * val x| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 102 := by
    obtain ⟨-, -, e⟩ := op_mul fq fx (qx.trans (by norm_num))
    refine e.trans ((add_le_add_left (mul_le_mul_of_nonneg_left qx (by positivity)) _).trans (by norm_num))
  have a1 : |1 - val (q * x)| ≤ 2 / 2 ^ 53 + 1 / 2 ^ 100 := by
    have := tri2 d (ng pl)
    rw [show 1 - val q * val x + -(val (q * x) - val q * val x) = 1 - val (q * x) by ring] at this
    exact this.trans (by norm_num)
  obtain ⟨g1, -, e1⟩ := op_sub f1 fp (by rw [v1]; exact a1.trans (by norm_num))
  rw [v1] at e1
  have e1' : |val (word 0x3ff0000000000000 - q * x) - (1 - val (q * x))| ≤ 3 / 2 ^ 106 := by
    refine e1.trans ((add_le_add_left (mul_le_mul_of_nonneg_left a1 (by positivity)) _).trans (by norm_num))
  have a2 : |val (word 0x3ff0000000000000 - q * x) - val (mulE b q x (q * x))| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 103 := by
    have := tri3 e1' d (ng ep)
    rw [show val (word 0x3ff0000000000000 - q * x) - (1 - val (q * x)) + (1 - val q * val x) + -(val (q * x) + val (mulE b q x (q * x)) - val q * val x) =
      val (word 0x3ff0000000000000 - q * x) - val (mulE b q x (q * x)) by ring] at this
    exact this.trans (by norm_num)
  obtain ⟨g2, -, e2⟩ := op_sub g1 fe (a2.trans (by norm_num))
  have e2' := e2.trans ((add_le_add_left (mul_le_mul_of_nonneg_left a2 (by positivity)) _).trans (by norm_num : _ ≤ (17 : ℝ) / 16 / 2 ^ 106))
  set D := val (word 0x3ff0000000000000 - q * x - mulE b q x (q * x)) with hD
  have a3 : |D - (1 - val q * val x)| ≤ 33 / 8 / 2 ^ 106 := by
    have := tri3 e2' e1' (ng ep)
    rw [show D - (val (word 0x3ff0000000000000 - q * x) - val (mulE b q x (q * x))) + (val (word 0x3ff0000000000000 - q * x) - (1 - val (q * x))) +
      -(val (q * x) + val (mulE b q x (q * x)) - val q * val x) = D - (1 - val q * val x) by ring] at this
    exact this.trans (by norm_num)
  have a4 : |D| ≤ 17 / 16 / 2 ^ 53 := by
    have := tri2 a3 d; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  -- the second word
  have dr : D / val x = D * r := by rw [hr]; ring
  have a5 : |D * r| ≤ 17 / 16 / 2 ^ 53 * r := by rw [abs_mul, abs_of_pos r0]; exact mul_le_mul_of_nonneg_right a4 r0.le
  obtain ⟨fl, el⟩ := op_div g2 fx x0.ne' (by rw [← hD, dr]; exact a5.trans (by linarith only [r1, show (2 : ℝ) ≤ 2 ^ 1000 by norm_num]))
  rw [← hD, dr] at el
  set L := (word 0x3ff0000000000000 - q * x - mulE b q x (q * x)) / x with hL
  have a6 : |val L| ≤ 9 / 8 / 2 ^ 53 * r := by
    have := tri2 el a5; rw [sub_add_cancel] at this; linarith only [this, a5, r0, r2, T, T1, T2]
  have a7 : |val q + val L - r| ≤ 11 / 2 / 2 ^ 106 * r := by
    have b1 : |(D - (1 - val q * val x)) * r| ≤ 33 / 8 / 2 ^ 106 * r := by rw [abs_mul, abs_of_pos r0]; exact mul_le_mul_of_nonneg_right a3 r0.le
    have := tri2 el b1
    rw [show val L - D * r + (D - (1 - val q * val x)) * r = val q + val L - r by linear_combination (val q) * rx] at this
    linarith only [this, a5, r0, r2, T, T1, T2]
  have S : |val q + val L| ≤ r * (1 + 1 / 2 ^ 100) := by
    have := tri2 a7 (le_of_eq (abs_of_pos r0)); rw [sub_add_cancel] at this; linarith only [this, r0]
  have F := fast_err fq fl (hq.trans (by linarith only [r1, show (4 : ℝ) ≤ 2 ^ 900 by norm_num])) a6 (by linarith only [r1, show (4 : ℝ) ≤ 2 ^ 900 by norm_num]) S
  have T4 : (1 : ℝ) / 2 ^ 991 ≤ 1 / 2 ^ 300 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 300 := by constructor <;> norm_num
  exact (F.near a7).mono (by linarith only [r0, r2, T, T1, T2]) (by linarith only [r0, r2, T, T1, T4.2]) (by linarith only [r0, r2, T, T1, T4.1])

theorem sqr_ok (b : Bool) {i : Binary64 × Binary64} {r : ℝ} (h0 : 1 / 32 ≤ r) (h1 : r ≤ 8 / 7) (hi : Pb i r (r * (1 + 1 / 2 ^ 50)) (r / 2 ^ 51) (r / 2 ^ 101)) :
    Pb (nrmD (pmul b i i)) (r ^ 2) (r ^ 2 * (1 + 1 / 2 ^ 51)) (r ^ 2 / 2 ^ 52) (r ^ 2 / 2 ^ 98) := by
  have m := hi.mdd b hi (by linarith only [h1, show (4 : ℝ) ≤ 2 ^ 64 by norm_num]) (by linarith only [h0, h1, show (4 : ℝ) ≤ 2 ^ 64 by norm_num])
    (by linarith only [h1, show (4 : ℝ) ≤ 2 ^ 64 by norm_num]) (by linarith only [h0, h1, show (4 : ℝ) ≤ 2 ^ 64 by norm_num])
  rw [show r * r = r ^ 2 by ring] at m
  have w0 : 1 / 1024 ≤ r ^ 2 := by have := mul_le_mul h0 h0 (by norm_num) (by linarith only [h0]); rw [pow_two]; linarith only [this]
  have w1 : r ^ 2 ≤ 2 := by have := mul_le_mul h1 h1 (by linarith only [h0]) (by norm_num); rw [pow_two]; linarith only [this]
  have T : (1 : ℝ) / 2 ^ 290 * 4096 ≤ 1 / 2 ^ 200 * (1 / 1024) := by norm_num
  have T1 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 290 ∧ (1 : ℝ) / 2 ^ 991 ≤ 1 / 2 ^ 290 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 290 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have big : (8 : ℝ) ≤ 2 ^ 900 := by norm_num
  have m := m.mono (H' := 3 * r ^ 2) (L' := r ^ 2 * (73 / 8 / 2 ^ 53)) (e' := r ^ 2 / 2 ^ 100 * (29 / 16)) (by linarith only [w0, T, T1.2.2])
    (by linarith only [w0, T]) (by linarith only [w0, T])
  have n := m.nrm (S := r ^ 2 * (1 + 1 / 2 ^ 99)) (by linarith only [w1, big]) (by linarith only [w0, w1, big]) (by rw [abs_of_pos (by linarith only [w0])]; linarith only [w0])
  exact n.mono (by linarith only [w0, T, T1.2.2]) (by linarith only [w0, T, T1.1]) (by linarith only [w0, T, T1.2.1])

/-! ## Horner's scheme -/

/-- The bound `A` of the partial sums. -/
noncomputable def chA (T : ℝ) (a A : ℝ) : ℝ := (|a| + T * A) * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 200

/-- The bounds after some steps: `K` counts the errors that `e` holds, `D` those that nothing holds. -/
structure ChB (h : Binary64) (e : Option Binary64) (X A K D : ℝ) : Prop where
  fh : Fin64 h
  lh : |val h| ≤ A
  fe : ∀ v ∈ e, Fin64 v
  le : |val (e.getD (word 0))| ≤ K * A / 2 ^ 53
  d : |val h + val (e.getD (word 0)) - X| ≤ D * A / 2 ^ 100

theorem w0_ok : Fin64 (word 0) ∧ val (word 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by have h := this.2; norm_num at h; exact h⟩

private theorem step {T a A K D X τ v : ℝ} {h : ℝ} {ph pl sh sl d1 d2 d3 q e' e th tl : ℝ} (T0 : 0 ≤ T) (A0 : 0 ≤ A) (K0 : 0 ≤ K) (K1 : K ≤ 35) (D0 : 0 ≤ D)
    (hv : v = chA T a A) (hh : |h| ≤ A) (he : |e| ≤ K * A / 2 ^ 53) (hd : |h + e - X| ≤ D * A / 2 ^ 100) (hτ : |τ| ≤ T)
    (t1 : |tl| ≤ T / 2 ^ 52) (t2 : |th + tl - τ| ≤ T / 2 ^ 98) (t3 : |th| ≤ T * (1 + 1 / 2 ^ 51))
    (p1 : |ph + pl - h * th| ≤ 1 / 2 ^ 300) (p2 : |pl| ≤ T * A / 2 ^ 53 * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 299) (s1 : sh + sl = ph + a) (s2 : |sl| ≤ v / 2 ^ 53)
    (r1 : |d1 - h * tl| ≤ 1 / 2 ^ 53 * |h * tl| + 1 / 2 ^ 1000) (r2 : |d2 - (pl + sl)| ≤ 1 / 2 ^ 53 * |pl + sl| + 1 / 2 ^ 1000)
    (r3 : |d3 - (d1 + d2)| ≤ 1 / 2 ^ 53 * |d1 + d2| + 1 / 2 ^ 1000)
    (r4 : |q - e * th| ≤ 1 / 2 ^ 53 * |e * th| + 1 / 2 ^ 1000) (r5 : |e' - (q + d3)| ≤ 1 / 2 ^ 53 * |q + d3| + 1 / 2 ^ 1000) :
    |e'| ≤ (K + 5) * v / 2 ^ 53 ∧ |sh + e' - (a + τ * X)| ≤ (D + 8) * v / 2 ^ 100 := by
  have v1 : |a| + T * A ≤ v * (1 - 1 / 2 ^ 41) ∧ 1 / 2 ^ 200 ≤ v := by
    have := abs_nonneg a; have q := mul_nonneg T0 A0
    rw [hv, chA]; constructor <;> linarith only [this, q, show (1 : ℝ) / 2 ^ 200 ≥ 0 by positivity]
  obtain ⟨v1, v2⟩ := v1
  have a0 := abs_nonneg a
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) v2
  have TA : T * A ≤ v := by linarith only [v1, a0, v0]
  have KV : K * v ≤ 35 * v := mul_le_mul_of_nonneg_right K1 v0.le
  have KV0 : 0 ≤ K * v := mul_nonneg K0 v0.le
  have KTA : K * (T * A) ≤ K * v := mul_le_mul_of_nonneg_left TA K0
  have T1 : (1 : ℝ) / 2 ^ 1000 * 1024 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 200) := by norm_num
  have T2 : (1 : ℝ) / 2 ^ 299 * 1024 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 200) := by norm_num
  have T3 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 299 ∧ (0 : ℝ) < 1 / 2 ^ 1000 := by constructor <;> norm_num
  obtain ⟨T3, T4⟩ := T3
  have b1 : |h * tl| ≤ 2 * v / 2 ^ 53 := (mul_le' hh t1).trans (by linarith only [TA])
  have b2 : |pl + sl| ≤ 33 / 16 * v / 2 ^ 53 := (tri2 p2 s2).trans (by linarith only [TA, T2, v2, v0])
  have b3 : |d1 + d2| ≤ 33 / 8 * v / 2 ^ 53 := by
    have := tri2 (tri2 r1 b1) (tri2 r2 b2)
    rw [sub_add_cancel, sub_add_cancel] at this
    linarith only [this, b1, b2, T1, T4, v2, v0]
  have b3' : |d3| ≤ 67 / 16 * v / 2 ^ 53 := by
    have := tri2 r3 b3; rw [sub_add_cancel] at this; linarith only [this, b3, T1, T4, v2, v0]
  have b4 : |e * th| ≤ K * v / 2 ^ 53 * (1 + 1 / 2 ^ 51) := (mul_le' he t3).trans (by linarith only [KTA])
  have b5 : |q + d3| ≤ (K * v + 17 / 4 * v) / 2 ^ 53 := by
    have := tri2 (tri2 r4 b4) b3'; rw [sub_add_cancel] at this; linarith only [this, b4, KV, KV0, T1, T4, v2, v0]
  constructor
  · have := tri2 r5 b5; rw [sub_add_cancel] at this
    rw [add_mul]; linarith only [this, b5, KV, KV0, T1, T4, v2, v0]
  · have c1 : |(h + e - X) * τ| ≤ D * v / 2 ^ 100 := by
      have g := mul_le_mul_of_nonneg_left TA D0
      exact (mul_le' hd hτ).trans (by linarith only [g])
    have c2 : |(h + e) * (th + tl - τ)| ≤ 65 / 64 * v / 2 ^ 98 := by
      have w : |h + e| ≤ A * (65 / 64) := (tri2 hh he).trans (by have := mul_le_mul_of_nonneg_right K1 A0; linarith only [this, A0])
      exact (mul_le' w t2).trans (by linarith only [TA])
    have c3 : |e * tl| ≤ 2 * (K * v) / 2 ^ 106 := (mul_le' he t1).trans (by linarith only [KTA])
    have E := tri3 (tri3 r5 r4 r3) (tri2 r1 r2) (tri3 c1 (tri2 c2 (ng c3)) p1)
    rw [show e' - (q + d3) + (q - e * th) + (d3 - (d1 + d2)) + (d1 - h * tl + (d2 - (pl + sl))) +
      ((h + e - X) * τ + ((h + e) * (th + tl - τ) + -(e * tl)) + (ph + pl - h * th)) = sh + e' - (a + τ * X) by linear_combination -s1] at E
    refine E.trans ?_
    rw [add_mul]
    linarith only [b1, b2, b3, b4, b5, KV, KV0, T1, T2, T3, T4, v2, v0]

/-- `x*y + z` as two operations, the first exact with FMA. -/
theorem maD_ok (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) {P Z : ℝ} (hP : |val x * val y| ≤ P) (hZ : |val z| ≤ Z)
    (h1 : P ≤ 2 ^ 900) (h2 : Z ≤ 2 ^ 900) :
    Fin64 (maD b x y z) ∧ ∃ q : ℝ, |q - val x * val y| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1000 ∧
      |val (maD b x y z) - (q + val z)| ≤ 1 / 2 ^ 53 * |q + val z| + 1 / 2 ^ 1000 := by
  have big : (2 : ℝ) ^ 900 * 8 ≤ 2 ^ 1000 := by norm_num
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have one : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have P0 := (abs_nonneg _).trans hP
  have big' := big900
  cases b
  · obtain ⟨f, -, e⟩ := op_mul fx fy (hP.trans (by linarith only [h1, big, one]))
    have t := tri2 (tri2 e hP) hZ
    rw [sub_add_cancel] at t
    obtain ⟨f', -, e'⟩ := op_add f fz (t.trans (by linarith only [hP, h1, h2, big, one, sm]))
    exact ⟨f', _, e, e'⟩
  · have t := tri2 hP hZ
    have f := fma_fin fx fy fz (t.trans (by linarith only [h1, h2, big, one, big']))
    refine ⟨f, val x * val y, by rw [sub_self, abs_zero]; positivity, ?_⟩
    change |val (ExecFloat.Binary.fma x y z) - _| ≤ _
    rw [fma_val f]; exact rerr _

theorem ChB.step (b : Bool) {h a : Binary64} {e : Option Binary64} {t : Binary64 × Binary64} {X A K D T τ : ℝ} (H : ChB h e X A K D) (fa : Fin64 a)
    (ht : Pb t τ (T * (1 + 1 / 2 ^ 51)) (T / 2 ^ 52) (T / 2 ^ 98)) (hτ : |τ| ≤ T) (hT : T ≤ 21 / 16) (hA : A ≤ 2 ^ 62) (ha : |val a| ≤ 2 ^ 62)
    (K0 : 0 ≤ K) (K1 : K ≤ 35) (D0 : 0 ≤ D) :
    ChB (t2s (h * t.1) a).1 (some (match e with
      | none => h * t.2 + (mulE b h t.1 (h * t.1) + (t2s (h * t.1) a).2)
      | some e => maD b e t.1 (h * t.2 + (mulE b h t.1 (h * t.1) + (t2s (h * t.1) a).2)))) (val a + τ * X) (chA T (val a) A) (K + 5) (D + 8) := by
  have T0 := (abs_nonneg _).trans hτ
  have A0 := (abs_nonneg _).trans H.lh
  have a0 := abs_nonneg (val a)
  have TA0 := mul_nonneg T0 A0
  have TA : T * A ≤ 21 / 16 * 2 ^ 62 := mul_le_mul hT hA A0 (by norm_num)
  have KA0 := mul_nonneg K0 A0
  have KA : K * A ≤ 35 * 2 ^ 62 := mul_le_mul K1 hA A0 (by norm_num)
  have KTA : K * A * T ≤ 35 * 2 ^ 62 * (21 / 16) := mul_le_mul KA hT T0 (by positivity)
  have big : (2 : ℝ) ^ 62 * 2 ^ 10 ≤ 2 ^ 900 := by norm_num
  have big2 : (2 : ℝ) ^ 900 * 8 ≤ 2 ^ 1000 := by norm_num
  have S1 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 60 ≤ 1 / 2 ^ 299 := by norm_num
  have S2 : (1 : ℝ) / 2 ^ 299 * 2 ^ 80 ≤ 1 / 2 ^ 200 := by norm_num
  have S3 : (0 : ℝ) < 1 / 2 ^ 299 ∧ (1 : ℝ) / 2 ^ 200 ≤ 1 := by constructor <;> norm_num
  obtain ⟨S3, S4⟩ := S3
  have p := prd_err b H.fh ht.fh (A := A) (B := T * (1 + 1 / 2 ^ 51)) H.lh ht.h (hA.trans (by norm_num)) (by linarith only [hT])
  have p1 : |val (h * t.1) + val (mulE b h t.1 (h * t.1)) - val h * val t.1| ≤ 1 / 2 ^ 300 := p.e
  have p2 : |val (mulE b h t.1 (h * t.1))| ≤ T * A / 2 ^ 53 * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 299 := p.l.trans (by linarith only [TA0])
  have p3 : |val (h * t.1)| ≤ T * A * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 299 := p.h.trans (by linarith only [TA0, S1, S3])
  have fp : Fin64 (h * t.1) := p.fh
  have fl : Fin64 (mulE b h t.1 (h * t.1)) := p.fl
  have w := two_err fp fa (p3.trans (by linarith only [TA, big, S2, S3, S4])) (ha.trans (by linarith only [big])) (tri2 p3 ha)
  have w' := two_err fp fa (p3.trans (by linarith only [TA, big, S2, S3, S4])) (ha.trans (by linarith only [big])) (tri2 p3 le_rfl)
  have s1 : val (t2s (h * t.1) a).1 + val (t2s (h * t.1) a).2 = val (h * t.1) + val a := sub_eq_zero.1 (abs_nonpos_iff.1 w.e)
  have v1 : |val (t2s (h * t.1) a).1| ≤ chA T (val a) A := w'.h.trans (by unfold chA; linarith only [TA0, a0, S1, S2, S3])
  have s2 : |val (t2s (h * t.1) a).2| ≤ chA T (val a) A / 2 ^ 53 := w'.l.trans (by unfold chA; linarith only [TA0, a0, S1, S2, S3])
  have s2' := w.l
  have b1 : |val h * val t.2| ≤ T * A / 2 ^ 52 := (mul_le' H.lh ht.l).trans (by linarith only)
  obtain ⟨f1, -, r1⟩ := op_mul H.fh ht.fl (b1.trans (by linarith only [TA, big, big2]))
  have b2 := tri2 p2 s2'
  obtain ⟨f2, -, r2⟩ := op_add fl w.fl (b2.trans (by linarith only [TA, TA0, big, big2, S1, S2, S3, S4]))
  have b3 := tri2 (tri2 r1 b1) (tri2 r2 b2)
  rw [sub_add_cancel, sub_add_cancel] at b3
  have b3' : |val (h * t.2) + val (mulE b h t.1 (h * t.1) + (t2s (h * t.1) a).2)| ≤ 2 ^ 62 := b3.trans (by linarith only [b1, b2, TA, TA0, S1, S2, S3, S4])
  obtain ⟨f3, -, r3⟩ := op_add f1 f2 (b3'.trans (by linarith only [big, big2]))
  have b4 := tri2 r3 b3'
  rw [sub_add_cancel] at b4
  have b4' : |val (h * t.2 + (mulE b h t.1 (h * t.1) + (t2s (h * t.1) a).2))| ≤ 2 ^ 63 := b4.trans (by linarith only [b3', S1, S2, S3, S4])
  suffices Q : ∀ e' : Binary64, ∀ q : ℝ, Fin64 e' → |q - val (e.getD (word 0)) * val t.1| ≤ 1 / 2 ^ 53 * |val (e.getD (word 0)) * val t.1| + 1 / 2 ^ 1000 →
      |val e' - (q + val (h * t.2 + (mulE b h t.1 (h * t.1) + (t2s (h * t.1) a).2)))| ≤
        1 / 2 ^ 53 * |q + val (h * t.2 + (mulE b h t.1 (h * t.1) + (t2s (h * t.1) a).2))| + 1 / 2 ^ 1000 →
      ChB (t2s (h * t.1) a).1 (some e') (val a + τ * X) (chA T (val a) A) (K + 5) (D + 8) by
    cases e with
    | none =>
      refine Q _ 0 f3 ?_ ?_
      · rw [Option.getD_none, w0_ok.2, zero_mul, sub_zero, abs_zero]; positivity
      · rw [zero_add, sub_self, abs_zero]; positivity
    | some e =>
      have m := mul_le' H.le ht.h
      rw [Option.getD_some] at m
      obtain ⟨f, q, q1, q2⟩ := maD_ok b (H.fe e rfl) ht.fh f3 (m.trans (by linarith only [KTA, big])) b4' le_rfl (by norm_num)
      exact Q _ q f q1 q2
  intro e' q fe r4 r5
  obtain ⟨g1, g2⟩ := F64.step T0 A0 K0 K1 D0 rfl H.lh H.le H.d hτ ht.l ht.e ht.h p1 p2 s1 s2 r1 r2 r3 r4 r5
  exact ⟨w.fh, v1, fun v hv => by rw [← Option.mem_some_iff.1 hv]; exact fe, g1, g2⟩

end Mathri.Special.BesselN.F64
