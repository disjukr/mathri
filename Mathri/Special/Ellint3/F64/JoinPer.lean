/-
The complete part `2j·Π(ν, π/2)` (`per_ok`) and its sum with the quadrant's pair (`join_core`), for `Mathri.Special.Ellint3.F64.JoinOk`.
-/
module

public import Mathri.Special.Ellint3.F64.JoinTurn
public import Mathri.Special.Ellint3.F64.JoinReal
public import Mathri.Special.F64.Wp
import Mathri.Special.Ellint3.F64.JoinSum
import Mathri.Special.CompEllint3.F64.PairOk
import Mathri.Special.F64.WpMul
import Mathri.Special.F64.RootScale
import Mathri.Special.F64.EllMain
import Mathri.Special.CompEllint3.F64.Num
import Mathri.F64.TwoSum
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.Real.PiBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.CompEllint3.F64 (compS compS_ok6)
open Mathri.Special.RootFaithful (onGrid_scale_down)

set_option exponentiation.threshold 2000

variable {ν m r σ c : ℝ} {j : ℕ} {e : ℤ} {k n x xs sg : Binary64} {z q : Pair}

/-- The parameters. -/
structure Par (k n : Binary64) : Prop where
  fk : Fin64 k
  k0 : 1 / 2 ^ 40 ≤ val k
  k1 : val k < 1
  fn : Fin64 n
  n0 : 1 / 2 ^ 80 ≤ |val n|
  n1 : |val n| ≤ 2 ^ 251
  hn : val n ≠ 1

theorem Par.box (h : Par k n) : 0 ≤ val k ^ 2 ∧ val k ^ 2 < 1 ∧ 1 / 2 ^ 333 ≤ |incP (val n) (val k ^ 2) (Real.pi / 2)| ∧
    |incP (val n) (val k ^ 2) (Real.pi / 2)| ≤ 2 ^ 56 := by
  have kp : 0 < val k := lt_of_lt_of_le (by positivity) h.k0
  have a := lt_one_le h.fk (by rw [abs_of_pos kp]; exact h.k1)
  rw [abs_of_pos kp] at a
  have q : val k ^ 2 ≤ val k := by rw [sq]; exact mul_le_of_le_one_left kp.le h.k1.le
  have q' : 1 / 2 ^ 80 ≤ val k ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h.k0 2
    exact le_trans (by norm_num) this
  refine ⟨sq_nonneg _, lt_of_le_of_lt q h.k1, comp_box q' (by linarith only [q, a, (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 ^ 53)]) h.n0 h.n1 (fun t => ?_) h.hn⟩
  rcases le_or_gt (val n) 0 with s | s
  · linarith only [s, (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1)]
  · have := lt_one_le h.fn (by rw [abs_of_pos s]; exact t)
    rw [abs_of_pos s] at this
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 ^ 53)]

/-- **`2j·Π(ν, π/2)`.** -/
theorem per_ok (b : Bool) (hp : Par k n) (h : Arg x xs sg z r σ j e) (j1 : 1 ≤ j) :
    Wp (2 ^ 42 + 2 ^ 32) 4 600 (perP b k n x xs z) (2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2)) := by
  obtain ⟨-, -, A0, A1⟩ := hp.box
  have kp : 0 < val k := lt_of_lt_of_le (by positivity) hp.k0
  obtain ⟨V, i, l, f1, f2, f3, f4, i0, i1, l0, l1, s1, s2, V0, V1, ln, er, eq⟩ := compS_ok6 b k n hp.fk kp.le hp.k1 hp.fn hp.hn fun _ => le_trans (by norm_num) hp.k0
  obtain ⟨T, Y0, Y1⟩ := turn_ok b h j1
  unfold perP
  rw [eq] at A0 A1 ⊢
  generalize compS b true k n = c at *
  generalize turnP b x xs z = t at *
  generalize 2 * (j : ℝ) * 2 ^ e = Y at *
  have Vp : 0 < V := lt_of_lt_of_le (by positivity) V0
  have Yp : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  have I0 : (0 : ℝ) < 2 ^ i := by positivity
  have L0 : (0 : ℝ) < 2 ^ l := by positivity
  have L1 : (2 : ℝ) ^ l ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) l1
  have I1 : (2 : ℝ) ^ i ≤ 2 := (zpow_le_zpow_right₀ (by norm_num) i1).trans (by norm_num)
  have aV := abs_of_pos Vp
  have W : Wp (2 ^ 42) (2 ^ 5) 70 c.v V := ⟨f1, f2, .inr (by rw [aV]; exact le_trans (by norm_num) V0), by rw [aV]; exact V1,
    by rw [aV]; exact ln.trans (le_of_eq (by norm_num)), by rw [aV]; exact er.trans (le_of_eq (by norm_num))⟩
  have P := W.mul b T (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t => absurd t (by simp [Vp.ne', Yp.ne'])
  have VY : |V * Y| = V * Y := abs_of_pos (mul_pos Vp Yp)
  rw [abs_mul, abs_mul, aV, s1, s2, abs_of_pos L0] at A0 A1
  -- the sizes
  have a0 : 1 / 2 ^ 546 ≤ V * 2 ^ i * 2 ^ l * Y := le_trans (by norm_num) (mul_le_mul A0 Y0 (by positivity) (by positivity))
  have a1 : V * 2 ^ i * 2 ^ l * Y ≤ 2 ^ 600 := (mul_le_mul A1 Y1 Yp.le (by positivity)).trans (by norm_num)
  have b0 : 1 / 2 ^ 600 ≤ |V * Y| * 2 ^ i := by
    rw [VY]
    have := mul_le_mul_of_nonneg_left L1 (by positivity : 0 ≤ V * 2 ^ i * Y)
    linarith only [this, a0, (by norm_num : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 546)]
  have b1 : |V * Y| * 2 ^ i ≤ 2 ^ 600 := by
    rw [VY]; exact (mul_le_mul (mul_le_mul V1 Y1 Yp.le (by positivity)) I1 I0.le (by positivity)).trans (by norm_num)
  obtain ⟨τ, hτ, vτ⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ val c.s1 = τ * 2 ^ i := by
    rcases abs_choice (val c.s1) with s | s
    · exact ⟨1, .inl rfl, by rw [one_mul, ← s1, s]⟩
    · exact ⟨-1, .inr rfl, by rw [← s1, s]; ring⟩
  have aτ : |τ| = 1 := by rcases hτ with s | s <;> rw [s] <;> simp
  have Q := P.scl (by norm_num) (by norm_num) f3 hτ vτ (le_trans (by norm_num) b0) (n' := 600) (by norm_num) b0 b1
  have e2 : |τ * (V * Y * 2 ^ i)| * 2 ^ l = V * 2 ^ i * 2 ^ l * Y := by
    rw [abs_mul, aτ, one_mul, abs_mul, VY, abs_of_pos I0]; ring
  have R := Q.scl (by norm_num) (by norm_num) f4 (.inl rfl) (by rw [s2, one_mul]) (by rw [e2]; exact le_trans (by norm_num) a0) (n' := 600)
    (by norm_num) (by rw [e2]; exact le_trans (by norm_num) a0) (by rw [e2]; exact a1)
  have e3 : 1 * (τ * (V * Y * 2 ^ i) * 2 ^ l) = Y * (V * val c.s1 * val c.s2) := by rw [vτ, s2]; ring
  rw [e3] at R
  exact R.mono (by norm_num) (by norm_num) le_rfl

/-- **The sum**, `M` its size. -/
theorem join_core (b : Bool) (hp : Par k n) (h : Arg x xs sg z r σ j e) (j1 : 1 ≤ j) (q1 : Fin64 q.1) (q2 : Fin64 q.2) (b1 : |val q.1| ≤ 2 ^ 800)
    (b2 : |val q.2| ≤ 2 ^ 800) {M : ℝ} (hA : 2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)| ≤ M) (h1 : |val q.1| ≤ 3 / 2 * M)
    (h2 : |val q.2| ≤ 1 / 2 ^ 45 * M) :
    let o := pAd2 (perP b k n x xs z) (sg * xs * q.1, sg * xs * q.2)
    Fin64 o.1 ∧ Fin64 o.2 ∧
      |val o.1 + val o.2 - 2 ^ e * (2 * j * incP (val n) (val k ^ 2) (Real.pi / 2) + σ * (val q.1 + val q.2))| ≤
        2 ^ e * ((2 ^ 42 + 2 ^ 32) / 2 ^ 100 * (2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)|) + 1 / 2 ^ 88 * M) ∧ |val o.2| ≤ 1 / 2 ^ 49 * (2 ^ e * M) := by
  intro o
  obtain ⟨-, -, A0, A1⟩ := hp.box
  have P := per_ok b hp h j1
  obtain ⟨-, Y0, Y1⟩ := turn_ok b h j1
  have J : (1 : ℝ) ≤ j := by exact_mod_cast j1
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  have E1 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) h.e1
  have aσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by rcases h.hσ with h | h <;> rw [h] <;> simp
  -- the sign and the scale
  have es : val sg * val xs = σ * 2 ^ e := by rw [h.vs, h.vt]
  have gs : OnGrid (σ * (2 : ℝ) ^ e) := by
    have g : OnGrid ((2 : ℝ) ^ e) := by rw [← h.vt]; exact onGrid_val h.ft
    rcases h.hσ with s | s <;> rw [s]
    · rwa [one_mul]
    · rw [neg_one_mul]; exact onGrid_neg g
  obtain ⟨ft, vt, -⟩ := op_mul h.fs h.ft (by rw [es, aσ, abs_of_pos E0]; exact E1.trans (by norm_num))
  rw [es, roundAt_of_onGrid gs] at vt
  have big : (2 : ℝ) ^ 800 * 2 + 1 ≤ 2 ^ 890 := by norm_num
  have B8 : (0 : ℝ) < 2 ^ 800 := by positivity
  obtain ⟨g1, w1⟩ := scl_near q1 (by linarith only [b1, big, B8]) ft h.hσ vt h.e0 h.e1
  obtain ⟨g2, w2⟩ := scl_near q2 (by linarith only [b2, big, B8]) ft h.hσ vt h.e0 h.e1
  have a1 := abs_sub_abs_le_abs_sub (val (sg * xs * q.1)) (σ * (val q.1 * 2 ^ e))
  have a2 := abs_sub_abs_le_abs_sub (val (sg * xs * q.2)) (σ * (val q.2 * 2 ^ e))
  rw [aσ, abs_mul, abs_of_pos E0] at a1 a2
  have h1' := mul_le_mul_of_nonneg_right h1 E0.le
  have h2' := mul_le_mul_of_nonneg_right h2 E0.le
  have b1' := (mul_le_mul b1 E1 E0.le B8.le)
  have b2' := (mul_le_mul b2 E1 E0.le B8.le)
  have hA' := mul_le_mul_of_nonneg_right hA E0.le
  -- the size of the complete part
  have aY : |2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2)| = 2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)| * 2 ^ e := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (j : ℝ) * 2 ^ e)]; ring
  have lo : 1 / 2 ^ 546 ≤ 2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)| * 2 ^ e := by
    have := mul_le_mul Y0 A0 (by positivity) (by positivity)
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 546 = 1 / 2 ^ 213 * (1 / 2 ^ 333))]
  have hi : 2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)| * 2 ^ e ≤ 2 ^ 481 := by
    have := mul_le_mul Y1 A1 (abs_nonneg _) (by positivity)
    linarith only [this, (by norm_num : (2 : ℝ) ^ 481 = 2 ^ 425 * 2 ^ 56)]
  have Mlo : 1 / 2 ^ 332 * 2 ^ e ≤ M * 2 ^ e := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hA) E0.le
    have := mul_le_mul J A0 (by positivity) (by positivity)
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 332 = 2 * (1 * (1 / 2 ^ 333)))]
  have err := P.err
  have pl := P.ln
  rw [aY] at err pl
  have ph : |val (perP b k n x xs z).1| ≤ 5 / 4 * (2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)| * 2 ^ e) := by
    have t1 := abs_add_le (val (perP b k n x xs z).1 + val (perP b k n x xs z).2 - 2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2))
      (2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2) - val (perP b k n x xs z).2)
    have t2 := abs_sub (2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2)) (val (perP b k n x xs z).2)
    rw [aY] at t2
    rw [show val (perP b k n x xs z).1 + val (perP b k n x xs z).2 - 2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2) +
      (2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2) - val (perP b k n x xs z).2) = val (perP b k n x xs z).1 by ring] at t1
    norm_num at err pl ⊢
    linarith only [t1, t2, err, pl, lo, (by positivity : (0 : ℝ) < 1 / 2 ^ 546)]
  have B4 : (2 : ℝ) ^ 481 * 2 ≤ 2 ^ 890 := by norm_num
  have s0 : (0 : ℝ) < 1 / 2 ^ 546 := by positivity
  have t9 : (1 : ℝ) / 2 ^ 460 ≤ 1 := by norm_num
  have t9' := mul_le_mul_of_nonneg_right t9 E0.le
  have t8 : 1 / 2 ^ 460 * (2 : ℝ) ^ e ≤ 1 / 2 ^ 120 * (M * 2 ^ e) := by
    linarith only [mul_le_mul_of_nonneg_left Mlo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 120), E0,
      mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 460 ≤ 1 / 2 ^ 120 * (1 / 2 ^ 332)) E0.le]
  obtain ⟨F1, F2, er, ln⟩ := add_abs (p := perP b k n x xs z) (q := (sg * xs * q.1, sg * xs * q.2)) (M := M * 2 ^ e) P.fh P.fl g1 g2
    (by linarith only [lo, hA', (by norm_num : (1 : ℝ) / 2 ^ 850 ≤ 1 / 2 ^ 546)])
    (by linarith only [ph, hA', lo, s0]) (by show |val (sg * xs * q.1)| ≤ _; linarith only [a1, w1, h1', t8, hA', lo, s0])
    (by norm_num at pl ⊢; linarith only [pl, hA', lo, s0]) (by show |val (sg * xs * q.2)| ≤ _; linarith only [a2, w2, h2', t8, hA', lo, s0])
    (by linarith only [ph, hi, B4, lo, s0]) (by show |val (sg * xs * q.1)| ≤ _; linarith only [a1, w1, b1', t9', E1, big, B8])
    (by norm_num at pl; linarith only [pl, hi, B4, lo, s0]) (by show |val (sg * xs * q.2)| ≤ _; linarith only [a2, w2, b2', t9', E1, big, B8])
  refine ⟨F1, F2, ?_, by rw [mul_comm (2 ^ e) M]; exact ln⟩
  change |val o.1 + val o.2 - (_ + (val (sg * xs * q.1) + val (sg * xs * q.2)))| ≤ _ at er
  have u1 := abs_add_le (val o.1 + val o.2 - (val (perP b k n x xs z).1 + val (perP b k n x xs z).2 + (val (sg * xs * q.1) + val (sg * xs * q.2))))
    ((val (perP b k n x xs z).1 + val (perP b k n x xs z).2 - 2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2)) +
      ((val (sg * xs * q.1) - σ * (val q.1 * 2 ^ e)) + (val (sg * xs * q.2) - σ * (val q.2 * 2 ^ e))))
  have u2 := abs_add_le (val (perP b k n x xs z).1 + val (perP b k n x xs z).2 - 2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2))
    ((val (sg * xs * q.1) - σ * (val q.1 * 2 ^ e)) + (val (sg * xs * q.2) - σ * (val q.2 * 2 ^ e)))
  have u3 := abs_add_le (val (sg * xs * q.1) - σ * (val q.1 * 2 ^ e)) (val (sg * xs * q.2) - σ * (val q.2 * 2 ^ e))
  rw [show val o.1 + val o.2 - 2 ^ e * (2 * j * incP (val n) (val k ^ 2) (Real.pi / 2) + σ * (val q.1 + val q.2)) =
    val o.1 + val o.2 - (val (perP b k n x xs z).1 + val (perP b k n x xs z).2 + (val (sg * xs * q.1) + val (sg * xs * q.2))) +
    ((val (perP b k n x xs z).1 + val (perP b k n x xs z).2 - 2 * j * 2 ^ e * incP (val n) (val k ^ 2) (Real.pi / 2)) +
      ((val (sg * xs * q.1) - σ * (val q.1 * 2 ^ e)) + (val (sg * xs * q.2) - σ * (val q.2 * 2 ^ e)))) by ring]
  linarith only [u1, u2, u3, er, err, w1, w2, t8, hA', lo, s0]

end Mathri.Special.Ellint3.F64
