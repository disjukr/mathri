/-
Operations of the end of `Mathri.Special.CompEllint3.F64.Pair`: a pair times a power of two, a sum of pairs of any signs, a quotient of zero, and
`k` split into its significand and a power of two.
-/
module

public import Mathri.Special.CompEllint3.F64.Num
import Mathri.Special.CompEllint3.F64.Init
import Mathri.Special.F64.DqDiv
import Mathri.Special.F64.RootScale
import Mathri.F64.TwoSum
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wSgn)
open Mathri.Special.RootFaithful (onGrid_scale_down scale_exact)

set_option exponentiation.threshold 2000

variable {k l σ X Y S e₁ e₂ : ℝ} {n : ℕ} {m : ℤ} {p q : Pair}

/-- A pair times a signed power of two: the head exactly. -/
theorem scale_pair (h : Wp k l n p X) (hX : X ≠ 0) (hn : n ≤ 190) (hk : k ≤ 2 ^ 48) (hl : l ≤ 8) {s : Binary64} (fs : Fin64 s) (hσ : σ = 1 ∨ σ = -1)
    (vs : val s = σ * 2 ^ m) (m0 : -511 ≤ m) (m1 : m ≤ 1) :
    Fin64 (p.1 * s) ∧ Fin64 (p.2 * s) ∧ |val (p.1 * s) + val (p.2 * s) - σ * (X * 2 ^ m)| ≤ (k + 1) / 2 ^ 100 * (|X| * 2 ^ m) + 1 / 2 ^ 1000 ∧
      |val (p.2 * s)| ≤ 9 / 2 ^ 53 * (|X| * 2 ^ m) + 1 / 2 ^ 1000 := by
  have q0 : (0 : ℝ) < 2 ^ m := by positivity
  have q2 : (2 : ℝ) ^ m ≤ 2 := by
    calc (2 : ℝ) ^ m ≤ 2 ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) m1
      _ = 2 := by norm_num
  have X0 := abs_pos.2 hX
  have lo := (h.lo.resolve_left hX)
  have hi : |X| ≤ 2 ^ 190 := h.hi.trans (pow_le_pow_right₀ (by norm_num) hn)
  have lo' : 1 / 2 ^ 190 ≤ |X| := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)).trans lo
  have ln : |val p.2| ≤ 8 / 2 ^ 53 * |X| := h.ln.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by positivity)) X0.le)
  have er : |val p.1 + val p.2 - X| ≤ 1 / 2 ^ 52 * |X| := h.err.trans (mul_le_mul_of_nonneg_right
    (by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; exact hk) X0.le)
  have aσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by rcases hσ with h | h <;> rw [h] <;> simp
  have hd : |val p.1 - X| ≤ 1 / 2 ^ 49 * |X| := by
    have := abs_sub (val p.1 + val p.2 - X) (val p.2)
    rw [show val p.1 + val p.2 - X - val p.2 = val p.1 - X by ring] at this
    linarith only [this, ln, er, X0]
  have hd' : |X| / 2 ≤ |val p.1| := by
    have := abs_sub_abs_le_abs_sub X (val p.1); rw [abs_sub_comm X] at this; linarith only [this, hd, X0]
  have hd2 : |val p.1| ≤ 2 * |X| := by
    have := abs_sub_abs_le_abs_sub (val p.1) X; linarith only [this, hd, X0]
  have big : (2 : ℝ) ^ 190 * 8 ≤ 2 ^ 1000 := by norm_num
  have g : OnGrid (val p.1 * 2 ^ m) := onGrid_scale_down (k := -191) (onGrid_val h.fh) (by
    refine le_trans ?_ hd'; refine le_trans ?_ (div_le_div_of_nonneg_right lo' (by norm_num)); norm_num) (by omega)
  obtain ⟨f1, v1⟩ := scale_sgn h.fh fs hσ vs g (by
    rw [abs_mul, abs_of_pos q0]
    have := mul_le_mul hd2 q2 q0.le (by positivity)
    linarith only [this, hi, big])
  have t2 : |val p.2 * 2 ^ m| ≤ 8 / 2 ^ 53 * (|X| * 2 ^ m) := by
    rw [abs_mul, abs_of_pos q0, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ln q0.le
  have XX : |X| * 2 ^ m ≤ 2 ^ 190 * 2 := mul_le_mul hi q2 q0.le (by positivity)
  have X2 : 0 < |X| * 2 ^ m := mul_pos X0 q0
  have e2 : val p.2 * val s = σ * (val p.2 * 2 ^ m) := by rw [vs]; ring
  obtain ⟨f2, -, e⟩ := op_mul h.fl fs (by rw [e2, aσ]; linarith only [t2, XX, big, X2])
  rw [e2, aσ] at e
  refine ⟨f1, f2, ?_, ?_⟩
  · have r := mul_le_mul_of_nonneg_right h.err q0.le
    rw [← abs_of_pos q0, ← abs_mul, abs_of_pos q0] at r
    rw [v1, show σ * (val p.1 * 2 ^ m) + val (p.2 * s) - σ * (X * 2 ^ m) = σ * ((val p.1 + val p.2 - X) * 2 ^ m) + (val (p.2 * s) - σ * (val p.2 * 2 ^ m)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [aσ, add_div]
    linarith only [r, e, t2, X2]
  · have := abs_sub_abs_le_abs_sub (val (p.2 * s)) (σ * (val p.2 * 2 ^ m))
    rw [aσ] at this
    linarith only [this, e, t2, X2]

/-- A sum of pairs of any signs, by the size of the sum. -/
theorem add_any (fp : Fin64 p.1) (fp' : Fin64 p.2) (fq : Fin64 q.1) (fq' : Fin64 q.2) (S0 : 0 < S) (lo : 1 / 2 ^ n ≤ S) (hi : S ≤ 2 ^ n) (hn : n ≤ 190)
    (p1 : |val p.1| ≤ 3 * S) (q1 : |val q.1| ≤ 3 * S) (p2 : |val p.2| ≤ 1 / 2 ^ 48 * S) (q2 : |val q.2| ≤ 1 / 2 ^ 48 * S)
    (he₁ : |val p.1 + val p.2 - X| ≤ e₁ / 2 ^ 100 * S) (he₂ : |val q.1 + val q.2 - Y| ≤ e₂ / 2 ^ 100 * S) (hS : X + Y = S) (he : e₁ + e₂ + 8 ≤ 2 ^ 47) :
    Wp (e₁ + e₂ + 8) (9 / 8) n (pAd2 p q) S := by
  have big : (2 : ℝ) ^ 190 * 8 ≤ 2 ^ 900 := by norm_num
  have big' : (2 : ℝ) ^ 190 * 8 ≤ 2 ^ 1000 := by norm_num
  have hi' : S ≤ 2 ^ 190 := hi.trans (pow_le_pow_right₀ (by norm_num) hn)
  have lo' : 1 / 2 ^ 190 ≤ S := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)).trans lo
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * S := by
    linarith only [lo', (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 190))]
  obtain ⟨f1, f2, v1, v2⟩ := t2s_spec fp fq (by linarith only [p1, hi', big]) (by linarith only [q1, hi', big])
  have r := rerr (val p.1 + val q.1)
  rw [← v1] at r
  have s1 := (abs_add_le (val p.1) (val q.1)).trans (add_le_add p1 q1)
  have s2 : |val (t2s p.1 q.1).2| ≤ 7 / 2 ^ 53 * S := by
    rw [show val (t2s p.1 q.1).2 = -(val (t2s p.1 q.1).1 - (val p.1 + val q.1)) by linarith only [v2], abs_neg]
    linarith only [r, s1, t0, S0]
  have a2 := (abs_add_le (val p.2) (val q.2)).trans (add_le_add p2 q2)
  obtain ⟨g1, -, e1⟩ := op_add fp' fq' (by linarith only [a2, hi', big', S0])
  have b1 : |val (p.2 + q.2)| ≤ 1 / 2 ^ 46 * S := by
    have := abs_sub_abs_le_abs_sub (val (p.2 + q.2)) (val p.2 + val q.2)
    linarith only [this, e1, a2, t0, S0]
  have a3 := (abs_add_le (val (t2s p.1 q.1).2) (val (p.2 + q.2))).trans (add_le_add s2 b1)
  obtain ⟨g2, -, e2⟩ := op_add f2 g1 (by linarith only [a3, hi', big', S0])
  have b2 : |val ((t2s p.1 q.1).2 + (p.2 + q.2))| ≤ 1 / 8 * S := by
    have := abs_sub_abs_le_abs_sub (val ((t2s p.1 q.1).2 + (p.2 + q.2))) (val (t2s p.1 q.1).2 + val (p.2 + q.2))
    linarith only [this, e2, a3, t0, S0]
  refine wp_wide f1 g2 S0 lo hi (by omega) b2 ?_ he
  show |val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - S| ≤ _
  rw [show val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - S = (val p.1 + val p.2 - X) + (val q.1 + val q.2 - Y) +
    ((val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) + (val (p.2 + q.2) - (val p.2 + val q.2))) by linarith only [v2, hS]]
  refine (abs_add_le _ _).trans ?_
  have c1 := abs_add_le (val p.1 + val p.2 - X) (val q.1 + val q.2 - Y)
  have c2 := abs_add_le (val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) (val (p.2 + q.2) - (val p.2 + val q.2))
  rw [show (e₁ + e₂ + 8) / 2 ^ 100 * S = e₁ / 2 ^ 100 * S + e₂ / 2 ^ 100 * S + 8 / 2 ^ 100 * S by ring]
  linarith only [c1, c2, he₁, he₂, e1, e2, a2, a3, t0, S0]

/-- Zero over a pair. -/
theorem div_zero_ok (b : Bool) {j i : ℝ} (f1 : Fin64 p.1) (f2 : Fin64 p.2) (z1 : val p.1 = 0) (z2 : val p.2 = 0) (h : Wp j i 143 q Y) (hY : Y ≠ 0)
    (Y1 : |Y| ≤ 32) (hj : j ≤ 2 ^ 47) (hi : i ≤ 2 ^ 10) :
    Fin64 (pDiv b p q).1 ∧ Fin64 (pDiv b p q).2 ∧ val (pDiv b p q).1 = 0 ∧ |val (pDiv b p q).2| ≤ 1 / 2 ^ 150 := by
  obtain ⟨fo, vo⟩ := dq_one_ok
  have Y0 := abs_pos.2 hY
  have ln : |val q.2| ≤ 1 / 2 ^ 43 * |Y| := h.ln.trans (mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; norm_num at hi ⊢; exact hi) Y0.le)
  have er : |val q.1 + val q.2 - Y| ≤ 1 / 2 ^ 53 * |Y| := h.err.trans (mul_le_mul_of_nonneg_right
    (by rw [div_le_iff₀ (by positivity)]; norm_num at hj ⊢; exact hj) Y0.le)
  have hd : |val q.1 - Y| ≤ 1 / 2 * |Y| := by
    have := abs_sub (val q.1 + val q.2 - Y) (val q.2)
    rw [show val q.1 + val q.2 - Y - val q.2 = val q.1 - Y by ring] at this
    linarith only [this, ln, er, Y0]
  have h1 : |Y| / 2 ≤ |val q.1| := by
    have := abs_sub_abs_le_abs_sub Y (val q.1); rw [abs_sub_comm Y] at this; linarith only [this, hd]
  have h2 : |val q.1| ≤ 48 := by
    have := abs_sub_abs_le_abs_sub (val q.1) Y; linarith only [this, hd, Y1]
  have lo := h.lo.resolve_left hY
  have q0 : 0 < |val q.1| := by linarith only [h1, Y0]
  have iv : |1 / val q.1| ≤ 2 ^ 144 := by
    rw [abs_div, abs_one, div_le_iff₀ q0]
    have := mul_le_mul_of_nonneg_left (lo.trans (by linarith only [h1] : |Y| ≤ 2 * |val q.1|)) (by positivity : (0 : ℝ) ≤ 2 ^ 143)
    norm_num at this ⊢; linarith only [this]
  have B : (2 : ℝ) ^ 144 * 2 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨fi, ei⟩ := op_quo fo h.fh (abs_pos.1 q0) (by rw [vo]; linarith only [iv, B])
  rw [vo] at ei
  have hi' : |val (d64 0x3ff0000000000000 / q.1)| ≤ 2 ^ 145 := by
    have := abs_sub_abs_le_abs_sub (val (d64 0x3ff0000000000000 / q.1)) (1 / val q.1)
    norm_num at *; linarith only [this, ei, iv]
  obtain ⟨fQ, vQ, -⟩ := op_mul f1 fi (by rw [z1, zero_mul, abs_zero]; positivity)
  rw [z1, zero_mul, roundAt_of_onGrid onGrid_zero] at vQ
  unfold pDiv
  dsimp only
  generalize hI : d64 0x3ff0000000000000 / q.1 = I at *
  generalize p.1 * I = Q at *
  have nQ := val_neg fQ
  rw [vQ, neg_zero] at nQ
  -- the residual
  have R : Fin64 (pRes b Q q.1 p.1) ∧ |val (pRes b Q q.1 p.1)| ≤ 1 / 2 ^ 299 := by
    cases b
    · obtain ⟨g1, g2, d1, d2⟩ := mulE_near false fQ h.fh (by rw [vQ, abs_zero]; positivity) (h2.trans (by norm_num)) (by rw [vQ, zero_mul, abs_zero]; positivity)
      have w := mul_val g1
      rw [vQ, zero_mul, roundAt_of_onGrid onGrid_zero] at w
      rw [vQ, zero_mul, w, abs_zero, sub_zero, sub_zero, mul_zero, zero_add] at d2
      obtain ⟨g3, w3, -⟩ := op_sub f1 g1 (by rw [z1, w, sub_zero, abs_zero]; positivity)
      rw [z1, w, sub_zero, roundAt_of_onGrid onGrid_zero] at w3
      obtain ⟨g4, -, d4⟩ := op_sub g3 g2 (by rw [w3, zero_sub, abs_neg]; refine d2.trans ?_; norm_num)
      rw [w3, zero_sub, abs_neg] at d4
      have := abs_sub_abs_le_abs_sub (val (p.1 - Q * q.1 - mulE false Q q.1 (Q * q.1))) (-val (mulE false Q q.1 (Q * q.1)))
      rw [abs_neg] at this
      refine ⟨g4, ?_⟩
      show |val (p.1 - Q * q.1 - mulE false Q q.1 (Q * q.1))| ≤ _
      norm_num at *; linarith only [this, d4, d2]
    · obtain ⟨g, d⟩ := op_fma (neg_fin fQ) h.fh f1 (by rw [nQ, z1, zero_mul, add_zero, abs_zero]; positivity)
      rw [nQ, z1, zero_mul, add_zero, abs_zero, mul_zero, zero_add, sub_zero] at d
      exact ⟨g, d.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))⟩
  obtain ⟨fR, vR⟩ := R
  generalize pRes b Q q.1 p.1 = R at *
  obtain ⟨g5, d5⟩ := pFm_spec b (neg_fin fQ) h.fl f2 (M := 0) (by rw [nQ, zero_mul, abs_zero]) (by rw [z2, abs_zero]) (by positivity)
  rw [nQ, z2, zero_mul, add_zero, sub_zero, mul_zero, zero_add] at d5
  generalize pFm b (-Q) q.2 p.2 = F at *
  have t : (4 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 299 := by norm_num
  have a := (abs_add_le (val R) (val F)).trans (add_le_add vR (d5.trans t))
  obtain ⟨g6, -, d6⟩ := op_add fR g5 (a.trans (by norm_num))
  have t' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 299 := by norm_num
  have a6 : |val (R + F)| ≤ 1 / 2 ^ 297 := by
    have := abs_sub_abs_le_abs_sub (val (R + F)) (val R + val F)
    norm_num at *; linarith only [this, d6, a, t']
  have a7 : |val (R + F) * val I| ≤ 1 / 2 ^ 152 := by
    rw [abs_mul]
    refine (mul_le_mul a6 hi' (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨g7, -, d7⟩ := op_mul g6 fi (a7.trans (by norm_num))
  refine ⟨fQ, g7, vQ, ?_⟩
  have := abs_sub_abs_le_abs_sub (val ((R + F) * I)) (val (R + F) * val I)
  have t'' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 152 := by norm_num
  norm_num at *; linarith only [this, d7, a7, t'']

/-- The square of a double in `[1, 2)`. -/
theorem sq_ok (b : Bool) {x : Binary64} (fx : Fin64 x) (x1 : 1 ≤ val x) (x2 : val x < 2) : Wp 1 (5 / 4) 2 (pSqD b x) (val x ^ 2) := by
  have a := abs_of_pos (lt_of_lt_of_le one_pos x1)
  have x3 : 1 ≤ val x * val x := by have := mul_le_mul x1 x1 zero_le_one (by linarith only [x1]); linarith only [this]
  have x4 : val x * val x ≤ 4 := by have := mul_le_mul x2.le x2.le (by linarith only [x1]) zero_le_two; linarith only [this]
  have a2 := abs_of_pos (lt_of_lt_of_le one_pos x3)
  have c : val x ≤ 2 ^ 64 := x2.le.trans (by norm_num)
  obtain ⟨f1, f2, e1, e2⟩ := mulE_near b fx fx (by rw [a]; exact c) (by rw [a]; exact c) (by rw [a2]; exact x4.trans (by norm_num))
  rw [a2] at e1 e2
  rw [sq]
  refine ⟨f1, f2, .inr (by rw [a2]; exact le_trans (by norm_num) x3), by rw [a2]; exact x4.trans (by norm_num), ?_, ?_⟩
  · show |val (mulE b x x (x * x))| ≤ _
    rw [a2]
    have := abs_sub_abs_le_abs_sub (val (mulE b x x (x * x))) (val x * val x - val (x * x))
    rw [abs_sub_comm (val x * val x)] at this
    norm_num at *; linarith only [this, e1, e2, x3]
  · show |val (x * x) + val (mulE b x x (x * x)) - _| ≤ _
    rw [a2, show val (x * x) + val (mulE b x x (x * x)) - val x * val x = val (mulE b x x (x * x)) - (val x * val x - val (x * x)) by ring]
    norm_num at *; linarith only [e2, x3]

/-- The significand of `k`. -/
def mant (k : Binary64) : Binary64 := ofW (bw k &&& 0x000fffffffffffff#64 ||| wUnit)

/-- The power of two of `k`. -/
def pow2 (k : Binary64) : Binary64 := ofW (bw k >>> 52 <<< 52)

/-- `k` as a double in `[1, 2)` and a power of two. -/
theorem split_ok {k : Binary64} (fk : Fin64 k) (hk : 1 / 2 ^ 537 ≤ val k) (k1 : val k < 1) : ∃ e : ℤ, -537 ≤ e ∧ e ≤ -1 ∧
    Fin64 (mant k) ∧ 1 ≤ val (mant k) ∧
    val (mant k) < 2 ∧ Fin64 (pow2 k) ∧ val (pow2 k) = 2 ^ e ∧
    val k = val (mant k) * 2 ^ e := by
  unfold mant pow2
  have k0 : 0 < val k := lt_of_lt_of_le (by positivity) hk
  have hlt := toNatBits_lt64 k
  obtain ⟨-, s2, -, s4⟩ := val_word_sign k fk
  have pos : ExecFloat.Binary.toNatBits k < 2 ^ 63 := by
    by_contra h; exact absurd (s2 (not_lt.1 h)) (not_le.2 k0)
  have hb := bw_toNat k
  have nz : ExecFloat.Binary.toNatBits k / 2 ^ 52 % 2048 ≠ 0 := fun h => by
    have v := val_of_word_sub k h
    rw [show ExecFloat.Binary.toNatBits k / 2 ^ 63 = 0 by omega] at v
    have f : ((ExecFloat.Binary.toNatBits k % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 52 := by exact_mod_cast (Nat.mod_lt _ (by norm_num)).le
    have : val k ≤ 2 ^ 52 * 2 ^ (-1074 : ℤ) := by
      rw [v, ite_eq_right (by norm_num), one_mul]; exact mul_le_mul_of_nonneg_right f (by positivity)
    refine absurd (hk.trans this) (not_le.2 ?_)
    norm_num
  have w := val_word fk (by omega)
  rw [ite_eq_left pos, one_mul, Nat.mod_eq_of_lt pos] at w
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits k)
  rw [← w] at b1 b2
  generalize hN : ExecFloat.Binary.toNatBits k = N at *
  have E1 : N / 2 ^ 52 ≤ 1022 := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ((b1.trans_lt k1).trans_eq (zpow_zero 2).symm); omega
  have E0 : 486 ≤ N / 2 ^ 52 := by
    have h : (2 : ℝ) ^ (-537 : ℤ) < 2 ^ (((N / 2 ^ 52 : ℕ) : ℤ) - 1022) := lt_of_le_of_lt (by refine le_trans (le_of_eq ?_) hk; norm_num) b2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h; omega
  have t1 : (bw k &&& 0x000fffffffffffff#64 ||| wUnit).toNat = 1023 * 2 ^ 52 + N % 2 ^ 52 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, hb, show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      show wUnit.toNat = 1023 <<< 52 by decide, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), Nat.shiftLeft_eq]
  have t2 : (bw k >>> 52 <<< 52).toNat = N / 2 ^ 52 * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hb, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have X := val_ofNatBits_normal false 1023 (N % 2 ^ 52) (by norm_num) (by norm_num) (Nat.mod_lt _ (by norm_num))
  simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at X
  have K := val_ofNatBits_normal false (N / 2 ^ 52) 0 (by omega) (by omega) (by norm_num)
  simp only [Bool.false_eq_true, ite_false, zero_add, add_zero, one_mul] at K
  have m0 : (0 : ℝ) ≤ ((N % 2 ^ 52 : ℕ) : ℝ) := Nat.cast_nonneg _
  have m1 : ((N % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by exact_mod_cast Nat.mod_lt N (by norm_num : 0 < 2 ^ 52)
  have vx : val (ofW (bw k &&& 0x000fffffffffffff#64 ||| wUnit)) = (2 ^ 52 + ((N % 2 ^ 52 : ℕ) : ℝ)) / 2 ^ 52 := by
    unfold ofW; rw [t1, X.2]; push_cast; norm_num; ring
  have vk : val (ofW (bw k >>> 52 <<< 52)) = 2 ^ (((N / 2 ^ 52 : ℕ) : ℤ) - 1023) := by
    unfold ofW; rw [t2, K.2, show (((N / 2 ^ 52 : ℕ) : ℤ) - 1023) = 52 + (((N / 2 ^ 52 : ℕ) : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]; norm_num
  refine ⟨((N / 2 ^ 52 : ℕ) : ℤ) - 1023, by omega, by omega, by unfold ofW; rw [t1]; exact X.1, ?_, ?_, by unfold ofW; rw [t2]; exact K.1, vk, ?_⟩
  · rw [vx, le_div_iff₀ (by positivity)]; linarith only [m0]
  · rw [vx, div_lt_iff₀ (by positivity)]; linarith only [m1]
  · rw [vx, w]
    unfold wordAbs
    rw [show (((N / 2 ^ 52 : ℕ) : ℤ) - 1023) = 52 + (((N / 2 ^ 52 : ℕ) : ℤ) - 1075) by ring, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
    rw [Nat.cast_add, show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ 52 by norm_num]; field_simp

end Mathri.Special.CompEllint3.F64
