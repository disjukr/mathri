/-
The last sum of `F(k, φ)`: `(θ·P(μ) - τ·S·(C/U)·μ·X(μ, S²))/a`, `μ = (f/a)²`, `S = as/U`, with `θ` and `a` in pairs
(`sumF`). Before the last rounding it is within `0.04·2^-53` relatively, besides the error of `θ` (`sumF_near`).
-/
module

public import Mathri.Special.F64.EllSum
public import Mathri.Special.F64.EllSumX
import Mathri.Special.F64.EllInit
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The two parts of the last sum. -/
def sumF (b : Bool) (th ia : Pair) (w : SumV) : Binary64 × Binary64 :=
  let p := th.1 * ia.1
  let gl := pFm b ia.1 w.p0 ia.2
  (p, mulE b th.1 ia.1 p + pFm b th.1 gl (th.2 * (ia.1 + gl)) - w.G * (ia.1 * xfF b w.mu (w.S * w.S)))

variable {a f U s C τ T δ K : ℝ}

/-- **The last sum.** -/
theorem sumF_near (b : Bool) {th ia : Pair} {w : SumV} {μ S R W V : ℝ} (hw : SumOK w μ S R W) (m0 : 0 ≤ μ) (m1 : μ ≤ 146 / 100000) (S0 : 0 ≤ S) (S1 : S ≤ 1)
    (R0 : 0 ≤ R) (R1 : R ≤ 1) (WT : |W| ≤ T) (V1 : 1 ≤ V) (V2 : V ≤ 32) (fi : Fin64 ia.1) (fj : Fin64 ia.2)
    (hi : |val ia.1 - V| ≤ 5 / 2 / 2 ^ 53 * V) (hj : |val ia.2| ≤ 3 / 2 ^ 53 * V) (hij : |val ia.1 + val ia.2 - V| ≤ 1 / 2 ^ 61 * V)
    (T0 : 1 / 2 ^ 470 ≤ T) (T1 : T ≤ 2 ^ 498) (fh : Fin64 th.1) (fl : Fin64 th.2) (hl : |val th.2| ≤ 1 / 2 ^ 44 * T) (δ1 : δ ≤ 1 / 2 ^ 48)
    (hT : |val th.1 + val th.2 - T| ≤ δ * T) :
    Fin64 (sumF b th ia w).1 ∧ Fin64 (sumF b th ia w).2 ∧ |val (sumF b th ia w).2| ≤ 1 / 1000 * (T * V) ∧
      |val (sumF b th ia w).1 + val (sumF b th ia w).2 - (T * ellP μ - W * R * μ * ellX μ (S ^ 2)) * V| ≤ (1001 / 1000 * δ + 4 / 100 / 2 ^ 53) * (T * V) := by
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  have Vp : 0 < V := by linarith only [V1]
  have Q0 : 0 < T * V := by positivity
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hT) Tp
  have t0 : (0 : ℝ) < 1 / 2 ^ 900 := by positivity
  have tT : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * (T * V) := by
    have := mul_le_mul T0 V1 (by norm_num) Tp.le
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 470 * 1))]
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  have Q1 : T * V ≤ 2 ^ 503 := (mul_le_mul T1 V2 Vp.le (by positivity)).trans (by norm_num)
  have big : (2 : ℝ) ^ 503 * 2 ^ 400 ≤ 2 ^ 980 := by norm_num
  have big' : (2 : ℝ) ^ 980 * 1024 ≤ 2 ^ 1000 := by norm_num
  have b400 : (1024 : ℝ) ≤ 2 ^ 400 := by norm_num
  obtain ⟨P1, P2⟩ := ellP_le m0 m1
  have i := abs_le.1 hi
  have j := abs_le.1 hj
  have ij := abs_le.1 hij
  have hTa := abs_le.1 hT
  have hla := abs_le.1 hl
  have δT : δ * T ≤ 1 / 2 ^ 48 * T := mul_le_mul_of_nonneg_right δ1 Tp.le
  -- the product
  have H1 : |val th.1 - T| ≤ 1 / 2 ^ 43 * T := by rw [abs_le]; constructor <;> linarith only [hTa.1, hTa.2, hla.1, hla.2, δT]
  have H1a := abs_le.1 H1
  have Hp : 0 < val th.1 := by linarith only [H1a.1, Tp]
  obtain ⟨g1, g2, e1⟩ := mulE_exact b fh fi
    (le_trans (by norm_num : (2 : ℝ) ^ (-480 : ℤ) ≤ 1 / 2 ^ 470 / 2) (by rw [abs_of_pos Hp]; linarith only [H1a.1, T0]))
    (by rw [abs_of_pos Hp]; linarith only [H1a.2, T1, Tp, (by norm_num : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 498 * 4)])
    (le_trans (by norm_num : (2 : ℝ) ^ (-480 : ℤ) ≤ 1 / 4) (by rw [abs_of_pos (by linarith only [i.1, Vp])]; linarith only [i.1, V1, Vp]))
    (by rw [abs_of_pos (by linarith only [i.1, Vp])]; linarith only [i.2, V2, Vp, (by norm_num : (64 : ℝ) ≤ 2 ^ (400 : ℤ))])
  obtain ⟨g6, e3, e5, e6, L1b⟩ := sumF_low b hw m0 m1 V1 V2 fi fj hi hj T0 T1 fh fl hl H1
  set g := pFm b ia.1 w.p0 ia.2 with hg
  set L1 := pFm b th.1 g (th.2 * (ia.1 + g)) with hL1
  have e3a := abs_le.1 e3
  -- the sum of the two
  have ip : 0 < val ia.1 := by linarith only [i.1, Vp]
  have HI0 : 0 < val th.1 * val ia.1 := mul_pos Hp ip
  have HI : val th.1 * val ia.1 ≤ (1 + 1 / 2 ^ 40) * (T * V) :=
    (mul_le_mul (show val th.1 ≤ (1 + 1 / 2 ^ 43) * T by linarith only [H1a.2]) (show val ia.1 ≤ (1 + 1 / 2 ^ 47) * V by linarith only [i.2, Vp]) ip.le (by positivity)).trans
      (by linarith only [Q0])
  obtain ⟨-, -, e7⟩ := op_mul fh fi (by rw [abs_of_pos HI0]; linarith only [HI, Q0, Q1, big, big', b400, (by norm_num : (0 : ℝ) < 2 ^ 503)])
  rw [abs_of_pos HI0] at e7
  set E := mulE b th.1 ia.1 (th.1 * ia.1) with hE
  have Eb : |val E| ≤ 101 / 100 / 2 ^ 53 * (T * V) := by
    rw [e1, abs_sub_comm]; linarith only [e7, HI, Q0, tT, t1]
  have sE : |val E + val L1| ≤ 3674 / 10000000 * (T * V) := (abs_add_le _ _).trans (by linarith only [Eb, L1b, Q0])
  obtain ⟨g8, -, e8⟩ := op_add g2 g6 (sE.trans (by linarith only [Q0, Q1, big, big', b400, (by norm_num : (0 : ℝ) < 2 ^ 503)]))
  obtain ⟨g11, e11, GX⟩ := sumF_term b hw m0 m1 S0 S1 R0 R1 WT V1 V2 fi hi T0 T1
  have sEb : |val (E + L1)| ≤ 3675 / 10000000 * (T * V) := by
    have := abs_sub_abs_le_abs_sub (val (E + L1)) (val E + val L1); linarith only [this, e8, sE, Q0, tT, t1]
  have Gb := near_abs e11 GX
  have sL : |val (E + L1) - val (w.G * (ia.1 * xfF b w.mu (w.S * w.S)))| ≤ 736 / 1000000 * (T * V) := (abs_sub _ _).trans (by linarith only [sEb, Gb, Q0])
  obtain ⟨g12, -, e12⟩ := op_sub g8 g11 (sL.trans (by linarith only [Q0, Q1, big, big', b400, (by norm_num : (0 : ℝ) < 2 ^ 503)]))
  -- the reals
  have η : |val ia.1 + val g - V * ellP μ| ≤ 15 / 1000 / 2 ^ 53 * V := by
    rw [abs_le]; constructor <;> linarith only [e3a.1, e3a.2, ij.1, ij.2, Vp]
  have pr := prod_err hT η (le_of_eq (abs_of_pos Tp)) (B := (1 + 367 / 1000000) * V) (by
    rw [abs_of_nonneg (mul_nonneg Vp.le (by linarith only [P1]))]; have := mul_le_mul_of_nonneg_left P2 Vp.le; linarith only [this])
  have pr : |(val th.1 + val th.2) * (val ia.1 + val g) - T * (V * ellP μ)| ≤ (1001 / 1000 * δ + 15 / 1000 / 2 ^ 53) * (T * V) := by
    have := mul_nonneg δ0 Q0.le; linarith only [pr, this]
  refine ⟨g1, g12, ?_, ?_⟩
  · change |val (E + L1 - w.G * (ia.1 * xfF b w.mu (w.S * w.S)))| ≤ _
    have := abs_sub_abs_le_abs_sub (val (E + L1 - w.G * (ia.1 * xfF b w.mu (w.S * w.S)))) (val (E + L1) - val (w.G * (ia.1 * xfF b w.mu (w.S * w.S))))
    linarith only [this, e12, sL, Q0, tT, t1]
  · change |val (th.1 * ia.1) + val (E + L1 - w.G * (ia.1 * xfF b w.mu (w.S * w.S))) - _| ≤ _
    have q1 := abs_le.1 pr
    have q2 := abs_le.1 e12
    have q3 := abs_le.1 e8
    have q4 := abs_le.1 e6
    have q5 := abs_le.1 e5
    have q6 := abs_le.1 e11
    rw [abs_le]
    constructor <;> linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, e1, sL, sE, Q0, tT, t1]

end Mathri.Special.F64
