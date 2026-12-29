/-
The parts of the last sum of `F(k, φ)` (`sumF_low`, `sumF_term`), for `Mathri.Special.F64.EllSumF`.
-/
module

public import Mathri.Special.F64.EllSum
import Mathri.Special.F64.EllInit
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {a f U s C τ T δ K : ℝ}

/-- The size of `X`. -/
theorem ellX_le {μ S2 : ℝ} (m0 : 0 ≤ μ) (m1 : μ ≤ 146 / 100000) (q0 : 0 ≤ S2) (q1 : S2 ≤ 1) : 0 ≤ ellX μ S2 ∧ ellX μ S2 ≤ 252 / 1000 := by
  have q2 : S2 ^ 2 ≤ 1 := pow_le_one₀ q0 q1
  have q3 : S2 ^ 3 ≤ 1 := pow_le_one₀ q0 q1
  have q4 : S2 ^ 4 ≤ 1 := pow_le_one₀ q0 q1
  have p : ∀ i : ℕ, 1 ≤ i → μ ^ i ≤ μ := fun i hi => by
    have := pow_le_pow_of_le_one m0 (m1.trans (by norm_num)) hi; rwa [pow_one] at this
  have k1 : 9/64 + 3/32 * S2 ^ 1 ≤ 1 / 4 := by linarith only [q1]
  have k2 : 25/256 + 25/384 * S2 ^ 1 + 5/96 * S2 ^ 2 ≤ 1 / 4 := by linarith only [q1, q2]
  have k3 : 1225/16384 + 1225/24576 * S2 ^ 1 + 245/6144 * S2 ^ 2 + 35/1024 * S2 ^ 3 ≤ 1 / 4 := by linarith only [q1, q2, q3]
  have k4 : 3969/65536 + 1323/32768 * S2 ^ 1 + 1323/40960 * S2 ^ 2 + 567/20480 * S2 ^ 3 + 63/2560 * S2 ^ 4 ≤ 1 / 4 := by linarith only [q1, q2, q3, q4]
  constructor
  · unfold ellX; positivity
  · have a1 := mul_le_mul (p 1 le_rfl) k1 (by positivity) m0
    have a2 := mul_le_mul (p 2 (by norm_num)) k2 (by positivity) m0
    have a3 := mul_le_mul (p 3 (by norm_num)) k3 (by positivity) m0
    have a4 := mul_le_mul (p 4 (by norm_num)) k4 (by positivity) m0
    unfold ellX; rw [pow_zero]
    linarith only [a1, a2, a3, a4, m1]

theorem ellP_le {μ : ℝ} (m0 : 0 ≤ μ) (m1 : μ ≤ 146 / 100000) : 1 ≤ ellP μ ∧ ellP μ ≤ 1 + 367 / 1000000 := by
  have p : ∀ i : ℕ, μ ^ (i + 1) ≤ (146 / 100000) ^ i * μ := fun i => by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ m0 m1 i) m0
  constructor
  · unfold ellP; linarith only [pow_nonneg m0 1, pow_nonneg m0 2, pow_nonneg m0 3, pow_nonneg m0 4, pow_nonneg m0 5]
  · have := p 0; have := p 1; have := p 2; have := p 3; have := p 4
    unfold ellP; linarith only [p 0, p 1, p 2, p 3, p 4, m1, m0]

/-- The low part of the product: `l₁ = th·g + tl·(ia + g)`, `g = ia·(P(μ) - 1) + il`. -/
theorem sumF_low (b : Bool) {th ia : Pair} {w : SumV} {μ S R W V : ℝ} (hw : SumOK w μ S R W) (m0 : 0 ≤ μ) (m1 : μ ≤ 146 / 100000)
    (V1 : 1 ≤ V) (V2 : V ≤ 32) (fi : Fin64 ia.1) (fj : Fin64 ia.2)
    (hi : |val ia.1 - V| ≤ 5 / 2 / 2 ^ 53 * V) (hj : |val ia.2| ≤ 3 / 2 ^ 53 * V)
    (T0 : 1 / 2 ^ 470 ≤ T) (T1 : T ≤ 2 ^ 498) (fh : Fin64 th.1) (fl : Fin64 th.2) (hl : |val th.2| ≤ 1 / 2 ^ 44 * T)
    (H1 : |val th.1 - T| ≤ 1 / 2 ^ 43 * T) :
    let g := pFm b ia.1 w.p0 ia.2
    let t := th.2 * (ia.1 + g)
    let L1 := pFm b th.1 g t
    Fin64 L1 ∧ |val g - (V * (ellP μ - 1) + val ia.2)| ≤ 105 / 10000 / 2 ^ 53 * V ∧
      |val t - val th.2 * (val ia.1 + val g)| ≤ 1 / 2 ^ 88 * (T * V) ∧
      |val L1 - (val th.1 * val g + val t)| ≤ 4 / 2 ^ 53 * (3672 / 10000000 * (T * V)) + 4 / 2 ^ 1000 ∧ |val L1| ≤ 3673 / 10000000 * (T * V) := by
  intro g0 t' L0
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  have Vp : 0 < V := by linarith only [V1]
  have Q0 : 0 < T * V := by positivity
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
  have H1a := abs_le.1 H1
  have Hp : 0 < val th.1 := by linarith only [H1a.1, Tp]
  -- `gl`
  have D0 : |ellP μ - 1| ≤ 367 / 1000000 := by rw [abs_of_nonneg (by linarith only [P1])]; linarith only [P2]
  obtain ⟨g3, e3⟩ := fmN b fi hw.fp fj hi hw.p0 (Z := val ia.2) (ez := 0) (by rw [sub_self, abs_zero]) (le_of_eq (abs_of_pos Vp)) D0 (M := 368 / 1000000 * V)
    (by linarith only [Vp]) (by linarith only [hj, Vp]) (by linarith only [V2, (by norm_num : (64 : ℝ) ≤ 2 ^ 100)])
  set g := pFm b ia.1 w.p0 ia.2 with hg
  have e3 : |val g - (V * (ellP μ - 1) + val ia.2)| ≤ 105 / 10000 / 2 ^ 53 * V := by
    linarith only [e3, Vp, V1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100)]
  have e3a := abs_le.1 e3
  have Va : 0 ≤ V * (ellP μ - 1) := mul_nonneg Vp.le (by linarith only [P1])
  have Vb : V * (ellP μ - 1) ≤ 367 / 1000000 * V := by have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 P2) Vp.le; linarith only [this]
  have gb : |val g| ≤ 3671 / 10000000 * V := by
    rw [abs_le]; constructor <;> linarith only [e3a.1, e3a.2, Va, Vb, j.1, j.2, Vp]
  -- `l·(ia + gl)`
  have gba := abs_le.1 gb
  have sb : |val ia.1 + val g| ≤ 2 * V := by rw [abs_le]; constructor <;> linarith only [i.1, i.2, gba.1, gba.2, Vp]
  obtain ⟨g4, -, e4⟩ := op_add fi g3 (sb.trans (by linarith only [V2, b400, (by norm_num : (2 : ℝ) ^ 400 ≤ 2 ^ 1000)]))
  have e4 : |val (ia.1 + g) - (val ia.1 + val g)| ≤ 3 / 2 ^ 53 * V := by
    linarith only [e4, sb, V1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53)]
  obtain ⟨g5, e5⟩ := mulN fl g4 (X := val th.2) (ex := 0) (by rw [sub_self, abs_zero]) e4 hl sb (by linarith only [Q0, Q1, big, big', b400, (by norm_num : (0 : ℝ) < 2 ^ 503)])
  have e5 : |val (th.2 * (ia.1 + g)) - val th.2 * (val ia.1 + val g)| ≤ 1 / 2 ^ 88 * (T * V) := by linarith only [e5, Q0, tT, t1]
  -- the correction
  have a5 : |val th.2 * (val ia.1 + val g)| ≤ 1 / 2 ^ 43 * (T * V) := by
    rw [abs_mul]; exact (mul_le_mul hl sb (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have a6 : |val th.1 * val g| ≤ 3672 / 10000000 * (T * V) := by
    rw [abs_mul, abs_of_pos Hp]
    refine (mul_le_mul (show val th.1 ≤ (1 + 1 / 2 ^ 43) * T by linarith only [H1a.2]) gb (abs_nonneg _) (by positivity)).trans ?_
    linarith only [Q0]
  obtain ⟨g6, e6⟩ := pFm_big b fh g3 g5 (M := 3672 / 10000000 * (T * V)) a6 ((near_abs e5 a5).trans (by linarith only [Q0]))
    (by linarith only [Q0, Q1, big, b400, (by norm_num : (0 : ℝ) < 2 ^ 503)])
  set L1 := pFm b th.1 g (th.2 * (ia.1 + g)) with hL1
  refine ⟨g6, e3, e5, e6, ?_⟩
  have := abs_add_three (val L1 - (val th.1 * val g + val (th.2 * (ia.1 + g)))) (val th.1 * val g) (val (th.2 * (ia.1 + g)))
  rw [show val L1 - (val th.1 * val g + val (th.2 * (ia.1 + g))) + val th.1 * val g + val (th.2 * (ia.1 + g)) = val L1 by ring] at this
  linarith only [this, e6, a6, near_abs e5 a5, Q0, tT, t1]

/-- The term of `X`. -/
theorem sumF_term (b : Bool) {ia : Pair} {w : SumV} {μ S R W V : ℝ} (hw : SumOK w μ S R W) (m0 : 0 ≤ μ) (m1 : μ ≤ 146 / 100000) (S0 : 0 ≤ S) (S1 : S ≤ 1)
    (R0 : 0 ≤ R) (R1 : R ≤ 1) (WT : |W| ≤ T) (V1 : 1 ≤ V) (V2 : V ≤ 32) (fi : Fin64 ia.1)
    (hi : |val ia.1 - V| ≤ 5 / 2 / 2 ^ 53 * V) (T0 : 1 / 2 ^ 470 ≤ T) (T1 : T ≤ 2 ^ 498) :
    Fin64 (w.G * (ia.1 * xfF b w.mu (w.S * w.S))) ∧
      |val (w.G * (ia.1 * xfF b w.mu (w.S * w.S))) - W * R * μ * (V * ellX μ (S ^ 2))| ≤ 207 / 10000 / 2 ^ 53 * (T * V) ∧
      |W * R * μ * (V * ellX μ (S ^ 2))| ≤ 368 / 1000000 * (T * V) := by
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  have Vp : 0 < V := by linarith only [V1]
  have Q0 : 0 < T * V := by positivity
  have tT : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * (T * V) := by
    have := mul_le_mul T0 V1 (by norm_num) Tp.le
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 470 * 1))]
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  have Q1 : T * V ≤ 2 ^ 503 := (mul_le_mul T1 V2 Vp.le (by positivity)).trans (by norm_num)
  have big : (2 : ℝ) ^ 503 * 2 ^ 400 ≤ 2 ^ 980 := by norm_num
  have big' : (2 : ℝ) ^ 980 * 1024 ≤ 2 ^ 1000 := by norm_num
  have b400 : (1024 : ℝ) ≤ 2 ^ 400 := by norm_num
  obtain ⟨X0, X1⟩ := ellX_le m0 m1 (sq_nonneg S) (pow_le_one₀ S0 S1)
  -- the term of `G`
  have hSS : |val (w.S * w.S) - S ^ 2| ≤ 1 / 2 ^ 48 ∧ Fin64 (w.S * w.S) := by
    obtain ⟨f, e⟩ := mulN hw.fS hw.fS hw.S2 hw.S2 (A := 1) (B := 1) (by rw [abs_of_nonneg S0]; exact S1) (by rw [abs_of_nonneg S0]; exact S1)
      (le_trans (by norm_num) (le_trans (by norm_num : (1024 : ℝ) ≤ 2 ^ 400) (by norm_num)))
    exact ⟨by rw [sq]; exact e.trans (by norm_num), f⟩
  obtain ⟨g9, e9⟩ := xf_near b hw.fm hSS.2 m0 (m1.trans (by norm_num)) (hw.mu.trans (by norm_num)) (sq_nonneg S) ((pow_le_one₀ S0 S1).trans (by norm_num)) hSS.1
  obtain ⟨g10, e10⟩ := mulN fi g9 hi e9 (le_of_eq (abs_of_pos Vp)) (B := 252 / 1000) (by rw [abs_of_nonneg X0]; exact X1)
    (by linarith only [V2, Vp, (by norm_num : (1024 : ℝ) ≤ 2 ^ 1000)])
  have e10 : |val (ia.1 * xfF b w.mu (w.S * w.S)) - V * ellX μ (S ^ 2)| ≤ 4 / 2 ^ 53 * V := by
    linarith only [e10, V1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100)]
  have VX : |V * ellX μ (S ^ 2)| ≤ 252 / 1000 * V := by
    rw [abs_of_nonneg (mul_nonneg Vp.le X0)]; have := mul_le_mul_of_nonneg_left X1 Vp.le; linarith only [this]
  have Gt : |W * R * μ| ≤ 146 / 100000 * T := by
    rw [abs_mul, abs_mul, abs_of_nonneg R0, abs_of_nonneg m0]
    have h1 := mul_le_mul WT R1 R0 Tp.le
    have := mul_le_mul h1 m1 m0 (by linarith only [Tp]); linarith only [this]
  have t9 : (9 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * T := by linarith only [T0, (by norm_num : (9 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 470))]
  have Ge : |val w.G - W * R * μ| ≤ 571 / 10000 / 2 ^ 53 * T := hw.G.trans (by linarith only [WT, t9, Tp])
  obtain ⟨g11, e11⟩ := mulN hw.fG g10 Ge e10 Gt VX (by linarith only [Q0, Q1, big, big', b400, (by norm_num : (0 : ℝ) < 2 ^ 503)])
  have e11 : |val (w.G * (ia.1 * xfF b w.mu (w.S * w.S))) - W * R * μ * (V * ellX μ (S ^ 2))| ≤ 207 / 10000 / 2 ^ 53 * (T * V) := by
    linarith only [e11, Q0, tT, t1]
  have GX : |W * R * μ * (V * ellX μ (S ^ 2))| ≤ 368 / 1000000 * (T * V) := by
    rw [abs_mul]; exact (mul_le_mul Gt VX (abs_nonneg _) (by positivity)).trans (by linarith only [Q0])
  exact ⟨g11, e11, GX⟩

end Mathri.Special.F64
