/-
The last sum of `E`, `Θ·γ + σ(T - S·R·μ·Z)`, with the factor `γ` from `Mathri.Special.F64.EllSumG`: `A·Y + (Wₚ/a - A)·X` in one number
(`zE`, `zE_near`) and the sum (`sumE`, `sumE_near`).
-/
module

public import Mathri.Special.F64.EllSumG
import Mathri.Special.F64.Plain
import Mathri.Special.F64.EllInit
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `A·Y + (g - A)·X`. -/
def zE (b : Bool) (A g mu S2 : Binary64) : Binary64 := pFm b A (xeF b mu S2) ((g - A) * xfF b mu S2)

theorem ellY_le {μ S2 : ℝ} (m0 : 0 ≤ μ) (m1 : μ ≤ 57 / 100000) (q0 : 0 ≤ S2) (q1 : S2 ≤ 1) : |ellY μ S2| ≤ 2502 / 10000 := by
  have q2 : S2 ^ 2 ≤ 1 := pow_le_one₀ q0 q1
  have q3 : S2 ^ 3 ≤ 1 := pow_le_one₀ q0 q1
  have q4 : S2 ^ 4 ≤ 1 := pow_le_one₀ q0 q1
  have p : ∀ i : ℕ, 1 ≤ i → μ ^ i ≤ μ := fun i hi => by
    have := pow_le_pow_of_le_one m0 (m1.trans (by norm_num)) hi; rwa [pow_one] at this
  have a1 := mul_le_mul (p 1 le_rfl) (show 3/64 + 1/32 * S2 ^ 1 ≤ 8 / 100 by linarith only [q1]) (by positivity) m0
  have a2 := mul_le_mul (p 2 (by norm_num)) (show 5/256 + 5/384 * S2 ^ 1 + 1/96 * S2 ^ 2 ≤ 8 / 100 by linarith only [q1, q2]) (by positivity) m0
  have a3 := mul_le_mul (p 3 (by norm_num)) (show 175/16384 + 175/24576 * S2 ^ 1 + 35/6144 * S2 ^ 2 + 5/1024 * S2 ^ 3 ≤ 8 / 100 by linarith only [q1, q2, q3]) (by positivity) m0
  have a4 := mul_le_mul (p 4 (by norm_num)) (show 441/65536 + 147/32768 * S2 ^ 1 + 147/40960 * S2 ^ 2 + 63/20480 * S2 ^ 3 + 7/2560 * S2 ^ 4 ≤ 8 / 100 by linarith only [q1, q2, q3, q4]) (by positivity) m0
  have c1 : 0 ≤ μ ^ 1 * (3/64 + 1/32 * S2 ^ 1) := by positivity
  have c2 : 0 ≤ μ ^ 2 * (5/256 + 5/384 * S2 ^ 1 + 1/96 * S2 ^ 2) := by positivity
  have c3 : 0 ≤ μ ^ 3 * (175/16384 + 175/24576 * S2 ^ 1 + 35/6144 * S2 ^ 2 + 5/1024 * S2 ^ 3) := by positivity
  have c4 : 0 ≤ μ ^ 4 * (441/65536 + 147/32768 * S2 ^ 1 + 147/40960 * S2 ^ 2 + 63/20480 * S2 ^ 3 + 7/2560 * S2 ^ 4) := by positivity
  unfold ellY
  rw [pow_zero, abs_le]
  constructor <;> linarith only [a1, a2, a3, a4, c1, c2, c3, c4, m1]

theorem ellX_le' {μ S2 : ℝ} (m0 : 0 ≤ μ) (m1 : μ ≤ 57 / 100000) (q0 : 0 ≤ S2) (q1 : S2 ≤ 1) : 0 ≤ ellX μ S2 ∧ ellX μ S2 ≤ 2506 / 10000 := by
  have q2 : S2 ^ 2 ≤ 1 := pow_le_one₀ q0 q1
  have q3 : S2 ^ 3 ≤ 1 := pow_le_one₀ q0 q1
  have q4 : S2 ^ 4 ≤ 1 := pow_le_one₀ q0 q1
  have p : ∀ i : ℕ, 1 ≤ i → μ ^ i ≤ μ := fun i hi => by
    have := pow_le_pow_of_le_one m0 (m1.trans (by norm_num)) hi; rwa [pow_one] at this
  constructor
  · unfold ellX; positivity
  · have a1 := mul_le_mul (p 1 le_rfl) (show 9/64 + 3/32 * S2 ^ 1 ≤ 1 / 4 by linarith only [q1]) (by positivity) m0
    have a2 := mul_le_mul (p 2 (by norm_num)) (show 25/256 + 25/384 * S2 ^ 1 + 5/96 * S2 ^ 2 ≤ 1 / 4 by linarith only [q1, q2]) (by positivity) m0
    have a3 := mul_le_mul (p 3 (by norm_num)) (show 1225/16384 + 1225/24576 * S2 ^ 1 + 245/6144 * S2 ^ 2 + 35/1024 * S2 ^ 3 ≤ 1 / 4 by linarith only [q1, q2, q3]) (by positivity) m0
    have a4 := mul_le_mul (p 4 (by norm_num)) (show 3969/65536 + 1323/32768 * S2 ^ 1 + 1323/40960 * S2 ^ 2 + 567/20480 * S2 ^ 3 + 63/2560 * S2 ^ 4 ≤ 1 / 4 by linarith only [q1, q2, q3, q4]) (by positivity) m0
    unfold ellX; rw [pow_zero]
    linarith only [a1, a2, a3, a4, m1]

theorem zE_near (b : Bool) {Ah g m q : Binary64} {A ω μ S2 : ℝ} (fA : Fin64 Ah) (hA : |val Ah - A| ≤ 3 / 2 ^ 53 * A) (A0 : 102 / 100 ≤ A) (A1 : A ≤ 64)
    (fg : Fin64 g) (hg : |val g - ω| ≤ 1 / 2 ^ 50) (ω0 : 1 / 2 ≤ ω) (ω1 : ω ≤ 102 / 100) (fm : Fin64 m) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 57 / 100000) (hm : |val m - μ| ≤ 1 / 2 ^ 53)
    (fq : Fin64 q) (q0 : 0 ≤ S2) (q1 : S2 ≤ 1) (hq : |val q - S2| ≤ 1 / 2 ^ 48) :
    Fin64 (zE b Ah g m q) ∧ |val (zE b Ah g m q) - (A * ellY μ S2 + (ω - A) * ellX μ S2)| ≤ 12 / 2 ^ 53 * A ∧ |A * ellY μ S2 + (ω - A) * ellX μ S2| ≤ 502 / 1000 * A := by
  have m8 : μ ≤ 1 / 8 := μ1.trans (by norm_num)
  obtain ⟨y1, y2⟩ := xe_near b fm fq μ0 m8 hm q0 (q1.trans (by norm_num)) hq
  obtain ⟨x1, x2⟩ := xf_near b fm fq μ0 m8 hm q0 (q1.trans (by norm_num)) hq
  have Y1 := ellY_le μ0 μ1 q0 q1
  obtain ⟨X0, X1⟩ := ellX_le' μ0 μ1 q0 q1
  have Ap : 0 < A := by linarith only [A0]
  have ωA : |ω - A| ≤ A := by rw [abs_le]; constructor <;> linarith only [ω0, ω1, A0]
  have b1000 : (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 / 2 ^ 100 := by norm_num
  obtain ⟨d1, d2⟩ := subN fg fA hg hA ωA (by linarith only [A1, b1000, (by norm_num : (64 : ℝ) + 1 / 2 ^ 50 + 3 / 2 ^ 53 * 64 ≤ 2 ^ 20)])
  have d2 : |val (g - Ah) - (ω - A)| ≤ 121 / 10 / 2 ^ 53 * A := by linarith only [d2, A0, t1]
  have XX : |ellX μ S2| ≤ 2506 / 10000 := by rw [abs_of_nonneg X0]; exact X1
  obtain ⟨e1, e2⟩ := mulN d1 x1 d2 x2 ωA XX (by linarith only [A1, Ap, b1000])
  have e2 : |val ((g - Ah) * xfF b m q) - (ω - A) * ellX μ S2| ≤ 63 / 10 / 2 ^ 53 * A := by linarith only [e2, A0, t1]
  have b2 : |(ω - A) * ellX μ S2| ≤ 2506 / 10000 * A := by
    rw [abs_mul]; exact (mul_le_mul ωA XX (abs_nonneg _) Ap.le).trans (le_of_eq (by ring))
  obtain ⟨h1, h2⟩ := fmN b fA y1 e1 hA y2 e2 (le_of_eq (abs_of_pos Ap)) Y1 (M := 251 / 1000 * A) (by linarith only [Ap]) (by linarith only [Ap, b2]) (by linarith only [A1, (by norm_num : (64 : ℝ) ≤ 2 ^ 100)])
  refine ⟨h1, h2.trans (by linarith only [A0, t1]), ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul A, abs_of_pos Ap]
  have := mul_le_mul_of_nonneg_left Y1 Ap.le
  linarith only [this, b2, Ap]

/-- The two parts of the last sum. -/
def sumE (b : Bool) (th ia W T : Pair) (A τ : Binary64) (v : SumV) : Pair :=
  let g := gE b W ia A v.mu v.p0
  let p := th.1 * g.1
  let l := mulE b th.1 g.1 p + pFm b th.1 g.2 (th.2 * (g.1 + g.2))
  let Q := t2s p (τ * T.1)
  (Q.1, Q.2 + (l + (τ * T.2 - v.G * zE b A g.1 v.mu (v.S * v.S))))

/-- The product `θ·γ`. -/
theorem prodE_near (b : Bool) {th g : Pair} {T ε ω γ : ℝ} (ω0 : 1 / 2 ≤ ω) (ω1 : ω ≤ 102 / 100) (fg : Fin64 g.1 ∧ Fin64 g.2) (g1 : |val g.1 - ω| ≤ 1 / 2 ^ 50)
    (g2 : |val g.2| ≤ 14 / 10000) (g3 : |val g.1 + val g.2 - γ| ≤ 57 / 1000 / 2 ^ 53)
    (T0 : 1 / 2 ^ 470 ≤ T) (T1 : T ≤ 2 ^ 498) (fh : Fin64 th.1) (fl : Fin64 th.2) (hl : |val th.2| ≤ 1 / 2 ^ 44 * T) (ε1 : ε ≤ 1 / 2 ^ 48 * T)
    (hT : |val th.1 + val th.2 - T| ≤ ε) :
    Fin64 (th.1 * g.1) ∧ Fin64 (mulE b th.1 g.1 (th.1 * g.1) + pFm b th.1 g.2 (th.2 * (g.1 + g.2))) ∧ |val (th.1 * g.1)| ≤ 11 / 10 * T ∧
      |val (mulE b th.1 g.1 (th.1 * g.1) + pFm b th.1 g.2 (th.2 * (g.1 + g.2)))| ≤ 141 / 100000 * T ∧
      |val (th.1 * g.1) + val (mulE b th.1 g.1 (th.1 * g.1) + pFm b th.1 g.2 (th.2 * (g.1 + g.2))) - T * γ| ≤ (|γ| + 1 / 2 ^ 40) * ε + 65 / 1000 / 2 ^ 53 * T := by
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hT
  have tT : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * T := by linarith only [T0, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 470))]
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  have big : (2 : ℝ) ^ 498 * 2 ^ 400 ≤ 2 ^ 980 := by norm_num
  have big' : (2 : ℝ) ^ 980 * 1024 ≤ 2 ^ 1000 := by norm_num
  have b400 : (65536 : ℝ) ≤ 2 ^ 400 := by norm_num
  have p498 : (0 : ℝ) < 2 ^ 498 := by norm_num
  have i := abs_le.1 g1
  have j := abs_le.1 g2
  have hTa := abs_le.1 hT
  have hla := abs_le.1 hl
  have H1 : |val th.1 - T| ≤ 1 / 2 ^ 43 * T := by rw [abs_le]; constructor <;> linarith only [hTa.1, hTa.2, hla.1, hla.2, ε1, Tp]
  have H1a := abs_le.1 H1
  have Hp : 0 < val th.1 := by linarith only [H1a.1, Tp]
  have gp : 0 < val g.1 := by linarith only [i.1, ω0]
  obtain ⟨m1, m2, e1⟩ := mulE_exact b fh fg.1
    (le_trans (by norm_num : (2 : ℝ) ^ (-480 : ℤ) ≤ 1 / 2 ^ 470 / 2) (by rw [abs_of_pos Hp]; linarith only [H1a.1, T0]))
    (by rw [abs_of_pos Hp]; linarith only [H1a.2, T1, Tp, (by norm_num : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 498 * 4)])
    (le_trans (by norm_num : (2 : ℝ) ^ (-480 : ℤ) ≤ 1 / 4) (by rw [abs_of_pos gp]; linarith only [i.1, ω0]))
    (by rw [abs_of_pos gp]; linarith only [i.2, ω1, (by norm_num : (64 : ℝ) ≤ 2 ^ (400 : ℤ))])
  have HI0 : 0 < val th.1 * val g.1 := mul_pos Hp gp
  have HI : val th.1 * val g.1 ≤ 103 / 100 * T :=
    (mul_le_mul (show val th.1 ≤ (1 + 1 / 2 ^ 43) * T by linarith only [H1a.2]) (show val g.1 ≤ 1021 / 1000 by linarith only [i.2, ω1]) gp.le (by positivity)).trans
      (by linarith only [Tp])
  obtain ⟨-, -, e7⟩ := op_mul fh fg.1 (by rw [abs_of_pos HI0]; linarith only [HI, Tp, T1, big, big', b400, p498])
  rw [abs_of_pos HI0] at e7
  have e7a := abs_le.1 e7
  -- `l·(g + gl)`
  have sb : |val g.1 + val g.2| ≤ 11 / 10 := by rw [abs_le]; constructor <;> linarith only [i.1, i.2, j.1, j.2, ω0, ω1]
  obtain ⟨g4, -, e4⟩ := op_add fg.1 fg.2 (sb.trans (by linarith only [b400, (by norm_num : (2 : ℝ) ^ 400 ≤ 2 ^ 1000)]))
  have e4 : |val (g.1 + g.2) - (val g.1 + val g.2)| ≤ 2 / 2 ^ 53 := by
    linarith only [e4, sb, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60)]
  obtain ⟨g5, e5⟩ := mulN fl g4 (X := val th.2) (ex := 0) (by rw [sub_self, abs_zero]) e4 hl sb (by linarith only [Tp, T1, big, big', b400, p498])
  have e5 : |val (th.2 * (g.1 + g.2)) - val th.2 * (val g.1 + val g.2)| ≤ 1 / 2 ^ 90 * T := by linarith only [e5, Tp, tT, t1]
  have a5 : |val th.2 * (val g.1 + val g.2)| ≤ 11 / 10 / 2 ^ 44 * T := by
    rw [abs_mul]; exact (mul_le_mul hl sb (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have a6 : |val th.1 * val g.2| ≤ 1401 / 1000000 * T := by
    rw [abs_mul, abs_of_pos Hp]
    refine (mul_le_mul (show val th.1 ≤ (1 + 1 / 2 ^ 43) * T by linarith only [H1a.2]) g2 (abs_nonneg _) (by positivity)).trans ?_
    linarith only [Tp]
  obtain ⟨g6, e6⟩ := pFm_big b fh fg.2 g5 (M := 1401 / 1000000 * T) a6 ((near_abs e5 a5).trans (by linarith only [Tp]))
    (by linarith only [Tp, T1, big, b400, p498])
  have Eb : |val (mulE b th.1 g.1 (th.1 * g.1))| ≤ 104 / 100 / 2 ^ 53 * T := by
    rw [e1, abs_sub_comm]; linarith only [e7, HI, Tp, tT, t1]
  have Eba := abs_le.1 Eb
  have e5a := abs_le.1 e5
  have a5a := abs_le.1 a5
  have a6a := abs_le.1 a6
  have e6a := abs_le.1 e6
  have sE : |val (mulE b th.1 g.1 (th.1 * g.1)) + val (pFm b th.1 g.2 (th.2 * (g.1 + g.2)))| ≤ 1402 / 1000000 * T := by
    rw [abs_le]; constructor <;> linarith only [Eba.1, Eba.2, e5a.1, e5a.2, a5a.1, a5a.2, a6a.1, a6a.2, e6a.1, e6a.2, Tp, tT, t1]
  obtain ⟨g8, -, e8⟩ := op_add m2 g6 (sE.trans (by linarith only [Tp, T1, big, big', b400, p498]))
  have e8a := abs_le.1 e8
  have sEa := abs_le.1 sE
  have pr := abs_le.1 (prod_err hT g3 (le_of_eq (abs_of_pos Tp)) le_rfl)
  have εu : ε * (57 / 1000 / 2 ^ 53) ≤ 1 / 2 ^ 50 * ε := by linarith only [ε0]
  refine ⟨m1, g8, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [e7a.1, e7a.2, HI, HI0, Tp, tT, t1]
  · rw [abs_le]; constructor <;> linarith only [e8a.1, e8a.2, sE, sEa.1, sEa.2, Tp, tT, t1]
  · rw [abs_le]
    constructor <;> linarith only [pr.1, pr.2, εu, e8a.1, e8a.2, e6a.1, e6a.2, e5a.1, e5a.2, e1, sE, Tp, ε0, tT, t1]

/-- **The sum.** `q` bounds `T`'s size. -/
theorem sumE_near (b : Bool) {th ia W Tt : Pair} {A' ht : Binary64} {v : SumV} {A μ e eG Wp a Θ ε S R Te eT q : ℝ}
    (hW : |val W.1 + val W.2 - Wp| ≤ 1 / 2 ^ 66 * a) (fW : Fin64 W.1 ∧ Fin64 W.2)
    (hW2 : |val W.2| ≤ 3 / 2 / 2 ^ 53 * a) (a0 : 1 / 32 ≤ a) (a1 : a ≤ 1) (W0 : 1 / 2 * a ≤ Wp) (W1 : Wp ≤ 102 / 100 * a)
    (fi : Fin64 ia.1) (fj : Fin64 ia.2) (hi : |val ia.1 - 1 / a| ≤ 5 / 2 / 2 ^ 53 * (1 / a)) (hj : |val ia.2| ≤ 3 / 2 ^ 53 * (1 / a))
    (hij : |val ia.1 + val ia.2 - 1 / a| ≤ 1 / 2 ^ 61 * (1 / a))
    (fA : Fin64 A') (hA : |val A' - A| ≤ 3 / 2 ^ 53 * A) (A0 : 102 / 100 ≤ A) (A1 : A ≤ 64) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 57 / 100000)
    (e1 : e ≤ 12 / 1000 / 2 ^ 53) (Aμ : A * μ ≤ 23 / 10000) (Ae : A * e ≤ 47 / 1000 / 2 ^ 53) (AG : A * eG ≤ 100 / 1000 / 2 ^ 53)
    (fm : Fin64 v.mu) (hm : |val v.mu - μ| ≤ e) (fp : Fin64 v.p0) (hp : |val v.p0 - (ellP μ - 1)| ≤ 8 / 1000 / 2 ^ 53)
    (fS : Fin64 v.S) (hS : |val v.S - S| ≤ 10 / 2 ^ 53) (S0 : 0 ≤ S) (S1 : S ≤ 1) (R0 : 0 ≤ R) (R1 : R ≤ 1)
    (fG : Fin64 v.G) (hG : |val v.G - val ht * S * R * μ| ≤ eG * |val ht * S| + 9 / 2 ^ 900)
    (T0 : 1 / 2 ^ 470 ≤ Θ) (T1 : Θ ≤ 2 ^ 498) (fh : Fin64 th.1) (fl : Fin64 th.2) (hl : |val th.2| ≤ 1 / 2 ^ 44 * Θ)
    (ε1 : ε ≤ 1 / 2 ^ 48 * Θ) (hT : |val th.1 + val th.2 - Θ| ≤ ε) (WT : |val ht * S| ≤ 1001 / 1000 * Θ)
    (fT : Fin64 (ht * Tt.1) ∧ Fin64 (ht * Tt.2)) (t1 : |val (ht * Tt.1) - val ht * val Tt.1| ≤ 1 / 2 ^ 900) (t2 : |val (ht * Tt.2) - val ht * val Tt.2| ≤ 1 / 2 ^ 900)
    (hTe : |val Tt.1 + val Tt.2 - Te| ≤ eT) (Tq : |Te| ≤ q) (Tl : |val Tt.2| ≤ 1 / 2 ^ 45 * q) (qΘ : |val ht| * q ≤ 4096 * Θ) (eq : eT ≤ 1 / 2 ^ 45 * q) :
    Fin64 (sumE b th ia W Tt A' ht v).1 ∧ Fin64 (sumE b th ia W Tt A' ht v).2 ∧
      |val (sumE b th ia W Tt A' ht v).1 + val (sumE b th ia W Tt A' ht v).2 -
          (Θ * ellG Wp a A μ + val ht * (Te - S * R * μ * ellZ Wp a A μ (S ^ 2)))| ≤
        (|ellG Wp a A μ| + 1 / 2 ^ 40) * ε + 72 / 1000 / 2 ^ 53 * Θ + 80 / 1000 / 2 ^ 53 * |val ht * S| + |val ht| * eT := by
  have ap : 0 < a := by linarith only [a0]
  have Tp : 0 < Θ := lt_of_lt_of_le (by positivity) T0
  have Ap : 0 < A := by linarith only [A0]
  have tT : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * Θ := by linarith only [T0, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 470))]
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  have big : (2 : ℝ) ^ 498 * 2 ^ 400 ≤ 2 ^ 900 := by norm_num
  have big' : (2 : ℝ) ^ 900 * 65536 ≤ 2 ^ 1000 := by norm_num
  have b400 : (65536 : ℝ) ≤ 2 ^ 400 := by norm_num
  have p498 : (0 : ℝ) < 2 ^ 498 := by norm_num
  have ω0 : 1 / 2 ≤ Wp / a := by rw [le_div_iff₀ ap]; exact W0
  have ω1 : Wp / a ≤ 102 / 100 := by rw [div_le_iff₀ ap]; exact W1
  obtain ⟨g1, g2, g3, g4, g5⟩ := gE_near b hW fW hW2 a0 a1 W0 W1 fi fj hi hj hij fA hA (by linarith only [A0]) A1 fm μ0 μ1 hm e1 Aμ Ae fp hp
  unfold sumE ellZ
  dsimp only
  generalize gE b W ia A' v.mu v.p0 = g at *
  obtain ⟨p1, p2, p3, p4, p5⟩ := prodE_near b ω0 ω1 ⟨g1, g2⟩ g3 g4 g5 T0 T1 fh fl hl ε1 hT
  have hSS : |val (v.S * v.S) - S ^ 2| ≤ 1 / 2 ^ 48 ∧ Fin64 (v.S * v.S) := by
    obtain ⟨f, e⟩ := mulN fS fS hS hS (A := 1) (B := 1) (by rw [abs_of_nonneg S0]; exact S1) (by rw [abs_of_nonneg S0]; exact S1)
      (le_trans (by norm_num) (le_trans (by norm_num : (1024 : ℝ) ≤ 2 ^ 400) (by norm_num)))
    exact ⟨by rw [sq]; exact e.trans (by norm_num), f⟩
  obtain ⟨z1, z2, z3⟩ := zE_near b fA hA A0 A1 g1 g3 ω0 ω1 fm μ0 μ1 (hm.trans (e1.trans (by norm_num))) hSS.2 (sq_nonneg S) (pow_le_one₀ S0 S1) hSS.1
  generalize zE b A' g.1 v.mu (v.S * v.S) = zz at *
  generalize A * ellY μ (S ^ 2) + (Wp / a - A) * ellX μ (S ^ 2) = Z at *
  generalize mulE b th.1 g.1 (th.1 * g.1) + pFm b th.1 g.2 (th.2 * (g.1 + g.2)) = l at *
  generalize th.1 * g.1 = p at *
  generalize ellG Wp a A μ = γ at *
  obtain ⟨w, hw⟩ : ∃ w, w = |val ht * S| := ⟨_, rfl⟩
  rw [← hw] at hG WT ⊢
  have w0 : 0 ≤ w := by rw [hw]; exact abs_nonneg _
  -- the term of `G`
  have eG0 : A * eG * w ≤ 100 / 1000 / 2 ^ 53 * w := mul_le_mul_of_nonneg_right AG w0
  have Aμw : A * μ * w ≤ 23 / 10000 * w := mul_le_mul_of_nonneg_right Aμ w0
  have Aμ0 : 0 ≤ A * μ * w := by positivity
  have Gt : |val ht * S * R * μ| ≤ μ * w := by
    rw [abs_mul, abs_mul, ← hw, abs_of_nonneg R0, abs_of_nonneg μ0]
    have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right w0 R1) μ0; linarith only [this]
  have A9 : A * (9 / 2 ^ 900) ≤ 576 / 2 ^ 900 := by have := mul_le_mul_of_nonneg_right A1 (show (0 : ℝ) ≤ 9 / 2 ^ 900 by positivity); linarith only [this]
  have p9 : (0 : ℝ) < 1 / 2 ^ 900 := by positivity
  have zb : |val zz| ≤ 503 / 1000 * A := by
    have := near_abs z2 z3; linarith only [this, Ap]
  -- `G·z` against `W R μ Z`, before rounding
  have k1 : |val v.G * val zz - val ht * S * R * μ * Z| ≤ 79 / 1000 / 2 ^ 53 * w + 1 / 2 ^ 890 := by
    rw [show val v.G * val zz - val ht * S * R * μ * Z = (val v.G - val ht * S * R * μ) * val zz + val ht * S * R * μ * (val zz - Z) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (val ht * S * R * μ)]
    have h1 := mul_le_mul hG zb (abs_nonneg _) ((abs_nonneg _).trans hG)
    have h2 := mul_le_mul Gt z2 (abs_nonneg _) ((abs_nonneg _).trans Gt)
    linarith only [h1, h2, eG0, Aμw, A9, w0, (by norm_num : (576 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 890)]
  have k2 : |val ht * S * R * μ * Z| ≤ 1155 / 1000000 * w := by
    rw [abs_mul]
    refine (mul_le_mul Gt z3 (abs_nonneg _) ((abs_nonneg _).trans Gt)).trans ?_
    linarith only [Aμw, w0]
  have t890 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 400 * Θ := by linarith only [T0, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 470))]
  have k3 : |val v.G * val zz| ≤ 116 / 100000 * w + 1 / 2 ^ 890 := by
    have := abs_sub_abs_le_abs_sub (val v.G * val zz) (val ht * S * R * μ * Z); linarith only [this, k1, k2, w0]
  obtain ⟨n1, -, n2⟩ := op_mul fG z1 (k3.trans (by linarith only [WT, t890, Tp, T1, big, big', b400, p498]))
  -- `τ·T`
  have h0 := abs_nonneg (val ht)
  have y2 : |val ht * val Tt.2| ≤ 1 / 2 ^ 33 * Θ := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left Tl h0; linarith only [this, qΘ]
  have y3 : |val ht * val Tt.1| ≤ 4160 * Θ := by
    have a := abs_le.1 hTe; have c := abs_le.1 Tq; have d := abs_le.1 Tl
    have q0 : 0 ≤ q := (abs_nonneg _).trans Tq
    have : |val Tt.1| ≤ 65 / 64 * q := by rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, d.1, d.2, eq, q0]
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left this h0; linarith only [this, qΘ]
  have y4 : |val (ht * Tt.2)| ≤ 1 / 2 ^ 32 * Θ := by
    have := abs_sub_abs_le_abs_sub (val (ht * Tt.2)) (val ht * val Tt.2); linarith only [this, t2, y2, tT, Tp]
  have y5 : |val (ht * Tt.1)| ≤ 4161 * Θ := by
    have := abs_sub_abs_le_abs_sub (val (ht * Tt.1)) (val ht * val Tt.1); linarith only [this, t1, y3, tT, Tp]
  have k4 : |val (v.G * zz)| ≤ 117 / 100000 * Θ := by
    have := abs_sub_abs_le_abs_sub (val (v.G * zz)) (val v.G * val zz); linarith only [this, n2, k3, WT, t890, tT, t0, Tp]
  have s1 := (abs_sub (val (ht * Tt.2)) (val (v.G * zz))).trans (add_le_add y4 k4)
  obtain ⟨o1, -, o2⟩ := op_sub fT.2 n1 (s1.trans (by linarith only [Tp, T1, big, big', b400, p498]))
  have o3 : |val (ht * Tt.2 - v.G * zz)| ≤ 118 / 100000 * Θ := by
    have := abs_sub_abs_le_abs_sub (val (ht * Tt.2 - v.G * zz)) (val (ht * Tt.2) - val (v.G * zz)); linarith only [this, o2, s1, tT, t0, Tp]
  have s2 := (abs_add_le (val l) (val (ht * Tt.2 - v.G * zz))).trans (add_le_add p4 o3)
  obtain ⟨u1, -, u2⟩ := op_add p2 o1 (s2.trans (by linarith only [Tp, T1, big, big', b400, p498]))
  have u3 : |val (l + (ht * Tt.2 - v.G * zz))| ≤ 260 / 100000 * Θ := by
    have := abs_sub_abs_le_abs_sub (val (l + (ht * Tt.2 - v.G * zz))) (val l + val (ht * Tt.2 - v.G * zz)); linarith only [this, u2, s2, tT, t0, Tp]
  -- the TwoSum
  obtain ⟨q1, q2, q3, q4⟩ := t2s_spec p1 fT.1 (p3.trans (by linarith only [Tp, T1, big, b400, p498])) (y5.trans (by linarith only [Tp, T1, big, b400, p498]))
  have r1 := rerr (val p + val (ht * Tt.1))
  rw [← q3] at r1
  have s3 := (abs_add_le _ _).trans (add_le_add p3 y5)
  have q5 : |val (t2s p (ht * Tt.1)).2| ≤ 4170 / 2 ^ 53 * Θ := by
    have r1 := abs_le.1 r1
    rw [abs_le]; constructor <;> linarith only [r1.1, r1.2, q4, s3, tT, t0, Tp]
  have s4 := (abs_add_le (val (t2s p (ht * Tt.1)).2) (val (l + (ht * Tt.2 - v.G * zz)))).trans (add_le_add q5 u3)
  obtain ⟨x1, -, x2⟩ := op_add q2 u1 (s4.trans (by linarith only [Tp, T1, big, big', b400, p498]))
  refine ⟨q1, x1, ?_⟩
  have h5 : |val ht * (val Tt.1 + val Tt.2) - val ht * Te| ≤ |val ht| * eT := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hTe h0
  have p5 := abs_le.1 p5; have x2 := abs_le.1 x2; have u2 := abs_le.1 u2; have o2 := abs_le.1 o2; have n2 := abs_le.1 n2
  have k1 := abs_le.1 k1; have h5 := abs_le.1 h5; have t1 := abs_le.1 t1; have t2 := abs_le.1 t2
  rw [abs_le]
  constructor <;> linarith only [p5.1, p5.2, x2.1, x2.2, u2.1, u2.2, o2.1, o2.2, n2.1, n2.2, k1.1, k1.2, h5.1, h5.2, t1.1, t1.2, t2.1, t2.2, q4, s4, s2, s1, k3, w0, WT, tT, t0, t890, Tp]

end Mathri.Special.F64
