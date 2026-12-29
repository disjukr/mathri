/-
The factor `γ = (Wₚ/a - A·h(μ))·P(μ)` of the last sum of `E` (`Mathri.Special.F64.EllSumE`) in a pair (`gE`, `gE_near`).
-/
module

public import Mathri.Special.F64.EllSumF
public import Mathri.Special.Real.EllGaussE
import Mathri.Special.F64.Plain
import Mathri.Special.F64.EllInit
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `γ`: `W/a` in a pair, less `t = A·h(μ)`, times `P(μ)`. -/
def gE (b : Bool) (W ia : Pair) (A mu p0 : Binary64) : Pair :=
  let g := W.1 * ia.1
  let t := A * (mu * pFm b mu (wtF b mu) (d64 0x3fe0000000000000))
  (g, mulE b W.1 ia.1 g + pFm b W.1 ia.2 (W.2 * ia.1) + pFm b (g - t) p0 (-t))

theorem ellH_wt (μ : ℝ) : ellH μ = μ * (μ * wtT μ + 1 / 2) := by unfold ellH wtT; ring

/-- The correction `t`. -/
theorem tE_near (b : Bool) {Ah m : Binary64} {A μ e : ℝ} (fA : Fin64 Ah) (hA : |val Ah - A| ≤ 3 / 2 ^ 53 * A) (A0 : 1 ≤ A) (A1 : A ≤ 64)
    (fm : Fin64 m) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 57 / 100000) (hm : |val m - μ| ≤ e) (e1 : e ≤ 12 / 1000 / 2 ^ 53) (Aμ : A * μ ≤ 23 / 10000) (Ae : A * e ≤ 47 / 1000 / 2 ^ 53) :
    Fin64 (Ah * (m * pFm b m (wtF b m) (d64 0x3fe0000000000000))) ∧
      |val (Ah * (m * pFm b m (wtF b m) (d64 0x3fe0000000000000))) - A * ellH μ| ≤ 35 / 1000 / 2 ^ 53 ∧ 0 ≤ ellH μ ∧ A * ellH μ ≤ 1151 / 1000000 := by
  obtain ⟨fh, vh⟩ := dq_half_ok
  have e0 : 0 ≤ e := (abs_nonneg _).trans hm
  have Ap : 0 < A := by linarith only [A0]
  obtain ⟨w1, w2⟩ := wt_near b fm μ0 (μ1.trans (by norm_num)) (hm.trans (e1.trans (by norm_num)))
  have wb : 0 ≤ wtT μ ∧ wtT μ ≤ 63 / 1000 := by
    have h2 := pow_le_pow_left₀ μ0 μ1 2
    have h3 := pow_le_pow_left₀ μ0 μ1 3
    unfold wtT; exact ⟨by positivity, by norm_num at h2 h3 ⊢; linarith only [h2, h3, μ1]⟩
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  obtain ⟨p1, p2⟩ := fmN b fm w1 fh hm w2 (Z := 1 / 2) (ez := 0) (by rw [vh, sub_self, abs_zero]) (A := 57 / 100000) (by rw [abs_of_nonneg μ0]; exact μ1)
    (B := 63 / 1000) (by rw [abs_of_nonneg wb.1]; exact wb.2) (M := 51 / 100) (by
      refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl e1) (by positivity)).trans (by norm_num)) (by norm_num) (by norm_num)
  have p2 : |val (pFm b m (wtF b m) (d64 0x3fe0000000000000)) - (μ * wtT μ + 1 / 2)| ≤ 21 / 10 / 2 ^ 53 := by
    refine p2.trans ?_
    have := mul_le_mul_of_nonneg_right e1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    linarith only [e1, this, t1, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100), (by norm_num : (12 : ℝ) / 1000 / 2 ^ 53 * (1 / 2 ^ 53) ≤ 1 / 2 ^ 100), (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 53 / 1000)]
  have q0 : 0 ≤ μ * wtT μ := mul_nonneg μ0 wb.1
  have q1 : μ * wtT μ ≤ 4 / 100000 := (mul_le_mul μ1 wb.2 wb.1 (by norm_num)).trans (by norm_num)
  have μu : 0 ≤ μ * (1 / 2 ^ 53) := by positivity
  obtain ⟨r1, r2⟩ := mulN fm p1 hm p2 (le_of_eq (abs_of_nonneg μ0)) (B := 50004 / 100000) (by rw [abs_of_nonneg (by linarith only [q0])]; linarith only [q1])
    (by refine (mul_le_mul_of_nonneg_right (add_le_add μ1 e1) (by positivity)).trans (le_trans (by norm_num) (by norm_num : (1 : ℝ) ≤ 2 ^ 1000)))
  rw [← ellH_wt] at r2
  have r2 : |val (m * pFm b m (wtF b m) (d64 0x3fe0000000000000)) - ellH μ| ≤ 501 / 1000 * e + 261 / 100 / 2 ^ 53 * μ + 1 / 2 ^ 1000 := by
    linarith only [r2, e0, μu, (by positivity : 0 ≤ e * (1 / 2 ^ 53)), (by linarith only [e0] : e * (1 / 2 ^ 53) ≤ 1 / 100000 * e), (by linarith only [μu] : μ * (1 / 2 ^ 53) * (1 / 2 ^ 53) ≤ 1 / 100000 * (μ * (1 / 2 ^ 53)))]
  have H0 : 0 ≤ ellH μ := by rw [ellH_wt]; exact mul_nonneg μ0 (by linarith only [q0])
  have H1 : ellH μ ≤ 50004 / 100000 * μ := by
    rw [ellH_wt]; have := mul_le_mul_of_nonneg_left (show μ * wtT μ + 1 / 2 ≤ 50004 / 100000 by linarith only [q1]) μ0; linarith only [this]
  have AH := mul_le_mul_of_nonneg_left H1 Ap.le
  have b1000 : (1024 : ℝ) ≤ 2 ^ 1000 := by norm_num
  obtain ⟨s1, s2⟩ := mulN fA r1 hA r2 (le_of_eq (abs_of_pos Ap)) (le_of_eq (abs_of_nonneg H0)) (by
    refine (mul_le_mul (show _ ≤ (65 : ℝ) by linarith only [A1]) (show _ ≤ (2 : ℝ) by linarith only [H1, μ1, e1, μu, t1, (by norm_num : (12 : ℝ) / 1000 / 2 ^ 53 ≤ 1), (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100)]) (by positivity) (by norm_num)).trans (by linarith only [b1000]))
  refine ⟨s1, s2.trans ?_, H0, by linarith only [AH, Aμ]⟩
  have a1 : 0 ≤ A * e := by positivity
  have a2 : A * μ * (1 / 2 ^ 53) ≤ 23 / 10000 * (1 / 2 ^ 53) := mul_le_mul_of_nonneg_right Aμ (by positivity)
  have a3 : 0 ≤ A * μ * (1 / 2 ^ 53) := by positivity
  have a4 := mul_le_mul_of_nonneg_right A1 (show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity)
  have a5 := mul_le_mul_of_nonneg_right AH (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
  have t2 : (1 : ℝ) / 2 ^ 1000 * 1000 ≤ 1 / 2 ^ 53 / 2 ^ 200 := by norm_num
  linarith only [a1, a2, a3, a4, a5, Ae, t2]

/-- **The factor.** -/
theorem gE_near (b : Bool) {W ia : Pair} {Ah m p : Binary64} {A μ e Wp a : ℝ} (hW : |val W.1 + val W.2 - Wp| ≤ 1 / 2 ^ 66 * a) (fW : Fin64 W.1 ∧ Fin64 W.2)
    (hW2 : |val W.2| ≤ 3 / 2 / 2 ^ 53 * a) (a0 : 1 / 32 ≤ a) (a1 : a ≤ 1) (W0 : 1 / 2 * a ≤ Wp) (W1 : Wp ≤ 102 / 100 * a)
    (fi : Fin64 ia.1) (fj : Fin64 ia.2) (hi : |val ia.1 - 1 / a| ≤ 5 / 2 / 2 ^ 53 * (1 / a)) (hj : |val ia.2| ≤ 3 / 2 ^ 53 * (1 / a))
    (hij : |val ia.1 + val ia.2 - 1 / a| ≤ 1 / 2 ^ 61 * (1 / a))
    (fA : Fin64 Ah) (hA : |val Ah - A| ≤ 3 / 2 ^ 53 * A) (A0 : 1 ≤ A) (A1 : A ≤ 64) (fm : Fin64 m) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 57 / 100000) (hm : |val m - μ| ≤ e)
    (e1 : e ≤ 12 / 1000 / 2 ^ 53) (Aμ : A * μ ≤ 23 / 10000) (Ae : A * e ≤ 47 / 1000 / 2 ^ 53) (fp : Fin64 p) (hp : |val p - (ellP μ - 1)| ≤ 8 / 1000 / 2 ^ 53) :
    Fin64 (gE b W ia Ah m p).1 ∧ Fin64 (gE b W ia Ah m p).2 ∧ |val (gE b W ia Ah m p).1 - Wp / a| ≤ 1 / 2 ^ 50 ∧ |val (gE b W ia Ah m p).2| ≤ 14 / 10000 ∧
      |val (gE b W ia Ah m p).1 + val (gE b W ia Ah m p).2 - ellG Wp a A μ| ≤ 57 / 1000 / 2 ^ 53 := by
  have ap : 0 < a := by linarith only [a0]
  have V0 : 0 < 1 / a := by positivity
  have aV : a * (1 / a) = 1 := by field_simp
  have V1 : 1 ≤ 1 / a := by rw [le_div_iff₀ ap]; linarith only [a1]
  have V2 : 1 / a ≤ 32 := by rw [div_le_iff₀ ap]; linarith only [a0]
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 := by norm_num
  have big : (1024 : ℝ) ≤ 2 ^ 1000 := by norm_num
  obtain ⟨c1, c2, H0, H1⟩ := tE_near b fA hA A0 A1 fm μ0 μ1 hm e1 Aμ Ae
  unfold gE
  dsimp only
  generalize Ah * (m * pFm b m (wtF b m) (d64 0x3fe0000000000000)) = tt at *
  obtain ⟨P1, P2'⟩ := ellP_le μ0 (μ1.trans (by norm_num))
  have P2 : ellP μ ≤ 1 + 144 / 1000000 := by
    have p : ∀ i : ℕ, μ ^ (i + 1) ≤ (57 / 100000) ^ i * μ := fun i => by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ μ0 μ1 i) μ0
    unfold ellP; linarith only [p 0, p 1, p 2, p 3, p 4, μ1, μ0]
  obtain ⟨ω, hω⟩ : ∃ ω, ω = Wp / a := ⟨_, rfl⟩
  have ω0 : 1 / 2 ≤ ω := by rw [hω, le_div_iff₀ ap]; exact W0
  have ω1 : ω ≤ 102 / 100 := by rw [hω, div_le_iff₀ ap]; exact W1
  have ωa : Wp = ω * a := by rw [hω, div_mul_cancel₀ _ ap.ne']
  -- the numbers over `a`
  have hWa := abs_le.1 hW
  have hW2a := abs_le.1 hW2
  have hia := abs_le.1 hi
  have hja := abs_le.1 hj
  have w1 : |val W.1| ≤ 1021 / 1000 * a := by rw [abs_le]; constructor <;> linarith only [hWa.1, hWa.2, hW2a.1, hW2a.2, W0, W1, ap]
  have i1 : |val ia.1| ≤ 1001 / 1000 * (1 / a) := by rw [abs_le]; constructor <;> linarith only [hia.1, hia.2, V0]
  have xy : ∀ {x y X Y : ℝ}, |x| ≤ X * a → |y| ≤ Y * (1 / a) → |x * y| ≤ X * Y := fun {x y X Y} h1 h2 => by
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans (le_of_eq ?_)
    linear_combination X * Y * aV
  have g1 := xy w1 i1
  obtain ⟨m1, m2, m3, m4⟩ := mulE_near b fW.1 fi (w1.trans (by linarith only [a1])) (i1.trans (by linarith only [V2]))
    (g1.trans (by norm_num))
  have g2 := xy hW2 i1
  obtain ⟨n1, -, n2⟩ := op_mul fW.2 fi (g2.trans (by linarith only [big]))
  have g3 := xy w1 hj
  have n3 : |val (W.2 * ia.1)| ≤ 1 / 2 ^ 47 := by
    have := abs_sub_abs_le_abs_sub (val (W.2 * ia.1)) (val W.2 * val ia.1); linarith only [this, n2, g2, t1]
  obtain ⟨o1, o2⟩ := pFm_big b fW.1 fj n1 (M := 1 / 2 ^ 47) (g3.trans (by norm_num)) n3 (by norm_num)
  -- the leading product
  have q1 := xy (X := 1 / 2 ^ 66) (Y := 1 + 1 / 2 ^ 61) hW (show |val ia.1 + val ia.2| ≤ (1 + 1 / 2 ^ 61) * (1 / a) by
    have := abs_le.1 hij; rw [abs_le]; constructor <;> linarith only [this.1, this.2, V0])
  have q2 := xy (X := 102 / 100) (Y := 1 / 2 ^ 61) (show |Wp| ≤ 102 / 100 * a by rw [abs_of_nonneg (by linarith only [W0, ap])]; exact W1) hij
  have q3 := xy hW2 hj
  have q0 : (val W.1 + val W.2) * (val ia.1 + val ia.2) = ω + (val W.1 + val W.2 - Wp) * (val ia.1 + val ia.2) + Wp * (val ia.1 + val ia.2 - 1 / a) := by
    rw [hω]; ring
  have q1 := abs_le.1 q1
  have q2 := abs_le.1 q2
  have q3 := abs_le.1 q3
  have g2a := abs_le.1 g2
  have g3a := abs_le.1 g3
  have m3a := abs_le.1 m3
  have m4a := abs_le.1 m4
  have n2a := abs_le.1 n2
  have o2a := abs_le.1 o2
  have G1 : |val (W.1 * ia.1) - ω| ≤ 1 / 2 ^ 50 := by
    rw [abs_le]; constructor <;> linarith only [q0, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, g2a.1, g2a.2, g3a.1, g3a.2, m3a.1, m3a.2, g1, t1]
  have G1a := abs_le.1 G1
  have E1 : |val (mulE b W.1 ia.1 (W.1 * ia.1))| ≤ 11 / 10 / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [m3a.1, m3a.2, m4a.1, m4a.2, g1, t1, t3, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100)]
  have O1 : |val (pFm b W.1 ia.2 (W.2 * ia.1))| ≤ 1 / 2 ^ 46 := by
    have n3a := abs_le.1 n3
    rw [abs_le]; constructor <;> linarith only [o2a.1, o2a.2, g3a.1, g3a.2, n3a.1, n3a.2, t1]
  have s1 := (abs_add_le _ _).trans (add_le_add E1 O1)
  obtain ⟨u1, -, u2⟩ := op_add m2 o1 (s1.trans (by norm_num))
  have u2 : |val (mulE b W.1 ia.1 (W.1 * ia.1) + pFm b W.1 ia.2 (W.2 * ia.1)) - (val (mulE b W.1 ia.1 (W.1 * ia.1)) + val (pFm b W.1 ia.2 (W.2 * ia.1)))| ≤ 1 / 2 ^ 98 := by
    linarith only [u2, s1, t1, (by norm_num : (1 : ℝ) / 2 ^ 53 * (11 / 10 / 2 ^ 53 + 1 / 2 ^ 46) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 98)]
  -- `(g - t)·p0 - t`
  have c2a := abs_le.1 c2
  have T0 : |A * ellH μ| ≤ 1151 / 1000000 := by rw [abs_of_nonneg (mul_nonneg (by linarith only [A0]) H0)]; exact H1
  obtain ⟨v1, v2⟩ := subN m1 c1 G1 c2 (A := 102 / 100) (by
    have := mul_nonneg (show 0 ≤ A by linarith only [A0]) H0
    rw [abs_le]; constructor <;> linarith only [this, H1, ω0, ω1]) (by linarith only [big, (by norm_num : (102 : ℝ) / 100 + 1 / 2 ^ 50 + 35 / 1000 / 2 ^ 53 ≤ 1024)])
  have v2 := v2.trans (show _ ≤ 1 / 2 ^ 49 by linarith only [t1, (by norm_num : (1 : ℝ) / 2 ^ 50 + 35 / 1000 / 2 ^ 53 + 1 / 2 ^ 53 * (102 / 100 + 1 / 2 ^ 50 + 35 / 1000 / 2 ^ 53) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 49)])
  have D0 : |ellP μ - 1| ≤ 144 / 1000000 := by rw [abs_of_nonneg (by linarith only [P1])]; linarith only [P2]
  have ωt : |ω - A * ellH μ| ≤ 102 / 100 := by
    have := mul_nonneg (show 0 ≤ A by linarith only [A0]) H0
    rw [abs_le]; constructor <;> linarith only [this, H1, ω0, ω1]
  obtain ⟨x1, x2⟩ := fmN b v1 fp (neg_fin c1) v2 hp (Z := -(A * ellH μ)) (ez := 35 / 1000 / 2 ^ 53) (by
    rw [val_neg c1, show -val tt - -(A * ellH μ) = -(val tt - A * ellH μ) by ring, abs_neg]; exact c2) ωt D0 (M := 1152 / 1000000) (by norm_num)
    (by rw [abs_neg]; exact (add_le_add T0 le_rfl).trans (by norm_num)) (by norm_num)
  have x2 := x2.trans (show _ ≤ 51 / 1000 / 2 ^ 53 by
    linarith only [t1, (by norm_num : (102 : ℝ) / 100 * (8 / 1000 / 2 ^ 53) + 144 / 1000000 * (1 / 2 ^ 49) + 1 / 2 ^ 49 * (8 / 1000 / 2 ^ 53) + 35 / 1000 / 2 ^ 53 + 4 / 2 ^ 53 * (1152 / 1000000) + 4 * (1 / 2 ^ 200) ≤ 51 / 1000 / 2 ^ 53)])
  have x2a := abs_le.1 x2
  have X0 : |(ω - A * ellH μ) * (ellP μ - 1) + -(A * ellH μ)| ≤ 13 / 10000 := by
    have h1 : |(ω - A * ellH μ) * (ellP μ - 1)| ≤ 102 / 100 * (144 / 1000000) := by rw [abs_mul]; exact mul_le_mul ωt D0 (abs_nonneg _) (by norm_num)
    have := (abs_add_le _ _).trans (add_le_add h1 (le_of_eq (abs_neg (A * ellH μ))))
    linarith only [this, T0]
  have X0a := abs_le.1 X0
  have s2 : |val (mulE b W.1 ia.1 (W.1 * ia.1) + pFm b W.1 ia.2 (W.2 * ia.1)) + val (pFm b (W.1 * ia.1 - tt) p (-tt))| ≤ 1301 / 1000000 := by
    have u2a := abs_le.1 u2
    have s1a := abs_le.1 s1
    rw [abs_le]; constructor <;> linarith only [u2a.1, u2a.2, s1a.1, s1a.2, x2a.1, x2a.2, X0a.1, X0a.2]
  obtain ⟨y1, -, y2⟩ := op_add u1 x1 (s2.trans (by linarith only [big]))
  have y2a := abs_le.1 y2
  have s2a := abs_le.1 s2
  have u2a := abs_le.1 u2
  refine ⟨m1, y1, by rw [← hω]; exact G1, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [y2a.1, y2a.2, s2, s2a.1, s2a.2, t1]
  · have : ellG Wp a A μ = ω + ((ω - A * ellH μ) * (ellP μ - 1) + -(A * ellH μ)) := by unfold ellG; rw [← hω]; ring
    rw [this, abs_le]
    constructor <;> linarith only [y2a.1, y2a.2, s2, u2a.1, u2a.2, x2a.1, x2a.2, o2a.1, o2a.2, n2a.1, n2a.2, g2, m4a.1, m4a.2, g1, q0, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, t1, t3]

end Mathri.Special.F64
