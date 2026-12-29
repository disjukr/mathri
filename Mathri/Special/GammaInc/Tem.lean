/-
**Temme's path** for `a ≥ 1`, whatever the cell: from the pairs of `W = a·φ(x/a)`, of `-U = S(1/a, x/a)/√(2π)` and of `1/√a` to `P` for `x ≤ a` and
to `Q` for `x ≥ a` (`temPQ`), and by `1 - ·` to the other function, all within 8 ulp (`temPQ_left`, `temPQ_right`).
-/
module

public import Mathri.Special.GammaInc.TailE
public import Mathri.Special.GammaInc.TemSum
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Real Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

def temPQ (b : Bool) (K : Ker64) (sg E El Sh Sl gh gl : Binary64) : Binary64 :=
  let z := rAll b E El
  let r := temSum b sg z.1 z.2 Sh Sl gh gl
  tailE b K E El r.1 r.2

/-- `1 - r`. -/
def comp (r : Binary64) : Binary64 := d64 4607182418800017408 - r

/-- The complement of a value within `e·2^-53`. -/
theorem comp_near {r : Binary64} {Y e : ℝ} (fr : Fin64 r) (Y0 : 0 ≤ Y) (h : |val r - Y| ≤ e / 2 ^ 53) (c : Y ≤ 1 / 2 ∧ e ≤ 6 ∨ 1 / 2 ≤ Y ∧ Y ≤ 3 / 4 ∧ e ≤ 34 / 10) :
    Close64 (comp r) (1 - Y) 3 := by
  obtain ⟨f1, v1⟩ : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
    have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); exact_mod_cast this
  have h1 := abs_le.1 h
  have e6 : e / 2 ^ 53 ≤ 6 / 2 ^ 53 := div_le_div_of_nonneg_right (by rcases c with c | c <;> linarith only [c.2, c]) (by positivity)
  have n6 : (6 : ℝ) / 2 ^ 53 ≤ 1 / 100 := by norm_num
  have Y1 : Y ≤ 3 / 4 := by rcases c with c | c <;> linarith only [c.1, c.2]
  have z0 : |1 - val r| ≤ 101 / 100 := abs_le.2 ⟨by linarith only [h1.2, e6, n6, Y1], by linarith only [h1.1, e6, n6, Y0]⟩
  obtain ⟨f, -, k⟩ := op_sub f1 fr (by rw [v1]; exact z0.trans (by norm_num))
  rw [v1] at k
  refine Or.inl ⟨f, ?_⟩
  unfold comp
  have t := abs_sub (val (d64 4607182418800017408 - r) - (1 - val r)) (val r - Y)
  rw [show val (d64 4607182418800017408 - r) - (1 - val r) - (val r - Y) = val (d64 4607182418800017408 - r) - (1 - Y) by ring] at t
  rcases c with ⟨c1, c2⟩ | ⟨c0, c1, c2⟩
  · have u := ulp_ge_pow (v := 1 - Y) (E := -1) (by rw [abs_of_pos (by linarith only [c1])]; norm_num; linarith only [c1])
    have n : e / 2 ^ 53 ≤ 6 / 2 ^ 53 := e6
    have m : (6 : ℝ) / 2 ^ 53 + (1 / 2 ^ 53 * (101 / 100) + 1 / 2 ^ 1000) ≤ 8 * (1 / 2 ^ 53) := by norm_num
    rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at u
    rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
    linarith only [t, k, h, z0, n, m, u]
  · have u := ulp_ge_pow (v := 1 - Y) (E := -2) (by rw [abs_of_pos (by linarith only [c1])]; norm_num; linarith only [c1])
    have n : e / 2 ^ 53 ≤ 34 / 10 / 2 ^ 53 := div_le_div_of_nonneg_right c2 (by positivity)
    have m : (34 : ℝ) / 10 / 2 ^ 53 + (1 / 2 ^ 53 * (52 / 100) + 1 / 2 ^ 1000) ≤ 8 * (1 / 2 ^ 54) := by norm_num
    rw [show (2 : ℝ) ^ ((-2 : ℤ) - 52) = 1 / 2 ^ 54 by norm_num] at u
    rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
    have z1 : |1 - val r| ≤ 52 / 100 := abs_le.2 ⟨by linarith only [h1.2, e6, n6, Y1], by linarith only [h1.1, e6, n6, c0]⟩
    linarith only [t, k, h, z1, n, m, u]

/-- The last step, for a factor `G` with `G·e^(-W)` within `τ·2^-53` of the value. -/
theorem finishW (b : Bool) {K : Ker64} (hK : ChKerGood K) {E El p q : Binary64} {W G Y C τ : ℝ} (H : ENear E El W) (W0 : 0 ≤ W) (hE : val E ≤ 745)
    (G0 : 1 / 2 ^ 479 ≤ G) (G1 : G ≤ 3 / 2) (fp : Fin64 p) (fq : Fin64 q) (hq : |val q| ≤ 1 / 2 ^ 40 * G) (e : |val p + val q - G| ≤ C / 2 ^ 53 * G)
    (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1 / 8) (hY : |G * Real.exp (-W) - Y| ≤ τ / 2 ^ 53 * Y) (hC : C + W * (33 / 16384) + 1 / 2 + τ + 1 / 1000 ≤ 6999 / 1000) :
    Close64 (tailE b K E El p q) Y 3 ∧
      (1 / 2 ^ 900 ≤ Y → |val (tailE b K E El p q) - Y| ≤ (C + W * (33 / 16384) + τ + 1511 / 1000) / 2 ^ 53 * Y) := by
  have X := Real.exp_pos (-W)
  have XX : Real.exp (-W) * Real.exp W = 1 := by rw [← Real.exp_add]; simp
  have Gp : 0 < G := lt_of_lt_of_le (by positivity) G0
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = Y * Real.exp W := ⟨_, rfl⟩
  have YΦ : Y = Φ * Real.exp (-W) := by rw [hΦ, mul_assoc, mul_comm (Real.exp W), XX, mul_one]
  have d : |G - Φ| ≤ τ / 2 ^ 53 * Φ := by
    have h : |G - Φ| * Real.exp (-W) ≤ τ / 2 ^ 53 * Φ * Real.exp (-W) := by
      rw [← abs_of_pos X, ← abs_mul, abs_of_pos X, sub_mul, ← YΦ, mul_assoc, ← YΦ]; exact hY
    exact le_of_mul_le_mul_right h X
  have d1 := abs_le.1 d
  have Φ0 : 0 < Φ := by
    by_contra h
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + τ / 2 ^ 53) (by linarith only [h] : 0 ≤ -Φ); linarith only [this, d1.2, Gp]
  have T1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right τ1 (by positivity : (0 : ℝ) ≤ 2 ^ 53)) Φ0.le
  have n56 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 8 / 2 ^ 53 ≤ 1 / 2 ^ 56) Φ0.le
  have Φ1 : G ≤ (1 + 1 / 2 ^ 56) * Φ := by linarith only [d1.2, T1, n56]
  have Φ2 : (1 - 1 / 2 ^ 56) * Φ ≤ G := by linarith only [d1.1, T1, n56]
  have C0 : 0 ≤ C := by
    by_contra h
    have k0 : 0 < G / 2 ^ 53 := by positivity
    have := mul_pos_of_neg_of_neg (not_le.1 h) (by linarith only [k0] : -(G / 2 ^ 53) < 0)
    have k := (abs_nonneg _).trans e
    linarith only [this, k]
  have C1 : C ≤ 7 := by linarith only [hC, W0, τ0]
  rw [YΦ]
  have e' : |val p + val q - Φ| ≤ (C + τ + 1 / 1000) / 2 ^ 53 * Φ := by
    have t := abs_add_le (val p + val q - G) (G - Φ)
    rw [show val p + val q - G + (G - Φ) = val p + val q - Φ by ring] at t
    have k := mul_le_mul_of_nonneg_left Φ1 (by positivity : 0 ≤ C / 2 ^ 53)
    have k2 := mul_le_mul_of_nonneg_right C1 (by positivity : 0 ≤ 1 / 2 ^ 109 * Φ)
    have n := mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) * (1 / 2 ^ 109) ≤ 1 / 1000 / 2 ^ 53) Φ0.le
    linarith only [t, e, d, k, k2, n]
  obtain ⟨r1, r2⟩ := tailE_near b hK H W0 hE fp fq (Φ := Φ) (C := C + τ + 1 / 1000) (by
      have n := le_trans (by norm_num : (1 : ℝ) / 2 ^ 480 * (1 + 1 / 2 ^ 56) ≤ 1 / 2 ^ 479) (G0.trans Φ1)
      rw [mul_comm (1 + _ : ℝ) Φ] at n
      exact le_of_mul_le_mul_right n (by positivity)) (by
      have k : 1 / 2 ^ 56 * Φ ≤ 1 / 8 * Φ := mul_le_mul_of_nonneg_right (by norm_num) Φ0.le
      linarith only [Φ2, G1, k]) (by
      have k := mul_le_mul_of_nonneg_left Φ1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 40)
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 40 * (1 + 1 / 2 ^ 56) ≤ 1 / 2 ^ 39) Φ0.le
      linarith only [hq, k, n]) e' (by linarith only [hC])
  refine ⟨r1, fun h => (r2 h).trans (mul_le_mul_of_nonneg_right ?_ (mul_pos Φ0 X).le)⟩
  exact div_le_div_of_nonneg_right (by linarith only []) (by positivity)

/-- From `G ≈ Y·e^W` as a pair to `Y = P` or `Q`. -/
theorem finish (b : Bool) {K : Ker64} (hK : ChKerGood K) {E El p q : Binary64} {W G Y C : ℝ} (H : ENear E El W) (W0 : 0 ≤ W) (hE : val E ≤ 745)
    (G0 : 1 / 2 ^ 20 ≤ G) (G1 : G ≤ 1) (fp : Fin64 p) (fq : Fin64 q) (hq : |val q| ≤ 1 / 2 ^ 40 * G) (e : |val p + val q - G| ≤ C / 2 ^ 53 * G)
    (hY : |G * Real.exp (-W) - Y| ≤ 1 / 2 ^ 60 * Y) (hC : C + W * (33 / 16384) + 52 / 100 ≤ 6999 / 1000) :
    Close64 (tailE b K E El p q) Y 3 ∧
      (1 / 2 ^ 900 ≤ Y → |val (tailE b K E El p q) - Y| ≤ (C + W * (33 / 16384) + 152 / 100) / 2 ^ 53 * Y) := by
  have Y0 : 0 ≤ Y := by
    by_contra h
    have := (abs_nonneg _).trans hY
    linarith only [this, mul_pos_of_neg_of_neg (not_le.1 h) (by norm_num : -((1 : ℝ) / 2 ^ 60) < 0)]
  obtain ⟨r1, r2⟩ := finishW b hK (τ := 1 / 128) H W0 hE (le_trans (by norm_num) G0) (G1.trans (by norm_num)) fp fq hq e (by norm_num) (by norm_num)
    (hY.trans (le_of_eq (by ring))) (by linarith only [hC])
  exact ⟨r1, fun h => (r2 h).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only []) (by positivity)) Y0)⟩

/-- A close value, absolutely. -/
theorem abs_close {r : Binary64} {Y D e : ℝ} (Y0 : 0 < Y) (Y1 : Y ≤ 1) (h : Close64 r Y 3) (h2 : 1 / 2 ^ 900 ≤ Y → |val r - Y| ≤ D / 2 ^ 53 * Y)
    (he : D * Y ≤ e) (e0 : 1 / 100 ≤ e) : Fin64 r ∧ |val r - Y| ≤ e / 2 ^ 53 := by
  have a := abs_of_pos Y0
  have u := ulp_le_of_lt (E := 1) Y0.ne' (by norm_num) (by rw [a]; norm_num; linarith only [Y1])
  have f : Fin64 r ∧ |val r - Y| ≤ 8 * ulp Y := by
    rcases h with ⟨f, h⟩ | ⟨-, h⟩
    · exact ⟨f, h.trans (le_of_eq (by norm_num))⟩
    · exfalso
      rw [max64_def, a, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num] at h
      have n : (1 : ℝ) + 8 * 2 ^ ((1 : ℤ) - 53) ≤ 2 ^ 1024 - 2 ^ 971 := by norm_num
      linarith only [h, u, n, Y1]
  refine ⟨f.1, ?_⟩
  rcases le_or_gt (1 / 2 ^ 900) Y with k | k
  · refine (h2 k).trans ?_
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right he (by positivity)
  · have u2 : ulp Y ≤ 1 / 800 / 2 ^ 53 := (ulp_le_of_lt (E := -900) Y0.ne' (by norm_num) (by rw [a]; exact k.trans_eq (by norm_num))).trans (by norm_num)
    have := div_le_div_of_nonneg_right e0 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    linarith only [f.2, u2, this]

/-- What the errors may be for `Q`: `1/√a ≤ c·G`, `U ≤ M`, the row of `erfcx` within `K'·2^-53` and `S` within `η·2^-53`. -/
def Budget (a l U η : ℝ) : Prop := ∃ M K' c C : ℝ, U ≤ M ∧ M ≤ 18 / 100 ∧
  (K' = 106 / 100 ∨ K' = 93 / 100 ∧ 92 / 100 ≤ √(a * phi l) ∨ K' = 80 / 100 ∧ 4 ≤ √(a * phi l)) ∧ 1 ≤ c ∧ c ≤ 118 / 10 ∧ 1 / √a ≤ c * gQ a l ∧
  (K' + 1 / 100) * (1 + M * (c + 1 / 1000)) + (η + 1 / 10000) * (c + 1 / 1000) + 1 / 1000 ≤ C ∧ C + a * phi l * (33 / 16384) + 52 / 100 ≤ 6999 / 1000

/-- **`x ≥ a`.** -/
theorem temPQ_right (b : Bool) {K : Ker64} (hK : ChKerGood K) {sg E El Sh Sl gh gl : Binary64} {a l U η : ℝ} (fs : Fin64 sg) (hs : val sg = 1) (a1 : 1 ≤ a)
    (a2 : a ≤ 2 ^ 498) (l1 : 1 ≤ l) (_l4 : l ≤ 4) (H : ENear E El (a * phi l)) (hW : a * phi l = 0 ∨ 1 / 2 ^ 112 ≤ a * phi l) (hE : val E ≤ 745)
    (hS : PNear Sh Sl (-U) (η / 2 ^ 53)) (η0 : 0 ≤ η) (η1 : η ≤ 55 / 100) (U1 : 87 / 1000 ≤ U) (UM : U ≤ 1784 / 10000)
    (hB : Budget a l U η)
    (hg : PNear gh gl (1 / √a) (1 / 2 ^ 100 * (1 / √a)))
    (hT : |erfc √(a * phi l) / 2 - Real.exp (-(a * phi l)) * (U * (1 / √a)) - igammac a (a * l)| ≤ 1 / 2 ^ 60 * igammac a (a * l)) :
    Close64 (temPQ b K sg E El Sh Sl gh gl) (igammac a (a * l)) 3 ∧ Close64 (comp (temPQ b K sg E El Sh Sl gh gl)) (igamma a (a * l)) 3 := by
  have a0 : 0 < a := by linarith only [a1]
  have W0 : 0 ≤ a * phi l := mul_nonneg a0.le (phi_nonneg (by linarith only [l1]))
  have l0 : 0 < l := by linarith only [l1]
  have W1 : a * phi l ≤ 746 := by
    have := (abs_le.1 H.hi).1
    by_contra h
    have n := mul_le_mul_of_nonneg_left (not_le.1 h).le (by norm_num : (0 : ℝ) ≤ 1 - 101 / 100 * (1 / 2 ^ 53))
    have m : (745 : ℝ) < (1 - 101 / 100 * (1 / 2 ^ 53)) * 746 := by norm_num
    linarith only [this, n, m, hE]
  have g0 : 0 < 1 / √a := by have := Real.sqrt_pos.2 a0; positivity
  have g1 : 1 / 2 ^ 250 ≤ 1 / √a := one_div_le_one_div_of_le (Real.sqrt_pos.2 a0) (Real.sqrt_le_iff.2 ⟨by positivity, a2.trans (by norm_num)⟩)
  have g2 : 1 / √a ≤ 1 := by rw [div_le_one (Real.sqrt_pos.2 a0)]; exact Real.one_le_sqrt.2 a1
  obtain ⟨z1, z2, z3, z4, z5⟩ := rAll_near b H hW (W1.trans (by norm_num))
  have s0 := Real.sqrt_nonneg (a * phi l)
  have s2 := Real.sq_sqrt W0
  have s1 : √(a * phi l) ≤ 28 := Real.sqrt_le_iff.2 ⟨by norm_num, W1.trans (by norm_num)⟩
  have X := Real.exp_pos (-(a * phi l))
  have XX : Real.exp (-(a * phi l)) * Real.exp (a * phi l) = 1 := by rw [← Real.exp_add]; simp
  have ex : erfcx √(a * phi l) = Real.exp (a * phi l) * erfc √(a * phi l) := by unfold erfcx; rw [s2]
  have Q0 : 0 < igammac a (a * l) := igammac_pos a0 (mul_pos a0 l0).le
  have Q1 : igammac a (a * l) ≤ 1 := by unfold igammac; linarith only [igamma_nonneg a0 (mul_pos a0 l0).le]
  have PQ : igamma a (a * l) = 1 - igammac a (a * l) := by unfold igammac; ring
  have gQe : gQ a l = Real.exp (a * phi l) * igammac a (a * l) := rfl
  obtain ⟨M, K', c, C, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hB
  rw [PQ]
  generalize igammac a (a * l) = Q at *
  generalize 1 / √a = g at *
  generalize hs' : √(a * phi l) = s at *
  generalize hWW : a * phi l = W at *
  have hG : (erfcx s / 2 - 1 * (U * g)) * Real.exp (-W) = erfc s / 2 - Real.exp (-W) * (U * g) := by
    rw [ex]; linear_combination erfc s / 2 * XX
  have key : ∀ {M K' c C : ℝ}, U ≤ M → M ≤ 18 / 100 → (K' = 106 / 100 ∨ K' = 93 / 100 ∧ 92 / 100 ≤ s ∨ K' = 80 / 100 ∧ 4 ≤ s) → 0 ≤ c → c ≤ 12 → g ≤ c * (erfcx s / 2 - U * g) →
      (K' + 1 / 100) * (1 + M * c) + (η + 1 / 10000) * c + 1 / 1000 ≤ C → C + W * (33 / 16384) + 52 / 100 ≤ 6999 / 1000 →
      (Q ≤ 49 / 100 ∨ Q ≤ 51 / 100 ∧ C + W * (33 / 16384) + 152 / 100 ≤ 66 / 10) →
      Close64 (temPQ b K sg E El Sh Sl gh gl) Q 3 ∧ Close64 (comp (temPQ b K sg E El Sh Sl gh gl)) (1 - Q) 3 := by
    intro M K' c C h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := temSum_near b (σ := 1) (C := C) fs hs s0 s1 z1 z2 z3 z4 z5 hS η0 (by linarith only [η1]) U1 h1 h2 hg g1 g2 h3 h4 h5 (by rw [one_mul]; exact h6) (.inr ⟨rfl, h7⟩)
    obtain ⟨r1, r2⟩ := finish b hK H W0 hE (le_trans (by norm_num) t1) t2 t3 t4 t5 t6 (by rw [hG]; exact hT) h8
    refine ⟨r1, ?_⟩
    change Close64 (comp (tailE b K E El _ _)) _ _
    rcases h9 with h9 | ⟨h9, h10⟩
    · obtain ⟨f, k⟩ := abs_close (e := 4) Q0 Q1 r1 r2 (by
        have := mul_le_mul (show C + W * (33 / 16384) + 152 / 100 ≤ 8 by linarith only [h8]) h9 Q0.le (by norm_num); linarith only [this]) (by norm_num)
      exact comp_near f Q0.le k (.inl ⟨by linarith only [h9], by norm_num⟩)
    · obtain ⟨f, k⟩ := abs_close (e := 34 / 10) Q0 Q1 r1 r2 (by
        have := mul_le_mul h10 h9 Q0.le (by norm_num); linarith only [this]) (by norm_num)
      refine comp_near f Q0.le k ?_
      rcases le_total Q (1 / 2) with h | h
      · exact .inl ⟨h, by norm_num⟩
      · exact .inr ⟨h, by linarith only [h9], le_rfl⟩
  have hT' := abs_le.1 hT
  have Gg : gQ a l ≤ erfcx s / 2 - U * g + 1 / 2 ^ 60 * gQ a l := by
    have Xp := Real.exp_pos W
    have := mul_le_mul_of_nonneg_left hT'.1 Xp.le
    rw [gQe, ex]
    have e : Real.exp W * (erfc s / 2 - Real.exp (-W) * (U * g) - Q) = Real.exp W * erfc s / 2 - U * g - Real.exp W * Q := by
      linear_combination (-(U * g)) * XX
    rw [e] at this; linarith only [this]
  have gQ0 : 0 < gQ a l := by rw [gQe]; exact mul_pos (Real.exp_pos W) Q0
  have up : ∀ c : ℝ, 1 ≤ c → c ≤ 20 → g ≤ c * gQ a l → g ≤ (c + 1 / 1000) * (erfcx s / 2 - U * g) := fun c c1 c2 h => by
    have a1 := mul_le_mul_of_nonneg_left (show (1 - 1 / 2 ^ 60) * gQ a l ≤ erfcx s / 2 - U * g by linarith only [Gg]) (by linarith only [c1] : 0 ≤ c + 1 / 1000)
    have a2 : c * gQ a l ≤ (c + 1 / 1000) * ((1 - 1 / 2 ^ 60) * gQ a l) := by
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ gQ0.le
      have : (20 + 1 / 1000 : ℝ) * (1 / 2 ^ 60) ≤ 1 / 1000 := by norm_num
      linarith only [this, c2, mul_le_mul_of_nonneg_right (show c + 1 / 1000 ≤ 20 + 1 / 1000 by linarith only [c2]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)]
    linarith only [a1, a2, h]
  rcases le_or_gt Q (49 / 100) with hQ | hQ
  · exact key b1 b2 b3 (by linarith only [b4]) (by linarith only [b5]) (up c b4 (by linarith only [b5]) b6) b7 b8 (.inl hQ)
  · have Ug : 0 < U * g := mul_pos (by linarith only [U1]) g0
    have E1 : erfcx s ≤ 1 := erfcx_le_one s0
    have k1 : Q ≤ Real.exp (-W) * (erfcx s / 2 - U * g) + 1 / 2 ^ 60 := by
      have : 1 / 2 ^ 60 * Q ≤ 1 / 2 ^ 60 * 1 := mul_le_mul_of_nonneg_left Q1 (by positivity)
      have h := hG; rw [one_mul] at h
      linarith only [this, h, hT'.1]
    have n : (1 : ℝ) / 2 ^ 60 ≤ 1 / 10000 := by norm_num
    have X1 : Real.exp (-W) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [W0])
    have G0 : 0 < erfcx s / 2 - U * g := by linarith only [Gg, n, mul_le_mul_of_nonneg_right n gQ0.le, gQ0]
    have G1 : 4899 / 10000 ≤ erfcx s / 2 - U * g := by
      have := mul_le_mul_of_nonneg_right X1 G0.le; linarith only [this, k1, n, hQ]
    have k2 : Q ≤ Real.exp (-W) * (1 / 2) + 1 / 2 ^ 60 := by
      have := mul_le_mul_of_nonneg_left (show erfcx s / 2 - U * g ≤ 1 / 2 by linarith only [E1, Ug]) X.le; linarith only [this, k1]
    have W2 : W ≤ 1 := by
      have a := Real.add_one_le_exp W
      have := mul_le_mul_of_nonneg_left a X.le
      rw [XX] at this
      by_contra h
      have c := mul_le_mul_of_nonneg_left (show 2 ≤ W + 1 by linarith only [h]) X.le
      linarith only [this, c, k2, n, hQ]
    exact key (M := 1784 / 10000) (K' := 106 / 100) (c := 205 / 100) (C := 265 / 100) UM (by norm_num) (.inl rfl) (by norm_num) (by norm_num) (by linarith only [G1, g2]) (by linarith only [η1])
      (by linarith only [W2]) (.inr ⟨by linarith only [k2, X1, n], by linarith only [W2]⟩)

/-- **`x ≤ a`.** -/
theorem temPQ_left (b : Bool) {K : Ker64} (hK : ChKerGood K) {sg E El Sh Sl gh gl : Binary64} {a l U η : ℝ} (fs : Fin64 sg) (hs : val sg = -1) (a1 : 1 ≤ a)
    (a2 : a ≤ 2 ^ 498) (l0 : 0 < l) (l1 : l ≤ 1) (H : ENear E El (a * phi l)) (hW : a * phi l = 0 ∨ 1 / 2 ^ 112 ≤ a * phi l) (hE : val E ≤ 745)
    (hS : PNear Sh Sl (-U) (η / 2 ^ 53)) (η0 : 0 ≤ η) (η1 : η ≤ 69 / 100) (U1 : 87 / 1000 ≤ U) (U2 : U ≤ 1784 / 10000)
    (hg : PNear gh gl (1 / √a) (1 / 2 ^ 100 * (1 / √a)))
    (hT : |erfc √(a * phi l) / 2 + Real.exp (-(a * phi l)) * (U * (1 / √a)) - igamma a (a * l)| ≤ 1 / 2 ^ 60 * igamma a (a * l)) :
    Close64 (temPQ b K sg E El Sh Sl gh gl) (igamma a (a * l)) 3 ∧ Close64 (comp (temPQ b K sg E El Sh Sl gh gl)) (igammac a (a * l)) 3 := by
  have a0 : 0 < a := by linarith only [a1]
  have W0 : 0 ≤ a * phi l := mul_nonneg a0.le (phi_nonneg l0)
  have W1 : a * phi l ≤ 746 := by
    have := (abs_le.1 H.hi).1
    by_contra h
    have n := mul_le_mul_of_nonneg_left (not_le.1 h).le (by norm_num : (0 : ℝ) ≤ 1 - 101 / 100 * (1 / 2 ^ 53))
    have m : (745 : ℝ) < (1 - 101 / 100 * (1 / 2 ^ 53)) * 746 := by norm_num
    linarith only [this, n, m, hE]
  have g0 : 0 < 1 / √a := by have := Real.sqrt_pos.2 a0; positivity
  have g1 : 1 / 2 ^ 250 ≤ 1 / √a := one_div_le_one_div_of_le (Real.sqrt_pos.2 a0) (Real.sqrt_le_iff.2 ⟨by positivity, a2.trans (by norm_num)⟩)
  have g2 : 1 / √a ≤ 1 := by rw [div_le_one (Real.sqrt_pos.2 a0)]; exact Real.one_le_sqrt.2 a1
  obtain ⟨z1, z2, z3, z4, z5⟩ := rAll_near b H hW (W1.trans (by norm_num))
  have s0 := Real.sqrt_nonneg (a * phi l)
  have s2 := Real.sq_sqrt W0
  have s1 : √(a * phi l) ≤ 28 := Real.sqrt_le_iff.2 ⟨by norm_num, W1.trans (by norm_num)⟩
  have X := Real.exp_pos (-(a * phi l))
  have XX : Real.exp (-(a * phi l)) * Real.exp (a * phi l) = 1 := by rw [← Real.exp_add]; simp
  have ex : erfcx √(a * phi l) = Real.exp (a * phi l) * erfc √(a * phi l) := by unfold erfcx; rw [s2]
  have gl := gP_low a1 l0 l1
  have PQ : igammac a (a * l) = 1 - igamma a (a * l) := rfl
  have Q1 : igamma a (a * l) ≤ 1 := by have := (igammac_pos a0 (mul_pos a0 l0).le).le; linarith only [this, PQ]
  rw [PQ]
  generalize igamma a (a * l) = Q at *
  generalize 1 / √a = g at *
  generalize hs' : √(a * phi l) = s at *
  generalize a * phi l = W at *
  have hG : (erfcx s / 2 - -1 * (U * g)) * Real.exp (-W) = erfc s / 2 + Real.exp (-W) * (U * g) := by
    rw [ex]; linear_combination erfc s / 2 * XX
  have hT' := abs_le.1 hT
  have gG : g ≤ 2787 / 1000 * (erfcx s / 2 - -1 * (U * g)) := by
    have Xp := Real.exp_pos W
    have := mul_le_mul_of_nonneg_left hT'.1 Xp.le
    rw [ex]
    have e : Real.exp W * (erfc s / 2 + Real.exp (-W) * (U * g) - Q) = Real.exp W * erfc s / 2 + U * g - Real.exp W * Q := by
      linear_combination U * g * XX
    rw [e] at this
    have g0' : 0 < Real.exp W * Q := by
      by_contra h; linarith only [h, gl, g0]
    have n := mul_le_mul_of_nonneg_right (by norm_num : (2787 : ℝ) / 1000 * (1 / 2 ^ 60) ≤ 1 / 1000) g0'.le
    linarith only [this, gl, n]
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := temSum_near b (σ := -1) (C := 3) (M := 1784 / 10000) (K := 106 / 100) (c := 2787 / 1000) fs hs s0 s1 z1 z2 z3 z4 z5 hS η0 η1 U1 U2
    (by norm_num) hg g1 g2 (.inl rfl) (by norm_num) (by norm_num) gG (.inl ⟨rfl, by linarith only [η1]⟩)
  obtain ⟨r1, r2⟩ := finish b hK H W0 hE (le_trans (by norm_num) t1) t2 t3 t4 t5 t6 (by rw [hG]; exact hT) (by linarith only [W1])
  refine ⟨r1, ?_⟩
  change Close64 (comp (tailE b K E El _ _)) _ _
  have E1 : erfcx s ≤ 1 := erfcx_le_one s0
  have Ug := mul_le_mul U2 g2 g0.le (by norm_num)
  have n : (1 : ℝ) / 2 ^ 60 ≤ 1 / 10000 := by norm_num
  have Q0 : 0 < Q := by
    have := mul_pos (lt_of_lt_of_le (by norm_num) t1) X
    rw [hG] at this
    by_contra h
    have k := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 60) (by linarith only [h] : 0 ≤ -Q)
    linarith only [this, hT'.2, k]
  have k1 : Q ≤ 679 / 1000 * Real.exp (-W) + 1 / 2 ^ 60 := by
    have : 1 / 2 ^ 60 * Q ≤ 1 / 2 ^ 60 * 1 := mul_le_mul_of_nonneg_left Q1 (by positivity)
    have k := mul_le_mul_of_nonneg_right (show erfcx s / 2 - -1 * (U * g) ≤ 679 / 1000 by linarith only [E1, Ug]) X.le
    linarith only [this, hG, hT'.1, k]
  have X1 : Real.exp (-W) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [W0])
  have WX : W * Real.exp (-W) ≤ 1 := by
    have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp W) X.le
    rw [XX] at a; linarith only [a, X]
  have WQ : W * Q ≤ 1 := by
    have a := mul_le_mul_of_nonneg_left k1 W0
    have b := mul_le_mul_of_nonneg_right W1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    have c : (746 : ℝ) * (1 / 2 ^ 60) ≤ 1 / 100 := by norm_num
    linarith only [a, b, c, WX]
  obtain ⟨f, k⟩ := abs_close (e := 34 / 10) Q0 Q1 r1 r2 (by linarith only [WQ, k1, X1, n]) (by norm_num)
  refine comp_near f Q0.le k ?_
  rcases le_total Q (1 / 2) with h | h
  · exact .inl ⟨h, by norm_num⟩
  · exact .inr ⟨h, by linarith only [k1, X1, n], le_rfl⟩

end Mathri.Special.GammaInc
