/-
The small form of the binary64 `betainc_reg`: `B ≤ 1`, `R ≤ 1/2` (`Sm`). From `X = log2 T = B·(log2(l·y) + L)`, `L = smL A B` from a table, and
`B·H` (`smB`):

* `smW`: `1 - I = -((T - 1) + T·B·H)` (`smW_spec`);
* `smI`: `I = T·(1 + B·H)`, as a pair and an exponent, for a small `I` (`smI_spec`).

Both within `185/100·ε + 2/2^53` relatively, for `log2(l·y) + L` within `ε`. No term cancels: `T < 1` and `H ≤ 0`.
-/
module

public import Mathri.Special.BetaincReg.F64.SmallH
public import Mathri.Special.BetaincReg.F64.SmallE
import Mathri.F64.Exact
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.Special.BetaincReg
open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem Tr {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := T h1 h2

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-! ## The program -/

/-- `log2 T`, from `lS = log2(l·y)` and the table's `L`. -/
def smX (b : Bool) (lS L : Pair) (B : Binary64) : Pair := pMulD b (pAd2 lS L) B

/-- `1 - I`, from `x = log2 T` and `h = B·H`. -/
noncomputable def smW (b : Bool) (x h : Pair) : Pair :=
  let m := smM b x
  pNeg (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h))

/-- `I = (v.1 + v.2)·2^(v.3 - 2048)`. -/
noncomputable def smI (b : Bool) (x h : Pair) : Binary64 × Binary64 × BitVec 64 :=
  let D := xp2 b x
  let v := pMul b (D.1, D.2.1) (pAd2 (d64 0x3ff0000000000000, d64 0) h)
  (v.1, v.2, D.2.2)

/-! ## The exponent -/

/-- The exponent `x`: what the two forms need of it. -/
structure SmX (A B y ε : ℝ) (x : Pair) : Prop where
  own : Dw 0 x (val x.1 + val x.2)
  near : |val x.1 + val x.2 - B * (Real.logb 2 ((A + (B - 1) / 2) * y) + smL A B)| ≤ B * ε
  neg : val x.1 + val x.2 ≤ -(B / 50)

variable {A y ε e e' : ℝ} {B : Binary64} {x h lS L : Pair}

theorem smX_spec (b : Bool) (hs : Sm A (val B) y) (fB : Fin64 B) (hB : 1 / 2 ^ 780 ≤ val B) (h1 : Da e lS (Real.logb 2 ((A + (val B - 1) / 2) * y)))
    (h2 : Da e' L (smL A (val B))) (l1 : |Real.logb 2 ((A + (val B - 1) / 2) * y)| ≤ 2 ^ 11) (l2 : |smL A (val B)| ≤ 2 ^ 11) (he : e + e' ≤ 1 / 2 ^ 40) :
    SmX A (val B) y (e + e' + 1 / 2 ^ 80) (smX b lS L B) := by
  have b0 := hs.b0
  have b1 := hs.b1
  have e0 := h1.E0
  have e0' := h2.E0
  have big : (2 : ℝ) ^ 13 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big' : (2 : ℝ) ^ 890 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have L0 := Mathri.Real.log2_pos
  have L1 := Real.log_two_lt_d9
  -- the exponent of `T` is negative
  have ne : Real.logb 2 ((A + (val B - 1) / 2) * y) + smL A (val B) ≤ -(1 / 40) := by
    have k := sm_E hs
    rw [← sm_T2 hs, Real.log_rpow two_pos] at k
    by_contra c
    have c1 := mul_lt_mul_of_pos_left (not_le.1 c) b0
    have c2 := mul_lt_mul_of_pos_right c1 L0
    have c3 := mul_lt_mul_of_pos_left L1 b0
    linarith only [k, c2, c3, b0]
  have s := (Da.add h1 h2 (by linarith only [l1, he, e0', big, big']) (by linarith only [l2, he, e0, big, big'])).1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.logb 2 ((A + (val B - 1) / 2) * y) + smL A (val B) := ⟨_, rfl⟩
  have l3 := T l1 l2
  rw [← hZ] at s l3 ne
  have s' := s.mono (F := e + e' + 1 / 2 ^ 82) (by linarith only [l1, l2, he])
  have own := s'.self
  have er := abs_le.1 s'.err
  unfold smX
  generalize pAd2 lS L = p at s' own er ⊢
  obtain ⟨V, hV⟩ : ∃ V, V = val p.1 + val p.2 := ⟨_, rfl⟩
  rw [← hV] at own er
  have V1 : V ≤ -(1 / 45) := by linarith only [er.2, ne, he]
  have V2 : -(2 ^ 13) ≤ V := by linarith only [er.1, (abs_le.1 l3).1, he]
  have aV : |V| = -V := abs_of_neg (by linarith only [V1])
  have m1 := mul_le_mul_of_nonneg_right V1 b0.le
  have m2 := mul_le_mul_of_nonneg_right V2 b0.le
  have aP : |V * val B| = -(V * val B) := abs_of_neg (by linarith only [m1, b0])
  have t := (Dw.mulD b own fB (by norm_num) ⟨by rw [aV]; exact le_trans (by norm_num) (by linarith only [V1] : 1 / 45 ≤ -V), by rw [aV]; linarith only [V2, big]⟩
    ⟨by rw [abs_of_pos b0]; exact le_trans (by norm_num) hB, by rw [abs_of_pos b0]; linarith only [b1, big]⟩
    ⟨by rw [aP]; refine le_trans (by norm_num) (show 1 / 45 * (1 / 2 ^ 780) ≤ _ by linarith only [m1, hB]), by rw [aP]; linarith only [m2, b1, big]⟩).1
  have t1 := t.err
  rw [aP] at t1
  have t2 := P s'.err (abs_of_pos b0).le
  rw [← hV] at t2
  have t3 := T t1 t2
  rw [sub_mul, sub_add_sub_cancel] at t3
  refine ⟨t.self, ?_, ?_⟩
  · rw [← hZ, mul_comm (val B) Z]; linarith only [t3, m2, b0]
  · have := (abs_le.1 t1).2
    linarith only [this, m1, m2, b0]

/-! ## The two forms -/

private theorem pow_near {T' T X X' δ : ℝ} (hT : T = (2 : ℝ) ^ X) (hT' : T' = (2 : ℝ) ^ X') (h : |X' - X| ≤ δ) (d1 : δ ≤ 1 / 2 ^ 30) :
    |T' - T| ≤ 71 / 100 * δ * T := by
  have d0 : 0 ≤ δ := (abs_nonneg _).trans h
  have L0 := Mathri.Real.log2_pos
  have L1 := Real.log_two_lt_d9
  have T0 : 0 < T := by rw [hT]; exact Mathri.Real.two_rpow_pos X
  have e : T' - T = (Real.exp (Real.log 2 * (X' - X)) - 1) * T := by
    rw [hT, hT', ← Real.rpow_def_of_pos two_pos, sub_mul, ← Real.rpow_add two_pos, one_mul]; congr 2; ring
  have a : |Real.log 2 * (X' - X)| ≤ 6932 / 10000 * δ := P (by rw [abs_of_pos L0]; linarith only [L1]) h
  have c := Real.abs_exp_sub_one_sub_id_le (a.trans (by linarith only [d1]))
  have s : (Real.log 2 * (X' - X)) ^ 2 ≤ 1 / 2 ^ 30 * δ := by
    rw [← sq_abs, pow_two]
    have := mul_le_mul a (a.trans (show _ ≤ (1 : ℝ) / 2 ^ 30 by linarith only [d1, d0])) (abs_nonneg _) (by positivity)
    linarith only [this, d0]
  have d := Tr c a
  rw [sub_add_cancel] at d
  rw [e]
  exact P (d.trans (by linarith only [s, d0])) (abs_of_pos T0).le

/-- The bookkeeping of `smW`: `u` is `2^-53`. -/
private theorem sumW {T' T B H M V1 Vb Vp F W ε u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1 / 2 ^ 50) (b0 : 0 < B) (b1 : B ≤ 1) (T0 : 0 < T) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 39)
    (H0 : -(3 / 5) ≤ H) (H1 : H ≤ 0) (T1 : T' ≤ 1) (h1 : |T' - T| ≤ 71 / 100 * (B * ε) * T) (h2 : |M - (T' - 1)| ≤ 1 / 10 * u * (1 - T'))
    (h3 : |V1 - (1 + M)| ≤ 1 / 2 ^ 40 * u) (h4 : |Vb - B * H| ≤ 69 / 100 * u * B) (h5 : |Vp - V1 * Vb| ≤ 1 / 2 ^ 33 * u * B)
    (h6 : |F - (M + Vp)| ≤ 1 / 2 ^ 40 * u * ((1 - T') + B)) (h7 : T * B ≤ 13 / 5 * W) (h8 : |W - ((1 - T) - T * B * H)| ≤ 1 / 2 ^ 9 * u * (T * B)) :
    |-F - W| ≤ (185 / 100 * ε + 2 * u) * W := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = T * B := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have BH0 : B * H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos b0.le H1
  have BH1 : -(3 / 5) * B ≤ B * H := by have := mul_le_mul_of_nonneg_left H0 b0.le; linarith only [this]
  have TBH : T * B * H ≤ 0 := by rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos T0.le BH0
  have a1 : |T' - T| ≤ 71 / 100 * (ε * τ) := h1.trans (le_of_eq (by rw [hτ]; ring))
  have τW : τ ≤ 13 / 5 * W := by rw [hτ]; exact h7
  have W0 : 0 < W := by linarith only [τW, τ0]
  have ετ : ε * τ ≤ ε * (13 / 5 * W) := mul_le_mul_of_nonneg_left τW e0
  have εW : ε * W ≤ 1 / 2 ^ 39 * W := mul_le_mul_of_nonneg_right e1 W0.le
  have uW : u * W ≤ 1 / 2 ^ 50 * W := mul_le_mul_of_nonneg_right u1 W0.le
  have uτ : u * τ ≤ u * (13 / 5 * W) := mul_le_mul_of_nonneg_left τW u0.le
  rw [← hτ] at h8
  have h8' := (abs_le.1 h8).1
  have T2 : 1 - T ≤ W + 1 / 2 ^ 9 * u * τ := by rw [← hτ] at TBH; linarith only [h8', TBH]
  have T3 : 1 - T' ≤ W + 1 / 2 ^ 9 * u * τ + 71 / 100 * (ε * τ) := by linarith only [T2, (abs_le.1 a1).1]
  have T3' : 1 - T' ≤ 1001 / 1000 * W := by linarith only [T3, uτ, uW, ετ, εW, W0]
  have B1 : B ≤ 4 * W := by
    have c : (1 - T) * B ≤ 1001 / 1000 * W := by
      rcases le_total 0 (1 - T) with c | c
      · have := mul_le_mul_of_nonneg_left b1 c; linarith only [this, T2, uτ, uW, W0]
      · have := mul_nonpos_of_nonpos_of_nonneg c b0.le; linarith only [this, W0]
    linarith only [c, τW, hτ, W0]
  have uB : u * B ≤ u * (4 * W) := mul_le_mul_of_nonneg_left B1 u0.le
  have u1T : u * (1 - T') ≤ u * (1001 / 1000 * W) := mul_le_mul_of_nonneg_left T3' u0.le
  have uW0 : 0 < u * W := by positivity
  -- the factors
  have c1 : |1 + B * H| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [BH0, BH1, b1]
  have c2 : |Vb| ≤ 61 / 100 * B := by
    have := Tr h4 (show |B * H| ≤ 3 / 5 * B by rw [abs_le]; constructor <;> linarith only [BH0, BH1, b0])
    rw [sub_add_cancel] at this
    have k : u * B ≤ 1 / 2 ^ 50 * B := mul_le_mul_of_nonneg_right u1 b0.le
    linarith only [this, k, b0]
  have c3 : |Vb| ≤ 61 / 100 := c2.trans (by linarith only [b1])
  have c4 : T' * B ≤ 1001 / 1000 * τ := by
    have k : T' ≤ 1001 / 1000 * T := by
      have k1 := (abs_le.1 h1).2
      have k2 : B * ε * T ≤ 1 / 2 ^ 39 * T := mul_le_mul_of_nonneg_right ((mul_le_mul b1 e1 e0 (by norm_num)).trans (by norm_num)) T0.le
      linarith only [k1, k2, T0]
    have := mul_le_mul_of_nonneg_right k b0.le
    rw [hτ]; linarith only [this]
  have T'a : |T'| ≤ 1 := by
    have k1 := (abs_le.1 a1).1
    rw [abs_le]; exact ⟨by linarith only [k1, ετ, εW, T0, T3', τW, W0, h1, (abs_le.1 (h1.trans (show _ ≤ 1 * T by
      have := mul_le_mul_of_nonneg_right ((mul_le_mul b1 e1 e0 (by norm_num)).trans (by norm_num : (1 : ℝ) * (1 / 2 ^ 39) ≤ 1)) T0.le
      linarith only [this, T0]))).1], T1⟩
  have T'p : 0 ≤ T' := by
    have := (abs_le.1 (h1.trans (show _ ≤ 1 * T by
      have := mul_le_mul_of_nonneg_right ((mul_le_mul b1 e1 e0 (by norm_num)).trans (by norm_num : (1 : ℝ) * (1 / 2 ^ 39) ≤ 1)) T0.le
      linarith only [this, T0]))).1
    linarith only [this]
  have d1 := P (le_refl |T'|) h4
  rw [abs_of_nonneg T'p] at d1
  have uc4 : u * (T' * B) ≤ u * (1001 / 1000 * τ) := mul_le_mul_of_nonneg_left c4 u0.le
  have t := Tr (Tr (Tr (Tr (Tr (Tr (Tr ((abs_neg _).trans_le h6) ((abs_neg _).trans_le h5)) ((abs_neg _).trans_le h2)) ((abs_neg _).trans_le (P h3 c2)))
    ((abs_neg _).trans_le (P h2 c3))) ((abs_neg _).trans_le d1)) ((abs_neg _).trans_le (P a1 c1))) ((abs_neg _).trans_le h8)
  rw [hτ, show -(F - (M + Vp)) + -(Vp - V1 * Vb) + -(M - (T' - 1)) + -((V1 - (1 + M)) * Vb) + -((M - (T' - 1)) * Vb) + -(T' * (Vb - B * H)) +
    -((T' - T) * (1 + B * H)) + -(W - (1 - T - T * B * H)) = -F - W by ring, ← hτ] at t
  linarith only [t, uB, u1T, uτ, ετ, uc4, uW0, W0, mul_nonneg e0 W0.le]

/-- The same against `J = I`, `T` not tiny. -/
private theorem sumI {T' T B H M V1 Vb Vp F J ε u m : ℝ} (hu : u = 1 / 2 ^ 53) (b0 : 0 < B) (b1 : B ≤ 1) (T0 : 1 / 2 ^ 30 ≤ T) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 39)
    (H0 : -(3 / 5) ≤ H) (H1 : H ≤ 0) (h1 : |T' - T| ≤ 71 / 100 * (B * ε) * T) (h2 : |M - (T' - 1)| ≤ m) (hm : m ≤ 1 / 200 * u * T + 1 / 2 ^ 90)
    (h3 : |V1 - (1 + M)| ≤ 1 / 2 ^ 40 * u) (h4 : |Vb - B * H| ≤ 69 / 100 * u * B) (h5 : |Vp - V1 * Vb| ≤ 9 / 16 / 2 ^ 33 * u * B)
    (h6 : |F - (M + Vp)| ≤ 1 / 2 ^ 40 * u * ((1 - T') + B)) (h8 : |J - (T + T * B * H)| ≤ 1 / 2 ^ 9 * u * (T * B)) :
    |-F - (1 - J)| ≤ (185 / 100 * ε + 2 * u) * J := by
  have T0' : 0 < T := lt_of_lt_of_le (by positivity) T0
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = T * B := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have τT : τ ≤ T := by rw [hτ]; exact mul_le_of_le_one_right T0'.le b1
  have BH0 : B * H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos b0.le H1
  have BH1 : -(3 / 5) * B ≤ B * H := by have := mul_le_mul_of_nonneg_left H0 b0.le; linarith only [this]
  have TBH : -(3 / 5) * τ ≤ T * B * H := by rw [← hτ]; have := mul_le_mul_of_nonneg_left H0 τ0.le; linarith only [this]
  have a1 : |T' - T| ≤ 71 / 100 * (ε * τ) := h1.trans (le_of_eq (by rw [hτ]; ring))
  rw [← hτ] at h8
  have h8' := (abs_le.1 h8).1
  have uτ' : 1 / 2 ^ 9 * u * τ ≤ 1 / 2 ^ 60 * τ := by rw [hu]; exact mul_le_mul_of_nonneg_right (by norm_num) τ0.le
  have TJ : T ≤ 26 / 10 * J := by rw [← hτ] at TBH; linarith only [h8', TBH, uτ', τT, T0']
  have eT : ε * τ ≤ 1 / 2 ^ 39 * T := mul_le_mul e1 τT τ0.le (by positivity)
  have k1 := abs_le.1 a1
  have T'p : 0 ≤ T' := by linarith only [k1.1, eT, T0']
  have c1 : |1 + B * H| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [BH0, BH1, b1]
  have c2 : |Vb| ≤ 61 / 100 * B := by
    have := Tr h4 (show |B * H| ≤ 3 / 5 * B by rw [abs_le]; constructor <;> linarith only [BH0, BH1, b0])
    rw [sub_add_cancel] at this
    have k : 69 / 100 * u * B ≤ 1 / 100 * B := by rw [hu]; exact mul_le_mul_of_nonneg_right (by norm_num) b0.le
    linarith only [this, k]
  have c3 : |Vb| ≤ 61 / 100 := c2.trans (by linarith only [b1])
  have d1 := P (abs_of_nonneg T'p).le h4
  have t := Tr (Tr (Tr (Tr (Tr (Tr (Tr ((abs_neg _).trans_le h6) ((abs_neg _).trans_le h5)) ((abs_neg _).trans_le h2)) ((abs_neg _).trans_le (P h3 c3)))
    ((abs_neg _).trans_le (P h2 c3))) ((abs_neg _).trans_le d1)) ((abs_neg _).trans_le (P a1 c1))) h8
  rw [hτ, show -(F - (M + Vp)) + -(Vp - V1 * Vb) + -(M - (T' - 1)) + -((V1 - (1 + M)) * Vb) + -((M - (T' - 1)) * Vb) + -(T' * (Vb - B * H)) +
    -((T' - T) * (1 + B * H)) + (J - (T + T * B * H)) = -F - (1 - J) by ring, ← hτ] at t
  have q1 : T' * B ≤ 1001 / 1000 * τ := by
    have : T' ≤ 1001 / 1000 * T := by linarith only [k1.2, eT, T0']
    have := mul_le_mul_of_nonneg_right this b0.le
    rw [hτ]; linarith only [this]
  have q2 : B ≤ 2 ^ 30 * τ := by
    have := mul_le_mul_of_nonneg_right T0 b0.le
    rw [hτ]; linarith only [this]
  have ej := mul_le_mul_of_nonneg_left (τT.trans TJ) e0
  -- `τ ≤ 5/2·J`, up to a tiny part
  have τJ : τ ≤ 2501 / 1000 * J := by rw [← hτ] at TBH; linarith only [h8', TBH, uτ', τT, T0']
  have ej := mul_le_mul_of_nonneg_left τJ e0
  have J0 : 0 < J := by linarith only [TJ, T0']
  rw [hu] at *
  linarith only [t, hm, q1, q2, ej, τJ, TJ, T0, J0, b1, T'p, mul_nonneg e0 J0.le]

/-- **`1 - I`**, within its own size and, `T` not tiny, within `I`. -/
theorem smW_spec (b : Bool) (hs : Sm A (val B) y) (hB : 1 / 2 ^ 780 ≤ val B) (hx : SmX A (val B) y ε x) (e1 : ε ≤ 1 / 2 ^ 39)
    (hh : Da (69 / 100 / 2 ^ 53 * val B) h (val B * smH A (val B) y 16)) :
    Da ((185 / 100 * ε + 2 / 2 ^ 53) * (1 - betainc (val B) A y)) (smW b x h) (1 - betainc (val B) A y) ∧
      (-29 ≤ val x.1 + val x.2 → |val (smW b x h).1 + val (smW b x h).2 - (1 - betainc (val B) A y)| ≤ (185 / 100 * ε + 2 / 2 ^ 53) * betainc (val B) A y) := by
  have b0 := hs.b0
  have b1 := hs.b1
  have e0 : 0 ≤ ε := by
    by_contra c
    have := mul_neg_of_pos_of_neg b0 (not_le.1 c)
    linarith only [this, abs_nonneg (val x.1 + val x.2 - val B * (Real.logb 2 ((A + (val B - 1) / 2) * y) + smL A (val B))), hx.near]
  obtain ⟨X', hX'⟩ : ∃ X', X' = val x.1 + val x.2 := ⟨_, rfl⟩
  have hx0 := hx.own
  have hx1 := hx.near
  have hx2 := hx.neg
  rw [← hX'] at hx0 hx1 hx2
  have hT := sm_T2 hs
  obtain ⟨H0, H1⟩ := smH_16 hs
  obtain ⟨T', hT'⟩ : ∃ T', T' = (2 : ℝ) ^ X' := ⟨_, rfl⟩
  have T'0 : 0 < T' := by rw [hT']; exact Mathri.Real.two_rpow_pos X'
  have T'1 : T' ≤ 1 := by rw [hT']; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hx2, b0])
  have pn := pow_near hT.symm hT' hx1 (by
    have := mul_le_mul b1 e1 e0 (by norm_num)
    linarith only [this])
  obtain ⟨hm, hmf⟩ := smM_spec b hx0 (by linarith only [hx2, hB, (by norm_num : (1 : ℝ) / 2 ^ 790 ≤ 1 / 50 * (1 / 2 ^ 780))])
  rw [← hT'] at hm hmf
  obtain ⟨m, hm'⟩ : ∃ m, m = smM b x := ⟨_, rfl⟩
  rw [← hm'] at hm hmf
  obtain ⟨M, hM⟩ : ∃ M, M = val m.1 + val m.2 := ⟨_, rfl⟩
  have ms := hm.self
  have m1 := hm.err
  rw [← hM] at ms m1 hmf
  have m2 := abs_le.1 m1
  have aM : |M| ≤ 11 / 10 * (1 - T') := by rw [abs_le]; constructor <;> linarith only [m2.1, m2.2, T'1]
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v1 v0
  have so := (Dw.single f1 f0 v0).1
  rw [v1] at so
  have big : (64 : ℝ) ≤ 2 ^ 899 := le_trans (by norm_num : (64 : ℝ) ≤ 2 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have aM2 : |M| ≤ 2 := aM.trans (by linarith only [T'0])
  have ad := (Da.add so ms (by norm_num) (by norm_num; linarith only [big, aM2])).1
  have ad' := ad.mono (F := 3 / 2 ^ 100) (by norm_num; linarith only [aM2])
  obtain ⟨V1, hV1⟩ : ∃ V1, V1 = val (pAd2 (d64 0x3ff0000000000000, d64 0) m).1 + val (pAd2 (d64 0x3ff0000000000000, d64 0) m).2 := ⟨_, rfl⟩
  have as := ad'.self
  have a1 := ad'.err
  rw [← hV1] at as a1
  obtain ⟨Vb, hVb⟩ : ∃ Vb, Vb = val h.1 + val h.2 := ⟨_, rfl⟩
  have hs' := hh.self
  have b2 := hh.err
  rw [← hVb] at hs' b2
  have aBH : |val B * smH A (val B) y 16| ≤ val B * (3 / 5) := P (abs_of_pos b0).le (by rw [abs_le]; constructor <;> linarith only [H0, H1])
  have aVb := T b2 aBH
  rw [sub_add_cancel] at aVb
  have aV1 := T a1 (T (show |(1 : ℝ)| ≤ 1 by norm_num) aM2)
  rw [sub_add_cancel] at aV1
  have pr := pMul_any b as hs' (M := 4) (by norm_num) (by norm_num) (by linarith only [aV1]) (by linarith only [aVb, b1])
  have aVV := P aV1 aVb
  have tB : (4 : ℝ) / 2 ^ 870 ≤ 1 / 2 ^ 87 * val B := by linarith only [hB, (by norm_num : (4 : ℝ) / 2 ^ 870 ≤ 1 / 2 ^ 87 * (1 / 2 ^ 780))]
  have pr' := pr.mono (F := 9 / 16 / 2 ^ 86 * val B) (by linarith only [aVV, tB, b0])
  obtain ⟨Vp, hVp⟩ : ∃ Vp, Vp = val (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h).1 + val (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h).2 := ⟨_, rfl⟩
  have ps := pr'.self
  have p1 := pr'.err
  rw [← hVp] at ps p1
  have aVp := T p1 aVV
  rw [sub_add_cancel] at aVp
  have aVp' : |Vp| ≤ 3 * val B := by linarith only [aVp, b0]
  have fin := (Da.add ms ps (by norm_num; linarith only [big, aM2]) (by norm_num; linarith only [big, aVp', b1])).1
  have fe := fin.err
  have fs := Da.neg fin
  have tb := sm_T hs
  have sr := sm_ser hs
  have T0 : 0 < tT (val B) A y := by rw [← hT]; exact Mathri.Real.two_rpow_pos _
  have key := sumW (u := 1 / 2 ^ 53) (F := val (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h)).1 +
      val (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h)).2)
    (W := 1 - betainc (val B) A y) (by norm_num) (by norm_num) b0 b1 T0 e0 e1 H0 H1 T'1 pn (m1.trans (le_of_eq (by ring)))
    (a1.trans (by norm_num)) (b2.trans (le_of_eq (by ring)))
    (p1.trans (by linarith only [b0])) (fe.trans (by linarith only [aM, aVp', b0, T'1])) (by linarith only [tb])
    (by rw [abs_sub_comm] at sr; refine le_trans (le_of_eq ?_) (sr.trans (le_of_eq (by ring))); congr 1; ring)
  have eq : smW b x h = pNeg (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h)) := by rw [hm']; rfl
  rw [eq]
  have eW : val (pNeg (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h))).1 + val (pNeg (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h))).2 =
      -(val (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h)).1 + val (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h)).2) := by
    rw [show val (pNeg (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h))).1 = -val _ from val_neg fin.fh,
      show val (pNeg (pAd2 m (pMul b (pAd2 (d64 0x3ff0000000000000, d64 0) m) h))).2 = -val _ from val_neg fin.fl, ← neg_add]
  rw [eW]
  refine ⟨⟨fs.fh, fs.fl, fs.sh, by rw [eW]; exact key.trans (le_of_eq (by ring))⟩, fun hX => ?_⟩
  have T'l : 1 / 2 ^ 29 ≤ T' := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by push_cast; rw [hX']; exact hX : ((-29 : ℤ) : ℝ) ≤ X')
    rw [Real.rpow_intCast, ← hT'] at this
    exact le_trans (by norm_num) this
  have Tl : 1 / 2 ^ 30 ≤ tT (val B) A y := by
    have k := (abs_le.1 pn).2
    have e2 : 71 / 100 * (val B * ε) * tT (val B) A y ≤ 1 / 2 * tT (val B) A y := by
      refine mul_le_mul_of_nonneg_right ?_ T0.le
      have := mul_le_mul b1 e1 e0 (by norm_num)
      linarith only [this]
    linarith only [k, e2, T'l, T0]
  refine (sumI (u := 1 / 2 ^ 53) (m := |M - (T' - 1)|) rfl b0 b1 Tl e0 e1 H0 H1 pn le_rfl ?_ (a1.trans (by norm_num)) (b2.trans (le_of_eq (by ring)))
    (p1.trans (le_of_eq (by ring))) (fe.trans (by linarith only [aM, aVp', b0, T'1]))
    (by refine le_trans (le_of_eq ?_) (sr.trans (le_of_eq (by ring))); congr 1; ring)).trans (le_of_eq (by ring))
  by_cases c : X' ≤ -(1 / 60)
  · exact (hmf c).trans (by linarith only [T0])
  · -- `T' ≥ 98/100`
    have a : 98 / 100 ≤ T' := by
      have k := Real.add_one_le_exp (Real.log 2 * X')
      rw [← Real.rpow_def_of_pos two_pos, ← hT'] at k
      have L1 := Real.log_two_lt_d9
      have k2 := mul_le_mul_of_nonneg_left (not_le.1 c).le Mathri.Real.log2_pos.le
      linarith only [k, k2, L1]
    have T9 : 97 / 100 ≤ tT (val B) A y := by
      have k := (abs_le.1 pn).2
      have e2 : 71 / 100 * (val B * ε) * tT (val B) A y ≤ 1 / 200 * tT (val B) A y := by
        refine mul_le_mul_of_nonneg_right ?_ T0.le
        have := mul_le_mul b1 e1 e0 (by norm_num)
        linarith only [this]
      linarith only [k, e2, a]
    linarith only [m1, a, T9]

/-- **`I`**, for a small one. -/
theorem smI_spec (b : Bool) (hs : Sm A (val B) y) (hx : SmX A (val B) y ε x) (hX : -1900 ≤ val x.1 + val x.2) (e1 : ε ≤ 1 / 2 ^ 39)
    (hh : Da (69 / 100 / 2 ^ 53 * val B) h (val B * smH A (val B) y 16)) :
    ∃ K : ℤ, ((smI b x h).2.2.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1 ∧
      1 / 8 ≤ betainc (val B) A y / 2 ^ K ∧ betainc (val B) A y / 2 ^ K ≤ 5 ∧
      Da ((185 / 100 * ε + 2 / 2 ^ 53) * (betainc (val B) A y / 2 ^ K)) ((smI b x h).1, (smI b x h).2.1) (betainc (val B) A y / 2 ^ K) := by
  have b0 := hs.b0
  have b1 := hs.b1
  have e0 : 0 ≤ ε := by
    by_contra c
    have := mul_neg_of_pos_of_neg b0 (not_le.1 c)
    linarith only [this, abs_nonneg (val x.1 + val x.2 - val B * (Real.logb 2 ((A + (val B - 1) / 2) * y) + smL A (val B))), hx.near]
  obtain ⟨X', hX'⟩ : ∃ X', X' = val x.1 + val x.2 := ⟨_, rfl⟩
  have hx0 := hx.own
  have hx1 := hx.near
  have hx2 := hx.neg
  rw [← hX'] at hx0 hx1 hx2 hX
  have hT := sm_T2 hs
  obtain ⟨H0, H1⟩ := smH_16 hs
  have be : val B * ε ≤ ε := by have := mul_le_mul_of_nonneg_right b1 e0; linarith only [this]
  have pn := pow_near hT.symm rfl hx1 (by linarith only [be, e1])
  obtain ⟨K, k1, k2, k3, -, -, hD⟩ := xp2_spec b hx0 hX (by linarith only [hx2, b0]) (by norm_num)
  have K0 : -1902 ≤ K := by have : (-1902 : ℝ) ≤ K := by linarith only [k2, hX]
                            exact_mod_cast this
  have K1 : K ≤ 1 := by have : (K : ℝ) ≤ 1 := by linarith only [k3, hx2, b0]
                        exact_mod_cast this
  have PK : (0 : ℝ) < 2 ^ K := by positivity
  have PY := Mathri.Real.two_rpow_pos X'
  have eK : ∀ n : ℤ, (2 : ℝ) ^ (n : ℝ) = 2 ^ n := fun n => Real.rpow_intCast 2 n
  -- everything over `2^K`
  obtain ⟨t', ht'⟩ : ∃ t', t' = (2 : ℝ) ^ X' / 2 ^ K := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = tT (val B) A y / 2 ^ K := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = betainc (val B) A y / 2 ^ K := ⟨_, rfl⟩
  have q1 : 1 / 2 ≤ t' := by
    rw [ht', le_div_iff₀ PK]
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by push_cast; linarith only [k3] : ((K - 1 : ℤ) : ℝ) ≤ X')
    rw [eK, zpow_sub_one₀ (by norm_num)] at this; linarith only [this]
  have q2 : t' ≤ 4 := by
    rw [ht', div_le_iff₀ PK]
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by push_cast; linarith only [k2] : X' ≤ ((K + 2 : ℤ) : ℝ))
    rw [eK, zpow_add₀ (by norm_num)] at this; norm_num at this; linarith only [this]
  rw [← ht'] at hD
  have dv : ∀ {a c d : ℝ}, |a - c| ≤ d → |a / 2 ^ K - c / 2 ^ K| ≤ d / 2 ^ K := fun {a c d} h => by
    rw [← sub_div, abs_div, abs_of_pos PK]; exact div_le_div_of_nonneg_right h PK.le
  have n1 : |t' - t| ≤ 71 / 100 * (val B * ε) * t := by rw [ht', ht]; exact (dv pn).trans (le_of_eq (by ring))
  have t0 : 0 < t := by rw [ht, ← hT]; have := Mathri.Real.two_rpow_pos (val B * (Real.logb 2 ((A + (val B - 1) / 2) * y) + smL A (val B))); positivity
  have n2 : |j - t * (1 + val B * smH A (val B) y 16)| ≤ val B * t / 2 ^ 62 := by
    have := dv (sm_ser hs)
    rw [hj, ht]; refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring))); congr 1; ring
  have eS : smI b x h = ((pMul b ((xp2 b x).1, (xp2 b x).2.1) (pAd2 (d64 0x3ff0000000000000, d64 0) h)).1,
    (pMul b ((xp2 b x).1, (xp2 b x).2.1) (pAd2 (d64 0x3ff0000000000000, d64 0) h)).2, (xp2 b x).2.2) := rfl
  rw [eS]
  refine ⟨K, ?_⟩
  rw [← hj]
  obtain ⟨g, hg⟩ : ∃ g, g = val B * smH A (val B) y 16 := ⟨_, rfl⟩
  have g0 : -(3 / 5) ≤ g := by
    rw [hg]; have := mul_le_mul_of_nonneg_left H0 b0.le; linarith only [this, b1]
  have g1 : g ≤ 0 := by rw [hg]; exact mul_nonpos_of_nonneg_of_nonpos b0.le H1
  rw [← hg] at hh n2
  -- `1 + B·H`
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v1 v0
  have so := (Dw.single f1 f0 v0).1
  rw [v1] at so
  have big : (64 : ℝ) ≤ 2 ^ 890 := le_trans (by norm_num : (64 : ℝ) ≤ 2 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big' : (2 : ℝ) ^ 890 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ag : |g| ≤ 3 / 5 := by rw [abs_le]; constructor <;> linarith only [g0, g1]
  have ad := (Da.add so hh (by norm_num) (by linarith only [ag, b1, big, big'])).1
  have ad' := ad.mono (F := 694 / 1000 / 2 ^ 53 * val B + 3 / 2 ^ 100) (by norm_num; linarith only [ag, b1, b0])
  obtain ⟨V, hV⟩ : ∃ V, V = val (pAd2 (d64 0x3ff0000000000000, d64 0) h).1 + val (pAd2 (d64 0x3ff0000000000000, d64 0) h).2 := ⟨_, rfl⟩
  have as := ad'.self
  have a1 := ad'.err
  rw [← hV] at as a1
  have a2 := abs_le.1 a1
  have V0 : 39 / 100 ≤ V := by linarith only [a2.1, g0, b1]
  have V1 : V ≤ 11 / 10 := by linarith only [a2.2, g1, b1]
  have aV : |V| = V := abs_of_pos (by linarith only [V0])
  have at' : |t'| = t' := abs_of_pos (by linarith only [q1])
  have p0 : 1 / 2 * (39 / 100) ≤ t' * V := mul_le_mul q1 V0 (by norm_num) (by linarith only [q1])
  have p1 : t' * V ≤ 4 * (11 / 10) := mul_le_mul q2 V1 (by linarith only [V0]) (by norm_num)
  have ap : |t' * V| = t' * V := abs_of_pos (by linarith only [p0])
  have pr := (Dw.mul b hD as (by norm_num) (by norm_num) ⟨by rw [at']; exact le_trans (by norm_num) q1, by rw [at']; linarith only [q2, big]⟩
    ⟨by rw [aV]; exact le_trans (by norm_num) V0, by rw [aV]; linarith only [V1, big]⟩
    ⟨by rw [ap]; exact le_trans (by norm_num) p0, by rw [ap]; linarith only [p1, big]⟩).1
  -- against the value
  have t1 : t ≤ 1001 / 1000 * t' ∧ t' ≤ 1001 / 1000 * t := by
    have k := mul_le_mul_of_nonneg_right (be.trans e1) t0.le
    have := abs_le.1 n1
    constructor <;> linarith only [k, this.1, this.2, t0]
  have bt : val B * t ≤ t := by have := mul_le_mul_of_nonneg_right b1 t0.le; linarith only [this]
  have jl : 399 / 1000 * t ≤ j := by
    have := mul_le_mul_of_nonneg_left g0 t0.le
    linarith only [(abs_le.1 n2).1, this, bt, t0]
  have jh : j ≤ 1001 / 1000 * t := by
    have := mul_nonneg_of_nonpos_of_nonpos g1 (by linarith only [t0] : -t ≤ 0)
    linarith only [(abs_le.1 n2).2, this, bt, t0]
  refine ⟨k1, K0, K1, by linarith only [jl, t1.2, q1], by linarith only [jh, t1.1, q2], ?_⟩
  have c1 : |1 + g| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [g0, g1]
  have c2 := P (show |t'| ≤ 1001 / 1000 * t by rw [at']; exact t1.2) a1
  have c := T (T c2 (P n1 c1)) ((abs_sub_comm _ _).trans_le n2)
  rw [show t' * (V - (1 + g)) + (t' - t) * (1 + g) + (t * (1 + g) - j) = t' * V - j by ring] at c
  refine (Da.to (Y := j) pr c).mono ?_
  rw [ap]
  have et : val B * ε * t ≤ ε * t := mul_le_mul_of_nonneg_right be t0.le
  have ej : ε * (399 / 1000 * t) ≤ ε * j := mul_le_mul_of_nonneg_left jl e0
  linarith only [et, ej, bt, jl, p1, t1.2, q1, t0, b1, mul_nonneg e0 t0.le]

end Mathri.Special.BetaincReg.F64
