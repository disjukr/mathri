/-
`K_n(x)` near 0 from its pair (`near_sum`), and `e^x·K_n(x)` (`exp_sum`, `near1e_small`), with `1/x` for `K₁` where that is
all of the result (`inv_spec`).
-/
module

public import Mathri.Special.BesselK.F64.Near2Spec
public import Mathri.Special.BesselK.F64.Fn
public import Mathri.Special.BesselK.F64.Main
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Tight
import Mathri.F64.TwoSum
import Mathri.Tgamma.F64.DD
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.Beta.F64
  Mathri.Special.BesselI.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (wOne)
open Mathri.Tgamma (tg_f2s)
open Mathri.Special.BesselIn.F64 (kO k0)

set_option exponentiation.threshold 2000

private theorem ulp_ge' (v : ℝ) : 1 / 2 ^ 53 * |v| ≤ ulp v := by
  have := ulp_ge v
  rwa [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this

theorem close_of {v : Binary64} {r : ℝ} (h : Fin64 v ∧ |val v - r| ≤ ulp r) : Close64 v r 0 :=
  .inl ⟨h.1, by rw [zpow_zero, one_mul]; exact h.2⟩

/-- The sum of a pair. -/
theorem near_sum {P : Binary64 × Binary64} {V : ℝ} (h : NearOK P V) (h1 : V ≤ 2 ^ 60) : Close64 (P.1 + P.2) V 0 :=
  close_of (Pr.sum (l := 1 / 2 ^ 3) ⟨h.fp, h.fl, h.err, h.lo.trans (le_of_eq (by ring))⟩ h.pos h1 (by norm_num))

/-! ## `1/x` -/

/-- `x·K₁(x)` lies in `[1 - x, 1]`. -/
theorem k1_inv {x : ℝ} (hx : 0 < x) : 1 / x - 1 ≤ kR 1 x ∧ kR 1 x ≤ 1 / x := by
  obtain ⟨a, b⟩ := mul_kR_one_bounds hx
  have c := Real.add_one_le_exp (-x)
  have d : Real.exp (-x) * (1 + x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this; linarith only [this]
  constructor
  · rw [div_sub_one hx.ne', div_le_iff₀ hx]; linarith only [a, c]
  · rw [le_div_iff₀ hx]; linarith only [b, d]

/-- `x·e^x·K₁(x)` lies in `[1, 1 + x]`. -/
theorem k1e_inv {x : ℝ} (hx : 0 < x) : 1 / x ≤ lapK 1 0 x ∧ lapK 1 0 x ≤ 1 / x + 1 := by
  obtain ⟨a, b⟩ := mul_kR_one_bounds hx
  rw [kR_eq_lap, mul_left_comm] at a b
  have a' : 1 ≤ x * lapK 1 0 x := le_of_mul_le_mul_left (by rw [mul_one]; exact a) (Real.exp_pos _)
  have b' : x * lapK 1 0 x ≤ 1 + x := le_of_mul_le_mul_left b (Real.exp_pos _)
  constructor
  · rw [div_le_iff₀ hx]; linarith only [a']
  · rw [div_add_one hx.ne', le_div_iff₀ hx]; linarith only [b']

theorem inv_spec {x : Binary64} {r : ℝ} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≤ 1 / 2 ^ 60) (hr : |1 / val x - r| ≤ 1) :
    Fin64 (d64 wOne / x) ∧ |val (d64 wOne / x) - r| ≤ ulp r ∧ |val (d64 wOne / x)| ≤ 2 ^ (1023 : ℤ) := by
  have x0 : 0 < val x := (two_zpow_pos _).trans_le h0
  have X1 : 1 / val x ≤ 2 ^ (1022 : ℤ) := by
    rw [zpow_neg] at h0
    rw [div_le_iff₀ x0]
    have := mul_le_mul_of_nonneg_left h0 (two_zpow_pos 1022).le
    rwa [mul_inv_cancel₀ (two_zpow_pos 1022).ne'] at this
  have X0 : 2 ^ 60 ≤ 1 / val x := by
    rw [le_div_iff₀ x0]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    norm_num at this ⊢; exact this
  have e : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1022 : ℤ) * 2 := by rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  have p := two_zpow_pos 1022
  have aX : |1 / val x| = 1 / val x := abs_of_pos (by positivity)
  have f := div_fin kO.1 fx x0.ne' (by rw [kO.2, aX, e]; linarith only [X1, p])
  have v := div_val fx f
  rw [kO.2] at v
  refine ⟨f, ?_, ?_⟩
  · rw [v]
    refine rn_one (hr.trans ?_)
    have a := abs_le.1 hr
    have b := ulp_ge' r
    have a2 := a.2
    generalize 1 / val x = X at *
    norm_num at X0
    rw [abs_of_nonneg (by linarith only [a2, X0])] at b
    norm_num at b ⊢; linarith only [a2, b, X0]
  · rw [v]
    have a := rerr (1 / val x)
    have b := abs_le_of_sub a
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    rw [aX] at b
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    rw [e]
    generalize (2 : ℝ) ^ (1022 : ℤ) = B at *
    norm_num at b X0 X1 ⊢; linarith only [b, t, X0, X1]

/-! ## Times `e^x` -/

/-- **`e^x·V` from the pair of `V`**, `x ≤ 1/4`. -/
theorem exp_sum (b : Bool) {K : Ker64} (hK : ChKerGood K) {P : Binary64 × Binary64} {V : ℝ} (h : NearOK P V) (h1 : 1 ≤ V) (h2 : V ≤ 2 ^ 29)
    {x : Binary64} (fx : Fin64 x) (x0 : 0 ≤ val x) (x1 : val x ≤ 1 / 4) :
    Close64 (expTimes b K (d64 wOne) (P.1 + P.2) (P.1 - (P.1 + P.2) + P.2) x) (Real.exp (val x) * V) 0 := by
  have l1 := Mathri.Real.log2_gt
  have a := abs_le.1 h.err
  have l := abs_le.1 h.lo
  have p0 : 3 / 4 ≤ val P.1 := by norm_num at a l ⊢; linarith only [a.1, l.2, h1]
  have aP : |val P.1| = val P.1 := abs_of_nonneg (by linarith only [p0])
  have t3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  obtain ⟨fs, vs, fe, ve⟩ := tg_f2s h.fp h.fl (by rw [aP]; norm_num at a l h2 ⊢; linarith only [a.2, l.1, h2])
    (by rw [aP, abs_le]; norm_num at a l ⊢; constructor <;> linarith only [a.1, a.2, l.1, l.2, h1])
    (by rw [aP]; exact t3.trans (by norm_num; linarith only [p0]))
  obtain ⟨j, T, ft, ff, t0, t1, hE, e2, hf, fC, vC⟩ := expC_spec hK (n := 0) kO.1 (by rw [kO.2, zpow_zero]) (by norm_num) fx
    (by linarith only [x0, l1]) (by linarith only [x1, l1]) (by push_cast; linarith only [x0, l1]) (by push_cast; linarith only [x1, l1])
  have E0 : 1 ≤ Real.exp (val x) := Real.one_le_exp x0
  have E1 : Real.exp (val x) ≤ 4 / 3 := by
    refine (Real.exp_bound_div_one_sub_of_interval x0 (by linarith only [x1])).trans ?_
    rw [div_le_iff₀ (by linarith only [x1])]; linarith only [x1]
  have T0 : 0 < T := by linarith only [t0]
  have J0 := two_zpow_pos j
  have r := rerr (val P.1 + val P.2)
  rw [← vs] at r
  have r2 := abs_le_of_sub h.err
  rw [abs_of_pos h.pos] at r2
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  obtain ⟨fm, z, vm, ez⟩ := mulPair_spec b fs fe ft ff (Φ := V) (T := T) (ε₁ := 29 / 2 ^ 59) (ε₂ := 44 / 2 ^ 69)
    (le_trans (by norm_num) h1) (h2.trans (by norm_num)) (by linarith only [t0]) (by linarith only [t1])
    (by rw [ve, add_sub_cancel]; exact h.err) e2 (by norm_num) (by norm_num)
    (by
      rw [ve, abs_sub_comm]
      norm_num at r r2 t3 ⊢; linarith only [r, r2, t3, h1])
    (hf.trans (by norm_num; linarith only [T0]))
  rw [zero_add] at vC
  have hVT : 1 / 2 ≤ V * T := (mul_le_mul h1 t0 (by norm_num) (by linarith only [h1])).trans' (by norm_num)
  have hVT' : V * T ≤ 2 ^ 30 := (mul_le_mul h2 t1 T0.le (by norm_num)).trans (by norm_num)
  have z1 := abs_le.1 ez
  have zlo : 1 / 4 ≤ z := by norm_num at z1 ⊢; linarith only [z1.1, hVT]
  have zhi : z ≤ 2 ^ 31 := by norm_num at z1 hVT' ⊢; linarith only [z1.2, hVT']
  have eT : z * 2 ^ j - Real.exp (val x) * V = (z - V * T) * 2 ^ j := by rw [← hE]; ring
  have key : |z * 2 ^ j - Real.exp (val x) * V| ≤ 1 / 2 ^ 54 * (Real.exp (val x) * V) := by
    rw [eT, abs_mul, abs_of_pos J0]
    refine (mul_le_mul_of_nonneg_right ez J0.le).trans ?_
    rw [show ((29 : ℝ) / 2 ^ 59 + 44 / 2 ^ 69 + 7 / 2 ^ 61) * (V * T) * 2 ^ j =
      (29 / 2 ^ 59 + 44 / 2 ^ 69 + 7 / 2 ^ 61) * (T * 2 ^ j * V) by ring, hE]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have EV : 1 ≤ Real.exp (val x) * V := one_le_mul_of_one_le_of_one_le E0 h1
  have k1 := abs_le.1 key
  have w0 : 1 / 2 ≤ z * 2 ^ j := by norm_num at k1 ⊢; linarith only [k1.1, EV]
  have one : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 := by
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e := roundAt_mul_two_zpow (v := z) j (by rw [abs_of_nonneg (by linarith only [zlo])]; exact one.trans zlo)
    (by rw [abs_of_nonneg (by linarith only [w0])]; exact one.trans (by linarith only [w0]))
  have EV2 : Real.exp (val x) * V ≤ 4 / 3 * 2 ^ 29 := mul_le_mul E1 h2 h.pos.le (by norm_num)
  have rz := abs_le_of_sub (rerr (z * 2 ^ j))
  rw [abs_of_nonneg (by linarith only [w0] : 0 ≤ z * 2 ^ j)] at rz
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have f : Fin64 (expTimes b K (d64 wOne) (P.1 + P.2) (P.1 - (P.1 + P.2) + P.2) x) := by
    refine mul_fin fm fC ?_
    rw [vm, vC, ← e]
    refine le_trans ?_ big
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at rz k1 EV2 ⊢; linarith only [rz, ti, k1.2, EV2]
  have v : val (expTimes b K (d64 wOne) (P.1 + P.2) (P.1 - (P.1 + P.2) + P.2) x) = Model.roundAt fmt (z * 2 ^ j) := by
    refine (mul_val f).trans ?_
    rw [vm, vC, ← e]; exact roundAt_of_onGrid (onGrid_roundAt _)
  refine close_of ⟨f, ?_⟩
  rw [v]
  refine rn_one (key.trans ?_)
  have u := ulp_ge' (Real.exp (val x) * V)
  rw [abs_of_nonneg (by linarith only [EV])] at u
  norm_num at u ⊢; linarith only [u]

/-- **`e^x·K₁(x)` below `2^-29`**, from `K₁(x) ≈ q + l`: `q + (l + 1)`. -/
theorem near1e_small {P : Binary64 × Binary64} {x : ℝ} (h : NearOK P (kR 1 x)) (hl : |val P.2| ≤ 26 / 100 + 1 / x / 2 ^ 51) (h0 : 1 / 2 ^ 60 ≤ x)
    (h1 : x ≤ 1 / 2 ^ 29) : Close64 (P.1 + (P.2 + d64 wOne)) (lapK 1 0 x) 0 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h0
  obtain ⟨a1, a2⟩ := k1_inv x0
  obtain ⟨b1, b2⟩ := k1e_inv x0
  have eK : kR 1 x = Real.exp (-x) * lapK 1 0 x := kR_eq_lap _ _
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / x := ⟨_, rfl⟩
  have xX : x * X = 1 := by rw [hX, mul_one_div_cancel x0.ne']
  have X0 : 2 ^ 29 ≤ X := by
    rw [hX, le_div_iff₀ x0]; norm_num at h1 ⊢; linarith only [h1]
  have X1 : X ≤ 2 ^ 60 := by
    rw [hX, div_le_iff₀ x0]; norm_num at h0 ⊢; linarith only [h0]
  rw [← hX] at a1 a2 b1 b2 hl
  set R := lapK 1 0 x
  -- `R - K₁ = R·(1 - e^(-x))`
  have d : |R - kR 1 x - 1| ≤ x := by
    have c1 := Real.add_one_le_exp (-x)
    have c2 : Real.exp (-x) * (1 + x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this; linarith only [this]
    rw [eK]
    generalize Real.exp (-x) = E at *
    have R0 : 0 ≤ R := by linarith only [b1, X0]
    have q1 := mul_le_mul_of_nonneg_left b1 x0.le
    have q2 := mul_le_mul_of_nonneg_left b2 x0.le
    rw [xX] at q1
    rw [mul_add, xX, mul_one] at q2
    have q3 := mul_le_mul_of_nonneg_left c1 R0
    have q4 := mul_le_mul_of_nonneg_left c2 R0
    have q5 : 0 ≤ R - E * R := by
      have : E ≤ 1 := by linarith only [c2, mul_nonneg (by linarith only [c1, h1] : 0 ≤ E) x0.le]
      have := mul_le_mul_of_nonneg_right this R0; linarith only [this]
    have q6 := mul_nonneg x0.le q5
    rw [abs_le]
    constructor
    · -- `(R - E·R)·(1 + x) ≥ 1`
      have q7 : 1 ≤ (R - E * R) * (1 + x) := by linarith only [q4, q1]
      have q8 : (1 - x) * (1 + x) ≤ (R - E * R) * (1 + x) := by linarith only [q7, mul_self_nonneg x]
      linarith only [le_of_mul_le_mul_right q8 (by linarith only [x0])]
    · linarith only [q3, q2]
  have xs : x ≤ X / 2 ^ 58 := by
    norm_num at X0 h1 ⊢; linarith only [X0, h1]
  obtain ⟨ft, -, et⟩ := op_add h.fl kO.1 (by
    rw [kO.2]
    have g := abs_add_le (val P.2) 1
    rw [abs_one] at g
    refine g.trans (le_trans ?_ (show (2 : ℝ) ^ 20 ≤ 2 ^ 1000 from pow_le_pow_right₀ (by norm_num) (by norm_num)))
    norm_num at hl X1 ⊢; linarith only [hl, X1])
  rw [kO.2] at et
  have g := abs_add_le (val P.2) 1
  rw [abs_one] at g
  have t3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  have R0 : 0 < R := by linarith only [b1, X0]
  have key : |val P.1 + val (P.2 + d64 wOne) - R| ≤ R / 2 ^ 54 := by
    have e := h.err
    rw [show val P.1 + val (P.2 + d64 wOne) - R = (val P.1 + val P.2 - kR 1 x) + (val (P.2 + d64 wOne) - (val P.2 + 1)) - (R - kR 1 x - 1) by ring]
    have u1 := abs_sub ((val P.1 + val P.2 - kR 1 x) + (val (P.2 + d64 wOne) - (val P.2 + 1))) (R - kR 1 x - 1)
    have u2 := abs_add_le (val P.1 + val P.2 - kR 1 x) (val (P.2 + d64 wOne) - (val P.2 + 1))
    norm_num [-abs_mul] at e et g hl X0 xs t3 ⊢
    linarith only [u1, u2, e, et, g, hl, X0, xs, t3, d, a2, b1]
  have k1 := abs_le_of_sub key
  rw [abs_of_pos R0] at k1
  obtain ⟨f, v⟩ := add_ok h.fp ft (k1.trans (by norm_num at X1 ⊢; linarith only [b2, X1]))
  refine close_of ⟨f, ?_⟩
  rw [v]
  refine rn_one (key.trans ?_)
  have u := ulp_ge' R
  rw [abs_of_pos R0] at u
  norm_num at u ⊢; linarith only [u]

/-- The same below `2^-60`: `1/x`. -/
theorem inv_zero {q : Binary64} {r : ℝ} (f : Fin64 q) (h : |val q - r| ≤ ulp r) (hb : |val q| ≤ 2 ^ (1023 : ℤ)) : Close64 (q + d64 0) r 0 := by
  have f' := add_fin f k0.1 (by rwa [k0.2, add_zero])
  refine close_of ⟨f', ?_⟩
  rw [add_val f', k0.2, add_zero, roundAt_of_onGrid (onGrid_val f)]; exact h

end Mathri.Special.BesselK.F64
