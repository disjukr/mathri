/-
`erfcx` on `z ≥ 0` from a function `Y` that nearly solves its differential equation `y' = 2z·y - 2/√π`: where the residual is within
`δ·2/√π` and `Y` is bounded, `Y` is within `δ·erfcx` of `erfcx` (`near_erfcx`), as the difference times `e^(-z²)` is monotone and tends to
zero. Then `Y = p(t)/(1 + 2z)`, `t = (z - 3)/(z + 3)`, `p` a polynomial: the residual times `(7 + 5t)²` is a polynomial in `t`, small on
each of 32 pieces of `[-1, 1]` (`ratio_near`).
-/
module

public import Mathri.Special.GammaInc.Piece
public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.Special.Gelu.Real
import Mathri.Real.Erfcx
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Mathri.Real Filter Topology Set

private theorem one_side {Y Y' : ℝ → ℝ} {δ B s : ℝ} (hd : ∀ z, 0 ≤ z → HasDerivAt Y (Y' z) z) (hB : ∀ z, 0 ≤ z → |Y z| ≤ B)
    (hs : |s| = 1) (hr : ∀ z, 0 ≤ z → 0 ≤ s * (Y' z - 2 * z * Y z + 2 / √Real.pi) + δ * (2 / √Real.pi)) {z : ℝ} (hz : 0 ≤ z) :
    s * (Y z - erfcx z) ≤ δ * erfcx z := by
  set F : ℝ → ℝ := fun z => Real.exp (-z ^ 2) * (s * (Y z - erfcx z) - δ * erfcx z) with hF
  have dF : ∀ t, 0 ≤ t → HasDerivAt F (Real.exp (-t ^ 2) * (s * (Y' t - 2 * t * Y t + 2 / √Real.pi) + δ * (2 / √Real.pi))) t := fun t ht => by
    have e : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) (Real.exp (-t ^ 2) * (-(2 * t))) t := by
      have h := ((hasDerivAt_pow 2 t).neg).exp
      simpa using h
    refine (e.mul ((((hd t ht).sub (hasDerivAt_erfcx t)).const_mul s).sub ((hasDerivAt_erfcx t).const_mul δ))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have mono : MonotoneOn F (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht => (dF t ht).continuousAt.continuousWithinAt)
    (fun t ht => by rw [interior_Ici] at ht; exact (dF t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht
      rw [(dF t (le_of_lt ht)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (hr t (le_of_lt ht)))
  have e0 : erfcx 0 = 1 := by rw [erfcx, show erfc 0 = 1 by unfold erfc; rw [erf_zero]; ring]; simp
  have lim : Tendsto F atTop (𝓝 0) := by
    have l1 : Tendsto (fun t : ℝ => Real.exp (-t ^ 2) * (B + 1 + |δ|)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero))).mul_const (B + 1 + |δ|)
      rw [zero_mul] at h
      exact h
    refine squeeze_zero_norm' ?_ l1
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs, hF]
    dsimp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have p := erfcx_pos t
    have le1 : erfcx t ≤ 1 := by rw [← e0]; exact Gelu.erfcx_anti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hs, one_mul]
      refine (abs_sub _ _).trans (add_le_add (hB t ht) ?_)
      rw [abs_of_pos p]; exact le1
    · rw [abs_mul, abs_of_pos p]; exact mul_le_of_le_one_right (abs_nonneg _) le1
  have h : F z ≤ 0 := ge_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop z] with t ht
    exact mono (mem_Ici.2 hz) (mem_Ici.2 (hz.trans ht)) ht)
  have := nonpos_of_mul_nonpos_right h (Real.exp_pos (-z ^ 2))
  linarith only [this]

/-- **`erfcx` from the residual.** -/
theorem near_erfcx {Y Y' : ℝ → ℝ} {δ B : ℝ} (hd : ∀ z, 0 ≤ z → HasDerivAt Y (Y' z) z) (hB : ∀ z, 0 ≤ z → |Y z| ≤ B)
    (hr : ∀ z, 0 ≤ z → |Y' z - 2 * z * Y z + 2 / √Real.pi| ≤ δ * (2 / √Real.pi)) {z : ℝ} (hz : 0 ≤ z) :
    |Y z - erfcx z| ≤ δ * erfcx z := by
  have h1 := one_side (δ := δ) (s := 1) hd hB abs_one (fun t ht => by have := (abs_le.1 (hr t ht)).1; linarith only [this]) hz
  have h2 := one_side (δ := δ) (s := -1) hd hB (by rw [abs_neg, abs_one]) (fun t ht => by have := (abs_le.1 (hr t ht)).2; linarith only [this]) hz
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-! ## The rational function -/

/-- `2/√π` to `2^-50`. -/
def c2pi : ℚ := 1270441999115995 / 2 ^ 50

theorem c2pi_near : |2 / √Real.pi - (c2pi : ℝ)| ≤ 1 / 2 ^ 48 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have p : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have a1 : (c2pi : ℝ) - 1 / 2 ^ 48 ≤ 2 / √Real.pi := by
    rw [le_div_iff₀ p, ← le_div_iff₀' (by unfold c2pi; push_cast; norm_num)]
    rw [Real.sqrt_le_left (by unfold c2pi; push_cast; norm_num)]
    refine h2.le.trans ?_
    unfold c2pi; push_cast; norm_num
  have a2 : 2 / √Real.pi ≤ (c2pi : ℝ) + 1 / 2 ^ 48 := by
    rw [div_le_iff₀ p, ← div_le_iff₀' (by unfold c2pi; push_cast; norm_num)]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h1.le)
    unfold c2pi; push_cast; norm_num
  rw [abs_le]; constructor <;> linarith only [a1, a2]

/-- `(7 + 5t)²` times the residual of `p(t)/(1 + 2z)`. -/
def ecN (p : List ℚ) : List ℚ :=
  padd (pmul (psmul (1 / 6) [1, -2, 1]) (padd (pmul [7, -2, -5] (pder p)) (psmul (-12) p)))
    (padd (psmul (-6) (pmul [7, 12, 5] p)) (psmul c2pi [49, 70, 25]))

/-- On the piece `i` of 32, `ecN` is within `δ(7 + 5t)²`. -/
def ecOK (p : List ℚ) (δ : ℚ) (i : ℕ) : Bool :=
  let c : ℚ := (2 * i + 1) / 32 - 1
  decide (pabs (pshift (ecN p) c) (1 / 32) ≤ δ * (7 + 5 * (c - 1 / 32)) ^ 2)

private theorem pick {t : ℝ} (h0 : -1 ≤ t) (h1 : t < 1) : ∃ i : ℕ, i < 32 ∧ |t - ((2 * i + 1) / 32 - 1)| ≤ 1 / 32 := by
  have h : 0 ≤ (t + 1) * 16 := by linarith only [h0]
  refine ⟨⌊(t + 1) * 16⌋₊, (Nat.floor_lt h).2 (by push_cast; linarith only [h1]), ?_⟩
  have a := Nat.floor_le h
  have b := Nat.lt_floor_add_one ((t + 1) * 16)
  rw [abs_le]; constructor <;> linarith only [a, b]

/-- `(z - 3)/(z + 3)`. -/
noncomputable def ecT (z : ℝ) : ℝ := (z - 3) / (z + 3)

theorem ecT_mem {z : ℝ} (hz : 0 ≤ z) : -1 ≤ ecT z ∧ ecT z < 1 := by
  have h : 0 < z + 3 := by linarith only [hz]
  unfold ecT
  rw [le_div_iff₀ h, div_lt_one h]
  constructor <;> linarith only [hz]

private theorem res_alg {u W : ℝ} (a b v C : ℝ) (hu : u ≠ 0) (hW : W ≠ 0) :
    (a * (6 / (6 / u) ^ 2) * (W / u) - b * 2) / (W / u) ^ 2 - 2 * (3 * v / u) * (b / (W / u)) + C =
      (u ^ 2 / 6 * (u * W * a - 12 * b) - 6 * v * W * b + C * W ^ 2) / W ^ 2 := by
  field_simp; ring

/-- **`p(t)/(1 + 2z)` within `δ·erfcx z` of `erfcx z`.** -/
theorem ratio_near {p : List ℚ} {δ : ℚ} (h : (List.range 32).all (ecOK p δ) = true) {z : ℝ} (hz : 0 ≤ z) :
    |pv p (ecT z) / (1 + 2 * z) - erfcx z| ≤ ((δ : ℝ) + 1 / 2 ^ 48) * erfcx z := by
  have d1 : ∀ y : ℝ, 0 ≤ y → 0 < y + 3 := fun y hy => by linarith only [hy]
  have d2 : ∀ y : ℝ, 0 ≤ y → 0 < 1 + 2 * y := fun y hy => by linarith only [hy]
  have hT : ∀ y, 0 ≤ y → HasDerivAt ecT (6 / (y + 3) ^ 2) y := fun y hy => by
    refine (((hasDerivAt_id y).sub_const 3).div ((hasDerivAt_id y).add_const 3) (d1 y hy).ne').congr_deriv ?_
    simp only [id]; ring
  refine near_erfcx (Y := fun y => pv p (ecT y) / (1 + 2 * y)) (B := pabs p 1)
    (Y' := fun y => (pv (pder p) (ecT y) * (6 / (y + 3) ^ 2) * (1 + 2 * y) - pv p (ecT y) * 2) / (1 + 2 * y) ^ 2) ?_ ?_ ?_ hz
  · intro y hy
    have a := (hasDerivAt_pv p (ecT y)).comp y (hT y hy)
    have b := ((hasDerivAt_id y).const_mul (2 : ℝ)).const_add 1
    refine (a.div b (d2 y hy).ne').congr_deriv ?_
    simp only [id, Function.comp_apply]; ring
  · intro y hy
    have m := ecT_mem hy
    have a := abs_pv_le (r := 1) (s := ecT y) (by push_cast; exact abs_le.2 ⟨m.1, m.2.le⟩) p
    rw [abs_div, abs_of_pos (d2 y hy)]
    exact (div_le_self (abs_nonneg _) (by linarith only [hy])).trans a
  · intro y hy
    obtain ⟨m0, m1⟩ := ecT_mem hy
    obtain ⟨i, hi, hc⟩ := pick m0 m1
    have k := of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 hi))
    have k' := (Rat.cast_le (K := ℝ)).2 k
    have q := abs_pv_le (r := 1 / 32) (s := ecT y - ((2 * i + 1) / 32 - 1)) (by push_cast; exact hc)
      (pshift (ecN p) ((2 * i + 1) / 32 - 1))
    rw [pv_pshift] at q
    push_cast at q k'
    rw [add_sub_cancel] at q
    set t := ecT y with ht
    have y3 := d1 y hy
    have w : 0 < 7 + 5 * t := by linarith only [m0]
    have ey : y * (1 - t) = 3 * (1 + t) := by rw [ht, ecT]; field_simp; ring
    have t1 : 0 < 1 - t := by linarith only [m1]
    have hy' : y = 3 * (1 + t) / (1 - t) := by rw [eq_div_iff t1.ne', ey]
    have e : (pv (pder p) t * (6 / (y + 3) ^ 2) * (1 + 2 * y) - pv p t * 2) / (1 + 2 * y) ^ 2 - 2 * y * (pv p t / (1 + 2 * y)) + (c2pi : ℝ) =
        pv (ecN p) t / (7 + 5 * t) ^ 2 := by
      have e1 : 1 + 2 * y = (7 + 5 * t) / (1 - t) := by rw [hy']; field_simp; ring
      have e2 : y + 3 = 6 / (1 - t) := by rw [hy']; field_simp; ring
      rw [e1, e2, hy']
      simp only [ecN, pv_padd, pv_pmul, pv_psmul, pv_cons, pv_nil]
      push_cast
      have w' := w.ne'
      have t1' := t1.ne'
      generalize pv (pder p) t = a
      generalize pv p t = b
      rw [res_alg _ _ _ _ t1' w']
      congr 1
      ring
    have lo : (7 + 5 * ((2 * (i : ℝ) + 1) / 32 - 1 - 1 / 32)) ^ 2 ≤ (7 + 5 * t) ^ 2 := by
      have := (abs_le.1 hc).1
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      exact pow_le_pow_left₀ (by linarith only [i0]) (by linarith only [this]) 2
    have p0 := pabs_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 32) (pshift (ecN p) ((2 * i + 1) / 32 - 1))
    have lp : 0 < (7 + 5 * ((2 * (i : ℝ) + 1) / 32 - 1 - 1 / 32)) ^ 2 := by
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      exact pow_pos (by linarith only [i0]) 2
    have p0' := (Rat.cast_le (K := ℝ)).2 p0
    push_cast at p0'
    have δ0 : (0 : ℝ) ≤ δ := nonneg_of_mul_nonneg_left (p0'.trans k') lp
    have f : |pv (ecN p) t / (7 + 5 * t) ^ 2| ≤ (δ : ℝ) := by
      rw [abs_div, abs_of_pos (pow_pos w 2), div_le_iff₀ (pow_pos w 2)]
      exact (q.trans k').trans (mul_le_mul_of_nonneg_left lo δ0)
    have g := c2pi_near
    have g1 : 1 ≤ 2 / √Real.pi := by
      have := (abs_le.1 g).1
      unfold c2pi at this; push_cast at this; norm_num at this ⊢; linarith only [this]
    rw [← sub_add_cancel (2 / √Real.pi) (c2pi : ℝ), add_comm (2 / √Real.pi - (c2pi : ℝ)), ← add_assoc, e, add_comm (c2pi : ℝ), sub_add_cancel]
    refine (abs_add_le _ _).trans ((add_le_add f g).trans ?_)
    exact le_mul_of_one_le_right (by positivity) g1

end Mathri.Special.GammaInc
