/-
The special arms of `csinhf` and `ccoshf` (`Mathri.Complex.Sinh.F32.Core`): their values, case by case, and
the products of infinities and zeros in them.
-/
module

public import Mathri.Complex.Sinh.F32.Core
import Mathri.F64.Exact
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF inf64 ninf64 zero64)

section

variable (s c : Fn1D)

theorem ext_zero_cases {z : Binary32} (hz : Zero32 z) :
    (extF z = zero64 ∨ extF z = nzero64) ∧ rndF (extF z) = z ∧ cutF (extF z) = extF z := by
  rcases eq_zero32 hz.1 hz.2 with rfl | rfl
  · exact ⟨.inl ext_zero.1, by rw [ext_zero.1]; exact rnd_zero.1, by rw [ext_zero.1]; decide⟩
  · exact ⟨.inr ext_zero.2, by rw [ext_zero.2]; exact rnd_zero.2, by rw [ext_zero.2]; decide⟩

theorem fin_ext_zero {z : Binary32} (hz : Zero32 z) : Fin64 (extF z) ∧ val (extF z) = 0 := by
  obtain ⟨f, v⟩ := F64.ext_spec hz.1
  exact ⟨f, v.trans hz.2⟩

/-- The environment of `y`'s special arm: `y - y` is bound. -/
def env3 (x y : Binary32) : Env [.f32, .f32, .f32] := .cons (t := .f32) (y - y) (env x y)

/-- The values of the special arms. -/
theorem special_ev (E : Exp [.f32, .f32] (.tup [.f32, .f32])) (x y : Binary32)
    (A B D : Binary32 × Binary32) (a b d : Exp [.f32, .f32] (.tup [.f32, .f32]))
    (hE : E = .ite (isFinE (v# 0)) (.ite (isZeroE (v# 0)) a b) d)
    (ha : ev x y a = A) (hb : ev x y b = B) (hd : ev x y d = D) :
    (Zero32 y → ev x y E = A) ∧ (F32.Fin32 y → F32.val y ≠ 0 → ev x y E = B) ∧
      (¬ F32.Fin32 y → ev x y E = D) := by
  subst hE ha hb hd
  have h1 := isFinE_iff (ρ := env x y) (v# 0)
  have h2 := isZeroE_iff (ρ := env x y) (v# 0)
  rw [ite_ev, ite_ev]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [ite_eq_left (h1.2 h.1), ite_eq_left (h2.2 h)]
  · rw [ite_eq_left (h1.2 h), ite_eq_right (fun hc => h' (h2.1 hc).2)]
  · rw [ite_eq_right (fun hc => h (h1.1 hc))]

open Classical in
theorem sinhSpecial_ev (x y : Binary32) :
    (Zero32 y → ev x y (sinhSpecial s c) = (x, y)) ∧
    (F32.Fin32 y → F32.val y ≠ 0 → ev x y (sinhSpecial s c) =
      (rndF (extF x * c.run (extF y)), rndF (extF x * extF x * s.run (extF y)))) ∧
    (¬ F32.Fin32 y → ev x y (sinhSpecial s c) =
      (if Zero32 x then x else if F32.Fin32 x then y - y else x, y - y)) := by
  refine special_ev _ x y _ _ _ _ _ _ rfl rfl rfl ?_
  have h1 := isFinE_iff (ρ := env3 x y) (v# 2)
  have h2 := isZeroE_iff (ρ := env3 x y) (v# 2)
  change (if (isZeroE (v# 2)).eval (env3 x y) = true then x else
    if (isFinE (v# 2)).eval (env3 x y) = true then y - y else x,
    y - y) = _
  exact congrArg (·, y - y) (if_congr h2 rfl (if_congr h1 rfl rfl))

open Classical in
theorem coshSpecial_ev (x y : Binary32) :
    (Zero32 y → ev x y (coshSpecial s c) =
      (x * x, if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then -y else y)) ∧
    (F32.Fin32 y → F32.val y ≠ 0 → ev x y (coshSpecial s c) =
      (rndF (extF x * extF x * c.run (extF y)), rndF (extF x * s.run (extF y)))) ∧
    (¬ F32.Fin32 y → ev x y (coshSpecial s c) =
      (if F32.Fin32 x then y - y else x * x, if Zero32 x then x else y - y)) := by
  refine special_ev _ x y _ _ _ _ _ _ rfl ?_ rfl ?_
  · have h1 := isNegE_iff (ρ := env x y) (v# 1)
    change (x * x, if (isNegE (v# 1)).eval (env x y) = true then -y else y) = _
    exact congrArg (x * x, ·) (if_congr h1 rfl rfl)
  have h1 := isFinE_iff (ρ := env3 x y) (v# 2)
  have h2 := isZeroE_iff (ρ := env3 x y) (v# 2)
  change (if (isFinE (v# 2)).eval (env3 x y) = true then y - y else
    x * x, if (isZeroE (v# 2)).eval (env3 x y) = true then x else
    y - y) = _
  exact congrArg₂ Prod.mk (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)

theorem uu_lt_one : uu < 1 := by rw [uu_eq]; norm_num

/-- The binary64 sine and cosine of a nonzero `y`: finite, nonzero, of the sign of the value. -/
theorem sc_ne {G k : ℝ} {w : Binary64} (h : Rel w G k) (hk : k < 1) (h0 : G ≠ 0) :
    val w ≠ 0 ∧ (val w < 0 ↔ G < 0) := by
  have h2 := h.2
  have hk0 : k * |G| < |G| := mul_lt_of_lt_one_left (abs_pos.2 h0) hk
  rcases lt_or_gt_of_ne h0 with hG | hG
  · rw [abs_of_neg hG] at h2 hk0
    have : val w < 0 := by linarith only [(abs_le.1 h2).2, hG, hk0]
    exact ⟨this.ne, iff_of_true this hG⟩
  · rw [abs_of_pos hG] at h2 hk0
    have : 0 < val w := by linarith only [(abs_le.1 h2).1, hG, hk0]
    exact ⟨this.ne', iff_of_false (not_lt.2 this.le) (not_lt.2 hG.le)⟩

/-- An infinity times a value of the sign of `G`, rounded. -/
theorem inf_part {G k : ℝ} {w : Binary64} (h : Rel w G k) (hk : k < 1) (h0 : G ≠ 0) :
    rndF (inf64 * w) = infOf32 G ∧ rndF (ninf64 * w) = infOf32 (-G) := by
  obtain ⟨h1, h2⟩ := sc_ne h hk h0
  obtain ⟨e1, e2⟩ := inf_mul h.1 h1
  rw [e1, e2, rnd_infOf, rnd_infOf]
  refine ⟨infOf32_congr h2, infOf32_congr ?_⟩
  have h3 : val w < 0 ∨ 0 < val w := lt_or_gt_of_ne h1
  have h4 : G < 0 ∨ 0 < G := lt_or_gt_of_ne h0
  constructor <;> intro hh
  · rcases h4 with h4 | h4
    · linarith only [h2.2 h4, hh]
    · linarith only [h4]
  · rcases h3 with h3 | h3
    · linarith only [h2.1 h3, hh]
    · linarith only [h3]

theorem not_zero_of_not_fin {x : Binary32} (h : ¬ F32.Fin32 x) : ¬ Zero32 x :=
  fun h' => h h'.1

theorem ext_sq_inf {x : Binary32} (h : Inf32 x) : extF x * extF x = inf64 := by
  rcases h with rfl | rfl
  · rw [ext_inf.1]; exact inf_sq.1
  · rw [ext_inf.2]; exact inf_sq.2

theorem neg_zero32 : -F32.zero32 = nzero32 ∧ -nzero32 = F32.zero32 := by decide

theorem zero32_spec : Zero32 F32.zero32 ∧ Zero32 nzero32 := by
  have h1 : F32.Fin32 F32.zero32 := by decide
  have h2 : F32.Fin32 nzero32 := by decide
  exact ⟨⟨h1, (F32.val_word_sign _ h1).2.2.2 (by decide)⟩,
    ⟨h2, (F32.val_word_sign _ h2).2.2.2 (by decide)⟩⟩

/-- `1·1`, rounded twice. -/
theorem one_part {a b : Binary64} (ha : Fin64 a ∧ val a = 1) (hb : Fin64 b ∧ val b = 1) :
    F32.Fin32 (rndF (a * b)) ∧ F32.val (rndF (a * b)) = 1 := by
  have h1 : val a * val b = 1 := by rw [ha.2, hb.2, one_mul]
  have f := F64.mul_fin ha.1 hb.1 (by rw [h1, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
  have v : val (a * b) = 1 := by
    rw [F64.mul_exact f (by rw [h1]; exact F64.onGrid_one), h1]
  obtain ⟨g, w⟩ := F64.rnd_spec f (by rw [v, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
  refine ⟨g, ?_⟩
  rw [w, v]
  exact F32.roundAt_of_onGrid ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

end

/-! ## The special values of a program, from its arms -/

open Classical in
/-- `csinhf`'s special values: of the main arm only its values at zero matter, and of `sin y` and
`cos y` only their signs. -/
theorem csinhf_ends_of {f : Binary32 → Binary32 → Binary32 × Binary32} {S C : Binary32 → Binary64}
    {k : ℝ} (hk : k < 1)
    (hS : ∀ y, F32.Fin32 y → Rel (S y) (Real.sin (F32.val y)) k)
    (hC : ∀ y, F32.Fin32 y → Rel (C y) (Real.cos (F32.val y)) k)
    (hsin : ∀ y, F32.Fin32 y → F32.val y ≠ 0 → Real.sin (F32.val y) ≠ 0)
    (hcos : ∀ y, F32.Fin32 y → Real.cos (F32.val y) ≠ 0)
    (hmain : ∀ x y, F32.Fin32 x → Zero32 y → (f x y).2 = y ∧ (Zero32 x → (f x y).1 = x))
    (hA : ∀ x y, ¬ F32.Fin32 x → Zero32 y → f x y = (x, y))
    (hB : ∀ x y, ¬ F32.Fin32 x → F32.Fin32 y → F32.val y ≠ 0 →
      f x y = (rndF (extF x * C y), rndF (extF x * extF x * S y)))
    (hD : ∀ x y, ¬ F32.Fin32 y →
      f x y = (if Zero32 x then x else if F32.Fin32 x then y - y else x, y - y)) :
    CsinhEnds32 f := by
  refine ⟨fun x y hy => ?_, fun y hy h0 => ?_, fun x y hy => ?_, fun x y hx hy => ?_⟩
  · by_cases hx : F32.Fin32 x
    · obtain ⟨m1, m2⟩ := hmain x y hx hy
      refine ⟨m1, ?_, fun hn => absurd hx (F32.nan_not_fin hn)⟩
      rintro (h | h)
      · exact m2 h
      · exact absurd hx (not_fin_inf32 h)
    · rw [hA x y hx hy]
      exact ⟨rfl, fun _ => rfl, id⟩
  · have hc := inf_part (hC y hy) hk (hcos y hy)
    have hs := inf_part (hS y hy) hk (hsin y hy h0)
    constructor
    · rw [hB _ y (by decide) hy h0, ext_sq_inf (.inl rfl), ext_inf.1, hc.1, hs.1]
    · rw [hB _ y (by decide) hy h0, ext_sq_inf (.inr rfl), ext_inf.2, hc.2, hs.1]
  · rw [hD x y hy]
    refine ⟨nan_self_sub32 hy, ?_, fun hx h0 => ?_⟩
    · rintro (h | h)
      · exact ite_eq_left h
      · exact (ite_eq_right (not_zero_of_not_fin (not_fin_inf32 h))).trans (ite_eq_right (not_fin_inf32 h))
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2), ite_eq_left hx]; exact nan_self_sub32 hy
  · have hf := F32.nan_not_fin hx
    by_cases hy' : F32.Fin32 y
    · rw [hB x y hf hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_rnd (nan_mul (.inl (nan_ext hx))),
        nan_rnd (nan_mul (.inl (nan_mul (.inl (nan_ext hx)))))⟩
    · rw [hD x y hy']
      refine ⟨?_, nan_self_sub32 hy'⟩
      show NaN32 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin hf), ite_eq_right hf]; exact hx

open Classical in
/-- `ccoshf`'s special values, as `csinhf_ends_of`. -/
theorem ccoshf_ends_of {f : Binary32 → Binary32 → Binary32 × Binary32} {S C : Binary32 → Binary64}
    {k : ℝ} (hk : k < 1)
    (hS : ∀ y, F32.Fin32 y → Rel (S y) (Real.sin (F32.val y)) k)
    (hC : ∀ y, F32.Fin32 y → Rel (C y) (Real.cos (F32.val y)) k)
    (hsin : ∀ y, F32.Fin32 y → F32.val y ≠ 0 → Real.sin (F32.val y) ≠ 0)
    (hcos : ∀ y, F32.Fin32 y → Real.cos (F32.val y) ≠ 0)
    (hmain : ∀ x y, Zero32 x → Zero32 y →
      F32.Fin32 (f x y).1 ∧ F32.val (f x y).1 = 1 ∧ (f x y).2 = rndF (extF x * extF y))
    (hA : ∀ x y, ¬ F32.Fin32 x → Zero32 y →
      f x y = (x * x, if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then -y else y))
    (hB : ∀ x y, ¬ F32.Fin32 x → F32.Fin32 y → F32.val y ≠ 0 →
      f x y = (rndF (extF x * extF x * C y), rndF (extF x * S y)))
    (hD : ∀ x y, ¬ F32.Fin32 y →
      f x y = (if F32.Fin32 x then y - y else x * x, if Zero32 x then x else y - y)) :
    CcoshEnds32 f := by
  refine ⟨fun x y hy => ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩, fun y hy h0 => ?_,
    fun x y hy => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨g3, g4, g5⟩ := hmain x y hx hy
    refine ⟨g3, g4, ?_⟩
    rw [g5]
    rcases eq_zero32 hx.1 hx.2 with rfl | rfl <;> rcases eq_zero32 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [hA x y (not_fin_inf32 hx) hy]
    rcases hx with rfl | rfl <;> rcases eq_zero32 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [hA x y (F32.nan_not_fin hx) hy]
    refine ⟨nan_mul32 (.inl hx), ?_⟩
    show Zero32 (ite _ _ _)
    split_ifs
    · rcases eq_zero32 hy.1 hy.2 with rfl | rfl
      · rw [neg_zero32.1]; exact zero32_spec.2
      · rw [neg_zero32.2]; exact zero32_spec.1
    · exact hy
  · have hc := inf_part (hC y hy) hk (hcos y hy)
    have hs := inf_part (hS y hy) hk (hsin y hy h0)
    constructor
    · rw [hB _ y (by decide) hy h0, ext_sq_inf (.inl rfl), ext_inf.1, hc.1, hs.1]
    · rw [hB _ y (by decide) hy h0, ext_sq_inf (.inr rfl), ext_inf.2, hc.1, hs.2]
  · rw [hD x y hy]
    refine ⟨fun hx => ⟨?_, ite_eq_left hx⟩, fun hx => ⟨?_, ?_⟩, fun hx h0 => ⟨?_, ?_⟩⟩
    · show NaN32 (ite _ _ _)
      rw [ite_eq_left hx.1]; exact nan_self_sub32 hy
    · show ite _ _ _ = _
      rw [ite_eq_right (not_fin_inf32 hx)]
      rcases hx with rfl | rfl <;> decide
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin (not_fin_inf32 hx))]; exact nan_self_sub32 hy
    · show NaN32 (ite _ _ _)
      rw [ite_eq_left hx]; exact nan_self_sub32 hy
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2)]; exact nan_self_sub32 hy
  · have hf := F32.nan_not_fin hx
    by_cases hy' : F32.Fin32 y
    · rw [hB x y hf hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_rnd (nan_mul (.inl (nan_mul (.inl (nan_ext hx))))),
        nan_rnd (nan_mul (.inl (nan_ext hx)))⟩
    · rw [hD x y hy']
      constructor
      · show NaN32 (ite _ _ _)
        rw [ite_eq_right hf]; exact nan_mul32 (.inl hx)
      · show NaN32 (ite _ _ _)
        rw [ite_eq_right (not_zero_of_not_fin hf)]; exact nan_self_sub32 hy'

end Mathri.Complex.Sinh
