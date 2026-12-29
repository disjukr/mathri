/-
**`powm1f` within one ulp** (`powm1Fn_spec`), around a binary64 `log` within `2^3` ulp and a binary64 `expm1`
within `2^17`, with no axiom.
-/
module

public import Mathri.Special.Powm1.F32.P0.Ker
import Mathri.Special.F32.RndClose
import Mathri.Pow.F32.Shell
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Powm1.F32

open Mathri.F32 Mathri.F32.Pair FloatLib.Floats Mathri.Pow
open Mathri.F64 (extF rndF d64 Fin64)

set_option exponentiation.threshold 2000

private theorem max_lt : max32 < 2 ^ 199 := by rw [max32]; norm_num

private theorem ulp_nonneg (v : ℝ) : 0 ≤ ulp v := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge v)

private theorem t300 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 / 4 := by
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) (by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))

variable {e l : Binary64 → Binary64}

/-- `|x|^y - 1`, rounded. -/
private theorem pos_ok (he : Mathri.Expm1.Expm1Spec64 e 17) (hl : Mathri.Log.LogSpec64 l 3) {a y : Binary32}
    (fa : Fin32 a) (fy : Fin32 y) (ha : 0 < val a) :
    Close32 (rndF (ker e l a y)) (val a ^ val y - 1) 0 := by
  rcases ker_close he hl fa fy ha with ⟨f, h⟩ | ⟨h, h2⟩
  · refine F64.rnd_close f (h.trans ?_)
    have := abs_nonneg (val a ^ val y - 1)
    have q : (0 : ℝ) < 1 / 2 ^ 200 := by positivity
    linarith only [this, t300, q]
  · right
    have h0 : (0 : ℝ) < val a ^ val y - 1 := lt_of_lt_of_le (by positivity) h2
    rw [h, infOf32, ite_eq_right (not_lt.2 h0.le)]
    refine ⟨by decide, ?_⟩
    rw [abs_of_pos h0, zpow_zero, one_mul]
    have := ulp_nonneg (val a ^ val y - 1)
    have m := max_lt
    linarith only [this, m, h2, show (2 : ℝ) ^ 199 ≤ 2 ^ 200 by norm_num]

/-- `-|x|^y - 1`, rounded. -/
private theorem neg_ok (he : Mathri.Expm1.Expm1Spec64 e 17) (hl : Mathri.Log.LogSpec64 l 3) {a y : Binary32}
    (fa : Fin32 a) (fy : Fin32 y) (ha : 0 < val a) :
    Close32 (rndF (d64 wm2 - (if decide (ker e l a y < d64 wBig) then ker e l a y else d64 wBig)))
      (-(val a ^ val y) - 1) 0 := by
  obtain ⟨f2, v2⟩ := F64.of_decodes (w := wm2) (q := -2) (by decide +kernel)
  obtain ⟨fB, vB⟩ := F64.of_decodes (w := wBig) (q := 2 ^ 200) (by decide +kernel)
  push_cast at v2 vB
  have hp : 0 < val a ^ val y := Real.rpow_pos_of_pos ha _
  -- far above the range
  have big : 2 ^ 199 ≤ val a ^ val y → Close32 (rndF (d64 wm2 - d64 wBig)) (-(val a ^ val y) - 1) 0 := by
    intro h
    right
    rw [infOf32, ite_eq_left (by linarith only [hp])]
    refine ⟨by decide +kernel, ?_⟩
    rw [abs_of_neg (by linarith only [hp]), zpow_zero, one_mul]
    have := ulp_nonneg (-(val a ^ val y) - 1)
    have m := max_lt
    linarith only [this, m, h]
  have hk := ker_close he hl fa fy ha
  generalize ker e l a y = E at hk ⊢
  generalize val a ^ val y = P at *
  rcases hk with ⟨f, h⟩ | ⟨h, h2⟩
  · have b := abs_le.1 h
    have q3 := t300
    have q0 : (0 : ℝ) < 1 / 2 ^ 200 := by positivity
    have q2 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
    generalize (1 : ℝ) / 2 ^ 300 = z at *
    by_cases hc : E < d64 wBig
    · rw [ite_eq_left (decide_eq_true hc)]
      have hc' := (F64.lt_iff f fB).1 hc
      rw [vB] at hc'
      have a1 : |P - 1| ≤ P + 1 := by rw [abs_le]; constructor <;> linarith only [hp]
      have sz : |F64.val (d64 wm2) - F64.val E| ≤ 2 ^ (1023 : ℤ) := by
        have : (2 : ℝ) ^ 201 ≤ 2 ^ (1023 : ℤ) := by
          rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        refine le_trans ?_ this
        have e1 : (2 : ℝ) ^ 201 = 2 * 2 ^ 200 := by norm_num
        have e2 : (8 : ℝ) ≤ 2 ^ 200 := by norm_num
        rw [v2, e1]
        generalize (2 : ℝ) ^ 200 = B at *
        rw [abs_le]; constructor <;> linarith only [b.1, hc', a1, hp, q3, q2, e2, q0]
      have fS := F64.sub_fin f2 f sz
      refine F64.rnd_close fS ?_
      have r := F64.rn_err (F64.val (d64 wm2) - F64.val E)
      rw [← F64.sub_val fS, v2] at r
      have k := abs_sub_le (F64.val (d64 wm2 - E)) (-2 - F64.val E) (-P - 1)
      rw [show -2 - F64.val E - (-P - 1) = -(F64.val E - (P - 1)) by ring, abs_neg] at k
      have s := abs_sub_abs_le_abs_sub (-2 - F64.val E) (-P - 1)
      rw [show -2 - F64.val E - (-P - 1) = -(F64.val E - (P - 1)) by ring, abs_neg] at s
      have a2 : |-P - 1| = P + 1 := by rw [abs_of_neg (by linarith only [hp])]; ring
      rw [a2] at s ⊢
      have w' : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 := by norm_num
      generalize (1 : ℝ) / 2 ^ 200 = w at *
      linarith only [r, k, s, h, a1, q3, q0, hp, w']
    · rw [ite_eq_right (fun h => hc (of_decide_eq_true h))]
      refine big ?_
      have hc' := not_lt.1 (fun h => hc ((F64.lt_iff f fB).2 h))
      rw [vB] at hc'
      have a1 : |P - 1| ≤ P + 1 := by rw [abs_le]; constructor <;> linarith only [hp]
      linarith only [hc', b.2, a1, q3, q2, q0, show (2 : ℝ) ^ 200 = 2 * 2 ^ 199 by norm_num,
        show (100 : ℝ) ≤ 2 ^ 199 by norm_num]
  · subst h
    rw [ite_eq_right (by decide +kernel)]
    refine big ?_
    linarith only [h2, show (2 : ℝ) ^ 199 ≤ 2 ^ 200 by norm_num]

/-- `u - 1 < 0x7f7fffff` on words: from 1 to the largest finite value. -/
private theorem rangeW (u : BitVec 32) :
    (u - 1#32).toNat < (0x7f7fffff#32).toNat ↔ 1 ≤ u.toNat ∧ u.toNat < 0x7f800000 := by
  rw [BitVec.toNat_sub, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl, show (1#32).toNat = 1 from rfl]
  have := u.isLt; omega

/-- `|x|` finite and nonzero, by its word. -/
private theorem wAbs_range (x : Binary32) :
    (wAbs x - 1#32).toNat < (0x7f7fffff#32).toNat ↔ Fin32 x ∧ val x ≠ 0 := by
  rw [rangeW, fin_iff_wAbs, wAbs_toNat]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun h0 => ?_⟩
    have := word_zero (fin_of_magword h2) h0; omega
  · rintro ⟨h1, h2⟩
    have := word_nonzero (fin_of_magword h1) h2; exact ⟨by omega, h1⟩

/-- `x > 0` finite, by its word. -/
private theorem wd_range (x : Binary32) :
    (wd x - 1#32).toNat < (0x7f7fffff#32).toNat ↔ Fin32 x ∧ 0 < val x := by
  rw [rangeW, wd_toNat]
  have hB := bits32_lt x
  constructor
  · rintro ⟨h1, h2⟩
    have f : Fin32 x := fin_of_magword (by omega)
    have n0 : val x ≠ 0 := fun h0 => by have := word_zero f h0; omega
    refine ⟨f, lt_of_le_of_ne ?_ n0.symm⟩
    by_contra hc
    have := neg_word f (not_le.1 hc); omega
  · rintro ⟨h1, h2⟩
    have a := pos_word h1 h2
    have b := word_fin h1
    have c := word_nonzero h1 h2.ne'
    omega

/-- **`powm1f` within one ulp.** -/
theorem powm1F_spec (he : Mathri.Expm1.Expm1Spec64 e 17) (hl : Mathri.Log.LogSpec64 l 3) :
    Powm1Spec32 (powm1F e l) 0 := by
  classical
  have hE := powfG_ends noMag
  constructor
  · intro x y hd
    have hs := powR_sign hd.2.2.1 hd.2.2.2
    obtain ⟨fx, fy, hx0, hdom⟩ := hd
    unfold powm1F
    by_cases hy : val y = 0
    · -- `y = 0`: C's `pow` is 1
      rw [ite_eq_right (fun h => ((wAbs_range y).1 (of_decide_eq_true h)).2 hy)]
      unfold cold
      rw [hE.1 x y ⟨fy, hy⟩, powm1R, hy, powR, Real.rpow_zero, sub_self]
      have : (ExecFloat.Binary.ofNatBits pw32.one : Binary32) - one32 = zero32 := by decide
      rw [this]
      left
      obtain ⟨f0, v0⟩ := of_toRat32' (v := zero32) (q := 0) (by decide +kernel)
      refine ⟨f0, ?_⟩
      rw [v0, Rat.cast_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (ulp_nonneg 0)
    rw [ite_eq_left (decide_eq_true ((wAbs_range y).2 ⟨fy, hy⟩))]
    by_cases hx : 0 < val x
    · rw [ite_eq_left (decide_eq_true ((wd_range x).2 ⟨fx, hx⟩))]
      exact pos_ok he hl fx fy hx
    · have hn : val x < 0 := lt_of_le_of_ne (not_lt.1 hx) hx0
      have hi := hdom.resolve_left hx
      rw [ite_eq_right (fun h => hx ((wd_range x).1 (of_decide_eq_true h)).2),
        ite_eq_left (decide_eq_true ((wAbs_range x).2 ⟨fx, hx0⟩))]
      unfold neg
      have hw := wAbs_toNat y
      rw [yNotIntW_eq, (isInt_val_iff fy hy _ hw).2 hi, ite_eq_left rfl, ite_eq_right (by decide)]
      have ha : val (-x) = |val x| := by rw [val_neg fx, abs_of_neg hn]
      have hp : 0 < val (-x) := by rw [val_neg fx]; linarith only [hn]
      rw [powm1R, hs]
      by_cases ho : IsOddInt (val y)
      · rw [ite_eq_left ((isOddInt_val_iff fy hy _ hw).2 ho), ite_eq_left (show val x < 0 ∧ IsOddInt (val y) from ⟨hn, ho⟩), neg_one_mul, ← ha]
        exact neg_ok he hl (neg_fin fx) fy hp
      · rw [ite_eq_right (fun h => ho ((isOddInt_val_iff fy hy _ hw).1 h)), ite_eq_right (fun h : val x < 0 ∧ IsOddInt (val y) => ho h.2),
          one_mul, ← ha]
        exact pos_ok he hl (neg_fin fx) fy hp
  · refine ⟨powfG noMag, hE, fun x y hd => ?_⟩
    unfold powm1F
    split_ifs with h1 h2 h3
    · exfalso
      obtain ⟨fy, -⟩ := (wAbs_range y).1 (of_decide_eq_true h1)
      obtain ⟨fx, hx⟩ := (wd_range x).1 (of_decide_eq_true h2)
      exact hd ⟨fx, fy, hx.ne', .inl hx⟩
    · obtain ⟨fy, hy⟩ := (wAbs_range y).1 (of_decide_eq_true h1)
      obtain ⟨fx, hx⟩ := (wAbs_range x).1 (of_decide_eq_true h3)
      have hi : ¬ yIntW (wAbs y) = true := fun h =>
        hd ⟨fx, fy, hx, .inr ((isInt_val_iff fy hy _ (wAbs_toNat y)).1 h)⟩
      unfold neg
      rw [yNotIntW_eq, ite_eq_right hi, ite_eq_left rfl]; rfl
    · rfl
    · rfl

theorem powm1Fn_spec (sfx : String) {e l : IR.Fn1D} (he : Mathri.Expm1.Expm1Spec64 e.run 17)
    (hl : Mathri.Log.LogSpec64 l.run 3) (name : String) : Powm1Spec32 (powm1Fn sfx e l name).run 0 := by
  rw [show (powm1Fn sfx e l name).run = powm1F e.run l.run from funext₂ (powm1Fn_run sfx e l name)]
  exact powm1F_spec he hl

end Mathri.Special.Powm1.F32
