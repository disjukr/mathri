/-
**The regions cover everything** (`cover`): the program computes `V = I_x(a, b)`, not `1 - V`, by the fraction only where `Own a b x`
holds, its rule for the side with `1/1024` of slack for the rounding of the comparison. There, unless `a, b ≥ 8`, the fraction is within
`2^-26·V`, and for `a ≥ 1` within `5/4·2^-26·(1 - V)`, with `V ≤ 7·(1 - V)`: `1 - V` is computed as well from it. One of `Own a b x` and
`Own b a (1-x)` holds (`own_or`), whichever way the comparison goes within the slack.
-/
module

public import Mathri.Special.BetaincReg.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Numerics PE

private theorem lB1 : (bu bB 1 2 1).loss 28 = true := by decide +kernel
private theorem lB2 : (bu bB 2 4 1).loss 28 = true := by decide +kernel
private theorem lB3 : (bu bB 4 8 1).loss 28 = true := by decide +kernel
private theorem lB4 : (ub bB' 8 1 2).loss 5 = true := by decide +kernel
private theorem lB5 : (ub bB' 8 2 4).loss 12 = true := by decide +kernel
private theorem lB6 : (ub bB' 8 4 8).loss 12 = true := by decide +kernel
private theorem lC1 : (bb bC 1 4 0 1).loss 5 = true := by decide +kernel
private theorem lC2 : (ub bC 4 0 1).loss 5 = true := by decide +kernel
private theorem lD : (bb bD 1 4 0 1).loss 5 = true := by decide +kernel
private theorem lA : (uu bA 8 8).loss 5 = true := by decide +kernel

section
variable {a b x : ℝ}

private theorem par {a l h : ℝ} (h1 : l ≤ a) (h2 : a < h) : ∃ u, 0 ≤ u ∧ l + h * u = a * (1 + u) :=
  ⟨(a - l) / (h - a), div_nonneg (by linarith only [h1]) (by linarith only [h2]), by
    have : h - a ≠ 0 := by intro h; linarith only [h, h2]
    field_simp; ring⟩

theorem loss_B1 (ha : 1 ≤ a) (ha8 : a < 8) (hb : 1 ≤ b) (h0 : 0 < x) (hx : x * (a + b + 2) ≤ 1025 / 1024 * (a + 1)) :
    betainc a b x ≤ 7 * (1 - betainc a b x) := by
  have b0 : 0 < b := by linarith only [hb]
  have hr : 0 < a + b + 2 := by linarith only [ha, hb]
  have key : ∀ {l h : ℤ}, (bu bB l h 1).loss 28 = true → (l : ℝ) ≤ a → a < h → betainc a b x ≤ 7 * (1 - betainc a b x) := by
    intro l h hq hl hh
    obtain ⟨u, hu, eu⟩ := par hl hh
    have hv : 0 ≤ b - 1 := by linarith only [hb]
    have eA : (bu bB l h 1).A.r u (b - 1) = a * (1 + u) := by simp only [bu, bB, lin, PE.r]; linear_combination eu
    have eK : (bu bB l h 1).K.r u (b - 1) = 1 + u := by simp only [bu, bB, lin, o1, PE.r]; push_cast; ring
    have eB : (bu bB l h 1).B.r u (b - 1) = b * (1 + u) := by simp only [bu, bB, lin, o1, PE.r]; push_cast; ring
    have eX : (bu bB l h 1).X.r u (b - 1) = 1025 * (a + 1) * (1 + u) := by
      simp only [bu, bB, lin, o1, PE.r]; push_cast; linear_combination 1025 * eu
    have eZ : (bu bB l h 1).Z.r u (b - 1) = 1024 * (a + b + 2) * (1 + u) := by
      simp only [bu, bB, lin, o1, PE.r]; push_cast; linear_combination 1024 * eu
    have := loss_box hq (x := x) (x0 := 1025 * (a + 1) / (1024 * (a + b + 2))) hu hv ha b0 (by rw [eK]; positivity) (by rw [eZ]; positivity)
      (by rw [eX]; positivity) (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ, mul_div_mul_right _ _ (by positivity)])
      (by rw [div_lt_one (by positivity)]; linarith only [ha8, hb]) h0 (by rw [le_div_iff₀ (by positivity)]; linarith only [hx])
    push_cast at this; linarith only [this]
  rcases lt_or_ge a 2 with h | h
  · exact key lB1 (by push_cast; exact ha) (by push_cast; exact h)
  · rcases lt_or_ge a 4 with h' | h'
    · exact key lB2 (by push_cast; exact h) (by push_cast; exact h')
    · exact key lB3 (by push_cast; exact h') (by push_cast; exact ha8)

theorem loss_B2 (ha : 8 ≤ a) (hb : 1 ≤ b) (hb8 : b < 8) (h0 : 0 < x) (hx : 1023 / 1024 * (b + 1) ≤ (1 - x) * (a + b + 2)) :
    (b < 2 → betainc a b x ≤ 5 / 4 * (1 - betainc a b x)) ∧ (2 ≤ b → betainc a b x ≤ 3 * (1 - betainc a b x)) := by
  have b0 : 0 < b := by linarith only [hb]
  have key : ∀ {l h κ : ℤ}, (ub bB' 8 l h).loss κ = true → (l : ℝ) ≤ b → b < h → betainc a b x ≤ κ / 4 * (1 - betainc a b x) := by
    intro l h κ hq hl hh
    obtain ⟨v, hv, ev⟩ := par hl hh
    have hu : 0 ≤ a - 8 := by linarith only [ha]
    have eA : (ub bB' 8 l h).A.r (a - 8) v = a * (1 + v) := by simp only [ub, bB', lin, o1, PE.r]; push_cast; ring
    have eB : (ub bB' 8 l h).B.r (a - 8) v = b * (1 + v) := by simp only [ub, bB', lin, PE.r]; linear_combination ev
    have eK : (ub bB' 8 l h).K.r (a - 8) v = 1 + v := by simp only [ub, bB', lin, o1, PE.r]; push_cast; ring
    have eX : (ub bB' 8 l h).X.r (a - 8) v = (1024 * a + b + 1025) * (1 + v) := by
      simp only [ub, bB', lin, o1, PE.r]; push_cast; linear_combination ev
    have eZ : (ub bB' 8 l h).Z.r (a - 8) v = 1024 * (a + b + 2) * (1 + v) := by
      simp only [ub, bB', lin, o1, PE.r]; push_cast; linear_combination 1024 * ev
    exact loss_box hq (x0 := (1024 * a + b + 1025) / (1024 * (a + b + 2))) hu hv (by linarith only [ha]) b0 (by rw [eK]; positivity)
      (by rw [eZ]; positivity) (by rw [eX]; positivity) (by rw [eA, eK]) (by rw [eB, eK])
      (by rw [eX, eZ, mul_div_mul_right _ _ (by positivity)]) (by rw [div_lt_one (by positivity)]; linarith only [hb]) h0
      (by rw [le_div_iff₀ (by positivity)]; linarith only [hx])
  constructor
  · intro h
    have := key lB4 (by push_cast; exact hb) (by push_cast; exact h)
    push_cast at this; exact this
  · intro h
    rcases lt_or_ge b 4 with h' | h'
    · have := key lB5 (by push_cast; exact h) (by push_cast; exact h')
      push_cast at this; linarith only [this]
    · have := key lB6 (by push_cast; exact h') (by push_cast; exact hb8)
      push_cast at this; linarith only [this]

theorem loss_C (ha : 1 ≤ a) (hb : 0 < b) (hb1 : b < 1) (h0 : 0 < x) (hx : 3 * (1023 / 1024) ≤ (1 - x) * (a + b + 2)) :
    betainc a b x ≤ 5 / 4 * (1 - betainc a b x) := by
  have a0 : 0 < a := by linarith only [ha]
  have hx' : x ≤ (1024 * (a + b) - 1021) / (1024 * (a + b + 2)) := by rw [le_div_iff₀ (by positivity)]; linarith only [hx]
  have pX : 0 < 1024 * (a + b) - 1021 := by linarith only [ha, hb]
  have x1 : (1024 * (a + b) - 1021) / (1024 * (a + b + 2)) < 1 := by rw [div_lt_one (by positivity)]; linarith only
  obtain ⟨v, hv, ev⟩ := par hb.le hb1
  rcases lt_or_ge a 4 with h | h
  · obtain ⟨u, hu, eu⟩ := par ha h
    have eA : (bb bC 1 4 0 1).A.r u v = a * ((1 + u) * (1 + v)) := by
      simp only [bb, bC, lin, o1, PE.r]; push_cast; linear_combination (1 + v) * eu
    have eB : (bb bC 1 4 0 1).B.r u v = b * ((1 + u) * (1 + v)) := by
      simp only [bb, bC, lin, o1, PE.r]; push_cast; linear_combination (1 + u) * ev
    have eK : (bb bC 1 4 0 1).K.r u v = (1 + u) * (1 + v) := by simp only [bb, bC, lin, o1, PE.r]; push_cast; ring
    have eX : (bb bC 1 4 0 1).X.r u v = (1024 * (a + b) - 1021) * ((1 + u) * (1 + v)) := by
      simp only [bb, bC, lin, o1, PE.r]; push_cast; linear_combination 1024 * (1 + u) * ev + 1024 * (1 + v) * eu
    have eZ : (bb bC 1 4 0 1).Z.r u v = 1024 * (a + b + 2) * ((1 + u) * (1 + v)) := by
      simp only [bb, bC, lin, o1, PE.r]; push_cast; linear_combination 1024 * (1 + u) * ev + 1024 * (1 + v) * eu
    have := loss_box lC1 hu hv ha hb (by rw [eK]; positivity) (by rw [eZ]; positivity) (by rw [eX]; positivity)
      (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ, mul_div_mul_right _ _ (by positivity)]) x1 h0 hx'
    push_cast at this; exact this
  · have eA : (ub bC 4 0 1).A.r (a - 4) v = a * (1 + v) := by simp only [ub, bC, lin, o1, PE.r]; push_cast; ring
    have eB : (ub bC 4 0 1).B.r (a - 4) v = b * (1 + v) := by simp only [ub, bC, lin, PE.r]; push_cast; linear_combination ev
    have eK : (ub bC 4 0 1).K.r (a - 4) v = 1 + v := by simp only [ub, bC, lin, o1, PE.r]; push_cast; ring
    have eX : (ub bC 4 0 1).X.r (a - 4) v = (1024 * (a + b) - 1021) * (1 + v) := by
      simp only [ub, bC, lin, o1, PE.r]; push_cast; linear_combination 1024 * ev
    have eZ : (ub bC 4 0 1).Z.r (a - 4) v = 1024 * (a + b + 2) * (1 + v) := by
      simp only [ub, bC, lin, o1, PE.r]; push_cast; linear_combination 1024 * ev
    have := loss_box lC2 (sub_nonneg.2 h) hv ha hb (by rw [eK]; positivity) (by rw [eZ]; positivity) (by rw [eX]; positivity)
      (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ, mul_div_mul_right _ _ (by positivity)]) x1 h0 hx'
    push_cast at this; exact this

theorem loss_D (ha : 1 ≤ a) (ha4 : a < 4) (hb : 0 < b) (hb1 : b < 1) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) :
    betainc a b x ≤ 5 / 4 * (1 - betainc a b x) := by
  obtain ⟨u, hu, eu⟩ := par ha ha4
  obtain ⟨v, hv, ev⟩ := par hb.le hb1
  have eA : (bb bD 1 4 0 1).A.r u v = a * ((1 + u) * (1 + v)) := by
    simp only [bb, bD, lin, o1, PE.r]; push_cast; linear_combination (1 + v) * eu
  have eB : (bb bD 1 4 0 1).B.r u v = b * ((1 + u) * (1 + v)) := by
    simp only [bb, bD, lin, o1, PE.r]; push_cast; linear_combination (1 + u) * ev
  have eK : (bb bD 1 4 0 1).K.r u v = (1 + u) * (1 + v) := by simp only [bb, bD, lin, o1, PE.r]; push_cast; ring
  have eX : (bb bD 1 4 0 1).X.r u v = 1025 := by simp only [bb, bD, PE.r]; push_cast; rfl
  have eZ : (bb bD 1 4 0 1).Z.r u v = 2048 := by simp only [bb, bD, PE.r]; push_cast; rfl
  have := loss_box lD hu hv ha hb (by rw [eK]; positivity) (by rw [eZ]; positivity) (by rw [eX]; positivity)
    (by rw [eA, eK]) (by rw [eB, eK]) (by rw [eX, eZ]) (by norm_num) h0 hx
  push_cast at this; exact this

theorem loss_A (ha : 8 ≤ a) (hb : 8 ≤ b) (h0 : 0 < x) (hx : 2 * b * x ≤ 1025 / 1024 * a * (1 - x)) :
    betainc a b x ≤ 5 / 4 * (1 - betainc a b x) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have eA : (uu bA 8 8).A.r (a - 8) (b - 8) = a := by simp only [uu, bA, lin, PE.r]; push_cast; ring
  have eB : (uu bA 8 8).B.r (a - 8) (b - 8) = b := by simp only [uu, bA, lin, PE.r]; push_cast; ring
  have eK : (uu bA 8 8).K.r (a - 8) (b - 8) = 1 := by simp only [uu, bA, PE.r]; push_cast; rfl
  have eX : (uu bA 8 8).X.r (a - 8) (b - 8) = 1025 * a := by simp only [uu, bA, lin, PE.r]; push_cast; ring
  have eZ : (uu bA 8 8).Z.r (a - 8) (b - 8) = 1025 * a + 2048 * b := by simp only [uu, bA, lin, PE.r]; push_cast; ring
  have := loss_box lA (x0 := 1025 * a / (1025 * a + 2048 * b)) (sub_nonneg.2 ha) (sub_nonneg.2 hb) (by linarith only [ha]) b0
    (by rw [eK]; positivity) (by rw [eZ]; positivity) (by rw [eX]; positivity) (by rw [eA, eK, mul_one]) (by rw [eB, eK, mul_one])
    (by rw [eX, eZ]) (by rw [div_lt_one (by positivity)]; linarith only [b0]) h0
    (by rw [le_div_iff₀ (by positivity)]; linarith only [hx])
  push_cast at this; exact this

/-- The program's rule for the side, with `1/1024` of slack. -/
inductive Own (a b x : ℝ) : Prop
  | big (ha : 1 ≤ a) (hb : 1 ≤ b) (h : x * (a + b + 2) ≤ a + 1 + (min a b + 1) / 1024)
  | lo (ha : a < 1) (hab : a ≤ b) (h : x * max (a + b + 2) 6 ≤ 3 * (1025 / 1024))
  | hi (hb : b < 1) (hab : b ≤ a) (h : 3 * (1023 / 1024) ≤ (1 - x) * max (a + b + 2) 6)

/-- **The cover.** -/
theorem cover (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (h8 : ¬(8 ≤ a ∧ 8 ≤ b)) (h : Own a b x) :
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ 26 * betainc a b x ∧ (1 ≤ a →
      |betainc a b x - ap a b x| ≤ 5 / 4 / 2 ^ 26 * (1 - betainc a b x) ∧ betainc a b x ≤ 7 * (1 - betainc a b x)) := by
  have I0 := betainc_pos ha hb h0 h1.le
  have wk : ∀ {e κ : ℝ}, |betainc a b x - ap a b x| ≤ e * betainc a b x → e ≤ 1 / 2 ^ 26 → 0 ≤ e →
      (1 ≤ a → betainc a b x ≤ κ * (1 - betainc a b x) ∧ e * κ ≤ 5 / 4 / 2 ^ 26 ∧ κ ≤ 7 ∧ 0 < κ) →
      |betainc a b x - ap a b x| ≤ 1 / 2 ^ 26 * betainc a b x ∧ (1 ≤ a →
        |betainc a b x - ap a b x| ≤ 5 / 4 / 2 ^ 26 * (1 - betainc a b x) ∧ betainc a b x ≤ 7 * (1 - betainc a b x)) := by
    intro e κ k1 k2 k3 k4
    refine ⟨k1.trans (mul_le_mul_of_nonneg_right k2 I0.le), fun a1 => ?_⟩
    obtain ⟨m1, m2, m3, m4⟩ := k4 a1
    have J0 : 0 ≤ 1 - betainc a b x := by
      by_contra hh
      have := mul_neg_of_pos_of_neg m4 (not_le.1 hh)
      linarith only [this, m1, I0]
    refine ⟨k1.trans ((mul_le_mul_of_nonneg_left m1 k3).trans ?_), m1.trans (mul_le_mul_of_nonneg_right m3 J0)⟩
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right m2 J0
  cases h with
  | big a1 b1 h =>
    rcases lt_or_ge a 8 with a8 | a8
    · have hx : x * (a + b + 2) ≤ 1025 / 1024 * (a + 1) := by linarith only [h, min_le_left a b]
      exact wk (κ := 7) (acc_B1 a1 a8 b1 h0 h1 hx) (by norm_num) (by norm_num) fun _ =>
        ⟨loss_B1 a1 a8 b1 h0 hx, by norm_num, le_rfl, by norm_num⟩
    · have b8 : b < 8 := by by_contra hh; exact h8 ⟨a8, not_lt.1 hh⟩
      have hx : 1023 / 1024 * (b + 1) ≤ (1 - x) * (a + b + 2) := by linarith only [h, min_le_right a b]
      obtain ⟨k1, k2⟩ := acc_B2 a8 b1 b8 h0 h1 hx
      obtain ⟨l1, l2⟩ := loss_B2 a8 b1 b8 h0 hx
      rcases lt_or_ge b 2 with b2 | b2
      · exact wk (κ := 5 / 4) k1 le_rfl (by norm_num) fun _ => ⟨l1 b2, by norm_num, by norm_num, by norm_num⟩
      · exact wk (κ := 3) (k2 b2) (by norm_num) (by norm_num) fun _ => ⟨l2 b2, by norm_num, by norm_num, by norm_num⟩
  | lo a1 hab h =>
    have na : 1 ≤ a → betainc a b x ≤ 1 * (1 - betainc a b x) ∧ 1 / 2 ^ 32 * 1 ≤ (5 / 4 / 2 ^ 26 : ℝ) ∧ (1 : ℝ) ≤ 7 ∧ (0 : ℝ) < 1 :=
      fun h => absurd h (not_le.2 a1)
    have k6 := mul_le_mul_of_nonneg_left (le_max_right (a + b + 2) 6) h0.le
    have kr := mul_le_mul_of_nonneg_left (le_max_left (a + b + 2) 6) h0.le
    rcases lt_or_ge (a + b) 2 with r2 | r2
    · exact wk (acc_D ha (by linarith only [a1]) hb (by linarith only [r2, ha]) h0 (by linarith only [h, k6])) (by norm_num) (by norm_num) na
    · exact wk (acc_S ha a1 r2 h0 h1 (by linarith only [h, kr])) (by norm_num) (by norm_num) na
  | hi b1 hab h =>
    rcases lt_or_ge (a + b) 4 with r4 | r4
    · rw [max_eq_right (by linarith only [r4])] at h
      have hx : x ≤ 1025 / 2048 := by linarith only [h]
      have a4 : a < 4 := by linarith only [r4, hb]
      have l : 1 ≤ a → betainc a b x ≤ 5 / 4 * (1 - betainc a b x) ∧ 1 / 2 ^ 32 * (5 / 4) ≤ (5 / 4 / 2 ^ 26 : ℝ) ∧ (5 / 4 : ℝ) ≤ 7 ∧
          (0 : ℝ) < 5 / 4 := fun a1 => ⟨loss_D a1 a4 hb b1 h0 hx, by norm_num, by norm_num, by norm_num⟩
      rcases lt_or_ge a 2 with a2 | a2
      · exact wk (acc_D ha a2 hb (by linarith only [b1]) h0 hx) (by norm_num) (by norm_num) l
      · exact wk (acc_E a2 a4 hb b1 h0 hx) (by norm_num) (by norm_num) l
    · rw [max_eq_left (by linarith only [r4])] at h
      have a1 : 1 ≤ a := by linarith only [r4, b1]
      exact wk (κ := 5 / 4) (acc_C a1 hb b1 h0 h1 h) le_rfl (by norm_num) fun _ =>
        ⟨loss_C a1 hb b1 h0 h, by norm_num, by norm_num, by norm_num⟩

/-- The quantity compared: `x` with the smaller parameter's side. The side is `a`'s where it is negative if `a < b`, positive if not. -/
noncomputable def sideT (a b x : ℝ) : ℝ :=
  let m := min a b
  let z := if a < b then x else 1 - x
  if m < 1 then z * max (a + b + 2) 6 - 3 else z * (a + b + 2) - (m + 1)

/-- **The rule.** `s` is `sideT` within `1/1024` of what it is compared with; its sign gives the side. -/
theorem own_or {s : ℝ} (hs : |s - sideT a b x| ≤ (if min a b < 1 then 3 else min a b + 1) / 1024) :
    ((if a < b then s ≤ 0 else 0 ≤ s) → Own a b x) ∧ ((if a < b then 0 ≤ s else s ≤ 0) → Own b a (1 - x)) := by
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  unfold sideT at s1 s2
  rcases lt_or_ge a b with h | h
  · simp only [ite_eq_left h, min_eq_left h.le] at s1 s2 ⊢
    rcases lt_or_ge a 1 with h1 | h1
    · simp only [ite_eq_left h1] at s1 s2
      refine ⟨fun k => .lo h1 h.le (by linarith only [s1, k]), fun k => .hi h1 h.le ?_⟩
      rw [sub_sub_cancel, add_comm b a]; linarith only [s2, k]
    · simp only [ite_eq_right (not_lt.2 h1)] at s1 s2
      have hb1 : 1 ≤ b := h1.trans h.le
      refine ⟨fun k => .big h1 hb1 (by rw [min_eq_left h.le]; linarith only [s1, k]), fun k => .big hb1 h1 ?_⟩
      rw [min_eq_right h.le, add_comm b a]; linarith only [s2, k]
  · simp only [ite_eq_right (not_lt.2 h), min_eq_right h] at s1 s2 ⊢
    rcases lt_or_ge b 1 with h1 | h1
    · simp only [ite_eq_left h1] at s1 s2
      refine ⟨fun k => .hi h1 h (by linarith only [s2, k]), fun k => .lo h1 h ?_⟩
      rw [add_comm b a]; linarith only [s1, k]
    · simp only [ite_eq_right (not_lt.2 h1)] at s1 s2
      have ha1 : 1 ≤ a := h1.trans h
      refine ⟨fun k => .big ha1 h1 (by rw [min_eq_right h]; linarith only [s2, k]), fun k => .big h1 ha1 ?_⟩
      rw [min_eq_left h, add_comm b a]; linarith only [s1, k]
end

end Mathri.Special.BetaincReg
