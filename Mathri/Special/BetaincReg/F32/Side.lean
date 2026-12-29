/-
The choices of the program, on the rounded values: the side by `sideF` satisfies the hypothesis of the cover (`side_ok`), for all finite
`a, b > 0` and `0 < x < 1`; the flags (`flags_ok`); away from the uniform form `Reg` holds for large `a` and `b` (`reg_big`).
-/
module

public import Mathri.Special.BetaincReg.F32.Fn
public import Mathri.Special.BetaincReg.Expo
import Mathri.Special.BetaincReg.F32.Loop
import Mathri.F64.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32

theorem cN_val {n : ℕ} (h : n < 40) : Fin64 (cN n) ∧ val (cN n) = n := cN_spec h

theorem ge8_iff {Z : Binary64} (h : Fin64 Z) : ge8 Z = true ↔ 8 ≤ val Z := by
  obtain ⟨f, v⟩ := cN_val (n := 8) (by norm_num)
  have L := lt_iff h f
  rw [v] at L; push_cast at L
  unfold ge8
  split_ifs with c
  · exact ⟨fun h => absurd h (by decide), fun h => absurd (L.1 c) (not_lt.2 h)⟩
  · exact ⟨fun _ => not_lt.1 fun h => c (L.2 h), fun _ => rfl⟩

theorem ge0_iff {Z : Binary64} (h : Fin64 Z) : ge0 Z = true ↔ 0 ≤ val Z := by
  obtain ⟨f, v⟩ := cN_val (n := 0) (by norm_num)
  have L := lt_iff h f
  rw [v] at L; push_cast at L
  unfold ge0
  split_ifs with c
  · exact ⟨fun h => absurd h (by decide), fun h => absurd (L.1 c) (not_lt.2 h)⟩
  · exact ⟨fun _ => not_lt.1 fun h => c (L.2 h), fun _ => rfl⟩

/-- A selected value. -/
theorem sel_val {c : Bool} {P Q : Binary64} (hP : Fin64 P) (hQ : Fin64 Q) :
    Fin64 (if c then P else Q) ∧ val (if c then P else Q) = if c then val P else val Q := by cases c <;> exact ⟨by assumption, rfl⟩

theorem selp_val {c : Prop} [Decidable c] {P Q : Binary64} (hP : Fin64 P) (hQ : Fin64 Q) :
    Fin64 (if c then P else Q) ∧ val (if c then P else Q) = if c then val P else val Q := by split_ifs <;> exact ⟨by assumption, rfl⟩

/-- **The flags.** -/
theorem flags_ok {A B R : Binary64} (hA : Fin64 A) (hB : Fin64 B) (hR : Fin64 R ∧ val R = Model.roundAt fmt (val A + val B)) (a0 : 0 < val A) (b0 : 0 < val B) :
    Flg (ge8 A) (ge8 B) (crF A B R) (val A) (val B) ∧ (crF A B R = false → val R ≤ 8) := by
  obtain ⟨f8, v8⟩ := cN_val (n := 8) (by norm_num)
  obtain ⟨f9, v9⟩ := cN_val (n := 9) (by norm_num)
  push_cast at v8 v9
  have sM := selp_val (c := A < B) hB hA
  have sT := selp_val (c := (if A < B then B else A) < cN 8) hR.1 f9
  have e : crF A B R = true ↔ 8 < val (if (if A < B then B else A) < cN 8 then R else cN 9) := by
    unfold crF; rw [decide_eq_true_eq, lt_iff f8 sT.1, v8]
  rw [sT.2, v9] at e
  have m : (if A < B then B else A) < cN 8 ↔ val A < 8 ∧ val B < 8 := by
    rw [lt_iff sM.1 f8, sM.2, v8]
    have L := lt_iff hA hB
    split_ifs with c
    · rw [L] at c; exact ⟨fun h => ⟨c.trans h, h⟩, fun h => h.2⟩
    · rw [L, not_lt] at c; exact ⟨fun h => ⟨h, c.trans_lt h⟩, fun h => h.1⟩
  have r8 : Model.roundAt fmt 8 = 8 := roundAt_of_onGrid (by simpa using onGrid_int 8 (by norm_num))
  have up : 8 < val R → 8 ≤ val A + val B := fun h => by
    by_contra h'
    have := Model.roundAt_mono fmt (not_le.1 h').le
    rw [← hR.2, r8] at this; linarith only [this, h]
  have big : 8 ≤ val A ∨ 8 ≤ val B → crF A B R = true := fun h => by
    rw [e, ite_eq_right (by rw [m]; rintro ⟨h1, h2⟩; rcases h with h | h <;> linarith only [h, h1, h2])]; norm_num
  have lo : crF A B R = false → val R ≤ 8 := fun h => by
    by_contra h'
    have : crF A B R = true := by
      rw [e]
      by_cases c : (if A < B then B else A) < cN 8
      · rw [ite_eq_left c]; exact not_le.1 h'
      · rw [ite_eq_right c]; norm_num
    rw [h] at this; exact absurd this (by decide)
  refine ⟨⟨ge8_iff hA, ge8_iff hB, fun h => big (.inl ((ge8_iff hA).1 h)), fun h => big (.inr ((ge8_iff hB).1 h)), fun h => ?_, fun h => ?_⟩, lo⟩
  · rw [e] at h
    by_cases c : (if A < B then B else A) < cN 8
    · rw [ite_eq_left c] at h; exact up h
    · rw [m, not_and_or, not_lt, not_lt] at c
      rcases c with c | c <;> linarith only [c, a0, b0]
  · have h1 := lo h
    have r := (abs_le.1 (rn64 (val A + val B))).1
    rw [← hR.2, abs_of_pos (by linarith only [a0, b0])] at r
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at r t ⊢; linarith only [r, h1, t]

/-- A comparison of `p` with `θ`: the sign of the rounded difference is that of `s`, near `p - θ`. -/
private theorem cmp_ok {P Θ : Binary64} {p θ : ℝ} (hP : Nr 20 P p) (hT : Nr 20 Θ θ) (p1 : p ≤ 2 ^ 300) (θ1 : 1 ≤ θ) (θ2 : θ ≤ 2 ^ 300) :
    Fin64 (P - Θ) ∧ ∃ s, |s - (p - θ)| ≤ θ / 1024 ∧ (val (P - Θ) ≤ 0 → s ≤ 0) ∧ (0 ≤ val (P - Θ) → 0 ≤ s) := by
  obtain ⟨fP, p0, kP⟩ := hP
  obtain ⟨fT, -, kT⟩ := hT
  have p0 := (abs_nonneg _).trans p0
  have a1 := abs_le.1 kP
  have a2 := abs_le.1 kT
  have v : |val P - val Θ| ≤ 2 * p + 2 * θ := by
    norm_num at a1 a2; rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, p0, θ1]
  have f := sub_fin fP fT (v.trans (le_trans (b := (2 : ℝ) ^ 303) (by norm_num at p1 θ2 ⊢; linarith only [p1, θ2])
    (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))))
  refine ⟨f, ?_⟩
  have r := rn64 (val P - val Θ)
  rw [← sub_val f] at r
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1000 = z at *
  have r' := abs_le.1 r
  rcases le_or_gt p (4 * θ) with h | h
  · refine ⟨val (P - Θ), ?_, id, id⟩
    norm_num at a1 a2 r' t v ⊢
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, r'.1, r'.2, t, v, h, p0, θ1]
  · refine ⟨p - θ, by rw [sub_self, abs_zero]; positivity, fun h' => ?_, fun _ => by linarith only [h, θ1]⟩
    norm_num at a1 a2 r' t v
    linarith only [a1.1, a2.2, r'.1, t, v, h, h', θ1]

/-- **The side.** -/
theorem side_ok {A B X Y R : Binary64} {x : ℝ} (hA : Fin64 A) (hB : Fin64 B) (hX : Nr 1 X x) (hY : Nr 1 Y (1 - x)) (hR : Nr 1 R (val A + val B))
    (a0 : 0 < val A) (a1 : val A ≤ 2 ^ 128) (b0 : 0 < val B) (b1 : val B ≤ 2 ^ 128) (x0 : 1 / 2 ^ 149 ≤ x) (y0 : 1 / 2 ^ 149 ≤ 1 - x) :
    let T := sideF A B X Y R (if A < B then A else B)
    Fin64 T ∧ (0 < val T → Own (val B) (val A) (1 - x)) ∧ (¬ 0 < val T → Own (val A) (val B) x) := by
  intro T
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  obtain ⟨f6, v6⟩ := cN_val (n := 6) (by norm_num)
  push_cast at v1 v6
  have n1 := cN_nr (n := 1) (by norm_num) 0
  have n2 := cN_nr (n := 2) (by norm_num) 2
  have n3 := cN_nr (n := 3) (by norm_num) 20
  push_cast at n1 n2 n3
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have yp : 0 < 1 - x := lt_of_lt_of_le (by positivity) y0
  have LAB := lt_iff hA hB
  set a := val A
  set b := val B
  set z := if a < b then x else 1 - x with hz
  have zb : 1 / 2 ^ 149 ≤ z ∧ z ≤ 1 := by rw [hz]; split_ifs <;> constructor <;> linarith only [x0, y0, yp, xp]
  have hZ : Nr 1 (if A < B then X else Y) z := by
    rw [hz]; by_cases c : a < b
    · rw [ite_eq_left c, ite_eq_left (LAB.2 c)]; exact hX
    · rw [ite_eq_right c, ite_eq_right (fun h => c (LAB.1 h))]; exact hY
  have hM : Fin64 (if A < B then A else B) ∧ val (if A < B then A else B) = min a b := by
    refine ⟨(selp_val hA hB).1, ?_⟩
    rw [(selp_val hA hB).2]
    by_cases c : a < b
    · rw [ite_eq_left (LAB.2 c), min_eq_left c.le]
    · rw [ite_eq_right (fun h => c (LAB.1 h)), min_eq_right (not_lt.1 c)]
  have m0 : 0 < min a b := lt_min a0 b0
  have m1' : min a b + 1 ≤ 2 ^ 129 := (add_le_add ((min_le_left _ _).trans a1) (le_refl (1 : ℝ))).trans (by norm_num)
  have big : ∀ {w : ℝ}, w ≤ 2 ^ 131 → w ≤ 2 ^ 900 := fun h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h2 : Nr 3 (R + cN 2) (a + b + 2) := (Nr.add (hR.mono (by norm_num) le_rfl) n2
    (mid_ge (by linarith only [a0, b0]) (big (by norm_num at a1 b1 ⊢; linarith only [a1, b1]))) (by norm_num))
  have rb : a + b + 2 ≤ 2 ^ 131 := by norm_num at a1 b1 ⊢; linarith only [a1, b1]
  -- the larger of `a + b + 2` and 6
  have h6 : Nr 3 (if R + cN 2 < cN 6 then cN 6 else R + cN 2) (max (a + b + 2) 6) := by
    have L := lt_iff h2.1 f6
    rw [v6] at L
    have k := abs_le.1 h2.2.2
    rcases le_total (a + b + 2) 6 with c | c
    · rw [max_eq_right c]
      split_ifs with d
      · have := cN_nr (n := 6) (by norm_num) 3; push_cast at this; exact this
      · rw [L, not_lt] at d
        refine ⟨h2.1, by rw [abs_of_pos (by norm_num)], ?_⟩
        norm_num at k ⊢; rw [abs_le]; constructor <;> linarith only [k.2, d, c]
    · rw [max_eq_left c]
      split_ifs with d
      · rw [L] at d
        refine ⟨f6, by rw [abs_of_pos (by linarith only [c])], ?_⟩
        rw [v6]
        norm_num at k ⊢; rw [abs_le]; constructor <;> linarith only [k.1, d, c]
      · exact h2
  have mm : ∀ {w : ℝ}, 1 ≤ w → w ≤ 2 ^ 131 → Mid (z * w) := fun h h' => by
    refine mid_of (n := 200) (by norm_num) ?_ ?_
    · refine le_trans ?_ (mul_le_mul zb.1 h zero_le_one (by linarith only [zb.1, show (0 : ℝ) < 1 / 2 ^ 149 by positivity]))
      norm_num
    · exact ((mul_le_mul zb.2 h' (by linarith only [h]) zero_le_one).trans (by norm_num))
  have up : ∀ {w : ℝ}, 0 ≤ w → w ≤ 2 ^ 131 → z * w ≤ 2 ^ 300 := fun h h' => (mul_le_mul zb.2 h' h zero_le_one).trans (by norm_num)
  have r6 : max (a + b + 2) 6 ≤ 2 ^ 131 := max_le rb (by norm_num)
  have P0 := (hZ.mono (m := 3) (by norm_num) le_rfl).mul h6 (mm (le_trans (by norm_num) (le_max_right _ _)) r6) (by norm_num)
  have P1 := (hZ.mono (m := 3) (by norm_num) le_rfl).mul h2 (mm (by linarith only [a0, b0]) rb) (by norm_num)
  have hM1 : Nr 1 ((if A < B then A else B) + cN 1) (min a b + 1) := by
    have := Nr.exact hM.1 (by rw [hM.2]; exact m0.le) 0
    rw [hM.2] at this
    exact Nr.add this n1 (mid_ge (by linarith only [m0]) (big (m1'.trans (by norm_num)))) (by norm_num)
  have LM := lt_iff hM.1 f1
  rw [hM.2, v1] at LM
  -- the comparison
  obtain ⟨fT, s, hs, s1, s2⟩ : ∃ _ : Fin64 (if (if A < B then A else B) < cN 1 then
        (if A < B then X else Y) * (if R + cN 2 < cN 6 then cN 6 else R + cN 2) - cN 3 else (if A < B then X else Y) * (R + cN 2) - ((if A < B then A else B) + cN 1)),
      ∃ s, |s - sideT a b x| ≤ (if min a b < 1 then 3 else min a b + 1) / 1024 ∧
        (val (if (if A < B then A else B) < cN 1 then
          (if A < B then X else Y) * (if R + cN 2 < cN 6 then cN 6 else R + cN 2) - cN 3 else (if A < B then X else Y) * (R + cN 2) - ((if A < B then A else B) + cN 1)) ≤ 0 → s ≤ 0) ∧
        (0 ≤ val (if (if A < B then A else B) < cN 1 then
          (if A < B then X else Y) * (if R + cN 2 < cN 6 then cN 6 else R + cN 2) - cN 3 else (if A < B then X else Y) * (R + cN 2) - ((if A < B then A else B) + cN 1)) → 0 ≤ s) := by
    unfold sideT
    by_cases c : min a b < 1
    · simp only [ite_eq_left c, ite_eq_left (LM.2 c)]
      obtain ⟨g1, g2⟩ := cmp_ok (P0.mono (by norm_num) le_rfl) n3 (up (by positivity) r6) (by norm_num) (by norm_num)
      exact ⟨g1, g2⟩
    · have c' : ¬ (if A < B then A else B) < cN 1 := fun h => c (LM.1 h)
      simp only [ite_eq_right c, ite_eq_right c']
      obtain ⟨g1, g2⟩ := cmp_ok (P1.mono (by norm_num) le_rfl) (hM1.mono (by norm_num) le_rfl) (up (by linarith only [a0, b0]) rb) (by linarith only [m0])
        (m1'.trans (by norm_num))
      exact ⟨g1, g2⟩
  obtain ⟨o1, o2⟩ := own_or hs
  have eT : T = if A < B then (if (if A < B then A else B) < cN 1 then
          (if A < B then X else Y) * (if R + cN 2 < cN 6 then cN 6 else R + cN 2) - cN 3 else (if A < B then X else Y) * (R + cN 2) - ((if A < B then A else B) + cN 1))
      else -(if (if A < B then A else B) < cN 1 then
          (if A < B then X else Y) * (if R + cN 2 < cN 6 then cN 6 else R + cN 2) - cN 3 else (if A < B then X else Y) * (R + cN 2) - ((if A < B then A else B) + cN 1)) := rfl
  rw [eT]
  generalize (if (if A < B then A else B) < cN 1 then
          (if A < B then X else Y) * (if R + cN 2 < cN 6 then cN 6 else R + cN 2) - cN 3 else (if A < B then X else Y) * (R + cN 2) - ((if A < B then A else B) + cN 1)) = U at *
  by_cases c : a < b
  · rw [ite_eq_left (LAB.2 c)]
    rw [ite_eq_left c] at o1 o2
    exact ⟨fT, fun h => o2 (s2 h.le), fun h => o1 (s1 (not_lt.1 h))⟩
  · rw [ite_eq_right (fun h => c (LAB.1 h))]
    rw [ite_eq_right c] at o1 o2
    rw [val_neg fT]
    exact ⟨neg_fin fT, fun h => o2 (s1 (by linarith only [h])), fun h => o1 (s2 (by linarith only [h]))⟩

/-- Away from the uniform form. -/
theorem reg_big {a b x : ℝ} (a0 : 0 < a) (b0 : 0 < b) (x0 : 0 < x) (x1 : x < 1) (hd : (a + b) * x - a ≤ 0)
    (h : x * b + (a - x * a) ≤ (3 + 1 / 2 ^ 19) * |(a + b) * x - a|) : 2 * b * x ≤ 1025 / 1024 * a * (1 - x) := by
  rw [abs_of_nonpos hd, neg_sub] at h
  have p := mul_pos x0 b0
  have q := mul_pos a0 (by linarith only [x1] : 0 < 1 - x)
  norm_num at h
  have e2 : a - x * a = a * (1 - x) := by ring
  have e3 : 2 * b * x = 2 * (x * b) := by ring
  have e4 : a - (a + b) * x = a * (1 - x) - x * b := by ring
  rw [e4, e2] at h
  rw [e3, mul_assoc]
  generalize x * b = u at *
  generalize a * (1 - x) = v at *
  linarith only [h, p, q]

end Mathri.Special.BetaincReg.F32
