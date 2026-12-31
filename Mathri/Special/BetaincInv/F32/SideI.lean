/-
The program's side of `x`: the forward function's rule, but with the boundary `3/(a+b+2)` for every smaller parameter below 2. On the side chosen
the parameter is below 2 and the series serves (`SmOk`), or the fraction does (`FarOk`).
-/
module

public import Mathri.Special.BetaincReg.F32.Fn
public import Mathri.Special.BetaincInv.FarR
public import Mathri.Special.GammaInc.Rel
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.GammaInc.LoopsErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.BetaincReg.F32

/-- The side of the series. -/
def SmOk (a b x : ℝ) : Prop := a < 2 ∧ x ≤ 1025 / 2048 ∧ x * (a + b + 2) ≤ 3075 / 1024

/-- What the side is good for. -/
def SideOk (a b x : ℝ) : Prop := SmOk a b x ∨ 2 ≤ a ∧ FarOk a b x

/-- The quantity compared with 0, `m` the smaller of `a` and `b`. -/
def tIF (A B X Y R : Binary64) (M : Binary64) : Binary64 :=
  if M < cN 2 then (if A < B then X else Y) * (if R + cN 2 < cN 6 then cN 6 else R + cN 2) - cN 3
  else (if A < B then X else Y) * (R + cN 2) - (M + cN 1)

/-- Is `1 - I_y(b, a)` the one to compute. -/
def sideIF (A B X Y R D : Binary64) : Bool :=
  let M := if A < B then A else B
  let T := tIF A B X Y R M
  decide (cN 0 < if M < cN 8 then (if A < B then T else Neg.neg T) else D)

section
variable {a b x s : ℝ}

/-- The rule on real numbers. -/
theorem rule (a0 : 0 < a) (b0 : 0 < b) (x0 : 0 < x) (x1 : x < 1) (h8 : min a b < 8)
    (hs : |s - (if min a b < 2 then (if a < b then x else 1 - x) * max (a + b + 2) 6 - 3 else (if a < b then x else 1 - x) * (a + b + 2) - (min a b + 1))| ≤
      (if min a b < 2 then 3 else min a b + 1) / 1024) :
    ((if a < b then s ≤ 0 else 0 ≤ s) → SideOk a b x) ∧ ((if a < b then 0 ≤ s else s ≤ 0) → SideOk b a (1 - x)) := by
  have y0 : 0 < 1 - x := by linarith only [x1]
  -- a small parameter with its small variable; and the other side
  have S1 : ∀ {a b x : ℝ}, 0 < x → a < 2 → x * max (a + b + 2) 6 ≤ 3 * (1025 / 1024) → SideOk a b x := fun {a b x} x0 a2 h => by
    have g1 := mul_le_mul_of_nonneg_left (le_max_right (a + b + 2) 6) x0.le
    have g2 := mul_le_mul_of_nonneg_left (le_max_left (a + b + 2) 6) x0.le
    exact .inl ⟨a2, by linarith only [h, g1], by linarith only [h, g2]⟩
  have S2 : ∀ {a b x : ℝ}, 0 < a → 0 < b → 0 < x → b < 2 → 3 * (1023 / 1024) ≤ (1 - x) * max (a + b + 2) 6 → SideOk a b x := fun {a b x} a0 b0 x0 b2 h => by
    rcases lt_or_ge a 2 with a2 | a2
    · rw [max_eq_right (by linarith only [a2, b2])] at h
      have k : x ≤ 1025 / 2048 := by linarith only [h]
      have := mul_le_mul k (by linarith only [a2, b2] : a + b + 2 ≤ 6) (by positivity) (by norm_num)
      exact .inl ⟨a2, k, this.trans (by norm_num)⟩
    · exact .inr ⟨a2, .sm b2 h⟩
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  rcases lt_or_ge a b with h | h
  · simp only [ite_eq_left h, min_eq_left h.le] at s1 s2 h8 ⊢
    rcases lt_or_ge a 2 with h1 | h1
    · simp only [ite_eq_left h1] at s1 s2
      refine ⟨fun k => S1 x0 h1 (by linarith only [s1, k]), fun k => S2 b0 a0 y0 h1 ?_⟩
      rw [sub_sub_cancel, add_comm b a]; linarith only [s2, k]
    · simp only [ite_eq_right (not_lt.2 h1)] at s1 s2
      refine ⟨fun k => .inr ⟨h1, .lo h8 h.le (by linarith only [s1, k])⟩, fun k => .inr ⟨h1.trans h.le, .hi h1 h8 h.le ?_⟩⟩
      rw [sub_sub_cancel, add_comm b a]; linarith only [s2, k]
  · simp only [ite_eq_right (not_lt.2 h), min_eq_right h] at s1 s2 h8 ⊢
    rcases lt_or_ge b 2 with h1 | h1
    · simp only [ite_eq_left h1] at s1 s2
      refine ⟨fun k => S2 a0 b0 x0 h1 (by linarith only [s2, k]), fun k => S1 y0 h1 ?_⟩
      rw [add_comm b a]; linarith only [s1, k]
    · simp only [ite_eq_right (not_lt.2 h1)] at s1 s2
      refine ⟨fun k => .inr ⟨h1.trans h, .hi h1 h8 h (by linarith only [s2, k])⟩, fun k => .inr ⟨h1, .lo h8 h ?_⟩⟩
      rw [add_comm b a]; linarith only [s1, k]
end

/-- **The side.** Where `a, b ≥ 8` only away from the uniform form. -/
theorem sideIF_ok {A B X Y R D : Binary64} {x : ℝ} (hA : Fin64 A) (hB : Fin64 B) (hX : Nr 1 X x) (hY : Nr 1 Y (1 - x)) (hR : Nr 1 R (val A + val B))
    (a0 : 0 < val A) (a1 : val A ≤ 2 ^ 128) (b0 : 0 < val B) (b1 : val B ≤ 2 ^ 128) (x0 : 1 / 2 ^ 149 ≤ x) (y0 : 1 / 2 ^ 149 ≤ 1 - x)
    (hD : Fin64 D ∧ |val D - ((val A + val B) * x - val A)| ≤ 3 / 2 ^ 53 * |(val A + val B) * x - val A| + 1 / 2 ^ 1000)
    (hD0 : 1 / 2 ^ 500 ≤ |(val A + val B) * x - val A| ∨ val D = 0 ∧ (val A + val B) * x - val A = 0)
    (h3 : 8 ≤ val A → 8 ≤ val B → x * val B + (val A - x * val A) ≤ (3 + 1 / 2 ^ 19) * |(val A + val B) * x - val A|) :
    (sideIF A B X Y R D = true → SideOk (val B) (val A) (1 - x)) ∧ (sideIF A B X Y R D = false → SideOk (val A) (val B) x) := by
  obtain ⟨f0, v0⟩ := cN_val (n := 0) (by norm_num)
  obtain ⟨f2, v2⟩ := cN_val (n := 2) (by norm_num)
  obtain ⟨f6, v6⟩ := cN_val (n := 6) (by norm_num)
  obtain ⟨f8, v8⟩ := cN_val (n := 8) (by norm_num)
  push_cast at v0 v2 v6 v8
  have n1 := cN_nr (n := 1) (by norm_num) 0
  have n2 := cN_nr (n := 2) (by norm_num) 2
  have n3 := cN_nr (n := 3) (by norm_num) 20
  push_cast at n1 n2 n3
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have yp : 0 < 1 - x := lt_of_lt_of_le (by positivity) y0
  have LAB := lt_iff hA hB
  set a := val A
  set b := val B
  have hM : Fin64 (if A < B then A else B) ∧ val (if A < B then A else B) = min a b := by
    refine ⟨(selp_val hA hB).1, ?_⟩
    rw [(selp_val hA hB).2]
    by_cases c : a < b
    · rw [ite_eq_left (LAB.2 c), min_eq_left c.le]
    · rw [ite_eq_right (fun h => c (LAB.1 h)), min_eq_right (not_lt.1 c)]
  have L8 := lt_iff hM.1 f8
  have L2 := lt_iff hM.1 f2
  rw [hM.2, v8] at L8
  rw [hM.2, v2] at L2
  unfold sideIF
  simp only
  by_cases c8 : min a b < 8
  swap
  · rw [ite_eq_right (fun h => c8 (L8.1 h))]
    obtain ⟨a8, b8⟩ := le_min_iff.1 (not_lt.1 c8)
    have q := h3 a8 b8
    have LD := lt_iff f0 hD.1
    rw [v0] at LD
    set δ := (a + b) * x - a with hδ
    have sg : (0 < val D → 0 ≤ δ) ∧ (¬ 0 < val D → δ ≤ 0) := by
      rcases hD0 with d | ⟨d, d'⟩
      · have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 500) := by norm_num
        have k := abs_le.1 hD.2
        generalize (1 : ℝ) / 2 ^ 1000 = z at *
        generalize (1 : ℝ) / 2 ^ 500 = z' at *
        constructor
        · intro h; by_contra hc
          rw [abs_of_neg (not_le.1 hc)] at k d
          norm_num at k; linarith only [k.2, h, d, t, not_le.1 hc]
        · intro h; by_contra hc
          rw [abs_of_pos (not_le.1 hc)] at k d
          norm_num at k; linarith only [k.1, h, d, t, not_le.1 hc]
      · exact ⟨fun _ => d'.ge, fun _ => d'.le⟩
    constructor
    · intro h
      have p := sg.1 (LD.1 (of_decide_eq_true h))
      refine .inr ⟨by linarith only [b8], .uni b8 a8 (reg_big b0 a0 yp (by linarith only [xp]) (by rw [hδ] at p; linarith only [p]) ?_)⟩
      have e : (b + a) * (1 - x) - b = -δ := by rw [hδ]; ring
      rw [e, abs_neg]; linarith only [q]
    · intro h
      exact .inr ⟨by linarith only [a8], .uni a8 b8 (reg_big a0 b0 xp (by linarith only [yp]) (sg.2 (fun k => of_decide_eq_false h (LD.2 k))) q)⟩
  rw [ite_eq_left (L8.2 c8)]
  set z := if a < b then x else 1 - x with hz
  have zb : 1 / 2 ^ 149 ≤ z ∧ z ≤ 1 := by rw [hz]; split_ifs <;> constructor <;> linarith only [x0, y0, yp, xp]
  have hZ : Nr 1 (if A < B then X else Y) z := by
    rw [hz]; by_cases c : a < b
    · rw [ite_eq_left c, ite_eq_left (LAB.2 c)]; exact hX
    · rw [ite_eq_right c, ite_eq_right (fun h => c (LAB.1 h))]; exact hY
  have m0 : 0 < min a b := lt_min a0 b0
  have big : ∀ {w : ℝ}, w ≤ 2 ^ 131 → w ≤ 2 ^ 900 := fun h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h2 : Nr 3 (R + cN 2) (a + b + 2) := (Nr.add (hR.mono (by norm_num) le_rfl) n2
    (mid_ge (by linarith only [a0, b0]) (big (by norm_num at a1 b1 ⊢; linarith only [a1, b1]))) (by norm_num))
  have rb : a + b + 2 ≤ 2 ^ 131 := by norm_num at a1 b1 ⊢; linarith only [a1, b1]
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
    exact Nr.add this n1 (mid_ge (by linarith only [m0]) (by norm_num; linarith only [c8])) (by norm_num)
  obtain ⟨fT, s, hs, s1, s2⟩ : ∃ _ : Fin64 (tIF A B X Y R (if A < B then A else B)),
      ∃ s, |s - (if min a b < 2 then z * max (a + b + 2) 6 - 3 else z * (a + b + 2) - (min a b + 1))| ≤ (if min a b < 2 then 3 else min a b + 1) / 1024 ∧
        (val (tIF A B X Y R (if A < B then A else B)) ≤ 0 → s ≤ 0) ∧ (0 ≤ val (tIF A B X Y R (if A < B then A else B)) → 0 ≤ s) := by
    unfold tIF
    by_cases c : min a b < 2
    · simp only [ite_eq_left c, ite_eq_left (L2.2 c)]
      obtain ⟨g1, g2⟩ := cmp_ok (P0.mono (by norm_num) le_rfl) n3 (up (by positivity) r6) (by norm_num) (by norm_num)
      exact ⟨g1, g2⟩
    · have c' : ¬ (if A < B then A else B) < cN 2 := fun h => c (L2.1 h)
      simp only [ite_eq_right c, ite_eq_right c']
      obtain ⟨g1, g2⟩ := cmp_ok (P1.mono (by norm_num) le_rfl) (hM1.mono (by norm_num) le_rfl) (up (by linarith only [a0, b0]) rb) (by linarith only [m0])
        (by norm_num; linarith only [c8])
      exact ⟨g1, g2⟩
  obtain ⟨o1, o2⟩ := rule a0 b0 xp (by linarith only [yp]) c8 hs
  generalize tIF A B X Y R (if A < B then A else B) = U at *
  by_cases c : a < b
  · rw [ite_eq_left (LAB.2 c)]
    rw [ite_eq_left c] at o1 o2
    have LU := lt_iff f0 fT
    rw [v0] at LU
    exact ⟨fun h => o2 (s2 (LU.1 (of_decide_eq_true h)).le), fun h => o1 (s1 (not_lt.1 fun k => of_decide_eq_false h (LU.2 k)))⟩
  · rw [ite_eq_right (fun h => c (LAB.1 h))]
    rw [ite_eq_right c] at o1 o2
    have LU := lt_iff f0 (neg_fin fT)
    rw [v0, val_neg fT] at LU
    refine ⟨fun h => o2 (s1 ?_), fun h => o1 (s2 ?_)⟩
    · have := LU.1 (of_decide_eq_true h); linarith only [this]
    · by_contra k; exact of_decide_eq_false h (LU.2 (by linarith only [k]))

end Mathri.Special.BetaincInv.F32
