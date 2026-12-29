/-
The second factor of the tail of the binary32 Hurwitz zeta function (`innerF`), against its real value
and the majorant with the magnitudes of the coefficients (`inner_app`).
-/
module

public import Mathri.Special.Zeta.F32.Fn
public import Mathri.Special.Zeta.App

@[expose] public section

namespace Mathri.Special.Zeta.F32

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `(a + (2k-1)w)(a + 2kw)`. -/
noncomputable def gR (a w : ℝ) (k : ℕ) : ℝ := ((2 * k - 1 : ℝ) * w + a) * ((2 * k : ℝ) * w + a)

/-- The factor with the coefficients `1/2, B2/2!, …` replaced. -/
noncomputable def innerR (c0 c1 c2 c3 c4 c5 c6 r w a : ℝ) : ℝ :=
  w * (a * (gR a w 1 * (gR a w 2 * (gR a w 3 * (gR a w 4 * (gR a w 5 * c6 + c5) + c4) + c3) + c2) + c1) + c0) + r

/-- The value and its majorant. -/
noncomputable abbrev valR (r w a : ℝ) : ℝ :=
  innerR (1 / 2) (1 / 12) (-1 / 720) (1 / 30240) (-1 / 1209600) (1 / 47900160) (-691 / 1307674368000) r w a
noncomputable abbrev majR (r w a : ℝ) : ℝ :=
  innerR (1 / 2) (1 / 12) (1 / 720) (1 / 30240) (1 / 1209600) (1 / 47900160) (691 / 1307674368000) r w a

private theorem low {m : ℝ} (h : 1 / 2 ^ 40 ≤ m) : 1 / 2 ^ 900 ≤ m :=
  (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans h

/-- The constants. -/
private theorem consts : App (c64 wB1) (1 / 12) (1 / 12) 1 ∧ App (c64 wB2) (-1 / 720) (1 / 720) 1 ∧
    App (c64 wB3) (1 / 30240) (1 / 30240) 1 ∧ App (c64 wB4) (-1 / 1209600) (1 / 1209600) 1 ∧
    App (c64 wB5) (1 / 47900160) (1 / 47900160) 1 ∧
    App (c64 wB6) (-691 / 1307674368000) (691 / 1307674368000) 1 ∧ App (c64 wHalf) (1 / 2) (1 / 2) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact App.const (w := wB1) (q := 6004799503160661 / 72057594037927936) (by decide +kernel) _ _
      (by rw [abs_le]; constructor <;> norm_num) (low (by norm_num)) (by norm_num)
      (by push_cast; rw [abs_le]; constructor <;> norm_num)
  · exact App.const (w := wB2) (q := -6405119470038039 / 4611686018427387904) (by decide +kernel) _ _
      (by rw [abs_le]; constructor <;> norm_num) (low (by norm_num)) (by norm_num)
      (by push_cast; rw [abs_le]; constructor <;> norm_num)
  · exact App.const (w := wB3) (q := 4880091024790887 / 147573952589676412928) (by decide +kernel) _ _
      (by rw [abs_le]; constructor <;> norm_num) (low (by norm_num)) (by norm_num)
      (by push_cast; rw [abs_le]; constructor <;> norm_num)
  · exact App.const (w := wB4) (q := -7808145639665419 / 9444732965739290427392) (by decide +kernel) _ _
      (by rw [abs_le]; constructor <;> norm_num) (low (by norm_num)) (by norm_num)
      (by push_cast; rw [abs_le]; constructor <;> norm_num)
  · exact App.const (w := wB5) (q := 3154806319056735 / 151115727451828646838272) (by decide +kernel) _ _
      (by rw [abs_le]; constructor <;> norm_num) (low (by norm_num)) (by norm_num)
      (by push_cast; rw [abs_le]; constructor <;> norm_num)
  · exact App.const (w := wB6) (q := -5110555115529855 / 9671406556917033397649408) (by decide +kernel) _ _
      (by rw [abs_le]; constructor <;> norm_num) (low (by norm_num)) (by norm_num)
      (by push_cast; rw [abs_le]; constructor <;> norm_num)
  · have h := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
    push_cast at h
    have h2 : val (c64 wHalf) = 1 / 2 := h.2
    have := App.exact (x := c64 wHalf) h.1 (by rw [h2]; exact low (by norm_num)) (by rw [h2]; norm_num)
    rwa [h2] at this

theorem nat_const {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 10) : App (c64 (wN n)) n n 0 := by
  have key : ∀ n : ℕ, 1 ≤ n → n ≤ 10 → decodes (wN n) (n : ℚ) = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes (key n h1 h2)
  have v' : val (c64 (wN n)) = n := by have := v; push_cast at this; exact this
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have n2 : (n : ℝ) ≤ 10 := by exact_mod_cast h2
  have := App.exact f (by rw [v']; exact low (by linarith only [n1, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1)]))
    (by rw [v']; linarith only [n2, (by norm_num : (10 : ℝ) ≤ 2 ^ 200)])
  rwa [v'] at this

/-- `gk`. -/
private theorem g_app (b : Bool) {V A : Binary64} {w a : ℝ} (hw : App V w w 2) (ha : App A a a 3) (w1 : w ≤ 1 / 6)
    (a0 : 1 / 2 ^ 140 ≤ a) (a1 : a ≤ 64) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 5) :
    App (ma b (c64 (wN (2 * k - 1))) V A * ma b (c64 (wN (2 * k))) V A) (gR a w k) (gR a w k) 9 ∧ gR a w k ≤ 2 ^ 14 := by
  have w0 := hw.pos
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have k2 : (k : ℝ) ≤ 5 := by exact_mod_cast h2
  have e1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((2 * k : ℕ) : ℝ) = 2 * k := by push_cast; ring
  have c1 := nat_const (n := 2 * k - 1) (by omega) (by omega)
  have c2 := nat_const (n := 2 * k) (by omega) (by omega)
  rw [e1] at c1
  rw [e2] at c2
  have m1 : (2 * k - 1 : ℝ) * w ≤ 2 := by
    have := mul_le_mul (show (2 * k - 1 : ℝ) ≤ 9 by linarith only [k2]) w1 w0.le (by norm_num); linarith only [this]
  have m2 : (2 * k : ℝ) * w ≤ 2 := by
    have := mul_le_mul (show (2 * k : ℝ) ≤ 10 by linarith only [k2]) w1 w0.le (by norm_num); linarith only [this]
  have n1 : 0 < (2 * k - 1 : ℝ) * w := mul_pos (by linarith only [k1]) w0
  have n2 : 0 < (2 * k : ℝ) * w := mul_pos (by linarith only [k1]) w0
  have big : (100 : ℝ) ≤ 2 ^ 200 := by norm_num
  have t1 := App.ma b c1 hw ha (by norm_num) (by norm_num) (by linarith only [m1, a1, big])
  have t2 := App.ma b c2 hw ha (by norm_num) (by norm_num) (by linarith only [m2, a1, big])
  have a0' : (0 : ℝ) < 1 / 2 ^ 140 := by positivity
  have p1 : gR a w k ≤ 2 ^ 14 := by
    unfold gR
    have := mul_le_mul (show (2 * k - 1 : ℝ) * w + a ≤ 66 by linarith only [m1, a1])
      (show (2 * k : ℝ) * w + a ≤ 66 by linarith only [m2, a1]) (by linarith only [n2, a0, a0']) (by norm_num)
    exact this.trans (by norm_num)
  have p2 : 1 / 2 ^ 900 ≤ gR a w k := by
    unfold gR
    have := mul_le_mul (show 1 / 2 ^ 140 ≤ (2 * k - 1 : ℝ) * w + a by linarith only [n1, a0])
      (show 1 / 2 ^ 140 ≤ (2 * k : ℝ) * w + a by linarith only [n2, a0]) (by positivity) (by linarith only [n1, a0, a0'])
    refine le_trans ?_ this
    norm_num
  exact ⟨t1.mul t2 (by norm_num) p2 (p1.trans (by norm_num)), p1⟩

/-- One Horner step, the majorant at most 1. -/
private theorem horner (b : Bool) {G P C : Binary64} {g p m c l : ℝ} {k : ℕ} (hG : App G g g 9) (hg : g ≤ 2 ^ 14)
    (hP : App P p m k) (hC : App C c l 1) (hk : k ≤ 70) (hm : m ≤ 2 ^ 80) (hl : l ≤ 1) :
    App (ma b G P C) (g * p + c) (g * m + l) (k + 11) ∧ g * m + l ≤ 2 ^ 14 * m + 1 := by
  have h1 := mul_le_mul_of_nonneg_right hg hP.pos.le
  have big : (2 : ℝ) ^ 14 * 2 ^ 80 + 1 ≤ 2 ^ 200 := by norm_num
  have := App.ma b hG hP hC (by omega) (by norm_num) (by linarith only [h1, hm, hl, big])
  exact ⟨this.weaken (by omega), by linarith only [h1, hl]⟩

/-- **The factor**, `r = 1/(σ-1)`, `w = 1/x`, `a = σw`. -/
theorem inner_app (b : Bool) {S V A : Binary64} {r w a : ℝ} (hS : App (c64 (wN 1) / S) r r 2) (hw : App V w w 2)
    (ha : App A a a 3) (w1 : w ≤ 1 / 6) (a0 : 1 / 2 ^ 140 ≤ a) (a1 : a ≤ 64) (r1 : r ≤ 2 ^ 30) :
    App (innerF b S V A) (valR r w a) (majR r w a) 70 ∧ majR r w a ≤ 2 ^ 90 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c0⟩ := consts
  obtain ⟨G1, g1⟩ := g_app b hw ha w1 a0 a1 (k := 1) (by norm_num) (by norm_num)
  obtain ⟨G2, g2⟩ := g_app b hw ha w1 a0 a1 (k := 2) (by norm_num) (by norm_num)
  obtain ⟨G3, g3⟩ := g_app b hw ha w1 a0 a1 (k := 3) (by norm_num) (by norm_num)
  obtain ⟨G4, g4⟩ := g_app b hw ha w1 a0 a1 (k := 4) (by norm_num) (by norm_num)
  obtain ⟨G5, g5⟩ := g_app b hw ha w1 a0 a1 (k := 5) (by norm_num) (by norm_num)
  unfold innerF
  dsimp only
  norm_num only [Nat.reduceMul, Nat.reduceSub] at G1 G2 G3 G4 G5
  obtain ⟨p5, q5⟩ := horner b G5 g5 c6 c5 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p4, q4⟩ := horner b G4 g4 p5 c4 (by norm_num) (q5.trans (by norm_num)) (by norm_num)
  have q4' := q4.trans (add_le_add_left (mul_le_mul_of_nonneg_left q5 (by norm_num)) _)
  obtain ⟨p3, q3⟩ := horner b G3 g3 p4 c3 (by norm_num) (q4'.trans (by norm_num)) (by norm_num)
  have q3' := q3.trans (add_le_add_left (mul_le_mul_of_nonneg_left q4' (by norm_num)) _)
  obtain ⟨p2, q2⟩ := horner b G2 g2 p3 c2 (by norm_num) (q3'.trans (by norm_num)) (by norm_num)
  have q2' := q2.trans (add_le_add_left (mul_le_mul_of_nonneg_left q3' (by norm_num)) _)
  obtain ⟨p1, q1⟩ := horner b G1 g1 p2 c1 (by norm_num) (q2'.trans (by norm_num)) (by norm_num)
  have q1' := q1.trans (add_le_add_left (mul_le_mul_of_nonneg_left q2' (by norm_num)) _)
  clear q1 q2 q3 q4 q5 q2' q3' q4' G1 G2 G3 G4 G5 g1 g2 g3 g4 g5
  have k1 := mul_le_mul a1 q1' p1.pos.le (by norm_num)
  have s1 := App.ma b ha p1 c0 (by norm_num) (by norm_num) ((add_le_add_left k1 _).trans (by norm_num))
  have k2 := mul_le_mul w1 (add_le_add_left k1 (1 / 2)) s1.pos.le (by norm_num)
  have s2 := App.ma b hw s1 hS (by norm_num) (by norm_num) ((add_le_add k2 r1).trans (by norm_num))
  exact ⟨s2.weaken (by norm_num), (add_le_add k2 r1).trans (by norm_num)⟩

end Mathri.Special.Zeta.F32
