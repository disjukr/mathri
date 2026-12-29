/-
The growth of rounding errors (`Mathri.Special.BetaincReg.Grow`) wherever the program uses the fraction (`grow_own`, `gwA`).
-/
module

public import Mathri.Special.BetaincReg.Cover
public import Mathri.Special.BetaincReg.Grow
import Mathri.Special.BetaincReg.Cert.Grow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BetaincReg

open PE

/-- What `grow_box` says. -/
def Grow (a b x : ℝ) : Prop :=
  rg 1 a b x 1 (a / (a + 1) * (|a - (a + b) * x| + 1)) 14 ≤ 2048 * qn a b x 14 ∧ rg 1 a b x 0 1 14 ≤ 2048 * pn a b x 14 ∧
    ∀ n : ℕ, n < 13 → bta a b x (n + 1) ≤ 2 * bt a b x (n + 1)

section
variable {a b x : ℝ}

private theorem par {a l h : ℝ} (h1 : l ≤ a) (h2 : a < h) : ∃ u, 0 ≤ u ∧ l + h * u = a * (1 + u) :=
  ⟨(a - l) / (h - a), div_nonneg (by linarith only [h1]) (by linarith only [h2]), by
    have : h - a ≠ 0 := by intro h; linarith only [h, h2]
    field_simp; ring⟩

/-- `grow_box` with the values of the box, up to a factor `k`. -/
private theorem go {q : BE} {B D E B2 D2 E2 : ℕ} (hg : q.grow B D E = true) (hb : q.beta B2 D2 E2 = true) (hB : 0 < B) (hB2 : 0 < B2)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) {k X Z : ℝ} (hk : 0 < k) (hZ : 0 < Z) (eA : q.A.r u v = a * k)
    (eB : q.B.r u v = b * k) (eK : q.K.r u v = k) (eX : q.X.r u v = X * k) (eZ : q.Z.r u v = Z * k) (h0 : 0 < x) (hx : x * Z ≤ X) : Grow a b x :=
  grow_box hg hb hB hB2 hu hv ha (by rw [eK]; exact hk) (by rw [eZ]; positivity) (by rw [eA, eK]) (by rw [eB, eK]) rfl h0
    (by rw [eX, eZ, mul_div_mul_right _ _ hk.ne', le_div_iff₀ hZ]; exact hx)

private theorem g_B1 (ha : 1 ≤ a) (ha8 : a < 8) (hb : 1 ≤ b) (h0 : 0 < x) (hx : x * (a + b + 2) ≤ 1025 / 1024 * (a + 1)) : Grow a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have key : ∀ {l h : ℤ}, (bu bB l h 1).grow 480 56 15 = true → (bu bB l h 1).beta 200 16 16 = true → (l : ℝ) ≤ a → a < h → Grow a b x := by
    intro l h hg ht hl hh
    obtain ⟨u, hu, eu⟩ := par hl hh
    refine go hg ht (by norm_num) (by norm_num) hu (sub_nonneg.2 hb) a0 (k := 1 + u) (X := 1025 * (a + 1)) (Z := 1024 * (a + b + 2)) (by positivity)
      (by linarith only [ha, hb]) ?_ ?_ ?_ ?_ ?_ h0 (by linarith only [hx]) <;> simp only [bu, bB, lin, o1, PE.r] <;> push_cast
    · linear_combination eu
    · ring
    · ring
    · linear_combination 1025 * eu
    · linear_combination 1024 * eu
  rcases lt_or_ge a 2 with h | h
  · exact key gwB1 bwB1 (by push_cast; exact ha) (by push_cast; exact h)
  · rcases lt_or_ge a 4 with h' | h'
    · exact key gwB2 bwB2 (by push_cast; exact h) (by push_cast; exact h')
    · exact key gwB3 bwB3 (by push_cast; exact h') (by push_cast; exact ha8)

private theorem g_B2 (ha : 8 ≤ a) (hb : 1 ≤ b) (hb8 : b < 8) (h0 : 0 < x) (hx : 1023 / 1024 * (b + 1) ≤ (1 - x) * (a + b + 2)) : Grow a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have key : ∀ {l h : ℤ}, (ub bB' 8 l h).grow 480 56 56 = true → (ub bB' 8 l h).beta 200 16 16 = true → (l : ℝ) ≤ b → b < h → Grow a b x := by
    intro l h hg ht hl hh
    obtain ⟨v, hv, ev⟩ := par hl hh
    refine go hg ht (by norm_num) (by norm_num) (sub_nonneg.2 ha) hv a0 (k := 1 + v) (X := 1024 * a + b + 1025) (Z := 1024 * (a + b + 2)) (by positivity)
      (by linarith only [ha, hb]) ?_ ?_ ?_ ?_ ?_ h0 (by linarith only [hx]) <;> simp only [ub, bB', lin, o1, PE.r] <;> push_cast
    · ring
    · linear_combination ev
    · ring
    · linear_combination ev
    · linear_combination 1024 * ev
  rcases lt_or_ge b 2 with h | h
  · exact key gwB4 bwB4 (by push_cast; exact hb) (by push_cast; exact h)
  · rcases lt_or_ge b 4 with h' | h'
    · exact key gwB5 bwB5 (by push_cast; exact h) (by push_cast; exact h')
    · exact key gwB6 bwB6 (by push_cast; exact h') (by push_cast; exact hb8)

private theorem g_C (ha : 1 ≤ a) (hb : 0 < b) (hb1 : b < 1) (h0 : 0 < x) (hx : 3 * (1023 / 1024) ≤ (1 - x) * (a + b + 2)) : Grow a b x := by
  have a0 : 0 < a := by linarith only [ha]
  obtain ⟨v, hv, ev⟩ := par hb.le hb1
  rcases lt_or_ge a 4 with h | h
  · obtain ⟨u, hu, eu⟩ := par ha h
    refine go gwC1 bwC1 (by norm_num) (by norm_num) hu hv a0 (k := (1 + u) * (1 + v)) (X := 1024 * (a + b) - 1021) (Z := 1024 * (a + b + 2)) (by positivity)
      (by positivity) ?_ ?_ ?_ ?_ ?_ h0 (by linarith only [hx]) <;> simp only [bb, bC, lin, o1, PE.r] <;> push_cast
    · linear_combination (1 + v) * eu
    · linear_combination (1 + u) * ev
    · ring
    · linear_combination 1024 * (1 + u) * ev + 1024 * (1 + v) * eu
    · linear_combination 1024 * (1 + u) * ev + 1024 * (1 + v) * eu
  · refine go gwC2 bwC2 (by norm_num) (by norm_num) (sub_nonneg.2 h) hv a0 (k := 1 + v) (X := 1024 * (a + b) - 1021) (Z := 1024 * (a + b + 2)) (by positivity)
      (by positivity) ?_ ?_ ?_ ?_ ?_ h0 (by linarith only [hx]) <;> simp only [ub, bC, lin, o1, PE.r] <;> push_cast
    · ring
    · linear_combination ev
    · ring
    · linear_combination 1024 * ev
    · linear_combination 1024 * ev

private theorem g_D (ha : 0 < a) (ha2 : a < 2) (hb : 0 < b) (hb2 : b < 2) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) : Grow a b x := by
  obtain ⟨u, hu, eu⟩ := par ha.le ha2
  obtain ⟨v, hv, ev⟩ := par hb.le hb2
  refine grow_box gwD1 bwD1 (by norm_num) (by norm_num) hu hv ha (x0 := 1025 / 2048) ?_ ?_ ?_ ?_ ?_ h0 hx <;>
    simp only [bb, bD, lin, o1, PE.r] <;> push_cast
  · positivity
  · norm_num
  · linear_combination (1 + v) * eu
  · linear_combination (1 + u) * ev
  · norm_num

private theorem g_E (ha2 : 2 ≤ a) (ha4 : a < 4) (hb : 0 < b) (hb1 : b < 1) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) : Grow a b x := by
  obtain ⟨u, hu, eu⟩ := par ha2 ha4
  obtain ⟨v, hv, ev⟩ := par hb.le hb1
  refine grow_box gwD2 bwD2 (by norm_num) (by norm_num) hu hv (by linarith only [ha2]) (x0 := 1025 / 2048) ?_ ?_ ?_ ?_ ?_ h0 hx <;>
    simp only [bb, bD, lin, o1, PE.r] <;> push_cast
  · positivity
  · norm_num
  · linear_combination (1 + v) * eu
  · linear_combination (1 + u) * ev
  · norm_num

private theorem g_S (ha : 0 < a) (ha1 : a < 1) (hr : 2 ≤ a + b) (h0 : 0 < x) (hx : x * (a + b + 2) ≤ 3 * (1025 / 1024)) : Grow a b x := by
  obtain ⟨u, hu, eu⟩ := par ha.le ha1
  refine go gwS bwS (by norm_num) (by norm_num) hu (sub_nonneg.2 hr) ha (k := 1 + u) (X := 3075) (Z := 1024 * (a + b + 2)) (by positivity)
    (by linarith only [hr]) ?_ ?_ ?_ ?_ ?_ h0 (by linarith only [hx]) <;> simp only [eS, bS, lin, o1, PE.r] <;> push_cast
  · linear_combination eu
  · linear_combination -eu
  · ring
  · ring
  · ring

theorem grow_A (ha : 8 ≤ a) (hb : 8 ≤ b) (h0 : 0 < x) (hx : 2 * b * x ≤ 1025 / 1024 * a * (1 - x)) : Grow a b x := by
  refine go gwA bwA (by norm_num) (by norm_num) (sub_nonneg.2 ha) (sub_nonneg.2 hb) (by linarith only [ha]) (k := 1) (X := 1025 * a)
    (Z := 1025 * a + 2048 * b) one_pos (by linarith only [ha, hb]) ?_ ?_ ?_ ?_ ?_ h0 (by linarith only [hx]) <;>
    simp only [uu, bA, lin, PE.r] <;> push_cast <;> ring

/-- **The regions of `cover`.** -/
theorem grow_own (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h8 : ¬(8 ≤ a ∧ 8 ≤ b)) (h : Own a b x) : Grow a b x := by
  cases h with
  | big a1 b1 h =>
    rcases lt_or_ge a 8 with a8 | a8
    · exact g_B1 a1 a8 b1 h0 (by linarith only [h, min_le_left a b])
    · have b8 : b < 8 := by by_contra hh; exact h8 ⟨a8, not_lt.1 hh⟩
      exact g_B2 a8 b1 b8 h0 (by linarith only [h, min_le_right a b])
  | lo a1 hab h =>
    have k6 := mul_le_mul_of_nonneg_left (le_max_right (a + b + 2) 6) h0.le
    have kr := mul_le_mul_of_nonneg_left (le_max_left (a + b + 2) 6) h0.le
    rcases lt_or_ge (a + b) 2 with r2 | r2
    · exact g_D ha (by linarith only [a1]) hb (by linarith only [r2, ha]) h0 (by linarith only [h, k6])
    · exact g_S ha a1 r2 h0 (by linarith only [h, kr])
  | hi b1 hab h =>
    rcases lt_or_ge (a + b) 4 with r4 | r4
    · rw [max_eq_right (by linarith only [r4])] at h
      have hx : x ≤ 1025 / 2048 := by linarith only [h]
      rcases lt_or_ge a 2 with a2 | a2
      · exact g_D ha a2 hb (by linarith only [b1]) h0 hx
      · exact g_E a2 (by linarith only [r4, hb]) hb b1 h0 hx
    · rw [max_eq_left (by linarith only [r4])] at h
      exact g_C (by linarith only [r4, b1]) hb b1 h0 h
end

end Mathri.Special.BetaincReg
