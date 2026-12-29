/-
The states of `Mathri.Special.Real.CelGap` from the first on: `(1, b, P, A, P)` with `A = 0` or `P²`, `2^-27 ≤ b` and
`b²/2 ≤ P² ≤ 2`.

- `CS.Run s R c j`: `a ≤ R b`, `P` between `b/c` and `c a`, `|E| ≤ P A`, and sizes; a step keeps them, with a smaller `R` and `c`
  (`CS.Run.next`). `P` between `b/c` and `c a` gives `|P - g| ≤ τ (P + g)`, `τ = (c²R - 1)/(c²R + 1)` (`CS.Run.gap'`).
- `cel_slow`: after six steps `|P - g|` and `|E|` are within `0.00087` and `0.0033`;
- `cel_fast`: after two within `0.0161` and `0.0673`, for `b² ≥ 295/1024` and `b²·32/59 ≤ P² ≤ 59/32`.
-/
module

public import Mathri.Special.Real.CelGap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real

variable {s : CS} {R R' c c' τ τ' : ℝ} {j : ℕ}

/-- The ranges of a state. -/
structure CS.Run (s : CS) (R c : ℝ) (j : ℕ) : Prop where
  b1 : 1 / 2 ^ 14 ≤ s.b
  ab : s.b ≤ s.a
  a1 : s.a ≤ 1
  gap : s.a ≤ R * s.b
  lo : s.b ≤ c * s.P
  hi : s.P ≤ c * s.a
  A0 : 1 / 2 ^ j ≤ s.A
  A1 : s.A ≤ 2 ^ j
  W0 : 1 / 2 ^ (30 + j) ≤ s.W
  def' : |s.E| ≤ s.P * s.A

/-- `P + ab/P` for `P` between `b/c` and `c a`: at most its value at the ends. -/
theorem cel_mean_le {a b P c : ℝ} (P0 : 0 < P) (c0 : 0 < c) (lo : b ≤ c * P) (hi : P ≤ c * a) : P + a * b / P ≤ c * a + b / c := by
  have k := mul_nonneg (sub_nonneg.2 lo) (sub_nonneg.2 hi)
  rw [← sub_nonneg, show c * a + b / c - (P + a * b / P) = ((c * P - b) * (c * a - P)) / (c * P) by field_simp; ring]
  exact div_nonneg k (mul_pos c0 P0).le

theorem CS.next_hi (h : s.Ok R) (c1 : 1 ≤ c) (c1' : 1 ≤ c') (lo : s.b ≤ c * s.P) (hi : s.P ≤ c * s.a)
    (q : (c - c') * R * c ≤ c' * c - 1) : s.next.b ≤ c' * s.next.P ∧ s.next.P ≤ c' * s.next.a := by
  have a0 := h.a0
  have b0 := h.b0
  have P0 := h.P0
  have c0 : 0 < c := by linarith only [c1]
  have g0 : 0 < s.a * s.b / s.P := by positivity
  have Pg : 0 < s.next.P := by show 0 < (s.P + s.a * s.b / s.P) / 2; positivity
  constructor
  · have : s.next.b ≤ s.next.P := by
      refine Real.sqrt_le_iff.2 ⟨Pg.le, ?_⟩
      have e : s.P * (s.a * s.b / s.P) = s.a * s.b := by field_simp
      show s.a * s.b ≤ ((s.P + s.a * s.b / s.P) / 2) ^ 2
      have := sq_nonneg (s.P - s.a * s.b / s.P)
      linarith only [this, e]
    have := mul_le_mul_of_nonneg_right c1' Pg.le
    linarith only [‹s.next.b ≤ s.next.P›, this]
  · have m := cel_mean_le P0 c0 lo hi
    show (s.P + s.a * s.b / s.P) / 2 ≤ c' * ((s.a + s.b) / 2)
    have k : c * s.a + s.b / c ≤ c' * (s.a + s.b) := by
      have k1 : (c - c') * c * s.a ≤ (c' * c - 1) * s.b := by
        by_cases w : c - c' ≤ 0
        · have := mul_nonneg (mul_nonneg (neg_nonneg.2 w) c0.le) a0.le
          have t : 0 ≤ c' * c - 1 := by linarith only [one_le_mul_of_one_le_of_one_le c1' c1]
          linarith only [this, mul_nonneg t b0.le]
        · have i1 := mul_le_mul_of_nonneg_left h.gap (mul_pos (not_le.1 w) c0).le
          have i2 := mul_le_mul_of_nonneg_right q b0.le
          linarith only [i1, i2]
      rw [← sub_nonneg, show c' * (s.a + s.b) - (c * s.a + s.b / c) = ((c' * c - 1) * s.b - (c - c') * c * s.a) / c by field_simp; ring]
      exact div_nonneg (sub_nonneg.2 k1) c0.le
    linarith only [m, k]

theorem CS.Run.b0 (h : s.Run R c j) : 0 < s.b := lt_of_lt_of_le (by positivity) h.b1
theorem CS.Run.a0 (h : s.Run R c j) : 0 < s.a := h.b0.trans_le h.ab
theorem CS.Run.pA (h : s.Run R c j) : 0 < s.A := lt_of_lt_of_le (by positivity) h.A0
theorem CS.Run.pW (h : s.Run R c j) : 0 < s.W := lt_of_lt_of_le (by positivity) h.W0
theorem CS.Run.pP (h : s.Run R c j) (c1 : 1 ≤ c) : 0 < s.P := by
  by_contra k
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith only [c1] : 0 ≤ c) (not_lt.1 k)
  linarith only [this, h.lo, h.b0]
theorem CS.Run.ok (h : s.Run R c j) (c1 : 1 ≤ c) : s.Ok R := ⟨h.b0, h.ab, h.gap, h.pP c1, h.pA.le, h.pW.le⟩

/-- What `P` between `b/c` and `c a` says of `g`. -/
theorem CS.Run.gap' (h : s.Run R c j) (c1 : 1 ≤ c) (R1 : 1 ≤ R) (hτ : c ^ 2 * R - 1 ≤ τ * (c ^ 2 * R + 1)) : s.Gap R τ 1 := by
  have a0 := h.a0
  have b0 := h.b0
  have P0 := h.pP c1
  have c0 : 0 < c := by linarith only [c1]
  have Z1 : 1 ≤ c ^ 2 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1) R1
  refine ⟨b0, h.ab, h.gap, P0, h.pA, ?_, by rw [one_mul]; exact h.def'⟩
  have pg : s.P * s.g = s.a * s.b := by unfold CS.g; field_simp
  have m := mul_pos a0 b0
  -- P² ≤ Z ab and ab ≤ Z P²
  have u1 : s.P ^ 2 ≤ c ^ 2 * R * (s.a * s.b) := by
    have i1 := pow_le_pow_left₀ P0.le h.hi 2
    have i2 := mul_le_mul_of_nonneg_left h.gap (mul_pos (pow_pos c0 2) a0).le
    linarith only [i1, i2]
  have u2 : s.a * s.b ≤ c ^ 2 * R * s.P ^ 2 := by
    have i1 := pow_le_pow_left₀ b0.le h.lo 2
    have i2 := mul_le_mul_of_nonneg_right h.gap b0.le
    have i3 := mul_le_mul_of_nonneg_left i1 (by linarith only [R1] : 0 ≤ R)
    linarith only [i2, i3]
  generalize c ^ 2 * R = Z at *
  have zp : 0 < Z + 1 := by linarith only [Z1]
  have cross : ∀ x y : ℝ, 0 < x → 0 < y → x ≤ Z * y → x - y ≤ τ * (x + y) := fun x y x0 y0 hxy => by
    have t : (Z + 1) * (x - y) ≤ (Z - 1) * (x + y) := by linarith only [hxy]
    have t2 := mul_le_mul_of_nonneg_right hτ (add_pos x0 y0).le
    have : (Z + 1) * (x - y) ≤ (Z + 1) * (τ * (x + y)) := by linarith only [t, t2]
    exact le_of_mul_le_mul_left this zp
  have e1 := cross _ _ (pow_pos P0 2) m u1
  have e2 := cross _ _ m (pow_pos P0 2) u2
  have key : |s.P ^ 2 - s.a * s.b| ≤ τ * (s.P ^ 2 + s.a * s.b) := abs_le.2 ⟨by linarith only [e2], e1⟩
  rw [← pg, show s.P ^ 2 - s.P * s.g = s.P * (s.P - s.g) by ring, show τ * (s.P ^ 2 + s.P * s.g) = s.P * (τ * (s.P + s.g)) by ring,
    abs_mul, abs_of_pos P0] at key
  exact le_of_mul_le_mul_left key P0

/-- **A step.** -/
theorem CS.Run.next (h : s.Run R c j) (R1 : 1 ≤ R) (hR' : 0 ≤ R') (q : (R + 1) ^ 2 ≤ 4 * R * R' ^ 2) (c1 : 1 ≤ c) (c2 : c ≤ 3 / 2)
    (c1' : 1 ≤ c') (qc : (c - c') * R * c ≤ c' * c - 1) : s.next.Run R' c' (j + 1) := by
  have a0 := h.a0
  have b0 := h.b0
  have P0 := h.pP c1
  have A0 := h.pA
  have W0 := h.pW
  have o := CS.next_ok (h.ok c1) R1 hR' q
  obtain ⟨n1, n2⟩ := CS.next_hi (h.ok c1) c1 c1' h.lo h.hi qc
  have g0 : 0 < s.g := div_pos (mul_pos a0 b0) P0
  have PA := mul_pos P0 A0
  have dE := abs_le.1 h.def'
  -- W/P ≤ 2A
  have w : s.W / s.P ≤ 2 * s.A := by
    rw [div_le_iff₀ P0]; have := dE.2; unfold CS.E at this; linarith only [this]
  have w0 : 0 < s.W / s.P := div_pos W0 P0
  have g1 : 1 / 2 ^ 15 ≤ s.g := by
    unfold CS.g; rw [le_div_iff₀ P0]
    have i1 := mul_le_mul_of_nonneg_left h.b1 a0.le
    have i2 := mul_le_mul_of_nonneg_right c2 a0.le
    linarith only [i1, i2, h.hi, a0]
  have pj : (1 : ℝ) / 2 ^ (j + 1) = 1 / 2 ^ j / 2 := by rw [pow_succ]; field_simp
  refine ⟨?_, o.ab, ?_, o.gap, n1, n2, ?_, ?_, ?_, ?_⟩
  · refine h.b1.trans (Real.le_sqrt_of_sq_le ?_)
    have := mul_le_mul_of_nonneg_right h.ab b0.le
    linarith only [this]
  · show (s.a + s.b) / 2 ≤ 1; linarith only [h.ab, h.a1]
  · show _ ≤ (s.A + s.W / s.P) / 2; rw [pj]; linarith only [w0, h.A0]
  · show (s.A + s.W / s.P) / 2 ≤ _; rw [pow_succ]; linarith only [w, h.A1, A0]
  · show _ ≤ (s.A * s.g + s.W) / 2
    have i := mul_le_mul h.A0 g1 (by positivity) A0.le
    have e : (1 : ℝ) / 2 ^ j * (1 / 2 ^ 15) = 2 ^ 16 * (1 / 2 ^ (30 + (j + 1))) := by
      rw [show 30 + (j + 1) = j + 15 + 16 by omega, pow_add _ (j + 15), pow_add]; field_simp
    have z : (0 : ℝ) < 1 / 2 ^ (30 + (j + 1)) := by positivity
    rw [e] at i; linarith only [i, W0, z]
  · rw [CS.next_E P0.ne', abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * s.P)]
    have ag : |s.P - s.g| ≤ s.P + s.g := abs_le.2 ⟨by linarith only [P0], by linarith only [g0]⟩
    have k1 : |s.E| * (|s.P - s.g| / (4 * s.P)) ≤ s.P * s.A * ((s.P + s.g) / (4 * s.P)) :=
      mul_le_mul h.def' (div_le_div_of_nonneg_right ag (by positivity)) (by positivity) PA.le
    have k2 : s.P * s.A * ((s.P + s.g) / (4 * s.P)) = (s.P + s.g) / 2 * (s.A / 2) := by field_simp; ring
    have k3 : (s.P + s.g) / 2 * (s.A / 2) ≤ s.next.P * s.next.A := by
      show _ ≤ (s.P + s.g) / 2 * ((s.A + s.W / s.P) / 2)
      exact mul_le_mul_of_nonneg_left (by linarith only [w0]) (by positivity)
    linarith only [k1, k2, k3]

/-! ## The first state -/

/-- `(1, b, P, A, P)`, `A = 0` or `P²`. -/
noncomputable def cS0 (far : Bool) (b P : ℝ) : CS := ⟨1, b, P, if far then 0 else P ^ 2, P⟩

variable {b P : ℝ} {far : Bool}

/-- The defect after the first step. -/
theorem cS0_E (b0 : 0 < b) (P0 : 0 < P) {t : ℝ} (h : |P ^ 2 - b| ≤ t * (P ^ 2 + b)) :
    |(cS0 far b P).next.E| ≤ t * ((cS0 far b P).next.P * (cS0 far b P).next.A) := by
  have P2 := pow_pos P0 2
  cases far
  · have e1 : (cS0 false b P).next.E = (P ^ 2 - b) * ((1 - P ^ 2) / (4 * P)) := by
      show (P ^ 2 * (1 * b / P) + P) / 2 - (P + 1 * b / P) / 2 * ((P ^ 2 + P / P) / 2) = _
      field_simp; ring
    have e2 : (cS0 false b P).next.P * (cS0 false b P).next.A = (P ^ 2 + b) * ((1 + P ^ 2) / (4 * P)) := by
      show (P + 1 * b / P) / 2 * ((P ^ 2 + P / P) / 2) = _
      field_simp; ring
    rw [e1, e2, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * P), ← mul_assoc]
    have a : |1 - P ^ 2| ≤ 1 + P ^ 2 := abs_le.2 ⟨by linarith only, by linarith only [P2]⟩
    exact mul_le_mul h (div_le_div_of_nonneg_right a (by positivity)) (by positivity) ((abs_nonneg _).trans h)
  · have e1 : (cS0 true b P).next.E = (P ^ 2 - b) * (1 / (4 * P)) := by
      show (0 * (1 * b / P) + P) / 2 - (P + 1 * b / P) / 2 * ((0 + P / P) / 2) = _
      field_simp; ring
    have e2 : (cS0 true b P).next.P * (cS0 true b P).next.A = (P ^ 2 + b) * (1 / (4 * P)) := by
      show (P + 1 * b / P) / 2 * ((0 + P / P) / 2) = _
      field_simp; ring
    rw [e1, e2, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * P)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem cS0_ok (b0 : 0 < b) (b1 : b ≤ 1) (hb : 1 ≤ R * b) (P0 : 0 < P) : (cS0 far b P).Ok R :=
  ⟨b0, b1, hb, P0, by unfold cS0; dsimp only; split <;> positivity, P0.le⟩

/-- **The state after the first step.** -/
theorem cel_run1 (b0 : 1 / 2 ^ 27 ≤ b) (b1 : b ≤ 1) (h1 : b ^ 2 ≤ 2 * P ^ 2) (h2 : P ^ 2 ≤ 2) (P0 : 0 < P) :
    (cS0 far b P).next.Run 5793 (14143 / 10000) 1 := by
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  have k0 := cS0_ok (far := far) (R := 2 ^ 27) bp b1 (by linarith only [b0]) P0
  have o := CS.next_ok k0 (R' := 5793) (by norm_num) (by norm_num) (by norm_num)
  have lo : b ≤ 14143 / 10000 * P := le_of_sq_le_sq (by have := pow_pos P0 2; linarith only [this, h1]) (by positivity)
  have hi : P ≤ 14143 / 10000 := le_of_sq_le_sq (by linarith only [h2]) (by norm_num)
  obtain ⟨n1, n2⟩ := CS.next_hi k0 (c := 14143 / 10000) (c' := 14143 / 10000) (by norm_num) (by norm_num) lo
    (by show P ≤ _ * 1; linarith only [hi]) (by norm_num)
  have Plo : 1 / 2 ^ 28 ≤ P := by linarith only [lo, b0]
  have gp : 0 < 1 * b / P := by positivity
  have A' : (cS0 far b P).next.A = ((if far then 0 else P ^ 2) + 1) / 2 := by
    show ((if far then 0 else P ^ 2) + P / P) / 2 = _; rw [div_self P0.ne']
  have Ag : 0 ≤ (if far then 0 else P ^ 2) * (1 * b / P) := by split <;> positivity
  have e := cS0_E (far := far) (t := 1) bp P0 (by rw [one_mul]; exact abs_le.2 ⟨by linarith only [pow_pos P0 2], by linarith only [bp]⟩)
  rw [one_mul] at e
  refine ⟨?_, o.ab, by show (1 + b) / 2 ≤ 1; linarith only [b1], o.gap, n1, n2, ?_, ?_, ?_, e⟩
  · refine Real.le_sqrt_of_sq_le ?_
    show _ ≤ 1 * b; linarith only [b0]
  · rw [A']; split <;> linarith only [pow_pos P0 2]
  · rw [A']; split <;> linarith only [h2]
  · show _ ≤ ((if far then 0 else P ^ 2) * (1 * b / P) + P) / 2
    linarith only [Ag, Plo]

/-- The better bound of the defect. -/
theorem CS.Gap.with {ρ ρ' : ℝ} (h : s.Gap R τ ρ) (h' : s.Gap R' τ' ρ') : s.Gap R τ ρ' := ⟨h.b0, h.ab, h.gap, h.P0, h.A0, h.near, h'.def'⟩

theorem CS.Gap.weak {ρ : ℝ} (h : s.Gap R τ ρ) (hR : R ≤ R') (hτ : τ ≤ τ') : s.Gap R' τ' ρ :=
  ⟨h.b0, h.ab, h.gap.trans (mul_le_mul_of_nonneg_right hR h.b0.le), h.P0, h.A0,
    h.near.trans (mul_le_mul_of_nonneg_right hτ (add_pos h.P0 h.g0).le), h.def'⟩

/-- **The end of the slow case.** -/
theorem cel_slow (h : s.Run 5793 (14143 / 10000) 1) :
    s.next.Run (3807 / 100) (14142 / 10000) 2 ∧ s.next.next.Run (3167 / 1000) (1397 / 1000) 3 ∧
      s.next.next.next.Run (11709 / 10000) (1234 / 1000) 4 ∧ s.next.next.next.next.Run (100312 / 100000) (104 / 100) 5 ∧
      s.next.next.next.next.next.Run (1 + 13 / 10000000) (1001 / 1000) 6 ∧
      s.next.next.next.next.next.Gap (1 + 13 / 10000000) (87 / 100000) (33 / 10000) := by
  have h2 := h.next (R' := 3807 / 100) (c' := 14142 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.next (R' := 3167 / 1000) (c' := 1397 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := h3.next (R' := 11709 / 10000) (c' := 1234 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := h4.next (R' := 100312 / 100000) (c' := 104 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := h5.next (R' := 1 + 13 / 10000000) (c' := 1001 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g2 := h2.gap' (τ := 9742 / 10000) (by norm_num) (by norm_num) (by norm_num)
  have g3 := h3.gap' (τ := 7215 / 10000) (by norm_num) (by norm_num) (by norm_num)
  have g4 := h4.gap' (τ := 282 / 1000) (by norm_num) (by norm_num) (by norm_num)
  -- the defect from the third state on
  have g3 := g3.with (g2.next (R' := 3167 / 1000) (τ' := 3) (ρ' := 9743 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have g4 := g4.with (g3.next (R' := 11709 / 10000) (τ' := 3) (ρ' := 6855 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have g5 := g4.next (R' := 100312 / 100000) (τ' := 415 / 10000) (ρ' := 1472 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h2, h3, h4, h5, h6, g5.next (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩

/-- **The end of the fast case.** -/
theorem cel_fast (b0 : 295 / 1024 ≤ b ^ 2) (bp : 0 < b) (b1 : b ≤ 1) (h1 : b ^ 2 * (32 / 59) ≤ P ^ 2) (h2 : P ^ 2 ≤ 59 / 32) (P0 : 0 < P) :
    (cS0 far b P).next.a ≤ (1 + 489 / 10000) * (cS0 far b P).next.b ∧ (cS0 far b P).next.next.Gap (1 + 286 / 1000000) (161 / 10000) (673 / 10000) := by
  have b2 : 5367 / 10000 ≤ b := le_of_sq_le_sq (by linarith only [b0]) bp.le
  have k0 := cS0_ok (far := far) (R := 10000 / 5367) bp b1 (by linarith only [b2]) P0
  have o := CS.next_ok k0 (R' := 10489 / 10000) (by norm_num) (by norm_num) (by norm_num)
  have n0 : |P ^ 2 - b| ≤ 5492 / 10000 * (P ^ 2 + b) := by
    refine abs_le.2 ⟨?_, by linarith only [h2, b2]⟩
    have := mul_le_mul_of_nonneg_left b2 bp.le
    linarith only [this, h1, bp]
  have pg : P * (cS0 far b P).g = b := by show P * (1 * b / P) = b; field_simp
  have n1 : |(cS0 far b P).P - (cS0 far b P).g| ≤ 5492 / 10000 * ((cS0 far b P).P + (cS0 far b P).g) := by
    rw [← pg, show P ^ 2 - P * (cS0 far b P).g = P * (P - (cS0 far b P).g) by ring,
      show 5492 / 10000 * (P ^ 2 + P * (cS0 far b P).g) = P * (5492 / 10000 * (P + (cS0 far b P).g)) by ring, abs_mul, abs_of_pos P0] at n0
    exact le_of_mul_le_mul_left n0 P0
  have g1 : (cS0 far b P).next.Gap (10489 / 10000) (1777 / 10000) (5492 / 10000) :=
    ⟨o.b0, o.ab, o.gap, o.P0, by
      show 0 < ((if far then 0 else P ^ 2) + P / P) / 2; rw [div_self P0.ne']; split <;> positivity,
      CS.near_next bp P0 o n1 (by norm_num) (by norm_num) (by norm_num) one_pos, cS0_E bp P0 n0⟩
  exact ⟨by have := o.gap; norm_num at this ⊢; exact this, g1.next (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Mathri.Real
