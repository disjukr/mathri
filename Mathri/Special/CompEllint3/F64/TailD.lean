/-
`cjD` on the state of a step (`cjD_ok`): the last terms of `Mathri.Real.CS.Gap.tail` relative to `A`, as functions of the ratios to
`P` and `P A` (`endV`, `tail_ratio`).
-/
module

public import Mathri.Special.CompEllint3.F64.EndK
import Mathri.Special.CompEllint3.F64.EndDThree
import Mathri.Special.CompEllint3.F64.EndDReal
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {κ ρ P A x y γ ε : ℝ} {v : CVars} {t : CS}

/-- The last terms of `CS.Gap.tail` relative to `A`. -/
noncomputable def endV (x y γ ε θ : ℝ) : ℝ :=
  ε / 2 + (ε * (1 / 4) * (1 - γ) * (1 / (1 + γ)) +
    ε * (1 / 4) * (1 - γ) * (1 / 4) * (1 - (x + y) / 2 * √γ * (2 / (1 + γ)) * (2 / (1 + γ))) /
      (((x + y) / 2 + √γ) / 2 + ((1 + γ) / 2 + (x + y) / 2 * √γ * (2 / (1 + γ))) / 2) * (1 + θ))

/-- The ratios of a state near its end. -/
theorem gap_rat (h : t.Gap (1 + 286 / 1000000) (161 / 10000) ρ) : Rat (t.a / t.P) (t.b / t.P) (t.g / t.P) := by
  have P0 := h.P0
  have b0 := h.b0
  have a0 := h.a0
  have n := abs_le.1 h.near
  have xy : t.a / t.P * (t.b / t.P) = t.g / t.P := by unfold CS.g; field_simp
  have g0 : 968 / 1000 ≤ t.g / t.P := by rw [le_div_iff₀ P0]; linarith only [n.2, P0]
  have g1 : t.g / t.P ≤ 1033 / 1000 := by rw [div_le_iff₀ P0]; linarith only [n.1, P0]
  have ab : t.b / t.P ≤ t.a / t.P := div_le_div_of_nonneg_right h.ab P0.le
  have gp : t.a / t.P ≤ (1 + 286 / 1000000) * (t.b / t.P) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h.gap P0.le
  have x0 : 0 < t.a / t.P := div_pos a0 P0
  have y0 : 0 < t.b / t.P := div_pos b0 P0
  generalize t.a / t.P = x at *
  generalize t.b / t.P = y at *
  generalize t.g / t.P = γ at *
  have x1 : x ≤ 1017 / 1000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have := mul_le_mul_of_nonneg_left gp x0.le
    norm_num; linarith only [this, xy, g1]
  have y1 : 983 / 1000 ≤ y := by
    refine le_of_sq_le_sq ?_ y0.le
    have := mul_le_mul_of_nonneg_right gp y0.le
    norm_num at this ⊢; linarith only [this, xy, g0]
  exact ⟨g0, g1, y1.trans ab, x1, y1, ab.trans x1, xy, by linarith only [ab], by linarith only [gp, ab, x1]⟩

/-- `CS.Gap.tail` in ratios. -/
theorem tail_ratio (P0 : 0 < t.P) (A0 : 0 < t.A) (b0 : 0 < t.b) (a0 : 0 < t.a) (θ : ℝ) :
    t.A + t.E / (2 * t.P) + t.next.E / (2 * t.next.P) + t.next.next.E / (t.next.next.a + t.next.next.P) * (1 + θ) =
      t.A * (1 + endV (t.a / t.P) (t.b / t.P) (t.g / t.P) (t.E / (t.P * t.A)) θ) := by
  have g0 : 0 < t.g := div_pos (mul_pos a0 b0) P0
  have Pn : t.next.P = t.P * ((1 + t.g / t.P) / 2) := by show (t.P + t.g) / 2 = _; field_simp
  have P1 : 0 < t.next.P := by rw [Pn]; positivity
  have rt : √(t.a * t.b) = t.P * √(t.g / t.P) := by
    rw [show t.a * t.b = t.P ^ 2 * (t.g / t.P) by unfold CS.g; field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq P0.le]
  have an : t.next.a = t.P * ((t.a / t.P + t.b / t.P) / 2) := by show (t.a + t.b) / 2 = _; field_simp
  have bn : t.next.b = t.P * √(t.g / t.P) := rt
  have gn : t.next.g = t.P * ((t.a / t.P + t.b / t.P) / 2 * √(t.g / t.P) * (2 / (1 + t.g / t.P))) := by
    show t.next.a * t.next.b / t.next.P = _
    rw [an, bn, Pn]; field_simp
  have En : t.next.E = t.P * t.A * (t.E / (t.P * t.A) * (1 / 4) * (1 - t.g / t.P)) := by rw [CS.next_E P0.ne']; field_simp
  have w0 : 0 < √(t.g / t.P) := Real.sqrt_pos.2 (by positivity)
  have x0 : 0 < t.a / t.P := by positivity
  have y0 : 0 < t.b / t.P := by positivity
  have γ0 : 0 < t.g / t.P := by positivity
  have E2 : t.next.next.E = t.next.E * ((t.next.P - t.next.g) / (4 * t.next.P)) := CS.next_E P1.ne'
  have a2 : t.next.next.a + t.next.next.P = (t.next.a + t.next.b) / 2 + (t.next.P + t.next.g) / 2 := rfl
  rw [E2, a2, En, Pn, gn, an, bn]
  rw [show t.E / (2 * t.P) = t.A * (t.E / (t.P * t.A)) / 2 by field_simp]
  unfold endV
  generalize t.E / (t.P * t.A) = ε at *
  generalize √(t.g / t.P) = w at *
  generalize t.a / t.P = x at *
  generalize t.b / t.P = y at *
  generalize t.g / t.P = γ at *
  clear Pn P1 rt an bn gn En E2 a2 a0 b0 g0
  generalize t.P = P at *
  generalize t.A = A at *
  have d1 : 0 < (x + y) / 2 * w * (2 / (1 + γ)) := by positivity
  have d2 : 0 < 1 + γ := by linarith only [γ0]
  have e3 : (P * ((1 + γ) / 2) - P * ((x + y) / 2 * w * (2 / (1 + γ)))) / (4 * (P * ((1 + γ) / 2))) =
      1 / 4 * (1 - (x + y) / 2 * w * (2 / (1 + γ)) * (2 / (1 + γ))) := by field_simp
  have e4 : (P * ((x + y) / 2) + P * w) / 2 + (P * ((1 + γ) / 2) + P * ((x + y) / 2 * w * (2 / (1 + γ)))) / 2 =
      P * (((x + y) / 2 + w) / 2 + ((1 + γ) / 2 + (x + y) / 2 * w * (2 / (1 + γ))) / 2) := by ring
  rw [e3, e4]
  have d3 : 0 < ((x + y) / 2 + w) / 2 + ((1 + γ) / 2 + (x + y) / 2 * w * (2 / (1 + γ))) / 2 := by positivity
  generalize 1 - (x + y) / 2 * w * (2 / (1 + γ)) * (2 / (1 + γ)) = u
  generalize ((x + y) / 2 + w) / 2 + ((1 + γ) / 2 + (x + y) / 2 * w * (2 / (1 + γ))) / 2 = z at *
  field_simp
  ring

/-- `cjD` on the state of a step. -/
theorem cjD_ok (b : Bool) (h : v.Ok κ t) (hk : κ ≤ 2 ^ 34) (B : SBox t) (G : t.Gap (1 + 286 / 1000000) (161 / 10000) ρ)
    (r1 : ρ ≤ 7 / 100) {θ : ℝ} (hθ : |θ| ≤ 1 / 2 ^ 42) :
    Nd (cjD b v) t.A (endV (t.a / t.P) (t.b / t.P) (t.g / t.P) (t.E / (t.P * t.A)) θ) (61 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 64) := by
  have S := scl_of B.P B.A
  have r := gap_rat G
  have P0 := S.P0
  have PA := mul_pos P0 S.A0
  have he : |t.E / (t.P * t.A)| ≤ ρ := by rw [abs_div, abs_of_pos PA, div_le_iff₀ PA]; exact G.def'
  have hP := nd_head h.P (mul_one t.P).symm (M := 1) (e := 126 / 100 / 2 ^ 53) (by norm_num) (by norm_num) hk S.p1.1 S.p1.2 (by norm_num)
  have ha := nd_head h.a (show t.a = t.P * (t.a / t.P) by field_simp) (M := 1017 / 1000) (e := 129 / 100 / 2 ^ 53) (abs_le.2 ⟨by linarith only [r.x0], r.x1⟩)
    (by norm_num) hk S.p1.1 S.p1.2 (by norm_num)
  have hb := nd_head h.b (show t.b = t.P * (t.b / t.P) by field_simp) (M := 1017 / 1000) (e := 357 / 100 / 2 ^ 53) (abs_le.2 ⟨by linarith only [r.y0], r.y1⟩)
    (by norm_num) hk S.p1.1 S.p1.2 (by norm_num)
  have q := h.P.mul b h.A (hk.trans (by norm_num)) (hk.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun z => absurd z (by simp [P0.ne', S.A0.ne'])
  have E := endE_nd h.W (q.mono (by linarith only : κ + κ + 2 ^ 15 ≤ 2 * κ + 2 ^ 15) (by norm_num : (9 / 8 : ℝ) ≤ 4) le_rfl) PA S.x1.1 S.x1.2 hk
    (show t.W = t.P * t.A * (1 + t.E / (t.P * t.A)) by rw [CS.E, mul_add, mul_one, mul_div_cancel₀ _ PA.ne']; ring) he r1
  obtain ⟨i, g, F⟩ := endD_one b S r hP ha hb E he r1
  obtain ⟨X, Y, R, J, H⟩ := endD_two b S r hP ha hb g
  exact endD_three b S r r1 he E i F X Y R J H hθ

/-- `|endV| ≤ 0.52ρ`. -/
theorem endV_le (r : Rat x y γ) (he : |ε| ≤ ρ) {θ : ℝ} (hθ : |θ| ≤ 1 / 2 ^ 42) : |endV x y γ ε θ| ≤ 52 / 100 * ρ := by
  have r0 := (abs_nonneg _).trans he
  obtain ⟨f0, k1, near⟩ := endD_real r he hθ
  have G0 : 0 < 1 + γ := by linarith only [r.g0]
  have g : |1 - γ| ≤ 33 / 1000 := abs_le.2 ⟨by linarith only [r.g1], by linarith only [r.g0]⟩
  have i : |1 / (1 + γ)| ≤ 51 / 100 := by rw [abs_of_pos (by positivity), div_le_iff₀ G0]; linarith only [r.g0]
  unfold endV
  have t1 : |ε * (1 / 4) * (1 - γ)| ≤ 83 / 10000 * ρ := by
    have := mul_le_mul he g (abs_nonneg _) r0
    rw [show ε * (1 / 4) * (1 - γ) = ε * (1 - γ) / 4 by ring, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [this, r0]
  have t2 : |ε * (1 / 4) * (1 - γ) * (1 / (1 + γ))| ≤ 43 / 10000 * ρ := by
    rw [abs_mul]; exact (mul_le_mul t1 i (abs_nonneg _) (by positivity)).trans (by linarith only [r0])
  have D0 : 19 / 10 ≤ (x + y) / 2 + ((x - y) / 2) ^ 2 * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + (((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 / 2) * (2 / (1 + γ))) := by
    linarith only [k1]
  have t3 : ∀ D, 19 / 10 ≤ D → |ε * (1 / 4) * (1 - γ) * (1 / 4) * (-((((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 / 2) * (2 / (1 + γ))) * (2 / (1 + γ)) + 1) / D| ≤ ρ / 1000 := by
    intro D D0
    have Dp : 0 < D := by linarith only [D0]
    rw [abs_div, abs_of_pos Dp, div_le_iff₀ Dp, abs_mul, abs_mul _ (1 / 4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have a := mul_le_mul (mul_le_mul_of_nonneg_right t1 (by norm_num : (0 : ℝ) ≤ 1 / 4)) f0 (abs_nonneg _) (by positivity)
    have c := mul_le_mul_of_nonneg_left D0 (by positivity : 0 ≤ ρ / 1000)
    linarith only [a, c, r0]
  have t3 := t3 _ D0
  have n := near.trans ((by norm_num; linarith only [r0]) : 2 / 10 / 2 ^ 53 * ρ ≤ ρ / 1000)
  rw [abs_le] at t2 t3 n he ⊢
  constructor <;> linarith only [t2.1, t2.2, t3.1, t3.2, n.1, n.2, he.1, he.2, r0]

end Mathri.Special.CompEllint3.F64
