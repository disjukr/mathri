/-
`I_x(A, B)` for `A ≥ 8` and `B ≤ 1` against `x^A·(1-x)^B/B(A, B)·F(n, B, t)/(λ(1-x))` (`Mathri.Special.BetaincReg.F64.MidCheck`), along
a chain of cells in `t` from `x = 0`, where both sides vanish: an error relative to `I_x` never grows along `x` as long as the
residual of the equation is below it (`step`), so no value of `I_x` at an edge is needed.
-/
module

public import Mathri.Special.BetaincReg.F64.MidCheck
public import Mathri.Special.BetaincReg.Cmp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Set

/-- **The comparison along `x`**, relative to `I_x`. -/
theorem step {a b x0 x1 ε : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) {C C' : ℝ → ℝ}
    (cC : ContinuousOn C (Icc x0 x1)) (dC : ∀ t ∈ Ioo x0 x1, HasDerivAt C (C' t) t)
    (h : ∀ t ∈ Ioo x0 x1, |t * (1 - t) * C' t + (a - (a + b) * t) * C t - 1| ≤ ε)
    (hs : |betainc a b x0 - dn a b x0 * C x0| ≤ ε * betainc a b x0) :
    |betainc a b x1 - dn a b x1 * C x1| ≤ ε * betainc a b x1 := by
  have sub : Icc x0 x1 ⊆ Icc 0 x1 := Icc_subset_Icc_left h0
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ ε * betainc a b x1 + s * (betainc a b x1 - dn a b x1 * C x1) := by
    intro s hs1
    have cI := (inc_cont (b := b) ha (h0.trans h01) h1).mono sub
    have hd : ∀ t ∈ Ioo x0 x1, HasDerivAt (fun t => ε * betainc a b t + s * (betainc a b t - dn a b t * C t))
        (dn a b t / (t * (1 - t)) * (ε - s * (t * (1 - t) * C' t + (a - (a + b) * t) * C t - 1))) t := fun t ht => by
      have p0 : 0 < t := h0.trans_lt ht.1
      have t1 : t < 1 := ht.2.trans h1
      have y0 : 1 - t ≠ 0 := by intro h; linarith only [h, t1]
      have t0 := p0.ne'
      have di := inc_der (b := b) ha p0 t1
      refine ((di.const_mul ε).add ((di.sub ((dn_der (a := a) (b := b) p0 t1).mul (dC t ht))).const_mul s)).congr_deriv ?_
      field_simp; ring
    have mono : MonotoneOn (fun t => ε * betainc a b t + s * (betainc a b t - dn a b t * C t)) (Icc x0 x1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x0 x1)
        ((cI.const_mul ε).add ((cI.sub (((dn_cont ha h1).mono sub).mul cC)).const_mul s)) ?_ ?_
      · intro t ht; rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t ht).deriv]
        have p0 : 0 < t := h0.trans_lt ht.1
        have t1 : t < 1 := ht.2.trans h1
        refine mul_nonneg (div_nonneg (dn_pos ha hb p0 t1).le (mul_nonneg p0.le (by linarith only [t1]))) ?_
        have k := h t ht
        have k2 := le_abs_self (s * (t * (1 - t) * C' t + (a - (a + b) * t) * C t - 1))
        rw [abs_mul, hs1, one_mul] at k2
        linarith only [k, k2]
    refine le_trans ?_ (mono (left_mem_Icc.2 h01) (right_mem_Icc.2 h01) h01)
    have k := neg_abs_le (s * (betainc a b x0 - dn a b x0 * C x0))
    rw [abs_mul, hs1, one_mul] at k
    change 0 ≤ ε * betainc a b x0 + s * (betainc a b x0 - dn a b x0 * C x0)
    linarith only [k, hs]
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith only [k1, k2]

/-- `λ`. -/
noncomputable def lm (A B : ℝ) : ℝ := A + (B - 1) / 2
/-- `t` at `x`. -/
noncomputable def mt (l x : ℝ) : ℝ := (1 + x) / (1 + x + 2 * l * (1 - x))
/-- `x` at `t`. -/
noncomputable def mx (l t : ℝ) : ℝ := (t * (1 + 2 * l) - 1) / (1 - t + 2 * l * t)

section
variable {l x t : ℝ}

theorem mt_den (hl : 0 < l) (h0 : 0 ≤ x) (h1 : x < 1) : 0 < 1 + x + 2 * l * (1 - x) := by
  have := mul_pos hl (sub_pos.2 h1); linarith only [this, h0]

theorem mt_der (hl : 0 < l) (h0 : 0 ≤ x) (h1 : x < 1) : HasDerivAt (fun x => mt l x) (4 * l * mt l x ^ 2 / (1 + x) ^ 2) x := by
  have d := (mt_den hl h0 h1).ne'
  have p : (1 + x) ≠ 0 := by positivity
  refine (((hasDerivAt_id x).const_add 1).div (((hasDerivAt_id x).const_add 1).add
    (((hasDerivAt_id x).const_sub 1).const_mul (2 * l))) d).congr_deriv ?_
  simp only [id, Pi.add_apply]
  unfold mt
  field_simp; ring

theorem mt_mx (hl : 0 < l) (h0 : 0 < t) (h1 : t < 1) : mt l (mx l t) = t := by
  have d : 1 - t + 2 * l * t ≠ 0 := by have := mul_pos hl h0; intro h; linarith only [this, h, h1]
  unfold mt mx
  have e : 1 + (t * (1 + 2 * l) - 1) / (1 - t + 2 * l * t) + 2 * l * (1 - (t * (1 + 2 * l) - 1) / (1 - t + 2 * l * t)) =
      4 * l / (1 - t + 2 * l * t) := by field_simp; ring
  rw [e]; field_simp; ring

theorem mx_lt (hl : 0 < l) (h0 : 0 < t) (h1 : t < 1) : mx l t < 1 := by
  have d : 0 < 1 - t + 2 * l * t := by have := mul_pos hl h0; linarith only [this, h1]
  unfold mx; rw [div_lt_one d]; linarith only [h1]

theorem mt_mono (hl : 0 < l) {y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y < 1) : mt l x ≤ mt l y := by
  unfold mt
  rw [div_le_div_iff₀ (mt_den hl h0 (h.trans_lt h1)) (mt_den hl (h0.trans h) h1)]
  have := mul_nonneg hl.le (sub_nonneg.2 h)
  linarith only [this]

theorem mt_lt (hl : 0 < l) {y : ℝ} (h0 : 0 ≤ x) (h : x < y) (h1 : y < 1) : mt l x < mt l y := by
  unfold mt
  rw [div_lt_div_iff₀ (mt_den hl h0 (h.trans h1)) (mt_den hl (h0.trans h.le) h1)]
  have := mul_pos hl (sub_pos.2 h)
  linarith only [this]
end

/-- The function `C` of `step` for a table. -/
noncomputable def mV (P : List (List (List ℤ))) (A B x : ℝ) : ℝ := mR P (1 / lm A B ^ 2) B (mt (lm A B) x) / (lm A B * (1 - x))

/-- `P` solves the equation within `ε` for `t` in `[t0, t1)`. -/
def MOk (P : List (List (List ℤ))) (ε n B t0 t1 : ℝ) : Prop := ∀ t, t0 ≤ t → t < t1 → ∃ f', HasDerivAt (fun t => mR P n B t) f' t ∧
  |(1 - t) * (4 * t ^ 2 - n * (1 - t) ^ 2) * f' + 4 * mR P n B t * (1 - B * t) - 4 * (1 - t)| ≤ 4 * (1 - t) * ε

theorem mR_diff (P : List (List (List ℤ))) (n B t : ℝ) : DifferentiableAt ℝ (fun t => mR P n B t) t := by
  obtain ⟨f', -, -, k⟩ := t3_ok (b := ⟨0, 0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩) dz_ok dy_ok dx_ok P
  exact ((k t B n).div_const _).differentiableAt

/-- One cell of the chain. -/
theorem mid_step {P : List (List (List ℤ))} {A B ε x0 x1 : ℝ} (hA : 0 < A) (hB : 0 < B) (hl : 0 < lm A B) (h0 : 0 ≤ x0) (h01 : x0 ≤ x1)
    (h1 : x1 < 1) (h : MOk P ε (1 / lm A B ^ 2) B (mt (lm A B) x0) (mt (lm A B) x1))
    (hs : |betainc A B x0 - dn A B x0 * mV P A B x0| ≤ ε * betainc A B x0) :
    |betainc A B x1 - dn A B x1 * mV P A B x1| ≤ ε * betainc A B x1 := by
  have cC : ContinuousOn (fun x => mV P A B x) (Icc x0 x1) := fun x hx => by
    have p1 : x < 1 := hx.2.trans_lt h1
    exact (((mR_diff P _ B _).hasDerivAt.comp x (mt_der hl (h0.trans hx.1) p1)).div (((hasDerivAt_id x).const_sub 1).const_mul (lm A B))
      (mul_pos hl (sub_pos.2 p1)).ne').continuousAt.continuousWithinAt
  have R : ∀ x, x0 < x → x < x1 → ∃ d, HasDerivAt (fun x => mV P A B x) d x ∧
      |x * (1 - x) * d + (A - (A + B) * x) * mV P A B x - 1| ≤ ε := by
    intro x g0 g1
    have p0 : 0 ≤ x := h0.trans g0.le
    have p1 : x < 1 := g1.trans h1
    have y0 : 0 < 1 - x := sub_pos.2 p1
    obtain ⟨f', d, r⟩ := h (mt (lm A B) x) (mt_mono hl h0 g0.le p1) (mt_lt hl p0 g1 h1)
    have hD := mt_den hl p0 p1
    have dm := mt_der hl p0 p1
    have dc : HasDerivAt (fun x => mV P A B x) _ x :=
      (d.comp x dm).div (((hasDerivAt_id x).const_sub 1).const_mul (lm A B)) (mul_pos hl y0).ne'
    refine ⟨_, dc, ?_⟩
    have u0 : 0 < 1 - mt (lm A B) x := by
      have : 1 - mt (lm A B) x = 2 * lm A B * (1 - x) / (1 + x + 2 * lm A B * (1 - x)) := by unfold mt; field_simp; ring
      rw [this]; positivity
    refine le_of_mul_le_mul_left (a := 4 * (1 - mt (lm A B) x)) ?_ (by positivity)
    rw [← abs_of_pos (a := 4 * (1 - mt (lm A B) x)) (by positivity), ← abs_mul, abs_of_pos (a := 4 * (1 - mt (lm A B) x)) (by positivity)]
    refine le_trans (le_of_eq (congrArg _ ?_)) r
    simp only [Function.comp_apply]
    unfold mV
    generalize mR P (1 / lm A B ^ 2) B (mt (lm A B) x) = F
    have eA : A = lm A B - (B - 1) / 2 := by unfold lm; ring
    generalize lm A B = l at *
    subst eA
    have q0 := hD.ne'
    have q1 : 1 + x ≠ 0 := by positivity
    have q2 := y0.ne'
    have q3 := hl.ne'
    unfold mt
    field_simp; ring
  choose! d hd hr using R
  exact step hA hB h0 h01 h1 cC (fun x hx => hd x hx.1 hx.2) (fun x hx => hr x hx.1 hx.2) hs

end Mathri.Special.BetaincReg.F64
