/-
The last step of `zeta(s, q)`: the bracket `x/(s-1) + 1/2 + a(B2/2! + …)` as a pair (`brk`), its product with the power
at `x = q + 7`, and the sum with the terms before (`tail_core`).
-/
module

public import Mathri.Special.Zeta.F64.Fn
public import Mathri.Special.Zeta.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `a - 1` is a binary64 for a binary64 `1 < a < 2^53`. -/
theorem sub_one_grid {A : ℝ} (hg : OnGrid A) (h1 : 1 < A) (h2 : A < 2 ^ 53) :
    OnGrid (A - 1) ∧ 1 / 2 ^ 52 ≤ A - 1 := by
  have h0 : 0 < A := by linarith only [h1]
  obtain ⟨k, k1, k2⟩ := exists_mem_Ico_zpow h0 (by norm_num : (1 : ℝ) < 2)
  have hk0 : 0 < k + 1 := by
    have := h1.trans k2
    rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num, zpow_lt_zpow_iff_right₀ (by norm_num)] at this
    exact this
  have hk1 : k < 53 := by
    have := k1.trans_lt h2
    rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, zpow_lt_zpow_iff_right₀ (by norm_num)] at this
    exact this
  obtain ⟨n, hn⟩ := exists_int_of_le hg k (by rwa [abs_of_pos h0])
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = 52 - j := ⟨(52 - k).toNat, by omega⟩
  have hp : (0 : ℝ) < 2 ^ (k - 52) := by positivity
  have e1 : (1 : ℝ) = ((2 ^ j : ℤ) : ℝ) * 2 ^ (k - 52) := by
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), show (j : ℤ) + (k - 52) = 0 by omega, zpow_zero]
  have hA : A - 1 = ((n - 2 ^ j : ℤ) : ℝ) * 2 ^ (k - 52) := by
    rw [Int.cast_sub, sub_mul, ← hn, ← e1]
  have hpos : 0 < n - 2 ^ j := by
    have : 0 < ((n - 2 ^ j : ℤ) : ℝ) := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hp.le
      rw [← hA] at this; linarith only [this, h1]
    exact_mod_cast this
  constructor
  · refine ⟨n - 2 ^ j, k - 52, hA, ?_, by omega⟩
    have hlt : ((n - 2 ^ j : ℤ) : ℝ) < 2 ^ (53 : ℤ) := by
      refine lt_of_mul_lt_mul_right ?_ hp.le
      rw [← hA, ← zpow_add₀ (by norm_num), show (53 : ℤ) + (k - 52) = k + 1 by ring]
      linarith only [k2]
    rw [abs_of_pos hpos]; exact_mod_cast hlt
  · have h3 : (1 : ℝ) ≤ ((n - 2 ^ j : ℤ) : ℝ) := by exact_mod_cast hpos
    rw [hA]
    calc (1 : ℝ) / 2 ^ 52 = 1 * 2 ^ (-52 : ℤ) := by norm_num
      _ ≤ _ := mul_le_mul h3 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
        (by linarith only [h3])

theorem v1 : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [show val (d64 wOne) = ((1 : ℚ) : ℝ) from this.2]; norm_num⟩

theorem vH : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2 := by
  have := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [show val (d64 wHalf) = ((1 / 2 : ℚ) : ℝ) from this.2]; norm_num⟩

private theorem tiny0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 := by
  rw [one_div, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- A quotient, `x` above `2^-300`. -/
theorem op_div {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h0 : val b ≠ 0) (h1 : 1 / 2 ^ 300 ≤ |val a / val b|)
    (h : |val a / val b| ≤ 2 ^ 1000) :
    Fin64 (a / b) ∧ |val (a / b) - val a / val b| ≤ 101 / 100 / 2 ^ 53 * |val a / val b| := by
  have f := div_fin fa fb h0 (h.trans big900)
  refine ⟨f, ?_⟩
  rw [div_val fb f]
  have r := rerr (val a / val b)
  have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 300) := tiny0.trans (by norm_num)
  linarith only [r, h1, this]

/-- `v = 1/x` and `a = sv` from `X` next to `x`. -/
theorem av {s X : Binary64} (fs : Fin64 s) (s0 : 1 ≤ val s) (s1 : val s ≤ 2048) (fX : Fin64 X) {x : ℝ} (x0 : 7 ≤ x)
    (x1 : x ≤ 2 ^ 76) (h : |x - val X| ≤ 102 / 100 / 2 ^ 52 * x) :
    App (d64 wOne / X) (1 / x) (1 / x) 2 ∧ App (s * (d64 wOne / X)) (val s / x) (val s / x) 3 ∧
      |val (s * (d64 wOne / X)) - val s / x| ≤ 41 / 10 / 2 ^ 53 * (val s / x) := by
  obtain ⟨f1, e1⟩ := v1
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have p : 0 < x := by linarith only [x0]
  have X0 : 0 < val X := by linarith only [h2, x0]
  have q0 : 0 < 1 / x := one_div_pos.2 p
  have q1 : 1 / x ≤ 1 / 7 := by rw [div_le_div_iff₀ p (by norm_num)]; linarith only [x0]
  have q2 : 1 / 2 ^ 76 ≤ 1 / x := one_div_le_one_div_of_le p x1
  have d : |1 / val X - 1 / x| ≤ 103 / 100 / 2 ^ 52 * (1 / x) := by
    rw [show 1 / val X - 1 / x = (x - val X) / val X * (1 / x) by field_simp, abs_mul, abs_of_pos q0, abs_div,
      abs_of_pos X0]
    refine mul_le_mul_of_nonneg_right ?_ q0.le
    rw [div_le_iff₀ X0]; linarith only [h, h1, h2, p]
  have t := abs_le.1 d
  have i0 : 0 < 1 / val X := one_div_pos.2 X0
  obtain ⟨fv, ev⟩ := op_div f1 fX X0.ne' (by
    rw [e1, abs_of_pos i0]; norm_num at t q2 ⊢; linarith only [t.1, q2, q0]) (by
    rw [e1, abs_of_pos i0]; norm_num at t q1 ⊢; linarith only [t.2, q1, q0])
  rw [e1, abs_of_pos i0] at ev
  generalize d64 wOne / X = v at *
  have ev2 : |val v - 1 / x| ≤ 308 / 100 / 2 ^ 53 * (1 / x) := by
    have := abs_sub_le (val v) (1 / val X) (1 / x)
    linarith only [this, ev, d, t.2, q0]
  have A0 : 1 / x ≤ val s / x := by rw [div_le_div_iff₀ p p]; exact mul_le_mul_of_nonneg_right s0 p.le
  have A1 : val s / x ≤ 2048 * (1 / x) := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right s1 q0.le
  have m : |val s * val v - val s / x| ≤ 308 / 100 / 2 ^ 53 * (val s / x) := by
    rw [show val s * val v - val s / x = val s * (val v - 1 / x) by ring, abs_mul, abs_of_pos (by linarith only [s0])]
    refine (mul_le_mul_of_nonneg_left ev2 (by linarith only [s0])).trans (le_of_eq (by ring))
  have m2 := abs_le_of_sub m
  have a0 : 0 < val s / x := by linarith only [A0, q0]
  rw [abs_of_pos a0] at m2
  obtain ⟨fa, -, ea⟩ := op_mul fs fv (by norm_num at m2 A1 q1 ⊢; linarith only [m2, A1, q1])
  have ea2 : |val (s * v) - val s / x| ≤ 41 / 10 / 2 ^ 53 * (val s / x) := by
    have := abs_sub_le (val (s * v)) (val s * val v) (val s / x)
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 76) := tiny0.trans (by norm_num)
    linarith only [this, ea, m, m2, a0, n, q2, A0]
  have lo : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 76 := by norm_num
  exact ⟨⟨fv, (abs_of_pos q0).le, lo.trans q2, by norm_num at q1 ⊢; linarith only [q1], by
      push_cast; linarith only [ev2, q0]⟩,
    ⟨fa, (abs_of_pos a0).le, lo.trans (q2.trans A0), by norm_num at q1 A1 ⊢; linarith only [q1, A1], by
      push_cast; linarith only [ea2, a0]⟩, ea2⟩

/-- The bracket of `tailF`. -/
def brkF (b : Bool) (s ql X : Binary64) : Binary64 × Binary64 :=
  let v := d64 wOne / X
  let s1 := s - d64 wOne
  let iv := d64 wOne / s1
  let j := X * iv
  let jl := (ql - pdTP (!b) j s1 X) * iv
  let h := t2s j (d64 wHalf)
  (h.1, h.2 + (jl + corrF b (s * v) v))

/-- `x/(s-1)` as `j + jl`. -/
theorem quo (b : Bool) {s ql X : Binary64} (fs : Fin64 s) (s0 : 1 + 1 / 2 ^ 52 ≤ val s) (s1 : val s ≤ 2048)
    (fl : Fin64 ql) (fX : Fin64 X) {x : ℝ} (ex : x = val X + val ql) (hl : |val ql| ≤ 102 / 100 / 2 ^ 52 * x) (x0 : 7 ≤ x)
    (x1 : x ≤ 2 ^ 76) :
    let s1 := s - d64 wOne
    let iv := d64 wOne / s1
    let j := X * iv
    let jl := (ql - pdTP (!b) j s1 X) * iv
    let r := x / (val s - 1)
    1 / 2 ^ 11 * 7 ≤ r ∧ r ≤ 2 ^ 128 ∧ Fin64 j ∧ Fin64 jl ∧ |val j - r| ≤ 5 / 2 ^ 53 * r ∧
      |val jl| ≤ 5 / 2 ^ 53 * r ∧ |val j + val jl - r| ≤ 1 / 2 ^ 100 * r := by
  intro σ iv j jl r
  obtain ⟨f1, e1⟩ := v1
  obtain ⟨t, ht⟩ : ∃ t, t = val s - 1 := ⟨_, rfl⟩
  have t0 : 1 / 2 ^ 52 ≤ t := by linarith only [ht, s0]
  have t1 : t ≤ 2047 := by linarith only [ht, s1]
  have tp : 0 < t := lt_of_lt_of_le (by positivity) t0
  have hσ : Fin64 σ ∧ val σ = t := by
    obtain ⟨f, v, -⟩ := op_sub fs f1 (by rw [e1, ← ht, abs_of_pos tp]; exact t1.trans (by norm_num))
    rw [e1, roundAt_of_onGrid (sub_one_grid (onGrid_val fs) (by linarith only [ht, tp]) (by linarith only [s1])).1, ← ht] at v
    exact ⟨f, v⟩
  obtain ⟨fσ, vσ⟩ := hσ
  have er : r = x / t := by rw [ht]
  clear_value σ
  have it0 : 0 < 1 / t := one_div_pos.2 tp
  have it1 : 1 / 2 ^ 11 ≤ 1 / t := one_div_le_one_div_of_le tp (by linarith only [t1])
  have it2 : 1 / t ≤ 2 ^ 52 := by rw [div_le_iff₀ tp]; linarith only [t0]
  obtain ⟨fi, ei⟩ := op_div f1 fσ (by rw [vσ]; exact tp.ne') (by
    rw [e1, vσ, abs_of_pos it0]; exact le_trans (by norm_num) it1) (by
    rw [e1, vσ, abs_of_pos it0]; exact it2.trans (by norm_num))
  rw [e1, vσ, abs_of_pos it0] at ei
  change Fin64 iv at fi
  change |val iv - _| ≤ _ at ei
  clear_value iv
  obtain ⟨i1, i2⟩ := abs_le.1 ei
  have xp : 0 < x := by linarith only [x0]
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have r1 : r = x * (1 / t) := by rw [er]; ring
  have rl : 1 / 2 ^ 11 * 7 ≤ r := by
    rw [r1]; have := mul_le_mul x0 it1 (by positivity) xp.le; linarith only [this]
  have ru : r ≤ 2 ^ 128 := by
    rw [r1]; exact (mul_le_mul x1 it2 it0.le (by positivity)).trans (by norm_num)
  have rt : r * t = x := by rw [er]; field_simp
  clear_value r
  have r0 : 0 < r := lt_of_lt_of_le (by norm_num) rl
  -- `j`
  have ivp : 0 < val iv := by linarith only [i1, it0]
  have a1 : |val X * val iv - r| ≤ 306 / 100 / 2 ^ 53 * r := by
    have e : val X * val iv - r = x * (val iv - 1 / t) - val ql * val iv := by rw [r1, ex]; ring
    have b1 := pm (abs_of_pos xp).le ei
    have b2 := pm hl (show |val iv| ≤ (1 + 1 / 2 ^ 50) * (1 / t) by rw [abs_of_pos ivp]; linarith only [i2, it0])
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add b1 b2).trans ?_)
    rw [r1] at r0 ⊢
    linarith only [r0]
  have a2 := abs_le_of_sub a1
  rw [abs_of_pos r0] at a2
  obtain ⟨fj, -, ej⟩ := op_mul fX fi (by norm_num at ru a2 ⊢; linarith only [ru, a2])
  change Fin64 j at fj
  change |val j - _| ≤ _ at ej
  clear_value j
  have ej2 : |val j - r| ≤ 407 / 100 / 2 ^ 53 * r := by
    have := abs_sub_le (val j) (val X * val iv) r
    linarith only [this, ej, a1, a2, r0, tiny0, rl]
  obtain ⟨j1, j2⟩ := abs_le.1 ej2
  have jp : 0 < val j := by linarith only [j1, r0]
  -- the residual
  have a3 : |val j * t - x| ≤ 407 / 100 / 2 ^ 53 * x := by
    rw [show val j * t - x = (val j - r) * t by rw [sub_mul, rt], abs_mul, abs_of_pos tp]
    refine (mul_le_mul_of_nonneg_right ej2 tp.le).trans (le_of_eq ?_)
    rw [mul_assoc, rt]
  have a4 : |val j * t - val X| ≤ 62 / 10 / 2 ^ 53 * x := by
    have := abs_add_le (val j * t - x) (val ql)
    rw [show val j * t - x + val ql = val j * t - val X by rw [ex]; ring] at this
    linarith only [this, a3, hl, xp]
  have a3' := (abs_le.1 a3).1
  obtain ⟨fp, ep⟩ := resid (!b) fj fσ fX (by rw [abs_of_pos jp]; norm_num at rl ⊢; linarith only [rl, j1])
    (by rw [abs_of_pos jp]; norm_num at ru ⊢; linarith only [ru, j2]) (by rw [vσ, abs_of_pos tp]; exact le_trans (by norm_num) t0)
    (by rw [vσ, abs_of_pos tp]; exact t1.trans (by norm_num)) (by
      rw [vσ, abs_of_pos (mul_pos jp tp)]; linarith only [a4, a3', xp])
  rw [vσ] at ep
  have n0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * x := tiny0.trans (by norm_num; linarith only [x0])
  have ep2 : |val (pdTP (!b) j σ X) - (val j * t - val X)| ≤ 63 / 10 / 2 ^ 106 * x := by linarith only [ep, a4, n0, xp]
  have bp := abs_le_of_sub ep2
  have xB : x ≤ 2 ^ 76 := x1
  have eδ : val ql - (val j * t - val X) = x - val j * t := by rw [ex]; ring
  have a5 : |val ql - val (pdTP (!b) j σ X)| ≤ 41 / 10 / 2 ^ 53 * x ∧
      |val ql - val (pdTP (!b) j σ X) - (x - val j * t)| ≤ 63 / 10 / 2 ^ 106 * x := by
    have h : |val ql - val (pdTP (!b) j σ X) - (x - val j * t)| ≤ 63 / 10 / 2 ^ 106 * x := by
      rw [← eδ, show val ql - val (pdTP (!b) j σ X) - (val ql - (val j * t - val X)) =
        -(val (pdTP (!b) j σ X) - (val j * t - val X)) by ring, abs_neg]; exact ep2
    refine ⟨?_, h⟩
    have := abs_le_of_sub h
    rw [abs_sub_comm x] at this
    linarith only [this, a3, xp]
  obtain ⟨a5, a6⟩ := a5
  obtain ⟨fd, -, ed⟩ := op_sub fl fp (a5.trans (by norm_num at xB ⊢; linarith only [xB]))
  have ed2 : |val (ql - pdTP (!b) j σ X) - (x - val j * t)| ≤ 11 / 2 ^ 106 * x := by
    have := abs_sub_le (val (ql - pdTP (!b) j σ X)) (val ql - val (pdTP (!b) j σ X)) (x - val j * t)
    linarith only [this, ed, a5, a6, n0, xp]
  have δ : (x - val j * t) * (1 / t) = r - val j := by rw [er]; field_simp
  have a7 : |x - val j * t| ≤ 407 / 100 / 2 ^ 53 * x := by rw [abs_sub_comm]; exact a3
  have b1 := pm ed2 (show |val iv| ≤ (1 + 1 / 2 ^ 50) * (1 / t) by rw [abs_of_pos ivp]; linarith only [i2, it0])
  have b2 := pm a7 ei
  have b3 : |val (ql - pdTP (!b) j σ X) * val iv - (r - val j)| ≤ 16 / 2 ^ 106 * r := by
    rw [← δ, show val (ql - pdTP (!b) j σ X) * val iv - (x - val j * t) * (1 / t) =
      (val (ql - pdTP (!b) j σ X) - (x - val j * t)) * val iv + (x - val j * t) * (val iv - 1 / t) by ring]
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    rw [r1] at r0 ⊢
    linarith only [r0]
  have b4 := abs_le_of_sub b3
  rw [abs_sub_comm r] at b4
  obtain ⟨fjl, -, ejl⟩ := op_mul fd fi (by norm_num at ru b4 ej2 ⊢; linarith only [ru, b4, ej2, r0])
  change Fin64 jl at fjl
  change |val jl - _| ≤ _ at ejl
  have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * r := tiny0.trans (by norm_num at rl ⊢; linarith only [rl])
  have b5 : |val jl - (r - val j)| ≤ 1 / 2 ^ 100 * r := by
    have := abs_sub_le (val jl) (val (ql - pdTP (!b) j σ X) * val iv) (r - val j)
    linarith only [this, ejl, b3, b4, ej2, n1, r0]
  refine ⟨rl, ru, fj, fjl, by linarith only [ej2, r0], ?_, ?_⟩
  · have := abs_le_of_sub b5
    rw [abs_sub_comm r] at this
    linarith only [this, ej2, r0]
  · rwa [show val j + val jl - r = val jl - (r - val j) by ring]

/-- **The bracket.** With `A = x/(s-1) + 1/2` and the corrections `a·em(…)`, whose majorant is `K`. -/
theorem brk (b : Bool) {s ql X : Binary64} (fs : Fin64 s) (s0 : 1 + 1 / 2 ^ 52 ≤ val s) (s1 : val s ≤ 2048)
    (fl : Fin64 ql) (fX : Fin64 X) {x : ℝ} (ex : x = val X + val ql) (hl : |val ql| ≤ 102 / 100 / 2 ^ 52 * x) (x0 : 7 ≤ x)
    (x1 : x ≤ 2 ^ 76) (hr : x / (val s - 1) ≤ 2 ^ 64) {A K a : ℝ} (hA : A = x / (val s - 1) + 1 / 2) (ha : a = val s / x)
    (hK : K = a * em a (1 / x) bM 1) :
    Fin64 (brkF b s ql X).1 ∧ Fin64 (brkF b s ql X).2 ∧ |val (brkF b s ql X).1 - A| ≤ 7 / 2 ^ 53 * A ∧
      |val (brkF b s ql X).2| ≤ 102 / 100 * K + 8 / 2 ^ 53 * A ∧ 1 / 2 ≤ A ∧ A ≤ 2 ^ 64 + 1 ∧ 0 < a ∧ a / 12 ≤ K ∧ K ≤ 2 ^ 200 ∧
      |a * em a (1 / x) bR 1| ≤ K ∧
      |val (brkF b s ql X).1 + val (brkF b s ql X).2 - (A + a * em a (1 / x) bR 1)| ≤
        1 / 2 ^ 95 * A + 1 / 2 ^ 53 * (763 / 100 * (a / 12) + 20 * (K - a / 12) + 203 / 100 * K) := by
  obtain ⟨r0, -, fj, fjl, ej, bjl, ejl⟩ := quo b fs s0 s1 fl fX ex hl x0 x1
  have xp : 0 < x := by linarith only [x0]
  obtain ⟨hv, ha', ea⟩ := av fs (by linarith only [s0]) s1 fX x0 x1 (by rw [ex, add_sub_cancel_left, ← ex]; exact hl)
  rw [← ha] at ha' ea
  have a1 : a ≤ 300 := by rw [ha, div_le_iff₀ xp]; linarith only [s1, x0]
  have v1 : 1 / x ≤ 1 := by rw [div_le_iff₀ xp]; linarith only [x0]
  have v2 : 1 / 2 ^ 76 ≤ 1 / x := one_div_le_one_div_of_le xp x1
  have a2 : 1 / x ≤ a := by rw [ha, div_le_div_iff₀ xp xp]; exact mul_le_mul_of_nonneg_right (by linarith only [s0]) xp.le
  have n90 : (1 : ℝ) / 2 ^ 90 ≤ 1 / 2 ^ 76 := by norm_num
  have ap := ha'.pos
  obtain ⟨k1, k2⟩ := corr_size b ha' hv a1 v1 (n90.trans v2) (n90.trans (v2.trans a2))
  have c1 := corr_app b ha' hv a1 v1 (n90.trans v2) (n90.trans (v2.trans a2))
  have c2 := corr_sharp b ha' hv a1 v1 (n90.trans v2) (n90.trans (v2.trans a2)) ea (by norm_num)
  have k3 : a * (em a (1 / x) bM 1 - 1 / 12) = K - a / 12 := by rw [hK]; ring
  have k4 : a / 12 ≤ K := by rw [hK]; have := mul_le_mul_of_nonneg_left k1 ap.le; linarith only [this]
  rw [k3] at c2
  rw [← hK] at c1 k2
  have b1 := c1.bnd (by norm_num)
  have fc := c1.fin
  have cK := c1.abs
  obtain ⟨vH1, vH2⟩ := vH
  have Kp : 0 < K := by linarith only [k4, ap]
  have Klo : 1 / 2 ^ 80 ≤ K := by linarith only [v2, a2, k4]
  unfold brkF
  dsimp only at fj fjl ej bjl ejl ⊢
  generalize corrF b (s * (d64 wOne / X)) (d64 wOne / X) = c at *
  generalize (ql - pdTP (!b) (X * (d64 wOne / (s - d64 wOne))) (s - d64 wOne) X) * (d64 wOne / (s - d64 wOne)) = jl at *
  generalize X * (d64 wOne / (s - d64 wOne)) = j at *
  generalize x / (val s - 1) = r at *
  generalize a * em a (1 / x) bR 1 = R at *
  have rA : r = A - 1 / 2 := by rw [hA]; ring
  subst rA
  clear hA ex hl c1 hK k3 hv ha'
  have A0 : 1 / 2 ≤ A := by linarith only [r0]
  have bj := abs_le_of_sub ej
  rw [abs_of_nonneg (a := A - 1 / 2) (by linarith only [A0])] at bj
  obtain ⟨fh1, fh2, vh1, vh⟩ := t2s_spec fj vH1 (by norm_num at hr bj ⊢; linarith only [hr, bj]) (by rw [vH2]; norm_num)
  rw [vH2] at vh1 vh
  have rh := rerr (val j + 1 / 2)
  rw [← vh1] at rh
  have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * A := tiny0.trans (by norm_num; linarith only [A0])
  have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * K := tiny0.trans (by norm_num at Klo ⊢; linarith only [Klo])
  have e1 : |val j + 1 / 2 - A| ≤ 5 / 2 ^ 53 * A := by
    rw [show val j + 1 / 2 - A = val j - (A - 1 / 2) by ring]; linarith only [ej, A0]
  have b2 := abs_le_of_sub e1
  rw [abs_of_pos (a := A) (by linarith only [A0])] at b2
  have e2 := abs_sub_le (val (t2s j (d64 wHalf)).1) (val j + 1 / 2) A
  have e3 : |val (t2s j (d64 wHalf)).2| ≤ 101 / 100 / 2 ^ 53 * A := by
    rw [show val (t2s j (d64 wHalf)).2 = -(val (t2s j (d64 wHalf)).1 - (val j + 1 / 2)) by linarith only [vh], abs_neg]
    linarith only [rh, b2, n1, A0]
  have hA2 : A ≤ 2 ^ 64 + 1 := by linarith only [hr]
  generalize (t2s j (d64 wHalf)).1 = h1 at *
  generalize (t2s j (d64 wHalf)).2 = h2 at *
  have b3 := abs_add_le (val jl) (val c)
  obtain ⟨f3, -, r3⟩ := op_add fjl fc (by norm_num at hr bjl b1 k2 ⊢; linarith only [hr, bjl, b1, k2, b3])
  have b4 := abs_le_of_sub r3
  have b5 := abs_add_le (val h2) (val (jl + c))
  obtain ⟨f4, -, r4⟩ := op_add fh2 f3 (by
    norm_num at hr bjl b1 k2 hA2 e3 b3 b4 ⊢; linarith only [hr, bjl, b1, k2, b3, b4, b5, e3, hA2])
  refine ⟨fh1, f4, by linarith only [e1, e2, rh, b2, n1, A0], ?_, A0, hA2, ap, k4, k2, cK, ?_⟩
  · have b6 := abs_le_of_sub r4
    linarith only [b6, b5, b4, b3, b1, bjl, e3, n1, n2, A0, Kp]
  · have t := abs_add_le (val (h2 + (jl + c)) - (val h2 + val (jl + c))) (val (jl + c) - (val jl + val c))
    have t2 := abs_add_le (val j + val jl - (A - 1 / 2)) (val c - R)
    have t3 := abs_add_le (val (h2 + (jl + c)) - (val h2 + val (jl + c)) + (val (jl + c) - (val jl + val c)))
      (val j + val jl - (A - 1 / 2) + (val c - R))
    rw [show val (h2 + (jl + c)) - (val h2 + val (jl + c)) + (val (jl + c) - (val jl + val c)) +
      (val j + val jl - (A - 1 / 2) + (val c - R)) = val h1 + val (h2 + (jl + c)) - (A + R) by linarith only [vh]] at t3
    linarith only [t, t2, t3, r3, r4, b3, b4, b5, b1, bjl, e3, n1, n2, A0, Kp, c2, ejl, k4, ap]

theorem tailF_eq (b : Bool) (s ql X S L : Binary64) (P : Binary64 × Binary64 × Binary64) : tailF b s ql X S L P =
    let H := brkF b s ql X
    let p := P.1 * H.1
    let R := t2s S p
    R.1 + (R.2 + (L + (ma b P.1 H.2 (pdTP (!b) P.1 H.1 p) + P.2.1 * (H.1 + H.2)))) := rfl

/-- **The last step.** `M` is above all terms together. -/
theorem tail_core (b : Bool) {S L T W h hl : Binary64} (fS : Fin64 S) (fL : Fin64 L) (fT : Fin64 T) (fW : Fin64 W) (fh : Fin64 h)
    (fl : Fin64 hl) {A K C ε M : ℝ} (S0 : 0 ≤ val S) (T0 : val T = 0 ∨ (2 : ℝ) ^ (-882 : ℤ) ≤ val T)
    (aW : |val W| ≤ 16 / 10000 * val T) (eh : |val h - A| ≤ 7 / 2 ^ 53 * A) (bl : |val hl| ≤ 102 / 100 * K + 8 / 2 ^ 53 * A)
    (A0 : 1 / 2 ≤ A) (A1 : A ≤ 2 ^ 64 + 1) (K0 : 0 ≤ K) (K1 : K ≤ 2 ^ 200) (hC : |val h + val hl - C| ≤ ε)
    (hM : val S + val T * A ≤ M) (hL : |val L| ≤ 162 / 100000 * M + 1 / 2 ^ 985) (TK : val T * K ≤ 1 / 100 * M) (M1 : M ≤ 2 ^ 898) :
    let p := T * h
    let R := t2s S p
    let r := R.1 + (R.2 + (L + (ma b T hl (pdTP (!b) T h p) + W * (h + hl))))
    Fin64 r ∧ |val r| ≤ 2 ^ (1000 : ℤ) ∧ ∃ z, val r = Model.roundAt fmt z ∧
      |z - (val S + val L + (val T + val W) * C)| ≤
        1 / 2 ^ 53 * (12 / 1000 * M + 52 / 10 * (val T * K)) + 1002 / 1000 * (val T * ε) + 1 / 2 ^ 990 := by
  intro p R
  change Fin64 (R.1 + (R.2 + (L + (ma b T hl (pdTP (!b) T h p) + W * (h + hl))))) ∧
    |val (R.1 + (R.2 + (L + (ma b T hl (pdTP (!b) T h p) + W * (h + hl)))))| ≤ 2 ^ (1000 : ℤ) ∧
      ∃ z, val (R.1 + (R.2 + (L + (ma b T hl (pdTP (!b) T h p) + W * (h + hl))))) = Model.roundAt fmt z ∧ _
  have t0 : 0 ≤ val T := by
    rcases T0 with h | h
    · exact h.ge
    · exact (two_zpow_pos _).le.trans h
  have TA := mul_nonneg t0 (show 0 ≤ A by linarith only [A0])
  have TKp := mul_nonneg t0 K0
  have M0 : 0 ≤ M := by linarith only [hM, S0, TA]
  have hT : val T ≤ 2 * M := by
    have := mul_le_mul_of_nonneg_left A0 t0; linarith only [this, hM, S0]
  have at0 := abs_of_nonneg t0
  have q1 : |val T * val h - val T * A| ≤ 7 / 2 ^ 53 * (val T * A) := by
    rw [← mul_sub]; have := pm at0.le eh; linarith only [this]
  have q2 : |val T * val hl| ≤ 102 / 100 * (val T * K) + 8 / 2 ^ 53 * (val T * A) := by
    have := pm at0.le bl; linarith only [this]
  have q3 := abs_le_of_sub q1
  rw [abs_of_nonneg TA] at q3
  obtain ⟨h1, h2⟩ := abs_le.1 eh
  have hp : 0 < val h := by linarith only [h1, A0]
  have c : ∀ y : ℝ, |y| ≤ 100 * M + 100 → |y| ≤ 2 ^ 1000 := fun y hy => by
    have : (100 : ℝ) * 2 ^ 898 + 100 ≤ 2 ^ 1000 := by norm_num
    linarith only [hy, this, M1]
  have z1000 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_num
  obtain ⟨fp, fe, ee⟩ := prod (!b) fT fh (by rw [abs_of_pos hp]; norm_num; linarith only [h1, A0])
    (by rw [abs_of_pos hp]; norm_num at A1 h2 ⊢; linarith only [h2, A1])
    (T0.imp id fun g => ⟨by rwa [at0], by
      rw [at0]; have : (2 : ℝ) * 2 ^ 898 ≤ 2 ^ (900 : ℤ) := by norm_num
      linarith only [this, hT, M1]⟩)
    (by rw [z1000]; exact c _ (by linarith only [q3, hM, S0, M0]))
  have rp := rerr (val T * val h)
  rw [← mul_val fp] at rp
  change Fin64 p at fp
  change |val p - _| ≤ _ at rp
  change Fin64 (pdTP (!b) T h p) at fe
  change val p + val (pdTP (!b) T h p) = _ at ee
  have e0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have e1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
  have e2 : (1 : ℝ) / 2 ^ 998 = 1 / 2 ^ 1000 * 4 := by norm_num
  have e3 : (1 : ℝ) / 2 ^ 990 = 1 / 2 ^ 1000 * 1024 := by norm_num
  have e4 : (1 : ℝ) / 2 ^ 985 = 1 / 2 ^ 1000 * 32768 := by norm_num
  have e5 : (1 : ℝ) / 2 ^ 1000 * 32768 ≤ 1 / 100 := by norm_num
  rw [e4] at hL
  have eM : 1 / 2 ^ 1000 * M ≤ 1 / 2 ^ 90 * M := mul_le_mul_of_nonneg_right (by norm_num) M0
  have be : |val (pdTP (!b) T h p)| ≤ 102 / 100 / 2 ^ 53 * (val T * A) + 1 / 2 ^ 1000 := by
    rw [show val (pdTP (!b) T h p) = -(val p - val T * val h) by linarith only [ee], abs_neg]
    linarith only [rp, q3, TA]
  clear_value p
  generalize pdTP (!b) T h p = e at *
  have M950 : (100 : ℝ) * M + 100 ≤ 2 ^ 990 := by
    have : (100 : ℝ) * 2 ^ 898 + 100 ≤ 2 ^ 990 := by norm_num
    linarith only [this, M1]
  obtain ⟨fm, em⟩ := ma_rn b fT fl fe (M := 100 * M + 100) (by linarith only [q2, TK, hM, S0, M0, TA])
    (by linarith only [be, e1, hM, S0, M0, TA]) M950
  have a1 := abs_add_le (val T * val hl) (val e)
  have bm := abs_le_of_sub em
  generalize F64.ma b T hl e = m at *
  -- `W(h + hl)`
  have a2 := abs_add_le (val h) (val hl)
  have ah : |val h| ≤ (1 + 7 / 2 ^ 53) * A := by rw [abs_of_pos hp]; linarith only [h2]
  obtain ⟨fg, -, eg⟩ := op_add fh fl (by norm_num at ah bl A1 K1 ⊢; linarith only [ah, bl, A1, K1, a2])
  have bg0 : |val h + val hl| ≤ (1 + 1 / 2 ^ 49) * A + 102 / 100 * K := by linarith only [a2, ah, bl, A0]
  have eg2 : |val (h + hl) - (val h + val hl)| ≤ 102 / 100 / 2 ^ 53 * A + 103 / 100 / 2 ^ 53 * K + 1 / 2 ^ 1000 := by
    linarith only [eg, bg0, A0, K0]
  have bg : |val (h + hl)| ≤ (1 + 1 / 2 ^ 48) * A + 103 / 100 * K + 1 / 2 ^ 1000 := by
    have := abs_le_of_sub eg2; linarith only [this, bg0, A0, K0]
  have w1 := pm aW bg
  have w2 := pm aW eg2
  have eT : 1 / 2 ^ 1000 * val T ≤ 1 / 2 ^ 80 * M := by
    have := mul_le_mul_of_nonneg_left hT e0.le; linarith only [this, eM, M0]
  have w3 : |val W * val (h + hl)| ≤ 1602 / 1000000 * (val T * A) + 165 / 100000 * (val T * K) + 1 / 2 ^ 80 * M := by
    linarith only [w1, eT, TA, TKp, M0]
  have w4 : |val W * (val (h + hl) - (val h + val hl))| ≤
      164 / 100000 / 2 ^ 53 * (val T * A) + 165 / 100000 / 2 ^ 53 * (val T * K) + 1 / 2 ^ 80 * M := by
    linarith only [w2, eT, TA, TKp, M0]
  clear w1 w2
  obtain ⟨fw, -, ew⟩ := op_mul fW fg (c _ (by linarith only [w3, hM, S0, TK, M0, TA]))
  have bw := abs_le_of_sub ew
  generalize val (h + hl) = g at *
  have a3 := abs_add_le (val m) (val (W * (h + hl)))
  obtain ⟨f5, -, r5⟩ := op_add fm fw (c _ (by linarith only [a3, bm, bw, w3, a1, q2, be, hM, S0, TK, M0, TA, e1, e2]))
  have b5 := abs_le_of_sub r5
  generalize m + W * (h + hl) = pl at *
  have a4 := abs_add_le (val L) (val pl)
  have b5' : |val pl| ≤ 1003 / 1000 * (102 / 100 * (val T * K)) + 163 / 100000 * M + 1 / 2 ^ 1000 * 10 := by
    linarith only [b5, a3, bm, bw, w3, a1, q2, be, hM, S0, TKp, TK, M0, TA, e2]
  obtain ⟨f6, -, r6⟩ := op_add fL f5 (c _ (by linarith only [a4, b5', hL, TK, M0, e1, e5]))
  have b6 := abs_le_of_sub r6
  -- `S + p`
  have aS := abs_of_nonneg S0
  have bp := abs_le_of_sub rp
  have s1 := abs_add_le (val S) (val p)
  have big : 2 * M + 1 ≤ 2 ^ 900 := by
    have : (2 : ℝ) * 2 ^ 898 + 1 ≤ 2 ^ 900 := by norm_num
    linarith only [this, M1]
  obtain ⟨f7, f8, v7, e7⟩ := t2s_spec fS fp (by linarith only [aS, hM, TA, M0, big]) (by linarith only [bp, q3, hM, S0, TA, M0, big, e1])
  have r7 := rerr (val S + val p)
  rw [← v7] at r7
  change Fin64 R.1 at f7
  change Fin64 R.2 at f8
  change val R.1 + val R.2 = _ at e7
  change |val R.1 - _| ≤ _ at r7
  have s2 : |val S + val p| ≤ (1 + 1 / 2 ^ 40) * M + 1 / 2 ^ 1000 := by linarith only [s1, aS, bp, q3, hM, TA, S0]
  have b8 : |val R.2| ≤ 101 / 100 / 2 ^ 53 * M + 1 / 2 ^ 1000 * 2 := by
    rw [show val R.2 = -(val R.1 - (val S + val p)) by linarith only [e7], abs_neg]
    linarith only [r7, s2, M0, e0]
  have b7 := abs_le_of_sub r7
  have a5 := abs_add_le (val R.2) (val (L + pl))
  clear_value R
  obtain ⟨f9, -, r9⟩ := op_add f8 f6 (c _ (by linarith only [a5, b8, b6, a4, b5', hL, TK, M0, e1, e5]))
  have b9 := abs_le_of_sub r9
  have a6 := abs_add_le (val R.1) (val (R.2 + (L + pl)))
  obtain ⟨f10, v10, r10⟩ := op_add f7 f9 (c _ (by linarith only [a6, b9, b7, s2, a5, b8, b6, a4, b5', hL, TK, M0, e1, e5]))
  have b10 := abs_le_of_sub r10
  refine ⟨f10, ?_, _, v10, ?_⟩
  · rw [z1000]
    exact c _ (by linarith only [b10, a6, b9, b7, s2, a5, b8, b6, a4, b5', hL, TK, M0, e1, e5])
  have x1 : |val T + val W| ≤ 1002 / 1000 * val T := by
    have := abs_add_le (val T) (val W); linarith only [this, at0, aW, t0]
  have x2 := pm x1 hC
  have y1 := abs_add_le (val (R.2 + (L + pl)) - (val R.2 + val (L + pl))) (val (L + pl) - (val L + val pl))
  have y2 := abs_add_le (val pl - (val m + val (W * (h + hl)))) (val m - (val T * val hl + val e))
  have y3 := abs_add_le (val (W * (h + hl)) - val W * g) (val W * (g - (val h + val hl)))
  have y4 := abs_add_le (val (R.2 + (L + pl)) - (val R.2 + val (L + pl)) + (val (L + pl) - (val L + val pl)))
    (val pl - (val m + val (W * (h + hl))) + (val m - (val T * val hl + val e)))
  have y5 := abs_add_le (val (R.2 + (L + pl)) - (val R.2 + val (L + pl)) + (val (L + pl) - (val L + val pl)) +
    (val pl - (val m + val (W * (h + hl))) + (val m - (val T * val hl + val e))))
    (val (W * (h + hl)) - val W * g + val W * (g - (val h + val hl)))
  have y6 := abs_add_le (val (R.2 + (L + pl)) - (val R.2 + val (L + pl)) + (val (L + pl) - (val L + val pl)) +
    (val pl - (val m + val (W * (h + hl))) + (val m - (val T * val hl + val e))) +
    (val (W * (h + hl)) - val W * g + val W * (g - (val h + val hl)))) ((val T + val W) * (val h + val hl - C))
  rw [show val (R.2 + (L + pl)) - (val R.2 + val (L + pl)) + (val (L + pl) - (val L + val pl)) +
    (val pl - (val m + val (W * (h + hl))) + (val m - (val T * val hl + val e))) +
    (val (W * (h + hl)) - val W * g + val W * (g - (val h + val hl))) + (val T + val W) * (val h + val hl - C) =
    val R.1 + val (R.2 + (L + pl)) - (val S + val L + (val T + val W) * C) by linear_combination -e7 - ee] at y6
  have z1 : |val (R.2 + (L + pl)) - (val R.2 + val (L + pl))| + |val (L + pl) - (val L + val pl)| ≤
      1 / 2 ^ 53 * (652 / 100000 * M + 206 / 100 * (val T * K)) + 1 / 2 ^ 1000 * 5 := by
    linarith only [r9, r6, a5, b8, b6, a4, b5', hL, TK, M0, e0, TKp]
  have z2 : |val pl - (val m + val (W * (h + hl)))| + |val m - (val T * val hl + val e)| ≤
      1 / 2 ^ 53 * (163 / 100000 * M + 311 / 100 * (val T * K)) + 1 / 2 ^ 1000 * 20 := by
    linarith only [r5, em, a3, bm, bw, w3, a1, q2, be, hM, S0, TKp, TK, M0, TA, e0, e2]
  have z3 : |val (W * (h + hl)) - val W * g| + |val W * (g - (val h + val hl))| ≤
      1 / 2 ^ 53 * (33 / 10000 * M + 4 / 1000 * (val T * K)) + 1 / 2 ^ 1000 := by
    linarith only [ew, w3, w4, hM, S0, TA, M0, TKp]
  rw [e3]
  linarith only [y1, y2, y3, y4, y5, y6, z1, z2, z3, x2, e0, M0, TKp]

end Mathri.Special.Zeta.F64
