/-
**The binary64 `rel_entr` and `kl_div`** (`reFn_spec`): within one ulp for all finite `x, y > 0`, and the
other inputs of `Mathri.Special.RelEntr.Ends64`.
-/
module

public import Mathri.Special.RelEntr.F64.Fn
import Mathri.Special.RelEntr.F64.Ker
import Mathri.Special.RelEntr.F64.Ext
import Mathri.Special.RelEntr.Real
import Mathri.Special.F64.RootScale
import Mathri.F64.Exact
import Mathri.F64.Ovf
import Mathri.F64.EndsX
import Mathri.F64.Interval
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.F64 Mathri.F64.Pair Mathri.Special.F64 Mathri.Special.RootFaithful Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem zl {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

/-! ## Constants and comparisons -/

private theorem c60 : Fin64 (d64 w60) ∧ val (d64 w60) = 2 ^ (60 : ℤ) := by
  have := of_decodes (w := w60) (q := 2 ^ 60) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem cHi : Fin64 (d64 wHi) ∧ val (d64 wHi) = 2 ^ (240 : ℤ) := by
  have := of_decodes (w := wHi) (q := 2 ^ 240) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem cLo : Fin64 (d64 wLo) ∧ val (d64 wLo) = 2 ^ (-240 : ℤ) := by
  have := of_decodes (w := wLo) (q := 1 / 2 ^ 240) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem cUp : Fin64 (d64 wUp) ∧ val (d64 wUp) = 2 ^ (660 : ℤ) := by
  have := of_decodes (w := wUp) (q := 2 ^ 660) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem cDn : Fin64 (d64 wDn) ∧ val (d64 wDn) = 2 ^ (-660 : ℤ) := by
  have := of_decodes (w := wDn) (q := 1 / 2 ^ 660) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem cC : Fin64 (d64 wC) ∧ val (d64 wC) = ((660 : ℤ) : ℝ) := by
  have := of_decodes (w := wC) (q := 660) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem cCn : Fin64 (d64 wCn) ∧ val (d64 wCn) = ((-660 : ℤ) : ℝ) := by
  have := of_decodes (w := wCn) (q := -660) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem c0 : Fin64 (d64 0) ∧ val (d64 0) = ((0 : ℤ) : ℝ) := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- A finite number is below `+∞`. -/
private theorem fin_lt_inf {x : Binary64} (fx : Fin64 x) :
    x < (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) := by
  have hi : Model.isInfinite (ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64)) = true := by
    decide
  have hn : Model.isNaN (ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64)) = false := by
    decide
  have hs : Model.signBit (ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64)) = false := by
    decide
  have f : Model.isFinite (ExecFloat.Binary.toModel x) = true := fx
  have fn := Model.isNaN_eq_false_of_isFinite_eq_true _ f
  have fi := Model.isInfinite_eq_false_of_isFinite_eq_true _ f
  rw [ExecFloat.Binary.lt_iff_compare_eq_lt]
  change Model.compare (ExecFloat.Binary.toModel x) _ = some .lt
  rw [Model.compare_eq_some_compareNonNaN _ _ fn hn]
  simp [Model.compareNonNaN, hi, fi, hs]

/-- `x < y·2^60`, an overflow of the product included. -/
private theorem lt60 {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hy : 0 < val y) :
    x < y * d64 w60 ↔ val x < val y * 2 ^ (60 : ℤ) := by
  obtain ⟨fk, vk⟩ := c60
  rcases mul_ovf fy fk (by rw [vk]; exact mul_pos hy (two_zpow_pos _)) with ⟨f, v⟩ | ⟨e, h⟩
  · rw [lt_iff fx f, v, vk, roundAt_of_onGrid (onGrid_scale_up (onGrid_val fy) (by norm_num))]
  · rw [vk] at h
    rw [e]
    exact ⟨fun _ => ((le_abs_self _).trans (abs_val_le_max fx)).trans_lt h, fun _ => fin_lt_inf fx⟩

/-- The scaling of `x`. -/
private theorem scl_spec {x : Binary64} (fx : Fin64 x) (hx : 0 < val x) :
    ∃ c : ℤ, (c = 660 ∨ c = 0 ∨ c = -660) ∧ (Fin64 (scl x).1 ∧ val (scl x).1 = 2 ^ c) ∧
      (Fin64 (scl x).2.1 ∧ val (scl x).2.1 = (c : ℝ)) ∧ (Fin64 (scl x).2.2 ∧ val (scl x).2.2 = 2 ^ (-c)) ∧
      1 / 2 ^ 420 ≤ val x * 2 ^ c ∧ val x * 2 ^ c ≤ 2 ^ 420 ∧ (c = -660 → (2 : ℝ) ^ (240 : ℤ) ≤ val x) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have e420 : (1 : ℝ) / 2 ^ 420 = 2 ^ (-420 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
  have e420' : (2 : ℝ) ^ 420 = 2 ^ (420 : ℤ) := by norm_cast
  rw [e420, e420']
  have hmin := abs_ge_of_grid (onGrid_val fx) hx.ne'
  have hmax := (abs_val_le_max fx).trans_lt max_lt_two_1024
  rw [abs_of_pos hx] at hmin hmax
  unfold scl
  by_cases h1 : x < d64 wLo
  · rw [ite_eq_left h1]
    rw [lt_iff fx cLo.1, cLo.2] at h1
    refine ⟨660, .inl rfl, cUp, cC, cDn, ?_, ?_, by norm_num⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hmin (two_zpow_pos _).le)
      rw [← zpow_add₀ (by norm_num)]; exact zl (by norm_num)
    · refine (mul_le_mul_of_nonneg_right h1.le (two_zpow_pos _).le).trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact zl (by norm_num)
  · rw [ite_eq_right h1]
    rw [lt_iff fx cLo.1, cLo.2, not_lt] at h1
    by_cases h2 : x < d64 wHi
    · rw [ite_eq_left h2]
      rw [lt_iff fx cHi.1, cHi.2] at h2
      refine ⟨0, .inr (.inl rfl), ⟨f1, by rw [v1, zpow_zero]⟩, c0, ⟨f1, by rw [v1, neg_zero, zpow_zero]⟩, ?_, ?_, by norm_num⟩
      · rw [zpow_zero, mul_one]; exact (zl (by norm_num)).trans h1
      · rw [zpow_zero, mul_one]; exact h2.le.trans (zl (by norm_num))
    · rw [ite_eq_right h2]
      rw [lt_iff fx cHi.1, cHi.2, not_lt] at h2
      refine ⟨-660, .inr (.inr rfl), cDn, cCn, ⟨cUp.1, by rw [cUp.2]; norm_num⟩, ?_, ?_, fun _ => h2⟩
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (two_zpow_pos _).le)
        rw [← zpow_add₀ (by norm_num)]; exact zl (by norm_num)
      · refine (mul_le_mul_of_nonneg_right hmax.le (two_zpow_pos _).le).trans ?_
        rw [show (2 : ℝ) ^ 1024 = 2 ^ (1024 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]; exact zl (by norm_num)

/-- A scaled argument is exact. -/
private theorem scale_ok {x K : Binary64} {c : ℤ} (fx : Fin64 x) (fK : Fin64 K) (vK : val K = 2 ^ c)
    (hc : c = 660 ∨ c = 0 ∨ c = -660) (hx : 0 < val x) (h : c = -660 → (2 : ℝ) ^ (180 : ℤ) ≤ val x)
    (hb : val x * 2 ^ c ≤ 2 ^ (480 : ℤ)) : Fin64 (x * K) ∧ val (x * K) = val x * 2 ^ c := by
  refine scale_exact fx fK vK ?_ (by rw [abs_of_pos (mul_pos hx (two_zpow_pos _))]; exact hb.trans (zl (by norm_num)))
  rcases hc with rfl | rfl | rfl
  · exact onGrid_scale_up (onGrid_val fx) (by norm_num)
  · exact onGrid_scale_up (onGrid_val fx) (by norm_num)
  · exact onGrid_scale_down (k := 180) (onGrid_val fx) (by rw [abs_of_pos hx]; exact h rfl) (by norm_num)

/-! ## The function -/

/-- The functions are homogeneous. -/
private theorem F_scale (k : Bool) {x y s : ℝ} (hs : s ≠ 0) : F k (x * s) (y * s) = F k x y * s := by
  unfold F; rw [mul_div_mul_right _ _ hs]; cases k <;> simp <;> ring

private theorem F_diag (k : Bool) {x : ℝ} (hx : 0 < x) : F k x x = 0 := by
  unfold F; rw [div_self hx.ne', Real.log_one, sub_self]; simp

private theorem close0 {z : Binary64} {r : ℝ} (f : Fin64 z) (v : val z = 0) (h : r = 0) : Close64 z r 0 := by
  refine .inl ⟨f, ?_⟩
  rw [v, h, sub_self, abs_zero, zpow_zero, one_mul]
  have := ulp_ge 0; rwa [abs_zero, mul_zero] at this

private theorem Good.close {K : Binary64} {σ : ℝ} (h : Good K σ) : Close64 K σ 0 := by
  obtain ⟨f, z, v, e⟩ := h
  refine .inl ⟨f, ?_⟩
  rw [v, zpow_zero, one_mul]
  refine faithful (e.trans ?_)
  have := ulp_ge σ
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this, abs_nonneg σ]

private theorem Good.back {K C : Binary64} {σ : ℝ} {k : ℤ} (h : Good K σ) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |σ|)
    (fC : Fin64 C) (vC : val C = 2 ^ k) : Close64 (sback K C) (σ * 2 ^ k) 0 := by
  obtain ⟨f, z, v, e⟩ := h
  exact sback_spec f fC vC v h1 e

/-- Scaling a zero back. -/
private theorem sback0 {R C : Binary64} (fR : Fin64 R) (fC : Fin64 C) (v : val R = 0) :
    Fin64 (sback R C) ∧ val (sback R C) = 0 := by
  have h : ¬ R < d64 0 := by rw [lt_iff fR c0.1, c0.2, v]; simp
  unfold sback
  rw [ite_eq_right h]
  have e : val R * val C = 0 := by rw [v, zero_mul]
  obtain ⟨f, v⟩ := mul_ok fR fC (by rw [e]; norm_num)
  exact ⟨f, by rw [v, e, roundAt_of_onGrid onGrid_zero]⟩

/-- `log` of a number above `2^60`. -/
private theorem log_big {t : ℝ} (h : (2 : ℝ) ^ (60 : ℤ) ≤ t) : 41 ≤ Real.log t := by
  have := Real.log_le_log (two_zpow_pos 60) h
  rw [Real.log_zpow] at this
  have h2 := Mathri.Real.log2_gt
  push_cast at this
  linarith only [this, h2]

/-- `kl_div(x, y)` is `y` for `y ≥ 2^60·x`. -/
private theorem kl_big {x y : Binary64} (fy : Fin64 y) (hx : 0 < val x) (hy : 0 < val y)
    (h : val x * 2 ^ (60 : ℤ) ≤ val y) : Close64 y (F true (val x) (val y)) 0 := by
  refine .inl ⟨fy, ?_⟩
  rw [zpow_zero, one_mul]
  obtain ⟨t, ht⟩ : ∃ t, t = val y / val x := ⟨_, rfl⟩
  have e : val y = val x * t := by rw [ht]; field_simp
  have h60 : (2 : ℝ) ^ (60 : ℤ) = 2 ^ 60 := by norm_cast
  rw [h60] at h
  have ht1 : 2 ^ 60 ≤ t := by rw [ht, le_div_iff₀ hx, mul_comm]; exact h
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hF : val y - F true (val x) (val y) = val x * (1 + Real.log t) := by
    have : Real.log (val x / val y) = -Real.log t := by rw [ht, ← Real.log_inv, inv_div]
    rw [F_true, this]; ring
  have l0 := log_big (h60 ▸ ht1)
  have l1 : Real.log t ≤ t / 2 ^ 60 + 41 := by
    have a := Real.log_le_sub_one_of_pos (div_pos t0 (by positivity : (0 : ℝ) < 2 ^ 60))
    rw [Real.log_div t0.ne' (by positivity), Real.log_pow] at a
    have := Mathri.Real.log2_lt
    push_cast at a; linarith only [a, this]
  have b : val x * (1 + Real.log t) ≤ 43 / 2 ^ 60 * val y := by
    rw [e, show 43 / 2 ^ 60 * (val x * t) = val x * (43 / 2 ^ 60 * t) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [l1, ht1]) hx.le
  have b0 : 0 ≤ val x * (1 + Real.log t) := mul_nonneg hx.le (by linarith only [l0])
  have hu := ulp_ge (F true (val x) (val y))
  have hF0 : 0 ≤ F true (val x) (val y) := by linarith only [hF, b, hy]
  rw [abs_of_nonneg hF0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [hF, abs_of_nonneg b0]
  linarith only [hF, b, hu, hy]

theorem slow_spec (k b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hx : 0 < val x) (hy : 0 < val y) : Close64 (slow k b W x y) (F k (val x) (val y)) 0 := by
  obtain ⟨c, hc, ⟨fs, vs⟩, ⟨fc, vc⟩, ⟨fb, vb⟩, r1, r2, r3⟩ := scl_spec fx hx
  have pc := two_zpow_pos c
  have back : ∀ v : ℝ, v * 2 ^ c * 2 ^ (-c) = v := fun v => by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have e480 : (2 : ℝ) ^ (480 : ℤ) = 2 ^ 480 := by norm_cast
  have p60 : (0 : ℝ) < 2 ^ (60 : ℤ) := two_zpow_pos _
  have h60 : (2 : ℝ) ^ (60 : ℤ) = 2 ^ 60 := by norm_cast
  obtain ⟨fx', vx'⟩ := scale_ok fx fs vs hc hx (fun h => (zl (by norm_num)).trans (r3 h))
    (r2.trans (by rw [e480]; norm_num))
  have hX' : 0 < val x * 2 ^ c := mul_pos hx pc
  unfold slow
  by_cases hM : Mod x y
  · simp only [ite_eq_left hM]
    have h1 := (lt60 fx fy hy).1 hM.1
    have h2 := (lt60 fy fx hx).1 hM.2
    have s1 : val x * 2 ^ c < val y * 2 ^ c * 2 ^ 60 := by
      have := mul_lt_mul_of_pos_right h1 pc; rw [h60] at this; linarith only [this]
    have s2 : val y * 2 ^ c < val x * 2 ^ c * 2 ^ 60 := by
      have := mul_lt_mul_of_pos_right h2 pc; rw [h60] at this; linarith only [this]
    have hY' : 0 < val y * 2 ^ c := mul_pos hy pc
    have m1 : (2 : ℝ) ^ 420 * 2 ^ 60 = 2 ^ 480 := by rw [← pow_add]
    have hY2 : val y * 2 ^ c ≤ 2 ^ 480 := by
      rw [← m1]; exact s2.le.trans (mul_le_mul_of_nonneg_right r2 (by positivity))
    have hY1 : 1 / 2 ^ 480 ≤ val y * 2 ^ c := by
      have m2 : (1 : ℝ) / 2 ^ 420 = 1 / 2 ^ 480 * 2 ^ 60 := by norm_num
      rw [m2] at r1
      exact le_of_mul_le_mul_right (r1.trans s1.le) (by positivity)
    obtain ⟨fy', vy'⟩ := scale_ok fy fs vs hc hy (fun h => by
      have t1 := r3 h
      have t2 : (2 : ℝ) ^ (240 : ℤ) = 2 ^ (180 : ℤ) * 2 ^ (60 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      rw [t2] at t1
      exact le_of_mul_le_mul_right (t1.trans h1.le) p60) (by rw [e480]; exact hY2)
    have hk := ker_spec k b hI fx' fy' (by rw [vx']; exact le_trans (by norm_num) r1)
      (by rw [vx']; exact r2.trans (by norm_num)) (by rw [vy']; exact hY1) (by rw [vy']; exact hY2)
      (by rw [vx', vy', le_div_iff₀ hY']; linarith only [s2, hX'])
      (by rw [vx', vy', div_le_iff₀ hY']; linarith only [s1, hY'])
    rcases hk with ⟨he, f, v⟩ | ⟨g, l⟩
    · obtain ⟨f2, v2⟩ := sback0 f fb v
      refine close0 f2 v2 ?_
      rw [vx', vy'] at he
      rw [mul_right_cancel₀ pc.ne' he]; exact F_diag k hy
    · have := g.back l fb vb
      rwa [vx', vy', F_scale k pc.ne', back] at this
  · simp only [ite_eq_right hM]
    -- `x` and `y` are `2^60` apart
    have far : val y * 2 ^ (60 : ℤ) ≤ val x ∨ val x * 2 ^ (60 : ℤ) ≤ val y := by
      by_contra hc2
      push Not at hc2
      exact hM ⟨(lt60 fx fy hy).2 hc2.1, (lt60 fy fx hx).2 hc2.2⟩
    by_cases hK : k = true ∧ x < y
    · rw [ite_eq_left hK]
      obtain ⟨rfl, h⟩ := hK
      rw [lt_iff fx fy] at h
      refine kl_big fy hx hy (far.resolve_left fun h2 => ?_)
      rw [h60] at h2; linarith only [h, h2, hy]
    · rw [ite_eq_right hK]
      obtain ⟨c', hc', ⟨ft, vt⟩, ⟨fc', vc'⟩, -, q1, q2, q3⟩ := scl_spec fy hy
      obtain ⟨fy', vy'⟩ := scale_ok fy ft vt hc' hy (fun h => (zl (by norm_num)).trans (q3 h))
        (q2.trans (by rw [e480]; norm_num))
      have em : val (scl y).2.1 - val (scl x).2.1 = ((c' - c : ℤ) : ℝ) := by rw [vc, vc']; push_cast; ring
      have gm := onGrid_of_int (c' - c) 0 (by rw [abs_lt]; omega) (by norm_num)
      rw [zpow_zero, mul_one] at gm
      have bm : |((c' - c : ℤ) : ℝ)| ≤ 1320 := by
        rw [← Int.cast_abs]; exact_mod_cast (show |c' - c| ≤ 1320 by rw [abs_le]; omega)
      obtain ⟨fm, vm⟩ := sub_ex fc' fc (by rw [em]; exact gm) (by rw [em]; exact bm.trans (by norm_num))
      rw [em] at vm
      have hR : 0 < val x / val y := div_pos hx hy
      obtain ⟨g, hg⟩ : ∃ g, g = Real.log (val x / val y) - if k then 1 else 0 := ⟨_, rfl⟩
      have lg : Real.log (val (x * (scl x).1) / val (y * (scl y).1)) + ((c' - c : ℤ) : ℝ) * Real.log 2 =
          Real.log (val x / val y) := by
        rw [vx', vy', Real.log_div (mul_pos hx pc).ne' (mul_pos hy (two_zpow_pos c')).ne',
          Real.log_mul hx.ne' pc.ne', Real.log_mul hy.ne' (two_zpow_pos c').ne', Real.log_zpow, Real.log_zpow,
          Real.log_div hx.ne' hy.ne']
        push_cast; ring
      -- the size of `g`
      have hg1 : 40 ≤ |g| ∧ (k = true → val y * 2 ^ (60 : ℤ) ≤ val x) := by
        rcases far with h | h
        · have := log_big (t := val x / val y) (by rw [le_div_iff₀ hy, mul_comm]; exact h)
          refine ⟨?_, fun _ => h⟩
          rw [hg]; refine le_trans ?_ (le_abs_self _)
          cases k <;> simp <;> linarith only [this]
        · have hk : k = false := by
            by_contra hc2
            rw [Bool.not_eq_false] at hc2
            refine hK ⟨hc2, (lt_iff fx fy).2 ?_⟩
            rw [h60] at h; linarith only [h, hx]
          subst hk
          have := log_big (t := val y / val x) (by rw [le_div_iff₀ hx, mul_comm]; exact h)
          rw [← inv_div, Real.log_inv] at this
          refine ⟨?_, by simp⟩
          rw [hg]; refine le_trans ?_ (neg_le_abs _)
          simp; linarith only [this]
      obtain ⟨hg1, hky⟩ := hg1
      obtain ⟨fe, z, vz, ez⟩ := ext_spec k b hI fx' fy' fm (by rw [vx']; exact r1) (by rw [vx']; exact r2)
        (by rw [vy']; exact q1) (by rw [vy']; exact q2) (M := c' - c) (by rw [abs_le]; omega) vm (g := g)
        (by rw [lg, hg]) hg1
      rw [vx'] at ez
      -- the target
      have hσ : |F k (val x) (val y) * 2 ^ c - val x * 2 ^ c * g| ≤ 1 / 2 ^ 60 * (val x * 2 ^ c) := by
        cases k
        · rw [hg, F_false]; simp only [Bool.false_eq_true, ite_false, sub_zero]
          rw [show val x * Real.log (val x / val y) * 2 ^ c - val x * 2 ^ c * Real.log (val x / val y) = 0 by ring,
            abs_zero]; positivity
        · rw [hg, F_true]; simp only [ite_true]
          rw [show (val x * Real.log (val x / val y) - val x + val y) * 2 ^ c -
            val x * 2 ^ c * (Real.log (val x / val y) - 1) = val y * 2 ^ c by ring, abs_of_pos (mul_pos hy pc)]
          have := mul_le_mul_of_nonneg_right (hky rfl) pc.le
          rw [h60] at this; linarith only [this]
      have Xg := mul_le_mul_of_nonneg_left hg1 hX'.le
      have aXg : |val x * 2 ^ c * g| = val x * 2 ^ c * |g| := by rw [abs_mul, abs_of_pos hX']
      have t1 := abs_sub_abs_le_abs_sub (val x * 2 ^ c * g) (F k (val x) (val y) * 2 ^ c)
      rw [abs_sub_comm (val x * 2 ^ c * g), aXg] at t1
      have t2 := abs_sub_le z (val x * 2 ^ c * g) (F k (val x) (val y) * 2 ^ c)
      rw [abs_sub_comm (val x * 2 ^ c * g)] at t2
      have e9 : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by rw [zpow_neg, one_div]; norm_cast
      have e42 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 420 := by norm_num
      have := Good.back (k := -c) (σ := F k (val x) (val y) * 2 ^ c) ⟨fe, z, vz, by linarith only [ez, t1, t2, hσ, Xg, hX']⟩
        (by rw [e9]; linarith only [t1, hσ, Xg, hX', r1, e42]) fb vb
      rwa [back] at this

/-- The range of `Hot`. -/
private theorem hot_iff {x : Binary64} (h : Hot x) :
    Fin64 x ∧ (1 : ℝ) / 2 ^ 240 ≤ val x ∧ val x ≤ 2 ^ 240 := by
  have h' : wLo ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < wHi := by
    unfold Hot at h
    rw [BitVec.toNat_sub, wd_toNat] at h
    have lt := toNatBits_lt64 x
    simp only [wLo, wHi, BitVec.toNat_ofNat] at h ⊢
    omega
  obtain ⟨h1, h2⟩ := h'
  have c1 : wLo < 2 ^ 63 := by decide
  have c2 : wHi < 2 ^ 63 := by decide
  have c3 : wHi < 0x7ff0000000000000 := by decide
  have lt63 := h2.trans c2
  have f : Fin64 x := fin_of_magword (by rw [Nat.mod_eq_of_lt lt63]; exact h2.trans c3)
  have w : ∀ n : ℕ, n < 2 ^ 63 → Fin64 (d64 n) → val (d64 n) = wordVal n := fun n hn fn => by
    have := toNatBits_ofNatBits64 n (by omega)
    have h3 := val_eq_wordVal fn (by rw [show d64 n = ExecFloat.Binary.ofNatBits n from rfl, this]; exact hn)
    rwa [show ExecFloat.Binary.toNatBits (d64 n) = n from this] at h3
  have l1 := wordVal_le h1
  have l2 := (wordVal_lt h2).le
  rw [← w _ c1 cLo.1, cLo.2, ← val_eq_wordVal f lt63] at l1
  rw [← w _ c2 cHi.1, cHi.2, ← val_eq_wordVal f lt63] at l2
  refine ⟨f, ?_, ?_⟩
  · rw [zpow_neg, ← one_div] at l1; exact_mod_cast l1
  · exact_mod_cast l2

/-- **`full`.** -/
theorem full_spec (k b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : Spec64 k (full k b W) 0 := by
  -- the kernel's range is in that of the shell
  have hot : ∀ x y : Binary64, Hot x → Hot y → Fin64 x ∧ Fin64 y ∧ 0 < val x ∧ 0 < val y := fun x y h1 h2 => by
    obtain ⟨f1, l1, -⟩ := hot_iff h1
    obtain ⟨f2, l2, -⟩ := hot_iff h2
    exact ⟨f1, f2, lt_of_lt_of_le (by positivity) l1, lt_of_lt_of_le (by positivity) l2⟩
  have e : full k b W = shell k (fun x y => if Hot x ∧ Hot y then ker k b W x y else slow k b W x y) := by
    funext x y
    unfold full
    by_cases h1 : Hot x
    · by_cases h2 : Hot y
      · obtain ⟨f1, f2, p1, p2⟩ := hot x y h1 h2
        rw [ite_eq_left h1, ite_eq_left h2, shell_main k _ f1 f2 p1 p2, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right h2]
        unfold shell; simp only [ite_eq_right (fun h : Hot x ∧ Hot y => h2 h.2)]
    · rw [ite_eq_right h1]
      unfold shell; simp only [ite_eq_right (fun h : Hot x ∧ Hot y => h1 h.1)]
  rw [e]
  refine ⟨fun x y fx fy hx hy => ?_, shell_ends k _⟩
  rw [shell_main k _ fx fy hx hy]
  by_cases h : Hot x ∧ Hot y
  · simp only [ite_eq_left h]
    obtain ⟨-, l1, u1⟩ := hot_iff h.1
    obtain ⟨-, l2, u2⟩ := hot_iff h.2
    have m1 : (2 : ℝ) ^ 480 * (1 / 2 ^ 240) = 2 ^ 240 := by norm_num
    have m2 : (1 : ℝ) / 2 ^ 480 * 2 ^ 240 = 1 / 2 ^ 240 := by norm_num
    have hk := ker_spec k b hI fx fy (le_trans (by norm_num) l1) (u1.trans (by norm_num))
      (le_trans (by norm_num) l2) (u2.trans (by norm_num))
      (by rw [le_div_iff₀ hy]
          exact (mul_le_mul_of_nonneg_left u2 (by positivity)).trans (m2.le.trans l1))
      (by rw [div_le_iff₀ hy]
          exact u1.trans (m1.ge.trans (mul_le_mul_of_nonneg_left l2 (by positivity))))
    rcases hk with ⟨he, f, v⟩ | ⟨g, -⟩
    · exact close0 f v (by rw [he]; exact F_diag k hy)
    · exact g.close
  · simp only [ite_eq_right h]
    exact slow_spec k b hI fx fy hx hy

/-- **The program.** -/
theorem reFn_spec (k b : Bool) (nm : String) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (name : String) :
    Spec64 k (reFn k b nm W name).run 0 := by
  have : (reFn k b nm W name).run = full k b W := funext₂ fun x y => reFn_run k b nm W name x y
  rw [this]; exact full_spec k b hI

end Mathri.Special.RelEntr.F64
