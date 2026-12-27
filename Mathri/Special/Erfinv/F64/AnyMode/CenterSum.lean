/-
The sum of the central path, for `Mathri.Special.Erfinv.F64.AnyMode.cenM_spec`.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Kern
public import Mathri.Special.Erfinv.F64.AnyMode.Rows
public import Mathri.F64.Split
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.Special.Erfinv.F64.Cert

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp10m1 (hornerM hornerE hornerB hornerR hornerM_err)
open Mathri.Erf (dq isFinW decodes_dq forall₂_dq hornerR_eq_pv)
open Mathri.NoFma (hi hi_spec)

set_option exponentiation.threshold 2000


private theorem hu2 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]

private theorem hη : 2 * η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num,
    show η = 2 ^ (-1075 : ℤ) from rfl, ← zpow_one_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big1023 : (100000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num

/-! ## The center -/

private theorem zh_eq : f64w (F64.Data.Z.getD 0 0 / 2 ^ 27 * 2 ^ 27) =
    hi (f64w (F64.Data.Z.getD 0 0)) 27 := by
  apply Configured.Family.toModel_injective; decide +kernel

/-- The center's heads: `t = th + tl`, `Z₀ = z + zl`, and `th·z` exact. -/
private theorem heads (m : Mode) {t : Binary64} (ft : Fin64 t) (h0 : 1 / 2 ^ 60 ≤ |val t|)
    (h1 : |val t| ≤ 1 / 2) {z0 : Binary64} (fz0 : Fin64 z0) (z1 : 1 / 2 ≤ |val z0|)
    (z2 : |val z0| ≤ 1) :
    let th := hi t 27
    let z := hi z0 27
    let tl := sub64M m t th
    let zl := sub64M m z0 z
    let a := mul64M m th z
    Fin64 th ∧ Fin64 z ∧ Fin64 tl ∧ Fin64 zl ∧ Fin64 a ∧ val tl = val t - val th ∧
      val zl = val z0 - val z ∧ val a = val th * val z ∧ |val tl| ≤ 1 / 2 ^ 25 * |val t| ∧
      |val zl| ≤ 1 / 2 ^ 25 ∧ |val th| ≤ |val t| ∧ |val z| ≤ 1 := by
  intro th z tl zl a
  have m22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big := big1023
  have half : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
  obtain ⟨fth, ⟨M, e, vth, hM, -⟩, gtl, btl, lth⟩ :=
    hi_spec ft (Or.inr (m22.trans h0)) 27 ⟨by norm_num, by norm_num⟩
  obtain ⟨fzz, ⟨N, f, vz, hN, -⟩, gzl, bzl, lz⟩ :=
    hi_spec fz0 (Or.inr ((m22.trans half).trans z1)) 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at btl bzl
  change Fin64 th at fth
  change val th = _ at vth
  change OnGrid (val t - val th) at gtl
  change |val t - val th| ≤ _ at btl
  change |val th| ≤ _ at lth
  change Fin64 z at fzz
  change val z = _ at vz
  change OnGrid (val z0 - val z) at gzl
  change |val z0 - val z| ≤ _ at bzl
  change |val z| ≤ _ at lz
  have htl1 : |val t - val th| ≤ 1 := by
    refine btl.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by norm_num))
  have hzl : |val z0 - val z| ≤ 1 / 2 ^ 25 :=
    bzl.trans ((mul_le_mul_of_nonneg_left z2 (by positivity)).trans (by norm_num))
  have one : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) big
  obtain ⟨ftl, vtl⟩ := subM_exact (m := m) ft fth (htl1.trans one) gtl
  obtain ⟨fzl, vzl⟩ := subM_exact (m := m) fz0 fzz (hzl.trans ((by norm_num : (1 : ℝ) / 2 ^ 25 ≤ 1).trans one)) gzl
  have lz1 : |val z| ≤ 1 := lz.trans z2
  have lt1 : |val th| ≤ 1 := lth.trans (h1.trans (by norm_num))
  -- the product of the heads is exact
  have lower : ∀ {w w0 : ℝ}, |w0 - w| ≤ 1 / 2 ^ 25 * |w0| → |w0| / 2 ≤ |w| := by
    intro w w0 h
    have a1 := abs_sub_abs_le_abs_sub w0 w
    have a2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 25 ≤ 1 / 2 by norm_num) (abs_nonneg w0)
    linarith only [a1, a2, h]
  have expo : ∀ {K k : ℤ} {w : ℝ}, w = K * 2 ^ k → |K| < 2 ^ (53 - 27) → 1 / 2 ^ 62 ≤ |w| →
      -89 < k := by
    intro K k w hw hK hlo
    by_contra hk
    push Not at hk
    have h2 : |w| ≤ 2 ^ (26 : ℤ) * 2 ^ (-89 : ℤ) := by
      rw [hw, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ k by positivity)]
      refine mul_le_mul ?_ (zpow_le_zpow_right₀ (by norm_num) hk) (by positivity) (by positivity)
      have : ((|K| : ℤ) : ℝ) ≤ ((2 ^ (53 - 27) : ℤ) : ℝ) := Int.cast_le.2 hK.le
      rw [Int.cast_abs] at this; push_cast at this
      norm_num at this ⊢; exact this
    have h3 := hlo.trans h2
    norm_num at h3
  have et : -89 < e := expo vth hM (le_trans (by
    have := div_le_div_of_nonneg_right h0 (show (0 : ℝ) ≤ 2 by norm_num)
    exact le_trans (by norm_num) this) (lower btl))
  have ez : -89 < f := expo vz hN (le_trans (by
    have := div_le_div_of_nonneg_right z1 (show (0 : ℝ) ≤ 2 by norm_num)
    exact le_trans (by norm_num) this) (lower bzl))
  have gp : OnGrid (val th * val z) := by
    have e1 : val th * val z = ((M * N : ℤ) : ℝ) * 2 ^ (e + f) := by
      rw [vth, vz, zpow_add₀ (by norm_num)]; push_cast; ring
    rw [e1]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul hM.le hN.le (abs_nonneg _) (by positivity)) (by norm_num)
  have pb : |val th * val z| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul lt1 lz1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨fa, va⟩ := mulM_exact m fth fzz (pb.trans one) gp
  exact ⟨fth, fzz, ftl, fzl, fa, vtl, vzl, va, by rw [vtl]; exact btl, by rw [vzl]; exact hzl, lth, lz1⟩

/-- One product of the center, within `2^-52` of a bound of it. -/
theorem pm' (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (h : |val a * val b| ≤ B) (hB : B ≤ 100) :
    Fin64 (mul64M m a b) ∧ |val (mul64M m a b) - val a * val b| ≤ 1 / 2 ^ 52 * B + 1 / 2 ^ 1000 ∧
      |val (mul64M m a b)| ≤ 2 * B + 1 / 2 ^ 1000 := by
  obtain ⟨f, e⟩ := mulM_err m fa fb (h.trans (le_trans hB (le_trans (by norm_num) big1023)))
  change Fin64 (mul64M m a b) at f
  change |val (mul64M m a b) - val a * val b| ≤ _ at e
  rw [hu2] at e
  have e' := e.trans (add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) hη)
  refine ⟨f, e', ?_⟩
  have := abs_sub_abs_le_abs_sub (val (mul64M m a b)) (val a * val b)
  have B0 : 0 ≤ B := (abs_nonneg _).trans h
  have c := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 52 ≤ 1 by norm_num) B0
  linarith only [this, e', h, c]

theorem pa (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (h : |val a + val b| ≤ B) (hB : B ≤ 100) :
    Fin64 (add64M m a b) ∧ |val (add64M m a b) - (val a + val b)| ≤ 1 / 2 ^ 52 * B + 1 / 2 ^ 1000 ∧
      |val (add64M m a b)| ≤ 2 * B + 1 / 2 ^ 1000 := by
  obtain ⟨f, e⟩ := addM_err m fa fb (h.trans (le_trans hB (le_trans (by norm_num) big1023)))
  change Fin64 (add64M m a b) at f
  change |val (add64M m a b) - (val a + val b)| ≤ _ at e
  rw [hu2] at e
  have e' := e.trans (add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) hη)
  refine ⟨f, e', ?_⟩
  have := abs_sub_abs_le_abs_sub (val (add64M m a b)) (val a + val b)
  have B0 : 0 ≤ B := (abs_nonneg _).trans h
  have c := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 52 ≤ 1 by norm_num) B0
  linarith only [this, e', h, c]

/-- **The center's sums**: the rounding of `t·(Z₀ + v·p)` with the heads apart. -/
theorem cen_sum (m : Mode) {t v p z0 : Binary64} (ft : Fin64 t) (h0 : 1 / 2 ^ 60 ≤ |val t|)
    (h1 : |val t| ≤ 1 / 2) (fz0 : Fin64 z0) (z1 : 1 / 2 ≤ |val z0|) (z2 : |val z0| ≤ 1)
    (fv : Fin64 v) (fp : Fin64 p) {R : ℝ} (R0 : 0 ≤ R) (R3 : R ≤ 3) (hvp : |val v * val p| ≤ R) :
    let a0 := mul64M m (hi t 27) (hi z0 27)
    let r2 := add64M m (mul64M m (sub64M m t (hi t 27)) (hi z0 27))
      (add64M m (mul64M m t (sub64M m z0 (hi z0 27))) (mul64M m t (mul64M m v p)))
    Fin64 a0 ∧ Fin64 r2 ∧
      |val a0 + val r2 - (val t * val z0 + val t * (val v * val p))| ≤
        |val t| * (6 * R / 2 ^ 52 + 1 / 2 ^ 60) := by
  intro a0' r2'
  obtain ⟨fth, fz, ftl, fzl, fa0, vtl, vzl, va0, btl, bzl, lth, lz⟩ :=
    heads m ft h0 h1 fz0 z1 z2
  set th := hi t 27
  set z := hi (z0) 27
  set tl := sub64M m t th
  set zl := sub64M m (z0) z
  set a0 := mul64M m th z
  change Fin64 (mul64M m th z) ∧ Fin64 (add64M m (mul64M m (sub64M m t th) z)
      (add64M m (mul64M m t (sub64M m z0 z)) (mul64M m t (mul64M m v p)))) ∧
    |val (mul64M m th z) + val (add64M m (mul64M m (sub64M m t th) z)
      (add64M m (mul64M m t (sub64M m z0 z)) (mul64M m t (mul64M m v p)))) -
        (val t * val z0 + val t * (val v * val p))| ≤ |val t| * (6 * R / 2 ^ 52 + 1 / 2 ^ 60)
  obtain ⟨fc, ec, bc⟩ := pm' m fv fp hvp (R3.trans (by norm_num))
  set c := mul64M m v p
  set T := |val t| with hT
  have T0 : 0 ≤ T := abs_nonneg _
  have htc : |val t * val c| ≤ T * (2 * R + 1 / 2 ^ 1000) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left bc T0
  have t2 : T ≤ 1 / 2 := h1
  have s1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have cB7 : 2 * R + 1 / 2 ^ 1000 ≤ 7 := by linarith only [R3, s1000]
  have htc7 : |val t * val c| ≤ 7 := by
    have := mul_le_mul t2 cB7 (by positivity) (by norm_num)
    linarith only [htc, this]
  obtain ⟨fd, ed, -⟩ := pm' m ft fc htc (by
    have := mul_le_mul t2 cB7 (by positivity) (by norm_num)
    linarith only [this])
  set d := mul64M m t c
  -- the small terms
  have htzl : |val t * val zl| ≤ T * (1 / 2 ^ 25) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left bzl T0
  have htlz : |val tl * val z| ≤ T * (1 / 2 ^ 25) := by
    rw [abs_mul]
    have := mul_le_mul btl lz (abs_nonneg _) (by positivity)
    linarith only [this]
  have small : T * (1 / 2 ^ 25) ≤ 100 := by
    have := mul_le_mul_of_nonneg_right t2 (show (0 : ℝ) ≤ 1 / 2 ^ 25 by positivity)
    exact this.trans (by norm_num)
  obtain ⟨fb, eb, -⟩ := pm' m ft fzl htzl small
  obtain ⟨fa, ea, -⟩ := pm' m ftl fz htlz small
  set b := mul64M m t zl
  set a := mul64M m tl z
  -- the sums
  have T60 : 1 / 2 ^ 60 ≤ T := h0
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ T * (1 / 2 ^ 900) := by
    have := mul_le_mul_of_nonneg_right T60 (show (0 : ℝ) ≤ 1 / 2 ^ 900 by positivity)
    exact le_trans (by norm_num) this
  have htcT : |val t * val c| ≤ T * (2 * R + 1 / 2 ^ 1000) := htc
  have hd' : |val d - val t * val c| ≤ T * (2 * R / 2 ^ 52 + 1 / 2 ^ 800) := by
    refine ed.trans ?_
    have e1 : 1 / 2 ^ 52 * (T * (2 * R + 1 / 2 ^ 1000)) = T * (2 * R / 2 ^ 52 + 1 / 2 ^ 1052) := by
      ring
    have e2 : (1 : ℝ) / 2 ^ 1052 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 800 := by norm_num
    have e3 := mul_le_mul_of_nonneg_left e2 T0
    rw [mul_add] at e3 ⊢
    rw [mul_add] at e1
    linarith only [e1, e3, tiny]
  have hc' : |val t * val c - val t * (val v * val p)| ≤ T * (R / 2 ^ 52 + 1 / 2 ^ 1000) := by
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left ec T0).trans (le_of_eq ?_)
    ring
  have hb' : |val b - val t * val zl| ≤ T * (1 / 2 ^ 70) := by
    refine eb.trans ?_
    have e2 : (1 : ℝ) / 2 ^ 77 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 70 := by norm_num
    have e3 := mul_le_mul_of_nonneg_left e2 T0
    rw [mul_add] at e3
    have e1 : 1 / 2 ^ 52 * (T * (1 / 2 ^ 25)) = T * (1 / 2 ^ 77) := by ring
    linarith only [e1, e3, tiny]
  have ha' : |val a - val tl * val z| ≤ T * (1 / 2 ^ 70) := by
    refine ea.trans ?_
    have e2 : (1 : ℝ) / 2 ^ 77 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 70 := by norm_num
    have e3 := mul_le_mul_of_nonneg_left e2 T0
    rw [mul_add] at e3
    have e1 : 1 / 2 ^ 52 * (T * (1 / 2 ^ 25)) = T * (1 / 2 ^ 77) := by ring
    linarith only [e1, e3, tiny]
  have bb : |val b| ≤ T * (1 / 2 ^ 24) := by
    have := abs_sub_abs_le_abs_sub (val b) (val t * val zl)
    have e2 : (1 : ℝ) / 2 ^ 25 + 1 / 2 ^ 70 ≤ 1 / 2 ^ 24 := by norm_num
    have e3 := mul_le_mul_of_nonneg_left e2 T0
    rw [mul_add] at e3
    linarith only [this, htzl, hb', e3]
  have ab : |val a| ≤ T * (1 / 2 ^ 24) := by
    have := abs_sub_abs_le_abs_sub (val a) (val tl * val z)
    have e2 : (1 : ℝ) / 2 ^ 25 + 1 / 2 ^ 70 ≤ 1 / 2 ^ 24 := by norm_num
    have e3 := mul_le_mul_of_nonneg_left e2 T0
    rw [mul_add] at e3
    linarith only [this, htlz, ha', e3]
  have db : |val d| ≤ T * (R * (101 / 100) + 1 / 2 ^ 700) := by
    have a1 := abs_sub_abs_le_abs_sub (val d) (val t * val c)
    have a2 := abs_sub_abs_le_abs_sub (val t * val c) (val t * (val v * val p))
    have a3 : |val t * (val v * val p)| ≤ T * R := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hvp T0
    have e2 : 2 * R / 2 ^ 52 + 1 / 2 ^ 800 + (R / 2 ^ 52 + 1 / 2 ^ 1000) + R ≤
        R * (101 / 100) + 1 / 2 ^ 700 := by
      have k := mul_le_mul_of_nonneg_left (show (3 : ℝ) / 2 ^ 52 ≤ 1 / 100 by norm_num) R0
      have k2 : (1 : ℝ) / 2 ^ 800 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 700 := by norm_num
      linarith only [k, k2]
    have e3 := mul_le_mul_of_nonneg_left e2 T0
    rw [mul_add, mul_add, mul_add] at e3
    rw [mul_add] at hd' hc' ⊢
    linarith only [a1, a2, a3, hd', hc', e3]
  have hbd : |val b + val d| ≤ T * (R * (101 / 100) + 1 / 2 ^ 23) := by
    refine (abs_add_le _ _).trans ?_
    have k : (1 : ℝ) / 2 ^ 24 + 1 / 2 ^ 700 ≤ 1 / 2 ^ 23 := by norm_num
    have k' := mul_le_mul_of_nonneg_left k T0
    rw [mul_add] at k'
    rw [mul_add] at db ⊢
    linarith only [bb, db, k']
  have s23 : (1 : ℝ) / 2 ^ 23 ≤ 1 := by norm_num
  have hbd100 : T * (R * (101 / 100) + 1 / 2 ^ 23) ≤ 100 := by
    have := mul_le_mul t2 (show R * (101 / 100) + 1 / 2 ^ 23 ≤ 5 by linarith only [R3, s23])
      (by positivity) (by norm_num)
    linarith only [this]
  obtain ⟨fr1, er1, -⟩ := pa m fb fd hbd hbd100
  set r1 := add64M m b d
  have r1b : |val r1| ≤ T * (R * (102 / 100) + 1 / 2 ^ 22) := by
    have a1 := abs_sub_abs_le_abs_sub (val r1) (val b + val d)
    have e1 : 1 / 2 ^ 52 * (T * (R * (101 / 100) + 1 / 2 ^ 23)) =
        T * (R * (101 / 100 / 2 ^ 52) + 1 / 2 ^ 75) := by ring
    have k1 := mul_le_mul_of_nonneg_left (show (101 : ℝ) / 100 / 2 ^ 52 ≤ 1 / 100 by norm_num) R0
    have k2 : (1 : ℝ) / 2 ^ 75 + 1 / 2 ^ 900 + 1 / 2 ^ 23 ≤ 1 / 2 ^ 22 := by norm_num
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) T0
    rw [mul_add, mul_add, mul_add] at k3
    rw [mul_add] at hbd e1 ⊢
    linarith only [a1, er1, hbd, e1, k3, tiny]
  have har : |val a + val r1| ≤ T * (R * (102 / 100) + 1 / 2 ^ 21) := by
    refine (abs_add_le _ _).trans ?_
    have k : (1 : ℝ) / 2 ^ 24 + 1 / 2 ^ 22 ≤ 1 / 2 ^ 21 := by norm_num
    have k' := mul_le_mul_of_nonneg_left k T0
    rw [mul_add] at k'
    rw [mul_add] at r1b ⊢
    linarith only [ab, r1b, k']
  have s21 : (1 : ℝ) / 2 ^ 21 ≤ 1 := by norm_num
  have har100 : T * (R * (102 / 100) + 1 / 2 ^ 21) ≤ 100 := by
    have := mul_le_mul t2 (show R * (102 / 100) + 1 / 2 ^ 21 ≤ 5 by linarith only [R3, s21])
      (by positivity) (by norm_num)
    linarith only [this]
  obtain ⟨fr2, er2, -⟩ := pa m fa fr1 har har100
  set r2 := add64M m a r1
  have ez0 : val z + val zl = val z0 := by rw [vzl]; ring
  refine ⟨fa0, fr2, ?_⟩
  have eY : val a0 + val r2 - (val t * val z0 + val t * (val v * val p)) =
      (val a - val tl * val z) + (val b - val t * val zl) + (val d - val t * val c) +
      (val t * val c - val t * (val v * val p)) + (val r1 - (val b + val d)) +
      (val r2 - (val a + val r1)) := by
    have hz : val z = val z0 - val zl := by rw [← ez0]; ring
    have htl2 : val tl = val t - val th := vtl
    rw [va0, htl2, hz]; ring
  change |val a0 + val r2 - _| ≤ _
  rw [eY]
  have e5 : |val r1 - (val b + val d)| ≤ T * (R * (102 / 100) / 2 ^ 52 + 1 / 2 ^ 70) := by
    refine er1.trans ?_
    have e1 : 1 / 2 ^ 52 * (T * (R * (101 / 100) + 1 / 2 ^ 23)) =
        T * (R * (101 / 100) / 2 ^ 52 + 1 / 2 ^ 75) := by ring
    have k1 := mul_le_mul_of_nonneg_left (show (101 : ℝ) / 100 / 2 ^ 52 ≤ 102 / 100 / 2 ^ 52 by
      norm_num) R0
    have k2 : (1 : ℝ) / 2 ^ 75 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 70 := by norm_num
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) T0
    have e8 : T * (R * (101 / 100 / 2 ^ 52) + (1 / 2 ^ 75 + 1 / 2 ^ 900)) =
        T * (R * (101 / 100) / 2 ^ 52 + 1 / 2 ^ 75) + T * (1 / 2 ^ 900) := by ring
    have e9 : T * (R * (102 / 100 / 2 ^ 52) + 1 / 2 ^ 70) =
        T * (R * (102 / 100) / 2 ^ 52 + 1 / 2 ^ 70) := by ring
    linarith only [e1, k3, e8, e9, tiny]
  have e6 : |val r2 - (val a + val r1)| ≤ T * (R * (103 / 100) / 2 ^ 52 + 1 / 2 ^ 70) := by
    refine er2.trans ?_
    have e1 : 1 / 2 ^ 52 * (T * (R * (102 / 100) + 1 / 2 ^ 21)) =
        T * (R * (102 / 100) / 2 ^ 52 + 1 / 2 ^ 73) := by ring
    have k1 := mul_le_mul_of_nonneg_left (show (102 : ℝ) / 100 / 2 ^ 52 ≤ 103 / 100 / 2 ^ 52 by
      norm_num) R0
    have k2 : (1 : ℝ) / 2 ^ 73 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 70 := by norm_num
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) T0
    have e8 : T * (R * (102 / 100 / 2 ^ 52) + (1 / 2 ^ 73 + 1 / 2 ^ 900)) =
        T * (R * (102 / 100) / 2 ^ 52 + 1 / 2 ^ 73) + T * (1 / 2 ^ 900) := by ring
    have e9 : T * (R * (103 / 100 / 2 ^ 52) + 1 / 2 ^ 70) =
        T * (R * (103 / 100) / 2 ^ 52 + 1 / 2 ^ 70) := by ring
    linarith only [e1, k3, e8, e9, tiny]
  have sum : T * (1 / 2 ^ 70) + T * (1 / 2 ^ 70) + T * (2 * R / 2 ^ 52 + 1 / 2 ^ 800) +
      T * (R / 2 ^ 52 + 1 / 2 ^ 1000) + T * (R * (102 / 100) / 2 ^ 52 + 1 / 2 ^ 70) +
      T * (R * (103 / 100) / 2 ^ 52 + 1 / 2 ^ 70) ≤
      T * (6 * R / 2 ^ 52 + 1 / 2 ^ 60) := by
    have k : (1 : ℝ) / 2 ^ 70 + 1 / 2 ^ 70 + 1 / 2 ^ 800 + 1 / 2 ^ 1000 + 1 / 2 ^ 70 +
        1 / 2 ^ 70 ≤ 1 / 2 ^ 60 := by norm_num
    have k1 := mul_le_mul_of_nonneg_left (show (505 : ℝ) / 100 / 2 ^ 52 ≤ 6 / 2 ^ 52 by
      norm_num) R0
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k k1) T0
    have e8 : T * (1 / 2 ^ 70) + T * (1 / 2 ^ 70) + T * (2 * R / 2 ^ 52 + 1 / 2 ^ 800) +
        T * (R / 2 ^ 52 + 1 / 2 ^ 1000) + T * (R * (102 / 100) / 2 ^ 52 + 1 / 2 ^ 70) +
        T * (R * (103 / 100) / 2 ^ 52 + 1 / 2 ^ 70) =
        T * (1 / 2 ^ 70 + 1 / 2 ^ 70 + 1 / 2 ^ 800 + 1 / 2 ^ 1000 + 1 / 2 ^ 70 + 1 / 2 ^ 70 +
          R * (505 / 100 / 2 ^ 52)) := by ring
    have e9 : T * (6 * R / 2 ^ 52 + 1 / 2 ^ 60) = T * (1 / 2 ^ 60 + R * (6 / 2 ^ 52)) := by ring
    linarith only [k3, e8, e9]
  refine le_trans ?_ sum
  refine (abs_add_le _ _).trans (add_le_add ?_ e6)
  refine (abs_add_le _ _).trans (add_le_add ?_ e5)
  refine (abs_add_le _ _).trans (add_le_add ?_ hc')
  refine (abs_add_le _ _).trans (add_le_add ?_ hd')
  exact (abs_add_le _ _).trans (add_le_add ha' hb')

end Mathri.Special.Erfinv.F64.AnyMode
