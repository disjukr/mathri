/-
The Newton step of the root in `csqrt_pe2` for the directed modes, from a rounding of half a sum
whose error is known.
-/
module

public import Mathri.Complex.Sqrt.F64.AnyMode.Err
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Sqrt

open Mathri.IR FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.F64 (Fin64 val zero64 hi26 OnGrid)

set_option exponentiation.threshold 2000

theorem chain_lo {h z X k c c' : ℝ} (h1 : k * z ≤ h) (h2 : c * X ≤ z) (k0 : 0 ≤ k)
    (X0 : 0 ≤ X) (n : c' ≤ k * c) : c' * X ≤ h :=
  (mul_le_mul_of_nonneg_right n X0).trans (by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h2 k0).trans h1)

theorem chain_hi {h z X k c c' : ℝ} (h1 : h ≤ k * z) (h2 : z ≤ c * X) (k0 : 0 ≤ k)
    (X0 : 0 ≤ X) (n : k * c ≤ c') : h ≤ c' * X :=
  le_trans (by rw [mul_assoc]; exact h1.trans (mul_le_mul_of_nonneg_left h2 k0))
    (mul_le_mul_of_nonneg_right n X0)

theorem sqrt_lo {s S c : ℝ} (h : c ^ 2 * S ≤ s) (c0 : 0 ≤ c) : c * √S ≤ √s := by
  rw [← Real.sqrt_sq c0, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt h

theorem sqrt_hi {s S c : ℝ} (h : s ≤ c ^ 2 * S) (c0 : 0 ≤ c) : √s ≤ c * √S := by
  rw [← Real.sqrt_sq c0, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt h

/-- The numeric facts of the two sides of a directed mode. -/
macro "sides" hm:ident : tactic =>
  `(tactic| rcases d_cases $hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (try rw [h1]) <;> (try rw [h2]) <;>
    norm_num)

theorem half_val : Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = 1 / 2 := by
  have h := (half_spec).rel
  unfold Rel at h
  rw [Nat.cast_zero, zero_mul, zero_mul] at h
  exact ⟨h.1, sub_eq_zero.1 (abs_nonpos_iff.1 h.2)⟩

private theorem rn_val {m : Mode} {w th tl e2 : Binary64} {W : ℝ}
    (fw : Fin64 w) (fth : Fin64 th) (ftl : Fin64 tl) (fe : Fin64 e2)
    (gs : OnGrid (val th ^ 2))
    (W0 : (2 : ℝ) ^ (-500 : ℤ) ≤ W) (W1 : W ≤ 2 ^ (500 : ℤ))
    (a1 : |val w - val th ^ 2| ≤ W / 2 ^ 21) (a2 : |2 * val th * val tl| ≤ W / 2 ^ 21)
    (a3 : |val tl ^ 2| ≤ W / 2 ^ 46) (a4 : |val e2| ≤ W / 2 ^ 48)
    (gth : OnGrid (2 * val th)) (thb : |val th| ≤ 2 ^ (300 : ℤ)) :
    let r := residE.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons tl (.cons th (.cons w (.cons e2 .nil))))
    Fin64 r ∧
      |val r - (val w - val th ^ 2 - 2 * val th * val tl - val tl ^ 2 + val e2 / 2)| ≤
        W / 2 ^ 65 := by
  intro r
  have W00 : 0 ≤ W := le_trans (by positivity) W0
  have udv : ud = 1 / 4503599627370496 := ud_eq
  have eta : (2 : ℝ) ^ (-1074 : ℤ) ≤ W / 2 ^ 200 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ W0
    rw [← zpow_natCast (2 : ℝ) 200, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fit : ∀ x : ℝ, |x| ≤ W → |x| ≤ 2 ^ (900 : ℤ) := fun x h =>
    h.trans (W1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have er : ∀ {v z : ℝ}, Near v z → |z| ≤ W / 2 ^ 18 → |v - z| ≤ W / 2 ^ 68 := by
    intro v z h hz
    refine h.err hz ?_
    have := eta
    generalize (2 : ℝ) ^ (-1074 : ℤ) = e at this ⊢
    rw [udv]; linarith only [this, W00]
  have half : Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = 1 / 2 :=
    half_val
  have hv := half.2
  -- th^2
  have th2 : |val th * val th| ≤ 2 ^ (900 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul thb thb (abs_nonneg _) (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fp, vp⟩ := F64.mulM_exact m fth fth (th2.trans (zpow_le_zpow_right₀ (by norm_num)
    (by norm_num))) (by rw [← sq]; exact gs)
  set p := ExecFloat.Binary.mul th th m with hp
  rw [← sq] at vp
  have h1 : |val w - val p| ≤ W / 2 ^ 18 := by rw [vp]; linarith only [a1, W00]
  obtain ⟨fs1, es1⟩ := sub_near m fw fp (fit _ (h1.trans (by linarith only [W00])))
  set s1 := ExecFloat.Binary.sub w p m with hs1
  have e1 := er es1 h1
  -- 2 th tl
  have th2' : |val th + val th| ≤ 2 ^ (900 : ℤ) := by
    refine (abs_add_le _ _).trans ((add_le_add thb thb).trans ?_)
    rw [← two_mul, ← zpow_one_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fd, vd⟩ := F64.addM_exact m fth fth (th2'.trans (zpow_le_zpow_right₀ (by norm_num)
    (by norm_num))) (by rw [← two_mul]; exact gth)
  set d := ExecFloat.Binary.add th th m with hd
  rw [← two_mul] at vd
  have h2 : |val d * val tl| ≤ W / 2 ^ 18 := by rw [vd]; linarith only [a2, W00]
  obtain ⟨fm2, em2⟩ := mul_near m fd ftl (fit _ (h2.trans (by linarith only [W00])))
  set m2 := ExecFloat.Binary.mul d tl m with hm2
  have e2' := er em2 h2
  rw [vd] at e2'
  have m2le : |val m2| ≤ W / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub (val m2) (2 * val th * val tl)
    linarith only [this, e2', a2, W00]
  have s1le : |val s1| ≤ W / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub (val s1) (val w - val p)
    have h : |val w - val p| ≤ W / 2 ^ 21 := by rw [vp]; exact a1
    linarith only [this, e1, h, W00]
  have h3 : |val s1 - val m2| ≤ W / 2 ^ 19 :=
    (abs_sub _ _).trans (by linarith only [s1le, m2le, W00])
  obtain ⟨fs2, es2⟩ := sub_near m fs1 fm2 (fit _ (h3.trans (by linarith only [W00])))
  set s2 := ExecFloat.Binary.sub s1 m2 m with hs2
  have e3 := er es2 (h3.trans (by linarith only [W00]))
  -- tl^2
  have h4 : |val tl * val tl| ≤ W / 2 ^ 18 := by rw [← sq]; linarith only [a3, W00]
  obtain ⟨fm3, em3⟩ := mul_near m ftl ftl (fit _ (h4.trans (by linarith only [W00])))
  set m3 := ExecFloat.Binary.mul tl tl m with hm3
  have e4 := er em3 h4
  have m3le : |val m3| ≤ W / 2 ^ 45 := by
    have := abs_sub_abs_le_abs_sub (val m3) (val tl * val tl)
    have h : |val tl * val tl| ≤ W / 2 ^ 46 := by rw [← sq]; exact a3
    linarith only [this, e4, h, W00]
  have s2le : |val s2| ≤ W / 2 ^ 19 + W / 2 ^ 60 := by
    have := abs_sub_abs_le_abs_sub (val s2) (val s1 - val m2)
    linarith only [this, e3, h3, W00]
  have h5 : |val s2 - val m3| ≤ W / 2 ^ 18 :=
    (abs_sub _ _).trans (by linarith only [s2le, m3le, W00])
  obtain ⟨fs3, es3⟩ := sub_near m fs2 fm3 (fit _ (h5.trans (by linarith only [W00])))
  set s3 := ExecFloat.Binary.sub s2 m3 m with hs3
  have e5 := er es3 h5
  -- e2/2
  have h6' : |val e2 * val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64)| ≤
      W / 2 ^ 49 := by
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [a4, W00]
  have h6 := h6'.trans (show W / 2 ^ 49 ≤ W / 2 ^ 18 by linarith only [W00])
  obtain ⟨fm4, em4⟩ := mul_near m fe half.1 (fit _ (h6.trans (by linarith only [W00])))
  set m4 := ExecFloat.Binary.mul e2 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) m
    with hm4
  have e6 := er em4 h6
  have m4le : |val m4| ≤ W / 2 ^ 45 := by
    have := abs_sub_abs_le_abs_sub (val m4)
      (val e2 * val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64))
    linarith only [this, h6', e6, W00]
  rw [hv] at e6
  have s3le : |val s3| ≤ W / 2 ^ 19 + W / 2 ^ 43 := by
    have := abs_sub_abs_le_abs_sub (val s3) (val s2 - val m3)
    have h := (abs_sub (val s2) (val m3)).trans (add_le_add s2le m3le)
    linarith only [this, h, e5, W00]
  have h7 : |val s3 + val m4| ≤ W / 2 ^ 18 :=
    (abs_add_le _ _).trans (by linarith only [s3le, m4le, W00])
  obtain ⟨fr, er'⟩ := add_near m fs3 fm4 (fit _ (h7.trans (by linarith only [W00])))
  have e7 := er er' h7
  have rr : r = ExecFloat.Binary.add s3 m4 m := rfl
  rw [rr]
  refine ⟨fr, ?_⟩
  rw [vp] at e1
  have t1 := abs_le.1 e1
  have t2 := abs_le.1 e2'
  have t3 := abs_le.1 e3
  have t4 := abs_le.1 e4
  rw [← sq] at t4
  have t5 := abs_le.1 e5
  have t6 := abs_le.1 e6
  have t7 := abs_le.1 e7
  rw [abs_le]
  constructor <;>
    linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1,
      t7.2, W00]

/-- The Newton step on the root of `w = v# 1`, for the residual's `e2 = v# 0`. -/
noncomputable def newtonF (m : Mode) (w e2 : Binary64) : Binary64 :=
  let t1 := ExecFloat.Binary.sqrt w m
  let th := hi26 t1
  let tl := ExecFloat.Binary.sub t1 th m
  let r := residE.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons tl (.cons th (.cons w (.cons e2 .nil))))
  ExecFloat.Binary.add t1 (ExecFloat.Binary.div r
    (if (ExecFloat.Binary.ofNatBits 0 : Binary64) < t1 then ExecFloat.Binary.add t1 t1 m
      else ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m) m

/-- The Newton step: from `w`, a rounding of `W - e2/2`, to the root of `W`. -/
theorem newton_dir {m : Mode} (hm : m.Dir) {w e2 : Binary64} {W : ℝ} (fw : Fin64 w)
    (fe2 : Fin64 e2) (Wlo : (2 : ℝ) ^ (-403 : ℤ) ≤ W) (Whi : W ≤ 2 ^ (432 : ℤ))
    (wl : (1 + dlo m) * W ≤ val w) (wu : val w ≤ (1 + dhi m) * W)
    (e2le : |val e2| ≤ W / 2 ^ 48) (eW : |val w + val e2 / 2 - W| ≤ W / 2 ^ 100) :
    Fin64 (newtonF m w e2) ∧ (1 + dlo m - 1 / 2 ^ 63) * √W ≤ val (newtonF m w e2) ∧
      val (newtonF m w e2) ≤ (1 + dhi m + 1 / 2 ^ 63) * √W := by
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) Wlo
  have udv : ud = 1 / 4503599627370496 := ud_eq
  have udl : -ud ≤ dlo m := by sides hm
  have udh : dhi m ≤ ud := by sides hm
  have w0 : 0 ≤ val w := le_trans (mul_nonneg (by sides hm) W0.le) wl
  -- the root of w
  set R := √W with hR
  have R0 : 0 < R := Real.sqrt_pos.2 W0
  have RR : R ^ 2 = W := Real.sq_sqrt W0.le
  have ql : (1 + dlo m / 2 - 1 / 2 ^ 66) * R ≤ √(val w) := by
    refine sqrt_lo (le_trans (mul_le_mul_of_nonneg_right
      (show _ ≤ (1 + dlo m) by sides hm) W0.le) wl) (by sides hm)
  have qh : √(val w) ≤ (1 + dhi m / 2 + 1 / 2 ^ 66) * R := by
    refine sqrt_hi (wu.trans (mul_le_mul_of_nonneg_right
      (show (1 + dhi m) ≤ _ by sides hm) W0.le)) (by sides hm)
  have Rlo : (2 : ℝ) ^ (-202 : ℤ) ≤ R := by
    rw [hR]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ Wlo)
    rw [sq, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have Rhi : R ≤ 2 ^ (216 : ℤ) := by
    rw [hR, Real.sqrt_le_left (by positivity)]
    refine Whi.trans (le_of_eq ?_)
    rw [sq, ← zpow_add₀ (by norm_num)]; norm_num
  have qn : (2 : ℝ) ^ (-1022 : ℤ) ≤ √(val w) := by
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ _ by sides hm) R0.le) ql)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Rlo (by norm_num))
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨ft1, et1⟩ := F64.sqrtM_spec m fw w0
  set t1 := ExecFloat.Binary.sqrt w m with ht1
  have rt1 := round_dir hm qn
  rw [← et1] at rt1
  have t1l : (1 + 3 / 2 * dlo m - 1 / 2 ^ 65) * R ≤ val t1 :=
    chain_lo rt1.1 ql (by sides hm) R0.le (by sides hm)
  have t1u : val t1 ≤ (1 + 3 / 2 * dhi m + 1 / 2 ^ 65) * R :=
    chain_hi rt1.2 qh (by sides hm) R0.le (by sides hm)
  have t1R : |val t1 - R| ≤ R / 2 ^ 50 := by
    have h1 := le_trans (mul_le_mul_of_nonneg_right
      (show 1 - 1 / 2 ^ 50 ≤ 1 + 3 / 2 * dlo m - 1 / 2 ^ 65 by sides hm) R0.le) t1l
    have h2 := t1u.trans (mul_le_mul_of_nonneg_right
      (show 1 + 3 / 2 * dhi m + 1 / 2 ^ 65 ≤ 1 + 1 / 2 ^ 50 by sides hm) R0.le)
    rw [abs_le]
    constructor <;> linarith only [h1, h2]
  have t1half : R / 2 ≤ val t1 ∧ val t1 ≤ 2 * R := by
    have := abs_le.1 t1R
    constructor <;> linarith only [this.1, this.2, R0]
  have t10 : 0 < val t1 := lt_of_lt_of_le (by positivity) t1half.1
  have t1a : (2 : ℝ) ^ (-460 : ℤ) ≤ val t1 := by
    refine le_trans ?_ t1half.1
    refine le_trans ?_ (div_le_div_of_nonneg_right Rlo (by norm_num))
    rw [le_div_iff₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t1b : val t1 ≤ 2 ^ (217 : ℤ) := by
    refine t1half.2.trans ((mul_le_mul_of_nonneg_left Rhi (by norm_num)).trans (le_of_eq ?_))
    rw [← zpow_one_add₀ (by norm_num)]; norm_num
  obtain ⟨fth, th0, thle, tlle, gtl, gsq⟩ := F64.hi26_split ft1 t1a
    (t1b.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  set th := hi26 t1 with hth
  obtain ⟨ftl, etl⟩ := F64.subM_exact m ft1 fth (by
    rw [abs_of_nonneg (sub_nonneg.2 thle)]
    exact (show val t1 - val th ≤ val t1 by linarith only [th0]).trans
      (t1b.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))) gtl
  set tl := ExecFloat.Binary.sub t1 th m with htl
  have gth2 : OnGrid (2 * val th) := F64.onGrid_two_mul (F64.onGrid_val fth)
  have tl0 : 0 ≤ val tl := by rw [etl]; exact sub_nonneg.2 thle
  have tlR : val tl ≤ R / 2 ^ 24 := by
    rw [etl]
    refine tlle.trans ?_
    have := t1half.2
    linarith only [this]
  have thR : val th ≤ 2 * R := thle.trans t1half.2
  have wt1 : |val w - val t1 ^ 2| ≤ W / 2 ^ 48 := by
    have q2 : √(val w) ^ 2 = val w := Real.sq_sqrt w0
    have q0 : 0 ≤ √(val w) := Real.sqrt_nonneg _
    have qR : √(val w) ≤ 2 * R :=
      qh.trans (mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) by sides hm) R0.le)
    have d1 : |val t1 - √(val w)| ≤ R / 2 ^ 50 := by
      have h1 := rt1.1
      have h2 := rt1.2
      have k1 := mul_le_mul_of_nonneg_right udl q0
      have k2 := mul_le_mul_of_nonneg_right udh q0
      have k3 : ud * √(val w) ≤ R / 2 ^ 50 := by
        refine (mul_le_mul_of_nonneg_left qR (by rw [udv]; norm_num)).trans ?_
        rw [udv]; linarith only [R0]
      rw [abs_le]
      generalize ud = u0 at k1 k2 k3
      constructor <;> linarith only [h1, h2, k1, k2, k3]
    have d2 : |val t1 + √(val w)| ≤ 4 * R := by
      rw [abs_of_nonneg (add_nonneg t10.le q0)]
      linarith only [t1half.2, qR]
    rw [abs_sub_comm, show val t1 ^ 2 - val w = (val t1 - √(val w)) * (val t1 + √(val w)) by
      linear_combination q2, abs_mul]
    refine (mul_le_mul d1 d2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [← RR]; ring
  have vth : val th = val t1 - val tl := by rw [etl]; ring
  have a1 : |val w - val th ^ 2| ≤ W / 2 ^ 21 := by
    have h1 : val t1 ^ 2 - val th ^ 2 = val tl * (val t1 + val th) := by rw [vth]; ring
    have h2 : val tl * (val t1 + val th) ≤ R / 2 ^ 24 * (2 * R + 2 * R) :=
      mul_le_mul tlR (add_le_add t1half.2 thR) (add_nonneg t10.le th0) (by positivity)
    have h3 : 0 ≤ val tl * (val t1 + val th) := mul_nonneg tl0 (add_nonneg t10.le th0)
    have h4 : R / 2 ^ 24 * (2 * R + 2 * R) = W / 2 ^ 22 := by rw [← RR]; ring
    have h5 := abs_le.1 wt1
    have h6 : 0 ≤ W := W0.le
    have hh : val w - val th ^ 2 = (val w - val t1 ^ 2) + val tl * (val t1 + val th) := by
      rw [← h1]; ring
    have h7 : val tl * (val t1 + val th) ≤ W / 2 ^ 22 := by
      refine h2.trans (le_of_eq ?_)
      rw [← RR]; ring
    rw [hh, abs_le]
    constructor <;> linarith only [h3, h5.1, h5.2, h6, h7]
  have a2 : |2 * val th * val tl| ≤ W / 2 ^ 21 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) th0) tl0)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left thR (by norm_num)) tlR tl0
      (by positivity)).trans ?_
    refine le_trans (le_of_eq (show _ = W / 2 ^ 22 by rw [← RR]; ring)) (by linarith only [W0])
  have a3 : |val tl ^ 2| ≤ W / 2 ^ 46 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ tl0 tlR 2).trans ?_
    rw [← RR, div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by norm_num)
  have small300 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 ^ (217 : ℤ) → |x| ≤ 2 ^ (300 : ℤ) := fun x h0 h => by
    rw [abs_of_nonneg h0]; exact h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fr, er⟩ := rn_val (m := m) (w := w) (th := th) (tl := tl) (e2 := e2) (W := W)
    fw fth ftl fe2 (by rw [sq]; exact gsq)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) Wlo)
    (Whi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) a1 a2 a3 e2le gth2
    (small300 _ th0 (thle.trans t1b))
  set r := residE.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons tl (.cons th (.cons w (.cons e2 .nil)))) with hr
  -- r against W - t1^2
  have rW : |val r - (W - val t1 ^ 2)| ≤ W / 2 ^ 64 := by
    have e : val w - val th ^ 2 - 2 * val th * val tl - val tl ^ 2 + val e2 / 2 -
        (W - val t1 ^ 2) = val w + val e2 / 2 - W := by
      rw [vth]; ring
    have h1 := abs_sub_le (val r)
      (val w - val th ^ 2 - 2 * val th * val tl - val tl ^ 2 + val e2 / 2) (W - val t1 ^ 2)
    rw [e] at h1
    linarith only [h1, er, eW, W0]
  have rsm : |val r| ≤ W / 2 ^ 46 := by
    have h1 := abs_sub_abs_le_abs_sub (val r) (W - val t1 ^ 2)
    have h2 : |W - val t1 ^ 2| ≤ W / 2 ^ 47 := by
      have h3 := abs_sub_le W (val w) (val t1 ^ 2)
      have h4 : |W - val w| ≤ W / 2 ^ 49 := by
        have k1 := mul_le_mul_of_nonneg_right udl W0.le
        have k2 := mul_le_mul_of_nonneg_right udh W0.le
        have k3 : ud * W ≤ W / 2 ^ 49 := by rw [udv]; linarith only [W0]
        rw [abs_le]
        generalize ud = u0 at k1 k2 k3
        constructor <;> linarith only [wl, wu, k1, k2, k3]
      linarith only [h3, h4, wt1, W0]
    linarith only [h1, h2, rW, W0]
  -- the Newton step
  have z0 : val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
    have : (ExecFloat.Binary.ofNatBits 0 : Binary64) = zero64 := by decide +kernel
    rw [this]; exact F64.zero64_spec.2
  have f0 : Fin64 (ExecFloat.Binary.ofNatBits 0 : Binary64) := by
    have : (ExecFloat.Binary.ofNatBits 0 : Binary64) = zero64 := by decide +kernel
    rw [this]; exact F64.zero64_spec.1
  have pos : (ExecFloat.Binary.ofNatBits 0 : Binary64) < t1 :=
    (F64.lt_iff f0 ft1).2 (by rw [z0]; exact t10)
  have t12 : |val t1 + val t1| ≤ 2 ^ (900 : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    refine (add_le_add t1b t1b).trans ?_
    rw [← two_mul, ← zpow_one_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fd, ed⟩ := F64.addM_exact m ft1 ft1 (t12.trans (zpow_le_zpow_right₀ (by norm_num)
    (by norm_num))) (by rw [← two_mul]; exact F64.onGrid_two_mul (F64.onGrid_val ft1))
  set d := ExecFloat.Binary.add t1 t1 m with hd
  rw [← two_mul] at ed
  have d0 : val d ≠ 0 := by rw [ed]; positivity
  have WR : W / val t1 ≤ 2 * R := by
    rw [div_le_iff₀ t10, ← RR, sq]
    have := mul_le_mul_of_nonneg_left t1half.1 (show 0 ≤ 2 * R by positivity)
    linarith only [this]
  have rd : |val r / val d| ≤ R / 2 ^ 46 := by
    rw [abs_div, ed, abs_of_pos (by positivity : 0 < 2 * val t1), div_le_iff₀ (by positivity)]
    refine rsm.trans ?_
    rw [← RR, sq]
    have := mul_le_mul_of_nonneg_left t1half.1 (show 0 ≤ R / 2 ^ 46 * 2 by positivity)
    linarith only [this]
  have Rfit : R / 2 ^ 46 ≤ 2 ^ (900 : ℤ) :=
    (div_le_self R0.le (by norm_num)).trans
      (Rhi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fq, eq⟩ := F64.divM_err m fr fd d0
    (rd.trans (Rfit.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  set q := ExecFloat.Binary.div r d m with hq
  have etaR : (2 : ℝ) ^ (-1074 : ℤ) ≤ R / 2 ^ 600 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ Rlo
    rw [← zpow_natCast (2 : ℝ) 600, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have qerr : |val q - val r / val d| ≤ R / 2 ^ 90 := by
    have hn : Near (val q) (val r / val d) := by
      unfold Near
      have hu : 2 * F64.u = ud := by unfold F64.u ud; norm_num
      have he : 2 * F64.η = 2 ^ (-1074 : ℤ) := by
        unfold F64.η
        rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
      rwa [hu, he] at eq
    refine hn.err rd ?_
    have := etaR
    generalize (2 : ℝ) ^ (-1074 : ℤ) = e at this ⊢
    rw [udv]; linarith only [this, R0]
  -- t1 + q against R
  have zeta : |val t1 + val q - R| ≤ R / 2 ^ 63 * (3 / 4) := by
    have id : val t1 + val q - R = (val t1 - R) ^ 2 / (2 * val t1) +
        (val r - (W - val t1 ^ 2)) / (2 * val t1) + (val q - val r / val d) := by
      rw [ed, ← RR]; field_simp; ring
    have h1 : |(val t1 - R) ^ 2 / (2 * val t1)| ≤ R / 2 ^ 90 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), div_le_iff₀ (by positivity)]
      have s := pow_le_pow_left₀ (abs_nonneg _) t1R 2
      rw [sq_abs] at s
      refine s.trans (le_trans (b := R / 2 ^ 90 * R) ?_ (mul_le_mul_of_nonneg_left
        (by linarith only [t1half.1]) (by positivity)))
      rw [show R / 2 ^ 90 * R = R ^ 2 / 2 ^ 90 by ring, div_pow, ← pow_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by norm_num)
    have h2 : |(val r - (W - val t1 ^ 2)) / (2 * val t1)| ≤ R / 2 ^ 64 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * val t1), div_le_iff₀ (by positivity)]
      refine rW.trans ?_
      rw [← RR, sq]
      have := mul_le_mul_of_nonneg_left t1half.1 (show 0 ≤ R / 2 ^ 64 * 2 by positivity)
      linarith only [this]
    have h3 := abs_add_le ((val t1 - R) ^ 2 / (2 * val t1) +
      (val r - (W - val t1 ^ 2)) / (2 * val t1)) (val q - val r / val d)
    have h4 := abs_add_le ((val t1 - R) ^ 2 / (2 * val t1))
      ((val r - (W - val t1 ^ 2)) / (2 * val t1))
    rw [id]
    linarith only [h1, h2, h3, h4, qerr, R0]
  have sl' : (1 - 1 / 2 ^ 63 * (3 / 4)) * R ≤ val t1 + val q := by
    have := (abs_le.1 zeta).1; linarith only [this]
  have su' : val t1 + val q ≤ (1 + 1 / 2 ^ 63 * (3 / 4)) * R := by
    have := (abs_le.1 zeta).2; linarith only [this]
  have sn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val t1 + val q := by
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ 1 - 1 / 2 ^ 63 * (3 / 4) by norm_num) R0.le) sl')
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Rlo (by norm_num))
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have tqb : |val t1 + val q| ≤ 2 ^ (900 : ℤ) := by
    rw [abs_of_nonneg (le_trans (by positivity) sn)]
    refine su'.trans ((mul_le_mul (show (1 : ℝ) + 1 / 2 ^ 63 * (3 / 4) ≤ 2 by norm_num) Rhi R0.le
      (by norm_num)).trans ?_)
    rw [← zpow_one_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fT, eT⟩ := F64.addM_spec m ft1 fq (tqb.trans (zpow_le_zpow_right₀ (by norm_num)
    (by norm_num)))
  have eq' : newtonF m w e2 = ExecFloat.Binary.add t1 q m := by
    simp only [newtonF]
    rw [← ht1, ← hth, ← htl, ← hr, ite_eq_left pos, ← hd, ← hq]
  have rT := round_dir hm sn
  rw [← eT, ← eq'] at rT
  refine ⟨eq' ▸ fT, ?_, ?_⟩
  · exact chain_lo rT.1 sl' (by sides hm) R0.le (by sides hm)
  · exact chain_hi rT.2 su' (by sides hm) R0.le (by sides hm)

end Mathri.Complex.Sqrt
