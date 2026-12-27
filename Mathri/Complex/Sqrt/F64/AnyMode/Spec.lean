/-
**`csqrt_pe2` in the directed modes**: each part within 4 ulps at every finite argument, and the
special values of Annex G, in the caller's mode.
-/
module

public import Mathri.Complex.Sqrt.F64.AnyMode.Root
import Mathri.Complex.NonFinite
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Sqrt

open Mathri.IR FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.F64 (Fin64 val zero64 hi26 OnGrid)

set_option exponentiation.threshold 2000

private noncomputable abbrev pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

/-! ## Powers of two -/

/-- The word of `2^(k - 1023)`. -/
private theorem pow_word (k : ℕ) (h0 : 0 < k) (h1 : k < 2047) :
    Fin64 (ExecFloat.Binary.ofNatBits (k * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (k * 2 ^ 52) : Binary64) = 2 ^ ((k : ℤ) - 1023) := by
  have lt : k * 2 ^ 52 < 2 ^ 63 := by omega
  have tb := F64.toNatBits_ofNatBits64 (k * 2 ^ 52) (by omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits (k * 2 ^ 52) : Binary64) := by
    unfold Fin64; rw [F64.fin_iff_word64, tb]; omega
  refine ⟨f, ?_⟩
  rw [F64.val_word f (by rw [tb]; omega), tb, ite_eq_left lt, one_mul, Nat.mod_eq_of_lt lt]
  unfold F64.wordAbs
  rw [Nat.mul_mod_left, Nat.add_zero, Nat.mul_div_cancel _ (by positivity)]
  push_cast
  rw [show (4503599627370496 : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; omega

private theorem word_of {w : ℕ} (k : ℕ) (e : ℤ) (hw : w = k * 2 ^ 52) (h0 : 0 < k) (h1 : k < 2047)
    (he : (k : ℤ) - 1023 = e) : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary64) = 2 ^ e := by
  subst hw he; exact pow_word k h0 h1

private theorem zero_word : (ExecFloat.Binary.ofNatBits 0 : Binary64) = zero64 := by decide +kernel

private theorem scale_grid {v : ℝ} (hv : OnGrid v) (k : ℤ)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k|) : OnGrid (v * 2 ^ k) := by
  obtain ⟨M, e, rfl, hM, he⟩ := hv
  refine ⟨M, e + k, by rw [mul_assoc, ← zpow_add₀ (by norm_num)], hM, ?_⟩
  by_contra c
  have e1 : (M : ℝ) * 2 ^ e * 2 ^ k = M * 2 ^ (e + k) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]
  rw [e1, abs_mul, abs_of_pos (F64.two_zpow_pos _), ← Int.cast_abs] at h
  have hM' : ((|M| : ℤ) : ℝ) < 2 ^ (53 : ℤ) := by exact_mod_cast hM
  have : ((|M| : ℤ) : ℝ) * 2 ^ (e + k) < 2 ^ (-1022 : ℤ) := by
    refine (mul_lt_mul_of_pos_right hM' (F64.two_zpow_pos _)).trans_le ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact absurd h (not_le.2 this)

/-! ## The program's steps -/

/-- The divisor of the smaller part: `2t`, or `1` where `t` is zero. -/
private noncomputable def dbl (m : Mode) (T : Binary64) : Binary64 :=
  if (ExecFloat.Binary.ofNatBits 0 : Binary64) < T then ExecFloat.Binary.add T T m
  else ExecFloat.Binary.ofNatBits 0x3ff0000000000000

private noncomputable def pick (hi : Binary64) (u v w : ℕ) : Binary64 :=
  if hi < ExecFloat.Binary.ofNatBits 0x26f0000000000000 then ExecFloat.Binary.ofNatBits u
  else if hi < ExecFloat.Binary.ofNatBits 0x58f0000000000000 then ExecFloat.Binary.ofNatBits v
  else ExecFloat.Binary.ofNatBits w

private theorem parts_ev (m : Mode) (ax ay hi lo c d lc b a xc t0 t : Binary64)
    (e1 : hi = if ax < ay then ay else ax) (e2 : lo = if ax < ay then ax else ay)
    (e3 : c = pick hi 0x6bb0000000000000 0x3ff0000000000000 0x1a70000000000000)
    (e4 : d = pick hi 0x2a10000000000000 0x3ff0000000000000 0x52b0000000000000)
    (e5 : lc = ExecFloat.Binary.mul lo c m)
    (e6 : b = if lc < ExecFloat.Binary.ofNatBits 0x2330000000000000
      then ExecFloat.Binary.ofNatBits 0 else lc)
    (e7 : a = ExecFloat.Binary.mul hi c m) (e8 : xc = ExecFloat.Binary.mul ax c m)
    (e9 : t0 = rootE.evalM m pool (.cons xc (.cons b (.cons a .nil))))
    (e10 : t = abs64F (ExecFloat.Binary.mul t0 d m)) :
    partsAnyE.evalM m pool (.cons ay (.cons ax .nil)) =
      (t, abs64F (ExecFloat.Binary.div ay (dbl m t) m), ()) := by
  subst e10 e9 e8 e7 e6 e5 e4 e3 e2 e1
  unfold partsAnyE dbl pick pick3E dblE
  generalize rootE = R
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  rfl

/-! ## The parts -/

private theorem sqBig_scale {c : ℝ} (hc : 0 ≤ c) (u v : ℝ) :
    sqBig (c * u) (c * v) = √c * sqBig u v := by
  unfold sqBig Hypot.norm
  have e : (c * u) ^ 2 + (c * v) ^ 2 = c ^ 2 * (u ^ 2 + v ^ 2) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, abs_mul, abs_of_nonneg hc,
    ← mul_add, mul_div_assoc, Real.sqrt_mul hc]

/-- The accuracy of a smaller part: relative, or of the subnormal range. -/
private def Small (w v : ℝ) : Prop :=
  |w - v| ≤ 15 / 8 * ud * v ∨ |w - v| ≤ 4 * 2 ^ (-1074 : ℤ)

/-- The quotient `|y|/2t` for a `t` that errs to the side of the mode. -/
private theorem oth_dir {m : Mode} (hm : m.Dir) {ay T : Binary64} {v : ℝ} (fy : Fin64 ay)
    (fT : Fin64 T) (y0 : 0 ≤ val ay) (v0 : 0 < v) (vhi : v ≤ 2 ^ (600 : ℤ))
    (yv : val ay / (2 * v) ≤ v)
    (Tl : (1 + 7 / 4 * dlo m - 1 / 2 ^ 57) * v ≤ val T)
    (Tu : val T ≤ (1 + 7 / 4 * dhi m + 1 / 2 ^ 57) * v) :
    let o := abs64F (ExecFloat.Binary.div ay (dbl m T) m)
    Fin64 o ∧ 0 ≤ val o ∧ Small (val o) (val ay / (2 * v)) ∧ (val ay = 0 → o = zero64) := by
  intro o
  have udv : ud = 1 / 4503599627370496 := ud_eq
  have T1 : (1 / 2) * v ≤ val T :=
    le_trans (mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ _ by sides hm) v0.le) Tl
  have T2 : val T ≤ 2 * v :=
    Tu.trans (mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) by sides hm) v0.le)
  have T0 : 0 < val T := lt_of_lt_of_le (by positivity) T1
  have pos : (ExecFloat.Binary.ofNatBits 0 : Binary64) < T := by
    rw [zero_word]
    exact (F64.lt_iff F64.zero64_spec.1 fT).2 (by rw [F64.zero64_spec.2]; exact T0)
  have TT : |val T + val T| ≤ 2 ^ (900 : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    refine (add_le_add T2 T2).trans ?_
    refine le_trans (b := 4 * 2 ^ (600 : ℤ)) (by linarith only [vhi]) ?_
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fd, ed⟩ := F64.addM_exact m fT fT (TT.trans (zpow_le_zpow_right₀ (by norm_num)
    (by norm_num))) (by rw [← two_mul]; exact F64.onGrid_two_mul (F64.onGrid_val fT))
  rw [← two_mul] at ed
  have ee : dbl m T = ExecFloat.Binary.add T T m := by unfold dbl; rw [ite_eq_left pos]
  have d0 : val (ExecFloat.Binary.add T T m) ≠ 0 := by rw [ed]; positivity
  set z := val ay / (2 * val T) with hz
  have z0 : 0 ≤ z := div_nonneg y0 (by positivity)
  set vo := val ay / (2 * v) with hvo
  have vo0 : 0 ≤ vo := div_nonneg y0 (by positivity)
  -- z against vo
  have zv : z * val T = vo * v := by
    rw [hz, hvo]; field_simp
  have zl : (1 - 9 / 5 * dhi m - 1 / 2 ^ 56) * vo ≤ z := by
    have h1 : z * val T ≤ z * ((1 + 7 / 4 * dhi m + 1 / 2 ^ 57) * v) :=
      mul_le_mul_of_nonneg_left Tu z0
    rw [zv] at h1
    have h2 : vo ≤ z * (1 + 7 / 4 * dhi m + 1 / 2 ^ 57) :=
      le_of_mul_le_mul_right (by rw [mul_assoc]; exact h1) v0
    have k : (1 - 9 / 5 * dhi m - 1 / 2 ^ 56) * (1 + 7 / 4 * dhi m + 1 / 2 ^ 57) ≤ 1 := by sides hm
    have k0 : 0 ≤ 1 - 9 / 5 * dhi m - 1 / 2 ^ 56 := by sides hm
    refine (mul_le_mul_of_nonneg_left h2 k0).trans ?_
    have := mul_le_mul_of_nonneg_left k z0
    linarith only [this]
  have zu : z ≤ (1 - 9 / 5 * dlo m + 1 / 2 ^ 56) * vo := by
    have h1 : z * ((1 + 7 / 4 * dlo m - 1 / 2 ^ 57) * v) ≤ z * val T :=
      mul_le_mul_of_nonneg_left Tl z0
    rw [zv] at h1
    have h2 : z * (1 + 7 / 4 * dlo m - 1 / 2 ^ 57) ≤ vo :=
      le_of_mul_le_mul_right (by rw [mul_assoc]; exact h1) v0
    have k : 1 ≤ (1 - 9 / 5 * dlo m + 1 / 2 ^ 56) * (1 + 7 / 4 * dlo m - 1 / 2 ^ 57) := by sides hm
    have k0 : 0 ≤ 1 - 9 / 5 * dlo m + 1 / 2 ^ 56 := by sides hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 k0)
    have := mul_le_mul_of_nonneg_left k z0
    linarith only [this]
  have zb : |val ay / val (ExecFloat.Binary.add T T m)| ≤ 2 ^ (1023 : ℤ) := by
    rw [ed, ← hz, abs_of_nonneg z0]
    refine zu.trans ?_
    refine le_trans (mul_le_mul (show 1 - 9 / 5 * dlo m + 1 / 2 ^ 56 ≤ (2 : ℝ) by sides hm)
      (yv.trans vhi) vo0 (by norm_num)) ?_
    rw [← zpow_one_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fq, eq⟩ := F64.divM_spec m fy fd d0 zb
  rw [ed, ← hz] at eq
  set q := ExecFloat.Binary.div ay (ExecFloat.Binary.add T T m) m with hq
  have eo : o = abs64F q := by simp only [o, ee, hq]
  obtain ⟨fo, vo'⟩ := abs64F_spec fq
  rw [eo]
  have q0 : 0 ≤ val q := by
    rw [eq]
    exact (F64.roundAtM_between m F64.onGrid_zero (F64.onGrid_roundAtM .up z) z0
      (by rw [Model.roundAt_eq_round]; exact le_round_ceil _)).1
  have vq : val (abs64F q) = val q := by rw [vo', abs_of_nonneg q0]
  refine ⟨fo, by rw [vq]; exact q0, ?_, fun h => ?_⟩
  · rw [vq, eq]
    by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ z
    · left
      have r := round_dir hm hn
      have k1 : (1 - 15 / 8 * ud) ≤ (1 + dlo m) * (1 - 9 / 5 * dhi m - 1 / 2 ^ 56) := by
        rw [udv]; sides hm
      have k2 : (1 + dhi m) * (1 - 9 / 5 * dlo m + 1 / 2 ^ 56) ≤ 1 + 15 / 8 * ud := by
        rw [udv]; sides hm
      have l : (1 - 15 / 8 * ud) * vo ≤ Model.roundAt F64.fmt z m := by
        refine (mul_le_mul_of_nonneg_right k1 vo0).trans (le_trans ?_ r.1)
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left zl (by sides hm)
      have u : Model.roundAt F64.fmt z m ≤ (1 + 15 / 8 * ud) * vo := by
        refine r.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right k2 vo0))
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left zu (by sides hm)
      rw [abs_le]
      constructor <;> linarith only [l, u]
    · right
      have e := F64.roundAtM_err m z
      have zs : z ≤ 2 ^ (-1022 : ℤ) := (not_le.1 hn).le
      have hu : 2 * F64.u = ud := by unfold F64.u ud; norm_num
      have he : 2 * F64.η = 2 ^ (-1074 : ℤ) := by
        unfold F64.η
        rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
      rw [hu, he, abs_of_nonneg z0] at e
      have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) := by
        rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
      have e1 : ud * z ≤ 2 ^ (-1074 : ℤ) := by
        refine (mul_le_mul_of_nonneg_left zs (by rw [udv]; norm_num)).trans (le_of_eq ?_)
        rw [e22, udv, ← mul_assoc]; norm_num
      have vo2 : vo ≤ 1001 / 1000 * 2 ^ (-1022 : ℤ) := by
        have := mul_le_mul_of_nonneg_right
          (show (1000 / 1001 : ℝ) ≤ 1 - 9 / 5 * dhi m - 1 / 2 ^ 56 by sides hm) vo0
        generalize (2 : ℝ) ^ (-1022 : ℤ) = t at zs ⊢
        linarith only [this, zl, zs]
      have zvo : |z - vo| ≤ 19 / 10 * 2 ^ (-1074 : ℤ) := by
        have a1 := mul_le_mul_of_nonneg_right
          (show 1 - 15 / 8 * ud ≤ 1 - 9 / 5 * dhi m - 1 / 2 ^ 56 by rw [udv]; sides hm) vo0
        have a2 := mul_le_mul_of_nonneg_right
          (show 1 - 9 / 5 * dlo m + 1 / 2 ^ 56 ≤ 1 + 15 / 8 * ud by rw [udv]; sides hm) vo0
        have a3 : 15 / 8 * ud * vo ≤ 19 / 10 * 2 ^ (-1074 : ℤ) := by
          refine (mul_le_mul_of_nonneg_left vo2 (by rw [udv]; norm_num)).trans ?_
          rw [e22, udv]
          have := (F64.two_zpow_pos (-1074)).le
          generalize (2 : ℝ) ^ (-1074 : ℤ) = t at this ⊢
          linarith only [this]
        rw [abs_le]
        generalize (2 : ℝ) ^ (-1074 : ℤ) = t at a3 ⊢
        generalize ud = u0 at a1 a2 a3
        constructor <;> linarith only [a1, a2, a3, zl, zu]
      have t1 := abs_sub_le (Model.roundAt F64.fmt z m) z vo
      have t2 : |Model.roundAt F64.fmt z m - z| ≤ 2 * 2 ^ (-1074 : ℤ) := by
        refine e.trans ?_; linarith only [e1]
      have := (F64.two_zpow_pos (-1074)).le
      generalize (2 : ℝ) ^ (-1074 : ℤ) = t at t2 zvo this ⊢
      linarith only [t1, t2, zvo, this]
  · have : val q = 0 := by
      rw [eq, hz, h, zero_div]
      exact Model.roundAt_zero F64.fmt m
    exact (abs64F_pz q).zero fo (by rw [vq, this])

/-- The scale `c = 2^(2k)` of the parts and `d = 2^-k` of the root. -/
private theorem scale_spec {hi : Binary64} (fhi : Fin64 hi)
    (h0 : (2 : ℝ) ^ (-1074 : ℤ) ≤ val hi) (h1 : val hi ≤ 2 ^ (1024 : ℤ)) :
    ∃ k : ℤ, |k| ≤ 350 ∧
      Fin64 (pick hi 0x6bb0000000000000 0x3ff0000000000000 0x1a70000000000000) ∧
      val (pick hi 0x6bb0000000000000 0x3ff0000000000000 0x1a70000000000000) = 2 ^ (2 * k) ∧
      Fin64 (pick hi 0x2a10000000000000 0x3ff0000000000000 0x52b0000000000000) ∧
      val (pick hi 0x2a10000000000000 0x3ff0000000000000 0x52b0000000000000) = 2 ^ (-k) ∧
      (2 : ℝ) ^ (-400 : ℤ) ≤ val hi * 2 ^ (2 * k) ∧ val hi * 2 ^ (2 * k) ≤ 2 ^ (430 : ℤ) := by
  have p1 := word_of (w := 0x26f0000000000000) 623 (-400) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have p2 := word_of (w := 0x58f0000000000000) 1423 400 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have one := word_of (w := 0x3ff0000000000000) 1023 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have mul : ∀ {a b : ℤ} {l u : ℤ}, (2 : ℝ) ^ a ≤ val hi → val hi ≤ 2 ^ b → ∀ j : ℤ,
      l ≤ a + j → b + j ≤ u → (2 : ℝ) ^ l ≤ val hi * 2 ^ j ∧ val hi * 2 ^ j ≤ 2 ^ u := by
    intro a b l u ha hb j hl hu
    constructor
    · refine le_trans (zpow_le_zpow_right₀ (by norm_num) hl) ?_
      rw [zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_right ha (F64.two_zpow_pos _).le
    · refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) hu)
      rw [zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_right hb (F64.two_zpow_pos _).le
  have l1 := F64.lt_iff fhi p1.1
  have l2 := F64.lt_iff fhi p2.1
  rw [p1.2] at l1
  rw [p2.2] at l2
  unfold pick
  by_cases c1 : hi < ExecFloat.Binary.ofNatBits 0x26f0000000000000
  · have q := word_of (w := 0x6bb0000000000000) 1723 (2 * 350) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have r := word_of (w := 0x2a10000000000000) 673 (-350) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have b := mul (l := -400) (u := 430) h0 (l1.1 c1).le (2 * 350) (by norm_num) (by norm_num)
    exact ⟨350, by norm_num, by rw [ite_eq_left c1]; exact q.1, by rw [ite_eq_left c1]; exact q.2,
      by rw [ite_eq_left c1]; exact r.1, by rw [ite_eq_left c1]; exact r.2, b.1, b.2⟩
  have g1 : (2 : ℝ) ^ (-400 : ℤ) ≤ val hi := not_lt.1 fun c => c1 (l1.2 c)
  by_cases c2 : hi < ExecFloat.Binary.ofNatBits 0x58f0000000000000
  · have b := mul (l := -400) (u := 430) g1 (l2.1 c2).le (2 * 0) (by norm_num) (by norm_num)
    exact ⟨0, by norm_num, by rw [ite_eq_right c1, ite_eq_left c2]; exact one.1,
      by rw [ite_eq_right c1, ite_eq_left c2, one.2]; norm_num,
      by rw [ite_eq_right c1, ite_eq_left c2]; exact one.1,
      by rw [ite_eq_right c1, ite_eq_left c2, one.2]; norm_num, b.1, b.2⟩
  have g2 : (2 : ℝ) ^ (400 : ℤ) ≤ val hi := not_lt.1 fun c => c2 (l2.2 c)
  have q := word_of (w := 0x1a70000000000000) 423 (2 * -300) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have r := word_of (w := 0x52b0000000000000) 1323 (- -300) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b := mul (l := -400) (u := 430) g2 h1 (2 * -300) (by norm_num) (by norm_num)
  exact ⟨-300, by norm_num, by rw [ite_eq_right c1, ite_eq_right c2]; exact q.1,
    by rw [ite_eq_right c1, ite_eq_right c2]; exact q.2,
    by rw [ite_eq_right c1, ite_eq_right c2]; exact r.1,
    by rw [ite_eq_right c1, ite_eq_right c2]; exact r.2, b.1, b.2⟩

/-- The value of the larger part for scaled parts, from `csqrtAlt`'s ones. -/
private theorem root_near {a b xc B X : ℝ} (a0 : (2 : ℝ) ^ (-400 : ℤ) ≤ a) (X0 : 0 ≤ X)
    (xc0 : 0 ≤ xc) (hb : |b - B| ≤ 2 ^ (-459 : ℤ)) (hx : |xc - X| ≤ 2 ^ (-459 : ℤ))
    (BX : a ≤ √(a ^ 2 + B ^ 2)) :
    let V' := √((√(a ^ 2 + b ^ 2) + xc) / 2)
    let V := √((√(a ^ 2 + B ^ 2) + X) / 2)
    0 < V ∧ (1 - 1 / 2 ^ 58) * V ≤ V' ∧ V' ≤ (1 + 1 / 2 ^ 59) * V := by
  intro V' V
  have a00 : 0 < a := lt_of_lt_of_le (by positivity) a0
  set H := √(a ^ 2 + B ^ 2) with hH
  set H' := √(a ^ 2 + b ^ 2) with hH'
  have H0 : 0 ≤ H := Real.sqrt_nonneg _
  have H'0 : 0 ≤ H' := Real.sqrt_nonneg _
  have Vsq : V ^ 2 = (H + X) / 2 := Real.sq_sqrt (by positivity)
  have V'sq : V' ^ 2 = (H' + xc) / 2 := Real.sq_sqrt (by positivity)
  have V0 : 0 ≤ V := Real.sqrt_nonneg _
  have V'0 : 0 ≤ V' := Real.sqrt_nonneg _
  have low : (2 : ℝ) ^ (-401 : ℤ) ≤ V ^ 2 := by
    rw [Vsq, show (-401 : ℤ) = -400 - 1 by norm_num, zpow_sub_one₀ (by norm_num)]
    have := a0.trans BX
    generalize (2 : ℝ) ^ (-400 : ℤ) = t at this ⊢
    linarith only [this, X0]
  have Vp : 0 < V := by
    refine lt_of_le_of_ne V0 fun h => ?_
    rw [← h, zero_pow two_ne_zero] at low
    exact absurd (F64.two_zpow_pos (-401)) (not_lt.2 low)
  have lip : |H' - H| ≤ |b - B| := by
    have := norm_lip a b a B
    rw [sub_self, abs_zero, zero_add] at this
    exact this
  have d : |V' ^ 2 - V ^ 2| ≤ 1 / 2 ^ 58 * V ^ 2 := by
    have h1 : |V' ^ 2 - V ^ 2| ≤ 2 ^ (-459 : ℤ) := by
      rw [V'sq, Vsq, show (H' + xc) / 2 - (H + X) / 2 = ((H' - H) + (xc - X)) / 2 by ring,
        abs_div, abs_two]
      have := abs_add_le (H' - H) (xc - X)
      generalize (2 : ℝ) ^ (-459 : ℤ) = t at hb hx ⊢
      linarith only [this, lip, hb, hx]
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left low (by norm_num)))
    rw [show (1 : ℝ) / 2 ^ 58 = 2 ^ (-58 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have d' := abs_le.1 d
  refine ⟨Vp, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ V'0
    have k : (1 - 1 / 2 ^ 58) ^ 2 ≤ (1 - 1 / 2 ^ 58 : ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_right k (sq_nonneg V)
    rw [mul_pow]; linarith only [this, d'.1]
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) V0)
    have k : (1 + 1 / 2 ^ 58 : ℝ) ≤ (1 + 1 / 2 ^ 59) ^ 2 := by norm_num
    have := mul_le_mul_of_nonneg_right k (sq_nonneg V)
    rw [mul_pow]; linarith only [this, d'.2]

/-- **The parts** of the root of finite `ax, ay ≥ 0`, not both zero. -/
private theorem parts_dir {m : Mode} (hm : m.Dir) {ax ay : Binary64} (fx : Fin64 ax)
    (fy : Fin64 ay) (x0 : 0 ≤ val ax) (y0 : 0 ≤ val ay) (nz : ¬ (val ax = 0 ∧ val ay = 0)) :
    let P := partsAnyE.evalM m pool (.cons ay (.cons ax .nil))
    let v := sqBig (val ax) (val ay)
    Fin64 P.1 ∧ |val P.1 - v| ≤ 15 / 8 * ud * v ∧ Fin64 P.2.1 ∧ 0 ≤ val P.2.1 ∧
      Small (val P.2.1) (val ay / (2 * v)) ∧ (val ay = 0 → P.2.1 = zero64) := by
  intro P v
  -- the larger and the smaller
  set hi := (if ax < ay then ay else ax : Binary64) with ehi
  set lo := (if ax < ay then ax else ay : Binary64) with elo
  have l := F64.lt_iff fx fy
  have hl : Fin64 hi ∧ Fin64 lo ∧ val hi = max (val ax) (val ay) ∧
      val lo = min (val ax) (val ay) ∧
      (val ax = val hi ∧ val ay = val lo ∨ val ax = val lo ∧ val ay = val hi) := by
    by_cases c : ax < ay
    · have h := (l.1 c).le
      rw [ehi, elo, ite_eq_left c, ite_eq_left c]
      exact ⟨fy, fx, (max_eq_right h).symm, (min_eq_left h).symm, .inr ⟨rfl, rfl⟩⟩
    · have h : val ay ≤ val ax := not_lt.1 fun c' => c (l.2 c')
      rw [ehi, elo, ite_eq_right c, ite_eq_right c]
      exact ⟨fx, fy, (max_eq_left h).symm, (min_eq_right h).symm, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨fhi, flo, vhi, vlo, sw⟩ := hl
  have lo0 : 0 ≤ val lo := by rw [vlo]; exact le_min x0 y0
  have lohi : val lo ≤ val hi := by rw [vhi, vlo]; exact min_le_max
  have hip : 0 < val hi := by
    rw [vhi]
    rcases (not_and_or.1 nz) with h | h
    · exact lt_of_lt_of_le (lt_of_le_of_ne x0 (Ne.symm h)) (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_of_le_of_ne y0 (Ne.symm h)) (le_max_right _ _)
  have h1074 : (2 : ℝ) ^ (-1074 : ℤ) ≤ val hi := by
    obtain ⟨M, e, h, -, he⟩ := F64.onGrid_val fhi
    have M0 : 0 < M := by
      have := hip
      rw [h] at this
      exact_mod_cast pos_of_mul_pos_left this (F64.two_zpow_pos e).le
    rw [h]
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) he) ?_
    exact le_mul_of_one_le_left (F64.two_zpow_pos e).le (by exact_mod_cast M0)
  have h1024 : val hi ≤ 2 ^ (1024 : ℤ) := (le_abs_self _).trans (val_lt fhi).le
  obtain ⟨k, hk, fc, vc, fd, vd, alo, ahi⟩ := scale_spec fhi h1074 h1024
  set c := pick hi 0x6bb0000000000000 0x3ff0000000000000 0x1a70000000000000 with ec
  set d := pick hi 0x2a10000000000000 0x3ff0000000000000 0x52b0000000000000 with ed
  have C0 : (0 : ℝ) < 2 ^ (2 * k) := F64.two_zpow_pos _
  have big : (2 : ℝ) ^ (430 : ℤ) ≤ 2 ^ (900 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big' : (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have prod : ∀ w : Binary64, Fin64 w → 0 ≤ val w → val w ≤ val hi →
      let p := ExecFloat.Binary.mul w c m
      let z := val w * 2 ^ (2 * k)
      Fin64 p ∧ 0 ≤ val p ∧ val p ≤ val hi * 2 ^ (2 * k) ∧
        ((2 : ℝ) ^ (-1022 : ℤ) ≤ z ∧ val p = z ∨
          z < 2 ^ (-1022 : ℤ) ∧ val p ≤ 2 ^ (-1022 : ℤ)) := by
    intro w fw w0 wh p z
    have z0 : 0 ≤ z := mul_nonneg w0 C0.le
    have zh : z ≤ val hi * 2 ^ (2 * k) := mul_le_mul_of_nonneg_right wh C0.le
    have ev : val w * val c = z := by rw [vc]
    have zb : |val w * val c| ≤ 2 ^ (1023 : ℤ) := by
      rw [ev, abs_of_nonneg z0]; exact zh.trans (ahi.trans (big.trans big'))
    obtain ⟨fp, ep⟩ := F64.mulM_spec m fw fc zb
    rw [ev] at ep
    have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ val hi * 2 ^ (2 * k) :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) alo
    have gm : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by
      simpa using F64.onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
    by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ z
    · have g : OnGrid z := scale_grid (F64.onGrid_val fw) (2 * k) (by
        rw [abs_of_nonneg z0]; exact h)
      have : val p = z := by rw [ep]; exact F64.roundAtM_of_onGrid m g
      exact ⟨fp, this ▸ z0, this ▸ zh, .inl ⟨h, this⟩⟩
    · have h' := not_le.1 h
      have b := F64.roundAtM_between m F64.onGrid_zero gm z0 h'.le
      rw [← ep] at b
      exact ⟨fp, b.1, b.2.trans low, .inr ⟨h', b.2⟩⟩
  obtain ⟨fa, a0, -, ha⟩ := prod hi fhi hip.le le_rfl
  obtain ⟨flc, lc0, lcle, hlc⟩ := prod lo flo lo0 lohi
  obtain ⟨fxc, xc0, -, hxc⟩ := prod ax fx x0 (by rw [vhi]; exact le_max_left _ _)
  set a := ExecFloat.Binary.mul hi c m with ea
  set lc := ExecFloat.Binary.mul lo c m with elc
  set xc := ExecFloat.Binary.mul ax c m with exc
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ val hi * 2 ^ (2 * k) :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) alo
  have va : val a = val hi * 2 ^ (2 * k) := by
    rcases ha with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (not_lt.2 low)
  -- b
  have p460 := word_of (w := 0x2330000000000000) 563 (-460) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  set b := (if lc < ExecFloat.Binary.ofNatBits 0x2330000000000000
    then ExecFloat.Binary.ofNatBits 0 else lc : Binary64) with eb
  have t1022 : (2 : ℝ) ^ (-1022 : ℤ) < 2 ^ (-460 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have t459 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-459 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t460 : (2 : ℝ) ^ (-460 : ℤ) ≤ 2 ^ (-459 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hb : Fin64 b ∧ (b = zero64 ∨ (2 : ℝ) ^ (-460 : ℤ) ≤ val b) ∧
      |val b - val lo * 2 ^ (2 * k)| ≤ 2 ^ (-459 : ℤ) ∧ val b ≤ val a := by
    have lt := F64.lt_iff flc p460.1
    rw [p460.2] at lt
    have z0' : 0 ≤ val lo * 2 ^ (2 * k) := mul_nonneg lo0 C0.le
    by_cases h : lc < ExecFloat.Binary.ofNatBits 0x2330000000000000
    · have e : b = zero64 := by rw [eb, ite_eq_left h, zero_word]
      have small : val lo * 2 ^ (2 * k) ≤ 2 ^ (-459 : ℤ) := by
        rcases hlc with ⟨-, e'⟩ | ⟨h', -⟩
        · rw [← e']; exact (lt.1 h).le.trans t460
        · exact h'.le.trans t459
      refine ⟨e ▸ F64.zero64_spec.1, .inl e, ?_, ?_⟩
      · rw [e, F64.zero64_spec.2, zero_sub, abs_neg, abs_of_nonneg z0']; exact small
      · rw [e, F64.zero64_spec.2]; exact a0
    · have e : b = lc := by rw [eb, ite_eq_right h]
      have h' : (2 : ℝ) ^ (-460 : ℤ) ≤ val lc := not_lt.1 fun c' => h (lt.2 c')
      have ex : val lc = val lo * 2 ^ (2 * k) := by
        rcases hlc with ⟨-, e'⟩ | ⟨-, h''⟩
        · exact e'
        · exact absurd (h'.trans h'') (not_le.2 t1022)
      refine ⟨e ▸ flc, .inr (e ▸ h'), ?_, ?_⟩
      · rw [e, ex, sub_self, abs_zero]; exact (F64.two_zpow_pos _).le
      · rw [e, va]; exact lcle
  obtain ⟨fb, rb, bB, ba⟩ := hb
  have xa : val xc ≤ val a := by
    rcases hxc with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, va, vhi]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) C0.le
    · rw [va]; exact h.trans low
  have xcX : |val xc - val ax * 2 ^ (2 * k)| ≤ 2 ^ (-459 : ℤ) := by
    rcases hxc with ⟨-, h⟩ | ⟨h, h'⟩
    · rw [h, sub_self, abs_zero]; exact (F64.two_zpow_pos _).le
    · have z0' : 0 ≤ val ax * 2 ^ (2 * k) := mul_nonneg x0 C0.le
      rw [abs_le]
      constructor <;> linarith only [h, h', z0', xc0, t459]
  have alo' : (2 : ℝ) ^ (-400 : ℤ) ≤ val a := va ▸ alo
  have ahi' : val a ≤ 2 ^ (430 : ℤ) := va ▸ ahi
  obtain ⟨fT0, T0l, T0u⟩ := root_dir hm fa fb fxc alo' ahi' rb ba xc0 xa
  set t0 := rootE.evalM m pool (.cons xc (.cons b (.cons a .nil))) with et0
  -- the value of the scaled root
  set A := val a with hA
  set B := val lo * 2 ^ (2 * k) with hB
  set X := val ax * 2 ^ (2 * k) with hX
  have X0 : 0 ≤ X := mul_nonneg x0 C0.le
  have nrm : √(A ^ 2 + B ^ 2) = Hypot.norm (2 ^ (2 * k) * val ax) (2 ^ (2 * k) * val ay) := by
    unfold Hypot.norm
    congr 1
    rw [va, hB]
    rcases sw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have AH : A ≤ √(A ^ 2 + B ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨Vp, V'l, V'u⟩ := root_near (b := val b) alo' X0 xc0 bB xcX AH
  set V := √((√(A ^ 2 + B ^ 2) + X) / 2) with hV
  set V' := √((√(A ^ 2 + val b ^ 2) + val xc) / 2) with hV'
  have Vv : V = 2 ^ k * v := by
    have e : V = sqBig (2 ^ (2 * k) * val ax) (2 ^ (2 * k) * val ay) := by
      unfold sqBig
      rw [hV, nrm, abs_of_nonneg (mul_nonneg C0.le x0), mul_comm (2 ^ (2 * k)) (val ax), ← hX]
    rw [e, sqBig_scale C0.le]
    congr 1
    rw [show 2 * k = k + k by ring, zpow_add₀ (by norm_num),
      Real.sqrt_mul_self (F64.two_zpow_pos _).le]
  have v0 : 0 < v := by
    have := Vv ▸ Vp
    exact pos_of_mul_pos_right this (F64.two_zpow_pos _).le
  have udv : ud = 1 / 4503599627370496 := ud_eq
  have Tl0 : (1 + 7 / 4 * dlo m - 1 / 2 ^ 57) * V ≤ val t0 := by
    refine le_trans ?_ T0l
    have k0 : 0 ≤ 1 + 7 / 4 * dlo m - 1 / 2 ^ 62 := by sides hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left V'l k0)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by sides hm) Vp.le
  have Tu0 : val t0 ≤ (1 + 7 / 4 * dhi m + 1 / 2 ^ 57) * V := by
    refine T0u.trans ?_
    have k0 : 0 ≤ 1 + 7 / 4 * dhi m + 1 / 2 ^ 62 := by sides hm
    refine (mul_le_mul_of_nonneg_left V'u k0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by sides hm) Vp.le
  -- the root, scaled back
  have vhi' : v ≤ 2 ^ (513 : ℤ) := by
    refine (sqBig_le fx fy).trans (le_of_eq ?_)
    norm_num
  have V0 : (2 : ℝ) ^ (-201 : ℤ) ≤ V := by
    refine le_of_sq_le_sq ?_ Vp.le
    have e : V ^ 2 = (√(A ^ 2 + B ^ 2) + X) / 2 := Real.sq_sqrt (by positivity)
    rw [e, show ((2 : ℝ) ^ (-201 : ℤ)) ^ 2 = 2 ^ (-400 : ℤ) / 4 by
      rw [sq, ← zpow_add₀ (by norm_num), show (-201 : ℤ) + -201 = -400 + -2 by norm_num,
        zpow_add₀ (by norm_num)]; norm_num [div_eq_mul_inv]]
    have h := alo'.trans AH
    have := (F64.two_zpow_pos (-400)).le
    generalize (2 : ℝ) ^ (-400 : ℤ) = t at h this ⊢
    linarith only [h, this, X0]
  have t00 : 0 ≤ val t0 :=
    le_trans (mul_nonneg (by sides hm) Vp.le) Tl0
  have t0l : (1 / 2) * V ≤ val t0 :=
    le_trans (mul_le_mul_of_nonneg_right (by sides hm) Vp.le) Tl0
  have t0u : val t0 ≤ 2 * V :=
    Tu0.trans (mul_le_mul_of_nonneg_right (by sides hm) Vp.le)
  have dk : V * 2 ^ (-k) = v := by
    rw [Vv, mul_comm (2 ^ k) v, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel,
      zpow_zero, mul_one]
  have D0 : (0 : ℝ) ≤ 2 ^ (-k) := (F64.two_zpow_pos _).le
  have Tl : (1 + 7 / 4 * dlo m - 1 / 2 ^ 57) * v ≤ val t0 * 2 ^ (-k) := by
    rw [← dk, ← mul_assoc]; exact mul_le_mul_of_nonneg_right Tl0 D0
  have Tu : val t0 * 2 ^ (-k) ≤ (1 + 7 / 4 * dhi m + 1 / 2 ^ 57) * v := by
    rw [← dk, ← mul_assoc]; exact mul_le_mul_of_nonneg_right Tu0 D0
  have tk0 : 0 ≤ val t0 * 2 ^ (-k) := mul_nonneg t00 D0
  have vlo' : (2 : ℝ) ^ (-600 : ℤ) ≤ v := by
    rw [← dk]
    refine le_trans ?_ (mul_le_mul V0 (zpow_le_zpow_right₀ (by norm_num)
      (show (-350 : ℤ) ≤ -k by have := (abs_le.1 hk).2; omega)) (F64.two_zpow_pos _).le Vp.le)
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big600 : (2 : ℝ) ^ (513 : ℤ) ≤ 2 ^ (600 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ val t0 * 2 ^ (-k) := by
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ 1 + 7 / 4 * dlo m - 1 / 2 ^ 57 by sides hm) v0.le) Tl)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left vlo' (by norm_num))
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have tkb : val t0 * 2 ^ (-k) ≤ 2 ^ (900 : ℤ) := by
    refine Tu.trans ((mul_le_mul (show _ ≤ (2 : ℝ) by sides hm) (vhi'.trans big600) v0.le
      (by norm_num)).trans ?_)
    rw [← zpow_one_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ev : val t0 * val d = val t0 * 2 ^ (-k) := by rw [vd]
  have g : OnGrid (val t0 * val d) := by
    rw [ev]
    exact scale_grid (F64.onGrid_val fT0) (-k) (by rw [abs_of_nonneg tk0]; exact normal)
  obtain ⟨fm, em⟩ := F64.mulM_exact m fT0 fd (by
    rw [ev, abs_of_nonneg tk0]; exact tkb.trans big') g
  set t := abs64F (ExecFloat.Binary.mul t0 d m) with et
  obtain ⟨ft, vt⟩ := abs64F_spec fm
  rw [← et] at ft vt
  rw [em, ev, abs_of_nonneg tk0] at vt
  rw [← vt] at Tl Tu
  have yv : val ay / (2 * v) ≤ v := by
    have h := sqOth_le (val ax) (val ay)
    unfold sqOth at h
    rw [abs_of_nonneg y0, ← two_mul] at h
    exact h
  obtain ⟨fo, o0, os, oz⟩ := oth_dir hm fy ft y0 v0 (vhi'.trans big600) yv Tl Tu
  have eP : P = (t, abs64F (ExecFloat.Binary.div ay (dbl m t) m), ()) :=
    parts_ev m ax ay hi lo c d lc b a xc t0 t ehi elo ec ed elc eb ea exc et0 et
  rw [eP]
  refine ⟨ft, ?_, fo, o0, os, oz⟩
  have l := (mul_le_mul_of_nonneg_right
    (show 1 - 15 / 8 * ud ≤ 1 + 7 / 4 * dlo m - 1 / 2 ^ 57 by rw [udv]; sides hm) v0.le).trans Tl
  have u := Tu.trans (mul_le_mul_of_nonneg_right
    (show 1 + 7 / 4 * dhi m + 1 / 2 ^ 57 ≤ 1 + 15 / 8 * ud by rw [udv]; sides hm) v0.le)
  show |val t - v| ≤ _
  rw [abs_le]
  generalize ud = u0 at l u ⊢
  constructor <;> linarith only [l, u]

/-! ## The program -/

/-- Both parts at the origin, in each directed mode. -/
private theorem parts_zero {m : Mode} (hm : m.Dir) :
    partsAnyE.evalM m pool (.cons zero64 (.cons zero64 .nil)) = (zero64, zero64, ()) := by
  rcases hm with rfl | rfl | rfl <;> decide +kernel

private theorem run_fin {m : Mode} {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    {T o : Binary64}
    (h : partsAnyE.evalM m pool (.cons (abs64F y) (.cons (abs64F x) .nil)) = (T, o, ())) :
    csqrtAlt.runM m x y = if val x < 0 then (o, sg64 y T) else (T, sg64 y o) := by
  have c : (bothFin64E (v# 1) (v# 0)).evalM m pool (.cons y (.cons x .nil)) = true :=
    (bothFin64E_iff (v# 1) (v# 0) (.cons y (.cons x .nil))).2 ⟨hx, hy⟩
  have e : csqrtAlt.body.evalM m pool (.cons y (.cons x .nil)) =
      mainAny.evalM m pool (.cons y (.cons x .nil)) := ite_eq_left c
  have z0 := F64.zero64_spec
  have lt : decide (x < ExecFloat.Binary.ofNatBits 0) = decide (val x < 0) := by
    rw [zero_word]
    have := F64.lt_iff hx z0.1
    rw [z0.2] at this
    exact decide_eq_decide.2 this
  have m' : mainAny.evalM m pool (.cons y (.cons x .nil)) =
      ((if decide (x < ExecFloat.Binary.ofNatBits 0) then o else T),
        sg64 y (if decide (x < ExecFloat.Binary.ofNatBits 0) then T else o), ()) := by
    have s : ∀ (Γ : List Ty) (a b : Exp Γ .f64) (ρ : Env Γ),
        (sgE64 a b).evalM m pool ρ = sg64 (a.evalM m pool ρ) (b.evalM m pool ρ) := fun Γ a b ρ => by
      show (if (isNeg64E a).evalM m pool ρ = true then -(b.evalM m pool ρ : Binary64)
        else b.evalM m pool ρ) = _
      rw [show (isNeg64E a).evalM m pool ρ = neg64 (a.evalM m pool ρ) from
        isNeg64E_eq (v# 0) (.cons (a.evalM m pool ρ) .nil)]
      rfl
    unfold mainAny pairE
    generalize partsAnyE = R at h ⊢
    refine (show _ = ((if decide (x < ExecFloat.Binary.ofNatBits 0)
        then (R.evalM m pool (.cons (abs64F y) (.cons (abs64F x) .nil))).2.1
        else (R.evalM m pool (.cons (abs64F y) (.cons (abs64F x) .nil))).1),
      sg64 y (if decide (x < ExecFloat.Binary.ofNatBits 0)
        then (R.evalM m pool (.cons (abs64F y) (.cons (abs64F x) .nil))).1
        else (R.evalM m pool (.cons (abs64F y) (.cons (abs64F x) .nil))).2.1), ()) from ?_).trans
      (by rw [h])
    simp only [Exp.evalM, s]
    rfl
  unfold Fn2DI.runM
  dsimp only
  rw [e, m', lt]
  by_cases hn : val x < 0
  · rw [ite_eq_left hn, decide_eq_true hn]; rfl
  · rw [ite_eq_right hn, decide_eq_false hn]; rfl

private theorem specialE_evalM {m : Mode} {x y : Binary64} (hf : ¬ (Fin64 x ∧ Fin64 y)) :
    F64.PE2.specialE.evalM m pool (.cons y (.cons x .nil)) =
      F64.PE2.specialE.eval (.cons y (.cons x .nil)) := by
  have sb : ∀ a b : Binary64, ¬ Fin64 a ∨ ¬ Fin64 b →
      ExecFloat.Binary.sub a b m = a - b := fun a b h => by
    by_cases ha : Fin64 a
    · exact sub64_nf' m a b (h.resolve_left (not_not_intro ha))
    · exact sub64_nf m a b ha
  have fy : ¬ (isFin64E (Γ := [.f64, .f64]) (v# 0)).eval (.cons y (.cons x .nil)) = true →
      ¬ Fin64 y := fun h (c : Fin64 y) =>
    h ((isFin64E_iff (Γ := [.f64, .f64]) (.cons y (.cons x .nil)) (v# 0)).2 c)
  unfold F64.PE2.specialE
  refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => ?_) fun _ =>
    ite_congr rfl (fun _ => ?_) fun _ => ?_
  · refine congrArg (fun a => (x, a, ())) (ite_congr rfl (fun _ => rfl) fun h => ?_)
    exact sb y y (.inl (fy h))
  · refine congrArg₂ (fun a b => (a, b, ())) (ite_congr rfl (fun _ => rfl) fun h => ?_) rfl
    exact sb y y (.inl (fy h))
  · have h : ExecFloat.Binary.sub x y m = x - y := sb x y (not_and_or.1 hf)
    exact congrArg₂ (fun a b => (a, b, ())) h h

private theorem run_special {m : Mode} {x y : Binary64} (hf : ¬ (Fin64 x ∧ Fin64 y)) :
    csqrtAlt.runM m x y = ((F64.PE2.specialE.eval (.cons y (.cons x .nil))).1,
      (F64.PE2.specialE.eval (.cons y (.cons x .nil))).2.1) := by
  have c : (bothFin64E (v# 1) (v# 0)).evalM m pool (.cons y (.cons x .nil)) ≠ true :=
    fun h => hf ((bothFin64E_iff (v# 1) (v# 0) (.cons y (.cons x .nil))).1 h)
  have e : csqrtAlt.body.evalM m pool (.cons y (.cons x .nil)) =
      F64.PE2.specialE.evalM m pool (.cons y (.cons x .nil)) := ite_eq_right c
  unfold Fn2DI.runM
  dsimp only
  rw [e, specialE_evalM hf]

/-- The two parts of the root of a finite argument, in magnitude. -/
private theorem parts_ok {m : Mode} (hm : m.Dir) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    ∃ T o, partsAnyE.evalM m pool (.cons (abs64F y) (.cons (abs64F x) .nil)) = (T, o, ()) ∧
      F64.Close64 T (sqBig (val x) (val y)) 2 ∧ Fin64 T ∧
      F64.Close64 o (sqOth (val x) (val y)) 2 ∧ Fin64 o ∧
      (val x = 0 → val y = 0 → T = zero64) ∧ (val y = 0 → o = zero64) := by
  obtain ⟨x1, x2⟩ := abs64F_spec hx
  obtain ⟨y1, y2⟩ := abs64F_spec hy
  have z0 := F64.zero64_spec
  have udv : ud = 1 / 4503599627370496 := ud_eq
  by_cases h0 : val x = 0 ∧ val y = 0
  · have ax : abs64F x = zero64 := (abs64F_pz x).zero x1 (by rw [x2, h0.1, abs_zero])
    have ay : abs64F y = zero64 := (abs64F_pz y).zero y1 (by rw [y2, h0.2, abs_zero])
    have b0 : sqBig (val x) (val y) = 0 := by rw [h0.1, h0.2]; unfold sqBig Hypot.norm; simp
    have o0 : sqOth (val x) (val y) = 0 := by unfold sqOth; rw [h0.2, abs_zero, zero_div]
    have zc : F64.Close64 zero64 0 2 := close64_of_rel (k := 0) (j := 0) z0.1 le_rfl le_rfl
      (by rw [z0.2]; simp) (by norm_num)
    refine ⟨zero64, zero64, by rw [ax, ay]; exact parts_zero hm, b0 ▸ zc, z0.1, o0 ▸ zc, z0.1,
      fun _ _ => rfl, fun _ => rfl⟩
  have nz : ¬ (val (abs64F x) = 0 ∧ val (abs64F y) = 0) := by
    rw [x2, y2, abs_eq_zero, abs_eq_zero]; exact h0
  obtain ⟨fT, eT, fo, o0, os, oz⟩ := parts_dir hm x1 y1 (by rw [x2]; exact abs_nonneg _)
    (by rw [y2]; exact abs_nonneg _) nz
  set P := partsAnyE.evalM m pool (.cons (abs64F y) (.cons (abs64F x) .nil)) with hP
  have e1 : sqBig (val (abs64F x)) (val (abs64F y)) = sqBig (val x) (val y) := by
    rw [x2, y2, sqBig_absl, sqBig_abs]
  have e2 : val (abs64F y) / (2 * sqBig (val (abs64F x)) (val (abs64F y))) =
      sqOth (val x) (val y) := by
    rw [e1, y2]; unfold sqOth; rw [two_mul]
  rw [e1] at eT
  rw [e2] at os
  have B0 := sqBig_nonneg (val x) (val y)
  have O0 := sqOth_nonneg (val x) (val y)
  have k0 : (0 : ℝ) ≤ 15 / 8 * ud := by rw [udv]; norm_num
  have kp : (15 / 8 * ud) * 2 ^ 53 + 0 ≤ 2 ^ (2 : ℤ) := by rw [udv]; norm_num
  refine ⟨P.1, P.2.1, rfl, ?_, fT, ?_, fo, fun a b => absurd ⟨a, b⟩ h0, fun b => ?_⟩
  · exact close64_of_rel (k := 15 / 8 * ud) (j := 0) fT k0 le_rfl
      (by rw [abs_of_nonneg B0, zero_mul, add_zero]; exact eT) kp
  · rcases os with h | h
    · exact close64_of_rel (k := 15 / 8 * ud) (j := 0) fo k0 le_rfl
        (by rw [abs_of_nonneg O0, zero_mul, add_zero]; exact h) kp
    · exact close64_of_rel (k := 0) (j := 4) fo le_rfl (by norm_num)
        (by rw [zero_mul, zero_add]; exact h) (by norm_num)
  · exact oz (by rw [y2, b, abs_zero])

private theorem csqrt_fin {m : Mode} (hm : m.Dir) {x y : Binary64} (hx : Fin64 x)
    (hy : Fin64 y) :
    CClose64 (csqrtAlt.runM m x y) (sideIm (csqrtC (c64 (x, y))) (val y) (neg64 y)) 2 := by
  obtain ⟨T, o, e, h1, f1, h2, f2, -, -⟩ := parts_ok hm hx hy
  obtain ⟨n1, n2⟩ := neg64_val hy
  obtain ⟨s1, s2⟩ := sideIm_eq (w := csqrtC (c64 (x, y))) (fun h => csqrtC_im_nonneg h.le)
    csqrtC_im_nonpos n1 n2
  rw [run_fin hx hy e]
  unfold CClose64
  rw [s1, s2]
  unfold c64
  rw [csqrtC_re, csqrtC_abs_im]
  unfold sqRe sqIm
  by_cases hn : val x < 0
  · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn]
    exact ⟨h2, close64_sg f1 h1⟩
  · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
    exact ⟨h1, close64_sg f2 h2⟩

private theorem csqrt_zero {m : Mode} (hm : m.Dir) {x y : Binary64} (hx : Fin64 x)
    (hy : Fin64 y) (h0 : val y = 0) :
    (0 ≤ val x → (csqrtAlt.runM m x y).2 = y) ∧
      (val x ≤ 0 → (csqrtAlt.runM m x y).1 = zero64) := by
  obtain ⟨T, o, e, -, -, -, -, z1, z2⟩ := parts_ok hm hx hy
  rw [run_fin hx hy e, z2 h0]
  constructor
  · intro h1
    rw [ite_eq_right (not_lt.2 h1)]; exact sg64_zero hy h0
  · intro h1
    by_cases hn : val x < 0
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn]; exact z1 (le_antisymm h1 (not_lt.1 hn)) h0

/-- **`csqrt_pe2` in a directed mode.** Each part within 4 ulps at every finite argument, and the
special values of Annex G. -/
theorem csqrtAlt_sound {m : Mode} (hm : m.Dir) : CsqrtSpec64 (csqrtAlt.runM m) 2 :=
  ⟨fun _ _ hx hy => csqrt_fin hm hx hy,
    F64.PE2.ends_of _ (fun _ _ hx hy h0 => csqrt_zero hm hx hy h0) fun x y hf =>
      (run_special hf).trans (F64.PE2.special_val x y)⟩

end Mathri.Complex.Sqrt
