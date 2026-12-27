/-
The errors of the root of `csqrt_pe2` in a directed mode: a rounding errs to one side only, so the
factors of a chain of roundings have a sign. The sum of the squares is within one rounding
(`sum_dir`), and the larger part of the root within `1.75·2^-52` to the side of the mode (`root_dir`).
-/
module

public import Mathri.Complex.Sqrt.F64.AnyMode.Fn
public import Mathri.Complex.AnyModeArith
public import Mathri.F64.Mode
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

/-! ## Roundings with their side -/

/-- The least and the largest relative error of a rounding of a positive number in `m`. -/
noncomputable def dlo (m : Mode) : ℝ := if m = .up then 0 else -ud
noncomputable def dhi (m : Mode) : ℝ := if m = .up then ud else 0

theorem d_cases {m : Mode} (hm : m.Dir) :
    (dlo m = -(1 / 4503599627370496) ∧ dhi m = 0) ∨
      (dlo m = 0 ∧ dhi m = 1 / 4503599627370496) := by
  unfold dlo dhi
  rw [ud_eq]
  rcases hm with rfl | rfl | rfl
  · left; simp
  · right; simp
  · left; simp

private theorem side (m : Mode) (hm : m.Dir) {z : ℝ} (hz : 0 ≤ z) :
    (m = .up → z ≤ Model.roundAt F64.fmt z m) ∧ (m ≠ .up → Model.roundAt F64.fmt z m ≤ z) := by
  have down : Model.roundAt F64.fmt z .down ≤ z := by
    rw [Model.roundAt_eq_round]; exact round_floor_le _
  rcases hm with rfl | rfl | rfl
  · exact ⟨fun h => (by simp at h), fun _ => down⟩
  · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [Model.roundAt_eq_round]; exact le_round_ceil _
  · refine ⟨fun h => (by simp at h), fun _ => ?_⟩
    have hs : 0 ≤ scaledMantissa binaryRadix (Model.fexpOf F64.fmt) z := by
      unfold scaledMantissa
      exact mul_nonneg hz (bpow.nonneg _ _)
    have e : Model.roundAt F64.fmt z .towardZero = Model.roundAt F64.fmt z .down := by
      rw [Model.roundAt_eq_round, Model.roundAt_eq_round]
      refine le_antisymm (round_le_round_of_le ?_) (round_le_round_of_le ?_) <;>
        simp only [roundingFunction, truncRound, floorRound, not_lt.2 hs, ite_false, le_refl]
    rw [e]; exact down

/-- A rounding of a number of the normal range errs to the side of the mode. -/
theorem round_dir {m : Mode} (hm : m.Dir) {z : ℝ} (hz : (2 : ℝ) ^ (-1022 : ℤ) ≤ z) :
    (1 + dlo m) * z ≤ Model.roundAt F64.fmt z m ∧
      Model.roundAt F64.fmt z m ≤ (1 + dhi m) * z := by
  have z0 : 0 ≤ z := le_trans (by positivity) hz
  have e := F64.roundAtM_relErr m (z := z) (by rwa [abs_of_nonneg z0])
  have hu : 2 * F64.u = ud := by unfold F64.u ud; norm_num
  rw [abs_of_nonneg z0, hu, abs_le] at e
  obtain ⟨s1, s2⟩ := side m hm z0
  unfold dlo dhi
  by_cases h : m = .up
  · rw [ite_eq_left h, ite_eq_left h, add_zero, one_mul, add_mul, one_mul]
    exact ⟨s1 h, by linarith only [e.2]⟩
  · rw [ite_eq_right h, ite_eq_right h, add_zero, one_mul, add_mul, one_mul, neg_mul]
    exact ⟨by linarith only [e.1], s2 h⟩

private theorem eta_le : 2 * F64.η = 2 ^ (-1074 : ℤ) := by
  unfold F64.η
  rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring

/-- `|r - z| ≤ 2^-52·|z|` and the least subnormal: every operation in any mode. -/
def Near (r z : ℝ) : Prop := |r - z| ≤ ud * |z| + 2 ^ (-1074 : ℤ)

private theorem near_of {r z : ℝ} (h : |r - z| ≤ 2 * F64.u * |z| + 2 * F64.η) : Near r z := by
  have hu : 2 * F64.u = ud := by unfold F64.u ud; norm_num
  rwa [hu, eta_le] at h

private theorem big_fin : (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
  zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem add_near (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a + val b| ≤ 2 ^ (900 : ℤ)) : Fin64 (ExecFloat.Binary.add a b m) ∧
      Near (val (ExecFloat.Binary.add a b m)) (val a + val b) := by
  obtain ⟨f, e⟩ := F64.addM_err m ha hb (h.trans big_fin)
  exact ⟨f, near_of e⟩

theorem sub_near (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a - val b| ≤ 2 ^ (900 : ℤ)) : Fin64 (ExecFloat.Binary.sub a b m) ∧
      Near (val (ExecFloat.Binary.sub a b m)) (val a - val b) := by
  obtain ⟨f, e⟩ := F64.subM_err m ha hb (h.trans big_fin)
  exact ⟨f, near_of e⟩

theorem mul_near (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a * val b| ≤ 2 ^ (900 : ℤ)) : Fin64 (ExecFloat.Binary.mul a b m) ∧
      Near (val (ExecFloat.Binary.mul a b m)) (val a * val b) := by
  obtain ⟨f, e⟩ := F64.mulM_err m ha hb (h.trans big_fin)
  exact ⟨f, near_of e⟩

/-- A result is small where its operand is. -/
theorem Near.le {r z B : ℝ} (h : Near r z) (hz : |z| ≤ B) (hB : (2 : ℝ) ^ (-1000 : ℤ) ≤ B) :
    |r| ≤ 2 * B := by
  have h1 := abs_sub_abs_le_abs_sub r z
  have B0 : 0 ≤ B := (abs_nonneg _).trans hz
  have h2 : ud * |z| ≤ 1 / 2 * B := by
    refine mul_le_mul ?_ hz (abs_nonneg _) (by norm_num)
    rw [ud_eq]; norm_num
  have h3 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (by norm_num))
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold Near at h
  generalize (2 : ℝ) ^ (-1074 : ℤ) = t at h h3
  generalize ud * |z| = w at h h2
  linarith only [h, h1, h2, h3, hz]

/-- The error of an operation in terms of bounds. -/
theorem Near.err {r z B e : ℝ} (h : Near r z) (hz : |z| ≤ B)
    (he : ud * B + 2 ^ (-1074 : ℤ) ≤ e) : |r - z| ≤ e := by
  refine h.trans (le_trans (add_le_add ?_ le_rfl) he)
  exact mul_le_mul_of_nonneg_left hz (by rw [ud_eq]; norm_num)

/-! ## The sum of the squares -/

/-- A square of a high half: exact. -/
private theorem hi_sq (m : Mode) {a : Binary64} (ha : Fin64 a)
    (lo : (2 : ℝ) ^ (-460 : ℤ) ≤ val a) (hi : val a ≤ 2 ^ (430 : ℤ)) :
    let h := hi26 a
    let p := ExecFloat.Binary.mul h h m
    Fin64 h ∧ Fin64 p ∧ val p = val h * val h ∧ 0 ≤ val h ∧ val h ≤ val a ∧
      val a - val h ≤ val a / 2 ^ 25 ∧ OnGrid (val a - val h) := by
  intro h p
  obtain ⟨f, h0, h1, h2, g, gs⟩ := F64.hi26_split ha lo
    (hi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have a0 : 0 ≤ val a := le_trans (by positivity) lo
  have b : |val h * val h| ≤ 2 ^ (900 : ℤ) := by
    rw [abs_of_nonneg (mul_self_nonneg _)]
    refine (mul_le_mul (h1.trans hi) (h1.trans hi) h0 (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨pf, pv⟩ := F64.mulM_exact m f f (b.trans big_fin) gs
  exact ⟨f, pf, pv, h0, h1, h2, g⟩

/-- The halves of `b`: exact, `b = 0` included. -/
private theorem hi_sq0 (m : Mode) {b : Binary64} (hb : Fin64 b)
    (r : b = zero64 ∨ (2 : ℝ) ^ (-460 : ℤ) ≤ val b) (hi : val b ≤ 2 ^ (430 : ℤ)) :
    let h := hi26 b
    let p := ExecFloat.Binary.mul h h m
    Fin64 h ∧ Fin64 p ∧ val p = val h * val h ∧ 0 ≤ val h ∧ val h ≤ val b ∧
      val b - val h ≤ val b / 2 ^ 25 ∧ OnGrid (val b - val h) := by
  rcases r with rfl | r
  · intro h p
    have z := F64.zero64_spec
    have e : h = zero64 := by
      show hi26 zero64 = zero64
      unfold hi26
      decide +kernel
    obtain ⟨pf, pv⟩ := F64.mulM_exact m z.1 z.1 (by rw [z.2, mul_zero, abs_zero]; positivity)
      (by rw [z.2, mul_zero]; exact F64.onGrid_zero)
    have : p = ExecFloat.Binary.mul zero64 zero64 m := by show _ = _; simp only [p, e]
    rw [this, e, z.2]
    refine ⟨z.1, pf, by rw [pv, z.2], le_rfl, le_rfl, by norm_num, ?_⟩
    rw [sub_zero]; exact F64.onGrid_zero
  · exact hi_sq m hb r hi

/-- **The sum of the squares** in a directed mode: one rounding from exact, to the side of the
mode. -/
theorem sum_dir {m : Mode} (hm : m.Dir) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (lo : (2 : ℝ) ^ (-400 : ℤ) ≤ val a) (hi : val a ≤ 2 ^ (430 : ℤ))
    (rb : b = zero64 ∨ (2 : ℝ) ^ (-460 : ℤ) ≤ val b) (hba : val b ≤ val a) :
    let s := sumE.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons b (.cons a .nil))
    let S := val a ^ 2 + val b ^ 2
    Fin64 s ∧ (1 + dlo m) * ((1 - 1 / 2 ^ 67) * S) ≤ val s ∧
      val s ≤ (1 + dhi m) * ((1 + 1 / 2 ^ 67) * S) := by
  intro s S
  have a460 : (2 : ℝ) ^ (-460 : ℤ) ≤ val a :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans lo
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) lo
  have b0 : 0 ≤ val b := by
    rcases rb with rfl | r
    · rw [F64.zero64_spec.2]
    · exact le_trans (by positivity) r
  have bhi : val b ≤ 2 ^ (430 : ℤ) := hba.trans hi
  obtain ⟨fah, fp, vp, ah0, aha, alb, gal⟩ := hi_sq m ha a460 hi
  obtain ⟨fbh, fq, vq, bh0, bhb, blb, gbl⟩ := hi_sq0 m hb rb bhi
  have hhm : val (hi26 b) ≤ val (hi26 a) := by
    rcases rb with rfl | r
    · have e : hi26 zero64 = zero64 := by unfold hi26; decide +kernel
      rw [e, F64.zero64_spec.2]; exact ah0
    · exact F64.hi26_mono ha hb ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans r) hba
  -- names for the values
  set ah := val (hi26 a) with hah
  set bh := val (hi26 b) with hbh
  set va := val a with hva
  set vb := val b with hvb
  set M := va ^ 2 with hM
  have M0 : (2 : ℝ) ^ (-800 : ℤ) ≤ M := by
    have := mul_le_mul lo lo (by positivity) a0.le
    rw [← zpow_add₀ (by norm_num)] at this
    rw [hM, sq]; exact le_trans (by norm_num) this
  have Mb : M ≤ 2 ^ (860 : ℤ) := by
    have := mul_le_mul hi hi a0.le (by positivity)
    rw [← zpow_add₀ (by norm_num)] at this
    rw [hM, sq]; exact this.trans (by norm_num)
  have ahlo : va * (1 - 1 / 2 ^ 25) ≤ ah := by
    have := alb
    rw [mul_sub, mul_one, mul_one_div]; linarith only [this]
  have vbhv : vb ^ 2 ≤ M := by
    rw [hM]; exact pow_le_pow_left₀ b0 hba 2
  have sqle : ∀ x : ℝ, 0 ≤ x → x ≤ va → x * x ≤ M := fun x h0 h => by
    rw [hM, sq]; exact mul_le_mul h h h0 a0.le
  have pM := sqle ah ah0 aha
  have qp : bh * bh ≤ ah * ah := mul_le_mul hhm hhm bh0 ah0
  have plo : M / 2 ≤ ah * ah := by
    have c : (0 : ℝ) ≤ 1 - 1 / 2 ^ 25 := by norm_num
    have := mul_le_mul ahlo ahlo (mul_nonneg a0.le c) ah0
    refine le_trans ?_ this
    rw [hM]
    have e : va * (1 - 1 / 2 ^ 25) * (va * (1 - 1 / 2 ^ 25)) = va ^ 2 * (1 - 1 / 2 ^ 25) ^ 2 := by
      ring
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
  have tiny : (2 : ℝ) ^ (-1000 : ℤ) ≤ M := (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans M0
  have M00 : 0 ≤ M := le_trans (by positivity) M0
  have fit : ∀ x : ℝ, |x| ≤ 8 * M → |x| ≤ 2 ^ (900 : ℤ) := fun x h => by
    refine h.trans ((mul_le_mul_of_nonneg_left Mb (by norm_num)).trans ?_)
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have eta : (2 : ℝ) ^ (-1074 : ℤ) ≤ M / 2 ^ 200 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ M0
    rw [← zpow_natCast (2 : ℝ) 200, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have udv : ud = 1 / 4503599627370496 := ud_eq
  -- p, q, s1
  set p := ExecFloat.Binary.mul (hi26 a) (hi26 a) m with hp
  set q := ExecFloat.Binary.mul (hi26 b) (hi26 b) m with hq
  have q0 : 0 ≤ val q := by rw [vq]; positivity
  have qle : val q ≤ val p := by rw [vp, vq]; exact qp
  have pq : |val p + val q| ≤ 2 * M := by
    rw [abs_of_nonneg (by rw [vp, vq]; positivity), vp, vq]; linarith only [pM, qp]
  obtain ⟨fs1, es1⟩ := F64.addM_spec m fp fq ((fit _ (pq.trans (by linarith only [M00]))).trans
    big_fin)
  set s1 := ExecFloat.Binary.add p q m with hs1
  have gp : OnGrid (val p) := F64.onGrid_val fp
  have s1lo : val p ≤ val s1 := by
    rw [es1]; exact (F64.roundAtM_between m gp (F64.onGrid_two_mul gp) (by linarith only [q0])
      (by linarith only [qle])).1
  have s1hi : val s1 ≤ 2 * val p := by
    rw [es1]; exact (F64.roundAtM_between m gp (F64.onGrid_two_mul gp) (by linarith only [q0])
      (by linarith only [qle])).2
  have es1' : Near (val s1) (val p + val q) := by
    rw [es1]; exact near_of (F64.roundAtM_err m _)
  have s1e : |val s1 - (val p + val q)| ≤ ud * (2 * M) + 2 ^ (-1074 : ℤ) :=
    es1'.err pq le_rfl
  have p0 : 0 ≤ val p := by rw [vp]; positivity
  -- s1 - p is exact
  have gz : OnGrid (val s1 - val p) := by
    have := F64.sterbenz (F64.onGrid_val fs1) gp s1hi (by linarith only [s1lo, p0])
    rw [← this]; exact F64.onGrid_roundAtM _ _
  have s1M : val s1 ≤ 2 * M := by
    have : val p ≤ M := by rw [vp]; exact pM
    linarith only [s1hi, this]
  obtain ⟨fz, ez⟩ := F64.subM_exact m fs1 fp ((fit _ (by
    rw [abs_of_nonneg (by linarith only [s1lo])]; linarith only [s1M, p0, M00])).trans big_fin) gz
  set z := ExecFloat.Binary.sub s1 p m with hz
  have e0 : |val q - val z| ≤ ud * (2 * M) + 2 ^ (-1074 : ℤ) := by
    rw [ez, show val q - (val s1 - val p) = -(val s1 - (val p + val q)) by ring, abs_neg]
    exact s1e
  have small : ud * (2 * M) + 2 ^ (-1074 : ℤ) ≤ M / 2 ^ 50 := by
    rw [udv]; linarith only [eta, M00]
  have e0' := e0.trans small
  obtain ⟨fe, ee⟩ := sub_near m fq fz (fit _ (e0'.trans (by linarith only [M00])))
  set e := ExecFloat.Binary.sub q z m with he
  have eerr : |val e - (val q - val z)| ≤ M / 2 ^ 100 := by
    refine ee.err e0' ?_
    rw [udv]; linarith only [eta, M00]
  -- the tails
  have tail : ∀ (x hx : Binary64), Fin64 x → Fin64 hx → 0 ≤ val hx → val hx ≤ val x →
      val x ≤ va → val x - val hx ≤ val x / 2 ^ 25 → OnGrid (val x - val hx) →
      let u := ExecFloat.Binary.mul (ExecFloat.Binary.sub x hx m) (ExecFloat.Binary.add x hx m) m
      let τ := (val x - val hx) * (val x + val hx)
      Fin64 u ∧ 0 ≤ τ ∧ τ ≤ M / 2 ^ 23 ∧ |val u - τ| ≤ M / 2 ^ 70 := by
    intro x xh fx fxh h0 hle xa hlo hg u τ
    have x0 : 0 ≤ val x := h0.trans hle
    have d0 : 0 ≤ val x - val xh := sub_nonneg.2 hle
    have s0 : 0 ≤ val x + val xh := add_nonneg x0 h0
    have dle : val x - val xh ≤ va / 2 ^ 25 := hlo.trans (div_le_div_of_nonneg_right xa (by positivity))
    have sle : val x + val xh ≤ 2 * va := by linarith only [hle, xa]
    have τ0 : 0 ≤ τ := mul_nonneg d0 s0
    have τle : τ ≤ M / 2 ^ 24 := by
      refine (mul_le_mul dle sle s0 (by positivity)).trans (le_of_eq ?_)
      rw [hM]; ring
    have vale : va ≤ 2 ^ (430 : ℤ) := hi
    have big : ∀ y : ℝ, |y| ≤ 4 * va → |y| ≤ 2 ^ (900 : ℤ) := fun y h => by
      refine h.trans ((mul_le_mul_of_nonneg_left vale (by norm_num)).trans ?_)
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have va4 : va / 2 ^ 25 ≤ va := div_le_self a0.le (by norm_num)
    obtain ⟨fd, ed⟩ := F64.subM_exact m fx fxh ((big _ (by
      rw [abs_of_nonneg d0]; linarith only [dle, va4, a0.le])).trans big_fin) hg
    obtain ⟨fsu, esu⟩ := add_near m fx fxh (big _ (by
      rw [abs_of_nonneg s0]; linarith only [sle, a0.le]))
    set d := ExecFloat.Binary.sub x xh m with hd
    set w := ExecFloat.Binary.add x xh m with hw
    have vaeta : (2 : ℝ) ^ (-1074 : ℤ) ≤ va / 2 ^ 200 := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ lo
      rw [← zpow_natCast (2 : ℝ) 200, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have werr : |val w - (val x + val xh)| ≤ va / 2 ^ 50 := by
      refine esu.err ((abs_of_nonneg s0).le.trans sle) ?_
      have := vaeta
      generalize (2 : ℝ) ^ (-1074 : ℤ) = t at this ⊢
      rw [udv]; linarith only [this, a0.le]
    have wle : |val w| ≤ 3 * va := by
      have := abs_sub_abs_le_abs_sub (val w) (val x + val xh)
      rw [abs_of_nonneg s0] at this
      have h50 : va / 2 ^ 50 ≤ va := div_le_self a0.le (by norm_num)
      linarith only [this, werr, sle, h50]
    have prod : |val d * (val x + val xh) - τ| = 0 := by rw [ed, sub_self, abs_zero]
    have dw : |val d * val w - τ| ≤ M / 2 ^ 75 := by
      rw [ed, show (val x - val xh) * val w - τ = (val x - val xh) * (val w - (val x + val xh)) by
        simp only [τ]; ring, abs_mul, abs_of_nonneg d0]
      refine (mul_le_mul dle werr (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [hM]; ring
    have dwle : |val d * val w| ≤ M / 2 ^ 23 := by
      have := abs_sub_abs_le_abs_sub (val d * val w) τ
      rw [abs_of_nonneg τ0] at this
      linarith only [this, dw, τle, M00]
    obtain ⟨fu, eu⟩ := mul_near m fd fsu (fit _ (dwle.trans (by linarith only [M00])))
    refine ⟨fu, τ0, τle.trans (by linarith only [M00]), ?_⟩
    have uerr : |val u - val d * val w| ≤ M / 2 ^ 72 := by
      refine eu.err dwle ?_
      rw [udv]; linarith only [eta, M00]
    have := abs_sub_le (val u) (val d * val w) τ
    linarith only [this, uerr, dw, M00]
  obtain ⟨fua, ta0, tale, taer⟩ := tail a (hi26 a) ha fah ah0 aha le_rfl alb gal
  obtain ⟨fub, tb0, tble, tber⟩ := tail b (hi26 b) hb fbh bh0 bhb hba blb gbl
  set ua := ExecFloat.Binary.mul (ExecFloat.Binary.sub a (hi26 a) m)
    (ExecFloat.Binary.add a (hi26 a) m) m with hua
  set ub := ExecFloat.Binary.mul (ExecFloat.Binary.sub b (hi26 b) m)
    (ExecFloat.Binary.add b (hi26 b) m) m with hub
  set τa := (va - ah) * (va + ah) with hτa
  set τb := (vb - bh) * (vb + bh) with hτb
  have small23 : M / 2 ^ 23 + M / 2 ^ 70 ≤ M / 2 ^ 22 := by linarith only [M00]
  have uale : |val ua| ≤ M / 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub (val ua) τa
    rw [abs_of_nonneg ta0] at this
    linarith only [this, taer, tale, small23]
  have uble : |val ub| ≤ M / 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub (val ub) τb
    rw [abs_of_nonneg tb0] at this
    linarith only [this, tber, tble, small23]
  have uab : |val ua + val ub| ≤ M / 2 ^ 21 := by
    have := abs_add_le (val ua) (val ub)
    linarith only [this, uale, uble]
  obtain ⟨fu, eu⟩ := add_near m fua fub (fit _ (uab.trans (by linarith only [M00])))
  set u := ExecFloat.Binary.add ua ub m with hu
  have uerr : |val u - (val ua + val ub)| ≤ M / 2 ^ 70 := by
    refine eu.err uab ?_
    rw [udv]; linarith only [eta, M00]
  have ule : |val u| ≤ M / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub (val u) (val ua + val ub)
    linarith only [this, uerr, uab, M00]
  have ele : |val e| ≤ M / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub (val e) (val q - val z)
    linarith only [this, eerr, e0', M00]
  have eu_le : |val e + val u| ≤ M / 2 ^ 19 := by
    have := abs_add_le (val e) (val u)
    linarith only [this, ele, ule, M00]
  obtain ⟨fm, em⟩ := add_near m fe fu (fit _ (eu_le.trans (by linarith only [M00])))
  set mm := ExecFloat.Binary.add e u m with hmm
  have merr : |val mm - (val e + val u)| ≤ M / 2 ^ 70 := by
    refine em.err eu_le ?_
    rw [udv]; linarith only [eta, M00]
  -- what is summed is `S`
  have hS : val s1 + (val q - val z) + τa + τb = S := by
    have e1 : val s1 + (val q - val z) = ah * ah + bh * bh := by rw [ez, vp, vq]; ring
    rw [e1]; simp only [S, hτa, hτb]; ring
  have total : |val s1 + val mm - S| ≤ M / 2 ^ 67 := by
    have h1 := abs_add_le (val mm - (val e + val u)) (val e - (val q - val z))
    have h2 := abs_add_le (val u - (val ua + val ub)) ((val ua - τa) + (val ub - τb))
    have h3 := abs_add_le (val ua - τa) (val ub - τb)
    have h4 := abs_add_le
      ((val mm - (val e + val u)) + (val e - (val q - val z)))
      ((val u - (val ua + val ub)) + ((val ua - τa) + (val ub - τb)))
    rw [show val s1 + val mm - S = ((val mm - (val e + val u)) + (val e - (val q - val z))) +
      ((val u - (val ua + val ub)) + ((val ua - τa) + (val ub - τb))) by rw [← hS]; ring]
    linarith only [h1, h2, h3, h4, merr, eerr, uerr, taer, tber, M00]
  have MS : M ≤ S := le_add_of_nonneg_right (sq_nonneg _)
  have SM : S ≤ 2 * M := by simp only [S]; linarith only [vbhv, hM]
  have sm : M / 2 ^ 67 ≤ 1 / 2 ^ 67 * S := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right MS (by positivity)
  have t := abs_le.1 (total.trans sm)
  have lo' : (1 - 1 / 2 ^ 67) * S ≤ val s1 + val mm := by
    rw [sub_mul, one_mul]; linarith only [t.1]
  have hi' : val s1 + val mm ≤ (1 + 1 / 2 ^ 67) * S := by
    rw [add_mul, one_mul]; linarith only [t.2]
  have Sb : (1 + 1 / 2 ^ 67) * S ≤ 4 * M := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) + 1 / 2 ^ 67 ≤ 2 by norm_num)
      (M00.trans MS)
    linarith only [this, SM]
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ val s1 + val mm := by
    refine le_trans ?_ lo'
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 67 by norm_num)
      (M00.trans MS)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * M := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left M0 (by norm_num))
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, MS]
  have pos : 0 ≤ val s1 + val mm := le_trans (by positivity) normal
  obtain ⟨ff, ef⟩ := F64.addM_spec m fs1 fm ((fit _ (by
    rw [abs_of_nonneg pos]; linarith only [hi', Sb, M00])).trans big_fin)
  have es : s = ExecFloat.Binary.add s1 mm m := rfl
  have r := round_dir hm normal
  rw [es]
  refine ⟨ff, ?_, ?_⟩
  · rw [ef]
    refine le_trans (mul_le_mul_of_nonneg_left lo' ?_) r.1
    rcases d_cases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  · rw [ef]
    refine r.2.trans (mul_le_mul_of_nonneg_left hi' ?_)
    rcases d_cases hm with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num

end Mathri.Complex.Sqrt
