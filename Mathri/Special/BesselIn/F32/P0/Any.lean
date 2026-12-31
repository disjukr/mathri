/-
`mathri_i0ef_p0_any`, `mathri_i1ef_p0_any` and `mathri_i2f_p0_any` (`anyFn`): `e^(-|x|)·I₀(x)`,
`e^(-|x|)·I₁(x)` and `I₂(x)` within an ulp in every rounding mode, with no axiom, which `mathri_i0ef_p0`,
`mathri_i1ef_p0` and `mathri_i2f_p0` run outside round-to-nearest: the kernel of the `p0` programs in
binary64 in the caller's mode, then rounded to nearest on its words. `I₂` is `+∞` where the binary64
reaches the largest finite binary32.
-/
module

public import Mathri.Special.BesselIn.Promise
public import Mathri.Special.BesselIn.F32.P0.Inst
public import Mathri.Special.BesselIn.F32.Spec
public import Mathri.Special.F32.AnyRnd
public import Mathri.Special.BesselI.F32.Top
public import Mathri.Registry.Base
public import Mathri.F64.Mode
import Mathri.Exp2.F64.AnyMode.Data
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F64.Exact
import Mathri.F64.Ops

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BesselIn.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselI Mathri.Special.BesselI.F32
open Mathri.Special.BesselIn Mathri.Special.BesselIn.F32
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-! ## The program -/

/-- The program for `n`. -/
def anyIR (fm : Bool) (n : ℕ) : Exp [.f32] .f32 :=
  .note (.rem "The kernel in binary64 in the current mode, rounded to nearest on its words.") <|
  .let_ "ux" (.bits (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .ite (.expect (.ult (v# 0) (.word (cut n))) true)
    (if n = 0 then .let_ "a" (.ext (.ofBits (v# 0))) (F32.rndWIR (kerIR fm 0))
     else .ite (.eq (v# 0) (.word 0#32)) (if n = 1 then v# 2 else .f32 0)
      (.let_ "a" (.ext (.ofBits (v# 0))) <|
        if n = 1 then F32.rndWIR (.mul64 (.ext (v# 3)) (kerIR fm 1))
        else .let_ "y" (.let_ "v" (kerIR fm 2) (.mul64 (v# 0) (.let_ "ae" (v# 1) (Mathri.Exp.expEIR T512)))) topIR))
    (.ofBits (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.word 0x7fc00000#32)
      (if n = 2 then .word 0x7f800000#32 else if n = 1 then .isub (v# 1) (v# 0) else .word 0#32)))

/-! ## The model in a mode -/

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (fm : Bool) (n : ℕ) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (cut n).toNat then
    let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
    if n = 0 then F32.rndWF (kerM m fm 0 a ax)
    else if ax = 0#32 then (if n = 1 then x else ExecFloat.Binary.ofNatBits 0)
    else if n = 1 then F32.rndWF (mul64M m (extM m x) (kerM m fm 1 a ax))
    else topF (mul64M m (kerM m fm 2 a ax) (Mathri.Exp.expE T512 m a))
  else ExecFloat.Binary.ofNatBits (coldI n ux ax).toNat

theorem anyIR_runM (m : Mode) (name : String) (fm : Bool) (n : ℕ) :
    (Fn1.mk name (anyIR fm n)).runM m = anyF m fm n := by
  funext x
  unfold anyIR Fn1.runM anyF coldI
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = ux
  by_cases h : (ux &&& 0x7fffffff#32).toNat < (cut n).toNat
  · simp only [ite_eq_left h]
    by_cases h0 : n = 0
    · subst h0
      simp only [ite_true, Exp.evalM, Env.get, F32.rndWIR_evalM, kerIR_evalM]
      rfl
    simp only [ite_eq_right h0, Exp.evalM, Env.get, decide_eq_true_eq]
    by_cases hz : ux &&& 0x7fffffff#32 = 0#32
    · simp only [ite_eq_left hz]
      split_ifs <;> simp only [Exp.evalM, Env.get]
    simp only [ite_eq_right hz]
    by_cases h1 : n = 1
    · simp only [ite_eq_left h1, F32.rndWIR_evalM, Exp.evalM, Env.get, kerIR_evalM]
      rfl
    simp only [ite_eq_right h1, Exp.evalM, Env.get, kerIR_evalM, Mathri.Exp.expEIR_evalM, topIR_evalM]
    rfl
  · simp only [ite_eq_right h]
    split_ifs <;> simp only [Exp.evalM, Env.get]

/-! ## The error -/

private theorem tiny_le {c : ℝ} (hc : 1 / 2 ^ 700 ≤ c) : 2 * η ≤ 1 / 2 ^ 60 * c := by
  have h : 2 * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 700) := by norm_num [η]
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

/-- `|x| < 2^128`, by the kernel, in any mode. -/
private theorem ker_at (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 2) {x : Binary32} (hx : F32.Fin32 x)
    (h2 : n = 2 → F32.val x ≠ 0) :
    let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
    let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
    Fin64 a ∧ val a = |F32.val x| ∧ Rl (kerM m fma n a ax) (lapN n |F32.val x|) (1 / 2 ^ 27 + 1 / 2 ^ 35) ∧
      1 / 2 ^ 400 ≤ lapN n |F32.val x| ∧ lapN n |F32.val x| ≤ 2 ^ 32 := by
  intro ax a
  have e : (ExecFloat.Binary.ofNatBits ax.toNat : Binary32) = ExecFloat.Binary.abs x := by
    rw [show ax.toNat = ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) from (F32.toNatBits_abs x).symm,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have ea : a = extF (ExecFloat.Binary.ofNatBits ax.toNat) := extM_eq m (by rw [e]; exact F32.abs_fin hx)
  obtain ⟨fa, va, hg, -, kinf, hc⟩ := abs_word hx
  change Fin64 (extF (ExecFloat.Binary.ofNatBits ax.toNat)) at fa
  change val (extF (ExecFloat.Binary.ofNatBits ax.toNat)) = |F32.val x| at va
  change F32.OnGrid (val (extF (ExecFloat.Binary.ofNatBits ax.toNat))) at hg
  change val (extF (ExecFloat.Binary.ofNatBits ax.toNat)) < 2 ^ 128 at kinf
  change ∀ c : ℕ, 2 ^ 23 ≤ c → (ax.toNat < c → val (extF (ExecFloat.Binary.ofNatBits ax.toNat)) < F32.wordAbs32 c) ∧
    (¬ ax.toNat < c → F32.wordAbs32 c ≤ val (extF (ExecFloat.Binary.ofNatBits ax.toNat))) at hc
  rw [← ea] at fa va hg kinf hc
  have k31 := hc (0x41f80000#32).toNat le_31
  rw [w31] at k31
  have := ker_specM m fma hn fa hg (by rw [va]; exact abs_nonneg _) kinf.le (fun h => by rw [va]; exact least hx (h2 h))
    k31.1 k31.2
  rw [va] at this
  exact ⟨fa, va, this⟩

/-- `I₁(a)·e^(-a)/a` is at most `1/2`. -/
private theorem lap_one {a : ℝ} (h : 0 ≤ a) : lapI 1 0 a ≤ 1 / 2 := by
  have h0 : lapI 1 0 0 = 1 / 2 := by
    rw [lapI_zero_eq]
    have : E (ic 1) ((0 : ℝ) ^ 2 / 4) = 1 := by
      rw [show (0 : ℝ) ^ 2 / 4 = 0 by norm_num, E, tsum_eq_single 0 fun k hk => by rw [zero_pow hk, mul_zero]]
      norm_num [ic]
    rw [this, neg_zero, Real.exp_zero]; norm_num
  rw [← h0, lapI_eq, lapI_eq]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
  have c : 0 ≤ 1 - Real.cos t := by linarith only [Real.cos_le_one t]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_
  · rw [neg_zero, zero_mul, neg_mul]; exact neg_nonpos.2 (mul_nonneg h c)
  · exact mul_nonneg (pow_nonneg c _) (mul_nonneg (cI_pos 1).le (by rw [pow_mul]; positivity))

theorem i0_near (m : Mode) (fm : Bool) : Near32 i0eR (anyF m fm 0) 0 := fun x hx => by
  obtain ⟨-, -, -, hax, -, -⟩ := abs_word hx
  obtain ⟨-, -, k, k1, k2⟩ := ker_at m fm (n := 0) (by norm_num) hx (by norm_num)
  unfold anyF
  dsimp only
  rw [show cut 0 = 0x7f800000#32 from rfl, ite_eq_left hax, i0eR_eq]
  simp only [ite_true]
  have F0 : 0 < lapN 0 |F32.val x| := lt_of_lt_of_le (by positivity) k1
  obtain ⟨p0, p1⟩ := k.pos (by norm_num) F0
  refine k.rndW (by norm_num) ?_ F0.le
  rw [abs_of_pos (by linarith only [p0, F0])]
  exact (p1.trans (mul_le_mul_of_nonneg_left k2 (by norm_num))).trans (by norm_num)

theorem i1_near (m : Mode) (fm : Bool) : Near32 i1eR (anyF m fm 1) 0 := fun x hx => by
  obtain ⟨-, -, -, hax, -, -⟩ := abs_word hx
  unfold anyF
  dsimp only
  rw [show cut 1 = 0x7f800000#32 from rfl, ite_eq_left hax, i1eR_eq]
  simp only [one_ne_zero, ite_false, ite_true]
  by_cases hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32
  · rw [ite_eq_left hz]
    have h0 : F32.val x = 0 := by
      refine (F32.val_word_sign x hx).2.2.2 ?_
      rw [← F32.ax_toNat, hz]; rfl
    left
    refine ⟨hx, ?_⟩
    rw [h0, zero_mul, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (by positivity) (F32.ulp_ge _))
  rw [ite_eq_right hz]
  have h0 : F32.val x ≠ 0 := fun h => hz (by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, F32.word_zero hx h]; rfl)
  obtain ⟨-, va, k, k1, -⟩ := ker_at m fm (n := 1) (by norm_num) hx (by norm_num)
  obtain ⟨fx, vx⟩ := extM_spec m hx
  set y := kerM m fm 1 _ _
  have F1 : lapN 1 |F32.val x| ≤ 1 / 2 := by
    rw [lapN, ite_eq_right (by norm_num)]; exact lap_one (abs_nonneg _)
  set F := lapN 1 |F32.val x|
  set X := F32.val x
  have F0 : 0 < F := lt_of_lt_of_le (by positivity) k1
  obtain ⟨p0, p1⟩ := k.pos (by norm_num) F0
  have X1 : |X| ≤ 2 ^ 128 := by exact_mod_cast (F32.abs_val_lt x hx).le
  have X0 : 1 / 2 ^ 149 ≤ |X| := least hx h0
  have XF : |X| * F ≤ 2 ^ 127 := (mul_le_mul X1 F1 F0.le (by positivity)).trans (by norm_num)
  have lo : 1 / 2 ^ 700 ≤ |X| * F := le_trans (by norm_num) (mul_le_mul X0 k1 (by positivity) (abs_nonneg _))
  have hb : |val (extM m x) * val y| ≤ 2 ^ (1023 : ℤ) := by
    rw [vx, abs_mul, abs_of_pos (by linarith only [p0, F0] : 0 < val y)]
    refine (mul_le_mul X1 (p1.trans (mul_le_mul_of_nonneg_left F1 (by norm_num))) (by linarith only [p0, F0])
      (by positivity)).trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num) :
        (2 : ℝ) ^ (130 : ℤ) ≤ _))
  obtain ⟨fy, e⟩ := mulM_err m fx k.1 hb
  rw [vx] at e
  change Fin64 (mul64M m (extM m x) y) at fy
  change |val (mul64M m (extM m x) y) - X * val y| ≤ _ at e
  have t := abs_sub_le (val (mul64M m (extM m x) y)) (X * val y) (X * F)
  have e2 : |X * val y - X * F| ≤ (1 / 2 ^ 27 + 1 / 2 ^ 35) * (|X| * F) := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left k.2 (abs_nonneg _)).trans (le_of_eq (by ring))
  have aF : |X * F| = |X| * F := by rw [abs_mul, abs_of_pos F0]
  have e3 : |X * val y| ≤ 2 * (|X| * F) := by
    rw [abs_mul, abs_of_pos (by linarith only [p0, F0] : 0 < val y)]
    exact (mul_le_mul_of_nonneg_left p1 (abs_nonneg _)).trans (le_of_eq (by ring))
  have hu : u = 1 / 2 ^ 53 := u_val
  rw [hu] at e
  have hη := tiny_le lo
  have err : |val (mul64M m (extM m x) y) - X * F| ≤ 1 / 2 ^ 25 * |X * F| := by
    rw [aF]; linarith only [t, e, e2, e3, hη, lo]
  left
  rw [zpow_zero, one_mul]
  refine Mathri.Special.F32.rndW_faithful_max fy ?_ err
  have t' := abs_sub_abs_le_abs_sub (val (mul64M m (extM m x) y)) (X * F)
  rw [aF] at err t'
  rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]
  have q : (2 : ℝ) ^ 127 * (1 + 1 / 2 ^ 25) ≤ 16777215 * 2 ^ 104 := by norm_num
  linarith only [t', err, XF, q]

theorem i2_near (m : Mode) (fm : Bool) : Near32 (iR 2) (anyF m fm 2) 0 := fun x hx => by
  obtain ⟨fa0, va0, -, hax, hm, hc⟩ := abs_word hx
  have h96 := hc (0x42c00000#32).toNat le_96
  rw [w96, va0] at h96
  rw [va0] at hm
  have ea : extM m (ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat) =
      extF (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat) := by
    refine extM_eq m ?_
    rw [show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
        ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) from (F32.toNatBits_abs x).symm,
      ExecFloat.Binary.ofNatBits_toNatBits]
    exact F32.abs_fin hx
  unfold anyF
  dsimp only
  rw [i2R_eq, show cut 2 = 0x42c00000#32 from rfl]
  by_cases h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x42c00000#32).toNat
  · rw [ite_eq_left h]
    simp only [two_ne_zero, ite_false, OfNat.ofNat_ne_one]
    by_cases hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32
    · rw [ite_eq_left hz]
      have h0 : F32.val x = 0 := by
        refine (F32.val_word_sign x hx).2.2.2 ?_
        rw [← F32.ax_toNat, hz]; rfl
      obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      left
      refine ⟨zf, ?_⟩
      rw [zv, h0, abs_zero, lapN]
      simp only [ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Rat.cast_zero,
        sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (le_trans (by positivity) (F32.ulp_ge _))
    rw [ite_eq_right hz]
    have h0 : F32.val x ≠ 0 := fun h' => hz (by
      apply BitVec.eq_of_toNat_eq
      rw [F32.ax_toNat, F32.word_zero hx h']; rfl)
    obtain ⟨fa, va, k, k1, k2⟩ := ker_at m fm (n := 2) le_rfl hx (fun _ => h0)
    have h9 := h96.1 h
    have p := abs_nonneg (F32.val x)
    obtain ⟨fe, ee, -⟩ := Mathri.Exp.expE_spec Mathri.Exp2.F64.AnyMode.Data.tab512OK m fa
      (by rw [va, abs_abs]; linarith only [h9])
    rw [va] at ee
    have e0 : 1 ≤ Real.exp |F32.val x| := Real.one_le_exp p
    have e1 : Real.exp |F32.val x| ≤ 2 ^ 192 := by
      have a1 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 96
      rw [← Real.exp_nat_mul, mul_one] at a1
      refine (Real.exp_le_exp.2 h9.le).trans (le_trans (le_of_eq (by norm_num)) (a1.trans ?_))
      norm_num
    have F0 : 0 < lapN 2 |F32.val x| := lt_of_lt_of_le (by positivity) k1
    have q := k.mulM m (show Rl _ _ (5 / 2 ^ 54) from ⟨fe, ee⟩) (by positivity) (by positivity) (by norm_num)
      (by norm_num) F0 (Real.exp_pos _) (by
        have := mul_le_mul k1 e0 (by norm_num) F0.le
        exact le_trans (by norm_num) this) ((mul_le_mul k2 e1 (Real.exp_pos _).le (by positivity)).trans (by norm_num))
    have P0 := mul_pos F0 (Real.exp_pos |F32.val x|)
    exact top_close (q.mono P0.le (by norm_num)) P0.le
  · rw [ite_eq_right h]
    have b := i2_big fa0 (by rw [va0]; exact h96.2 h) (by rw [va0]; exact hm.le)
    rw [va0] at b
    have b0 := lt_of_lt_of_le (by positivity) b
    right
    refine ⟨?_, ?_⟩
    · have hn : ¬ (0x7f800000#32).toNat < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat :=
        not_lt.2 hax.le
      unfold coldI
      rw [ite_eq_right hn, Pow.infOf32, ite_eq_right (not_lt.2 b0.le)]
      rfl
    · rw [Pow.max32, abs_of_pos b0]
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (0 : ℤ))
        (le_trans (by positivity) (F32.ulp_ge (lapN 2 |F32.val x| * Real.exp |F32.val x|)))
      have h104 : (0 : ℝ) < 2 ^ 104 := by positivity
      exact (sub_lt_self _ h104).trans_le (b.trans (le_add_of_nonneg_right this))

/-! ## The promises -/

theorem anyF_ends (m : Mode) (fm : Bool) (n : ℕ) :
    Ends32 (anyF m fm n) (ExecFloat.Binary.ofNatBits (coldI n 0x7f800000#32 0x7f800000#32).toNat)
      (ExecFloat.Binary.ofNatBits (coldI n 0xff800000#32 0x7f800000#32).toNat) := by
  have hcut : (cut n).toNat ≤ (0x7f800000#32).toNat := by unfold cut; split_ifs <;> decide
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat :=
      F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = (0x7f800000#32).toNat + 1 from rfl] at h
    unfold anyF
    dsimp only
    rw [ite_eq_right (by omega), coldI, ite_eq_left (by omega)]
    decide
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.inf32) = 0x7f800000#32 := by decide +kernel
    unfold anyF
    dsimp only
    rw [e, show 0x7f800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 from rfl, ite_eq_right (not_lt.2 hcut)]
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.ninf32) = 0xff800000#32 := by decide +kernel
    unfold anyF
    dsimp only
    rw [e, show 0xff800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 from rfl, ite_eq_right (not_lt.2 hcut)]

/-- `mathri_i0ef_p0_any`, `mathri_i1ef_p0_any` or `mathri_i2f_p0_any`, with FMA or without. -/
def anyFn (fm : Bool) (n : ℕ) (name : String) : Fn1 := ⟨name, anyIR fm n⟩

theorem i0_specM (fm : Bool) (name : String) (m : Mode) : I0eSpec32 ((anyFn fm 0 name).runM m) 0 := by
  rw [show (anyFn fm 0 name).runM m = anyF m fm 0 from anyIR_runM m name fm 0]
  exact ⟨i0_near m fm, anyF_ends m fm 0⟩

theorem i1_specM (fm : Bool) (name : String) (m : Mode) : I1eSpec32 ((anyFn fm 1 name).runM m) 0 := by
  rw [show (anyFn fm 1 name).runM m = anyF m fm 1 from anyIR_runM m name fm 1]
  refine ⟨i1_near m fm, anyF_ends m fm 1, fun x hx h0 => ?_⟩
  have hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, F32.word_zero hx h0]; rfl
  unfold anyF
  dsimp only
  rw [hz, show cut 1 = 0x7f800000#32 from rfl, ite_eq_left (by decide)]
  simp only [one_ne_zero, ite_false, ite_true]

theorem i2_specM (fm : Bool) (name : String) (m : Mode) : I2Spec32 ((anyFn fm 2 name).runM m) 0 := by
  rw [show (anyFn fm 2 name).runM m = anyF m fm 2 from anyIR_runM m name fm 2]
  exact ⟨i2_near m fm, anyF_ends m fm 2⟩

/-! ## The registrations -/

open Mathri.Registry Mathri.Special.BesselIn.F32.P0.Inst

def i0Fn (fm : Bool) : Fn1 := anyFn fm 0 "mathri_i0ef_p0_any"
def i1Fn (fm : Bool) : Fn1 := anyFn fm 1 "mathri_i1ef_p0_any"
def i2Fn (fm : Bool) : Fn1 := anyFn fm 2 "mathri_i2f_p0_any"

def i0Cert (fm : Bool) : CertifiedI0ef where
  fn := i0Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i0Cert"
  sound := (funext (i0Fn fm).runM_nearest : (i0Fn fm).runM .nearest = (i0Fn fm).run) ▸
    i0_specM fm _ .nearest

def i1Cert (fm : Bool) : CertifiedI1ef where
  fn := i1Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i1Cert"
  sound := (funext (i1Fn fm).runM_nearest : (i1Fn fm).runM .nearest = (i1Fn fm).run) ▸
    i1_specM fm _ .nearest

def i2Cert (fm : Bool) : CertifiedI2f where
  fn := i2Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i2Cert"
  sound := (funext (i2Fn fm).runM_nearest : (i2Fn fm).runM .nearest = (i2Fn fm).run) ▸
    i2_specM fm _ .nearest

def i0Alt (fm : Bool) : AnyMode32 where
  F := i0ef
  onRun f a := match a with
    | .cr => False
    | .p n => I0eSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI0ef (i0Cert fm)
  anyMode := i0_specM fm _
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i0_specM"

def i1Alt (fm : Bool) : AnyMode32 where
  F := i1ef
  onRun f a := match a with
    | .cr => False
    | .p n => I1eSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI1ef (i1Cert fm)
  anyMode := i1_specM fm _
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i1_specM"

def i2Alt (fm : Bool) : AnyMode32 where
  F := i2f
  onRun f a := match a with
    | .cr => False
    | .p n => I2Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI2f (i2Cert fm)
  anyMode := i2_specM fm _
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i2_specM"

theorem i0ef_alt_any (p : CertifiedI0ef) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I0eSpec32 (p.fn.runAlt (i0Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i0_specM fm _ m

theorem i1ef_alt_any (p : CertifiedI1ef) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I1eSpec32 (p.fn.runAlt (i1Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i1_specM fm _ m

theorem i2f_alt_any (p : CertifiedI2f) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I2Spec32 (p.fn.runAlt (i2Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i2_specM fm _ m

def i0AltFma : AltMode32 where
  F := i0ef
  onRun := (i0Alt true).onRun
  promise_iff := (i0Alt true).promise_iff
  impl := ofI0ef i0ef_p0
  alt := i0Alt true
  anyMode := i0ef_alt_any i0ef_p0 true rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i0ef_alt_any"

def i0AltNoFma : AltMode32 where
  F := i0ef
  onRun := (i0Alt false).onRun
  promise_iff := (i0Alt false).promise_iff
  impl := ofI0ef i0ef_p0NoFma
  alt := i0Alt false
  anyMode := i0ef_alt_any i0ef_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i0ef_alt_any"

def i1AltFma : AltMode32 where
  F := i1ef
  onRun := (i1Alt true).onRun
  promise_iff := (i1Alt true).promise_iff
  impl := ofI1ef i1ef_p0
  alt := i1Alt true
  anyMode := i1ef_alt_any i1ef_p0 true rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i1ef_alt_any"

def i1AltNoFma : AltMode32 where
  F := i1ef
  onRun := (i1Alt false).onRun
  promise_iff := (i1Alt false).promise_iff
  impl := ofI1ef i1ef_p0NoFma
  alt := i1Alt false
  anyMode := i1ef_alt_any i1ef_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i1ef_alt_any"

def i2AltFma : AltMode32 where
  F := i2f
  onRun := (i2Alt true).onRun
  promise_iff := (i2Alt true).promise_iff
  impl := ofI2f i2f_p0
  alt := i2Alt true
  anyMode := i2f_alt_any i2f_p0 true rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i2f_alt_any"

def i2AltNoFma : AltMode32 where
  F := i2f
  onRun := (i2Alt false).onRun
  promise_iff := (i2Alt false).promise_iff
  impl := ofI2f i2f_p0NoFma
  alt := i2Alt false
  anyMode := i2f_alt_any i2f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i2f_alt_any"

end Mathri.Special.BesselIn.F32.P0.Any
