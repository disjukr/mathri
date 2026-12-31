/-
`mathri_acscf_p0` (`anyFn`): `acscf` within an ulp in every rounding mode, without FMA and
with no axiom:
`atan(1/sqrt((|x| - 1)(|x| + 1)))` in binary64 in the caller's mode, on the FMA-free arctangent of
every mode, with the sign of `x`, rounded to nearest on its words; from `|x| = 2^14` on, `1/x`, and
at `±1` the word of `±π/2`.
-/
module

public import Mathri.Special.Acsc.Promise
public import Mathri.Registry.Base
public import Mathri.Atan.F64.AnyMode.NoFma.Spec
public import Mathri.Special.F32.AnyLarge
public import Mathri.F32.Cmp
public import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.Real.Atan

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Acsc.F32.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Special Mathri.Special.AnyRel FloatLib.Floats
open Mathri.Atan (anfHL anfHLCall anfHLCall_evalM anfHL_spec)

/-- `acsc |x|` with the sign of `x`, `|x|` at variable 0. -/
def midIR : Exp [.f64, .u32, .u32, .f32] .f64 :=
  .let_ "s" (.mul64 (.sub64 (v# 0) (.f64 0x3ff0000000000000))
    (.add64 (v# 0) (.f64 0x3ff0000000000000)))
  (.let_ "q" (.div64 (.f64 0x3ff0000000000000) (.sqrt64 (v# 0)))
  (anfHLCall (v# 0)
    (.let_ "y" (.add64 (v# 1) (v# 0))
    (.ite (.ult (v# 7) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0))))))

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .note (.rem "acsc x = atan(1/sqrt(x^2 - 1)), in binary64 in the current mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (.word 0x3f800000#32) (v# 0))
    (.ite (.ult (v# 0) (.word 0x46800000#32))
      (.let_ "a" (.ext (.abs (v# 2))) (.let_ "r" midIR (F32.rndWIR (v# 0))))
      (.ite (.ult (v# 0) (.word 0x7f800001#32))
        (.note (.rem "From |x| = 2^14 on acsc x is 1/x to 2^-27.") <|
          F32.rndWIR (.div64 (.f64 0x3ff0000000000000) (.ext (v# 2))))
        (.ofBits (.word 0x7fc00000#32))))
    (.ite (.eq (v# 0) (.word 0x3f800000#32))
      (.ofBits (.or (.and (v# 1) (.word 0x80000000#32)) (.word 0x3fc90fdb#32)))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

def anyFn : Fn1 := ⟨"mathri_acscf_p0", anyIR⟩

/-- `1/sqrt((a - 1)(a + 1))` in the mode `m`. -/
noncomputable def argM (m : Mode) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    (ExecFloat.Binary.sqrt (mul64M m
      (sub64M m a (ExecFloat.Binary.ofNatBits 0x3ff0000000000000))
      (add64M m a (ExecFloat.Binary.ofNatBits 0x3ff0000000000000))) m) m

/-- The arctangent of `argM`. -/
noncomputable def atanM (m : Mode) (a : Binary64) : Binary64 :=
  add64M m (anfHL m (argM m a)).1 (anfHL m (argM m a)).2

/-- The main path in the mode `m`. -/
noncomputable def midM (m : Mode) (x : Binary32) : Binary32 :=
  F32.rndWF (if (F32.wordOf x).toNat < (0x80000000#32).toNat
    then atanM m (extM m (ExecFloat.Binary.abs x))
    else -(atanM m (extM m (ExecFloat.Binary.abs x))))

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  let ux := F32.wordOf x
  let ax := ux &&& 0x7fffffff#32
  if (0x3f800000#32).toNat < ax.toNat then
    if ax.toNat < (0x46800000#32).toNat then midM m x
    else if ax.toNat < (0x7f800001#32).toNat then invM m x
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if ax = 0x3f800000#32 then
    ExecFloat.Binary.ofNatBits (ux &&& 0x80000000#32 ||| 0x3fc90fdb#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF midM atanM argM invM F32.wordOf
  simp only [midIR, Exp.evalM, Env.get, anfHLCall_evalM, F32.rndWIR_evalM, decide_eq_true_eq]
  rfl

/-- **The main path**, `1 + 2^-23 ≤ A ≤ 2^14`. -/
private theorem mid (m : Mode) {a : Binary64} {A : ℝ} (ha : Rel a A 0)
    (lo : 1 + 1 / 2 ^ 23 ≤ A) (hi : A ≤ 2 ^ 14) :
    Rel (atanM m a) (Real.arcsin A⁻¹) (1 / 2 ^ 25) ∧ |Real.arcsin A⁻¹| ≤ 2 ^ 126 := by
  have one := rel_one
  have c500 : ∀ z : ℝ, 1 / 2 ^ 40 ≤ z → z ≤ 2 ^ 40 → Mid z := fun z a b => by
    have z0 : 0 ≤ z := le_trans (by positivity) a
    refine ⟨?_, ?_⟩ <;> rw [abs_of_nonneg z0]
    · exact le_trans (by norm_num) a
    · exact b.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) lo
  have d1 : 1 / 2 ^ 23 ≤ A - 1 := by linarith only [lo]
  have d2 : A - 1 ≤ 2 ^ 14 := by linarith only [hi]
  have s1 : 1 ≤ A + 1 := by linarith only [A0]
  have s2 : A + 1 ≤ 2 ^ 15 := by
    have e : (2 : ℝ) ^ 14 + 1 ≤ 2 ^ 15 := by norm_num
    linarith only [hi, e]
  have b1 := Rel.subx m (e := 1 / 2 ^ 50) ha one (c500 _ (le_trans (by norm_num) d1)
    (d2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) le_rfl
  have b2 := Rel.addx m (e := 1 / 2 ^ 50) ha one (c500 _ (le_trans (by norm_num) s1)
    (s2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) le_rfl
  set p := (A - 1) * (A + 1) with hp
  have p1 : 1 / 2 ^ 23 ≤ p := by
    have := mul_le_mul d1 s1 zero_le_one (le_trans (by positivity) d1)
    rwa [mul_one] at this
  have p2 : p ≤ 2 ^ 29 := by
    have := mul_le_mul d2 s2 (le_trans zero_le_one s1) (by positivity)
    rwa [← pow_add] at this
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) p1
  have pr := Rel.mul m (e := 1 / 2 ^ 48) b1 b2 (by positivity) (by norm_num) (by norm_num)
    (c500 p (le_trans (by norm_num) p1) (p2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (by norm_num)
  set r := Real.sqrt p with hr
  have r0 : 0 < r := Real.sqrt_pos.2 p0
  have r1 : 1 / 2 ^ 12 ≤ r := by
    have := Real.sqrt_le_sqrt (le_trans (show (1 : ℝ) / 2 ^ 12 * (1 / 2 ^ 12) ≤ 1 / 2 ^ 23 by norm_num) p1)
    rwa [Real.sqrt_mul_self (by positivity)] at this
  have r2 : r ≤ 2 ^ 15 := by
    have := Real.sqrt_le_sqrt (p2.trans (show (2 : ℝ) ^ 29 ≤ 2 ^ 15 * 2 ^ 15 by norm_num))
    rwa [Real.sqrt_mul_self (by positivity)] at this
  have u := Rel.sqrt m (e := 1 / 2 ^ 47) pr (by norm_num) p0.le
    (c500 r (le_trans (by norm_num) r1) (r2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (by norm_num)
  rw [← hr] at u
  set Q := 1 / r with hQ
  have Q0 : 0 < Q := one_div_pos.2 r0
  have Ql : 1 / 2 ^ 15 ≤ Q := one_div_le_one_div_of_le r0 r2
  have Qh : Q ≤ 2 ^ 12 := by
    rw [hQ, div_le_iff₀ r0]
    have := mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 2 ^ 12)
    exact le_trans (by norm_num) this
  have q := Rel.div m (e := 1 / 2 ^ 45) one u le_rfl (by positivity) (by positivity) (by norm_num)
    r0.ne' (by
      rw [← hQ]
      exact c500 Q (le_trans (by norm_num) Ql) (Qh.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (by norm_num)
  rw [← hQ] at q
  have eq : argM m a = ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
      (ExecFloat.Binary.sqrt (mul64M m
        (sub64M m a (ExecFloat.Binary.ofNatBits 0x3ff0000000000000))
        (add64M m a (ExecFloat.Binary.ofNatBits 0x3ff0000000000000))) m) m := rfl
  rw [← eq] at q
  -- the arctangent
  have qe := q.err
  rw [abs_of_pos Q0] at qe
  have qe' : |val (argM m a) - Q| ≤ Q / 2 := by
    refine qe.trans ?_
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 by norm_num) Q0.le
    linarith only [this]
  obtain ⟨q1, q2⟩ := abs_le.1 qe'
  have vq : Q / 2 ≤ val (argM m a) := by linarith only [q1]
  have vq0 : 0 ≤ val (argM m a) := le_trans (by positivity) vq
  have q27 : 1 / 2 ^ 27 ≤ |val (argM m a)| := by
    rw [abs_of_nonneg vq0]
    exact le_trans (show (1 : ℝ) / 2 ^ 27 ≤ (1 / 2 ^ 15) / 2 by norm_num)
      (le_trans (div_le_div_of_nonneg_right Ql (by norm_num)) vq)
  obtain ⟨fh, fl, e, -⟩ := anfHL_spec m q.fin q27
  have eR : Real.arcsin A⁻¹ = Real.arctan Q := by
    have A1 : 1 < A := lt_of_lt_of_le (lt_add_of_pos_right 1 (by positivity)) lo
    have i1 : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ A1
    have i0 : 0 < A⁻¹ := inv_pos.2 A0
    rw [Real.arcsin_eq_arctan ⟨by linarith only [i0], i1⟩]
    congr 1
    have e1 : 1 - A⁻¹ ^ 2 = p / (A * A) := by rw [hp]; field_simp; ring
    rw [e1, Real.sqrt_div p0.le, Real.sqrt_mul_self A0.le, ← hr, hQ]
    field_simp
  set T := Real.arctan Q with hT
  have T0 : 0 < T := by
    have := Real.arctan_strictMono Q0
    rwa [Real.arctan_zero] at this
  have Tl : Q / 2 ^ 25 ≤ T := by
    have key : Q / (1 + Q ^ 2) ≤ T := Mathri.Real.div_one_add_sq_le_arctan Q0.le
    refine le_trans ?_ key
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ Q0.le
    have := mul_le_mul Qh Qh Q0.le (by positivity)
    have e2 : (1 : ℝ) + 2 ^ 12 * 2 ^ 12 ≤ 2 ^ 25 := by norm_num
    rw [sq]; linarith only [this, e2]
  have Th : T ≤ 2 := by
    have h1 := Real.arctan_lt_pi_div_two Q
    have h2 := Real.pi_le_four
    linarith only [h1, h2]
  have ab : |Real.arctan (val (argM m a)) - T| ≤ 1 / 2 ^ 44 * T := by
    have pos : -1 < val (argM m a) * Q := lt_of_lt_of_le (by norm_num) (mul_nonneg vq0 Q0.le)
    refine (Mathri.Real.abs_arctan_sub_le pos).trans ?_
    have d : 0 < 1 + Q ^ 2 := by positivity
    have den : (1 + Q ^ 2) / 2 ≤ 1 + val (argM m a) * Q := by
      have := mul_le_mul_of_nonneg_right vq Q0.le
      have e : Q / 2 * Q = Q ^ 2 / 2 := by ring
      linarith only [this, e]
    have h1 : |val (argM m a) - Q| / (1 + val (argM m a) * Q) ≤
        (1 / 2 ^ 45 * Q) / ((1 + Q ^ 2) / 2) :=
      div_le_div₀ (by positivity) qe (by positivity) den
    refine h1.trans ?_
    have key : Q / (1 + Q ^ 2) ≤ T := Mathri.Real.div_one_add_sq_le_arctan Q0.le
    have e : (1 / 2 ^ 45 * Q) / ((1 + Q ^ 2) / 2) = 1 / 2 ^ 44 * (Q / (1 + Q ^ 2)) := by
      rw [show (1 : ℝ) / 2 ^ 45 = 1 / 2 ^ 44 / 2 by norm_num]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  have at0 : |Real.arctan (val (argM m a))| ≤ 2 * T := by
    have := abs_sub_abs_le_abs_sub (Real.arctan (val (argM m a))) T
    rw [abs_of_pos T0] at this
    have c := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 44 ≤ 1 by norm_num) T0.le
    linarith only [this, ab, c]
  have dd : |val (anfHL m (argM m a)).1 + val (anfHL m (argM m a)).2 - T| ≤ 1 / 2 ^ 43 * |T| := by
    rw [abs_of_pos T0]
    have h1 := e.trans (mul_le_mul_of_nonneg_left at0 (by positivity))
    have h2 := abs_sub_le (val (anfHL m (argM m a)).1 + val (anfHL m (argM m a)).2)
      (Real.arctan (val (argM m a))) T
    have c := mul_le_mul_of_nonneg_right
      (show (1 / 2 ^ 63 + 1 / 2 ^ 79) * 2 + (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 43 by norm_num) T0.le
    linarith only [h1, h2, ab, c]
  -- the rounded sum
  have Tlo : 1 / 2 ^ 40 ≤ T :=
    le_trans (show (1 : ℝ) / 2 ^ 40 ≤ (1 / 2 ^ 15) / 2 ^ 25 by norm_num)
      (le_trans (div_le_div_of_nonneg_right Ql (by positivity)) Tl)
  have big : |val (anfHL m (argM m a)).1 + val (anfHL m (argM m a)).2| ≤ 2 ^ (1023 : ℤ) := by
    have h := abs_sub_abs_le_abs_sub (val (anfHL m (argM m a)).1 + val (anfHL m (argM m a)).2) T
    have c := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 43 ≤ 1 by norm_num) (abs_nonneg T)
    rw [abs_of_pos T0] at h dd c
    have c2 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (show (4 : ℝ) ≤ 2 ^ (2 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    linarith only [h, c, dd, Th, c2]
  obtain ⟨f, v⟩ := addM_err m fh fl big
  have res := Rel.round (e := 1 / 2 ^ 25) f v dd (by norm_num)
    (c500 T Tlo (Th.trans (le_self_pow₀ (by norm_num) (by norm_num)))) (by norm_num)
  rw [eR]
  refine ⟨res, ?_⟩
  rw [abs_of_pos T0]
  exact Th.trans (le_self_pow₀ (by norm_num) (by norm_num))

/-- **`acscf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : AcscSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  have ax : ∀ x : Binary32, (F32.wordOf x &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat
  have c2 : (0x7f800001#32).toNat = 0x7f800001 := rfl
  have c1 : (0x46800000#32).toNat = 0x46800000 := rfl
  have far : F32.wordAbs32 0x46800000 = 2 ^ 14 := by unfold F32.wordAbs32; norm_num
  have nan : ExecFloat.Binary.isNaN
      (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by decide
  have c0 : (0x3f800000#32).toNat = 0x3f800000 := rfl
  have one : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
  have one' : F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by unfold F32.wordAbs32; norm_num
  have en : ∀ x : Binary32, (F32.wordOf x &&& 0x7fffffff#32 = 0x3f800000#32) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := fun x => by
    rw [← BitVec.toNat_inj, ax]; exact Iff.rfl
  have half : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3fc90fdb : Binary32) ∧
      F32.Fin32 (ExecFloat.Binary.ofNatBits 0xbfc90fdb : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0x3fc90fdb : Binary32) = 13176795 / 8388608 ∧
      F32.val (ExecFloat.Binary.ofNatBits 0xbfc90fdb : Binary32) = -(13176795 / 8388608) := by
    obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3fc90fdb) (q := 13176795 / 8388608) (by decide +kernel)
    obtain ⟨f2, v2⟩ := F32.of_decodes (w := 0xbfc90fdb) (q := -(13176795 / 8388608)) (by decide +kernel)
    exact ⟨f1, f2, by rw [v1]; norm_num, by rw [v2]; norm_num⟩
  have close : |(13176795 / 8388608 : ℝ) - Real.pi / 2| ≤ F32.ulp (Real.pi / 2) := by
    have p1 := Real.pi_gt_d20
    have p2 := Real.pi_lt_d20
    have u : (1 : ℝ) / 2 ^ 24 ≤ F32.ulp (Real.pi / 2) := by
      have := F32.ulp_ge (Real.pi / 2)
      rw [abs_of_pos (by positivity)] at this
      refine le_trans ?_ this
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
      have p3 := Real.pi_gt_three
      linarith only [p3]
    refine le_trans ?_ u
    rw [abs_le]; constructor <;> norm_num at p1 p2 ⊢ <;> linarith only [p1, p2]
  refine ⟨fun x hx h1 => ?_, (show anyF m F32.inf32 = invM m F32.inf32 from rfl).trans (inv_inf m),
    (show anyF m F32.ninf32 = invM m F32.ninf32 from rfl).trans (inv_ninf m),
    fun x hx h1 => ?_, fun x hx => ?_⟩
  · have fw := (F32.fin_iff_word x).1 hx
    have nf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800001 := by
      have := F32.bits32_lt x; omega
    have n1 : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra c
      have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 (not_le.1 c)
      rw [one] at this; exact absurd h1 (not_le.2 this)
    rw [zpow_zero, one_mul]
    rcases lt_or_eq_of_le n1 with n1 | n1
    swap
    · have := F32.bits32_lt x
      rcases (by omega : ExecFloat.Binary.toNatBits x = 0x3f800000 ∨
          ExecFloat.Binary.toNatBits x = 0xbf800000) with h | h
      · have ex : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
          rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
        have e1 : anyF m x = ExecFloat.Binary.ofNatBits 0x3fc90fdb := by rw [ex]; rfl
        have v1 : F32.val x = 1 := by
          rw [ex, (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2, Rat.cast_one]
        rw [e1, v1, acscR, inv_one, Real.arcsin_one, half.2.2.1]
        exact ⟨half.1, close⟩
      · have ex : x = ExecFloat.Binary.ofNatBits 0xbf800000 := by
          rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
        have e1 : anyF m x = ExecFloat.Binary.ofNatBits 0xbfc90fdb := by rw [ex]; rfl
        have v1 : F32.val x = -1 := by
          rw [ex, (F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2]
          norm_num
        rw [e1, v1, acscR, show ((-1 : ℝ))⁻¹ = -1 by norm_num, Real.arcsin_neg_one,
          half.2.2.2, neg_sub_neg, abs_sub_comm,
          show F32.ulp (-(Real.pi / 2)) = F32.ulp (Real.pi / 2) from
            le_antisymm (FloatLib.Floats.Formats.BinaryInterchange.Model.ulpAt_mono F32.fmt
              (by rw [abs_neg])) (FloatLib.Floats.Formats.BinaryInterchange.Model.ulpAt_mono F32.fmt
              (by rw [abs_neg]))]
        exact ⟨half.2.1, close⟩
    have lo : 1 + 1 / 2 ^ 23 ≤ |F32.val x| := by
      rcases lt_or_eq_of_le (show 0x3f800001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 from n1) with
        h | h
      · have := (F32.word_cmp32 hx (c := 0x3f800001) (by norm_num)).2.2 h
        rw [one'] at this; exact this.le
      · have := (F32.word_cmp32 hx (c := 0x3f800001) (by norm_num)).2.1 h.symm
        rw [one'] at this; exact this.ge
    have h0 : F32.val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) lo)
    unfold anyF
    simp only [ax, c0, c1, c2, ite_eq_left n1, ite_eq_left nf]
    by_cases hf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x46800000
    · rw [ite_eq_left hf]
      have hi := (F32.word_cmp32 hx (c := 0x46800000) (by norm_num)).1 hf
      rw [far] at hi
      obtain ⟨af, av⟩ := extM_spec m (F32.abs_fin hx)
      rw [F32.val_abs hx] at av
      obtain ⟨r, b⟩ := mid m (.exact af av) lo hi.le
      set X := F32.val x with hX
      have sg : (F32.wordOf x).toNat < (0x80000000#32).toNat ↔ 0 < X := by
        rw [F32.wordOf_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
        have s := F32.val_word_sign x hx
        constructor
        · intro h; exact lt_of_le_of_ne (s.1 h) (Ne.symm h0)
        · intro h
          by_contra c
          exact absurd (s.2.1 (not_lt.1 c)) (not_le.2 h)
      have odd : Real.arcsin X⁻¹ =
          if 0 < X then Real.arcsin |X|⁻¹ else -Real.arcsin |X|⁻¹ := by
        split
        · rename_i h; rw [abs_of_pos h]
        · rename_i h
          have h' : X < 0 := lt_of_le_of_ne (not_lt.1 h) h0
          rw [abs_of_neg h', inv_neg, Real.arcsin_neg, neg_neg]
      unfold midM
      simp only [sg, acscR, odd]
      split
      · exact r.faithful le_rfl b
      · refine (show Rel (-(atanM m _)) (-Real.arcsin |X|⁻¹) (1 / 2 ^ 25) from
          ⟨neg_fin r.fin, ?_⟩).faithful le_rfl (by rwa [abs_neg])
        rw [val_neg r.fin, abs_neg, neg_sub_neg, abs_sub_comm]; exact r.err
    · rw [ite_eq_right hf]
      have hi : 2 ^ 14 ≤ |F32.val x| := by
        rcases lt_or_eq_of_le (not_lt.1 hf) with h | h
        · have := (F32.word_cmp32 hx (c := 0x46800000) (by norm_num)).2.2 h
          rw [far] at this; exact this.le
        · have := (F32.word_cmp32 hx (c := 0x46800000) (by norm_num)).2.1 h.symm
          rw [far] at this; exact this.ge
      refine large m hx hi ?_
      rw [acscR]
      refine arcsin_near ?_
      rw [abs_inv, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hi
  · have n1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
      by_contra c
      rcases lt_or_eq_of_le (not_lt.1 c) with h | h
      · have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.2 h
        rw [one] at this; exact lt_asymm h1 this
      · have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.1 h.symm
        rw [one] at this; exact h1.ne this
    unfold anyF
    simp only [ax, en, c0, ite_eq_right (not_lt.2 n1.le), ite_eq_right n1.ne]
    exact nan
  · have n1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800001 := by
      have := F32.nan_ax hx; rwa [ax, c2] at this
    unfold anyF
    simp only [ax, c0, c1, c2,
      ite_eq_left (show 0x3f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega),
      ite_eq_right (show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x46800000 by omega),
      ite_eq_right n1]
    exact nan

/-! ## The registration -/

open Mathri.Registry

def certified : CertifiedAcscf :=
  ⟨anyFn, 0, "Mathri.Special.Acsc.F32.P0.Gen.certified",
    (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest⟩

def alt : AnyMode32 where
  F := acscf
  onRun f a := match a with
    | .cr => False
    | .p n => AcscSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofAcscf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Acsc.F32.P0.Gen.anyFn_spec"

end Mathri.Special.Acsc.F32.P0.Gen
