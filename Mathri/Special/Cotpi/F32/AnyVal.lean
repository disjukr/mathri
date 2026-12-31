/-
The program, model and values of `mathri_cotpif_p0_any` (`Mathri.Special.Cotpi.F32.Any`): the
quotient of the two kernel sines within `2^-26` of `cot(pi a)` (`quot_spec`) and its last rounding
(`lastM_spec`).
-/
module

public import Mathri.Special.Cotpi.Spec
public import Mathri.Complex.Basic
public import Mathri.Pi.F32.P0.Fn
public import Mathri.Pi.F32.Inst
public import Mathri.Sin.F32.CR.Gen
public import Mathri.Special.F32.AnyRnd
import Mathri.Pi.F32.AnyMode.Red
import Mathri.Pi.F32.P0.KerSpec
import Mathri.Special.Erfinv.F32.Cell
import Mathri.Special.Cotpi.F32.Fn
import Mathri.F64.ModeDiv
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Dual
import Mathri.F64.Interval
import Mathri.F64.Sign
import Mathri.F64.Abs
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.Complex.Basic
import Mathri.F64.Exact

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Cotpi.F32.Any

open Mathri.IR Mathri.Sin Mathri.Pi Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.F32 (rndW_faithful_max)
open Mathri.Special.Cotpi

/-- The largest finite binary32, as a binary64 word. -/
def wMax : Nat := 0x47efffffe0000000

/-! ## The program -/

/-- The quotient rounded: the infinity of its sign beyond the largest finite binary32. -/
def lastIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .ite (.ult (.word (BitVec.ofNat 64 wMax))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    (.ofBits (.or (.and (.trunc (.shr (.bits64 (v# 0)) 32)) (.word 0x80000000#32))
      (.word 0x7f800000#32)))
    (F32.rndWIR (v# 0))

/-- At `t = 0`: an integer gives an infinity, a half integer a zero, context `[i, t, kfp, d, kf,
y, ax, ux, x]`. -/
def poleIR : Exp [.u32, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .f32] .f32 :=
  .ofBits (.or (.shl (.xor (.shr (v# 7) 31) (.shr (v# 0) 7)) 31)
    (.ite (.eq (.and (v# 0) (.word 64#32)) (.word 0#32)) (.word 0x7f800000#32) (.word 0#32)))

/-- `C/S` with the sign of `x`, context as `poleIR`. -/
def quotIR (W : CRWords) : Exp [.u32, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .f32] .f32 :=
  .let_ "s" (pfValIRG KerImpl.plain W .sin) <|
  .let_ "c" (.let_ "t" (v# 2) (.let_ "i" (v# 2) (pfValIRG KerImpl.plain W .cos))) <|
  .let_ "q" (.div64 (v# 0) (v# 1)) <|
  .note (.rem "cot is odd.") <|
  .let_ "y" (.ite (.eq (.shr (v# 10) 31) (.word 0#32)) (v# 0) (.neg64 (v# 0))) <|
  lastIR

/-- The reduction of `a = |x| < 2^24`, as in sinpif; context `[ax, ux, x]`. -/
def mainIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
  .note (.rem "Reduction of a = |x|: t = 128*a - K, K an integer, as in sinpif.") <|
  .let_ "y" (.mul64 (.ext (.abs (v# 2))) (.f64 w128))
  (.let_ "kf" (.add64 (v# 0) (.f64 wC))
  (.let_ "d" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC)))
  (.let_ "kfp" (pfKfIR (v# 1) (v# 0))
  (.let_ "t" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC)))
  (.let_ "i" (.trunc (.bits64 (v# 1)))
    (.note (.rem "t = 0 and K a multiple of 64: a is an integer or a half integer.") <|
    .ite (.eq (.or (.shl (.bits64 (v# 1)) 1) (.zext (.and (v# 0) (.word 63#32)))) (.word 0#64))
      poleIR
      (.note (.rem "cot(pi a) = sin(pi a + pi/2)/sin(pi a), in binary64.") <|
        quotIR W)))))))

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x4b800000#32)) (mainIR Mathri.Sin.F32.CR.Gen.W)
      (.note (.rem "\nFrom 2^24 on x is an even integer; infinities and NaN give NaN.") <|
      .ite (.ult (v# 0) (.word 0x7f800000#32))
        (.ofBits (.or (.and (v# 1) (.word 0x80000000#32)) (.word 0x7f800000#32)))
        (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_cotpif_p0_any", anyIR⟩

/-! ## The model -/

/-- `lastIR`. -/
noncomputable def lastM (y : Binary64) : Binary32 :=
  if (BitVec.ofNat 64 wMax).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat then
    ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) >>> 32).setWidth 32 &&& 0x80000000#32) |||
        0x7f800000#32).toNat
  else F32.rndWF y

/-- The sine of the program at the index `i`. -/
noncomputable def sinV (m : Mode) (t : Binary64) (i : BitVec 32) : Binary64 :=
  pfValGM m (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W .sin t i

/-- The word at `t = 0`. -/
def poleW (ux i : BitVec 32) : BitVec 32 :=
  ((ux >>> 31 ^^^ i >>> 7) <<< 31) ||| (if i &&& 64#32 = 0#32 then 0x7f800000#32 else 0#32)

/-- The main path at the word `ux` of `x`, with the reduction `t, i` of `|x|`. -/
noncomputable def mainF (m : Mode) (ux i : BitVec 32) (t : Binary64) : Binary32 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)) <<< 1 ||| (i &&& 63#32).setWidth 64 = 0#64 then
    ExecFloat.Binary.ofNatBits (poleW ux i).toNat
  else
    let q := ExecFloat.Binary.div (sinV m t (i + 64#32)) (sinV m t i) m
    lastM (if ux >>> 31 = 0#32 then q else -q)

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat then
    mainF m (F32.wordOf x) (pfIdx (pfRedM m (ExecFloat.Binary.abs x)).2)
      (pfRedM m (ExecFloat.Binary.abs x)).1
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x80000000#32 ||| 0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

private theorem quotIR_evalM (m : Mode) (i : BitVec 32) (t kfp d kf y : Binary64)
    (ax ux : BitVec 32) (x : Binary32) :
    (quotIR Mathri.Sin.F32.CR.Gen.W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t (.cons kfp (.cons d (.cons kf (.cons y (.cons ax (.cons ux
        (.cons x .nil))))))))) =
    lastM (if ux >>> 31 = 0#32 then
        ExecFloat.Binary.div (sinV m t (i + 64#32)) (sinV m t i) m
      else -ExecFloat.Binary.div (sinV m t (i + 64#32)) (sinV m t i) m) := by
  simp only [quotIR, lastIR, lastM, sinV, pfValIRG, pfCleanIR, Exp.evalM, Env.get, KerImpl.evalM,
    F32.rndWIR_evalM, decide_eq_true_eq]
  rfl

private theorem mainIR_evalM (m : Mode) (ax ux : BitVec 32) (x : Binary32) :
    (mainIR Mathri.Sin.F32.CR.Gen.W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      mainF m ux (pfIdx (pfRedM m (ExecFloat.Binary.abs x)).2)
        (pfRedM m (ExecFloat.Binary.abs x)).1 := by
  simp only [mainIR, poleIR, mainF, poleW, pfKfIR, Exp.evalM, Env.get, quotIR_evalM,
    F32.rnTestIR_evalM, decide_eq_true_eq]
  unfold pfRedM
  by_cases hm : m = .nearest
  · subst hm; rfl
  · simp only [hm, decide_false, Bool.not_false, ite_true, ite_false]; rfl

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF F32.wordOf
  simp only [Exp.evalM, Env.get, mainIR_evalM, decide_eq_true_eq]

/-! ## The values -/

/-- `2 d ≤ |sin(pi (n + d))|` for `|d| ≤ 1/2`. -/
private theorem sin_ge (n : ℤ) {d : ℝ} (hd : |d| ≤ 1 / 2) :
    2 * |d| ≤ |Real.sin (Real.pi * (n + d))| := by
  have hp := Real.pi_pos
  have h1 : |Real.pi * d| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp]
    have := mul_le_mul_of_nonneg_left hd hp.le
    linarith only [this]
  have h2 := Real.mul_abs_le_abs_sin h1
  rw [abs_mul, abs_of_pos hp] at h2
  have e : 2 / Real.pi * (Real.pi * |d|) = 2 * |d| := by field_simp
  rw [e] at h2
  rw [show Real.pi * (n + d) = Real.pi * d + n * Real.pi by ring, Real.sin_add_int_mul_pi, abs_mul,
    abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact h2

/-- The sine and the cosine of `pi a` for a binary32 `a ≥ 0` that is no half integer. -/
private theorem low_spec {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a)
    (hn : ∀ n : ℤ, 2 * F32.val a ≠ n) :
    1 / 2 ^ 148 ≤ |Real.sin (Real.pi * F32.val a)| ∧
      1 / 2 ^ 26 ≤ |Real.cos (Real.pi * F32.val a)| := by
  have ha0 : F32.val a ≠ 0 := fun h => hn 0 (by rw [h]; simp)
  have hmin : 1 / 2 ^ 149 ≤ |F32.val a| := by
    have := Mathri.F32.min_le_abs_val ha ha0
    rwa [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at this
  set v := F32.val a with hv
  constructor
  · set n := round v with hnr
    have hd : |v - n| ≤ 1 / 2 := abs_sub_round v
    have hlo : 1 / 2 ^ 149 ≤ |v - n| := by
      by_cases hz : n = 0
      · rw [hz, Int.cast_zero, sub_zero]; exact hmin
      have hbig : 1 / 2 ≤ |v| := by
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
        have := abs_sub_abs_le_abs_sub (n : ℝ) v
        rw [abs_sub_comm] at this
        linarith only [this, h1, hd]
      have h1 : (n : ℝ) - v ≠ 0 := by
        intro h
        exact hn (2 * n) (by push_cast; linarith only [h])
      have := Mathri.Special.Erfinv.sub_int_ge ha (hv ▸ hbig) n (hv ▸ h1)
      rw [abs_sub_comm, ← hv] at this
      exact le_trans (by norm_num) this
    have := sin_ge n hd
    rw [show (n : ℝ) + (v - n) = v by ring] at this
    have e : (1 : ℝ) / 2 ^ 148 = 2 * (1 / 2 ^ 149) := by norm_num
    linarith only [this, hlo, e]
  · set n := round (v + 1 / 2) with hnr
    have hd : |v + 1 / 2 - n| ≤ 1 / 2 := abs_sub_round _
    have hlo : 1 / 2 ^ 27 ≤ |v + 1 / 2 - n| := by
      have hne : v + 1 / 2 - n ≠ 0 := by
        intro h
        exact hn (2 * n - 1) (by push_cast; linarith only [h])
      by_cases hq : 1 / 4 ≤ |v|
      · obtain ⟨k, hk⟩ := F32.exists_int_of_le (F32.onGrid_val ha) (-2) (by norm_num; exact hq)
        rw [← hv] at hk
        have e : v + 1 / 2 - n = ((k + 2 ^ 24 - n * 2 ^ 25 : ℤ) : ℝ) * (1 / 2 ^ 25) := by
          rw [hk]; push_cast; norm_num; ring
        have h1 : k + 2 ^ 24 - n * 2 ^ 25 ≠ 0 := by
          intro hz; rw [hz, Int.cast_zero, zero_mul] at e; exact hne e
        have h2 : (1 : ℝ) ≤ |((k + 2 ^ 24 - n * 2 ^ 25 : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h1
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 25)]
        exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1 * (1 / 2 ^ 25))
          (mul_le_mul_of_nonneg_right h2 (by positivity))
      · rw [not_le, abs_of_nonneg h0] at hq
        have hz : n = 0 ∨ n = 1 := by
          have h1 := (abs_le.1 hd)
          have a1 : ((-1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith only [h1.2, h0]
          have a2 : (n : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith only [h1.1, hq]
          have b1 : -1 < n := by exact_mod_cast a1
          have b2 : n < 2 := by exact_mod_cast a2
          omega
        have e : (1 : ℝ) / 2 ^ 27 ≤ 1 / 4 := by norm_num
        rcases hz with hz | hz <;> rw [hz] <;> push_cast
        · rw [abs_of_nonneg (by linarith only [h0])]; linarith only [e, h0]
        · rw [abs_of_nonpos (by linarith only [hq])]; linarith only [e, hq]
    have := sin_ge n hd
    rw [show (n : ℝ) + (v + 1 / 2 - n) = v + 1 / 2 by ring,
      show Real.pi * (v + 1 / 2) = Real.pi * v + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two] at this
    have e : (1 : ℝ) / 2 ^ 26 = 2 * (1 / 2 ^ 27) := by norm_num
    linarith only [this, hlo, e]

/-- The clean of the kernel keeps its value. -/
private theorem sinV_val (m : Mode) {t : Binary64} {i : BitVec 32}
    (h : Fin64 (kerAt (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W t i)) :
    Fin64 (sinV m t i) ∧
      val (sinV m t i) = val (kerAt (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W t i) := by
  simp only [sinV, pfValGM, pfClean]
  split_ifs with hz
  · obtain ⟨fz, ez⟩ := zero_of_magword (show ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits 0 : Binary64) % 2 ^ 63 = 0 by decide)
    obtain ⟨-, ek⟩ := zero_of_magword
      (x := kerAt (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W t i) (by
        have := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
          show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl] at this
        rw [this, Nat.mod_self])
    exact ⟨fz, by rw [ez, ek]⟩
  · exact ⟨h, rfl⟩

/-- **The quotient** within `2^-26` of `cot(pi a)`, away from the multiples of `1/2`. -/
theorem quot_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a)
    (hn : ∀ n : ℤ, 2 * F32.val a ≠ n) {K : ℤ} {i : BitVec 32}
    (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t)
    (htv : val t = 128 * F32.val a - K) (hT : |128 * F32.val a - K| ≤ 1 / 2) :
    let q := ExecFloat.Binary.div (sinV m t (i + 64#32)) (sinV m t i) m
    Fin64 q ∧ |val q - cotpiR (F32.val a)| ≤ 1 / 2 ^ 26 * |cotpiR (F32.val a)| ∧
      |cotpiR (F32.val a)| ≤ 2 ^ 150 ∧ 1 / 2 ^ 30 ≤ |cotpiR (F32.val a)| := by
  intro q
  obtain ⟨hS148, hC26⟩ := low_spec ha h0 hn
  set A := F32.val a with hA
  set S := Real.sin (Real.pi * A) with hSd
  set C := Real.cos (Real.pi * A) with hCd
  have hS1 : |S| ≤ 1 := Real.abs_sin_le_one _
  have hC1 : |C| ≤ 1 := Real.abs_cos_le_one _
  obtain ⟨fs, es⟩ := pfKerGM_spec (pfKerOK_plain m) Mathri.Pi.F32.Inst.inst hi ht htv hT
  have hi' : (i + 64#32).toNat % 256 = ((K + 64) % 256).toNat := by
    rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]
    have := i.isLt
    have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have h2 := Int.emod_nonneg (K + 64) (by norm_num : (256 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (K + 64) (by norm_num : (0 : ℤ) < 256)
    omega
  have eT : 128 * (A + 1 / 2) - ((K + 64 : ℤ) : ℝ) = 128 * A - K := by push_cast; ring
  obtain ⟨fc, ec⟩ := pfKerGM_spec (pfKerOK_plain m) Mathri.Pi.F32.Inst.inst (A := A + 1 / 2) hi' ht
    (by rw [eT]; exact htv) (by rw [eT]; exact hT)
  rw [show Real.pi * (A + 1 / 2) = Real.pi * A + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, ← hCd] at ec
  rw [← hSd] at es
  obtain ⟨sf, se⟩ := sinV_val m (i := i) fs
  obtain ⟨cf, ce⟩ := sinV_val m (i := i + 64#32) fc
  have hC0 : 0 < |C| := lt_of_lt_of_le (by norm_num) hC26
  have hS0 : 0 < |S| := lt_of_lt_of_le (by positivity) hS148
  have hCne : C ≠ 0 := abs_pos.1 hC0
  have hSne : S ≠ 0 := abs_pos.1 hS0
  set s := sinV m t i with hsd
  set c := sinV m t (i + 64#32) with hcd
  have rel : ∀ R v : ℝ, 1 / 2 ^ 148 ≤ |R| →
      |v - R| ≤ 1 / 2 ^ 39 * |R| + 1 / 2 ^ 189 → |v - R| ≤ 1 / 2 ^ 31 * |R| := fun R v hR hv => by
    linarith only [hR, hv]
  have hs := rel _ _ hS148 es
  have hc := rel _ _ (le_trans (by norm_num) hC26) ec
  have se' : val s = val (kerAt (crKFM m) Mathri.Sin.F32.CR.Gen.W t i) := se
  have ce' : val c = val (kerAt (crKFM m) Mathri.Sin.F32.CR.Gen.W t (i + 64#32)) := ce
  rw [← se'] at hs
  rw [← ce'] at hc
  have hs1 : (1 - 1 / 2 ^ 31) * |S| ≤ |val s| := by
    have := abs_sub_abs_le_abs_sub S (val s); rw [abs_sub_comm] at this
    linarith only [this, hs]
  have hs148 : 1 / 2 ^ 149 ≤ |val s| := by linarith only [hs1, hS148]
  have hs0 : val s ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hs148)
  have hc2 : |val c| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val c) C; linarith only [this, hc, hC1]
  have hQ : |val c / val s| ≤ 2 ^ 151 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hs148)]
    linarith only [hc2, hs148]
  have big : (2 : ℝ) ^ 151 ≤ 2 ^ (1023 : ℤ) :=
    le_trans (by norm_num : (2 : ℝ) ^ 151 ≤ 2 ^ (151 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fq, eq⟩ := divM_err m cf sf hs0 (hQ.trans big)
  have hcot : cotpiR A = C / S := by
    unfold cotpiR; rw [Real.cot_eq_cos_div_sin]
  rw [hcot]
  set T := C / S with hTd
  have hST : |C| = |T| * |S| := by rw [hTd, abs_div]; field_simp
  have hT30 : 1 / 2 ^ 30 ≤ |T| := by
    refine le_of_mul_le_mul_right ?_ hS0
    rw [← hST]
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 30)
    have e : (1 : ℝ) / 2 ^ 30 * 1 ≤ 1 / 2 ^ 26 := by norm_num
    linarith only [this, e, hC26]
  have hT150 : |T| ≤ 2 ^ 150 := by
    rw [hTd, abs_div, div_le_iff₀ hS0]
    have := mul_le_mul_of_nonneg_left hS148 (by positivity : (0 : ℝ) ≤ 2 ^ 150)
    have e : (1 : ℝ) ≤ 2 ^ 150 * (1 / 2 ^ 148) := by norm_num
    linarith only [this, e, hC1]
  have hd : |val c / val s - T| ≤ 1 / 2 ^ 29 * |T| := by
    have e : (val c / val s - T) * val s = (val c - C) - T * (val s - S) := by
      rw [hTd]; field_simp; ring
    have h1 : |val c / val s - T| * |val s| ≤ 2 / 2 ^ 31 * |T| * |S| := by
      rw [← abs_mul, e]
      refine (abs_sub _ _).trans ?_
      have h2 := mul_le_mul_of_nonneg_left hs (abs_nonneg T)
      rw [← abs_mul] at h2
      rw [hST] at hc
      linarith only [hc, h2]
    have h3 : |val c / val s - T| * ((1 - 1 / 2 ^ 31) * |S|) ≤ 2 / 2 ^ 31 * |T| * |S| :=
      (mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)).trans h1
    have h4 : |val c / val s - T| * (1 - 1 / 2 ^ 31) ≤ 2 / 2 ^ 31 * |T| := by
      refine le_of_mul_le_mul_right ?_ hS0
      rw [mul_assoc]; exact h3
    linarith only [h4, abs_nonneg T, abs_nonneg (val c / val s - T)]
  refine ⟨fq, ?_, hT150, hT30⟩
  have hsc : |val c / val s| ≤ |T| + |val c / val s - T| := by
    have := abs_sub_abs_le_abs_sub (val c / val s) T; linarith only [this]
  have := abs_sub_le (val q) (val c / val s) T
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 200 = 2 * 2 ^ (-201 : ℤ) by norm_num]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num)
  change |val q - val c / val s| ≤ 2 * u * |val c / val s| + 2 * η at eq
  rw [hu] at eq
  have e200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 170 * |T| := by
    have := mul_le_mul_of_nonneg_left hT30 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 170)
    have e : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 170 * (1 / 2 ^ 30) := by norm_num
    linarith only [this, e]
  linarith only [this, eq, hη, hsc, hd, e200, abs_nonneg T]

/-! ## The last rounding -/

private theorem wMax_spec : Fin64 (ExecFloat.Binary.ofNatBits wMax : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wMax : Binary64) = 2 ^ 128 - 2 ^ 104 := by
  obtain ⟨f, v⟩ := of_decodes (w := wMax) (q := 2 ^ 128 - 2 ^ 104) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

/-- A quotient within `2^-26` of `F`: within an ulp, or the infinity where an ulp more is beyond the
largest finite binary32. -/
theorem lastM_spec {q : Binary64} {F : ℝ} (hq : Fin64 q) (h : |val q - F| ≤ 1 / 2 ^ 26 * |F|)
    (hF : 1 / 2 ^ 30 ≤ |F|) : Mathri.Complex.Close32 (lastM q) F 0 := by
  have hF0 : 0 < |F| := lt_of_lt_of_le (by positivity) hF
  have hsm : 1 / 2 ^ 26 * |F| ≤ 1 / 2 ^ 25 * |F| := mul_le_mul_of_nonneg_right (by norm_num) hF0.le
  have mag : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits q % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hw : (BitVec.ofNat 64 wMax).toNat = wMax := by decide
  obtain ⟨-, vm⟩ := wMax_spec
  have habs : |val q| = Mathri.F64.wordVal (ExecFloat.Binary.toNatBits q % 2 ^ 63) := by
    rw [← Mathri.F64.val_abs hq, Mathri.F64.val_eq_wordVal (Mathri.F64.abs_fin hq),
      Mathri.F64.toNatBits_abs64]
    rw [Mathri.F64.toNatBits_abs64]; omega
  have hmv : Mathri.F64.wordVal wMax = 2 ^ 128 - 2 ^ 104 := by
    unfold Mathri.F64.wordVal Mathri.F64.wordAbs wMax
    rw [ite_eq_right (by norm_num)]; norm_num
  unfold Mathri.Complex.Close32 lastM
  rw [mag, hw]
  split_ifs with hb
  · right
    have h1 : 2 ^ 128 - 2 ^ 104 < |val q| := by
      rw [habs, ← hmv]; exact Mathri.F64.wordVal_lt hb
    have h2 : (2 : ℝ) ^ 127 < |F| := by
      have := abs_sub_abs_le_abs_sub (val q) F
      have e : (2 : ℝ) ^ 127 * (1 + 1 / 2 ^ 26) ≤ 2 ^ 128 - 2 ^ 104 := by norm_num
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 26)
      linarith only [this, e, h1, h, abs_sub_abs_le_abs_sub (val q) F]
    have hu : (2 : ℝ) ^ (104 : ℤ) ≤ F32.ulp F := by
      have := F32.ulp_ge_pow (v := F) (E := 127) (by
        rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_num]; exact h2.le)
      simpa only [show (127 : ℤ) - 23 = 104 by norm_num] using this
    refine ⟨?_, ?_⟩
    swap
    · rw [zpow_zero, one_mul]; unfold Mathri.Complex.max32
      have h3 := abs_sub_abs_le_abs_sub (val q) F
      have h4 : (340282346638528859811704183484516925440 : ℝ) < |F| + 2 ^ 104 := by
        rw [show (340282346638528859811704183484516925440 : ℝ) = 2 ^ 128 - 2 ^ 104 by norm_num]
        by_contra hc
        have hF128 : |F| ≤ 2 ^ 128 := by
          have e : (2 : ℝ) ^ 128 - 2 ^ 104 - 2 ^ 104 ≤ 2 ^ 128 := by norm_num
          linarith only [hc, e]
        have e : 1 / 2 ^ 26 * (2 : ℝ) ^ 128 < 2 ^ 104 := by norm_num
        have := mul_le_mul_of_nonneg_left hF128 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 26)
        linarith only [hc, h3, h1, h, this, e]
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num] at hu
      linarith only [h4, hu]
    · have hsign : (F < 0 ↔ val q < 0) := by
        have h5 := abs_le.1 h
        have e : 1 / 2 ^ 26 * |F| < |F| := by
          have := mul_lt_mul_of_pos_right (show (1 : ℝ) / 2 ^ 26 < 1 by norm_num) hF0
          rwa [one_mul] at this
        rcases lt_or_gt_of_ne (abs_pos.1 hF0) with hn | hp
        · rw [abs_of_neg hn] at h5 e
          exact ⟨fun _ => by linarith only [h5.2, e], fun _ => hn⟩
        · rw [abs_of_pos hp] at h5 e
          refine ⟨fun h => absurd hp (not_lt.2 h.le), fun h => ?_⟩
          linarith only [h, h5.1, e]
      have hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) >>> 32).setWidth 32 &&&
          0x80000000#32 = (if F < 0 then 0x80000000#32 else 0#32) := by
        have hsgn := F64.val_word_sign q hq
        have hq0 : val q ≠ 0 := by
          intro e; rw [e, abs_zero] at h1; norm_num at h1
        have hlt : ExecFloat.Binary.toNatBits q < 2 ^ 64 := toNatBits_lt64 _
        have hneg : val q < 0 ↔ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits q := by
          constructor
          · intro hv
            by_contra hc
            exact absurd hv (not_lt.2 (hsgn.1 (by omega)))
          · intro hc
            exact lt_of_le_of_ne (hsgn.2.1 hc) hq0
        have key : ∀ b : BitVec 64, (b >>> 32).setWidth 32 &&& 0x80000000#32 =
            if 2 ^ 63 ≤ b.toNat then 0x80000000#32 else 0#32 := by
          intro b
          have hb := b.isLt
          have e : ((b >>> 32).setWidth 32).toNat = b.toNat / 2 ^ 32 := by
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            omega
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, e, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
            Nat.testBit_eq_decide_div_mod_eq]
          split_ifs with h
          · rw [show b.toNat / 2 ^ 32 / 2 ^ 31 % 2 = 1 by omega]; rfl
          · rw [show b.toNat / 2 ^ 32 / 2 ^ 31 % 2 = 0 by omega]; rfl
        rw [key, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact ite_cond_congr (propext (hneg.symm.trans hsign.symm))
      rw [hs]
      unfold Mathri.Complex.infOf32
      split_ifs <;> rfl
  · left
    have h1 : |val q| ≤ 2 ^ 128 - 2 ^ 104 := by
      rw [habs, ← hmv]; exact Mathri.F64.wordVal_le (not_lt.1 hb)
    obtain ⟨f, e⟩ := rndW_faithful_max hq (le_trans h1 (by norm_num)) (h.trans hsm)
    exact ⟨f, by rw [zpow_zero, one_mul]; exact e⟩

end Mathri.Special.Cotpi.F32.Any
