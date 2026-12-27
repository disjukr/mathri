/-
The product of a double-double arc by `1/π` in every rounding mode, and the two endings of the
result, for the binary64 `atanpi`, `asinpi`, `acospi` and `atan2pi`:

* `ivMul_spec`: from `h + l` within `11·2^-66` of `R` comes a double-double within `122·2^-69` of
  `R/π`;
* `iv_fix`: `Mathri.F64.fixDD` of it is within an ulp of `R/π` in the directed modes;
* `iv_ziv`: `Mathri.F64.zivDD` of it is NaN or `R/π` rounded in the mode.
-/
module

public import Mathri.F64.ModeOut
public import Mathri.F64.ModeDD
public import Mathri.IR.Mode64
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The high word of `1/π`. -/
def wIvH : Nat := 0x3fd45f306dc9c883

/-- The low word of `1/π`. -/
def wIvL : Nat := 0xbc76b01ec5417056

/-- `(p, s)` close to `(h + l)/π`. -/
noncomputable def ivMul (m : Mode) (h l : Binary64) : Binary64 × Binary64 :=
  let p := ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wIvH) m
  (p, ExecFloat.Binary.add (ExecFloat.Binary.fma h (ExecFloat.Binary.ofNatBits wIvH) (-p) m)
    (ExecFloat.Binary.fma h (ExecFloat.Binary.ofNatBits wIvL)
      (ExecFloat.Binary.mul l (ExecFloat.Binary.ofNatBits wIvH) m) m) m)

/-- `ivMul`, on `[l, h, …]`. -/
def ivMulIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "(h + l)/pi as p + s, 1/pi in two words.") <|
    .let_ "p" (.mul64 (v# 1) (.f64 0x3fd45f306dc9c883))
  (.tcons (v# 0) (.tcons
    (.add64 (.fma64 (v# 2) (.f64 0x3fd45f306dc9c883) (.neg64 (v# 0)))
      (.fma64 (v# 2) (.f64 0xbc76b01ec5417056) (.mul64 (v# 1) (.f64 0x3fd45f306dc9c883))))
    .tnil))

theorem ivMulIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (h l : Binary64)
    (ρ : Env Γ) :
    ivMulIR.evalM m pool (.cons l (.cons h ρ)) = ((ivMul m h l).1, (ivMul m h l).2, ()) := by
  simp only [ivMulIR, Exp.evalM, Env.get, ivMul]
  rfl

private theorem iv_const : Fin64 (ExecFloat.Binary.ofNatBits wIvH) ∧
    val (ExecFloat.Binary.ofNatBits wIvH : Binary64) = 5734161139222659 / 2 ^ 54 ∧
    Fin64 (ExecFloat.Binary.ofNatBits wIvL) ∧
    val (ExecFloat.Binary.ofNatBits wIvL : Binary64) = -3193047846271019 / 2 ^ 107 := by
  have a := of_decodes (w := wIvH) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  have b := of_decodes (w := wIvL) (q := -3193047846271019 / 2 ^ 107) (by decide +kernel)
  exact ⟨a.1, by rw [a.2]; push_cast; ring, b.1, by rw [b.2]; push_cast; ring⟩

/-- The two words are `1/π` within `2^-100`. -/
private theorem iv_close :
    |5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - 1 / π| ≤ 1 / 2 ^ 100 := by
  have h1 : (Mathri.Real.piLo270 : ℝ) < π := Mathri.Real.piLo270_lt
  have h2 := Mathri.Real.lt_piHi270
  have hp : 0 < π := pi_pos
  unfold Mathri.Real.piLo270 at h1
  unfold Mathri.Real.piHi270 at h2
  push_cast at h1 h2
  have e : (5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - 1 / π : ℝ) =
      ((5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107) * π - 1) / π := by field_simp
  rw [e, abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
  norm_num at h1 h2 ⊢
  constructor <;> linarith only [h1, h2]

private theorem iv_pi : 318 / 1000 ≤ 1 / π ∧ 1 / π ≤ 319 / 1000 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have hp : 0 < π := pi_pos
  constructor
  · rw [le_div_iff₀ hp]; linarith only [h2]
  · rw [div_le_iff₀ hp]; linarith only [h1]

/-- **The product by `1/π`** in any mode. -/
theorem ivMul_spec (m : Mode) {h l : Binary64} {R : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (e : |val h + val l - R| ≤ 11 / 2 ^ 66 * |R|) (el : |val l| ≤ |R| / 2 ^ 14)
    (lo : 1 / 2 ^ 892 ≤ |R|) (hi : |R| ≤ 4) :
    Fin64 (ivMul m h l).1 ∧ Fin64 (ivMul m h l).2 ∧
      |val (ivMul m h l).1 + val (ivMul m h l).2 - R / π| ≤ 122 / 2 ^ 69 * |R / π| ∧
      |val (ivMul m h l).2| ≤ |R / π| / 2 ^ 12 ∧ 1 / 2 ^ 894 ≤ |R / π| ∧ |R / π| ≤ 2 := by
  obtain ⟨f1, v1, f2, v2⟩ := iv_const
  have cl := iv_close
  obtain ⟨q1, q2⟩ := iv_pi
  have R0 : 0 < |R| := lt_of_lt_of_le (by positivity) lo
  have big : (2 : ℝ) ^ 10 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 10 = 2 ^ (10 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have u53 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have eta : 2 * η ≤ |R| / 2 ^ 150 := by
    have h1 : 2 * η ≤ 1 / 2 ^ 892 / 2 ^ 150 := by unfold η; norm_num
    exact h1.trans (by gcongr)
  have hH : |val h| ≤ |R| * (1001 / 1000) := by
    have a := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [abs_neg, sub_neg_eq_add] at a
    have b := abs_sub_abs_le_abs_sub (val h + val l) R
    linarith only [a, b, e, el, R0]
  unfold ivMul
  dsimp only
  generalize (ExecFloat.Binary.ofNatBits wIvH : Binary64) = C at f1 v1 ⊢
  generalize (ExecFloat.Binary.ofNatBits wIvL : Binary64) = D at f2 v2 ⊢
  have C0 : (0 : ℝ) ≤ val C := by rw [v1]; positivity
  have C1 : val C ≤ 319 / 1000 := by rw [v1]; norm_num
  have aD : |val D| ≤ 1 / 2 ^ 55 := by rw [v2, abs_le]; constructor <;> norm_num
  have bHC : |val h * val C| ≤ |R| * (32 / 100) := by
    rw [abs_mul, abs_of_nonneg C0]
    have := mul_le_mul hH C1 C0 (by positivity)
    linarith only [this, R0]
  have s4 : |R| * (32 / 100) ≤ 2 := by linarith only [hi]
  obtain ⟨fp, ep⟩ := mulM_err m fh f1 (bHC.trans (s4.trans (le_trans (by norm_num) big)))
  rw [u53] at ep
  generalize ExecFloat.Binary.mul h C m = p at fp ep ⊢
  have rem : |val h * val C + val (-p)| ≤ |R| / 2 ^ 53 := by
    rw [val_neg fp, ← sub_eq_add_neg, abs_sub_comm]
    linarith only [ep, bHC, eta, R0]
  have bp : |val p| ≤ |R| * (33 / 100) := by
    have := abs_sub_abs_le_abs_sub (val p) (val h * val C)
    linarith only [this, ep, bHC, eta, R0]
  obtain ⟨fpe, vpe⟩ := fmaM_val m fh f1 (neg_fin fp) (rem.trans (by
    have : |R| / 2 ^ 53 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith only [hi]
    exact this.trans (le_trans (by norm_num) big)))
  have epe := roundAtM_err m (val h * val C + val (-p))
  rw [← vpe, u53] at epe
  generalize ExecFloat.Binary.fma h C (-p) m = pe at fpe epe ⊢
  have bLC : |val l * val C| ≤ |R| / 2 ^ 14 * (32 / 100) := by
    rw [abs_mul, abs_of_nonneg C0]
    exact mul_le_mul el (C1.trans (by norm_num)) C0 (by positivity)
  obtain ⟨fc, ec⟩ := mulM_err m fl f1 (bLC.trans (le_trans (by
    have : |R| / 2 ^ 14 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith only [hi]
    have := mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 32 / 100)
    linarith only [this] : |R| / 2 ^ 14 * (32 / 100) ≤ 2) (le_trans (by norm_num) big)))
  rw [u53] at ec
  generalize ExecFloat.Binary.mul l C m = c at fc ec ⊢
  have bc : |val c| ≤ |R| / 2 ^ 14 * (33 / 100) := by
    have := abs_sub_abs_le_abs_sub (val c) (val l * val C)
    linarith only [this, ec, bLC, eta, R0]
  have bHD : |val h * val D| ≤ |R| / 2 ^ 54 := by
    rw [abs_mul]
    have := mul_le_mul hH aD (abs_nonneg _) (by positivity)
    linarith only [this, R0]
  have bt : |val h * val D + val c| ≤ |R| / 2 ^ 14 * (331 / 1000) := by
    exact (abs_add_le _ _).trans (by linarith only [bHD, bc, R0])
  have s1 : |R| / 2 ^ 14 * (331 / 1000) ≤ 2 := by
    have : |R| / 2 ^ 14 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith only [hi]
    linarith only [this]
  obtain ⟨ft, vt⟩ := fmaM_val m fh f2 fc (bt.trans (s1.trans (le_trans (by norm_num) big)))
  have et := roundAtM_err m (val h * val D + val c)
  rw [← vt, u53] at et
  generalize ExecFloat.Binary.fma h D c m = t at ft et ⊢
  have bpe : |val pe| ≤ |R| / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (val pe) (val h * val C + val (-p))
    linarith only [this, epe, rem, eta, R0]
  have btv : |val t| ≤ |R| / 2 ^ 14 * (332 / 1000) := by
    have := abs_sub_abs_le_abs_sub (val t) (val h * val D + val c)
    linarith only [this, et, bt, eta, R0]
  have bsum : |val pe + val t| ≤ |R| / 2 ^ 14 * (333 / 1000) :=
    (abs_add_le _ _).trans (by linarith only [bpe, btv, R0])
  obtain ⟨fs, es⟩ := addM_err m fpe ft (bsum.trans (le_trans (by
    have : |R| / 2 ^ 14 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith only [hi]
    linarith only [this] : |R| / 2 ^ 14 * (333 / 1000) ≤ 2) (le_trans (by norm_num) big)))
  rw [u53] at es
  generalize ExecFloat.Binary.add pe t m = s at fs es ⊢
  have bs : |val s| ≤ |R| / 2 ^ 14 * (334 / 1000) := by
    have := abs_sub_abs_le_abs_sub (val s) (val pe + val t)
    linarith only [this, es, bsum, eta, R0]
  -- the sum of the errors
  have eR : R / π = R * (1 / π) := by ring
  have aR : |R / π| = |R| * (1 / π) := by rw [eR, abs_mul, abs_of_pos (one_div_pos.2 pi_pos)]
  have lowR : |R| * (318 / 1000) ≤ |R / π| := by
    rw [aR]; exact mul_le_mul_of_nonneg_left q1 (abs_nonneg _)
  have upR : |R / π| ≤ |R| * (319 / 1000) := by
    rw [aR]; exact mul_le_mul_of_nonneg_left q2 (abs_nonneg _)
  have c1 : |val h * (val C + val D - 1 / π)| ≤ |R| / 2 ^ 99 := by
    rw [abs_mul]
    have c' : |val C + val D - 1 / π| ≤ 1 / 2 ^ 100 := by rw [v1, v2]; exact cl
    have := mul_le_mul hH c' (abs_nonneg _) (by positivity)
    linarith only [this, R0]
  have c2 : |(val h + val l - R) * (1 / π)| ≤ 11 / 2 ^ 66 * |R / π| := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 pi_pos), aR, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right e (one_div_pos.2 pi_pos).le
  have c3 : |val l * (val C - 1 / π)| ≤ |R| / 2 ^ 68 := by
    rw [abs_mul]
    have : |val C - 1 / π| ≤ 1 / 2 ^ 54 := by
      have a := abs_le.1 cl
      have b := abs_le.1 aD
      rw [v2] at b
      rw [v1, abs_le]
      constructor <;> linarith only [a.1, a.2, b.1, b.2]
    have := mul_le_mul el this (abs_nonneg _) (by positivity)
    linarith only [this, R0]
  have dec : val p + val s - R / π =
      (val s - (val pe + val t)) + (val pe - (val h * val C + val (-p))) +
      (val t - (val h * val D + val c)) + (val c - val l * val C) +
      val h * (val C + val D - 1 / π) + val l * (val C - 1 / π) +
      (val h + val l - R) * (1 / π) := by
    rw [val_neg fp, eR]; ring
  have r1 : |val s - (val pe + val t)| ≤ |R| / 2 ^ 14 * (334 / 1000) / 2 ^ 52 := by
    linarith only [es, bsum, eta, R0]
  have r2 : |val pe - (val h * val C + val (-p))| ≤ |R| / 2 ^ 100 := by
    linarith only [epe, rem, eta, R0]
  have r3 : |val t - (val h * val D + val c)| ≤ |R| / 2 ^ 14 * (332 / 1000) / 2 ^ 52 := by
    linarith only [et, bt, eta, R0]
  have r4 : |val c - val l * val C| ≤ |R| / 2 ^ 14 * (321 / 1000) / 2 ^ 52 := by
    linarith only [ec, bLC, eta, R0]
  refine ⟨fp, fs, ?_, ?_, ?_, ?_⟩
  · have t1 := abs_le.1 r1
    have t2 := abs_le.1 r2
    have t3 := abs_le.1 r3
    have t4 := abs_le.1 r4
    have t5 := abs_le.1 c1
    have t6 := abs_le.1 c3
    have t7 := abs_le.1 c2
    rw [abs_le, dec]
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2,
      t6.1, t6.2, t7.1, t7.2, lowR, R0]
  · linarith only [bs, lowR, R0]
  · have t : (1 : ℝ) / 2 ^ 894 = 1 / 2 ^ 892 / 4 := by norm_num
    linarith only [lowR, lo, t, R0]
  · linarith only [upR, hi]

/-- The width of the rounding test, `5·2^-64`. -/
def wIvE : Nat := 0x3c14000000000000

/-- **The faithful ending** of a double-double of `v`. -/
theorem iv_fix {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {p s : Binary64}
    {v : ℝ} (fp : Fin64 p) (fs : Fin64 s) (e : |val p + val s - v| ≤ 122 / 2 ^ 69 * |v|)
    (es : |val s| ≤ |v| / 2 ^ 12) (v0 : 1 / 2 ^ 900 ≤ |v|) (v1 : |v| ≤ 2) :
    Fin64 (fixDD m p s) ∧ |val (fixDD m p s) - v| ≤ ulp v := by
  have t1 := abs_sub_abs_le_abs_sub v (val p + val s)
  have t2 := abs_sub_abs_le_abs_sub (val p + val s) v
  have t3 := abs_add_le (val p) (val s)
  have t4 := abs_sub_abs_le_abs_sub (val p) (-val s)
  rw [abs_sub_comm] at t1
  rw [abs_neg, sub_neg_eq_add] at t4
  have V0 : 0 ≤ |v| := abs_nonneg _
  have hlo : |v| / 2 ≤ |val p| := by linarith only [t1, t3, e, es, V0]
  have hhi : |val p| ≤ |v| * 2 := by linarith only [t2, t4, e, es, V0]
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 901 := by norm_num
  have big : (8 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have half : (1 : ℝ) / 2 ^ 901 = 1 / 2 ^ 900 / 2 := by norm_num
  exact fixDD_faithful hm fp fs (small.trans (by linarith only [hlo, v0, half]))
    ((hhi.trans (by linarith only [v1])).trans big) (by linarith only [es, hlo, V0])
    (small.trans (le_trans (by norm_num) v0))
    (e.trans (mul_le_mul_of_nonneg_right (by norm_num) V0))

/-- **The rounded ending** of a double-double of `v`. -/
theorem iv_ziv (m : Mode) {p s : Binary64} {v : ℝ} (fp : Fin64 p) (fs : Fin64 s)
    (e : |val p + val s - v| ≤ 122 / 2 ^ 69 * |v|) (es : |val s| ≤ |v| / 2 ^ 12)
    (v0 : 1 / 2 ^ 900 ≤ |v|) (v1 : |v| ≤ 2) :
    zivDD m (ExecFloat.Binary.ofNatBits wIvE) p s =
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m v (zivDD m (ExecFloat.Binary.ofNatBits wIvE) p s) := by
  obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wIvE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wIvE : Binary64) = 5 / 2 ^ 64 := by
    have := of_decodes (w := wIvE) (q := 5 / 2 ^ 64) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  exact zivDD_spec m fp fs fE vE (by norm_num) (B := 122 / 2 ^ 69) (by norm_num) (by norm_num) e
    (es.trans (by linarith only [abs_nonneg v])) (le_trans (by norm_num) v0)
    (v1.trans (by norm_num))

end Mathri.Atanpi.F64.AnyMode
