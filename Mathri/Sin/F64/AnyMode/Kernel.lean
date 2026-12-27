/-
The kernel of `Mathri.Sin.F64.CR.QuickKernel` with every operation in the rounding mode `m`: `(h, l)` with
`h + l` within `336·2^-69 ≈ 2^-60.6` of `sin(a + rh + rl)`, relatively (`an_rel`), in every mode. From there
one last step gives a faithful result (`Mathri.F64.fixDD`), or the rounded one unless a rounding test fails.

TwoProd is exact in every mode. Of Fast2Sum only the first difference is: `he` is the error of `h` rounded
once, and stays far below the error of the tail. The bounds count two roundings of each `x·y + z`, and hold
without FMA too (`f = false`: `Mathri.F64.maM`, `Mathri.F64.peM`).
-/
module

public import Mathri.Sin.F64.AnyMode.Real
public import Mathri.Sin.F64.CR.QuickKernel
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F64.ModeDD
public import Mathri.F64.ProdM
import Mathri.F64.Err
import Mathri.Sin.F64.Kernel
import Mathri.Sin.F64.Core

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `qkPoly` in the mode `m`, with FMA (`f`) or without: `(v, c)`. -/
def anPoly (m : Mode) (f : Bool) (r rl : Binary64) : Binary64 × Binary64 :=
  let z := ExecFloat.Binary.mul r r m
  let r3 := ExecFloat.Binary.mul r z m
  let z4 := ExecFloat.Binary.mul z z m
  (maM m f r3 (maM m f z (maM m f z (ExecFloat.Binary.ofNatBits wS3) (ExecFloat.Binary.ofNatBits wS2))
      (ExecFloat.Binary.ofNatBits wS1)) rl,
    ExecFloat.Binary.mul z (maM m f z4 (ExecFloat.Binary.ofNatBits wqC6)
      (maM m f z (ExecFloat.Binary.ofNatBits wqC4) (ExecFloat.Binary.ofNatBits wNH))) m)

/-- `qkSide` in the mode `m`, with FMA (`f`) or without: `(h, l)`. -/
def anSide (m : Mode) (f : Bool) (sh sl ch cl rh v c : Binary64) : Binary64 × Binary64 :=
  let p := ExecFloat.Binary.mul ch rh m
  let pe := peM m f ch rh p
  let h := ExecFloat.Binary.add sh p m
  let he := ExecFloat.Binary.add (ExecFloat.Binary.sub sh h m) p m
  (h, maM m f ch v (maM m f sh c
    (ExecFloat.Binary.add (ExecFloat.Binary.add he sl m) (maM m f cl rh pe) m)))

theorem weakenM {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) :
    |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
  have h1 : 2 * η ≤ 1 / 2 ^ 200 := by unfold η; norm_num
  rw [u_eq] at h; linarith only [h, h1]

/-- `maM_err` in the form of `qkM_real`. -/
theorem maM_weak (m : Mode) (f : Bool) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hs : 4 * (A * B) + C ≤ 2 ^ 63) :
    Fin64 (maM m f a b c) ∧
      |val (maM m f a b c) - (val a * val b + val c)| ≤
        1 / 4503599627370496 * |val a * val b + val c| +
          1001 / 1000 * (1 / 4503599627370496) * |val a * val b| + 1 / 2 ^ 200 ∧
      |val (maM m f a b c)| ≤ 2 * (A * B + C) + 1 := by
  obtain ⟨g, e, b⟩ := maM_err m f fa fb fc hA hB hC hs
  refine ⟨g, e.trans ?_, b⟩
  have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  linarith only [this]

/-- **The polynomials**, for `r` within `1.5·2^-52` of `ρ`. -/
theorem anPoly_spec (m : Mode) (f : Bool) {r rl : Binary64} {ρ : ℝ} (fr : Fin64 r) (frl : Fin64 rl)
    (hρ1 : |ρ| ≤ 1 / 81) (hl : |val rl| ≤ 1)
    (hr : |val r - ρ| ≤ 3 / 2 * (1 / 4503599627370496) * |ρ| + 1 / 2 ^ 190) :
    Fin64 (anPoly m f r rl).1 ∧ Fin64 (anPoly m f r rl).2 ∧
      |val (anPoly m f r rl).2 - (Real.cos ρ - 1)| ≤
        18 / 5 * (1 / 4503599627370496) * (ρ * ρ) + 1 / 2 ^ 180 ∧
      |val (anPoly m f r rl).2| ≤ 5001 / 10000 * (ρ * ρ) + 1 / 2 ^ 180 ∧
      |val (anPoly m f r rl).1 - (Real.sin ρ - ρ + val rl)| ≤
        1 / 4503599627370496 * (19 / 10 * (|ρ| * (ρ * ρ)) + |val rl|) + 1 / 2 ^ 180 ∧
      |val (anPoly m f r rl).1| ≤
        1669 / 10000 * (|ρ| * (ρ * ρ)) + (1 + 1 / 2 ^ 49) * |val rl| + 1 / 2 ^ 180 := by
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, ⟨fS3, vS3⟩, -, -⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fNH, vNH⟩⟩ := d1PHF_consts
  obtain ⟨⟨fC4, vC4⟩, ⟨fC6, vC6⟩⟩ := qk_coeffs
  replace vNH : val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 := by rw [vNH]; norm_num
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have br : |val r| ≤ 1 := by
    have := abs_le_of_sub hr; linarith only [this, hρ1]
  have e1 : (d1S1 : ℝ) = qkS3 := by unfold d1S1 qkS3; push_cast; norm_num
  have e2 : (d1S2 : ℝ) = qkS5 := by unfold d1S2 qkS5; push_cast; norm_num
  have e3 : (d1S3 : ℝ) = qkS7 := by unfold d1S3 qkS7; push_cast; norm_num
  rw [e1] at vS1; rw [e2] at vS2; rw [e3] at vS3
  have b1 : |val (ExecFloat.Binary.ofNatBits wS1 : Binary64)| ≤ 1 := by
    rw [vS1]; unfold qkS3; push_cast; norm_num [abs_le]
  have b2 : |val (ExecFloat.Binary.ofNatBits wS2 : Binary64)| ≤ 1 := by
    rw [vS2]; unfold qkS5; push_cast; norm_num [abs_le]
  have b3 : |val (ExecFloat.Binary.ofNatBits wS3 : Binary64)| ≤ 1 := by
    rw [vS3]; unfold qkS7; push_cast; norm_num [abs_le]
  have b4 : |val (ExecFloat.Binary.ofNatBits wqC4 : Binary64)| ≤ 1 := by
    rw [vC4]; unfold qkC4; push_cast; norm_num [abs_le]
  have b6 : |val (ExecFloat.Binary.ofNatBits wqC6 : Binary64)| ≤ 1 := by
    rw [vC6]; unfold qkC6; push_cast; norm_num [abs_le]
  have bN : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  obtain ⟨fz, ez, bz⟩ := rm_mul m fr fr br br (by norm_num)
  obtain ⟨f3, e3, g3⟩ := rm_mul m fr fz br bz (by norm_num)
  obtain ⟨f4, e4, g4⟩ := rm_mul m fz fz bz bz (by norm_num)
  obtain ⟨fp1, ep1, bp1⟩ := maM_weak m f fz fS3 fS2 bz b3 b2 (by norm_num)
  obtain ⟨fp2, ep2, bp2⟩ := maM_weak m f fz fp1 fS1 bz bp1 b1 (by norm_num)
  obtain ⟨fv, ev, -⟩ := maM_weak m f f3 fp2 frl g3 bp2 hl (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := maM_weak m f fz fC4 fNH bz b4 bN (by norm_num)
  obtain ⟨fq, eq, bq⟩ := maM_weak m f f4 fC6 fq1 g4 b6 bq1 (by norm_num)
  obtain ⟨fc, ec, -⟩ := rm_mul m fz fq bz bq (by norm_num)
  rw [vS3, vS2] at ep1; rw [vS1] at ep2; rw [vC4, vNH] at eq1; rw [vC6] at eq
  obtain ⟨c1, c2⟩ := qkM_c rfl h1 hr (weakenM ez) (weakenM e4) eq1 eq
    (weakenM ec)
  obtain ⟨v1, v2⟩ := qkM_v rfl h1 hr (weakenM ez) (weakenM e3) ep1 ep2
    ev
  exact ⟨fv, fc, c1, c2, v1, v2⟩

/-- `ch·rh` with its error, and `sh - RM(sh + ch·rh)` exactly. -/
private theorem an_eft (m : Mode) (f : Bool) {sh ch rh : Binary64} (fsh : Fin64 sh) (fch : Fin64 ch)
    (frh : Fin64 rh) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1) (hh : |val rh| ≤ 1 / 80)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|) :
    (Fin64 (peM m f ch rh (ExecFloat.Binary.mul ch rh m)) ∧
      val (peM m f ch rh (ExecFloat.Binary.mul ch rh m)) =
        val ch * val rh - val (ExecFloat.Binary.mul ch rh m)) ∧
      val (ExecFloat.Binary.sub sh (ExecFloat.Binary.add sh (ExecFloat.Binary.mul ch rh m) m) m) =
        val sh - val (ExecFloat.Binary.add sh (ExecFloat.Binary.mul ch rh m) m) := by
  have h64 : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hchrh : |val ch * val rh| ≤ 1 / 80 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans hh
  obtain ⟨fp, vp⟩ := mulM_spec m fch frh (by linarith only [hchrh, h64])
  have ep := weakenM (by rw [vp]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.mul ch rh m) - val ch * val rh| ≤ _)
  set p := ExecFloat.Binary.mul ch rh m
  have bp : |val p| ≤ 1 / 64 := by have := abs_le_of_sub ep; linarith only [this, hchrh]
  constructor
  · have one : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have low : ∀ {x : ℝ}, 1 / 2 ^ 200 ≤ |x| → (2 : ℝ) ^ (-484 : ℤ) ≤ |x| := fun h =>
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-484 : ℤ) ≤ -200)).trans
        (le_trans (by norm_num) h)
    exact (peM_spec m f fch frh (hch0.imp_right fun h => low (le_trans (by norm_num) h)) (hCH.trans one)
      (hrh0.imp_right low) (hh.trans (by linarith only [one]))).2
  · obtain ⟨fs, vs⟩ := addM_spec m fsh fp (by
      have := abs_add_le (val sh) (val p); linarith only [this, hSH, bp, h64])
    have hs := weakenM (by rw [vs]; exact roundAtM_err m _ :
      |val (ExecFloat.Binary.add sh p m) - (val sh + val p)| ≤ _)
    have t := abs_add_le (val sh) (val p)
    have bs := abs_le_of_sub hs
    refine (subM_exact m fsh fs ?_ ?_).2
    · have := abs_sub (val sh) (val (ExecFloat.Binary.add sh p m))
      linarith only [this, bs, t, hSH, bp, h64]
    · rw [vs]
      rcases hsh0 with h0 | h1
      · rw [h0, zero_add, roundAtM_of_onGrid m (onGrid_val fp), zero_sub]
        exact onGrid_neg (onGrid_val fp)
      · refine f2s_first_onGrid m (onGrid_val fsh) (onGrid_val fp) (bp.trans h1) (le_trans ?_ h1)
        exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -6)).trans (by norm_num)

/-- **One row of the kernel** (`qkM_real`). -/
theorem anSide_spec (m : Mode) (f : Bool) {sh sl ch cl rh v c : Binary64} {S C ρ L : ℝ}
    (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl) (frh : Fin64 rh)
    (fv : Fin64 v) (fc : Fin64 c)
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (htS : |val sh + val sl - S| ≤ 1 / 2 ^ 100 * |S|) (htC : |val ch + val cl - C| ≤ 1 / 2 ^ 100)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hρ : ρ = val rh + L) (hρ1 : |ρ| ≤ 1 / 81) (hL : |L| ≤ 1 / 2)
    (hc : |val c - (Real.cos ρ - 1)| ≤ 18 / 5 * (1 / 4503599627370496) * (ρ * ρ) + 1 / 2 ^ 180)
    (hcb : |val c| ≤ 5001 / 10000 * (ρ * ρ) + 1 / 2 ^ 180)
    (hv : |val v - (Real.sin ρ - ρ + L)| ≤
      1 / 4503599627370496 * (19 / 10 * (|ρ| * (ρ * ρ)) + |L|) + 1 / 2 ^ 180)
    (hvb : |val v| ≤ 1669 / 10000 * (|ρ| * (ρ * ρ)) + (1 + 1 / 2 ^ 49) * |L| + 1 / 2 ^ 180) :
    Fin64 (anSide m f sh sl ch cl rh v c).1 ∧ Fin64 (anSide m f sh sl ch cl rh v c).2 ∧
      |val (anSide m f sh sl ch cl rh v c).1 + val (anSide m f sh sl ch cl rh v c).2 -
          (S * Real.cos ρ + C * Real.sin ρ)| ≤
        1 / 4503599627370496 * (614 / 100 * (|S| * (ρ * ρ)) + 258 / 100 * (|ρ| * (ρ * ρ)) +
          511 / 100 * |L|) + 1 / 2 ^ 94 * (|S| + |ρ|) + 1 / 2 ^ 170 ∧
      |val (anSide m f sh sl ch cl rh v c).2| ≤ 502 / 1000 * (|S| * (ρ * ρ)) +
        168 / 1000 * (|ρ| * (ρ * ρ)) + 101 / 100 * |L| + 1 / 2 ^ 45 * (|S| + |ρ|) + 1 / 2 ^ 170 := by
  obtain ⟨⟨fpe, hpe⟩, hd⟩ := an_eft m f fsh fch frh hSH hCH hh hch0 hrh0 hsh0
  dsimp only [anSide]
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg ρ
  have hP1 : |ρ| * (ρ * ρ) ≤ 1 := by
    have := mul_le_mul hρ1 h1 hX0 (by norm_num); linarith only [this]
  have brh : |val rh| ≤ 1 := hh.trans (by norm_num)
  have bsl : |val sl| ≤ 1 := by linarith only [hSL, hSH]
  have bcl : |val cl| ≤ 1 := hCL.trans (by norm_num)
  have bv : |val v| ≤ 1 := by linarith only [hvb, hP1, hL]
  have bc : |val c| ≤ 1 := by linarith only [hcb, h1]
  obtain ⟨fp, ep, bp⟩ := rm_mul m fch frh hCH brh (by norm_num)
  set p := ExecFloat.Binary.mul ch rh m
  have bpe : |val (peM m f ch rh p)| ≤ 4 := by
    rw [hpe]
    refine (abs_sub _ _).trans ((add_le_add (pm hCH brh) bp).trans (by norm_num))
  obtain ⟨fs0, es0, bs0⟩ := rm_add m fsh fp hSH bp (by norm_num)
  obtain ⟨fd, -⟩ := subM_spec m fsh fs0
    (((abs_sub _ _).trans (add_le_add hSH bs0)).trans (le_trans (by norm_num) two64_le))
  have bd : |val (ExecFloat.Binary.sub sh (ExecFloat.Binary.add sh p m) m)| ≤ 10 := by
    rw [hd]; exact ((abs_sub _ _).trans (add_le_add hSH bs0)).trans (by norm_num)
  obtain ⟨fse, ese, bse⟩ := rm_add m fd fp bd bp (by norm_num)
  rw [hd, show val sh - val (ExecFloat.Binary.add sh p m) + val p =
    val sh + val p - val (ExecFloat.Binary.add sh p m) by ring] at ese
  obtain ⟨fa1, ea1, ba1⟩ := rm_add m fse fsl bse bsl (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := maM_weak m f fcl frh fpe bcl brh bpe (by norm_num)
  obtain ⟨flo, elo, blo⟩ := rm_add m fa1 fa2 ba1 ba2 (by norm_num)
  obtain ⟨fm, em, bm⟩ := maM_weak m f fsh fc flo hSH bc blo (by norm_num)
  obtain ⟨fl, el, -⟩ := maM_weak m f fch fv fm hCH bv bm (by norm_num)
  exact ⟨fs0, fl, qkM_real hS hC hCH hSL hCL htS htC hρ rfl h1 hc hcb hv hvb (weakenM ep) hpe
    (weakenM es0) (weakenM ese) (weakenM ea1) ea2 (weakenM elo) em el⟩

/-- **The kernel's error, relative**: `h + l` within `336·2^-69` of `sin X`, for a reduction `ρ = rh + L`
within `8·2^-69·|sin X|` of the exact one and `|L| ≤ 2^-15·|sin X|`. -/
theorem an_rel {k : ℤ} {X r ρ L v l : ℝ}
    (hv : |v - (Real.sin (k * Real.pi / 128) * Real.cos ρ + Real.cos (k * Real.pi / 128) * Real.sin ρ)| ≤
      1 / 4503599627370496 * (614 / 100 * (|Real.sin (k * Real.pi / 128)| * (ρ * ρ)) +
        258 / 100 * (|ρ| * (ρ * ρ)) + 511 / 100 * |L|) +
        1 / 2 ^ 94 * (|Real.sin (k * Real.pi / 128)| + |ρ|) + 1 / 2 ^ 170)
    (hl : |l| ≤ 502 / 1000 * (|Real.sin (k * Real.pi / 128)| * (ρ * ρ)) +
      168 / 1000 * (|ρ| * (ρ * ρ)) + 101 / 100 * |L| +
        1 / 2 ^ 45 * (|Real.sin (k * Real.pi / 128)| + |ρ|) + 1 / 2 ^ 170)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (hρ1 : |ρ| ≤ 1 / 81)
    (hred : |ρ - r| ≤ 8 / 2 ^ 69 * |Real.sin X|) (hL : |L| ≤ 1 / 2 ^ 15 * |Real.sin X|)
    (hlow : 1 / 2 ^ 70 ≤ |Real.sin X|) :
    |v - Real.sin X| ≤ 336 / 2 ^ 69 * |Real.sin X| ∧ |l| ≤ 1 / 4000 * |Real.sin X| := by
  have hge := qk_sin_ge k hr
  rw [← hX] at hge
  set a := k * Real.pi / 128 with ha
  set s := Real.sin X with hs
  have hs0 := abs_nonneg s
  have hS : |Real.sin a| ≤ 2011 / 1000 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg, ← hX] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith only [h1, h2, hge, hs0]
  have hρb : |ρ| ≤ 1011 / 1000 * |s| := by
    have := abs_le_of_sub hred; linarith only [this, hge, hs0]
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg ρ
  have q1 : |Real.sin a| * (ρ * ρ) ≤ 2011 / 1000 * |s| * (1 / 6561) :=
    mul_le_mul hS h1 hX0 (by positivity)
  have q2 : |ρ| * (ρ * ρ) ≤ 1011 / 1000 * |s| * (1 / 6561) :=
    mul_le_mul hρb h1 hX0 (by positivity)
  have hsr : |Real.sin (a + ρ) - s| ≤ 8 / 2 ^ 69 * |s| := by
    have h := Real.abs_sin_sub_sin_le (a + ρ) (a + r)
    rw [← hX, show a + ρ - (a + r) = ρ - r by ring] at h
    exact h.trans hred
  constructor
  · rw [← Real.sin_add] at hv
    have e : v - s = (v - Real.sin (a + ρ)) + (Real.sin (a + ρ) - s) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [hv, hsr, q1, q2, hS, hρb, hL, hlow, hs0]
  · linarith only [hl, q1, q2, hS, hρb, hL, hlow, hs0]

end Mathri.Sin
