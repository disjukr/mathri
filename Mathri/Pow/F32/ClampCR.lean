/-
The correctly rounded binary32 `pow`, `powr` and `pown` with the clamped kernel of `Mathri.Pow.F32.ClampRed` in
front of a whole correctly rounded program, called cold: `powfCRc`, `powrfCRc`, `pownfCRc`, with FMA or without
(`nf`).

The kernel gives `2^t` rounded to binary32 and a word that is `0` where this is the correctly rounded result
(`cCR_spec`): the rounding test of `Mathri.Pow.F32.FastEnds` passes and `t` is not in the window of subnormal
results. Below the window the result is `0`; next to `2^128` the test tells which side of the overflow midpoint
`2^t` is on, and above it the rounding gives `+∞`.
-/
module

public import Mathri.Pow.F32.ClampFns
import Mathri.Pow.F32.FastEndsSpec
import Mathri.Pow.F32.CR.Fma.FastExp
import Mathri.Pow.F32.CR.Fma.FastGate
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.CR.Fma.FastRedN
import Mathri.Pow.F32.Shell
import Mathri.F32.EFT
import Mathri.F32.RoundNear
import Mathri.F32.EndsX
import Mathri.F32.Bits
import Mathri.F64.Cvt
import Mathri.F64.Err
import Mathri.Pow.F64.CR.SpecN
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F32.Clamp

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F32.Fast
open Mathri.F32 (wordOf)
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64 (argNames maIR maIR_eval)
open Mathri.Pow.F64.Lite (Poly)
open Mathri.Pow.F32.Fast.FRed (tC tC_ok)

set_option exponentiation.threshold 2000

/-! ## The kernel -/

/-- The length of the window of subnormal results, from `loS` on: `-151.5 ≤ t < -125`. -/
def szW : BitVec 64 := 3392#64

/-- `0` where `E` rounded is the result: the rounding test on `E`, and `t` outside the window. -/
def flagW (e t : Binary64) : BitVec 64 := fkFlagC e ||| (if rng loS szW t = true then 1#64 else 0#64)

/-- The kernel on `[kt, w, y, …]`: `2^t` rounded to binary32 with `t` clamped, and the flag of `flagW`. -/
def cCRIR (nf : Bool) (E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f32, .u64]) :=
  -- w2: [kt, w, y]; t: [w2, kt, w, y]
  .note (.rem "t = y*(kt + log2(1 + w)) = y*log2|x|") <|
  .let_ "w2" (.mul64 (v# 1) (v# 1))
  (.let_ "t" (.mul64 (v# 3) (maIR nf (v# 0) ((tC nf).QIR (v# 2) (v# 0))
    (maIR nf (v# 2) (.f64 Mathri.Pow.F64.Fs.wC1h) (v# 1))))
  -- th: [t, …]; tc: [th, t, …]; v: [tc, th, t, …]; n: [v, tc, …]
  (.note (.rem "tc: t clamped to [-155, 155], beyond which the rounding to binary32 gives inf or 0 all") <|
   .note (.rem "the same; so the exponential runs on every argument. v holds tc rounded to a multiple of 2^-7") <|
  .let_ "th" (.ite (.lt64 (v# 0) (.f64 wP155)) (v# 0) (.f64 wP155))
  (.let_ "tc" (.ite (.lt64 (v# 0) (.f64 wM155)) (.f64 wM155) (v# 0))
  (.let_ "v" (.add64 (v# 0) (.f64 wS))
  (.let_ "n" (.bits64 (v# 0))
  -- [E, T, r, n, v, tc, …]
  (expIR nf (tC nf) E
    (.note (.rem "res is the result unless E is next to a midpoint of binary32 or t is in") <|
     .note (.rem "[-151.5, -125), where the result is subnormal; then flag is not 0") <|
     .tcons (.rnd (v# 0)) (.tcons (.or (gateCR (v# 0))
       (.ite (.ult (.isub (v# 3) (.word loS)) (.word szW)) (.word 1#64) (.word 0#64))) .tnil))))))))

/-- The `t` of the kernel before the clamp. -/
def tOf (nf : Bool) (y w kt : Binary64) : Binary64 := y * kL nf (tC nf) w kt

theorem cCRIR_eval (nf : Bool) (E : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty}
    (y w kt : Binary64) (ρ : Env Γ) :
    (cCRIR nf E).evalP pool (.cons kt (.cons w (.cons y ρ))) =
      (cVal nf (tC nf) E y w kt,
        flagW (fkEP (tC nf).P E (clampT (tOf nf y w kt)) nf) (clampT (tOf nf y w kt)), ()) := by
  unfold cCRIR expIR
  simp only [Exp.evalP, Env.get, (tC nf).evQ, (tC nf).evP, maIR_eval]
  rfl

/-! ## The values -/

private theorem one_val : F32.Fin32 (w32 0x3f800000) ∧ F32.val (w32 0x3f800000) = 1 := by
  have := of_toRat32' (v := w32 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem ovf_eq : ovf32 = 340282356779733661637539395458142568448 := by rw [ovf32_def]; norm_num

private theorem rn_one : RN32 (ExecFloat.Binary.ofNatBits pw32.one) 1 := by
  refine ⟨fun _ => ⟨one_val.1, ?_⟩, fun g => absurd g (not_le.2 ?_)⟩
  · refine one_val.2.trans ?_
    have := F32.roundAt_of_onGrid (F32.onGrid_val one_val.1)
    rw [one_val.2] at this; exact this.symm
  · rw [abs_one, ovf_eq]; norm_num

/-- **`E` rounded** is `RN(2^X)` where the rounding test passes, subnormals apart. -/
private theorem top_spec {X : ℝ} {e : Binary64} (fe : Fin64 e) (lo : (2 : ℝ) ^ (-126 : ℤ) ≤ val e)
    (err : |val e - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 38 * val e) (h : fkFlagC e = 0#64) :
    RN32 (rndF e) ((2 : ℝ) ^ X) := by
  have gt : Model.roundAt F32.fmt ((2 : ℝ) ^ X) = Model.roundAt F32.fmt (val e) := by
    refine gate_spec fe lo err ?_
    unfold fkFlagC at h
    split_ifs at h with g
    · exact of_decide_eq_true g
    · exact absurd h (by decide)
  have e0 : 0 < val e := (two_zpow_pos _).trans_le lo
  have V0 := Mathri.Real.two_rpow_pos X
  have av := abs_of_pos V0
  have inf : infOf32 ((2 : ℝ) ^ X) = w32 0x7f800000 := by
    unfold infOf32; rw [ite_eq_right (not_lt.2 V0.le)]
  generalize (2 : ℝ) ^ X = V at *
  unfold RN32
  rw [av, ovf_eq]
  rcases lt_or_ge (val e) 340282356779733661637539395458142568448 with g | g
  · obtain ⟨fz, vz⟩ := rnd_spec_ovf fe e0.le g
    refine ⟨fun _ => ⟨fz, by rw [vz, gt]⟩, fun c => ?_⟩
    have a := round32_gt_max c
    rw [gt] at a
    exact absurd ((le_abs_self _).trans (round32_le_max e0.le g)) a
  · have c : 340282356779733661637539395458142568448 ≤ V := by
      by_contra c
      have a := (le_abs_self _).trans (round32_le_max V0.le (not_le.1 c))
      rw [gt] at a
      exact round32_gt_max g a
    exact ⟨fun d => absurd d (not_lt.2 c), fun _ => by rw [rnd_inf fe g, inf]⟩

/-- A tiny `E` rounds to the zero that is `RN(2^X)`. -/
private theorem tiny_spec {X : ℝ} {e : Binary64} (fe : Fin64 e) (e0 : 0 < val e) (s : val e < 1 / 2 ^ 150)
    (h : X ≤ -151) : RN32 (rndF e) ((2 : ℝ) ^ X) := by
  have V0 := Mathri.Real.two_rpow_pos X
  have V1 := two_le (X := X) (k := -151) (by rw [show ((-151 : ℤ) : ℝ) = -151 by norm_num]; exact h)
  have zero : ∀ {z : ℝ}, 0 < z → z < 1 / 2 ^ 150 → Model.roundAt F32.fmt z = 0 := by
    intro z z0 zs
    have := F32.roundAt_eq_of_near (z := z) (N := 0) (K := -149) (F32.roundAt_mul_of_le _ le_rfl)
      (by rw [Int.cast_zero, zero_mul]; exact F32.onGrid_zero)
      (by rw [Int.cast_zero, zero_mul, sub_zero, abs_of_pos z0]; refine zs.trans_le ?_; norm_num)
    rw [this]; norm_num
  obtain ⟨fz, vz⟩ := rnd_spec fe (by
    rw [abs_of_pos e0]; exact s.le.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (0 : ℤ) ≤ 127))))
  have vs : (2 : ℝ) ^ X < 1 / 2 ^ 150 := V1.trans_lt (by norm_num)
  refine ⟨fun _ => ⟨fz, by rw [vz, zero e0 s, zero V0 vs]⟩, fun g => absurd g (not_le.2 ?_)⟩
  rw [abs_of_pos V0, ovf_eq]
  exact vs.trans (by norm_num)

/-- **The kernel** on the logarithm of a positive normal `x`, for `y` next to the exponent: `RN(2^X)` where the
flag is `0`, and exactly `1` for `y = 0` or `x = 1`. -/
theorem cCR_spec {R Lh Ll T : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK T = true) (nf : Bool)
    {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) {y : Binary64} (fy : Fin64 y)
    (hy0 : val y = 0 ∨ 1 / 2 ^ 150 ≤ |val y|) (hy : |val y| ≤ 2 ^ (128 : ℤ)) {X : ℝ}
    (hX : |X - val y * Real.logb 2 (F32.val x)| ≤ 1 / 2 ^ 51 * |val y * Real.logb 2 (F32.val x)|) :
    let w := fkW nf (fkTab R Lh Ll) x
    let kt := (fkIn (fkTab R Lh Ll) x).2
    (flagW (fkEP (tC nf).P (fkExp T) (clampT (tOf nf y w kt)) nf) (clampT (tOf nf y w kt)) = 0#64 →
        RN32 (cVal nf (tC nf) (fkExp T) y w kt) ((2 : ℝ) ^ X)) ∧
      (val y = 0 ∨ F32.val x = 1 →
        cVal nf (tC nf) (fkExp T) y w kt = ExecFloat.Binary.ofNatBits pw32.one) := by
  intro w kt
  have hS := tC_ok nf
  have k1 : (0 : ℝ) ≤ 115 / 100 / 2 ^ 46 + 1 / 2 ^ 60 := by positivity
  have k2 : 115 / 100 / 2 ^ 46 + 1 / 2 ^ 60 ≤ (1 / 2 ^ 16 : ℝ) := by norm_num
  have k3 : (0 : ℝ) ≤ 652 / 1000 / 2 ^ 40 := by positivity
  have k4 : 652 / 1000 / 2 ^ 40 ≤ (1 / 2 ^ 17 : ℝ) := by norm_num
  have k5 : 120 * (115 / 100 / 2 ^ 46 + 1 / 2 ^ 60) + 102 / 100 * (652 / 1000 / 2 ^ 40) + 1 / 2 ^ 42 ≤
      (9 / 10 / 2 ^ 38 : ℝ) := by norm_num
  obtain ⟨fx, px, -⟩ := word_pos h1 h2
  have X0 : val y * Real.logb 2 (F32.val x) = 0 → X = 0 := fun h => by
    rw [h, abs_zero, mul_zero, sub_zero] at hX
    exact abs_nonpos_iff.1 hX
  have one : ∀ {g : Binary64}, Fin64 g → val y * val g = 0 → X = 0 →
      RN32 (rndF (fkEP (tC nf).P (fkExp T) (clampT (y * g)) nf)) ((2 : ℝ) ^ X) ∧
        rndF (fkEP (tC nf).P (fkExp T) (clampT (y * g)) nf) = ExecFloat.Binary.ofNatBits pw32.one := by
    intro g fg h0 X0
    have e := cVal_zero hT nf hS fy fg h0
    refine ⟨?_, e⟩
    rw [e, X0, Real.rpow_zero]
    exact rn_one
  unfold cVal tOf
  by_cases hx1 : F32.val x = 1
  · have ex : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
      have := congrArg ExecFloat.Binary.toNatBits (eq_one fx hx1)
      rwa [one_bits] at this
    obtain ⟨fg, vg⟩ := kL_one hL nf hS ex
    have := one fg (by rw [vg, mul_zero]) (X0 (by rw [hx1, Real.logb_one, mul_zero]))
    exact ⟨fun _ => this.1, fun _ => this.2⟩
  have H := fkW_ok nf hL h1 h2 hx1
  by_cases hy1 : val y = 0
  · have fg := (fkL_spec nf hS k1 k2 H).1
    have := one fg (by rw [hy1, zero_mul]) (X0 (by rw [hy1, zero_mul]))
    exact ⟨fun _ => this.1, fun _ => this.2⟩
  refine ⟨?_, fun h => absurd h (not_or.2 ⟨hy1, hx1⟩)⟩
  obtain ⟨ft, ht⟩ := t_spec nf hS k1 k2 H fy (hy0.resolve_left hy1) hy hX
  change TOK X (val y) _ _ (val (y * kL nf (tC nf) w kt)) _ at ht
  change Fin64 (y * kL nf (tC nf) w kt) at ft
  change flagW (fkEP (tC nf).P (fkExp T) (clampT (y * kL nf (tC nf) w kt)) nf)
    (clampT (y * kL nf (tC nf) w kt)) = 0#64 → RN32 (rndF (fkEP (tC nf).P (fkExp T)
      (clampT (y * kL nf (tC nf) w kt)) nf)) ((2 : ℝ) ^ X)
  generalize y * kL nf (tC nf) w kt = t at *
  intro hf
  obtain ⟨fc, c1, c2, cid, clo, chi⟩ := clampT_spec ft
  by_cases h : rng loA szA t = true
  · have e : clampT t = t := by
      obtain ⟨r1, r2⟩ := range_to ft (a := -19584) (by norm_num) (by decide) (by decide) (of_decide_eq_true h)
      rw [show szA.toNat = 36096 from rfl] at r2
      push_cast at r1 r2
      exact cid (by linarith only [r1]) (by linarith only [r2])
    rw [e] at hf ⊢
    obtain ⟨fe, e0, err⟩ := fk_spec hT nf hS k1 k2 k3 k4 k5 ft hX ht h
    obtain ⟨g1, g2⟩ := BitVec.or_eq_zero_iff.1 hf
    have nw : ¬ rng loS szW t = true := fun c => by rw [ite_eq_left c] at g2; exact absurd g2 (by decide)
    have nw' : ¬ (-19392 / 128 + 1 / 256 ≤ val t ∧ val t ≤ -16000 / 128 - 3 / 256) := fun g =>
      nw (decide_eq_true (range_of ft (a := -19392) (by norm_num) (by decide) (by decide)
        (by push_cast; exact g.1) (by rw [show szW.toNat = 3392 from rfl]; push_cast; linarith only [g.2])))
    have err38 := err.trans (mul_le_mul_of_nonneg_right
      (by norm_num : (9 / 10 / 2 ^ 38 : ℝ) ≤ 1 / 2 ^ 38) e0.le)
    have ab := abs_le.1 err38
    rcases lt_or_ge (val t) (-19392 / 128 + 1 / 256) with low | low
    · have Xl : X ≤ -151 := x_le ht.hX low.le (by norm_num) (by norm_num)
      have V1 := two_le (X := X) (k := -151) (by rw [show ((-151 : ℤ) : ℝ) = -151 by norm_num]; exact Xl)
      refine tiny_spec fe e0 ?_ Xl
      have V2 : (2 : ℝ) ^ X ≤ 1 / 2 ^ 151 := V1.trans (le_of_eq (by norm_num))
      linarith only [ab.2, V2, e0]
    · have high : -16000 / 128 - 3 / 256 < val t := by
        by_contra c
        exact nw' ⟨low, not_lt.1 c⟩
      have Xh : -1255 / 10 ≤ X := by
        have := (abs_le.1 ht.hX).1
        rcases le_or_gt 0 (val t) with s | s
        · rw [abs_of_nonneg s] at this; linarith only [this, s]
        · rw [abs_of_neg s] at this; linarith only [this, s, high]
      have V1 : (2 : ℝ) ^ (-126 : ℤ) * (14 / 10) ≤ (2 : ℝ) ^ X := by
        have a := Mathri.Real.two_rpow_le Xh
        refine le_trans ?_ a
        rw [show (-1255 / 10 : ℝ) = ((-126 : ℤ) : ℝ) + (1 / 2 : ℝ) by norm_num, Mathri.Real.two_rpow_add,
          Mathri.Real.two_rpow_int]
        refine mul_le_mul_of_nonneg_left ?_ (two_zpow_pos _).le
        rw [show (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 by rw [Real.sqrt_eq_rpow]]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      refine top_spec fe ?_ err38 g1
      have p := two_zpow_pos (-126)
      generalize (2 : ℝ) ^ (-126 : ℤ) = A at *
      linarith only [ab.1, V1, p]
  have h' : ¬ (-19584 / 128 + 1 / 256 ≤ val t ∧ val t ≤ 16512 / 128 - 3 / 256) := fun g =>
    h (decide_eq_true (range_of ft (a := -19584) (by norm_num) (by decide) (by decide)
      (by push_cast; exact g.1) (by rw [show szA.toNat = 36096 from rfl]; push_cast; linarith only [g.2])))
  obtain ⟨fe, e0, lo, hi⟩ := far_exp hT nf hS k4 fc c1 c2
  rcases lt_or_ge (val t) 0 with g0 | g0
  · have g : val t ≤ -152 := by
      by_contra hc
      exact h' ⟨by linarith only [not_le.1 hc], by linarith only [g0]⟩
    have V : (2 : ℝ) ^ val (clampT t) ≤ 2 ^ (-152 : ℤ) :=
      two_le (by rw [show ((-152 : ℤ) : ℝ) = -152 by norm_num]; exact clo g)
    refine tiny_spec fe e0 ?_ (x_le ht.hX g (by norm_num) (by norm_num))
    refine hi.trans_lt ((mul_le_mul_of_nonneg_left V (by norm_num)).trans_lt ?_)
    norm_num
  · have g : 1285 / 10 ≤ val t := by
      by_contra hc
      exact h' ⟨by linarith only [g0], by linarith only [not_le.1 hc]⟩
    have V : (2 : ℝ) ^ (128 : ℤ) * (14 / 10) ≤ (2 : ℝ) ^ val (clampT t) := by
      have a := Mathri.Real.two_rpow_le (chi g)
      have b : (2 : ℝ) ^ (128 : ℤ) * (14 / 10) ≤ (2 : ℝ) ^ (1285 / 10 : ℝ) := by
        rw [show (1285 / 10 : ℝ) = ((128 : ℤ) : ℝ) + (1 / 2 : ℝ) by norm_num, Mathri.Real.two_rpow_add,
          Mathri.Real.two_rpow_int]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 by rw [Real.sqrt_eq_rpow]]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      exact b.trans a
    have big : 340282356779733661637539395458142568448 ≤ val (fkEP (tC nf).P (fkExp T) (clampT t) nf) := by
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left V (by norm_num : (0 : ℝ) ≤ 9999 / 10000)).trans lo)
      norm_num
    rw [rnd_inf fe big]
    exact high_rn (x_ge ht.hX g (by norm_num) (by norm_num))

/-! ## The programs -/

/-- Where `g` holds and the flag of `k` is `0`, `out` of the flag and the value; else `slow`, cold. -/
def frontCR {α : Ty} (g : Exp [α, .f32] .bool) (k : Exp [α, .f32] (.tup [.f32, .u64]))
    (out : Exp [.u64, .f32, α, .f32] .f32) (name : String) (slow : Exp [α, .f32] .f32) : Exp [α, .f32] .f32 :=
  .note (.rem "Fast path on the common arguments: every one of them takes the same operations, overflow") <|
  .note (.rem "and underflow included. The others go to the full correctly rounded function.") <|
  .ite g
    (.unpack (names := ["res", "flag"]) k
      (.note (.rem "flag is 0 when res is the correctly rounded result.") <|
      .ite (.expect (.eq (v# 0) (.word 0#64)) true) out
        (.call (ps := [.f32, α]) (params := argNames α) name .cold slow (.tcons (v# 3) (.tcons (v# 2) .tnil)))))
    (.call (ps := [.f32, α]) (params := argNames α) name .cold slow (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem frontCR_eval {α : Ty} {pool : Nat → Binary32} (g : Exp [α, .f32] .bool)
    (k : Exp [α, .f32] (.tup [.f32, .u64])) (out : Exp [.u64, .f32, α, .f32] .f32) (name : String)
    (slow : Exp [α, .f32] .f32) (a : α.denote) (x : Binary32) {z : Binary32} {f : BitVec 64}
    (hk : g.evalP pool (.cons a (.cons x .nil)) = true → k.evalP pool (.cons a (.cons x .nil)) = (z, f, ())) :
    (frontCR g k out name slow).evalP pool (.cons a (.cons x .nil)) =
      if g.evalP pool (.cons a (.cons x .nil)) = true then
        if f = 0#64 then out.evalP pool (.cons f (.cons z (.cons a (.cons x .nil))))
        else slow.evalP pool (.cons a (.cons x .nil))
      else slow.evalP pool (.cons a (.cons x .nil)) := by
  unfold frontCR
  simp only [Exp.evalP]
  cases hg : g.evalP pool (.cons a (.cons x .nil))
  · rfl
  · rw [hk hg]
    simp only [Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, ite_true]

/-- The reduction and the kernel. -/
def kernCR {α : Ty} (R : FRed α) (E : List (BitVec 64)) (nf : Bool) : Exp [α, .f32] (.tup [.f32, .u64]) :=
  .unpack (names := ["y", "w", "kt"]) R.red (cCRIR nf E)

theorem kernCR_eval {α : Ty} (R : FRed α) (E : List (BitVec 64)) (nf : Bool) (x : Binary32)
    (a : α.denote) {y w kt : Binary64} (h : R.red.evalP P0 (.cons a (.cons x .nil)) = (y, w, kt, ())) :
    (kernCR R E nf).evalP P0 (.cons a (.cons x .nil)) = (cVal nf (tC nf) E y w kt,
      flagW (fkEP (tC nf).P E (clampT (tOf nf y w kt)) nf) (clampT (tOf nf y w kt)), ()) := by
  unfold kernCR
  simp only [Exp.evalP, h, Env.pushT, List.reverseAux]
  exact cCRIR_eval nf E y w kt _

/-! ## `pownf`: the sign in `T` -/

/-- `cCRIR` for `pownf`, on `[kt, w, y, n, x]`: `T` takes the sign of `x^n`, and so does `E`. The rounding test
reads the low bits of `E` only. -/
def cCRSIR (nf : Bool) (E : List (BitVec 64)) : Exp [.f64, .f64, .f64, .u64, .f32] (.tup [.f32, .u64]) :=
  .note (.rem "t = y*(kt + log2(1 + w)) = y*log2|x|") <|
  .let_ "w2" (.mul64 (v# 1) (v# 1))
  (.let_ "t" (.mul64 (v# 3) (maIR nf (v# 0) ((tC nf).QIR (v# 2) (v# 0))
    (maIR nf (v# 2) (.f64 Mathri.Pow.F64.Fs.wC1h) (v# 1))))
  (.note (.rem "tc: t clamped to [-155, 155], beyond which the rounding to binary32 gives inf or 0 all") <|
   .note (.rem "the same; so the exponential runs on every argument. v holds tc rounded to a multiple of 2^-7") <|
  .let_ "th" (.ite (.lt64 (v# 0) (.f64 wP155)) (v# 0) (.f64 wP155))
  (.let_ "tc" (.ite (.lt64 (v# 0) (.f64 wM155)) (.f64 wM155) (v# 0))
  (.let_ "v" (.add64 (v# 0) (.f64 wS))
  (.let_ "n" (.bits64 (v# 0))
  -- [E, T, sg, r, n', v, tc, …]
  (expSIR nf (tC nf) E
    (.note (.rem "res is the result unless E is next to a midpoint of binary32 or t is in") <|
     .note (.rem "[-151.5, -125), where the result is subnormal; then flag is not 0") <|
     .tcons (.rnd (v# 0)) (.tcons (.or (gateCR (v# 0))
       (.ite (.ult (.isub (v# 4) (.word loS)) (.word szW)) (.word 1#64) (.word 0#64))) .tnil))))))))

theorem cCRSIR_eval (nf : Bool) (E : List (BitVec 64)) (y w kt : Binary64) (n : BitVec 64) (x : Binary32) :
    (cCRSIR nf E).evalP P0 (.cons kt (.cons w (.cons y (.cons n (.cons x .nil))))) =
      (rndF (fkES (tC nf).P E (sgP x n) (clampT (tOf nf y w kt)) nf),
        flagW (fkES (tC nf).P E (sgP x n) (clampT (tOf nf y w kt)) nf) (clampT (tOf nf y w kt)), ()) := by
  unfold cCRSIR expSIR
  simp only [Exp.evalP, Env.get, (tC nf).evQ, (tC nf).evP, maIR_eval]
  rfl

/-! ## The sign -/

private theorem rn_neg {z : Binary32} {r : ℝ} (hr : 0 < r) (h : RN32 z r) : RN32 (-z) (-r) := by
  unfold RN32 at h ⊢
  rw [abs_neg]
  refine ⟨fun g => ?_, fun g => ?_⟩
  · obtain ⟨f, v⟩ := h.1 g
    refine ⟨F32.neg_fin f, ?_⟩
    rw [F32.val_neg f, v, Model.roundAt_neg_nearest]
  · rw [h.2 g]
    unfold infOf32
    rw [ite_eq_right (not_lt.2 hr.le), ite_eq_left (by linarith only [hr]), ← F32.ofNatBits_xor_sign]
    congr 1

/-! ## The values of the fast paths -/

/-- The reduction and the kernel of `pownf`. -/
def kernCRS (R : FRed .u64) (E : List (BitVec 64)) (nf : Bool) : Exp [.u64, .f32] (.tup [.f32, .u64]) :=
  .unpack (names := ["y", "w", "kt"]) R.red (cCRSIR nf E)

theorem kernCRS_eval (R : FRed .u64) (E : List (BitVec 64)) (nf : Bool) (x : Binary32) (n : BitVec 64)
    {y w kt : Binary64} (h : R.red.evalP P0 (.cons n (.cons x .nil)) = (y, w, kt, ())) :
    (kernCRS R E nf).evalP P0 (.cons n (.cons x .nil)) =
      (rndF (fkES (tC nf).P E (sgP x n) (clampT (tOf nf y w kt)) nf),
        flagW (fkES (tC nf).P E (sgP x n) (clampT (tOf nf y w kt)) nf) (clampT (tOf nf y w kt)), ()) := by
  unfold kernCRS
  simp only [Exp.evalP, h, Env.pushT, List.reverseAux]
  exact cCRSIR_eval nf E y w kt n x

variable {R Lh Ll E : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (hE : p0TabOK E = true)

include hL hE in
/-- `cCR_spec` on `y` a finite binary32. -/
private theorem val_yCR (nf : Bool) {x y : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) (fy : F32.Fin32 y) :
    let w := fkW nf (fkTab R Lh Ll) x
    let kt := (fkIn (fkTab R Lh Ll) x).2
    (flagW (fkEP (tC nf).P (fkExp E) (clampT (tOf nf (extF y) w kt)) nf) (clampT (tOf nf (extF y) w kt)) = 0#64 →
        RN32 (cVal nf (tC nf) (fkExp E) (extF y) w kt) (powR (F32.val x) (F32.val y))) ∧
      (F32.val y = 0 ∨ F32.val x = 1 →
        cVal nf (tC nf) (fkExp E) (extF y) w kt = ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨fe, ve⟩ := ext_spec fy
  obtain ⟨-, px, -⟩ := word_pos h1 h2
  have y0 : val (extF y) = 0 ∨ 1 / 2 ^ 150 ≤ |val (extF y)| := by
    rw [ve]
    by_cases h : F32.val y = 0
    · exact .inl h
    · exact .inr (le_trans (by norm_num) (tiny_le fy h))
  have := cCR_spec hL hE nf h1 h2 fe y0 (by rw [ve]; exact abs_le_128 fy)
    (X := F32.val y * Real.logb 2 (F32.val x)) (by rw [ve, sub_self, abs_zero]; positivity)
  rw [two_X px] at this
  exact ⟨this.1, fun h => this.2 (h.imp_left (ve.trans ·))⟩

include hL hE in
/-- What the fast path of `powf` gives. -/
private theorem powf_cr (nf : Bool) {x y : Binary32} (h : powfGc.evalP P0 (.cons y (.cons x .nil)) = true) :
    ∃ z f, (kernCR (powfRedA (fkTab R Lh Ll) nf) (fkExp E) nf).evalP P0 (.cons y (.cons x .nil)) = (z, f, ()) ∧
      (f = 0#64 → RN32 z (powR (F32.val x) (F32.val y))) ∧
      (F32.val y = 0 ∨ ExecFloat.Binary.toNatBits x = pw32.one → z = ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨fx, x0, h1, h2, fy, ev⟩ := powfGc_dom h
  refine ⟨_, _, kernCR_eval (powfRedA (fkTab R Lh Ll) nf) (fkExp E) nf x y (powfRedA_eval _ nf x y), ?_⟩
  obtain ⟨c, o⟩ := val_yCR hL hE nf h1 h2 fy
  have P : powR (F32.val (ExecFloat.Binary.abs x)) (F32.val y) = powR (F32.val x) (F32.val y) := by
    rw [F32.val_abs fx]
    rcases lt_or_gt_of_ne x0 with g | g
    · obtain ⟨m, hm⟩ := ev g
      have e : F32.val y = ((2 * m : ℤ) : ℝ) := by rw [hm]; push_cast; ring
      rw [e, powR_int, powR_int, (even_two_mul m).zpow_abs]
    · rw [abs_of_pos g]
  rw [P] at c
  exact ⟨c, fun h => o (h.imp_right abs_one_of_bits)⟩

include hL hE in
/-- What the fast path of `powrf` gives. -/
private theorem powrf_cr (nf : Bool) {x y : Binary32} (h : powrfGc.evalP P0 (.cons y (.cons x .nil)) = true) :
    (F32.Fin32 x ∧ 0 < F32.val x ∧ F32.Fin32 y) ∧
    ∃ z f, (kernCR (powrfRedC (fkTab R Lh Ll) nf) (fkExp E) nf).evalP P0 (.cons y (.cons x .nil)) = (z, f, ()) ∧
      (f = 0#64 → RN32 z (powR (F32.val x) (F32.val y))) ∧
      (F32.val y = 0 ∨ ExecFloat.Binary.toNatBits x = pw32.one → z = ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨h1, h2, fy⟩ := powrfGc_dom h
  obtain ⟨fx, px, -⟩ := word_pos h1 h2
  have er : (powrfRedC (fkTab R Lh Ll) nf).red.evalP P0 (.cons y (.cons x .nil)) =
      (extF y, fkW nf (fkTab R Lh Ll) x, (fkIn (fkTab R Lh Ll) x).2, ()) := by
    unfold powrfRedC powfRed
    simp only [Exp.evalP, Env.get]
    rw [fkInIR_eval nf (fkTab R Lh Ll) x _ (f := fun w kt => (extF y, w, kt, ())) (fun _ _ _ _ _ => rfl)]
  refine ⟨⟨fx, px, fy⟩, _, _, kernCR_eval (powrfRedC (fkTab R Lh Ll) nf) (fkExp E) nf x y er, ?_⟩
  obtain ⟨c, o⟩ := val_yCR hL hE nf h1 h2 fy
  refine ⟨c, fun h => o (h.imp_right fun g => ?_)⟩
  have := abs_one_of_bits g
  rwa [F32.val_abs fx, abs_of_pos px] at this

include hL hE in
/-- What the fast path of `pownf` gives. -/
private theorem pownf_cr (nf : Bool) {x : Binary32} {n : BitVec 64}
    (h : pownfGc.evalP P0 (.cons n (.cons x .nil)) = true) :
    ∃ z f, (kernCRS (pownfRedA (fkTab R Lh Ll) nf) (fkExp E) nf).evalP P0 (.cons n (.cons x .nil)) = (z, f, ()) ∧
      (f = 0#64 → RN32 z (F32.val x ^ n.toInt)) ∧ (n = 0 → z = ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨fx, x0, h1, h2⟩ := pownfGc_dom h
  refine ⟨_, _, kernCRS_eval (pownfRedA (fkTab R Lh Ll) nf) (fkExp E) nf x n (pownfRedA_eval _ nf x n), ?_⟩
  obtain ⟨-, px, -⟩ := word_pos h1 h2
  have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs fx
  have fy : Fin64 (cvt64F n) ∧ (val (cvt64F n) = 0 ∨ 1 / 2 ^ 150 ≤ |val (cvt64F n)|) ∧
      |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) ∧ (n = 0 → val (cvt64F n) = 0) ∧
      ∀ L : ℝ, |n.toInt * L - val (cvt64F n) * L| ≤ 1 / 2 ^ 51 * |val (cvt64F n) * L| := by
    by_cases h0 : n = 0#64
    · obtain ⟨f, v⟩ := cvt64_small (n := n) (by rw [h0]; decide)
      have v0 : val (cvt64F n) = 0 := by rw [v, h0]; norm_num
      refine ⟨f, .inl v0, by rw [v0, abs_zero]; positivity, fun _ => v0, fun L => ?_⟩
      rw [v0, h0, show (0#64).toInt = 0 from rfl]; simp
    · obtain ⟨f, ey, y1, y2⟩ := cvt64_near h0
      exact ⟨f, .inr (le_trans (by norm_num) y1), y2.trans (by norm_num), fun c => absurd c h0,
        fun L => cvt_mul' ey L⟩
  obtain ⟨f, y0, yb, yz, ym⟩ := fy
  have k1 : (0 : ℝ) ≤ 115 / 100 / 2 ^ 46 + 1 / 2 ^ 60 := by positivity
  have k2 : 115 / 100 / 2 ^ 46 + 1 / 2 ^ 60 ≤ (1 / 2 ^ 16 : ℝ) := by norm_num
  have k4 : 652 / 1000 / 2 ^ 40 ≤ (1 / 2 ^ 17 : ℝ) := by norm_num
  have ft := tK_fin hL nf (tC_ok nf) k1 k2 h1 h2 f y0 yb
    (X := n.toInt * Real.logb 2 (F32.val (ExecFloat.Binary.abs x))) (ym _)
  obtain ⟨fl, fg⟩ := fkES_spec hE nf (tC_ok nf) k4 fx x0 n ft
  have eflag : ∀ t : Binary64, flagW (fkES (tC nf).P (fkExp E) (sgP x n)
        (clampT (cvt64F n * kL nf (tC nf) (fkW nf (fkTab R Lh Ll) (ExecFloat.Binary.abs x))
          (fkIn (fkTab R Lh Ll) (ExecFloat.Binary.abs x)).2)) nf) t =
      flagW (fkEP (tC nf).P (fkExp E)
        (clampT (cvt64F n * kL nf (tC nf) (fkW nf (fkTab R Lh Ll) (ExecFloat.Binary.abs x))
          (fkIn (fkTab R Lh Ll) (ExecFloat.Binary.abs x)).2)) nf) t := fun t => by
    unfold flagW; rw [fg]
  -- the kernel on `n` as a binary64
  have main := cCR_spec hL hE nf h1 h2 f y0 yb (X := n.toInt * Real.logb 2 (F32.val (ExecFloat.Binary.abs x)))
    (ym _)
  rw [two_X px, powR_int, va] at main
  obtain ⟨m1, m2⟩ := main
  have pos : (0 : ℝ) < |F32.val x| ^ n.toInt := zpow_pos (abs_pos.2 x0) _
  unfold tOf at m1 ⊢
  unfold cVal at m1 m2
  rw [fl, eflag, sign_word fx x0, flip_word]
  split_ifs with c
  · obtain ⟨g, o⟩ := c
    have ho : Odd n.toInt := Int.odd_iff.2 o
    refine ⟨fun hf => ?_, fun e => ?_⟩
    · have e : F32.val x ^ n.toInt = -(|F32.val x| ^ n.toInt) := by
        rw [abs_of_neg g, ho.neg_zpow, neg_neg]
      rw [e]; exact rn_neg pos (m1 hf)
    · rw [e] at o; exact absurd o (by decide)
  · refine ⟨fun hf => ?_, fun e => m2 (.inl (yz e))⟩
    have e : F32.val x ^ n.toInt = |F32.val x| ^ n.toInt := by
      rcases lt_or_gt_of_ne x0 with g | g
      · have he : Even n.toInt := Int.even_iff.2 (by
          have : ¬ n.toInt % 2 = 1 := fun o => c ⟨g, o⟩
          omega)
        rw [he.zpow_abs]
      · rw [abs_of_pos g]
    rw [e]; exact m1 hf

/-! ## The certified functions -/

variable (name slowName thm : String)

def powfCRc (C : CertifiedPowfCR) (nf : Bool := false) : CertifiedPowfCR where
  fn := ⟨name, frontCR powfGc (kernCR (powfRedA (fkTab R Lh Ll) nf) (fkExp E) nf) (v# 1) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, powfGc.evalP P0 (.cons y (.cons x .nil)) = true →
        ∃ z f, Fn2.run ⟨name, frontCR powfGc (kernCR (powfRedA (fkTab R Lh Ll) nf) (fkExp E) nf) (v# 1) slowName
          C.fn.body⟩ x y = (if f = 0#64 then z else C.fn.run x y) ∧
          (f = 0#64 → RN32 z (powR (F32.val x) (F32.val y))) ∧
          (F32.val y = 0 ∨ ExecFloat.Binary.toNatBits x = pw32.one → z = ExecFloat.Binary.ofNatBits pw32.one) := by
      intro x y h
      obtain ⟨z, f, k, c⟩ := powf_cr hL hE nf h
      refine ⟨z, f, ?_, c⟩
      refine (frontCR_eval powfGc _ (v# 1) slowName C.fn.body y x fun _ => k).trans ?_
      rw [ite_eq_left h]
      rfl
    have off : ∀ x y, ¬ powfGc.evalP P0 (.cons y (.cons x .nil)) = true →
        Fn2.run ⟨name, frontCR powfGc (kernCR (powfRedA (fkTab R Lh Ll) nf) (fkExp E) nf) (v# 1) slowName
          C.fn.body⟩ x y = C.fn.run x y := by
      intro x y h
      have h := Bool.eq_false_iff.2 h
      unfold Fn2.run Exp.eval frontCR
      simp only [Exp.evalP, h]
      rfl
    refine ⟨fun x y hd => ?_, PowEnds.patchExact C.sound.2 nan_fin32 one_bits fun x y => ?_⟩
    · by_cases h : powfGc.evalP P0 (.cons y (.cons x .nil)) = true
      · obtain ⟨z, f, r, c, -⟩ := e x y h
        rw [r]; split_ifs with g
        · exact c g
        · exact C.sound.1 x y hd
      · rw [off x y h]; exact C.sound.1 x y hd
    · by_cases h : powfGc.evalP P0 (.cons y (.cons x .nil)) = true
      · obtain ⟨z, f, r, -, o⟩ := e x y h
        rw [r]; split_ifs with g
        · obtain ⟨fx, x0, -, -, fy, ev⟩ := powfGc_dom h
          refine .inr ⟨fx, x0, fy, fun c => ?_, o⟩
          obtain ⟨m, hm⟩ := ev c
          exact ⟨2 * m, by rw [hm]; push_cast; ring⟩
        · exact .inl rfl
      · exact .inl (off x y h)

def powrfCRc (C : CertifiedPowrfCR) (nf : Bool := false) : CertifiedPowrfCR where
  fn := ⟨name, frontCR powrfGc (kernCR (powrfRedC (fkTab R Lh Ll) nf) (fkExp E) nf) (v# 1) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, powrfGc.evalP P0 (.cons y (.cons x .nil)) = true →
        ∃ z f, Fn2.run ⟨name, frontCR powrfGc (kernCR (powrfRedC (fkTab R Lh Ll) nf) (fkExp E) nf) (v# 1) slowName
          C.fn.body⟩ x y = (if f = 0#64 then z else C.fn.run x y) ∧
          (f = 0#64 → RN32 z (powR (F32.val x) (F32.val y))) ∧
          (F32.val y = 0 ∨ ExecFloat.Binary.toNatBits x = pw32.one → z = ExecFloat.Binary.ofNatBits pw32.one) := by
      intro x y h
      obtain ⟨-, z, f, k, c⟩ := powrf_cr hL hE nf h
      refine ⟨z, f, ?_, c⟩
      refine (frontCR_eval powrfGc _ (v# 1) slowName C.fn.body y x fun _ => k).trans ?_
      rw [ite_eq_left h]
      rfl
    have off : ∀ x y, ¬ powrfGc.evalP P0 (.cons y (.cons x .nil)) = true →
        Fn2.run ⟨name, frontCR powrfGc (kernCR (powrfRedC (fkTab R Lh Ll) nf) (fkExp E) nf) (v# 1) slowName
          C.fn.body⟩ x y = C.fn.run x y := by
      intro x y h
      have h := Bool.eq_false_iff.2 h
      unfold Fn2.run Exp.eval frontCR
      simp only [Exp.evalP, h]
      rfl
    refine ⟨fun x y hd => ?_, PowrEnds.patchExact C.sound.2 nan_fin32 one_bits fun x y => ?_⟩
    · by_cases h : powrfGc.evalP P0 (.cons y (.cons x .nil)) = true
      · obtain ⟨z, f, r, c, -⟩ := e x y h
        rw [r]; split_ifs with g
        · exact c g
        · exact C.sound.1 x y hd
      · rw [off x y h]; exact C.sound.1 x y hd
    · by_cases h : powrfGc.evalP P0 (.cons y (.cons x .nil)) = true
      · obtain ⟨z, f, r, -, o⟩ := e x y h
        rw [r]; split_ifs with g
        · have v := (powrf_cr hL hE nf h).1
          exact .inr ⟨v.1, v.2.1, v.2.2, o⟩
        · exact .inl rfl
      · exact .inl (off x y h)

def pownfCRc (C : CertifiedPownfCR) (nf : Bool := false) : CertifiedPownfCR where
  fn := ⟨name, frontCR pownfGc (kernCRS (pownfRedA (fkTab R Lh Ll) nf) (fkExp E) nf) (v# 1) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, pownfGc.evalP P0 (.cons n (.cons x .nil)) = true →
        ∃ z f, Fn2N.run ⟨name, frontCR pownfGc (kernCRS (pownfRedA (fkTab R Lh Ll) nf) (fkExp E) nf) (v# 1) slowName
          C.fn.body⟩ x n = (if f = 0#64 then z else C.fn.run x n) ∧
          (f = 0#64 → RN32 z (F32.val x ^ n.toInt)) ∧ (n = 0 → z = ExecFloat.Binary.ofNatBits pw32.one) := by
      intro x n h
      obtain ⟨z, f, k, c⟩ := pownf_cr hL hE nf h
      refine ⟨z, f, ?_, c⟩
      refine (frontCR_eval pownfGc _ (v# 1) slowName C.fn.body n x fun _ => k).trans ?_
      rw [ite_eq_left h]
      rfl
    have off : ∀ x n, ¬ pownfGc.evalP P0 (.cons n (.cons x .nil)) = true →
        Fn2N.run ⟨name, frontCR pownfGc (kernCRS (pownfRedA (fkTab R Lh Ll) nf) (fkExp E) nf) (v# 1) slowName
          C.fn.body⟩ x n = C.fn.run x n := by
      intro x n h
      have h := Bool.eq_false_iff.2 h
      unfold Fn2N.run Exp.eval frontCR
      simp only [Exp.evalP, h]
      rfl
    refine ⟨fun x n fx hx => ?_, PownEnds.patchExact C.sound.2 nan_fin32 fun x n => ?_⟩
    · by_cases h : pownfGc.evalP P0 (.cons n (.cons x .nil)) = true
      · obtain ⟨z, f, r, c, -⟩ := e x n h
        rw [r]; split_ifs with g
        · exact c g
        · exact C.sound.1 x n fx hx
      · rw [off x n h]; exact C.sound.1 x n fx hx
    · by_cases h : pownfGc.evalP P0 (.cons n (.cons x .nil)) = true
      · obtain ⟨z, f, r, -, o⟩ := e x n h
        rw [r]; split_ifs with g
        · obtain ⟨fx, x0, -, -⟩ := pownfGc_dom h
          exact .inr ⟨fx, x0, o⟩
        · exact .inl rfl
      · exact .inl (off x n h)

end Mathri.Pow.F32.Clamp
