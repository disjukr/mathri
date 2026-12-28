/-
The programs of the caller's rounding mode for `powf` and `powrf`, on the arguments of a gate `g`,
with `t = y·log2 |x|` and no branch on where `t` lies for the faithful ones:

* `powClampPnIR`: `2^t` with `t` clamped to `[-152, 128]`, rounded to binary32 on the words; NaN
  only off the gate, within `2^p` ulp on it (`ClampErr`);
* `powClampCrIR`: with `2^-30 ≤ |t| < 125` the two ends of `2^t` rounded in the mode, else one
  rounding of a constant; NaN, or what `crM` gives (`ClampErr`).

The gates `powfCG` (negative `x` with `|y| ≥ 2^24` included) and `powrfCG` leave out `y = 0` and
`|x| = 1`.
-/
module

public import Mathri.Pow.F32.AnyMode.Fn
public import Mathri.Pow.F32.ClampRed
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.Shell
import Mathri.Pow.F32.FastFns
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Interval
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Exp2 Mathri.Pow.F32.Fast FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Pow.F32.Clamp (powfGc powfGc_dom)

set_option exponentiation.threshold 2000

/-! ## The gates -/

/-- `powfG'` on `|x|`. -/
def powfAbsG : Exp [.f32, .f32] .bool :=
  fkDomIR (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.and (.bits (v# 0)) (.word 0x7fffffff#32))

/-- The gate of `powf`: `powfGc` without `y = 0` and `|x| = 1`, in one test. -/
def powfCG : Exp [.f32, .f32] .bool :=
  .note (.rem "Common arguments, without y = 0 and |x| = 1: |x| normal and finite, y finite, and x > 0") <|
  .note (.rem "or |y| >= 2^24, where y is an even integer and x^y = |x|^y") <|
  .let_ "lo" (.ite (.ult (.bits (v# 1)) (.word 0x80000000#32)) (.word 1#32) (.word 0x4b800000#32))
  (.eq (.or (.or (.ite (.ult (.isub (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (.word 0x00800000#32))
        (.word 0x7f000000#32)) (.word 0#32) (.word 1#32))
      (.ite (.ult (.isub (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (v# 0))
        (.isub (.word 0x7f800000#32) (v# 0))) (.word 0#32) (.word 1#32)))
    (.ite (.eq (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (.word 0x3f800000#32)) (.word 1#32)
      (.word 0#32))) (.word 0#32))

/-! ## The programs -/

/-- `128`, `-152`, `-126 - 2^-30` and `2^-126`. -/
def wP128 : Nat := 0x4060000000000000
def wM152 : Nat := 0xc063000000000000
def wM126 : Nat := 0xc05f800000010000
def wTiny : Nat := 0x3810000000000000

/-- The faithful ending on `[t, …]`. -/
def pnClampIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .note (.rem "tc: t clamped to [-152, 128], beyond which the result is 0 or +inf all the same; so") <|
  .note (.rem "the exponential runs on every argument") <|
  .let_ "th" (.ite (.lt64 (v# 0) (.f64 wP128)) (v# 0) (.f64 wP128))
  (.let_ "tc" (.ite (.lt64 (v# 0) (.f64 wM152)) (.f64 wM152) (v# 0))
  (.let_ "E" expIR
  (.note (.rem "Round E to float on its bits (nearest, ties to even), in any rounding mode: below") <|
   .note (.rem "2^-126, E + 2^-126 has the spacing 2^-149 of the subnormal floats, and the bias K is") <|
   .note (.rem "larger by one exponent") <|
  .let_ "c" (.ite (.lt64 (v# 1) (.f64 wM126)) (.f64 wTiny) (.f64 0))
  (.let_ "K" (.ite (.lt64 (v# 2) (.f64 wM126)) (.word 0x3810000000000000#64)
    (.word 0x3800000000000000#64))
  (.let_ "A" (.bits64 (.add64 (v# 2) (v# 1)))
  (.ofBits (.trunc (.shr (.isub (.iadd (.iadd (v# 0) (.word 0xfffffff#64))
    (.and (.shr (v# 0) 29) (.word 1#64))) (v# 1)) 29))))))))

/-- The exact powers that the ends never decide, `x^1` and `x^2`. -/
def fbXIR {Γ : List Ty} (x y : Exp Γ .f32) : Exp Γ .f32 :=
  .note (.rem "x^1 and x^2 are exact in binary64, and often binary32 values") <|
  .ite (.eq (.bits y) (.word 0x3f800000#32)) (.rnd (.ext x))
    (.ite (.eq (.bits y) (.word 0x40000000#32))
      (.let_ "sq" (.mul64 (.ext x) (.ext x))
        (.ite (.lt64 (v# 0) (.f64 wTop)) (.rnd (v# 0)) (.ofBits (.word 0x7fc00000#32))))
      (.ofBits (.word 0x7fc00000#32)))

/-- The words of `2^-30` and the words from it to `125`. -/
def wLoT : Nat := 0x3e10000000000000
def wSzT : Nat := 0x405f400000000000 - 0x3e10000000000000

/-- The correctly rounded ending on `[t, g, p, q, w2, kt, w, j, u, ix, ax, yd, y, x]`. -/
def crClampIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .f32,
    .f32] .f32 :=
  .note (.rem "2^-30 <= |t| < 125: 2^t is a normal float away from the thresholds") <|
  .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e10000000000000#64))
      (.word 0x024f400000000000#64))
    (.let_ "E" expIR
    (.let_ "lo" (.mul64 (.mul64 (v# 0) (.f64 wLoE)) (.f64 wOne))
    (.let_ "hi" (.mul64 (.mul64 (v# 1) (.f64 wHiE)) (.f64 wOne))
    (.let_ "a" (.rnd (v# 1))
      (.ite (.eq (.bits (v# 0)) (.bits (.rnd (v# 1)))) (v# 0)
        (fbXIR (v# 14) (v# 16)))))))
    (.note (.rem "Far out: rnd of 2^-200, 2^200 or 1 -+ 2^-40 rounds like 2^t in every mode; NaN leaves") <|
    (.note (.rem "the rest, next to the overflow threshold and subnormal") <|
    (.let_ "no" (.ofBits64 (.word 0x7ff8000000000000#64))
    (.let_ "V" (.ite (.lt64 (v# 1) (.f64 0)) (.f64 wDn) (.f64 wUp))
    (.let_ "tt" (.mul64 (v# 2) (v# 2))
    (.let_ "F" (.ite (.lt64 (v# 0) (.f64 wSqT)) (v# 1) (v# 2))
    (.let_ "G" (.ite (.lt64 (v# 4) (.f64 wOvf)) (v# 0) (.f64 wCPBig))
    (.let_ "H" (.ite (.lt64 (v# 5) (.f64 wUnd)) (.f64 wCPTiny) (v# 0))
      (.rnd (.mul64 (v# 0) (.f64 wOne)))))))))))

/-- `k` on `t = y·log2 |x|`, on the arguments of the gate `g`. -/
def powClampIR (g : Exp [.f32, .f32] .bool) (nf : Bool) (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .f32,
      .f32] .f32) : Exp [.f32, .f32] .f32 :=
  .ite g
    (.let_ "yd" (.ext (v# 0))
    (.let_ "ax" (.ofBits (.and (.bits (v# 2)) (.word 0x7fffffff#32)))
    (fkInIR nf T (gIR nf (.let_ "t" (.mul64 (v# 10) (v# 0)) k)))))
    (.ofBits (.word 0x7fc00000#32))

def powClampPnIR (g : Exp [.f32, .f32] .bool) (nf : Bool) (T : List (BitVec 64)) :
    Exp [.f32, .f32] .f32 := powClampIR g nf T pnClampIR

def powClampCrIR (g : Exp [.f32, .f32] .bool) (nf : Bool) (T : List (BitVec 64)) :
    Exp [.f32, .f32] .f32 := powClampIR g nf T crClampIR

/-! ## The values -/

/-- `t` within `[-152, 128]`. -/
def clampS (t : Binary64) : Binary64 :=
  let th := if t < f64w wP128 then t else f64w wP128
  if th < f64w wM152 then f64w wM152 else th

/-- The binary32 word of a binary64 word `A`, less the bias `K`. -/
def wordN (A K : BitVec 64) : BitVec 32 :=
  ((A + 0xfffffff#64 + ((A >>> 29) &&& 1#64) - K) >>> 29).setWidth 32

/-- `E ≈ 2^tc` rounded to binary32. -/
def rndC (m : Mode) (tc E : Binary64) : Binary32 :=
  ExecFloat.Binary.ofNatBits (wordN (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (add64M m E (if tc < f64w wM126 then f64w wTiny else f64w 0))))
    (if tc < f64w wM126 then 0x3810000000000000#64 else 0x3800000000000000#64)).toNat

/-- The faithful ending. -/
def pnC (m : Mode) (t : Binary64) : Binary32 := rndC m (clampS t) (expM m (clampS t))

/-- `2^-30 ≤ |t| < 125`, on the word. -/
def nearW (t : Binary64) : Bool :=
  decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64) -
    0x3e10000000000000#64).toNat < (0x024f400000000000#64).toNat)

/-- The constant rounded far out. -/
def farW (m : Mode) (t : Binary64) : Binary64 :=
  if t < f64w wUnd then f64w wCPTiny
  else if t < f64w wOvf then
    if mul64M m t t < f64w wSqT then if t < f64w 0 then f64w wDn else f64w wUp
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else f64w wCPBig

/-- The correctly rounded ending with `fb` where the two ends differ. -/
def crC (m : Mode) (fb : Binary32) (t : Binary64) : Binary32 :=
  if nearW t then
    let a := rndM m (mul64M m (mul64M m (expM m t) (f64w wLoE)) (f64w wOne))
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a) = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
        (rndM m (mul64M m (mul64M m (expM m t) (f64w wHiE)) (f64w wOne)))) then a else fb
  else rndM m (mul64M m (farW m t) (f64w wOne))

/-- The faithful program. -/
def powCPnM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (g : Exp [.f32, .f32] .bool)
    (x y : Binary32) : Binary32 :=
  if g.evalP P0 (.cons y (.cons x .nil)) = true then
    pnC m (powT nf m T (ExecFloat.Binary.abs x) y)
  else nanF

/-- The correctly rounded program. -/
def powCCrM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (g : Exp [.f32, .f32] .bool)
    (x y : Binary32) : Binary32 :=
  if g.evalP P0 (.cons y (.cons x .nil)) = true then
    crC m (powFb m (ExecFloat.Binary.abs x) y) (powT nf m T (ExecFloat.Binary.abs x) y)
  else nanF

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

theorem pnClampIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (t : Binary64)
    (ρ : Env Γ) : pnClampIR.evalM m pool (.cons t ρ) = pnC m t := by
  unfold pnClampIR pnC rndC clampS wordN
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, expIR_evalM]

theorem fbXIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x y : Exp Γ .f32)
    (ρ : Env Γ) : (fbXIR x y).evalM m pool ρ = powFb m (x.evalM m pool ρ) (y.evalM m pool ρ) := by
  unfold fbXIR powFb
  by_cases h1 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (y.evalM m pool ρ)) = 1065353216#32
  · rw [ite_eq_left h1]
    simp only [Exp.evalM, h1, decide_true, ite_true]
    rfl
  rw [ite_eq_right h1]
  by_cases h2 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (y.evalM m pool ρ)) = 1073741824#32
  swap
  · rw [ite_eq_right h2]
    simp only [Exp.evalM, h1, h2, decide_false, Bool.false_eq_true, ite_false]
    rfl
  rw [ite_eq_left h2]
  simp only [Exp.evalM, Env.get, h2, decide_true, ite_true, decide_eq_true_eq]
  rfl

theorem crClampIR_evalM (m : Mode) (pool : Nat → Binary32) (t g p q w2 kt w : Binary64)
    (j u : BitVec 32) (ix : BitVec 64) (ax : Binary32) (yd : Binary64) (y x : Binary32) :
    crClampIR.evalM m pool (.cons t (.cons g (.cons p (.cons q (.cons w2 (.cons kt (.cons w
      (.cons j (.cons u (.cons ix (.cons ax (.cons yd (.cons y (.cons x .nil)))))))))))))) =
      crC m (powFb m ax y) t := by
  unfold crClampIR crC nearW farW
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, expIR_evalM, fbXIR_evalM]
  rfl

private theorem and_mask (x : Binary32) :
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffff#32).toNat : Binary32) = ExecFloat.Binary.abs x := ofW32_ax x

theorem powClampIR_evalM (g : Exp [.f32, .f32] .bool) (nf : Bool) (m : Mode)
    (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .f32,
      .f32] .f32) (x y : Binary32) (hg : g.evalM m consts (.cons y (.cons x .nil)) = true)
    (fx : F32.Fin32 x) (fy : F32.Fin32 y) :
    ∃ (l p q w2 kt w : Binary64) (j u : BitVec 32) (ix : BitVec 64),
      (powClampIR g nf T k).evalM m consts (.cons y (.cons x .nil)) = k.evalM m consts
        (.cons (powT nf m T (ExecFloat.Binary.abs x) y) (.cons l (.cons p (.cons q (.cons w2
          (.cons kt (.cons w (.cons j (.cons u (.cons ix (.cons (ExecFloat.Binary.abs x)
            (.cons (extF y) (.cons y (.cons x .nil)))))))))))))) := by
  have fa : F32.Fin32 (ExecFloat.Binary.abs x) := F32.abs_fin fx
  obtain ⟨j, u, ix, e1⟩ := fkInIR_evalM nf m consts T (gIR nf (.let_ "t" (.mul64 (v# 10) (v# 0)) k))
    fa (.cons (extF y) (.cons y (.cons x .nil)))
  obtain ⟨p, q, w2, e2⟩ := gIR_evalM nf m consts (.let_ "t" (.mul64 (v# 10) (v# 0)) k)
    (ktM m T (ExecFloat.Binary.abs x)) (wM nf m T (ExecFloat.Binary.abs x))
    (.cons j (.cons u (.cons ix (.cons (ExecFloat.Binary.abs x)
      (.cons (extF y) (.cons y (.cons x .nil)))))))
  refine ⟨logM nf m T (ExecFloat.Binary.abs x), p, q, w2, ktM m T (ExecFloat.Binary.abs x),
    wM nf m T (ExecFloat.Binary.abs x), j, u, ix, ?_⟩
  unfold powClampIR
  simp only [Exp.evalM, Env.get, hg, ite_true]
  have ey : extM m y = extF y := extM_eq m fy
  unfold extM at ey
  rw [ey, and_mask]
  exact e1.trans e2

theorem powClampIR_nan (g : Exp [.f32, .f32] .bool) (nf : Bool) (m : Mode)
    (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .f32,
      .f32] .f32) (x y : Binary32) (h : ¬ g.evalM m consts (.cons y (.cons x .nil)) = true) :
    (powClampIR g nf T k).evalM m consts (.cons y (.cons x .nil)) = nanF := by
  unfold powClampIR
  simp only [Exp.evalM]
  rw [ite_eq_right h]
  rfl

/-! ## The gates -/

/-- What a gate gives: the reduction of `|x|`, and an even `y` for a negative `x`. -/
def GateOK (g : Exp [.f32, .f32] .bool) : Prop :=
  (∀ (m : Mode) (pool : Nat → Binary32) (x y : Binary32),
    g.evalM m pool (.cons y (.cons x .nil)) = g.evalP P0 (.cons y (.cons x .nil))) ∧
  ∀ x y : Binary32, g.evalP P0 (.cons y (.cons x .nil)) = true →
    powfG'.evalP P0 (.cons y (.cons (ExecFloat.Binary.abs x) .nil)) = true ∧ F32.Fin32 x ∧
      (F32.val x < 0 → ∃ n : ℤ, F32.val y = ((2 * n : ℤ) : ℝ))

private theorem absG_eval (x y : Binary32) :
    powfAbsG.evalP P0 (.cons y (.cons x .nil)) =
      powfG'.evalP P0 (.cons y (.cons (ExecFloat.Binary.abs x) .nil)) := by
  have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 := by
    apply BitVec.eq_of_toNat_eq
    have := F32.bits32_lt x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, F32.toNatBits_abs32,
      show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, Nat.mod_eq_of_lt this,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  unfold powfAbsG powfG'
  rw [dom_evalP, dom_evalP]
  simp only [fkDomIR, Exp.evalP, Env.get, e]
  rfl

/-- The words: a pass of the one test is a pass of `powfGc`'s and of `powfG'`'s on `|x|`. -/
private theorem gate_words (X Y : BitVec 32)
    (h : decide ((((if decide (((X &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat)
          then 0#32 else 1#32) |||
        (if decide (((Y &&& 0x7fffffff#32) -
            (if decide (X.toNat < (0x80000000#32).toNat) then 1#32 else 0x4b800000#32)).toNat <
            (0x7f800000#32 -
              (if decide (X.toNat < (0x80000000#32).toNat) then 1#32 else 0x4b800000#32)).toNat)
          then 0#32 else 1#32)) |||
        (if decide (X &&& 0x7fffffff#32 = 0x3f800000#32) then 1#32 else 0#32)) = 0#32) = true) :
    decide (((if decide (((X &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat)
          then 0#32 else 1#32) |||
        (if decide (((Y &&& 0x7fffffff#32) - ((0#32 - (X >>> 31)) &&& 0x4b800000#32)).toNat <
            (0x7f800000#32 - ((0#32 - (X >>> 31)) &&& 0x4b800000#32)).toNat)
          then 0#32 else 1#32)) = 0#32) = true ∧
      decide ((((if decide (((X &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat)
          then 0#32 else 1#32) |||
        (if decide (((Y &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat)
          then 0#32 else 1#32)) |||
        (if decide (X &&& 0x7fffffff#32 = 0x3f800000#32) then 1#32 else 0#32)) = 0#32) = true := by
  have h := of_decide_eq_true h
  obtain ⟨h12, h3⟩ := BitVec.or_eq_zero_iff.1 h
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h12
  have a : decide (((X &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat) = true := by
    by_contra c; rw [ite_eq_right c] at h1; exact absurd h1 (by decide)
  have b : decide (((Y &&& 0x7fffffff#32) -
      (if decide (X.toNat < (0x80000000#32).toNat) then 1#32 else 0x4b800000#32)).toNat <
      (0x7f800000#32 -
        (if decide (X.toNat < (0x80000000#32).toNat) then 1#32 else 0x4b800000#32)).toNat) = true := by
    by_contra c; rw [ite_eq_right c] at h2; exact absurd h2 (by decide)
  have hX := X.isLt
  have hy : (Y &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize Y &&& 0x7fffffff#32 = ay at *
  have key : decide ((ay - ((0#32 - (X >>> 31)) &&& 0x4b800000#32)).toNat <
      (0x7f800000#32 - ((0#32 - (X >>> 31)) &&& 0x4b800000#32)).toNat) = true ∧
      decide ((ay - 1#32).toNat < (0x7f7fffff#32).toNat) = true := by
    have b := of_decide_eq_true b
    have hsh : (X >>> 31).toNat = X.toNat / 2 ^ 31 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    by_cases s : X.toNat < 2 ^ 31
    · have e : X >>> 31 = 0#32 :=
        BitVec.eq_of_toNat_eq (by rw [hsh, Nat.div_eq_of_lt s]; rfl)
      rw [ite_eq_left (show decide (X.toNat < (0x80000000#32).toNat) = true from decide_eq_true s),
        BitVec.toNat_sub, BitVec.toNat_sub] at b
      simp only [show (1#32).toNat = 1 from rfl, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at b
      rw [e, show (0#32 - 0#32) &&& 0x4b800000#32 = 0#32 by decide, BitVec.sub_zero, BitVec.sub_zero]
      refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
      · rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega
      · rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl,
          show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
        omega
    · have e : X >>> 31 = 1#32 :=
        BitVec.eq_of_toNat_eq (by rw [hsh, show (1#32).toNat = 1 from rfl]; omega)
      have s' : ¬ decide (X.toNat < (0x80000000#32).toNat) = true := by
        rw [decide_eq_true_eq]; exact s
      rw [ite_eq_right s'] at b
      rw [e, show (0#32 - 1#32) &&& 0x4b800000#32 = 0x4b800000#32 by decide]
      refine ⟨decide_eq_true b, decide_eq_true ?_⟩
      rw [BitVec.toNat_sub, show (0x4b800000#32).toNat = 0x4b800000 from rfl,
        show (0x7f800000#32 - 0x4b800000#32).toNat = 0x34000000 from rfl] at b
      rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl,
        show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
      omega
  refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
  · rw [ite_eq_left a, ite_eq_left key.1]; rfl
  · rw [ite_eq_left a, ite_eq_left key.2, h3]; rfl

theorem powfCG_ok : GateOK powfCG := by
  refine ⟨fun m pool x y => ?_, fun x y h => ?_⟩
  · unfold powfCG
    simp only [Exp.evalM, Exp.evalP]
    rfl
  have k := gate_words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y)) (by
      unfold powfCG at h
      simp only [Exp.evalP, Env.get] at h
      exact h)
  have a' : powfGc.evalP P0 (.cons y (.cons x .nil)) = true := by
    unfold powfGc
    simp only [Exp.evalP, Env.get]
    exact k.1
  have b' : powfAbsG.evalP P0 (.cons y (.cons x .nil)) = true := by
    unfold powfAbsG fkDomIR
    simp only [Exp.evalP, Env.get]
    exact k.2
  obtain ⟨fx, -, -, -, -, ev⟩ := powfGc_dom a'
  exact ⟨absG_eval x y ▸ b', fx, fun c => let ⟨n, e⟩ := ev c; ⟨n, by rw [e]; push_cast; ring⟩⟩

theorem powrfCG_ok : GateOK powfG' := by
  refine ⟨fun m pool x y => ?_, fun x y h => ?_⟩
  · unfold powfG'
    rw [dom_evalM, dom_evalP]
    simp only [Exp.evalM, Exp.evalP, Env.get]
    rfl
  obtain ⟨fx, x0, -, -, -⟩ := powfG'_ends h
  obtain ⟨x1, x2, -⟩ := powfG'_dom h
  have e : ExecFloat.Binary.abs x = x := by
    have b : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x := by
      rw [F32.toNatBits_abs32, Nat.mod_eq_of_lt (by omega)]
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x), b,
      ExecFloat.Binary.ofNatBits_toNatBits]
  exact ⟨by rw [e]; exact h, fx, fun c => absurd c (not_lt.2 x0.le)⟩

end Mathri.Pow.F32.Any
