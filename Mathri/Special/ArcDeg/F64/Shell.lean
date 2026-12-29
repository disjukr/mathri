/-
The binary64 `asind`, `acosd` and `atand` around their cores (`asinpiArcW`, `acospiArcW` with the kernel `akD`, and
`atanD`), as Lean models and MathriIR programs, with one test on the way to a core:

    asind   2^-26 ≤ |x| < 1     the core, on |x|      below: x·RN(180/π);  ±1: ±90;  beyond: NaN
    acosd   2^-55 ≤ |x| < 1     the core              below: 90;  1: 0;  -1: 180;  beyond: NaN
    atand   2^-60 ≤ |x| < 2^54  the core, on |x|      below: x·RN(180/π);  beyond, ±∞: ±90;  NaN
-/
module

public import Mathri.Atanpi.F64.CR.ZData
public import Mathri.Atanpi.F64.QuickShell
public import Mathri.Special.ArcDeg.F64.AsinFn
public import Mathri.Special.ArcDeg.F64.AtanFn

@[expose] public section

namespace Mathri.Special.ArcDeg.F64

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats

/-- `90`. -/
def wD90 : Nat := 0x4056800000000000

/-! ## The models -/

/-- `asind` off `[2^-26, 1)`. -/
def asindRest (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3e50000000000000 then x * d64 wK180
  else if (absW x).toNat < 0x3ff0000000000001 then a64Sgn (d64 wD90) x else d64 wNaN64

/-- `atand` off `[2^-60, 2^54)`. -/
def atandRest (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3c30000000000000 then x * d64 wK180
  else if (absW x).toNat < 0x7ff0000000000001 then a64Sgn (d64 wD90) x else d64 wNaN64

/-- `acosd` off `[2^-55, 1)`. -/
def acosdRest (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3c80000000000000 then d64 wD90
  else if (absW x).toNat < 0x3ff0000000000001 then
    if (bits64 x).toNat < (0x8000000000000000#64).toNat then d64 wZero64 else d64 wD180
  else d64 wNaN64

/-- `asind`. -/
def asindF (b : Bool) : Binary64 → Binary64 :=
  quickOddF 0x3e50000000000000#64 0x01a0000000000000#64 (asinpiArcW (rkMlD b) (akD b)) asindRest

/-- `atand`. -/
def atandF (b : Bool) : Binary64 → Binary64 :=
  quickOddF 0x3c30000000000000#64 0x0720000000000000#64 (atanD b F64.CR.ZData.Th F64.CR.ZData.Tl) atandRest

/-- `acosd`. -/
def acosdF (b : Bool) : Binary64 → Binary64 := quickAcospiF (acospiArcW (rkMlD b) (akD b)) acosdRest

/-! ## The programs -/

/-- `asindRest`, on `[|x|'s word, x's word, x]`. -/
def asindOutIR : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.note (.rem "|x| < 2^-26: x*180/pi. +-1 gives +-90; |x| > 1 and NaN give NaN.")
      (.ult (v# 0) (.word 0x3e50000000000000#64))) (.mul64 (v# 2) (.f64 wK180))
    (.ite (.expect (.ult (v# 0) (.word 0x3ff0000000000001#64)) true) (a64SgnIR (.f64 wD90) (v# 1))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- `atandRest`. -/
def atandOutIR : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.note (.rem "Outside the range of the core: x*180/pi for a tiny x, +-90 for a huge one, NaN.")
      (.ult (v# 0) (.word 0x3c30000000000000#64))) (.mul64 (v# 2) (.f64 wK180))
    (.ite (.expect (.ult (v# 0) (.word 0x7ff0000000000001#64)) true) (a64SgnIR (.f64 wD90) (v# 1))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- `acosdRest`. -/
def acosdOutIR : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.note (.rem "|x| < 2^-55: 90. x = 1 gives 0, x = -1 gives 180; |x| > 1 and NaN give NaN.")
      (.ult (v# 0) (.word 0x3c80000000000000#64))) (.f64 wD90)
    (.ite (.expect (.ult (v# 0) (.word 0x3ff0000000000001#64)) true)
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wD180))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- `asind`. -/
def asindIR (b : Bool) (pname : String) : Exp [.f64] .f64 :=
  .note (.rem "asin(x) in degrees, 180 times asin(x)/pi, for 2^-26 <= |x| < 1.")
    (quickOddIR 0x3e50000000000000#64 0x01a0000000000000#64 (asinDIR b pname) asindOutIR)

/-- `atand`. -/
def atandIR (b : Bool) : Exp [.f64] .f64 :=
  .note (.rem "atan(x) in degrees for 2^-60 <= |x| < 2^54.")
    (quickOddIR 0x3c30000000000000#64 0x0720000000000000#64 (atanDIR b F64.CR.ZData.Th F64.CR.ZData.Tl) atandOutIR)

/-- `acosd`: the core on `[a, x, |x|'s word, x's word, x]`, on constants in the SPMD lanes off its range. -/
def acosdIR (b : Bool) (pname : String) : Exp [.f64] .f64 :=
  .let_ "ux" (.note (.rem "acos(x) in degrees, 180 times acos(x)/pi, for 2^-55 <= |x| < 1.") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3c80000000000000#64)) (.word 0x0370000000000000#64)) true)
    (.let_ "x" (.ite (.ult (.isub (v# 0) (.word 0x3c80000000000000#64)) (.word 0x0370000000000000#64)) (v# 2)
      (.f64 0x3c80000000000000))
    (.let_ "a" (.ofBits64 (.ite (.ult (.isub (v# 1) (.word 0x3c80000000000000#64))
      (.word 0x0370000000000000#64)) (v# 1) (.word 0x3c80000000000000#64))) (acosDIR b pname)))
    acosdOutIR))

/-! ## The programs compute the models -/

private theorem asindOut_eval (pool : Nat → Binary32) (x : Binary64) :
    asindOutIR.evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = asindRest x := by
  unfold asindOutIR asindRest
  by_cases h1 : (absW x).toNat < 0x3e50000000000000
  · rw [ite_eq_left h1]; exact a64ite_T _ (by exact decide_eq_true h1)
  · rw [ite_eq_right h1]
    refine (a64ite_F _ (by exact decide_eq_false h1)).trans ?_
    by_cases h2 : (absW x).toNat < 0x3ff0000000000001
    · rw [ite_eq_left h2]; exact a64ite_T _ (by exact decide_eq_true h2)
    · rw [ite_eq_right h2]; exact a64ite_F _ (by exact decide_eq_false h2)

private theorem atandOut_eval (pool : Nat → Binary32) (x : Binary64) :
    atandOutIR.evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = atandRest x := by
  unfold atandOutIR atandRest
  by_cases h1 : (absW x).toNat < 0x3c30000000000000
  · rw [ite_eq_left h1]; exact a64ite_T _ (by exact decide_eq_true h1)
  · rw [ite_eq_right h1]
    refine (a64ite_F _ (by exact decide_eq_false h1)).trans ?_
    by_cases h2 : (absW x).toNat < 0x7ff0000000000001
    · rw [ite_eq_left h2]; exact a64ite_T _ (by exact decide_eq_true h2)
    · rw [ite_eq_right h2]; exact a64ite_F _ (by exact decide_eq_false h2)

private theorem acosdOut_eval (pool : Nat → Binary32) (x : Binary64) :
    acosdOutIR.evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = acosdRest x := by
  unfold acosdOutIR acosdRest
  by_cases h1 : (absW x).toNat < 0x3c80000000000000
  · rw [ite_eq_left h1]; exact a64ite_T _ (by exact decide_eq_true h1)
  · rw [ite_eq_right h1]
    refine (a64ite_F _ (by exact decide_eq_false h1)).trans ?_
    by_cases h2 : (absW x).toNat < 0x3ff0000000000001
    · rw [ite_eq_left h2]
      refine (a64ite_T _ (by exact decide_eq_true h2)).trans ?_
      by_cases h3 : (bits64 x).toNat < (0x8000000000000000#64).toNat
      · rw [ite_eq_left h3]; exact a64ite_T _ (by exact decide_eq_true h3)
      · rw [ite_eq_right h3]; exact a64ite_F _ (by exact decide_eq_false h3)
    · rw [ite_eq_right h2]; exact a64ite_F _ (by exact decide_eq_false h2)

theorem asindIR_run (b : Bool) (n name : String) : (⟨name, asindIR b n⟩ : Fn1D).run = asindF b :=
  quickOddIR_eval (fun _ _ _ => asinDIR_eval b n _ _ _) (fun _ _ _ => asindOut_eval _ _) name

theorem atandIR_run (b : Bool) (name : String) : (⟨name, atandIR b⟩ : Fn1D).run = atandF b :=
  quickOddIR_eval (fun _ _ _ => atanDIR_eval b _ _ _ _ _) (fun _ _ _ => atandOut_eval _ _) name

private theorem coreArgs_eval {lo len : BitVec 64} {c : Nat} {K : Exp [.f64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64} (pool : Nat → Binary32)
    (hK : ∀ (a x : Binary64) (ρ : Env [.u64, .u64, .f64]), K.evalP pool (.cons a (.cons x ρ)) = k a x)
    (w u : BitVec 64) (x : Binary64) (h : (w - lo).toNat < len.toNat) :
    (Exp.let_ "x" (.ite (.ult (.isub (v# 0) (.word lo)) (.word len)) (v# 2) (.f64 c))
      (.let_ "a" (.ofBits64 (.ite (.ult (.isub (v# 1) (.word lo)) (.word len)) (v# 1) (.word lo))) K)).evalP
      pool (.cons w (.cons u (.cons x .nil))) = k (d64 w.toNat) x := by
  rw [a64let_eval, a64let_eval, hK]
  refine congrArg₂ (fun (v : BitVec 64) y => k (d64 v.toNat) y) ?_ ?_
  · refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rfl
  · refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rfl

theorem acosdIR_run (b : Bool) (n name : String) : (⟨name, acosdIR b n⟩ : Fn1D).run = acosdF b := by
  funext x
  show (acosdIR b n).evalP _ (.cons x .nil) = _
  unfold acosdIR acosdF quickAcospiF
  rw [a64let_eval, a64let_eval]
  by_cases h : (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · exact coreArgs_eval _ (acosDIR_eval b n _) (absW x) (bits64 x) x h
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans (acosdOut_eval _ x)
    exact decide_eq_false h

end Mathri.Special.ArcDeg.F64
