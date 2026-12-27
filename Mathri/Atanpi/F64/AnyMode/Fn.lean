/-
**The binary64 `atanpi` in every rounding mode**: below `2^-500` the integer toward-zero value of
`|x|/π` (`Mathri.Atanpi.tinyIR`), from `2^61` on `±1/2` moved by `∓2^-1074`, and between them the
double-double of `arctan x` (`Mathri.Atan.amHL`) times `1/π` (`ivMul`).
* `atpF` is faithful: the directed modes of every `_pN` (`Mathri.AltMode64`);
* `atpCR` is rounded in the mode or NaN, from `2^-1019` on: those of `_cr` (`Mathri.AltDir64`).
-/
module

public import Mathri.Atan.F64.AnyMode.Fn
public import Mathri.Atanpi.F64.AnyMode.Mul
public import Mathri.Atanpi.F64.LinTiny
public import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- The words of `2^-500`, `2^61` and `1/2`. -/
def wIvTiny : Nat := 0x20b0000000000000
def wIvBig : Nat := 0x43c0000000000000
def wIvHalf : BitVec 64 := 0x3fe0000000000000#64

/-- `|x|/π` toward zero with the sign of `x`, for small `x`. -/
noncomputable def atpTiny (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (tpOut true (bits64 x).toNat)

/-- `±2^-1074` with the sign of `x`. -/
noncomputable def atpEta (x : Binary64) : Binary64 :=
  .ofNatBits (1#64 ^^^ (bits64 x &&& 0x8000000000000000#64)).toNat

/-- `±1/2` with the sign of `x`, moved toward zero. -/
noncomputable def atpFar (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add
    (.ofNatBits (wIvHalf ^^^ (bits64 x &&& 0x8000000000000000#64)).toNat)
    (.ofNatBits (0x8000000000000001#64 ^^^ (bits64 x &&& 0x8000000000000000#64)).toNat) m

/-- The double-double of `atanpi x` between the two ends. -/
noncomputable def atpHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  ivMul m (amHL m x).1 (amHL m x).2

/-- The faithful function. -/
noncomputable def atpF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny then atpTiny x
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
    fixDD m (atpHL m x).1 (atpHL m x).2
  else atpFar m x

/-- The rounded function, or NaN. -/
noncomputable def atpCR (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny then
    ExecFloat.Binary.add (atpTiny x) (atpEta x) m
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
    zivDD m (ExecFloat.Binary.ofNatBits wIvE) (atpHL m x).1 (atpHL m x).2
  else atpFar m x

/-! ## The programs -/

/-- `atpTiny`. -/
def atpTinyIR : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-500: |x|/pi toward zero on integers, with the sign of x.") <|
    .let_ "ux" (.bits64 (v# 0)) (tinyIR true [.u64, .f64])

theorem atpTinyIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64)
    (h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny) :
    atpTinyIR.evalM m pool (.cons x .nil) = atpTiny x := by
  have hE : Mathri.Atan.arcE (bits64 x).toNat ≤ 1000 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h
    unfold wIvTiny at h
    unfold Mathri.Atan.arcE
    omega
  unfold atpTinyIR atpTiny
  simp only [Exp.evalM]
  rw [Exp.evalM_of_noRnd _ _ _ (by
    unfold tinyIR
    exact Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _)]
  exact tinyIR_eval pool true _ rfl hE

/-- `atpEta`, on top of `x`. -/
def atpEtaIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.word 1#64) (.and (.bits64 x) (.word 0x8000000000000000#64)))

/-- `atpFar`. -/
def atpFarIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "|x| >= 2^61: atanpi x is +-1/2 minus less than 2^-62 toward zero.") <|
    .add64 (.ofBits64 (.xor (.word wIvHalf) (.and (.bits64 x) (.word 0x8000000000000000#64))))
      (.ofBits64 (.xor (.word 0x8000000000000001#64)
        (.and (.bits64 x) (.word 0x8000000000000000#64))))

/-- `ivMul` of the arc on `[l, h]`, then `body` on `[s, p, l, h, …]`. -/
def atpMid {Γ : List Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: Γ) .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["p", "s"]) ivMulIR body

/-- The program around the two endings: `tiny` below `2^-500` and `mid` up to `2^61`. -/
def atpIR (tiny : Exp [.f64] .f64) (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64) :
    Exp [.f64] .f64 :=
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word 0x20b0000000000000#64)) false)
    tiny
    (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
        (.word 0x43c0000000000000#64)) true)
      (amHLCall (v# 0) (atpMid mid))
      (atpFarIR (v# 0)))

/-- The faithful program. -/
def atpFn (name : String) : Fn1D := ⟨name, atpIR atpTinyIR fixDDIR⟩

/-- The rounded program. -/
def atpCRFn (name : String) : Fn1D :=
  ⟨name, atpIR (.add64 atpTinyIR (atpEtaIR (v# 0))) (zivDDIR wIvE)⟩

private theorem atp_runM (tiny : Exp [.f64] .f64) (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64)
    (m : Mode) (x : Binary64) (t e : Binary64) (g : Binary64 → Binary64 → Binary64)
    (ht : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny →
      tiny.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = t)
    (hm : mid.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (atpHL m x).2 (.cons (atpHL m x).1 (.cons (amHL m x).2 (.cons (amHL m x).1
        (.cons x .nil))))) = g (atpHL m x).1 (atpHL m x).2)
    (he : e = atpFar m x) :
    (atpIR tiny mid).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny then t
      else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
        g (atpHL m x).1 (atpHL m x).2
      else e := by
  have mid_eq : (amHLCall (Γ := [.f64]) (v# 0) (atpMid mid)).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = g (atpHL m x).1 (atpHL m x).2 := by
    rw [amHLCall_evalM]
    simp only [atpMid, Exp.evalM, Env.get, ivMulIR_evalM, Env.pushT, List.reverseAux]
    exact hm
  have far_eq : (atpFarIR (Γ := [.f64]) (v# 0)).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = atpFar m x := by
    simp only [atpFarIR, Exp.evalM, Env.get, atpFar]
  unfold atpIR
  simp only [Exp.evalM, Env.get]
  rw [mid_eq, far_eq, he]
  rw [show (0x20b0000000000000#64).toNat = wIvTiny from rfl,
    show (0x43c0000000000000#64).toNat = wIvBig from rfl]
  simp only [decide_eq_true_eq]
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny
  · rw [ite_eq_left h, ite_eq_left h]
    exact ht h
  · rw [ite_eq_right h, ite_eq_right h]

theorem atpFn_runM (name : String) (m : Mode) (x : Binary64) : (atpFn name).runM m x = atpF m x :=
  atp_runM _ _ m x _ _ (fixDD m) (fun h => atpTinyIR_evalM m _ x h) (by
    simp only [fixDDIR_evalM]) rfl

theorem atpCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (atpCRFn name).runM m x = atpCR m x :=
  atp_runM _ _ m x _ _ (zivDD m (ExecFloat.Binary.ofNatBits wIvE)) (fun h => by
    simp only [Exp.evalM, atpTinyIR_evalM m _ x h, atpEtaIR, Env.get, atpEta]) (by
    simp only [zivDDIR_evalM]) rfl

end Mathri.Atanpi.F64.AnyMode
