/-
The binary64 `sinpi`, `cospi` and `tanpi` of every rounding mode, as MathriIR programs and their
Lean models. For `|x|` up to `2^28 - 1`, one reduction `x = k/128 + r` and one evaluation of the
polynomials (`piAnyRed`), then one row of the sine's table (`Mathri.Tan.anRow`), `k` for `sinpi`
and `k + 64` for `cospi`, or both and the quotient for `tanpi`. The `…Fn` end with
`Mathri.F64.fixDD`, faithful: the directed modes of every `_pN` (`Mathri.AltMode64`); the `…CRFn`
end with `Mathri.F64.zivDD`, rounded in the mode or NaN: those of `_cr` (`Mathri.AltDir64`).
Below `2^-60`, `sinpi` and `tanpi` are `RZ(πx)` on integers (`Mathri.Pi.tinyWordZ`); below
`2^-30`, `cospi` is `1`, or `1 - 2^-60` rounded in the mode.
-/
module

public import Mathri.Pi.F64.AnyMode.Red
public import Mathri.Pi.F64.AnyMode.Tiny
public import Mathri.Tan.F64.AnyMode.Fn
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- `(k, r0, rh, v, c)`: the reduction and the polynomials, with FMA (`f`) or without. -/
noncomputable def piAnyRed (m : Mode) (f : Bool) (x : Binary64) :
    BitVec 32 × Binary64 × Binary64 × Binary64 × Binary64 :=
  let kf := near36K m (piS m f x)
  let r0 := piR0 m f kf x
  let rh := piRh m r0
  let rl := piRl m f r0 (piRlo m f kf x r0) rh
  let p := anPoly m f (ExecFloat.Binary.add rh rl m) rl
  ((near36B (piS m f x) >>> 16).setWidth 32, r0, rh, p.1, p.2)

/-- `(h, l)` at the row `k + off`. -/
noncomputable def piHL (ws : List (BitVec 64)) (m : Mode) (f : Bool) (x : Binary64)
    (off : BitVec 32) : Binary64 × Binary64 :=
  anRow ws m f ((piAnyRed m f x).1 + off) (piAnyRed m f x).2.2.1 (piAnyRed m f x).2.2.2.1
    (piAnyRed m f x).2.2.2.2

/-- `(q, t)` close to `tan(πx)`. -/
noncomputable def piQT (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  qtDD m (piHL ws m true x 0#32).1 (piHL ws m true x 0#32).2 (piHL ws m true x 64#32).1
    (piHL ws m true x 64#32).2

/-- Zero just when `r = 0` and `k` is `want` in its bits of `mask`. -/
def piExW (r0 : Binary64) (k mask want : BitVec 32) : BitVec 64 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r0) <<< 1) ||| ((k &&& mask) ^^^ want).setWidth 64

/-- A zero with the sign of `x`. -/
def piZero (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat

/-- The word of `tan(πx)` at a multiple `k/128` of `1/2`: a pole or a zero. -/
def piTanW (x : Binary64) (k : BitVec 32) : BitVec 64 :=
  (if k &&& 64#32 = 0#32 then
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64
    else 0x7ff0000000000000#64) ^^^ ((k.setWidth 64 <<< 56) &&& 0x8000000000000000#64)

/-- The words `|x|` is compared with: `2^-60` and `2^-30`. -/
def wAnPiTiny : BitVec 64 := 0x3c30000000000000#64

@[inherit_doc wAnPiTiny]
def wAnCosTiny : BitVec 64 := 0x3e10000000000000#64

/-- `1`. -/
def wAnOne : Nat := 0x3ff0000000000000

/-- `2^-60`. -/
def wAnEps : Nat := 0x3c30000000000000

/-- The faithful `sin(πx)`. -/
noncomputable def sinpiAnyF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnPiTiny x then
    ExecFloat.Binary.ofNatBits (tinyWordZ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat)
  else if piExW (piAnyRed m true x).2.1 (piAnyRed m true x).1 127#32 0#32 = 0#64 then piZero x
  else fixDD m (piHL ws m true x 0#32).1 (piHL ws m true x 0#32).2

/-- The faithful `cos(πx)`. -/
noncomputable def cospiAnyF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnCosTiny x then ExecFloat.Binary.ofNatBits wAnOne
  else if piExW (piAnyRed m true x).2.1 (piAnyRed m true x).1 127#32 64#32 = 0#64 then
    ExecFloat.Binary.ofNatBits 0
  else fixDD m (piHL ws m true x 64#32).1 (piHL ws m true x 64#32).2

/-- The faithful `tan(πx)`. -/
noncomputable def tanpiAnyF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnPiTiny x then
    ExecFloat.Binary.ofNatBits (tinyWordZ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat)
  else if piExW (piAnyRed m true x).2.1 (piAnyRed m true x).1 63#32 0#32 = 0#64 then
    ExecFloat.Binary.ofNatBits (piTanW x (piAnyRed m true x).1).toNat
  else fixDD m (piQT ws m x).1 (piQT ws m x).2

/-- `sin(πx)` rounded in the mode, or NaN. -/
noncomputable def sinpiAnyCR (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if piExW (piAnyRed m true x).2.1 (piAnyRed m true x).1 127#32 0#32 = 0#64 then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else zivDD m (ExecFloat.Binary.ofNatBits wAnE) (piHL ws m true x 0#32).1 (piHL ws m true x 0#32).2

/-- `cos(πx)` rounded in the mode, or NaN. -/
noncomputable def cospiAnyCR (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnCosTiny x then
    ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wAnOne) (ExecFloat.Binary.ofNatBits wAnEps) m
  else if piExW (piAnyRed m true x).2.1 (piAnyRed m true x).1 127#32 64#32 = 0#64 then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else zivDD m (ExecFloat.Binary.ofNatBits wAnE) (piHL ws m true x 64#32).1 (piHL ws m true x 64#32).2

/-- `tan(πx)` rounded in the mode, or NaN. -/
noncomputable def tanpiAnyCR (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if piExW (piAnyRed m true x).2.1 (piAnyRed m true x).1 63#32 0#32 = 0#64 then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else zivDD m (ExecFloat.Binary.ofNatBits wTanE) (piQT ws m x).1 (piQT ws m x).2

/-! ## The programs -/

/-- `piAnyRed`, on `[x]`. -/
def piRedIR (f : Bool) : Exp [.f64] (.tup [.u32, .f64, .f64, .f64, .f64]) :=
  .note (.rem "Reduction, in any rounding mode: x = k/128 + r. s = x*128 + 1.5*2^36 keeps 16 bits \
      below the integer part; k rounds it to nearest on its word b.") <|
    .let_ "s" (maIR f (v# 0) (.f64 wAn128) (.f64 wSh36))
  (.let_ "b" (.iadd (.bits64 (v# 0)) (.word (0x8000#64)))
  (.let_ "kf" (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64)))) (.f64 wSh36))
  (.note (.rem "r = r0 + rlo, and pi*r = rh + rl.") <|
    .let_ "r0" (maIR f (v# 0) (.f64 wAnN128th) (v# 3))
  (.let_ "t" (maIR f (v# 1) (.f64 wAn128th) (v# 0))
  (.let_ "rlo" (.sub64 (v# 5) (v# 0))
  (.let_ "rh" (.mul64 (v# 2) (.f64 wAnPIh))
  (.let_ "e" (peIR f (v# 3) (.f64 wAnPIh) (v# 0))
  (.let_ "g" (maIR f (v# 4) (.f64 wAnPIl) (v# 0))
  (.let_ "rl" (maIR f (v# 3) (.f64 wAnPIh) (v# 0))
  (.let_ "r" (.add64 (v# 3) (v# 0))
  (.note (.rem "\nPolynomials: v ~ sin r - r + rl and c ~ cos r - 1.") <|
    .let_ "z" (.mul64 (v# 0) (v# 0))
  (.let_ "r3" (.mul64 (v# 1) (v# 0))
  (.let_ "z4" (.mul64 (v# 1) (v# 1))
  (.let_ "v" (maIR f (v# 1) (maIR f (v# 2) (maIR f (v# 2) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 4))
  (.let_ "c" (.mul64 (v# 3) (maIR f (v# 1) (.f64 wqC6) (maIR f (v# 3) (.f64 wqC4) (.f64 wNH))))
    (.tcons (.trunc (.shr (v# 14) 16)) (.tcons (v# 12) (.tcons (v# 9) (.tcons (v# 1)
      (.tcons (v# 0) .tnil)))))
    )))))))))))))))

theorem piRedIR_evalM (f : Bool) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (piRedIR f).evalM m pool (.cons x .nil) =
      ((piAnyRed m f x).1, (piAnyRed m f x).2.1, (piAnyRed m f x).2.2.1, (piAnyRed m f x).2.2.2.1,
        (piAnyRed m f x).2.2.2.2, ()) := by
  simp only [piRedIR, Exp.evalM, Env.get, piAnyRed, anPoly, maIR_evalM, peIR_evalM, piS, piR0, piRlo, piRh, piRl, near36K,
    near36B]

/-- `piAnyRed` of `x` by a call, then `body` on `[c, v, rh, r0, k, …]`. -/
def piRedCall {Γ : List Ty} {t : Ty} (f : Bool) (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.u32, .f64, .f64, .f64, .f64]) (names := ["k", "r0", "rh", "v", "c"])
    (.call (ps := [.f64]) (params := ["x"]) (if f then "pi64_any_red" else "pi64_any_nf_red") .hot (piRedIR f) (.tcons x .tnil)) body

theorem piRedCall_evalM {Γ : List Ty} {t : Ty} (f : Bool) (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ) t) (m : Mode) (pool : Nat → Binary32)
    (ρ : Env Γ) : (piRedCall f x body).evalM m pool ρ =
      body.evalM m pool (.cons (piAnyRed m f (x.evalM m pool ρ)).2.2.2.2
        (.cons (piAnyRed m f (x.evalM m pool ρ)).2.2.2.1
          (.cons (piAnyRed m f (x.evalM m pool ρ)).2.2.1
            (.cons (piAnyRed m f (x.evalM m pool ρ)).2.1
              (.cons (piAnyRed m f (x.evalM m pool ρ)).1 ρ))))) :=
  congrArg (fun p : BitVec 32 × Binary64 × Binary64 × Binary64 × Binary64 × Unit =>
      body.evalM m pool (.cons p.2.2.2.2.1 (.cons p.2.2.2.1 (.cons p.2.2.1 (.cons p.2.1
        (.cons p.1 ρ))))))
    (piRedIR_evalM f m pool (x.evalM m pool ρ))

/-- The test `piExW r0 k mask want = 0`. -/
def piExIR {Γ : List Ty} (r0 : Exp Γ .f64) (k : Exp Γ .u32) (mask want : BitVec 32) : Exp Γ .bool :=
  .expect (.eq (.or (.shl (.bits64 r0) 1) (.zext (.xor (.and k (.word mask)) (.word want))))
    (.word (0#64))) false

/-- A zero with the sign of `x`. -/
def piZeroIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 x) (.word (0x8000000000000000#64)))

/-- `piTanW` as a binary64. -/
def piTanIR {Γ : List Ty} (x : Exp Γ .f64) (k : Exp Γ .u32) : Exp Γ .f64 :=
  .ofBits64 (.xor (.ite (.eq (.and k (.word (64#32))) (.word (0#32)))
      (.and (.bits64 x) (.word (0x8000000000000000#64))) (.word (0x7ff0000000000000#64)))
    (.and (.shl (.zext k) 56) (.word (0x8000000000000000#64))))

/-- NaN. -/
def piNaNIR {Γ : List Ty} : Exp Γ .f64 := .ofBits64 (.word (0x7ff8000000000000#64))

/-- `|x| < 2^-60` or `2^-30`, on the word. -/
def piLtIR {Γ : List Ty} (x : Exp Γ .f64) (b : BitVec 64) : Exp Γ .bool :=
  .expect (.ult (.and (.bits64 x) (.word (0x7fffffffffffffff#64))) (.word b)) false

/-- The row `k + off`, then `end_` on `(h, l)`. -/
def piOneIR (ws : List (BitVec 64)) (off : BitVec 32)
    (end_ : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64] .f64) :
    Exp [.f64, .f64, .f64, .f64, .u32, .f64] .f64 :=
  anRowCall ws true (.iadd (v# 4) (.word off)) (v# 2) (v# 1) (v# 0) end_

/-- The two rows, the quotient, then `end_` on `(q, t)`. -/
def piTwoIR (ws : List (BitVec 64))
    (end_ : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64] .f64) :
    Exp [.f64, .f64, .f64, .f64, .u32, .f64] .f64 :=
  anRowCall ws true (v# 4) (v# 2) (v# 1) (v# 0)
    (anRowCall ws true (.iadd (v# 6) (.word (64#32))) (v# 4) (v# 3) (v# 2)
      (qtCall (v# 3) (v# 2) (v# 1) (v# 0) end_))

/-- The faithful `sinpi`. -/
def sinpiAnyFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .ite (piLtIR (v# 0) wAnPiTiny)
    (.let_ "ux" (.bits64 (v# 0)) (tinyZCallP [.f64]))
    (piRedCall true (v# 0)
      (.ite (piExIR (v# 3) (v# 4) 127#32 0#32) (piZeroIR (v# 5)) (piOneIR ws 0#32 fixDDIR)))⟩

/-- The faithful `cospi`. -/
def cospiAnyFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .ite (piLtIR (v# 0) wAnCosTiny)
    (.note (.rem "cos(pi*x) rounds to 1 or its neighbour below 2^-30.") (.f64 wAnOne))
    (piRedCall true (v# 0)
      (.ite (piExIR (v# 3) (v# 4) 127#32 64#32) (.f64 0) (piOneIR ws 64#32 fixDDIR)))⟩

/-- The faithful `tanpi`. -/
def tanpiAnyFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .ite (piLtIR (v# 0) wAnPiTiny)
    (.let_ "ux" (.bits64 (v# 0)) (tinyZCallP [.f64]))
    (piRedCall true (v# 0)
      (.ite (piExIR (v# 3) (v# 4) 63#32 0#32) (piTanIR (v# 5) (v# 4)) (piTwoIR ws fixDDIR)))⟩

/-- The rounded `sinpi`. -/
def sinpiAnyCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piRedCall true (v# 0)
    (.ite (piExIR (v# 3) (v# 4) 127#32 0#32) piNaNIR (piOneIR ws 0#32 (zivDDIR wAnE)))⟩

/-- The rounded `cospi`. -/
def cospiAnyCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .ite (piLtIR (v# 0) wAnCosTiny)
    (.note (.rem "cos(pi*x) is just below 1: 1 - 2^-60 rounds alike.")
      (.sub64 (.f64 wAnOne) (.f64 wAnEps)))
    (piRedCall true (v# 0)
      (.ite (piExIR (v# 3) (v# 4) 127#32 64#32) piNaNIR (piOneIR ws 64#32 (zivDDIR wAnE))))⟩

/-- The rounded `tanpi`. -/
def tanpiAnyCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piRedCall true (v# 0)
    (.ite (piExIR (v# 3) (v# 4) 63#32 0#32) piNaNIR (piTwoIR ws (zivDDIR wTanE)))⟩

/-! ## The programs compute the models -/

private theorem piExIR_evalM {Γ : List Ty} (r0 : Exp Γ .f64) (k : Exp Γ .u32)
    (mask want : BitVec 32)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piExIR r0 k mask want).evalM m pool ρ =
      decide (piExW (r0.evalM m pool ρ) (k.evalM m pool ρ) mask want = 0#64) := by
  simp only [piExIR, piExW, Exp.evalM]
  rfl

private theorem piLtIR_evalM {Γ : List Ty} (x : Exp Γ .f64) (b : BitVec 64)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piLtIR x b).evalM m pool ρ = decide (alt64Cond b (x.evalM m pool ρ)) := by
  simp only [piLtIR, alt64Cond, Exp.evalM]
  rfl

private theorem piTanIR_evalM {Γ : List Ty} (x : Exp Γ .f64) (k : Exp Γ .u32)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piTanIR x k).evalM m pool ρ =
      ExecFloat.Binary.ofNatBits (piTanW (x.evalM m pool ρ) (k.evalM m pool ρ)).toNat := by
  simp only [piTanIR, piTanW, Exp.evalM]
  by_cases h : k.evalM m pool ρ &&& 64#32 = 0#32
  · simp only [h, decide_true, ite_true]
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]

private theorem piOne_fix (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (x : Binary64)
    (off : BitVec 32) :
    (piOneIR ws off fixDDIR).evalM m pool (.cons (piAnyRed m true x).2.2.2.2
        (.cons (piAnyRed m true x).2.2.2.1 (.cons (piAnyRed m true x).2.2.1 (.cons (piAnyRed m true x).2.1
          (.cons (piAnyRed m true x).1 (.cons x .nil)))))) =
      fixDD m (piHL ws m true x off).1 (piHL ws m true x off).2 := by
  unfold piOneIR
  rw [anRowCall_evalM, fixDDIR_evalM]
  rfl

private theorem piOne_ziv (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (x : Binary64)
    (off : BitVec 32) (w : Nat) :
    (piOneIR ws off (zivDDIR w)).evalM m pool (.cons (piAnyRed m true x).2.2.2.2
        (.cons (piAnyRed m true x).2.2.2.1 (.cons (piAnyRed m true x).2.2.1 (.cons (piAnyRed m true x).2.1
          (.cons (piAnyRed m true x).1 (.cons x .nil)))))) =
      zivDD m (ExecFloat.Binary.ofNatBits w) (piHL ws m true x off).1 (piHL ws m true x off).2 := by
  unfold piOneIR
  rw [anRowCall_evalM, zivDDIR_evalM]
  rfl

private theorem piTwo_eval (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (x : Binary64)
    (end_ : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64] .f64)
    (f : Binary64 → Binary64 → Binary64)
    (h : ∀ ρ, end_.evalM m pool ρ = f (ρ.get (.succ .zero)) (ρ.get .zero)) :
    (piTwoIR ws end_).evalM m pool (.cons (piAnyRed m true x).2.2.2.2
        (.cons (piAnyRed m true x).2.2.2.1 (.cons (piAnyRed m true x).2.2.1 (.cons (piAnyRed m true x).2.1
          (.cons (piAnyRed m true x).1 (.cons x .nil)))))) =
      f (piQT ws m x).1 (piQT ws m x).2 := by
  unfold piTwoIR
  rw [anRowCall_evalM, anRowCall_evalM, qtCall_evalM, h]
  simp only [Exp.evalM, Env.get, piQT, piHL, BitVec.add_zero]

theorem sinpiAnyFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (sinpiAnyFn ws name).runM m x = sinpiAnyF ws m x := by
  unfold sinpiAnyFn Fn1D.runM sinpiAnyF
  rw [Exp.evalM, piLtIR_evalM]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs with h h2
  · refine anTinyZCall_evalM m _ _ ?_
    unfold alt64Cond wAnPiTiny at h
    rw [BitVec.toNat_and] at h
    change _ &&& (2 ^ 63 - 1) < 963 * 2 ^ 52 at h
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h
  all_goals
    rw [piRedCall_evalM]
    simp only [Exp.evalM, piExIR_evalM, Env.get, decide_eq_true_eq]
  · rw [ite_eq_left h2]; simp only [piZeroIR, piZero, Exp.evalM, Env.get]
  · rw [ite_eq_right h2, piOne_fix]

theorem cospiAnyFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (cospiAnyFn ws name).runM m x = cospiAnyF ws m x := by
  unfold cospiAnyFn Fn1D.runM cospiAnyF
  rw [Exp.evalM, piLtIR_evalM]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, piRedCall_evalM, piExIR_evalM, piOne_fix]

theorem tanpiAnyFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanpiAnyFn ws name).runM m x = tanpiAnyF ws m x := by
  unfold tanpiAnyFn Fn1D.runM tanpiAnyF
  rw [Exp.evalM, piLtIR_evalM]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs with h h2
  · refine anTinyZCall_evalM m _ _ ?_
    unfold alt64Cond wAnPiTiny at h
    rw [BitVec.toNat_and] at h
    change _ &&& (2 ^ 63 - 1) < 963 * 2 ^ 52 at h
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h
  all_goals
    rw [piRedCall_evalM]
    simp only [Exp.evalM, piExIR_evalM, Env.get, decide_eq_true_eq]
  · rw [ite_eq_left h2, piTanIR_evalM]; simp only [Exp.evalM, Env.get]
  · rw [ite_eq_right h2]
    exact piTwo_eval ws m _ x fixDDIR (fixDD m) fun ρ => by
      cases ρ with | cons a ρ => cases ρ with | cons b ρ => exact fixDDIR_evalM ..

theorem sinpiAnyCRFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (sinpiAnyCRFn ws name).runM m x = sinpiAnyCR ws m x := by
  unfold sinpiAnyCRFn Fn1D.runM sinpiAnyCR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, piRedCall_evalM, piExIR_evalM, piOne_ziv,
    piNaNIR]

theorem cospiAnyCRFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (cospiAnyCRFn ws name).runM m x = cospiAnyCR ws m x := by
  unfold cospiAnyCRFn Fn1D.runM cospiAnyCR
  rw [Exp.evalM, piLtIR_evalM]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, piRedCall_evalM, piExIR_evalM, piOne_ziv,
    piNaNIR]

theorem tanpiAnyCRFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanpiAnyCRFn ws name).runM m x = tanpiAnyCR ws m x := by
  unfold tanpiAnyCRFn Fn1D.runM tanpiAnyCR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, piRedCall_evalM, piExIR_evalM, piNaNIR]
  split_ifs
  · rfl
  · exact piTwo_eval ws m _ x (zivDDIR wTanE) (zivDD m (ExecFloat.Binary.ofNatBits wTanE))
      fun ρ => by
        cases ρ with | cons a ρ => cases ρ with | cons b ρ => exact zivDDIR_evalM ..

end Mathri.Pi
