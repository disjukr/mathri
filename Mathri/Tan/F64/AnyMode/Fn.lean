/-
The binary64 `tan` of every rounding mode, as MathriIR programs and their Lean models: for
`|x| < 2^29`, one reduction and one evaluation of the polynomials (`anRed`), two rows of the sine's
table, `k` for `sin` and `k + 64` for `cos` (`anRow`), and the quotient of the two double-doubles
(`Mathri.Tan.qtDD`); then

* `tanAnyFn` ends with `Mathri.F64.fixDD`, faithful: the directed modes of every `_pN`
  (`Mathri.AltMode64`);
* `tanAnyCRFn` ends with `Mathri.F64.zivDD`, rounded in the mode or NaN: those of `_cr`
  (`Mathri.AltDir64`).
-/
module

public import Mathri.Tan.F64.AnyMode.Side
public import Mathri.Tan.F64.AnyMode.Quot

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- `(q, t)` close to `tan x`. -/
noncomputable def tanAnyQT (ws : List (BitVec 64)) (m : Mode) (x : Binary64) :
    Binary64 × Binary64 :=
  qtDD m (anHL ws m x 0#32).1 (anHL ws m x 0#32).2 (anHL ws m x 64#32).1 (anHL ws m x 64#32).2

/-- The faithful function: `x` below `2^-27`. -/
noncomputable def tanAnyF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3e40000000000000#64).toNat then x
  else
    let qt := tanAnyQT ws m x
    fixDD m qt.1 qt.2

/-- The width of the rounding test, `768·2^-69 = 1.5·2^-60`. -/
def wTanE : Nat := 0x3c38000000000000

/-- The rounded function, or NaN. -/
noncomputable def tanAnyCR (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  let qt := tanAnyQT ws m x
  zivDD m (ExecFloat.Binary.ofNatBits wTanE) qt.1 qt.2

/-! ## The programs -/

/-- `(q, t)` by calls on `x`, then `body` on `[t, q, …]`. -/
def tanAnyCall {Γ : List Ty} {t : Ty} (ws : List (BitVec 64)) (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
      t) : Exp Γ t :=
  anRedCall x (anRowCall ws true (v# 3) (v# 2) (v# 1) (v# 0)
    (anRowCall ws true (.iadd (v# 5) (.word (64#32))) (v# 4) (v# 3) (v# 2)
      (qtCall (v# 3) (v# 2) (v# 1) (v# 0) body)))

theorem tanAnyCall_evalM {Γ : List Ty} {t : Ty} (ws : List (BitVec 64)) (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
      t) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    ∃ a b c d e f g k, (tanAnyCall ws x body).evalM m pool ρ =
      body.evalM m pool (.cons (tanAnyQT ws m (x.evalM m pool ρ)).2
        (.cons (tanAnyQT ws m (x.evalM m pool ρ)).1
          (.cons a (.cons b (.cons c (.cons d (.cons e (.cons f (.cons g (.cons k ρ)))))))))) := by
  set y := x.evalM m pool ρ with hy
  refine ⟨(anHL ws m y 64#32).2, (anHL ws m y 64#32).1, (anHL ws m y 0#32).2,
    (anHL ws m y 0#32).1, (anRed m y).2.2.2, (anRed m y).2.2.1, (anRed m y).2.1, (anRed m y).1, ?_⟩
  unfold tanAnyCall
  rw [anRedCall_evalM, anRowCall_evalM, anRowCall_evalM, qtCall_evalM, ← hy]
  simp only [tanAnyQT, anHL_eq_anRow, BitVec.add_zero]
  rfl

/-- The faithful program. -/
def tanAnyFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
      (.word (0x3e40000000000000#64))) false)
    (.note (.rem "tan x rounds to x or its neighbour below 2^-27.") (v# 0))
    (tanAnyCall ws (v# 0) fixDDIR)⟩

theorem tanAnyFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanAnyFn ws name).runM m x = tanAnyF ws m x := by
  unfold tanAnyFn Fn1D.runM tanAnyF
  obtain ⟨a, b, c, d, e, f, g, k, h⟩ := tanAnyCall_evalM (t := .f64) (Γ := [.f64]) ws (v# 0) fixDDIR
    m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
  simp only [Exp.evalM, Env.get, h, fixDDIR_evalM, decide_eq_true_eq]

/-- The rounded program. -/
def tanAnyCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  tanAnyCall ws (v# 0) (zivDDIR wTanE)⟩

theorem tanAnyCRFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanAnyCRFn ws name).runM m x = tanAnyCR ws m x := by
  unfold tanAnyCRFn Fn1D.runM tanAnyCR
  obtain ⟨a, b, c, d, e, f, g, k, h⟩ := tanAnyCall_evalM (t := .f64) (Γ := [.f64]) ws (v# 0)
    (zivDDIR wTanE) m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
  simp only [h, zivDDIR_evalM, Exp.evalM, Env.get]

end Mathri.Tan
