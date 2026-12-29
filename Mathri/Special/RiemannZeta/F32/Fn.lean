/-
The binary32 `riemann_zeta` as a MathriIR program (`fn`, with FMA or without) and its Lean model (`zetaF`),
in binary64 with one rounding at the end. For `-80 ≤ s < 32`, `s ≠ 1`, the cell is that of the nearest
even integer `c`, a row of the table: `c` and 15 coefficients of a polynomial `P` in `h = s - c`,
`|h| ≤ 1`, evaluated by Estrin's scheme:

    c < 0     ζ(s) = h·P(h), so that the trivial zeros are exact
    c ≥ 0     ζ(s) = 1/(s - 1) + P(h)

Both are computed and one selected. Else

    s = 1             +∞, with the division by zero
    s ≥ 32, +∞        1
    s < -80           +0 at the even integers, else ±∞ by the sign of sin(πs/2)
    -∞, NaN           NaN
-/
module

public import Mathri.Special.RiemannZeta.Estrin
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The binary64 constant of the word `w`. -/
abbrev c64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- `1.5·2^20 + 81`, `1`, `1.5·2^28`. -/
def wSh : Nat := 0x4138005100000000
def wOne : Nat := 0x3ff0000000000000
def wSg : Nat := 0x41b8000000000000

/-! ## The model -/

/-- The table's entry `r + k`. -/
def rowF (T : List (BitVec 64)) (r : BitVec 32) (k : Nat) : Binary64 :=
  c64 (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat

/-- The row of `x`, from the binary64 `x + 1.5·2^20 + 81`. -/
def rowI (s : Binary64) : BitVec 32 :=
  (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) >>> 33).setWidth 32 &&& 0x3f#32) <<< 4

/-- The powers of `h`. -/
def pwF (h : Binary64) : ℕ → Binary64 :=
  pw4 h (h * h) (h * h * (h * h)) (h * h * (h * h) * (h * h * (h * h)))

/-- The polynomial of the row `r` at `h`. -/
def polF (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (h : Binary64) : Binary64 :=
  est .nearest fma (pwF h) 4 ((List.range 15).map fun k => rowF T r (k + 1))

/-- The value on the main range. -/
def mainF (fma : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let r := rowI (x + c64 wSh)
  let h := x - rowF T r 0
  if r.toNat < (640#32).toNat then h * polF fma T r h else c64 wOne / (x - c64 wOne) + polF fma T r h

/-- Below `-80`: from the word of `x + 1.5·2^28`, whose low 26 bits are `x mod 4`. -/
def farF (ux : BitVec 32) (x : Binary64) : Binary32 :=
  if ux.toNat < (0xcc000000#32).toNat then
    let w := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + c64 wSg))).setWidth 32
    if w &&& 0x1ffffff#32 = 0#32 then ExecFloat.Binary.ofNatBits (0#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7f800000#32 ||| ((w <<< 6) &&& 0x80000000#32)).toNat
  else ExecFloat.Binary.ofNatBits (0#32).toNat

/-- The model. -/
def zetaF (fma : Bool) (T : List (BitVec 64)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (if ux.toNat < (0x42000000#32).toNat then true
      else decide ((ux - 0x80000000#32).toNat < (0x42a00001#32).toNat)) then
    if ux = 0x3f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else rndF (mainF fma T (extF x))
  else if ux.toNat < (0x7f800001#32).toNat then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
  else if (ux - 0x80000000#32).toNat < (0x7f800000#32).toNat then farF ux (extF x)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- `rowF` at the variable `r`. -/
def rowIR (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (k : Nat) : Exp Γ .f64 :=
  .ofBits64 (.table "riemann_zetaf" T (.iadd r (.word (BitVec.ofNat 32 k))))

/-- `mainF`, on `[x, …]`. -/
def mainIR (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "The row of the nearest even integer c: c, then the coefficients of P in h = x - c.") <|
  .let_ "r" (.shl (.and (.trunc (.shr (.bits64 (.add64 (v# 0) (.f64 wSh))) 33)) (.word 0x3f#32)) 4) <|
  .let_ "h" (.sub64 (v# 1) (rowIR T (v# 0) 0)) <|
  .let_ "h2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "h4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "h8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "p" (estIR fma pw4IR 4
    ((List.range 15).map fun k => rowIR T (v# 4) (k + 1))) <|
  .note (.rem "\nzeta(x) is h P(h) at c < 0, the first 40 rows, and 1/(x - 1) + P(h) from c = 0 on.") <|
  .let_ "neg" (.mul64 (v# 4) (v# 0)) <|
  .let_ "pos" (.add64 (.div64 (.f64 wOne) (.sub64 (v# 7) (.f64 wOne))) (v# 1)) <|
  .ite (.ult (v# 7) (.word 640#32)) (v# 1) (v# 0)

/-- `farF`, on `[x, ux, …]`. -/
def farIR {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f32 :=
  .note (.rem "x < -80: the low 26 bits of w are x mod 4, in units of 2^-24.") <|
  .ite (.ult (v# 1) (.word 0xcc000000#32))
    (.let_ "w" (.trunc (.bits64 (.add64 (v# 0) (.f64 wSg))))
      (.ite (.eq (.and (v# 0) (.word 0x1ffffff#32)) (.word 0#32)) (.ofBits (.word 0#32))
        (.flag .overflow (.ofBits (v# 2))
          (.ofBits (.or (.word 0x7f800000#32) (.and (.shl (v# 0) 6) (.word 0x80000000#32)))))))
    (.ofBits (.word 0#32))

/-- The program. -/
def fn (fma : Bool) (T : List (BitVec 64)) (name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32))
        (.ite (.ult (v# 0) (.word 0x80000000#32)) (.word 0x42000000#32) (.word 0x42a00001#32)))
      (.ite (.eq (v# 0) (.word 0x3f800000#32))
        (.flag .divByZero (.f32 0) (.ofBits (.word 0x7f800000#32)))
        (.rnd (.let_ "xd" (.ext (v# 1)) (mainIR fma T))))
      (.ite (.ult (v# 0) (.word 0x7f800001#32)) (.ofBits (.word 0x3f800000#32))
        (.ite (.ult (.isub (v# 0) (.word 0x80000000#32)) (.word 0x7f800000#32))
          (.let_ "xd" (.ext (v# 1)) farIR)
          (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))⟩

theorem mainIR_eval (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (mainIR fma T).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = mainF fma T x := by
  simp only [mainIR, Exp.evalM, Env.get, estIR_evalM, decide_eq_true_eq, List.map_map, pw4IR_evalM]
  rfl

/-- The domain of the table by one comparison: a branch on the sign is hard to predict. -/
private theorem dom_eq (u : BitVec 32) :
    ((u &&& 0x7fffffff#32).toNat <
      (if u.toNat < (0x80000000#32).toNat then 0x42000000#32 else 0x42a00001#32 : BitVec 32).toNat) =
    ((if u.toNat < (0x42000000#32).toNat then true
      else decide ((u - 0x80000000#32).toNat < (0x42a00001#32).toNat)) = true) := by
  have hu := u.isLt
  have h1 : (u &&& 0x7fffffff#32).toNat = u.toNat % 2 ^ 31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  have h2 : (u - 0x80000000#32).toNat = (2 ^ 32 - 2 ^ 31 + u.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; rfl
  rw [h1, h2]
  have c1 : (0x42000000#32).toNat = 0x42000000 := rfl
  have c2 : (0x42a00001#32).toNat = 0x42a00001 := rfl
  have c3 : (0x80000000#32).toNat = 0x80000000 := rfl
  refine propext ?_
  split_ifs with a b b <;> simp only [c1, c2, c3, decide_eq_true_eq, iff_true] at * <;> omega

/-- **The program is the model.** -/
theorem fn_run (fma : Bool) (T : List (BitVec 64)) (name : String) (x : Binary32) :
    (fn fma T name).run x = zetaF fma T x := by
  rw [← Fn1.runM_nearest]
  unfold fn Fn1.runM zetaF
  simp only [Exp.evalM, Env.get, mainIR_eval, farIR, decide_eq_true_eq, dom_eq]
  rfl

end Mathri.Special.RiemannZeta
