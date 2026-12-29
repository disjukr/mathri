/-
`digamma` in binary64 as a MathriIR program, in round-to-nearest, with FMA (`b`) or without; `a = |x|`:

    1 ≤ x < 16                      the row of x: ψ(c + z), z = x - c exact
    2^-60 ≤ a < 15, x < 1           ψ(1 + a) by the row of 1 + a, z = a - (c - 1), and
                                      x > 0: ψ(x) = ψ(1 + x) - 1/x
                                      x < 0: ψ(x) = ψ(1 + a) + π·cot(πa)
    15 ≤ a (x < 0: a < 2^52)        the asymptotic series, of ψ(x) or of ψ(1 + a), then the same reflection
    otherwise, out of line:
      2^-1024 < a < 2^-60           -1/x
      a ≤ 2^-1024, ±0               -∞ or +∞, by the sign                   divide-by-zero, or overflow
      +∞                            +∞
      x ≤ -2^52, -∞, NaN            NaN                                     invalid

A negative integer gives NaN (invalid) in the reflection.
-/
module

public import Mathri.Special.Digamma.F64.Asy
public import Mathri.Special.Digamma.F64.Cells
public import Mathri.Special.F64.PairSum
public import Mathri.Special.F64.PiCot
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.Digamma.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Erf Mathri.Special.F64 FloatLib.Floats

/-- The tables. -/
structure Tabs where
  T : List (BitVec 64)
  t : List (BitVec 64)
  w : List (BitVec 64)
  W : L64Words

/-- The words of `2^-60`, `2^52`, `15`, `2^-1024`, `-1`. -/
def wT0 : BitVec 64 := 0x3c30000000000000#64
def wT2 : BitVec 64 := 0x4330000000000000#64
def wF : BitVec 64 := 0x402e000000000000#64
def wI : BitVec 64 := 0x7ff0000000000000#64
def wTi : BitVec 64 := 0x0004000000000000#64
def wNOne : ℕ := 0xbff0000000000000

/-! ## The model -/

/-- `S + L + π·cot(πa)`. -/
def negF (b : Bool) (D : Tabs) (s l a : Binary64) : Binary64 :=
  if absW (fracN a) = 0#64 then d64 wNaN64
  else if absW (fracN a) = 0x3fe0000000000000#64 then pairSum s l (d64 0) (d64 0)
  else pairSum s l (piCot b D.t D.w (fracN a)).1 (piCot b D.t D.w (fracN a)).2

/-- `1 - q·a`'s sign turned: `1 + q·a` for `q = RN(-1/a)`. -/
def resF (b : Bool) (q a : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma q a (d64 wOne) else (d64 wOne + q * a) + mulE b q a (q * a)

/-- `S + L - 1/a`. -/
def posF (b : Bool) (s l a : Binary64) : Binary64 :=
  pairSum s l (d64 wNOne / a) (resF b (d64 wNOne / a) a * (d64 wNOne / a))

/-- `ψ(1 + a)` for `a < 15`. -/
def oneP (b : Bool) (T : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  dK b T (d64 wOne + a) (a - dW T (d64 wOne + a) 13)

/-- The other `x`. -/
def slowF (x : Binary64) : Binary64 :=
  if (absW x).toNat < wT0.toNat then
    if wTi.toNat < (absW x).toNat then d64 wNOne / x
    else ExecFloat.Binary.ofNatBits (((bits64 x &&& 0x8000000000000000#64) ^^^ 0xfff0000000000000#64).toNat)
  else if bits64 x = wI then x
  else d64 wNaN64

/-- The model. -/
def dgF (b : Bool) (D : Tabs) (x : Binary64) : Binary64 :=
  if (bits64 x - 0x3ff0000000000000#64).toNat < (0x0040000000000000#64).toNat then
    (dK b D.T x (x - dW D.T x 12)).1 + (dK b D.T x (x - dW D.T x 12)).2
  else if (absW x - wT0).toNat <
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then wI - wT0 else wT2 - wT0).toNat then
    let a := f64w (absW x).toNat
    if (absW x).toNat < wF.toNat then
      if (bits64 x).toNat < (0x8000000000000000#64).toNat then posF b (oneP b D.T a).1 (oneP b D.T a).2 a
      else negF b D (oneP b D.T a).1 (oneP b D.T a).2 a
    else if (bits64 x).toNat < (0x8000000000000000#64).toNat then (asyF b false D.W a).1 + (asyF b false D.W a).2
    else negF b D (asyF b true D.W a).1 (asyF b true D.W a).2 a
  else slowF x

/-! ## The program -/

/-- A variable by its number. -/
local macro "w#" n:num : term => do
  let mut t ← `(Var.zero)
  for _ in [0:n.getNat] do t ← `(Var.succ $t)
  return t

/-- The name of a helper: a suffix for the variants without FMA. -/
def nm (b : Bool) (s : String) : String := if b then s else s ++ "_nf"

/-- The kernel on the row at `r`, on `[r, z]`. -/
def rowBody (b : Bool) (T : List (BitVec 64)) : Exp [.u32, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "psi(c + z) for the row at r, c its center.") <|
  .let_ "rp" (v# 0) <| .let_ "z1" (v# 2) <| .let_ "zs" (v# 0) <| rowKerIR b T

/-- `negF`, on `[a, l, s]`. -/
def negBody (b : Bool) (D : Tabs) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "s + l + pi*cot(pi*a): v is a less the nearest integer, exact.") <|
  .let_ "v" (.sub64 (v# 0) (.sub64 (.add64 (v# 0) (.f64 Mathri.Special.F64.w2p52)) (.f64 Mathri.Special.F64.w2p52))) <|
  .let_ "av" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  -- [av, v, a, l, s]
  .ite (.eq (v# 0) (.word 0#64)) (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))) <|
  .ite (.expect (.eq (v# 0) (.word 0x3fe0000000000000#64)) false)
    (.note (.rem "cot(pi/2) = 0.") <|
     .let_ "c0" (.f64 0) <| .let_ "c1" (.f64 0) <| pairSumIR (w# 6) (w# 5) (w# 1) (w# 0)) <|
  .let_ "vr" (v# 1) <|
  .unpack (names := ["c", "cl"]) (piCotIR b D.t D.w) <|
  -- [cl, c, vr, av, v, a, l, s]
  pairSumIR (w# 7) (w# 6) (w# 1) (w# 0)

/-- `posF`, on `[a, l, s]`. -/
def posBody (b : Bool) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "s + l - 1/a: q = -1/a rounded, q + e*q to twice the precision.") <|
  .let_ "q" (.div64 (.f64 wNOne) (v# 0)) <|
  .let_ "e" (if b then .fma64 (v# 0) (v# 1) (.f64 wOne)
    else .let_ "p" (.mul64 (v# 0) (v# 1)) <| .add64 (.add64 (.f64 wOne) (v# 0)) (mulEIR b (v# 1) (v# 2) (v# 0))) <|
  .let_ "ql" (.mul64 (v# 0) (v# 1)) <|
  -- [ql, e, q, a, l, s]
  pairSumIR (w# 5) (w# 4) (w# 2) (w# 0)

/-- The program on the other `x`. -/
def slowFn : Fn1D := ⟨"digamma_slow",
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word wT0))
    (.note (.rem "|x| < 2^-60: -1/x, which overflows up to 2^-1024.") <|
     .ite (.ult (.word wTi) (v# 0)) (.div64 (.f64 wNOne) (v# 2)) <|
     .flag .divByZero (v# 2)
      (.ofBits64 (.xor (.and (v# 1) (.word 0x8000000000000000#64)) (.word 0xfff0000000000000#64)))) <|
  .note (.rem "\n+inf gives +inf; x <= -2^52 (all integers), -inf and NaN give NaN.") <|
  .ite (.eq (v# 1) (.word wI)) (v# 2) <|
  .flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))⟩

section
variable {Γ : List Ty}

/-- The start of the row of the double with the word `u`. -/
def rowRIR (u : Exp Γ .u64) : Exp Γ .u32 := .shl (.isub (.trunc (.shr u 48)) (.word 0x3ff0#32)) 4

/-- The calls. -/
def rowCall (b : Bool) (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .u32]) (params := ["z", "r"]) (nm b "digamma_row") .hot (rowBody b T) (.tcons z (.tcons r .tnil))

def negCall (b : Bool) (D : Tabs) (s l a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["s", "l", "a"]) (nm b "digamma_neg") .dontCare (negBody b D)
    (.tcons s (.tcons l (.tcons a .tnil)))

def posCall (b : Bool) (s l a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["s", "l", "a"]) (nm b "digamma_pos") .hot (posBody b)
    (.tcons s (.tcons l (.tcons a .tnil)))

theorem rowCall_eval (b : Bool) (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (rowCall b T z r).evalP rwPool ρ =
      ((rowKerF b (rowW T (r.evalP rwPool ρ) (r.evalP rwPool ρ)) (z.evalP rwPool ρ) (z.evalP rwPool ρ)).1,
        (rowKerF b (rowW T (r.evalP rwPool ρ) (r.evalP rwPool ρ)) (z.evalP rwPool ρ) (z.evalP rwPool ρ)).2, ()) :=
  rowKerIR_eval b T _ _ _ _ _

theorem negBody_eval (b : Bool) (D : Tabs) (s l a : Binary64) :
    (negBody b D).evalP rwPool (.cons a (.cons l (.cons s .nil))) = negF b D s l a := by
  unfold negBody negF
  rw [note_eval, let_eval, let_eval]
  refine ite_eval rfl rfl (ite_eval rfl ?_ ?_)
  · simp only [Exp.evalP, pairSumIR_eval, Env.get]
  · simp only [Exp.evalP, piCotIR_eval, pairSumIR_eval, Env.pushT, List.reverseAux, Env.get]
    rfl

theorem negCall_eval (b : Bool) (D : Tabs) (s l a : Exp Γ .f64) (ρ : Env Γ) :
    (negCall b D s l a).evalP rwPool ρ = negF b D (s.evalP rwPool ρ) (l.evalP rwPool ρ) (a.evalP rwPool ρ) :=
  negBody_eval b D _ _ _

theorem posBody_eval (b : Bool) (s l a : Binary64) :
    (posBody b).evalP rwPool (.cons a (.cons l (.cons s .nil))) = posF b s l a := by
  unfold posBody posF
  rw [note_eval, let_eval, let_eval, let_eval]
  rw [pairSumIR_eval]
  cases b
  · simp only [resF, Bool.false_eq_true, ite_false, Exp.evalP, mulEIR_eval, Env.get]
  · simp only [resF, ite_true, Exp.evalP, Env.get]

theorem posCall_eval (b : Bool) (s l a : Exp Γ .f64) (ρ : Env Γ) :
    (posCall b s l a).evalP rwPool ρ = posF b (s.evalP rwPool ρ) (l.evalP rwPool ρ) (a.evalP rwPool ρ) :=
  posBody_eval b _ _ _

end

/-- `|x| < 15` off `[1, 16)`, on `[a, ax, ux, x]`. -/
def midIR (b : Bool) (D : Tabs) : Exp [.f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "psi(1 + a), a = c - 1 + z.") <|
  .let_ "y" (.add64 (.f64 wOne) (v# 0)) <|
  .let_ "r" (rowRIR (.bits64 (v# 0))) <|
  .unpack (names := ["s", "l"]) (rowCall b D.T (.sub64 (v# 2) (rwIR D.T (v# 0) 13)) (v# 0)) <|
  -- [l, s, r, y, a, ax, ux, x]
  .ite (.ult (v# 6) (.word 0x8000000000000000#64)) (posCall b (v# 1) (v# 0) (v# 4)) (negCall b D (v# 1) (v# 0) (v# 4))

/-- `|x| ≥ 15`, on `[a, ax, ux, x]`. -/
def farIR (b : Bool) (D : Tabs) : Exp [.f64, .u64, .u64, .f64] .f64 :=
  .let_ "a1" (v# 0) <|
  .let_ "h" (.ite (.ult (v# 3) (.word 0x8000000000000000#64)) (.f64 wNHalf) (.f64 wHalf)) <|
  .unpack (names := ["s", "l"]) (asyIR b D.W) <|
  -- [l, s, h, a1, a, ax, ux, x]
  .ite (.ult (v# 6) (.word 0x8000000000000000#64)) (.add64 (v# 1) (v# 0)) (negCall b D (v# 1) (v# 0) (v# 4))

/-- The program. -/
def dgFn (b : Bool) (D : Tabs) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .note (.rem "1 <= x < 16: a table of centers c, 16 to a binade; psi(c + z), z = x - c exact.") <|
  .ite (.ult (.isub (v# 0) (.word 0x3ff0000000000000#64)) (.word 0x0040000000000000#64))
    (.let_ "r" (rowRIR (v# 0)) <|
     .unpack (names := ["s", "l"]) (rowCall b D.T (.sub64 (v# 2) (rwIR D.T (v# 0) 12)) (v# 0)) <|
     .add64 (v# 1) (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wT0))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.word (wI - wT0)) (.word (wT2 - wT0)))) true)
    (.let_ "a" (.ofBits64 (v# 0)) <|
     .ite (.ult (v# 1) (.word wF)) (midIR b D) (farIR b D)) <|
  .note (.rem "\nTiny and huge x, infinities, NaN.") (slowFn.cold "digamma_slow" (v# 2))⟩

theorem slowFn_run (x : Binary64) : slowFn.run x = slowF x := by
  unfold slowFn Fn1D.run Exp.eval slowF
  rw [show d64 wNaN64 = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat from rfl]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

theorem midIR_eval (b : Bool) (D : Tabs) (x a : Binary64) :
    (midIR b D).evalP rwPool (.cons a (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))) =
      if (bits64 x).toNat < (0x8000000000000000#64).toNat then posF b (oneP b D.T a).1 (oneP b D.T a).2 a
      else negF b D (oneP b D.T a).1 (oneP b D.T a).2 a := by
  unfold midIR
  rw [note_eval, let_eval, let_eval, unpack_eval, rowCall_eval]
  exact ite_eval rfl (posCall_eval b _ _ _ _) (negCall_eval b D _ _ _ _)

theorem farIR_eval (b : Bool) (D : Tabs) (x a : Binary64) :
    (farIR b D).evalP rwPool (.cons a (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))) =
      if (bits64 x).toNat < (0x8000000000000000#64).toNat then (asyF b false D.W a).1 + (asyF b false D.W a).2
      else negF b D (asyF b true D.W a).1 (asyF b true D.W a).2 a := by
  unfold farIR
  rw [let_eval, let_eval, ite_eval (P := (bits64 x).toNat < (0x8000000000000000#64).toNat) rfl rfl rfl, unpack_eval]
  by_cases h : (bits64 x).toNat < (0x8000000000000000#64).toNat
  · rw [ite_eq_left h, ite_eq_left h]
    erw [asyIR_eval b false]
    refine (ite_eval (P := (bits64 x).toNat < (0x8000000000000000#64).toNat) rfl rfl rfl).trans ?_
    rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]
    erw [asyIR_eval b true]
    refine (ite_eval (P := (bits64 x).toNat < (0x8000000000000000#64).toNat) rfl rfl (negCall_eval b D _ _ _ _)).trans ?_
    rw [ite_eq_right h]; rfl

theorem dgFn_run (b : Bool) (D : Tabs) (name : String) (x : Binary64) : (dgFn b D name).run x = dgF b D x := by
  unfold dgFn dgF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, note_eval]
  refine ite_eval rfl ?_ ?_
  · rw [let_eval, unpack_eval, rowCall_eval]; rfl
  · rw [let_eval]
    refine ite_eval ?_ ?_ (slowFn_run x)
    · simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    · rw [let_eval]
      exact ite_eval rfl (midIR_eval b D x _) (farIR_eval b D x _)

end Mathri.Special.Digamma.F64
