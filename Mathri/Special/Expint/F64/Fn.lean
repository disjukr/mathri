/-
`expint` (`Ei`) and `expint_e1` (`E₁`) in binary64 as MathriIR programs, in round-to-nearest, with FMA (`b`) or without;
`a = |x|` (docs/expint.md):

    1/4 ≤ a < 4 (x < 0) or 8 (x > 0)   the row of a: E₁(c + z) or Ei(c + z), z = a - c exact (`dirF`)
    2^-1022 ≤ a < 1/4                  γ + log a + x + x²·q(x) (`nearF`)
    a < 740 (x < 0) or 717 (x > 0)     h(1/a)/a·e^(±a), h from a row (`farP`), e^y as a pair (`expTimesL`)
    otherwise, out of line             subnormal x, 0, results beyond the finite ones or below them, infinities, NaN

`E₁(x) = -Ei(-x)`: the two share their table.
-/
module

public import Mathri.Special.Expint.F64.Near
public import Mathri.Special.Expint.F64.Far
public import Mathri.Special.F64.ExpTimes
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow FloatLib.Floats

/-- The words of `1/4`, `4`, `8`, `740`, `717`, `2^-1022`, `+∞`. -/
def wQ : BitVec 64 := 0x3fd0000000000000#64
def w4 : BitVec 64 := 0x4010000000000000#64
def w8 : BitVec 64 := 0x4020000000000000#64
def wUn : BitVec 64 := 0x4087200000000000#64
def wOv : BitVec 64 := 0x4086680000000000#64
def wMin : BitVec 64 := 0x0010000000000000#64
def wInf : BitVec 64 := 0x7ff0000000000000#64
def wSgn : BitVec 64 := 0x8000000000000000#64

/-- `1.5·2^46` and `1.5·2^45`, which round `1/a` to the centers `k/64` and `k/128`. -/
def wM6 : ℕ := 0x42d8000000000000
def wM7 : ℕ := 0x42c8000000000000

/-- The scales: `2^-64` and `2^64` for `x < 0`, `2^16` and `2^15` for `x > 0`, with `2^31` in the exponent. -/
def wKn : ℕ := 0x3bf0000000000000
def wKnN : ℕ := 0xbbf0000000000000
def wCn : ℕ := 0x43f0000000000000
def wKp : ℕ := 0x40f0000000000000
def wCp : ℕ := 0x40e0000000000000

/-- `31·log 2 = h - l`. -/
def wLh : ℕ := 0x40357cd0e7026820
def wLl : ℕ := 0x3cd10ca35b5025e1

/-! ## The models -/

/-- The row of `a` by the upper bits of its word, `k` those of the first row. -/
def topIdx (k : BitVec 32) (u : BitVec 64) : BitVec 32 := (BitVec.setWidth 32 (u >>> 48) - k) <<< 4

/-- The words of a double and of its magnitude. -/
def bw (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
def ofW (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits w.toNat

/-- `E₁(x)` where the main paths do not run. -/
def e1Slow (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  if (bw x).toNat < wMin.toNat then
    if bw x = 0#64 then ofW wInf else -subF b W x
  else if (bw x).toNat < (wInf + 1#64).toNat then d64 0
  else if bw x = wSgn then ofW wInf
  else ofW 0x7ff8000000000000#64

/-- `E₁(x)`. -/
def e1F (b : Bool) (T : List (BitVec 64)) (W : L64Words) (K : Ker64) (x : Binary64) : Binary64 :=
  if (bw x - wQ).toNat < (w4 - wQ).toNat then dirF b T (topIdx 0x3fd0#32 (bw x)) x
  else if (bw x - w4).toNat < (wUn - w4).toNat then
    let P := farP b T wM6 144#32 (d64 wKn) (d64 wKnN) x
    expTimes b K (d64 wCn) P.1 P.2 (-x)
  else if (bw x - wMin).toNat < (wQ - wMin).toNat then -nearF b W x (-x)
  else e1Slow b W x

/-- `Ei(x)` where the main paths do not run, `u` the word of `|x|`. -/
def eiSlow (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  if u.toNat < wMin.toNat then
    if u = 0#64 then ofW 0xfff0000000000000#64 else subF b W (ofW u)
  else if wInf.toNat < u.toNat then ofW 0x7ff8000000000000#64
  else if (bw x).toNat < wSgn.toNat then ofW wInf else ofW wSgn

/-- `Ei(x)`. -/
def eiF (b : Bool) (T : List (BitVec 64)) (W : L64Words) (K : Ker64) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  let g := bw x &&& wSgn
  let a := ofW u
  let L := if g = 0#64 then w8 else w4
  if (u - wQ).toNat < (L - wQ).toNat then
    ofW (bw (dirF b T (topIdx (if g = 0#64 then 0x3f90#32 else 0x3fd0#32) u) a) ^^^ g)
  else if (u - L).toNat < ((if g = 0#64 then wOv else wUn) - L).toNat then
    let P := farP b T (if g = 0#64 then wM7 else wM6) (if g = 0#64 then 161#32 else 144#32)
      (d64 (if g = 0#64 then wKp else wKn)) (d64 (if g = 0#64 then wKp else wKnN)) a
    ofW (bw (expTimesL b K (d64 (if g = 0#64 then wCp else wCn)) P.1 P.2 (x - d64 (if g = 0#64 then wLh else 0))
      (d64 (if g = 0#64 then wLl else 0))) ^^^ g)
  else if (u - wMin).toNat < (wQ - wMin).toNat then nearF b W a x
  else eiSlow b W x

/-! ## The programs -/

/-- A variable by its number. -/
local macro "w#" n:num : term => do
  let mut t ← `(Var.zero)
  for _ in [0:n.getNat] do t ← `(Var.succ $t)
  return t

/-- The name of a helper: a suffix for the variants without FMA. -/
def nm (b : Bool) (s : String) : String := if b then s else s ++ "_nf"

/-- The kernel on the row at `r`, on `[r, a]`. -/
def rowBody (b : Bool) (T : List (BitVec 64)) : Exp [.u32, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The function of a row at a = c + z, r the start of the row and c its center; z is exact.") <|
  .let_ "rp" (v# 0) <| .let_ "z1" (.sub64 (v# 2) (rwIR T (v# 1) 12)) <| .let_ "zs" (v# 0) <| rowKerIR b T

theorem rowBody_eval (b : Bool) (T : List (BitVec 64)) (a : Binary64) (r : BitVec 32) :
    (rowBody b T).evalP rwPool (.cons r (.cons a .nil)) = ((dirP b T r a).1, (dirP b T r a).2, ()) := by
  unfold rowBody
  rw [note_eval, let_eval, let_eval, let_eval]
  exact rowKerIR_eval b T _ _ _ _ _

/-- The factor for large `a`, on `[K, kr, w, j, a]`. -/
def farBody (b : Bool) (T : List (BitVec 64)) : Exp [.f64, .f64, .f64, .u32, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "k*a*exp(-+a)*Ei(+-a) = k*(u*h(u) +- e*(h(u) - 1)), u = 1/a rounded, e = 1 - a*u, h from the row of the") <|
  .note (.rem "nearest center, which adding w rounds u to.") <|
  .let_ "u" (.div64 (.f64 wOne) (v# 4)) <|
  .let_ "r" (rowIdxIR (v# 3) (v# 4) (v# 0)) <|
  .unpack (names := ["s", "l"])
    (.call (ps := [.f64, .u32]) (params := ["a", "r"]) (nm b "expint_row") .hot (rowBody b T) (.tcons (v# 1) (.tcons (v# 0) .tnil))) <|
  -- [l, s, r, u, K, kr, w, j, a]
  .let_ "e" (if b then .fma64 (.neg64 (v# 8)) (v# 3) (.f64 wOne)
    else .let_ "au" (.mul64 (v# 8) (v# 3)) <| .sub64 (.sub64 (.f64 wOne) (v# 0)) (mulEIR b (v# 9) (v# 4) (v# 0))) <|
  .let_ "U" (.mul64 (v# 4) (v# 6)) <|
  .let_ "p" (.mul64 (v# 0) (v# 3)) <|
  -- [p, U, e, l, s, r, u, K, kr, w, j, a]
  .tcons (v# 0) (.tcons (.add64 (mulEIR b (v# 1) (v# 4) (v# 0))
    (.add64 (.mul64 (v# 1) (v# 3)) (.mul64 (.mul64 (v# 2) (.add64 (.sub64 (v# 4) (.f64 wOne)) (v# 3))) (v# 7)))) .tnil)

section
variable {Γ : List Ty}

/-- The calls. -/
def dirCall (b : Bool) (T : List (BitVec 64)) (a : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ .f64 :=
  .unpack (names := ["s", "l"])
    (.call (ps := [.f64, .u32]) (params := ["a", "r"]) (nm b "expint_row") .hot (rowBody b T) (.tcons a (.tcons r .tnil))) <|
  .add64 (v# 1) (v# 0)

def farCall (b : Bool) (T : List (BitVec 64)) (a : Exp Γ .f64) (j : Exp Γ .u32) (w kr K : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .u32, .f64, .f64, .f64]) (params := ["a", "j", "w", "kr", "K"]) (nm b "expint_far") .hot (farBody b T)
    (.tcons a (.tcons j (.tcons w (.tcons kr (.tcons K .tnil)))))

theorem dirCall_eval (b : Bool) (T : List (BitVec 64)) (a : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (dirCall b T a r).evalP rwPool ρ = dirF b T (r.evalP rwPool ρ) (a.evalP rwPool ρ) := by
  show (Exp.add64 (v# 1) (v# 0)).evalP rwPool (Env.pushT ((rowBody b T).evalP rwPool
    (.cons (r.evalP rwPool ρ) (.cons (a.evalP rwPool ρ) .nil))) ρ) = _
  rw [rowBody_eval]; rfl

theorem farCall_eval (b : Bool) (T : List (BitVec 64)) (a : Exp Γ .f64) (j : Exp Γ .u32) (w kr K : Exp Γ .f64) (w' : ℕ) (ρ : Env Γ)
    (hw : w.evalP rwPool ρ = ExecFloat.Binary.ofNatBits w') :
    (farCall b T a j w kr K).evalP rwPool ρ =
      ((farP b T w' (j.evalP rwPool ρ) (kr.evalP rwPool ρ) (K.evalP rwPool ρ) (a.evalP rwPool ρ)).1,
        (farP b T w' (j.evalP rwPool ρ) (kr.evalP rwPool ρ) (K.evalP rwPool ρ) (a.evalP rwPool ρ)).2, ()) := by
  show (farBody b T).evalP rwPool (.cons (K.evalP rwPool ρ) (.cons (kr.evalP rwPool ρ) (.cons (w.evalP rwPool ρ)
    (.cons (j.evalP rwPool ρ) (.cons (a.evalP rwPool ρ) .nil))))) = _
  rw [hw]
  generalize K.evalP rwPool ρ = K
  generalize kr.evalP rwPool ρ = kr
  generalize j.evalP rwPool ρ = j
  generalize a.evalP rwPool ρ = a
  unfold farBody
  rw [note_eval, note_eval, let_eval, let_eval, unpack_eval]
  show Exp.evalP rwPool _ (Env.pushT ((rowBody b T).evalP rwPool (.cons (rowIdx w' j (d64 wOne / a)) (.cons (d64 wOne / a) .nil))) _) = _
  rw [rowBody_eval]
  cases b
  · simp only [Exp.evalP, mulEIR_eval, Env.pushT, List.reverseAux, Env.get, farP, resF, Bool.false_eq_true, ite_false]
  · simp only [Exp.evalP, mulEIR_eval, Env.pushT, List.reverseAux, Env.get, farP, resF, ite_true]

theorem farUnpack_eval (b : Bool) (T : List (BitVec 64)) (a : Exp Γ .f64) (j : Exp Γ .u32) (w kr K : Exp Γ .f64) (w' : ℕ) (ρ : Env Γ)
    (hw : w.evalP rwPool ρ = ExecFloat.Binary.ofNatBits w') {t : Ty} (B : Exp (.f64 :: .f64 :: Γ) t) (names : List String) :
    (Exp.unpack (ts := [.f64, .f64]) (farCall b T a j w kr K) B names).evalP rwPool ρ =
      B.evalP rwPool (.cons (farP b T w' (j.evalP rwPool ρ) (kr.evalP rwPool ρ) (K.evalP rwPool ρ) (a.evalP rwPool ρ)).2
        (.cons (farP b T w' (j.evalP rwPool ρ) (kr.evalP rwPool ρ) (K.evalP rwPool ρ) (a.evalP rwPool ρ)).1 ρ)) := by
  show B.evalP rwPool (Env.pushT ((farCall b T a j w kr K).evalP rwPool ρ) ρ) = _
  rw [farCall_eval b T a j w kr K w' ρ hw]; rfl

end

/-- `e1Slow`. -/
def e1SlowFn (b : Bool) (W : L64Words) : Fn1D := ⟨nm b "expint_e1_slow",
  .let_ "ux" (.bits64 (v# 0)) <|
  .ite (.ult (v# 0) (.word wMin))
    (.ite (.eq (v# 0) (.word 0#64))
      (.note (.rem "E1(0) = +inf.") <| .flag .divByZero (v# 1) (.ofBits64 (.word wInf)))
      (.let_ "xs" (v# 1) <| .neg64 (subIR b W))) <|
  .ite (.ult (v# 0) (.word (wInf + 1#64))) (.note (.rem "E1(x) < 2^-1075.") <| .flag .underflow (v# 1) (.f64 0)) <|
  .ite (.eq (v# 0) (.word wSgn)) (.flag .divByZero (v# 1) (.ofBits64 (.word wInf))) <|
  .note (.rem "x < 0 and NaN.") <| .flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))⟩

/-- `E₁`. -/
def e1Fn (b : Bool) (T : List (BitVec 64)) (W : L64Words) (KI : Ker64IR) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .note (.rem "1/4 <= x < 4: a table of centers c, 16 to a binade; E1(c + z), z = x - c exact.") <|
  .ite (.ult (.isub (v# 0) (.word wQ)) (.word (w4 - wQ)))
    (dirCall b T (v# 1) (.shl (.isub (.trunc (.shr (v# 0) 48)) (.word 0x3fd0#32)) 4)) <|
  .note (.rem "\n4 <= x < 740: E1(x) = h(1/x)/x*exp(-x), h from rows of the table too; 2^-64 keeps the result normal.") <|
  .ite (.ult (.isub (v# 0) (.word w4)) (.word (wUn - w4)))
    (.let_ "c" (.f64 wCn) <|
     .unpack (names := ["p", "q"]) (farCall b T (v# 2) (.word 144#32) (.f64 wM6) (.f64 wKn) (.f64 wKnN)) <|
     .let_ "y" (.neg64 (v# 4)) <| expTimesIR b KI) <|
  .note (.rem "\nx < 1/4.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word wMin)) (.word (wQ - wMin))) true)
    (.let_ "a" (v# 1) <| .let_ "xn" (.neg64 (v# 0)) <| .neg64 (nearIR b W)) <|
  .note (.rem "\nSubnormal x, 0, results below 2^-1075, x < 0, NaN.") ((e1SlowFn b W).cold (nm b "expint_e1_slow") (v# 1))⟩

/-- `eiSlow`. -/
def eiSlowFn (b : Bool) (W : L64Words) : Fn1D := ⟨nm b "expint_slow",
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "u" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word wMin))
    (.ite (.eq (v# 0) (.word 0#64))
      (.note (.rem "Ei(0) = -inf.") <| .flag .divByZero (v# 2) (.ofBits64 (.word 0xfff0000000000000#64)))
      (.let_ "a" (.ofBits64 (v# 0)) (subIR b W))) <|
  .ite (.ult (.word wInf) (v# 0)) (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))) <|
  .ite (.ult (v# 1) (.word wSgn))
    (.note (.rem "Ei(x) > 2^1024.") <| .flag .overflow (v# 2) (.ofBits64 (.word wInf)))
    (.note (.rem "|Ei(x)| < 2^-1075.") <| .flag .underflow (v# 2) (.ofBits64 (.word wSgn)))⟩

/-- The last steps of `eiFarIR`, on `[q, p, c, H, L, a, g, u, ux, x]`. -/
def eiTailIR (b : Bool) (KI : Ker64IR) :
    Exp [.f64, .f64, .f64, .u64, .u64, .f64, .u64, .u64, .u64, .f64] .f64 :=
  .let_ "y" (.sub64 (v# 9) (.ite (.eq (v# 6) (.word 0#64)) (.f64 wLh) (.f64 0))) <|
  .let_ "d" (.ite (.eq (v# 7) (.word 0#64)) (.f64 wLl) (.f64 0)) <|
  .let_ "t" (expTimesLIR b KI) <|
  .ofBits64 (.xor (.bits64 (v# 0)) (v# 9))

/-- `Ei(x)` for large `|x|`, on `[H, L, a, g, u, ux, x]`. -/
def eiFarIR (b : Bool) (T : List (BitVec 64)) (KI : Ker64IR) : Exp [.u64, .u64, .f64, .u64, .u64, .u64, .f64] .f64 :=
  .let_ "c" (.ite (.eq (v# 3) (.word 0#64)) (.f64 wCp) (.f64 wCn)) <|
  -- [c, H, L, a, g, u, ux, x]
  .unpack (names := ["p", "q"]) (farCall b T (v# 3)
    (.ite (.eq (v# 4) (.word 0#64)) (.word 161#32) (.word 144#32))
    (.ite (.eq (v# 4) (.word 0#64)) (.f64 wM7) (.f64 wM6))
    (.ite (.eq (v# 4) (.word 0#64)) (.f64 wKp) (.f64 wKn))
    (.ite (.eq (v# 4) (.word 0#64)) (.f64 wKp) (.f64 wKnN))) <|
  -- [q, p, c, H, L, a, g, u, ux, x]
  eiTailIR b KI

/-- `Ei`. -/
def eiFn (b : Bool) (T : List (BitVec 64)) (W : L64Words) (KI : Ker64IR) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "u" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "g" (.and (v# 1) (.word wSgn)) <|
  .let_ "a" (.ofBits64 (v# 1)) <|
  .let_ "L" (.ite (.eq (v# 1) (.word 0#64)) (.word w8) (.word w4)) <|
  -- [L, a, g, u, ux, x]
  .note (.rem "1/4 <= |x| < 4 (x < 0) or 8: a table of centers c, 16 to a binade; Ei(c + z), or E1(c + z) = -Ei(-c - z).") <|
  .ite (.ult (.isub (v# 3) (.word wQ)) (.isub (v# 0) (.word wQ)))
    (.let_ "k" (.ite (.eq (v# 2) (.word 0#64)) (.word 0x3f90#32) (.word 0x3fd0#32)) <|
     .ofBits64 (.xor (.bits64 (dirCall b T (v# 2) (.shl (.isub (.trunc (.shr (v# 4) 48)) (v# 0)) 4))) (v# 3))) <|
  .let_ "H" (.ite (.eq (v# 2) (.word 0#64)) (.word wOv) (.word wUn)) <|
  -- [H, L, a, g, u, ux, x]
  .note (.rem "\n|x| < 740 (x < 0) or 717: Ei(x) = h(1/|x|)/x*exp(x), h from rows of the table too. For x > 0") <|
  .note (.rem "exp(x) = 2^31*exp(x - 31*log(2)), as Ei(x) is finite beyond exp(x); for x < 0 2^-64 keeps the result normal.") <|
  .ite (.ult (.isub (v# 4) (v# 1)) (.isub (v# 0) (v# 1)))
    (eiFarIR b T KI) <|
  .note (.rem "\n|x| < 1/4.") <|
  .ite (.expect (.ult (.isub (v# 4) (.word wMin)) (.word (wQ - wMin))) true)
    (.let_ "a1" (v# 2) <| .let_ "x1" (v# 7) <| nearIR b W) <|
  .note (.rem "\nSubnormal x, 0, results beyond the finite ones or below 2^-1075, infinities, NaN.")
    ((eiSlowFn b W).cold (nm b "expint_slow") (v# 6))⟩

theorem e1SlowFn_run (b : Bool) (W : L64Words) (x : Binary64) : (e1SlowFn b W).run x = e1Slow b W x := by
  unfold e1SlowFn e1Slow Fn1D.run Exp.eval
  dsimp only
  rw [let_eval]
  refine ite_eval rfl (ite_eval rfl rfl ?_) (ite_eval rfl rfl (ite_eval rfl rfl rfl))
  rw [let_eval]
  show -((subIR b W).evalP rwPool _) = _
  rw [subIR_eval]; rfl

theorem eiSlowFn_run (b : Bool) (W : L64Words) (x : Binary64) : (eiSlowFn b W).run x = eiSlow b W x := by
  unfold eiSlowFn eiSlow Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, let_eval]
  refine ite_eval rfl (ite_eval rfl rfl ?_) (ite_eval rfl rfl (ite_eval rfl rfl rfl))
  rw [let_eval, subIR_eval]; rfl

theorem e1Fn_run (b : Bool) (T : List (BitVec 64)) (W : L64Words) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (name : String)
    (x : Binary64) : (e1Fn b T W KI name).run x = e1F b T W K x := by
  unfold e1Fn e1F Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, note_eval]
  refine ite_eval rfl (dirCall_eval b T _ _ _) ?_
  rw [note_eval]
  refine ite_eval rfl ?_ ?_
  · rw [let_eval, unpack_eval, farCall_eval b T _ _ _ _ _ wM6 _ rfl]
    exact Eq.trans rfl (expTimesIR_eval b hK rwPool (d64 wCn) (farP b T wM6 144#32 (d64 wKn) (d64 wKnN) x).1
      (farP b T wM6 144#32 (d64 wKn) (d64 wKnN) x).2 (-x) (Env.cons (t := .u64) (bw x) (Env.cons (t := .f64) x .nil)))
  · rw [note_eval]
    refine ite_eval rfl ?_ (e1SlowFn_run b W x)
    rw [let_eval, let_eval]
    show -((nearIR b W).evalP rwPool _) = _
    exact congrArg _ (nearIR_eval b W _ _ _ _)

private theorem sel {Γ : List Ty} {t : Ty} (g : Exp Γ .u64) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.eq g (.word 0#64)) a b).evalP rwPool ρ = if g.evalP rwPool ρ = 0#64 then a.evalP rwPool ρ else b.evalP rwPool ρ :=
  ite_eval rfl rfl rfl

private theorem ap {α β : Type} (f : α → β) {c : Prop} [Decidable c] (a b : α) : (if c then f a else f b) = f (if c then a else b) := by
  split_ifs <;> rfl

private theorem eiTailIR_eval (b : Bool) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (q p c : Binary64) (H L g u ux : BitVec 64)
    (a x : Binary64) :
    (eiTailIR b KI).evalP rwPool (.cons q (.cons p (.cons c (.cons H (.cons L (.cons a (.cons g (.cons u (.cons ux (.cons x .nil)))))))))) =
      ofW (bw (expTimesL b K c p q (x - if g = 0#64 then d64 wLh else d64 0) (if g = 0#64 then d64 wLl else d64 0)) ^^^ g) := by
  unfold eiTailIR
  rw [let_eval, let_eval, let_eval, expTimesLIR_eval b hK, sel]
  show ofW (bw (expTimesL b K c p q (x - (Exp.ite _ _ _).evalP rwPool _) _) ^^^ g) = _
  rw [sel]
  rfl

private theorem eiFarIR_eval (b : Bool) (T : List (BitVec 64)) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (H L g u ux : BitVec 64)
    (a x : Binary64) :
    (eiFarIR b T KI).evalP rwPool (.cons H (.cons L (.cons a (.cons g (.cons u (.cons ux (.cons x .nil))))))) =
      (let P := farP b T (if g = 0#64 then wM7 else wM6) (if g = 0#64 then 161#32 else 144#32)
        (d64 (if g = 0#64 then wKp else wKn)) (d64 (if g = 0#64 then wKp else wKnN)) a
      ofW (bw (expTimesL b K (d64 (if g = 0#64 then wCp else wCn)) P.1 P.2 (x - d64 (if g = 0#64 then wLh else 0))
        (d64 (if g = 0#64 then wLl else 0))) ^^^ g)) := by
  unfold eiFarIR
  rw [let_eval, sel]
  refine (farUnpack_eval b T _ _ _ _ _ (if g = 0#64 then wM7 else wM6) _
    ((sel _ _ _ _).trans (ap ExecFloat.Binary.ofNatBits wM7 wM6)) _ _).trans ?_
  refine Eq.trans (eiTailIR_eval b hK _ _ _ H L g u ux a x) ?_
  rw [sel, sel, sel]
  simp only [Exp.evalP, Env.get]
  by_cases hg : g = 0#64
  · subst hg; rfl
  · simp only [ite_eq_right hg]

theorem eiFn_run (b : Bool) (T : List (BitVec 64)) (W : L64Words) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (name : String)
    (x : Binary64) : (eiFn b T W KI name).run x = eiF b T W K x := by
  unfold eiFn eiF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, let_eval, let_eval, let_eval, let_eval, sel, note_eval]
  refine ite_eval rfl ?_ ?_
  · rw [let_eval, sel]
    show ofW (bw ((dirCall b T _ _).evalP rwPool _) ^^^ _) = _
    rw [dirCall_eval]; rfl
  · rw [let_eval, sel, note_eval, note_eval]
    refine ite_eval rfl ?_ ?_
    · exact eiFarIR_eval b T hK _ _ _ _ _ _ _
    · rw [note_eval]
      refine ite_eval rfl ?_ (eiSlowFn_run b W x)
      rw [let_eval, let_eval]
      exact nearIR_eval b W _ _ _ _

end Mathri.Special.Expint.F64
