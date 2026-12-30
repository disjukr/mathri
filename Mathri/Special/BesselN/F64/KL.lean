/-
Straight-line binary64 kernels of the binary64 `jn` and `yn`, as data that a small builder makes: a list of operations (`KOp`)
on the values computed so far, each named by its place in the order they are computed (`Va.v l`, `l` from 0).

* `B`: the builder, a state monad over the operations so far: `B.mul "p" a b` appends a product called `p` in the C;
* `krun`: the values that a list computes; `kcomp`: the same operations as nested `let`s of a MathriIR program, and `kcomp_eval`:
  they compute what `krun` computes;
* pairs of doubles (`PV`) and polynomials by Estrin's scheme (`hor`, `tri`), with FMA or without (the argument `b`);
* `kerC`: a kernel as a C function of an index and doubles, which first loads the words that it needs of the tables' rows.
-/
module

public import Mathri.Special.BesselJ.F64.IRKit
public import Mathri.Special.Logaddexp.F64.Fn

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR.SL (Ctx word)
open Mathri.Special.BesselJ.F64 (rw32 lvX let_ev)

/-- An operand: the value `l`, its negation, or a constant word. -/
inductive Va where
  | v (l : ℕ)
  | n (l : ℕ)
  | c (w : ℕ)
  deriving Repr, DecidableEq

/-- An operation, with the names of its values in the C. -/
inductive KOp where
  | add (s : String) (x y : Va)
  | sub (s : String) (x y : Va)
  | mul (s : String) (x y : Va)
  | div (s : String) (x y : Va)
  | fma (s : String) (x y z : Va)
  | sqrt (s : String) (x : Va)
  /-- `p` if `x < y`, else `q`. -/
  | sel (s : String) (x y p q : Va)
  /-- 2Sum, two values: `RN(x + y)` and its error. -/
  | two (s e : String) (x y : Va)
  /-- Fast2Sum, two values. -/
  | fast (s e : String) (x y : Va)
  /-- TwoProd with FMA, two values: `RN(x*y)` and its error. -/
  | prod (s e : String) (x y : Va)
  /-- TwoProd by Dekker's product, two values. -/
  | dek (s e : String) (x y : Va)
  deriving Repr, DecidableEq

/-! ## The values -/

/-- An operand, among the values `xs`, the latest first, `n` of them. -/
def Va.get (n : ℕ) (xs : List Binary64) : Va → Binary64
  | .v l => xs.getD (n - 1 - l) (word 0)
  | .n l => -(xs.getD (n - 1 - l) (word 0))
  | .c w => word w

/-- How many values an operation has. -/
def KOp.outs : KOp → ℕ
  | .two .. | .fast .. | .prod .. | .dek .. => 2
  | _ => 1

/-- The values with those of an operation, the latest first. -/
def KOp.ev (n : ℕ) (xs : List Binary64) : KOp → List Binary64
  | .add _ x y => (x.get n xs + y.get n xs) :: xs
  | .sub _ x y => (x.get n xs - y.get n xs) :: xs
  | .mul _ x y => (x.get n xs * y.get n xs) :: xs
  | .div _ x y => (x.get n xs / y.get n xs) :: xs
  | .fma _ x y z => ExecFloat.Binary.fma (x.get n xs) (y.get n xs) (z.get n xs) :: xs
  | .sqrt _ x => ExecFloat.Binary.sqrt (x.get n xs) :: xs
  | .sel _ x y p q => (if x.get n xs < y.get n xs then p.get n xs else q.get n xs) :: xs
  | .two _ _ x y => (t2s (x.get n xs) (y.get n xs)).2 :: (t2s (x.get n xs) (y.get n xs)).1 :: xs
  | .fast _ _ x y => (y.get n xs - ((x.get n xs + y.get n xs) - x.get n xs)) :: (x.get n xs + y.get n xs) :: xs
  | .prod _ _ x y => ExecFloat.Binary.fma (x.get n xs) (y.get n xs) (-(x.get n xs * y.get n xs)) :: (x.get n xs * y.get n xs) :: xs
  | .dek _ _ x y => dkP (x.get n xs) (y.get n xs) (x.get n xs * y.get n xs) :: (x.get n xs * y.get n xs) :: xs

/-- The values after the operations, the latest first. -/
def krun : List KOp → ℕ → List Binary64 → List Binary64
  | [], _, xs => xs
  | o :: os, n, xs => krun os (SL.bump o.outs n) (o.ev n xs)

/-! ## The program -/

section
variable {Γ : List Ty}

def Va.ir (n : ℕ) : Va → Exp (Ctx Γ n) .f64
  | .v l => lvX n l
  | .n l => .neg64 (lvX n l)
  | .c w => .f64 w

/-- An operation as `let`s around `k`. -/
def KOp.ir {t : Ty} (n : ℕ) : (o : KOp) → Exp (Ctx Γ (SL.bump o.outs n)) t → Exp (Ctx Γ n) t
  | .add s x y, k => .let_ s (.add64 (x.ir n) (y.ir n)) k
  | .sub s x y, k => .let_ s (.sub64 (x.ir n) (y.ir n)) k
  | .mul s x y, k => .let_ s (.mul64 (x.ir n) (y.ir n)) k
  | .div s x y, k => .let_ s (.div64 (x.ir n) (y.ir n)) k
  | .fma s x y z, k => .let_ s (.fma64 (x.ir n) (y.ir n) (z.ir n)) k
  | .sqrt s x, k => .let_ s (.sqrt64 (x.ir n)) k
  | .sel s x y p q, k => .let_ s (.ite (.lt64 (x.ir n) (y.ir n)) (p.ir n) (q.ir n)) k
  | .two s e x y, k => .unpack (ts := [.f64, .f64]) (names := [s, e]) (Mathri.Special.Logaddexp.F64.t2sIR (x.ir n) (y.ir n)) k
  | .fast s e x y, k => .let_ s (.add64 (x.ir n) (y.ir n)) (.let_ e (.sub64 (y.ir (n + 1)) (.sub64 (lvX (n + 1) n) (x.ir (n + 1)))) k)
  | .prod s e x y, k => .let_ s (.mul64 (x.ir n) (y.ir n)) (.let_ e (.fma64 (x.ir (n + 1)) (y.ir (n + 1)) (.neg64 (lvX (n + 1) n))) k)
  | .dek s e x y, k => .let_ s (.mul64 (x.ir n) (y.ir n)) (.let_ e (dkPCall (x.ir (n + 1)) (y.ir (n + 1)) (lvX (n + 1) n)) k)

/-- The number of values after the operations. -/
def kafter : List KOp → ℕ → ℕ
  | [], n => n
  | o :: os, n => kafter os (SL.bump o.outs n)

/-- The operations as nested `let`s around `body`. -/
def kcomp {t : Ty} : (os : List KOp) → (n : ℕ) → Exp (Ctx Γ (kafter os n)) t → Exp (Ctx Γ n) t
  | [], _, body => body
  | o :: os, n, body => o.ir n (kcomp os (SL.bump o.outs n) body)

end

/-! ## The builder -/

/-- The values so far, and the operations, the latest first. -/
structure St where
  n : ℕ
  ops : List KOp

abbrev B := StateM St

namespace B

def op1 (o : KOp) : B Va := fun s => (.v s.n, ⟨s.n + 1, o :: s.ops⟩)

/-- A pair of values. -/
structure _root_.Mathri.Special.BesselN.F64.PV where
  h : Va
  l : Va

def op2 (o : KOp) : B PV := fun s => (⟨.v s.n, .v (s.n + 1)⟩, ⟨s.n + 2, o :: s.ops⟩)

def _root_.Mathri.Special.BesselN.F64.Va.neg : Va → Va
  | .v l => .n l
  | .n l => .v l
  | .c w => .c (w ^^^ 2 ^ 63)

def add (s : String) (x y : Va) : B Va := op1 (.add s x y)
def sub (s : String) (x y : Va) : B Va := op1 (.sub s x y)
def mul (s : String) (x y : Va) : B Va := op1 (.mul s x y)
def div (s : String) (x y : Va) : B Va := op1 (.div s x y)
def sqrt (s : String) (x : Va) : B Va := op1 (.sqrt s x)
def sel (s : String) (x y p q : Va) : B Va := op1 (.sel s x y p q)
def two (s : String) (x y : Va) : B PV := op2 (.two s (s ++ "l") x y)
def fast (s : String) (x y : Va) : B PV := op2 (.fast s (s ++ "l") x y)

variable (b : Bool)

/-- `x*y + z`, by FMA or in two roundings. -/
def ma (s : String) (x y z : Va) : B Va := if b then op1 (.fma s x y z) else do let p ← mul "" x y; add s p z

/-- `x*y` and its error. -/
def prd (s : String) (x y : Va) : B PV := op2 (if b then .prod s (s ++ "l") x y else .dek s (s ++ "l") x y)

/-- The product of two pairs. -/
def mdd (s : String) (x y : PV) : B PV := do
  let p ← prd b s x.h y.h
  let q ← mul "" x.h y.l; let r ← mul "" x.l y.h
  let c ← add "" q r
  let l ← add (s ++ "l") p.l c
  return ⟨p.h, l⟩

/-- A pair by a double. -/
def mds (s : String) (x : PV) (y : Va) : B PV := do
  let p ← prd b s x.h y
  let q ← mul "" x.l y
  let l ← add (s ++ "l") p.l q
  return ⟨p.h, l⟩

/-- The sum of two pairs. -/
def addP (s : String) (x y : PV) : B PV := do
  let p ← two s x.h y.h
  let q ← add "" x.l y.l
  let l ← add (s ++ "l") p.l q
  return ⟨p.h, l⟩

/-- `x` normalized. -/
def nrm (s : String) (x : PV) : B PV := fast s x.h x.l

/-- The quotient of two pairs. -/
def divd (s : String) (x y : PV) : B PV := do
  let q ← div s x.h y.h
  let p ← prd b "" q y.h
  let r ← sub "" x.h p.h; let r ← sub "" r p.l
  let t ← mul "" q y.l; let t ← sub "" x.l t
  let r ← add "" r t
  let l ← div (s ++ "l") r y.h
  return ⟨q, l⟩

/-- The square root of a pair. -/
def rootd (s : String) (x : PV) : B PV := do
  let r ← sqrt "" x.h
  let q ← prd b "" r r
  let d ← sub "" x.h q.h; let d ← sub "" d q.l; let d ← add "" d x.l
  let t ← mul "" (.c 0x4000000000000000) r
  let c ← div "" d t
  fast s r c

/-- One round of Estrin's scheme: neighbours by the power `p`. -/
def pairs (p : Va) : List Va → B (List Va)
  | x :: y :: l => do let r ← ma b "" y p x; let l ← pairs p l; return r :: l
  | l => return l

/-- The powers `x`, `x²`, `x⁴`, …, `k` of them. -/
def pows (s : String) (x : Va) : ℕ → B (List Va)
  | 0 => return []
  | 1 => return [x]
  | k + 2 => do let y ← mul s x x; let l ← pows s y (k + 1); return x :: l

/-- Estrin's scheme, from the powers. -/
def est : List Va → List Va → B Va
  | p :: q, cs => do let r ← pairs b p cs; est q r
  | [], cs => return cs.headD (.c 0)

/-- How many powers `m` coefficients need: `⌈log₂ m⌉`. -/
def lg (m : ℕ) : ℕ := if m ≤ 1 then 0 else Nat.log2 (m - 1) + 1

/-- `Σ cs[i]·x^i`. -/
def hor (cs : List Va) (x : Va) : B Va := do let p ← pows "" x (lg cs.length); est b p cs

/-- `Σ_j y^j·(row j at x)`, the rows of the lengths `L`, one after the other in `cs`, the first the longest. -/
def tri (L : List ℕ) (cs : List Va) (x y : Va) : B Va := do
  let p ← pows "" x (lg (L.headD 0))
  let rec go : List ℕ → List Va → B (List Va)
    | [], _ => return []
    | m :: L, cs => do let r ← est b (p.take (lg m)) (cs.take m); let l ← go L (cs.drop m); return r :: l
  let r ← go L cs
  let q ← pows "" y (lg L.length)
  est b q r

end B

/-! ## Kernels as C functions -/

/-- `k` doubles. -/
@[reducible] def f64s : ℕ → List Ty
  | 0 => []
  | k + 1 => .f64 :: f64s k

/-- Words of the row `o + i` of a table with rows of `2^s` words. -/
structure Ld where
  nT : String
  T : List (BitVec 64)
  s : ℕ
  ks : List ℕ
  o : ℕ

/-- The operations of a kernel and its results: `code` gets the arguments and the words. -/
def kops (nin : ℕ) (Ls : List Ld) (code : List Va → List Va → B (List Va)) : List Va × List KOp :=
  let m := (Ls.map fun L => L.ks.length).sum
  let r := code ((List.range nin).map .v) ((List.range m).map fun i => .v (nin + i)) ⟨nin + m, []⟩
  (r.1, r.2.ops.reverse)

/-- The index, behind `n` doubles. -/
def ixE : (n : ℕ) → Exp (Ctx [.u32] n) .u32
  | 0 => .var .zero
  | n + 1 => .var (go (n + 1))
where
  go : (n : ℕ) → Var (Ctx [.u32] n) .u32
    | 0 => .zero
    | n + 1 => .succ (go n)

/-- The word `k` of the row `i`. -/
def ldE (n : ℕ) (L : Ld) (k : ℕ) : Exp (Ctx [.u32] n) .f64 :=
  .ofBits64 (.table L.nT L.T (.iadd (.shl (if L.o = 0 then ixE n else .iadd (ixE n) (.word (BitVec.ofNat 32 L.o))) L.s) (.word (BitVec.ofNat 32 k))))

/-- The words of one row, and of all. -/
def ldsE {t : Ty} : (L : Ld) → (ks : List ℕ) → (n : ℕ) → Exp (Ctx [.u32] (SL.bump ks.length n)) t → Exp (Ctx [.u32] n) t
  | _, [], _, e => e
  | L, k :: ks, n, e => .let_ "" (ldE n L k) (ldsE L ks (n + 1) e)

def ldsN : List Ld → ℕ → ℕ
  | [], n => n
  | L :: Ls, n => ldsN Ls (SL.bump L.ks.length n)

def ldssE {t : Ty} : (Ls : List Ld) → (n : ℕ) → Exp (Ctx [.u32] (ldsN Ls n)) t → Exp (Ctx [.u32] n) t
  | [], _, e => e
  | L :: Ls, n, e => ldsE L L.ks n (ldssE Ls _ e)

/-- `k` results. -/
def outE {Γ : List Ty} (n : ℕ) : (k : ℕ) → List Va → Exp (Ctx Γ n) (.tup (f64s k))
  | 0, _ => .tnil
  | k + 1, l => .tcons ((l.headD (.c 0)).ir n) (outE n k l.tail)

/-- A kernel of an index and `nin` doubles, with `k` results. -/
def kerE (nin k : ℕ) (Ls : List Ld) (code : List Va → List Va → B (List Va)) : Exp (Ctx [.u32] nin) (.tup (f64s k)) :=
  ldssE Ls nin (kcomp (kops nin Ls code).2 _ (outE _ k (kops nin Ls code).1))

/-- A kernel with one result. -/
def kerE1 (nin : ℕ) (Ls : List Ld) (code : List Va → List Va → B (List Va)) : Exp (Ctx [.u32] nin) .f64 :=
  ldssE Ls nin (kcomp (kops nin Ls code).2 _ (((kops nin Ls code).1.headD (.c 0)).ir _))

/-- A kernel of doubles alone. -/
def kerP (nin k : ℕ) (code : List Va → B (List Va)) : Exp (Ctx [] nin) (.tup (f64s k)) :=
  kcomp (kops nin [] fun a _ => code a).2 _ (outE _ k (kops nin [] fun a _ => code a).1)

end Mathri.Special.BesselN.F64
