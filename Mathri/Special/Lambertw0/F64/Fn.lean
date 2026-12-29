/-
The binary64 `lambertw0` and `lambertwm1` as MathriIR programs (docs/lambertw0.md), with FMA (`b`) or without. Every
result but those near zero is `h0 + l` from a row of a table (`Mathri.Special.Lambertw0.F64.wRow`):

    lambertw0:   1/16 ≤ x                 the row of log x
                 2^-60 ≤ |x| < 1/16       a series
                 -1/4 < x ≤ -1/16         the row of x
                 -1/e < x ≤ -1/4          the row of p = √(2(ex + 1))
                 otherwise, out of line:  |x| < 2^-60 and +∞ give x; x < -1/e, -∞ and NaN give NaN (invalid)

    lambertwm1:  -1/(2e) < x < 0          the row of -log(-x)
                 -1/e < x ≤ -1/(2e)       the row of p
                 otherwise, out of line:  -0 gives -∞ (divide-by-zero), the rest NaN (invalid)
-/
module

public import Mathri.Special.Lambertw0.F64.Arg
public import Mathri.Special.Lambertw0.F64.ArgZ
public import Mathri.Special.Lambertw0.F64.Ser
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.NoFma Mathri.Erf Mathri.Atan Mathri.Special.F64 FloatLib.Floats

/-- The tables and the coefficients of the series. -/
structure Tabs where
  T : List (BitVec 64)
  W : L64Words
  qs : List ℕ

/-- The words of `2^-60`, `1/16`, `-1/16`, `-1/4`, `-RN(1/e)`, `+∞`, the least below `-0`, `-1/(2e)`, `2^52`. -/
def bT : BitVec 64 := 0x3c30000000000000#64
def bC : BitVec 64 := 0x3fb0000000000000#64
def bX : BitVec 64 := 0xbfb0000000000000#64
def bP : BitVec 64 := 0xbfd0000000000000#64
def bE : BitVec 64 := 0xbfd78b56362cef38#64
def bI : BitVec 64 := 0x7ff0000000000000#64
def bM : BitVec 64 := 0x8000000000000001#64
def bH : BitVec 64 := 0xbfc78b56362cef38#64
def w252 : ℕ := 0x4330000000000000
def w4 : ℕ := 0x4010000000000000

/-! ## The models -/

/-- The start of the row of `u` by its leading bits, the first row being that of `k`. -/
def topR (u : BitVec 64) (k : BitVec 32) : BitVec 32 := ((u >>> 49).setWidth 32 - k) <<< 4

/-- The row of a logarithm, found by `v`. -/
def lnRow (b : Bool) (T : List (BitVec 64)) (r : BitVec 32) (lh ll : Binary64) : Binary64 :=
  wRow b T r (lh - f64w (rwAt T r 0) + ll)

/-- The row of `p`, the first being `k`. -/
def pRow (b : Bool) (T : List (BitVec 64)) (k : BitVec 32) (x : Binary64) : Binary64 :=
  let r := (rwJ (pq b x).1 + k) <<< 4
  wRow b T r (pz (pq b x) (f64w (rwAt T r 0)) (f64w (rwAt T r 14)))

/-- The other `x` of `lambertw0`. -/
def slow0 (x : Binary64) : Binary64 :=
  if (absW x).toNat < bT.toNat then x else if bits64 x = bI then x else d64 wNaN64

/-- `lambertw0`. -/
def w0F (b : Bool) (D : Tabs) (x : Binary64) : Binary64 :=
  if (bits64 x - bC).toNat < (bI - bC).toNat then
    let q := lnA b D.W x (d64 w1024)
    lnRow b D.T (topR (bits64 (q.1 + d64 w4)) 0x1ff9#32) q.1 q.2
  else if (absW x - bT).toNat < (bC - bT).toNat then seSum b D.qs x
  else if (bits64 x - bX).toNat < (bP - bX).toNat then
    wRow b D.T (topR (absW x) 0x1f8d#32) (x - f64w (rwAt D.T (topR (absW x) 0x1f8d#32) 0))
  else if (bits64 x - bP).toNat < (bE - bP).toNat then pRow b D.T 91#32 x
  else slow0 x

/-- The other `x` of `lambertwm1`. -/
def slow1 (x : Binary64) : Binary64 :=
  if bits64 x = 0x8000000000000000#64 then f64w (0xfff0000000000000#64).toNat else d64 wNaN64

/-- `|x|`, or `2^52·|x|` for a subnormal `x`, and the offset of its exponent. -/
def nrm (x : Binary64) : Binary64 × Binary64 :=
  if (absW x).toNat < (0x0010000000000000#64).toNat then (f64w (absW x).toNat * d64 w252, d64 w1076)
  else (f64w (absW x).toNat, d64 w1024)

/-- `lambertwm1`. -/
def wm1F (b : Bool) (D : Tabs) (x : Binary64) : Binary64 :=
  if (bits64 x - bM).toNat < (bH - bM).toNat then
    let q := lnA b D.W (nrm x).1 (nrm x).2
    lnRow b D.T (topR (bits64 (-q.1)) 0x1ffd#32) (-q.1) (-q.2)
  else if (bits64 x - bH).toNat < (bE - bH).toNat then pRow b D.T 71#32 x
  else slow1 x

/-! ## The programs -/

/-- A variable by its number. -/
local macro "w#" n:num : term => do
  let mut t ← `(Var.zero)
  for _ in [0:n.getNat] do t ← `(Var.succ $t)
  return t

/-- The name of a helper: a suffix for the variants without FMA. -/
def nm (b : Bool) (s : String) : String := if b then s else s ++ "_nf"

section
variable {Γ : List Ty}

/-- `lnA`, on `[X, A, …]`. -/
def lnAIR (b : Bool) (W : L64Words) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "log(X) = lh + ll: log2(X) = h + l from log2's kernel (A is its exponent offset), times log(2).") <|
  if b then
    -- [l, h, X, A, …]
    .unpack (names := ["h", "l"]) (l64KerIR W) <|
    .let_ "lh" (.mul64 (v# 1) (.f64 wLnH)) <|
    .let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0)))) <|
    .tcons (v# 1) (.tcons (.fma64 (v# 2) (.f64 wLnH) (v# 0)) .tnil)
  else
    .unpack (names := ["h", "l"]) (l64dKerIR W) <|
    .let_ "h1" (hiIR (v# 1) 27) <|
    .tcons (.mul64 (v# 0) (.f64 wLnHa))
      (.tcons (.add64 (.mul64 (v# 1) (.f64 wLnH))
        (.add64 (.mul64 (v# 2) (.f64 wLnHb)) (.mul64 (.sub64 (v# 2) (v# 0)) (.f64 wLnHa)))) .tnil)

theorem lnAIR_eval (b : Bool) (W : L64Words) (X A : Binary64) (ρ : Env Γ) :
    (lnAIR b W).evalP rwPool (.cons X (.cons A ρ)) = ((lnA b W X A).1, (lnA b W X A).2, ()) := by
  cases b
  · simp only [lnAIR, lnA, lnHeadD, hiIR, hi, hiWord, Exp.evalP, l64dKerIR_eval, Env.pushT, List.reverseAux, Env.get,
      Bool.false_eq_true, ite_false]
  · simp only [lnAIR, lnA, lnHead, Exp.evalP, l64KerIR_eval, Env.pushT, List.reverseAux, Env.get, ite_true]

/-- The logarithm, bound. -/
theorem lnA_unpack (b : Bool) (W : L64Words) (X A : Binary64) (ρ : Env Γ) {t : Ty} (nms : List String)
    (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    (Exp.unpack (Γ := .f64 :: .f64 :: Γ) (ts := [.f64, .f64]) (lnAIR b W) e nms).evalP rwPool (.cons X (.cons A ρ)) =
      e.evalP rwPool (.cons (lnA b W X A).2 (.cons (lnA b W X A).1 (.cons X (.cons A ρ)))) := by
  show e.evalP rwPool (Env.pushT (ts := [.f64, .f64]) ((lnAIR b W).evalP rwPool (.cons X (.cons A ρ))) (.cons X (.cons A ρ))) = _
  rw [lnAIR_eval]; rfl

/-- The row at `r` on `z`, one function for the whole program: on `[r, z]`. -/
def rowBody (b : Bool) (T : List (BitVec 64)) : Exp [.u32, .f64] .f64 :=
  .let_ "rp" (v# 0) <| .let_ "zz" (v# 2) <| wRowIR b T

def rowCall (b : Bool) (n : String) (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ .f64 :=
  .call (ps := [.f64, .u32]) (params := ["z", "r"]) (nm b n) .hot (rowBody b T) (.tcons z (.tcons r .tnil))

theorem rowCall_eval (b : Bool) (n : String) (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (rowCall b n T z r).evalP rwPool ρ = wRow b T (r.evalP rwPool ρ) (z.evalP rwPool ρ) :=
  wRowIR_eval b T _ _ _

/-- `topR`. -/
def topIR (u : Exp Γ .u64) (k : BitVec 32) : Exp Γ .u32 := .shl (.isub (.trunc (.shr u 49)) (.word k)) 4

/-- `lnRow`, on `[ll, lh, …]`. -/
def lnRowIR (b : Bool) (n : String) (T : List (BitVec 64)) (r : Exp (.f64 :: .f64 :: Γ) .u32) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "The row by the leading bits, z the logarithm less its center.") <|
  .let_ "r" r <|
  rowCall b n T (.add64 (.sub64 (v# 2) (rwIR T (v# 0) 0)) (v# 1)) (v# 0)

theorem lnRowIR_eval (b : Bool) (n : String) (T : List (BitVec 64)) (r : Exp (.f64 :: .f64 :: Γ) .u32) (lh ll : Binary64)
    (ρ : Env Γ) : (lnRowIR b n T r).evalP rwPool (.cons ll (.cons lh ρ)) =
      lnRow b T (r.evalP rwPool (.cons ll (.cons lh ρ))) lh ll := by
  unfold lnRowIR
  rw [note_eval, let_eval, rowCall_eval]; rfl

/-- `resE`, on variables `ph`, `q`. -/
def resEIR (b : Bool) (ph q : Exp Γ .f64) : Exp Γ .f64 :=
  if b then .fma64 (.neg64 ph) ph q else .sub64 (.sub64 q (.mul64 ph ph)) (mulEIR false ph ph (.mul64 ph ph))

theorem resEIR_eval (b : Bool) (ph q : Exp Γ .f64) (ρ : Env Γ) :
    (resEIR b ph q).evalP rwPool ρ = resE b (ph.evalP rwPool ρ) (q.evalP rwPool ρ) := by
  cases b
  · simp only [resEIR, resE, Bool.false_eq_true, ite_false, Exp.evalP, mulEIR_eval]
  · simp only [resEIR, resE, ite_true, Exp.evalP]

/-- `pRow`, on `[x]`: a function of its own. -/
def pBody (b : Bool) (n : String) (T : List (BitVec 64)) (k : BitVec 32) : Exp [.f64] .f64 :=
  .note (.rem "Near -1/e, by p = sqrt(2*(e*x + 1)): x + 1/e = s + t to twice the precision, x + eh exactly.") <|
  .let_ "d" (.add64 (v# 0) (.f64 wEh)) <|
  .let_ "el" (.f64 wEl) <|
  .let_ "s" (.add64 (v# 1) (v# 0)) <|
  .let_ "bb" (.sub64 (v# 0) (v# 2)) <|
  .let_ "t" (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0))) <|
  .note (.rem "Times 2e, as q + ql.") <|
  .let_ "q" (.mul64 (v# 2) (.f64 wF)) <|
  .let_ "ql" (.add64 (.add64 (.mul64 (v# 3) (.f64 wFl)) (.mul64 (v# 1) (.f64 wF))) (mulEIR b (v# 3) (.f64 wF) (v# 0))) <|
  .note (.rem "p = ph + pr/(2*p); the row j by p to the nearest 1/16, z = p less its center.") <|
  .let_ "ph" (.sqrt64 (v# 1)) <|
  .let_ "pr" (.add64 (resEIR b (v# 0) (v# 2)) (v# 1)) <|
  -- [pr, ph, ql, q, t, bb, s, el, d, x]
  .let_ "r" (.shl (.iadd (.trunc (.bits64 (.add64 (v# 1) (.f64 rwM)))) (.word k)) 4) <|
  rowCall b n T (.add64 (.sub64 (v# 2) (rwIR T (v# 0) 0)) (.mul64 (v# 1) (rwIR T (v# 0) 14))) (v# 0)

theorem pBody_eval (b : Bool) (n : String) (T : List (BitVec 64)) (k : BitVec 32) (x : Binary64) :
    (pBody b n T k).evalP rwPool (.cons x .nil) = pRow b T k x := by
  unfold pBody
  simp only [note_eval, let_eval, rowCall_eval]
  simp only [Exp.evalP, Env.get, mulEIR_eval, resEIR_eval]
  rfl

def pCall (b : Bool) (nf n : String) (T : List (BitVec 64)) (k : BitVec 32) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) (nm b nf) .dontCare (pBody b n T k) (.tcons x .tnil)

theorem pCall_eval (b : Bool) (nf n : String) (T : List (BitVec 64)) (k : BitVec 32) (x : Exp Γ .f64) (ρ : Env Γ) :
    (pCall b nf n T k x).evalP rwPool ρ = pRow b T k (x.evalP rwPool ρ) := pBody_eval b n T k _

/-- The constants `ws`, called `q<i>`, …, in front of `n` variables, and then `b`. -/
def cstIR {t : Ty} : List ℕ → ℕ → (n : ℕ) → ((m : ℕ) → Exp (SL.Ctx Γ m) t) → Exp (SL.Ctx Γ n) t
  | [], _, n, b => b n
  | w :: ws, i, n, b => .let_ s!"q{i}" (.f64 w) (cstIR ws (i + 1) (n + 1) b)

private theorem cstIR_eval {t : Ty} {b : (m : ℕ) → Exp (SL.Ctx Γ m) t} {F : List Binary64 → t.denote}
    (hb : ∀ m (ρ : Env (SL.Ctx Γ m)), (b m).evalP rwPool ρ = F (SL.vals m ρ)) : ∀ (ws : List ℕ) (i n : ℕ) (ρ : Env (SL.Ctx Γ n)),
    (cstIR ws i n b).evalP rwPool ρ = F (ws.reverse.map SL.word ++ SL.vals n ρ)
  | [], _, n, ρ => hb n ρ
  | w :: ws, i, n, ρ => by
    refine (cstIR_eval hb ws (i + 1) (n + 1) (.cons (SL.word w) ρ)).trans (congrArg F ?_)
    rw [List.reverse_cons, List.map_append, List.append_assoc]; rfl

/-- `seSum`, on `[x, …]`. -/
def serIR (b : Bool) (qs : List ℕ) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Near zero: x + l, l = x^3*(q1 + q2*x + ... + q16*x^15) - x^2, by Estrin's scheme.") <|
  .let_ "l" (cstIR (Γ := Γ) qs 1 1 fun m =>
      SL.compile (if b then seOps else seOpsN) m (SL.varIR (SL.after (if b then seOps else seOpsN) m) 0))
    (.add64 (v# 1) (v# 0))

theorem serIR_eval (b : Bool) (qs : List ℕ) (x : Binary64) (ρ : Env Γ) :
    (serIR b qs).evalP rwPool (.cons x ρ) = seSum b qs x := by
  have h := cstIR_eval (Γ := Γ) (t := .f64) (b := fun m =>
      SL.compile (if b then seOps else seOpsN) m (SL.varIR (SL.after (if b then seOps else seOpsN) m) 0))
    (F := fun l => (SL.run (if b then seOps else seOpsN) l).getD 0 (SL.word 0))
    (fun m ρ => by rw [SL.compile_eval, SL.varIR_run]) qs 1 1 (.cons x ρ)
  exact congrArg (x + ·) h

end

/-- The other `x` of `lambertw0`. -/
def slow0Fn : Fn1D := ⟨"lambertw0_slow",
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "|x| < 2^-60 (x to the last bit) and +inf give x; below -1/e, -inf and NaN give NaN.") <|
  .ite (.ult (v# 0) (.word bT)) (v# 1) <|
  .ite (.eq (.bits64 (v# 1)) (.word bI)) (v# 1) <|
  .flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))⟩

theorem slow0Fn_run (x : Binary64) : slow0Fn.run x = slow0 x := by
  unfold slow0Fn Fn1D.run Exp.eval slow0
  rw [show d64 wNaN64 = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat from rfl]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

/-- `lambertw0`. -/
def w0Fn (b : Bool) (D : Tabs) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .note (.rem "1/16 <= x: log w + w = log x, by tables of centers of log x, 8 to a binade of log x + 4.") <|
  .ite (.ult (.isub (v# 0) (.word bC)) (.word (bI - bC)))
    (.let_ "A" (.f64 w1024) <| .let_ "X" (v# 2) <|
     .unpack (names := ["lh", "ll"]) (lnAIR b D.W) <|
     lnRowIR b "lambertw0_row" D.T (topIR (.bits64 (.add64 (v# 1) (.f64 w4))) 0x1ff9#32)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.isub (v# 0) (.word bT)) (.word (bC - bT)))
    (.let_ "x0" (v# 2) (serIR b D.qs)) <|
  .ite (.expect (.ult (.isub (v# 1) (.word bX)) (.word (bP - bX))) true)
    (.note (.rem "-1/4 < x <= -1/16: tables of centers of x.") <|
     .let_ "r" (topIR (v# 0) 0x1f8d#32) <|
     rowCall b "lambertw0_row" D.T (.sub64 (v# 3) (rwIR D.T (v# 0) 0)) (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 1) (.word bP)) (.word (bE - bP))) true)
    (pCall b "lambertw0_edge" "lambertw0_row" D.T 91#32 (v# 2)) <|
  slow0Fn.cold "lambertw0_slow" (v# 2)⟩

theorem w0Fn_run (b : Bool) (D : Tabs) (name : String) (x : Binary64) :
    (w0Fn b D name).run x = w0F b D x := by
  unfold w0Fn w0F Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, note_eval]
  refine ite_eval rfl ?_ ?_
  · rw [let_eval, let_eval]
    exact (lnA_unpack b D.W _ _ _ _ _).trans (lnRowIR_eval b _ D.T _ _ _ _)
  rw [let_eval]
  refine ite_eval rfl ?_ (ite_eval rfl ?_ (ite_eval rfl ?_ (slow0Fn_run x)))
  · rw [let_eval]; exact serIR_eval b _ _ _
  · rw [note_eval, let_eval, rowCall_eval]; rfl
  · rw [pCall_eval]; rfl

/-- `lambertwm1`. -/
def wm1Fn (b : Bool) (D : Tabs) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .note (.rem "-1/(2e) < x < 0: log w - w = log(-x) for w = -W, by tables of centers of -log(-x), 8 to a binade.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word bM)) (.word (bH - bM))) true)
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
     .let_ "a" (.ofBits64 (v# 0)) <|
     .note (.rem "A subnormal x times 2^52.") <|
     .unpack (names := ["Xn", "An"]) (.ite (.expect (.ult (v# 1) (.word 0x0010000000000000#64)) false)
       (.tcons (.mul64 (v# 0) (.f64 w252)) (.tcons (.f64 w1076) .tnil)) (.tcons (v# 0) (.tcons (.f64 w1024) .tnil))) <|
     .let_ "A" (v# 0) <| .let_ "X" (v# 2) <|
     .unpack (names := ["mh", "ml"]) (lnAIR b D.W) <|
     .let_ "lh" (.neg64 (v# 1)) <| .let_ "ll" (.neg64 (v# 1)) <|
     lnRowIR b "lambertwm1_row" D.T (topIR (.bits64 (v# 1)) 0x1ffd#32)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word bH)) (.word (bE - bH))) true)
    (pCall b "lambertwm1_edge" "lambertwm1_row" D.T 71#32 (v# 1)) <|
  .note (.rem "-0 gives -inf, everything else outside (-1/e, 0) NaN.") <|
  .ite (.eq (v# 0) (.word 0x8000000000000000#64)) (.flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64))) <|
  .flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))⟩

theorem wm1Fn_run (b : Bool) (D : Tabs) (name : String) (x : Binary64) : (wm1Fn b D name).run x = wm1F b D x := by
  unfold wm1Fn wm1F Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, note_eval]
  refine ite_eval rfl ?_ (ite_eval rfl ?_ ?_)
  · rw [let_eval, let_eval, note_eval, unpack_eval,
      ite_eval (P := (absW x).toNat < (0x0010000000000000#64).toNat) rfl rfl rfl]
    unfold nrm
    by_cases h : (absW x).toNat < (0x0010000000000000#64).toNat
    · rw [ite_eq_left h, ite_eq_left h]
      exact (lnA_unpack b D.W _ _ _ _ _).trans (lnRowIR_eval b _ D.T _ _ _ _)
    · rw [ite_eq_right h, ite_eq_right h]
      exact (lnA_unpack b D.W _ _ _ _ _).trans (lnRowIR_eval b _ D.T _ _ _ _)
  · rw [pCall_eval]; rfl
  · rw [note_eval]
    unfold slow1
    exact ite_eval rfl rfl rfl

end Mathri.Special.Lambertw0.F64
