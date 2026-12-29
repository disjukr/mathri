/-
The parts of the binary64 `beta` and `lbeta` (docs/beta64.md) as MathriIR programs, each with its value, with FMA (`f`) or
without.
-/
module

public import Mathri.Special.Beta.F64.Mid
public import Mathri.Special.Beta.F64.Edge
public import Mathri.Special.Beta.F64.Huge

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Digamma.F64 Mathri.Pow.F64.Dd FloatLib.Floats

variable {Γ : List Ty}

/-- The names of the C functions. -/
def nmB (f : Bool) (s : String) : String := if f then s else s ++ "_nf"

/-- Two values of a tuple. -/
theorem unpack2 {t : Ty} {e : Exp Γ (.tup [.f64, .f64])} {body : Exp (.f64 :: .f64 :: Γ) t} {ns : List String} {ρ : Env Γ}
    {p : Binary64 × Binary64} (h : e.evalP rwPool ρ = (p.1, p.2, ())) :
    (Exp.unpack e body ns).evalP rwPool ρ = body.evalP rwPool (.cons p.2 (.cons p.1 ρ)) := by
  change body.evalP rwPool (Env.pushT (ts := [.f64, .f64]) (e.evalP rwPool ρ) ρ) = _
  rw [h]; rfl

theorem let1 {s t : Ty} {n : String} {e : Exp Γ s} {body : Exp (s :: Γ) t} {ρ : Env Γ} {x : s.denote} (h : e.evalP rwPool ρ = x) :
    (Exp.let_ n e body).evalP rwPool ρ = body.evalP rwPool (.cons x ρ) := by subst h; rfl

/-- A choice between pairs. -/
theorem ite2 {c : Exp Γ .bool} {a b : Exp Γ (.tup [.f64, .f64])} {ρ : Env Γ} {P : Prop} [Decidable P] {A B : Binary64 × Binary64}
    (hc : c.evalP rwPool ρ = decide P) (ha : a.evalP rwPool ρ = (A.1, A.2, ())) (hb : b.evalP rwPool ρ = (B.1, B.2, ())) :
    (Exp.ite c a b).evalP rwPool ρ = ((if P then A else B).1, (if P then A else B).2, ()) := by
  rw [ite_eval hc ha hb]; split <;> rfl

/-! ## Pairs -/

def t2sV (a b : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "S" (.add64 (.var a) (.var b)) <| .let_ "B" (.sub64 (v# 0) (.var a.succ)) <|
  .tcons (v# 1) (.tcons (.add64 (.sub64 (.var a.succ.succ) (.sub64 (v# 1) (v# 0))) (.sub64 (.var b.succ.succ) (v# 0))) .tnil)

theorem t2sV_eval (a b : Var Γ .f64) (ρ : Env Γ) :
    (t2sV a b).evalP rwPool ρ = ((t2s (ρ.get a) (ρ.get b)).1, (t2s (ρ.get a) (ρ.get b)).2, ()) := rfl

def addPV (a b c d : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "S" (.add64 (.var a) (.var c)) <| .let_ "B" (.sub64 (v# 0) (.var a.succ)) <|
  .tcons (v# 1) (.tcons (.add64 (.add64 (.sub64 (.var a.succ.succ) (.sub64 (v# 1) (v# 0))) (.sub64 (.var c.succ.succ) (v# 0)))
    (.add64 (.var b.succ.succ) (.var d.succ.succ))) .tnil)

theorem addPV_eval (a b c d : Var Γ .f64) (ρ : Env Γ) : (addPV a b c d).evalP rwPool ρ =
    ((addP (ρ.get a, ρ.get b) (ρ.get c, ρ.get d)).1, (addP (ρ.get a, ρ.get b) (ρ.get c, ρ.get d)).2, ()) := rfl

/-- `(a, b) - (c, d)`. -/
def subPV (a b c d : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "mh" (.neg64 (.var c)) <| .let_ "ml" (.neg64 (.var d.succ)) <| addPV a.succ.succ b.succ.succ (.succ .zero) .zero

theorem subPV_eval (a b c d : Var Γ .f64) (ρ : Env Γ) : (subPV a b c d).evalP rwPool ρ =
    ((addP (ρ.get a, ρ.get b) (negP (ρ.get c, ρ.get d))).1, (addP (ρ.get a, ρ.get b) (negP (ρ.get c, ρ.get d))).2, ()) := rfl

def addDV (a b c : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "S" (.add64 (.var a) (.var c)) <| .let_ "B" (.sub64 (v# 0) (.var a.succ)) <|
  .tcons (v# 1) (.tcons (.add64 (.add64 (.sub64 (.var a.succ.succ) (.sub64 (v# 1) (v# 0))) (.sub64 (.var c.succ.succ) (v# 0)))
    (.var b.succ.succ)) .tnil)

theorem addDV_eval (a b c : Var Γ .f64) (ρ : Env Γ) : (addDV a b c).evalP rwPool ρ =
    ((addD (ρ.get a, ρ.get b) (ρ.get c)).1, (addD (ρ.get a, ρ.get b) (ρ.get c)).2, ()) := rfl

def mulDV (f : Bool) (k h l : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "P" (.mul64 (.var k) (.var h)) <|
  .tcons (v# 0) (.tcons (maIR f (.var k.succ) (.var l.succ) (mulEIR f (.var k.succ) (.var h.succ) (v# 0))) .tnil)

theorem mulDV_eval (f : Bool) (k h l : Var Γ .f64) (ρ : Env Γ) : (mulDV f k h l).evalP rwPool ρ =
    ((mulD f (ρ.get k) (ρ.get h, ρ.get l)).1, (mulD f (ρ.get k) (ρ.get h, ρ.get l)).2, ()) := by
  simp only [mulDV, mulD, Exp.evalP, Env.get, maIR_evalP, mulEIR_eval]

/-- `(k - h)·(p, q)`; `h` is `0` or `1/2`. -/
def kMulV (f : Bool) (w : ℕ) (k p q : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "mh" (.neg64 (.f64 w)) <|
  .unpack (names := ["kh", "kl"]) (t2sV k.succ .zero) <|
  .unpack (names := ["Ph", "Pl"]) (mulDV f (.succ .zero) p.succ.succ.succ q.succ.succ.succ) <|
  .tcons (v# 1) (.tcons (.add64 (v# 0) (.mul64 (v# 2) (.var p.succ.succ.succ.succ.succ))) .tnil)

theorem kMulV_eval (f : Bool) (w : ℕ) (k p q : Var Γ .f64) (ρ : Env Γ) : (kMulV f w k p q).evalP rwPool ρ =
    ((kMul f (ρ.get k) (d64 w) (ρ.get p, ρ.get q)).1, (kMul f (ρ.get k) (d64 w) (ρ.get p, ρ.get q)).2, ()) := by
  unfold kMulV kMul
  refine (let1 (x := -d64 w) rfl).trans ((unpack2 (t2sV_eval _ _ _)).trans ?_)
  simp only [Env.get]
  change _ = ((addLo (mulD f (t2s (ρ.get k) (-d64 w)).1 _) _).1, _)
  generalize t2s (ρ.get k) (-d64 w) = s
  exact unpack2 (mulDV_eval f _ _ _ _)

/-! ## The logarithm and the rows -/

/-- `lnF`. -/
def lnCall (f : Bool) (T : List (BitVec 64)) (X : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["X"]) (nmB f "beta_log") .dontCare (lnFIR f T) (.tcons X .tnil)

theorem lnCall_eval (f : Bool) (T : List (BitVec 64)) (X : Exp Γ .f64) (ρ : Env Γ) :
    (lnCall f T X).evalP rwPool ρ = ((lnF f T (X.evalP rwPool ρ)).1, (lnF f T (X.evalP rwPool ρ)).2, ()) :=
  lnFIR_eval f T _ _

/-- The row, on `[k, y, x]`: `log Γ(y)` for `y` near `x` or `1 + x`, and the slope; the word `k` of the row is `c` or `c - 1`. -/
def rowBodyB (f : Bool) (T : List (BitVec 64)) : Exp [.u32, .f64, .f64] (.tup [.f64, .f64, .f64]) :=
  .note (.rem "log Gamma(c + z) = h + l and its slope at c + z, from the row of y; c its center.") <|
  .let_ "r" (.shl (.isub (.trunc (.shr (.bits64 (v# 1)) 48)) (.word 0x3ff0#32)) 4) <|
  .let_ "rp" (v# 0) <|
  .let_ "z" (.sub64 (v# 4) (.ofBits64 (.table "" T (.iadd (v# 1) (v# 2))))) <| .let_ "zs" (v# 0) <|
  .unpack (names := ["s", "t"]) (rowKerIR f T) <|
  -- [t, s, zs, z, rp, r, k, y, x]
  .let_ "k0" (rwIR T (v# 5) 2) <|
  .let_ "D" (maIR f (.add64 (v# 0) (v# 0)) (v# 4) (rwIR T (v# 6) 0)) <|
  .unpack (names := ["h", "l"]) (t2sV (.succ (.succ (.succ .zero))) (.succ (.succ .zero))) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 2) .tnil))

/-- The word. -/
def kW (o : Bool) : BitVec 32 := if o then 13#32 else 12#32

theorem rowBodyB_eval (f : Bool) (T : List (BitVec 64)) (o : Bool) (x : Binary64) :
    (rowBodyB f T).evalP rwPool (.cons (kW o) (.cons (argY o x) (.cons x .nil))) =
      ((rowP f T o x).1, (rowP f T o x).2, g1D f T o x, ()) := by
  unfold rowBodyB rowP normP g1F g1D
  have hz : x - argC T o (argY o x) =
      x - ExecFloat.Binary.ofNatBits (T.getD ((rowR (argY o x) + kW o).toNat % T.length) 0).toNat := by
    unfold argC kW; cases o <;> rfl
  rw [hz]
  generalize argY o x = y
  refine (let1 (x := rowR y) rfl).trans ((let1 (x := rowR y) rfl).trans ((let1 (x := x - ExecFloat.Binary.ofNatBits (T.getD ((rowR y + kW o).toNat % T.length) 0).toNat) rfl).trans
    ((let1 (x := x - ExecFloat.Binary.ofNatBits (T.getD ((rowR y + kW o).toNat % T.length) 0).toNat) rfl).trans ?_)))
  refine (unpack2 (rowKerIR_eval f T _ _ _ _ _)).trans ?_
  unfold dK
  generalize x - ExecFloat.Binary.ofNatBits (T.getD ((rowR y + kW o).toNat % T.length) 0).toNat = z
  generalize rowKerF f (rowW T (rowR y) (rowR y)) z z = p
  refine (let1 (x := dW T y 2) rfl).trans ((let1 (x := ma f (dW T y 2 + dW T y 2) z (dW T y 0)) ?_).trans ?_)
  · cases f <;> rfl
  · exact unpack2 (t2sV_eval _ _ _)

/-- The call for `x`, with the variable `o` of `x < 1`. -/
def rowCallB (f : Bool) (T : List (BitVec 64)) (o : Var Γ .bool) (x : Var Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64]) :=
  .let_ "k" (.ite (.var o) (.word 13#32) (.word 12#32)) <|
  .let_ "x1" (.add64 (.f64 w1P) (.var x.succ)) <|
  .let_ "y" (.ite (.var o.succ.succ) (v# 0) (.var x.succ.succ)) <|
  .call (ps := [.f64, .f64, .u32]) (params := ["x", "y", "k"]) (nmB f "beta_row") .hot (rowBodyB f T)
    (.tcons (.var x.succ.succ.succ) (.tcons (v# 0) (.tcons (v# 2) .tnil)))

theorem rowCallB_eval (f : Bool) (T : List (BitVec 64)) (o : Var Γ .bool) (x : Var Γ .f64) (ρ : Env Γ) :
    (rowCallB f T o x).evalP rwPool ρ = ((rowP f T (ρ.get o) (ρ.get x)).1, (rowP f T (ρ.get o) (ρ.get x)).2, g1D f T (ρ.get o) (ρ.get x), ()) := by
  refine Eq.trans ?_ (rowBodyB_eval f T (ρ.get o) (ρ.get x))
  unfold kW argY
  change (rowBodyB f T).evalP rwPool (.cons (if ρ.get o = true then 13#32 else 12#32) (.cons (if ρ.get o = true then d64 w1P + ρ.get x else ρ.get x) (.cons (ρ.get x) .nil))) = _
  rfl

theorem unpack3 {t : Ty} {e : Exp Γ (.tup [.f64, .f64, .f64])} {body : Exp (.f64 :: .f64 :: .f64 :: Γ) t} {ns : List String} {ρ : Env Γ}
    {a b c : Binary64} (h : e.evalP rwPool ρ = (a, b, c, ())) :
    (Exp.unpack e body ns).evalP rwPool ρ = body.evalP rwPool (.cons c (.cons b (.cons a ρ))) := by
  change body.evalP rwPool (Env.pushT (ts := [.f64, .f64, .f64]) (e.evalP rwPool ρ) ρ) = _
  rw [h]; rfl

attribute [local irreducible] rowCallB t2sV addPV subPV t2s addP rowP g1D negP

/-- `smV`, on `[y, x]`. -/
def smVIR (f : Bool) (T : List (BitVec 64)) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "a < 16: log Gamma(a) + log Gamma(b) - log Gamma(a + b), of 1 + a, 1 + b and 1 + a + b where a or b is below 1.") <|
  .let_ "oa" (.lt64 (v# 1) (.f64 w1P)) <| .let_ "ob" (.lt64 (v# 1) (.f64 w1P)) <|
  -- [ob, oa, y, x]
  .unpack (names := ["ha", "la", "da"]) (rowCallB f T (.succ .zero) (.succ (.succ (.succ .zero)))) <|
  .unpack (names := ["hb", "lb", "db"]) (rowCallB f T (.succ (.succ (.succ .zero))) (.succ (.succ (.succ (.succ (.succ .zero)))))) <|
  -- [db, lb, hb, da, la, ha, ob, oa, y, x]
  .unpack (names := ["s", "e"]) (t2sV (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) <|
  -- [e, s, db, lb, hb, da, la, ha, ob, oa, y, x]
  .unpack (names := ["hs", "ls", "ds"]) (rowCallB f T (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.succ .zero)) <|
  -- [ds, ls, hs, e, s, db, lb, hb, da, la, ha, …]
  .unpack (names := ["Vh", "Vl"]) (addPV (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) <|
  -- [Vl, Vh, ds, ls, hs, e, …]
  .unpack (names := ["Wh", "Wl"]) (subPV (.succ .zero) .zero (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))) <|
  .tcons (v# 1) (.tcons (.add64 (v# 0) (.neg64 (.mul64 (v# 7) (v# 4)))) .tnil)

theorem smVIR_eval (f : Bool) (T : List (BitVec 64)) (x y : Binary64) :
    (smVIR f T).evalP rwPool (.cons y (.cons x .nil)) = ((smV f T x y).1, (smV f T x y).2, ()) := by
  unfold smVIR smV addLo
  dsimp only
  simp only [Exp.evalP, rowCallB_eval, t2sV_eval, addPV_eval, subPV_eval, Env.get, Env.pushT, List.reverseAux, Prod.mk.eta, d64]

end Mathri.Special.Beta.F64
