/-
`rel_entr` (`k = false`) and `kl_div` (`k = true`) as MathriIR in binary64, for finite `x, y > 0`. With
`d = x - y` and `q`, `w` quotients rounded once, whose remainders the program computes:

    32·|d| ≤ x    w = d/x, p = d·w:
                  rel_entr = d + p·(1/2 + w·q13(w))
                  kl_div   = p/2 + (p·w·q13(w) + (e - w·r)/2)          e, r: the errors of p and of w
    otherwise     q = x/y, H + L = log q, P = x·H:
                  rel_entr = P + (e + x·L - r)                         e: the error of P, r = q·y - x
                  kl_div   = the same less d, whose own error is added too

(`ker`). Its range is that of `x` and `y` in `[2^-240, 2^240)` (`Hot`); other arguments (`slow`)

* are scaled by one power of two where `x/y` is within `2^±60`, as the functions are homogeneous;
* else have `log(x/y)` from the scaled arguments and a multiple of `log 2` (`ext`), but for `kl_div` at
  `y ≥ 2^60·x`, which is `y`.
-/
module

public import Mathri.Special.RelEntr.F64.Shell
public import Mathri.Special.RelEntr.Poly
public import Mathri.Special.F64.LnPair
public import Mathri.Special.F64.ScaleBack
public import Mathri.F64.TwoSum
public import Mathri.F64.TwoProd
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.IR Mathri.F64 Mathri.F64.Pair Mathri.F64.XLog Mathri.Special.F64 FloatLib.Floats
open Mathri.Log2 (L64Words)
open Mathri.Log (wLnHa wLnHb)

/-- The words of `32`, `1/2`, `2^60`, `2^240`, `2^-240`, `2^660`, `2^-660`, `660`, `-660`. -/
def w32 : Nat := 0x4040000000000000
def wH : Nat := 0x3fe0000000000000
def w60 : Nat := 0x43b0000000000000
def wHi : Nat := 0x4ef0000000000000
def wLo : Nat := 0x30f0000000000000
def wUp : Nat := 0x6930000000000000
def wDn : Nat := 0x16b0000000000000
def wC : Nat := 0x4084a00000000000
def wCn : Nat := 0xc084a00000000000

/-! ## The model -/

/-- `a·b - c`, rounded once, for a `c` near `a·b`. -/
def res (b : Bool) (x y c : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma x y (-c) else dkP x y c

/-- Near `x = y`. -/
def nearK (k b : Bool) (x d : Binary64) : Binary64 :=
  let w := d / x
  let p := d * w
  if k then
    p * d64 wH + ma b (p * w) (q13 b w) ((res b d w p - w * res b w x d) * d64 wH)
  else ma b p (ma b w (q13 b w) (d64 wH)) d

/-- What follows `P = x·H`. -/
def farT (b : Bool) (x y q H L : Binary64) : Binary64 :=
  (res b x H (x * H) + x * L) - res b q y x

/-- Away from `x = y`. -/
def farK (k b : Bool) (W : L64Words) (x y : Binary64) : Binary64 :=
  let q := x / y
  let l := lnPair b W q
  let P := x * l.1
  let t := farT b x y q l.1 l.2
  if k then
    let d := t2s x (-y)
    let S := t2s P (-d.1)
    S.1 + ((t - d.2) + S.2)
  else P + t

/-- `|d|`. -/
def absF (d : Binary64) : Binary64 := d64 (absW d).toNat

/-- The kernel. -/
def ker (k b : Bool) (W : L64Words) (x y : Binary64) : Binary64 :=
  if x < d64 w32 * absF (x - y) then farK k b W x y else nearK k b x (x - y)

/-- A power of two that brings `x` into the range of the kernel, its exponent, and its inverse. -/
def scl (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  if x < d64 wLo then (d64 wUp, d64 wC, d64 wDn)
  else if x < d64 wHi then (d64 wOne64, d64 0, d64 wOne64) else (d64 wDn, d64 wCn, d64 wUp)

/-- `log(x/y)` of the scaled `x`, `y`, less `1` for `kl_div`, as a pair. -/
def extG (k b : Bool) (W : L64Words) (x y m : Binary64) : Binary64 × Binary64 :=
  let l := lnPair b W (x / y)
  let S := t2s (m * d64 wLnHa) l.1
  let t := S.2 + (m * d64 wLnHb + l.2)
  (S.1, if k then t - d64 wOne64 else t)

/-- `x·log(x/y)`, less `x` for `kl_div`, of `x/y` far from `1`; `m` corrects the scalings. -/
def ext (k b : Bool) (W : L64Words) (x y m : Binary64) : Binary64 :=
  let g := extG k b W x y m
  x * g.1 + (res b x g.1 (x * g.1) + x * g.2)

/-- `x/y` within `2^±60`. -/
def Mod (x y : Binary64) : Prop := x < y * d64 w60 ∧ y < x * d64 w60

instance (x y : Binary64) : Decidable (Mod x y) := inferInstanceAs (Decidable (_ ∧ _))

/-- The kernel for all finite `x, y > 0`. -/
def slow (k b : Bool) (W : L64Words) (x y : Binary64) : Binary64 :=
  let s := scl x
  if Mod x y then sback (ker k b W (x * s.1) (y * s.1)) s.2.2
  else if k = true ∧ x < y then y
  else
    let t := scl y
    sback (ext k b W (x * s.1) (y * t.1) (t.2.1 - s.2.1)) s.2.2

/-- `2^-240 ≤ x < 2^240`: one comparison of its word. -/
def Hot (x : Binary64) : Prop := (wd x - BitVec.ofNat 64 wLo).toNat < (BitVec.ofNat 64 (wHi - wLo)).toNat

instance (x : Binary64) : Decidable (Hot x) := inferInstanceAs (Decidable (_ < _))

/-- The whole function. -/
def full (k b : Bool) (W : L64Words) (x y : Binary64) : Binary64 :=
  if Hot x then if Hot y then ker k b W x y else shell k (slow k b W) x y else shell k (slow k b W) x y

/-! ## The program -/

def resIR (b : Bool) {Γ : List Ty} (x y c : Exp Γ .f64) : Exp Γ .f64 :=
  if b then .fma64 x y (.neg64 c) else dkPCall x y c

/-- `t2s`. -/
def t2sIR {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["a", "b"]) (.tcons x (.tcons y .tnil))
  -- [s, b, a, …]
  (.let_ "s" (.add64 (v# 1) (v# 0))
  -- [bb, s, b, a, …]
  (.let_ "bb" (.sub64 (v# 0) (v# 2))
    (.tcons (v# 1) (.tcons (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0))) .tnil))))

/-- `nearK` on `[d, y, x]`. -/
def nearIR' (k b : Bool) : Exp [.f64, .f64, .f64] .f64 :=
  -- [w, d, y, x]
  .let_ "w" (.div64 (v# 0) (v# 2))
  -- [p, w, d, y, x]
  (.let_ "p" (.mul64 (v# 1) (v# 0))
  (if k then
    -- [r, p, w, d, y, x]
    .note (.rem "The errors of w (times -x) and of p.") <|
    .let_ "r" (resIR b (v# 1) (v# 4) (v# 2))
    -- [e, r, p, w, d, y, x]
    (.let_ "e" (resIR b (v# 3) (v# 2) (v# 1))
    -- [q, e, r, p, w, d, y, x]
    (.let_ "q" (.let_ "" (v# 3) (q13IR b))
      (.add64 (.mul64 (v# 3) (.f64 wH)) (maIR b (.mul64 (v# 3) (v# 4)) (v# 0)
        (.mul64 (.sub64 (v# 1) (.mul64 (v# 4) (v# 2))) (.f64 wH))))))
  else
    -- [q, p, w, d, y, x]
    .let_ "q" (.let_ "" (v# 1) (q13IR b)) (maIR b (v# 1) (maIR b (v# 2) (v# 0) (.f64 wH)) (v# 3))))

/-- `farK` on `[d, y, x]`. -/
def farIR (k b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64] .f64 :=
  -- [q, d, y, x]
  .let_ "q" (.div64 (v# 2) (v# 1))
  -- [L, H, q, d, y, x]
  (.unpack (names := ["H", "L"]) (lnPairIR b W)
  -- [P, L, H, q, d, y, x]
  (.let_ "P" (.mul64 (v# 5) (v# 1))
  -- [t, P, L, H, q, d, y, x]
  (.note (.rem "\nThe error of P, the low part, and the remainder of q.") <|
  .let_ "t" (.sub64 (.add64 (resIR b (v# 6) (v# 2) (v# 0)) (.mul64 (v# 6) (v# 1))) (resIR b (v# 3) (v# 5) (v# 6)))
  (if k then
    -- [de, dh, t, P, L, H, q, d, y, x]
    .note (.rem "\nLess x - y.") <|
    .unpack (names := ["dh", "de"]) (t2sIR (v# 7) (.neg64 (v# 6)))
    -- [s, S, de, dh, t, P, …]
    (.unpack (names := ["S", "s"]) (t2sIR (v# 3) (.neg64 (v# 1)))
      (.add64 (v# 1) (.add64 (.sub64 (v# 4) (v# 2)) (v# 0))))
  else .add64 (v# 1) (v# 0)))))

/-- `ker` on `[y, x]`. -/
def kerIR (k b : Bool) (W : L64Words) : Exp [.f64, .f64] .f64 :=
  -- [d, y, x]
  .let_ "d" (.sub64 (v# 1) (v# 0))
  (.ite (.lt64 (v# 2) (.mul64 (.f64 w32) (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))))
    (.note (.rem "\nx and y apart: x (H + L), H + L = log(x/y).") <| farIR k b W)
    (.note (.rem (if k then "\nNear x = y: d w (1/2 + w q(w)), w = d/x."
      else "\nNear x = y: d + d w (1/2 + w q(w)), w = d/x.")) <| nearIR' k b))

/-- `scl` on `[x, …]`. -/
def sclIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64]) :=
  .ite (.lt64 x (.f64 wLo)) (.tcons (.f64 wUp) (.tcons (.f64 wC) (.tcons (.f64 wDn) .tnil)))
    (.ite (.lt64 x (.f64 wHi)) (.tcons (.f64 wOne64) (.tcons (.f64 0) (.tcons (.f64 wOne64) .tnil)))
      (.tcons (.f64 wDn) (.tcons (.f64 wCn) (.tcons (.f64 wUp) .tnil))))

/-- `ext` on `[m, y, x]`. -/
def extIR (k b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64] .f64 :=
  -- [q, m, y, x]
  .let_ "q" (.div64 (v# 2) (v# 1))
  -- [L, H, q, m, y, x]
  (.unpack (names := ["H", "L"]) (lnPairIR b W)
  -- [s, S, L, H, q, m, y, x]
  (.unpack (names := ["S", "s"]) (t2sIR (.mul64 (v# 3) (.f64 wLnHa)) (v# 1))
  -- [t, s, S, L, H, q, m, y, x]
  (.let_ "t" (.add64 (v# 0) (.add64 (.mul64 (v# 5) (.f64 wLnHb)) (v# 2)))
  -- [l, t, s, S, L, H, q, m, y, x]
  (.let_ "l" (if k then .sub64 (v# 0) (.f64 wOne64) else v# 0)
  -- [P, l, t, s, S, L, H, q, m, y, x]
  (.let_ "P" (.mul64 (v# 9) (v# 3))
    (.add64 (v# 0) (.add64 (resIR b (v# 10) (v# 4) (v# 0)) (.mul64 (v# 10) (v# 1)))))))))

/-- `slow` on `[y, x]`; `nm` begins the names of its C functions. -/
def slowIR (nm : String) (k b : Bool) (W : L64Words) : Exp [.f64, .f64] .f64 :=
  -- [bk, c, s, y, x]
  .unpack (names := ["s", "c", "back"]) (sclIR (v# 1))
  (.ite (.ite (.lt64 (v# 4) (.mul64 (v# 3) (.f64 w60))) (.lt64 (v# 3) (.mul64 (v# 4) (.f64 w60))) (.bconst false))
    (.note (.rem "x/y within 2^+-60: scale both.") <|
      sbackIR (.call (ps := [.f64, .f64]) (nm ++ "_ker") .dontCare (kerIR k b W)
        (.tcons (.mul64 (v# 4) (v# 2)) (.tcons (.mul64 (v# 3) (v# 2)) .tnil))) (v# 0))
    (if k then .ite (.lt64 (v# 4) (v# 3)) (v# 3) e else e))
where
  e : Exp [.f64, .f64, .f64, .f64, .f64] .f64 :=
    -- [bk', c', t, bk, c, s, y, x]
    .note (.rem "\nlog(x/y) from the scaled arguments and a multiple of log(2).") <|
    .unpack (names := ["t", "c2", "back2"]) (sclIR (v# 3))
      (sbackIR (.call (ps := [.f64, .f64, .f64]) (nm ++ "_ext") .cold (extIR k b W)
        (.tcons (.mul64 (v# 7) (v# 5)) (.tcons (.mul64 (v# 6) (v# 2)) (.tcons (.sub64 (v# 1) (v# 4)) .tnil)))) (v# 3))

/-- The certified programs; `nm` begins the names of their C functions. -/
def reFn (k b : Bool) (nm : String) (W : L64Words) (name : String) : Fn2D :=
  let c : Exp [.f64, .f64] .f64 :=
    .note (.rem "\nHuge and tiny arguments, zeros, negative arguments, infinities and NaN.") <|
    .call (ps := [.f64, .f64]) (nm ++ "_slow") .cold (shellIR nm k (slowIR nm k b W))
      (.tcons (v# 1) (.tcons (v# 0) .tnil))
  ⟨name, .ite (.expect (.ult (.isub (.bits64 (v# 1)) (.word (BitVec.ofNat 64 wLo)))
      (.word (BitVec.ofNat 64 (wHi - wLo)))) true)
    (.ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wLo)))
      (.word (BitVec.ofNat 64 (wHi - wLo)))) true) (kerIR k b W) c) c⟩

theorem resIR_eval (b : Bool) {Γ : List Ty} (x y c : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (resIR b x y c).evalP pool ρ = res b (x.evalP pool ρ) (y.evalP pool ρ) (c.evalP pool ρ) := by
  cases b
  · simp only [resIR, res, Bool.false_eq_true, ite_false, dkPCall_eval]
  · simp only [resIR, res, ite_true, Exp.evalP]

theorem t2sIR_eval {Γ : List Ty} (x y : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (t2sIR x y).evalP pool ρ = ((t2s (x.evalP pool ρ) (y.evalP pool ρ)).1,
      (t2s (x.evalP pool ρ) (y.evalP pool ρ)).2, ()) := by
  simp only [t2sIR, t2s, Exp.evalP, Env.get, Env.pushT, List.reverseAux]

private theorem maIR_eval (b : Bool) {Γ : List Ty} (x y c : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (maIR b x y c).evalP pool ρ = ma b (x.evalP pool ρ) (y.evalP pool ρ) (c.evalP pool ρ) := by
  cases b <;> simp only [maIR, ma, Exp.evalP, Bool.false_eq_true, ite_false, ite_true]

attribute [local irreducible] ma maIR res resIR q13 q13IR ExecFloat.Binary.ofNatBits in
private theorem nearIR'_eval (k b : Bool) (pool : Nat → Binary32) (x y d : Binary64) :
    (nearIR' k b).evalP pool (.cons d (.cons y (.cons x .nil))) = nearK k b x d := by
  cases k <;> simp only [nearIR', nearK, Exp.evalP, Env.get, maIR_eval, resIR_eval, q13IR_eval, d64,
    Bool.false_eq_true, ite_false, ite_true]

attribute [local irreducible] t2s t2sIR res resIR lnPair lnPairIR ExecFloat.Binary.ofNatBits in
private theorem farIR_eval (k b : Bool) (W : L64Words) (pool : Nat → Binary32) (x y d : Binary64) :
    (farIR k b W).evalP pool (.cons d (.cons y (.cons x .nil))) = farK k b W x y := by
  cases k <;> simp only [farIR, farK, farT, Exp.evalP, Env.get, Env.pushT, List.reverseAux, t2sIR_eval,
    resIR_eval, lnPairIR_eval, Bool.false_eq_true, ite_false, ite_true]

attribute [local irreducible] nearIR' nearK farIR farK ExecFloat.Binary.ofNatBits in
theorem kerIR_eval (k b : Bool) (W : L64Words) (pool : Nat → Binary32) (x y : Binary64) :
    (kerIR k b W).evalP pool (.cons y (.cons x .nil)) = ker k b W x y := by
  simp only [kerIR, ker, Exp.evalP, Env.get, nearIR'_eval, farIR_eval, decide_eq_true_eq, d64]
  rfl

attribute [local irreducible] t2s t2sIR res resIR lnPair lnPairIR ExecFloat.Binary.ofNatBits in
private theorem extIR_eval (k b : Bool) (W : L64Words) (pool : Nat → Binary32) (x y m : Binary64) :
    (extIR k b W).evalP pool (.cons m (.cons y (.cons x .nil))) = ext k b W x y m := by
  cases k <;> simp only [extIR, ext, extG, Exp.evalP, Env.get, Env.pushT, List.reverseAux, t2sIR_eval,
    resIR_eval, lnPairIR_eval, d64, Bool.false_eq_true, ite_false, ite_true]

attribute [local irreducible] ExecFloat.Binary.ofNatBits in
private theorem sclIR_eval {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (sclIR x).evalP pool ρ = ((scl (x.evalP pool ρ)).1, (scl (x.evalP pool ρ)).2.1,
      (scl (x.evalP pool ρ)).2.2, ()) := by
  simp only [sclIR, scl, Exp.evalP, d64]
  by_cases h1 : x.evalP pool ρ < ExecFloat.Binary.ofNatBits wLo
  · simp only [h1, decide_true, ite_true]
  · by_cases h2 : x.evalP pool ρ < ExecFloat.Binary.ofNatBits wHi <;>
      simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]

attribute [local irreducible] ext extIR scl sclIR sback sbackIR ExecFloat.Binary.ofNatBits in
private theorem e_eval (nm : String) (k b : Bool) (W : L64Words) (pool : Nat → Binary32)
    (x y s c bk : Binary64) :
    (slowIR.e nm k b W).evalP pool (.cons bk (.cons c (.cons s (.cons y (.cons x .nil))))) =
      sback (ext k b W (x * s) (y * (scl y).1) ((scl y).2.1 - c)) bk := by
  simp only [slowIR.e, Exp.evalP, Env.get, Env.pushT, List.reverseAux, sclIR_eval, sbackIR_eval, extIR_eval]

attribute [local irreducible] ker kerIR ext extIR scl sclIR sback sbackIR slowIR.e
  ExecFloat.Binary.ofNatBits in
private theorem slowIR_eval (nm : String) (k b : Bool) (W : L64Words) (pool : Nat → Binary32)
    (x y : Binary64) : (slowIR nm k b W).evalP pool (.cons y (.cons x .nil)) = slow k b W x y := by
  have hc : ∀ p q : Prop, ∀ [Decidable p] [Decidable q],
      ((if p then decide q else false) = true) = (p ∧ q) := fun p q _ _ => by
    by_cases hp : p <;> simp [hp]
  cases k <;> simp only [slowIR, slow, Mod, Exp.evalP, Env.get, Env.pushT, List.reverseAux, sclIR_eval,
    sbackIR_eval, kerIR_eval, e_eval, decide_eq_true_eq, hc, d64, Bool.false_eq_true, ite_false, ite_true,
    false_and, true_and]

attribute [local irreducible] ker kerIR slow slowIR shell shellIR ExecFloat.Binary.ofNatBits in
theorem reFn_run (k b : Bool) (nm : String) (W : L64Words) (name : String) (x y : Binary64) :
    (reFn k b nm W name).run x y = full k b W x y := by
  have hs : ∀ pool : Nat → Binary32, (shellIR nm k (slowIR nm k b W)).evalP pool (.cons y (.cons x .nil)) =
      shell k (slow k b W) x y := fun pool => by
    rw [shellIR_eval]
    exact congrArg (fun g => shell k g x y) (funext₂ fun x y => slowIR_eval nm k b W pool x y)
  simp only [Fn2D.run, reFn, Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, kerIR_eval, hs,
    decide_eq_true_eq]
  rfl

end Mathri.Special.RelEntr.F64
