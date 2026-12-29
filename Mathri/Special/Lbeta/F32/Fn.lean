/-
`lbeta` in binary32 as a MathriIR program (docs/lbeta.md): a program in binary64 (`lb32Fn`), in round-to-nearest, with FMA (`f`)
or without, whose result is rounded once (`lbfFn`). It is the binary64 `lbeta` but for a small `b`; `a ≥ b > 0` after an
exchange:

    b < 2^-30            log((a + b)/(a·b))
    2^-30 ≤ b < 2^64     h + l = log B(a, b) (`lPairIR`)
    2^64 ≤ b             the leading term

One region below `2^-30` in place of two: `|log B| ≥ 20` there, and binary32 needs `2^-26` of it.
-/
module

public import Mathri.Special.Lbeta.F64.Fn
public import Mathri.Special.IR.Call1

@[expose] public section

namespace Mathri.Special.Lbeta.F32

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.Beta.F64 Mathri.Special.Lbeta.F64 Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats

variable {Γ : List Ty}

def wM30 : ℕ := 0x3e10000000000000

/-- `log((x + y)/(x·y))`. -/
def lSmall (f : Bool) (Td : List (BitVec 64)) (x y : Binary64) : Binary64 :=
  (lnF f Td ((x + y) / (x * y))).1 + (lnF f Td ((x + y) / (x * y))).2

/-- On `x ≥ y > 0`. -/
def lb32F (f : Bool) (T Td : List (BitVec 64)) (x y : Binary64) : Binary64 :=
  if y < d64 wM30 then lSmall f Td x y
  else if y < d64 w2p64 then (lPair f T Td x y).1 + (lPair f T Td x y).2 else lHuge f T Td x y

/-- `lb32F`, on `[y, x, …]`. -/
def lb32IR (f : Bool) (T Td : List (BitVec 64)) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .ite (.lt64 (v# 0) (.f64 wM30))
    (.note (.rem "Below 2^-30, log B(a, b) is log(1/a + 1/b) for binary32.") <|
     .let_ "Q" (.div64 (.add64 (v# 1) (v# 0)) (.mul64 (v# 1) (v# 0))) <|
     .unpack (names := ["Lh", "Ll"]) (lnCall f Td (v# 0)) <| .add64 (v# 1) (v# 0))
    (.ite (.expect (.lt64 (v# 0) (.f64 w2p64)) true)
      (.unpack (names := ["h", "l"]) (lPairC f T Td (.succ .zero) .zero) <| .add64 (v# 1) (v# 0))
      (.call (ps := [.f64, .f64]) (params := ["a", "b"]) (nmB f "lbeta_huge") .cold (lHugeIR f T Td) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

/-- The program in binary64. -/
def lb32Fn (f : Bool) (T Td : List (BitVec 64)) : Fn2D := ⟨"", shellIR "lbeta_ends" (lb32IR f T Td) 0xfff0000000000000#64⟩

/-- The program: `f` on the arguments in binary64, called `mathri_<k>`. -/
def lbfFn (k : String) (f : Fn2D) (name : String) : Fn2 := ⟨name, .rnd (call2 k f (.ext (v# 1)) (.ext (v# 0)))⟩

/-! ## Its value -/

theorem lbfFn_run (k : String) (f : Fn2D) (name : String) (a b : Binary32) :
    (lbfFn k f name).run a b = rndF (f.run (extF a) (extF b)) := by
  unfold Fn2.run lbfFn call2 Exp.eval
  rfl

attribute [local irreducible] lPair lPairC lnCall lnF lHugeIR lHuge

theorem lb32IR_eval (f : Bool) (T Td : List (BitVec 64)) (x y : Binary64) (ρ : Env Γ) :
    (lb32IR f T Td).evalP rwPool (.cons y (.cons x ρ)) = lb32F f T Td x y := by
  unfold lb32IR lb32F
  refine ite_eval rfl ?_ (ite_eval rfl ((unpack2 (lPairC_eval f T Td _ _ _)).trans rfl) (lHugeIR_eval f T Td x y))
  unfold lSmall
  change (Exp.let_ "Q" _ _).evalP rwPool _ = _
  refine (let1 (x := (x + y) / (x * y)) rfl).trans ?_
  generalize (x + y) / (x * y) = Q
  have h : (lnCall f Td (v# 0)).evalP rwPool (.cons Q (.cons y (.cons x ρ)) : Env (.f64 :: .f64 :: .f64 :: Γ)) =
      ((lnF f Td Q).1, (lnF f Td Q).2, ()) := by
    rw [lnCall_eval]; simp only [Exp.evalP, Env.get]
  refine (unpack2 h).trans ?_
  simp only [Exp.evalP, Env.get]

theorem lb32Fn_run (f : Bool) (T Td : List (BitVec 64)) (a b : Binary64) :
    (lb32Fn f T Td).run a b = shellF (lb32F f T Td) 0xfff0000000000000#64 a b :=
  shellIR_eval (fun x y ρ => lb32IR_eval f T Td x y ρ) a b

end Mathri.Special.Lbeta.F32
