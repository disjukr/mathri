/-
`lbeta` in binary64 as a MathriIR program (docs/lbeta.md), in round-to-nearest, with FMA (`f`) or without, on the parts of the
binary64 `beta` (`Mathri.Special.Beta.F64`); `a ≥ b > 0` after an exchange:

    2^-70 ≤ b < 2^64     h + l = log B(a, b) (`lPairIR`)
    b < 2^-70            log(1/a + 1/b), scaled
    2^64 ≤ b             the leading term, homogeneous in (a, b), at the scale of b

The special inputs go out of line (`endsIR`).
-/
module

public import Mathri.Special.Beta.F64.Shell
public import Mathri.Special.Beta.F64.IRPair
public import Mathri.Special.Beta.F64.Huge
public import Mathri.Special.Beta.F64.Edge

@[expose] public section

namespace Mathri.Special.Lbeta.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.Beta.F64 Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats

variable {Γ : List Ty}

def wM70L : ℕ := 0x3b90000000000000
def w2p64 : ℕ := 0x43f0000000000000

/-- `lbeta` on `x ≥ y > 0`. -/
def lbetaF (f : Bool) (T Td : List (BitVec 64)) (x y : Binary64) : Binary64 :=
  if y < d64 wM70L then lTiny f Td x y
  else if y < d64 w2p64 then (lPair f T Td x y).1 + (lPair f T Td x y).2 else lHuge f T Td x y

/-- `lTiny`, on `[y, x]`. -/
def lTinyIR (f : Bool) (Td : List (BitVec 64)) : Exp [.f64, .f64] .f64 :=
  .unpack (names := ["s", "e"]) (tPairIR f) <|
  .let_ "s1" (.mul64 (v# 1) (.f64 w488)) <|
  .let_ "R" (.ite (.lt64 (v# 3) (.f64 wM200T)) (v# 0) (v# 2)) <|
  -- [R, s1, e, s, y, x]
  .unpack (names := ["Lh", "L0"]) (lnCall f Td (v# 0)) <|
  .let_ "Ll" (.add64 (v# 0) (.div64 (v# 4) (v# 5))) <|
  .let_ "K" (.ite (.lt64 (v# 7) (.f64 wM200T)) (.f64 wK122) (.f64 0)) <|
  .unpack (names := ["h", "l"]) (addDV (.succ (.succ (.succ .zero))) (.succ .zero) .zero) <| .add64 (v# 1) (v# 0)

/-- `lHuge`, on `[y, x]`. -/
def lHugeIR (f : Bool) (T Td : List (BitVec 64)) : Exp [.f64, .f64] .f64 :=
  .note (.rem "b >= 2^64: Stirling's corrections and the logarithms are below the budget; the rest at the scale 2^e of b.") <|
  .let_ "E" (.isub (.bits64 (v# 0)) (.and (.bits64 (v# 0)) (.word 0x000fffffffffffff#64))) <|
  .let_ "D" (.ofBits64 (.isub (.word 0x8020000000000000#64) (v# 0))) <|
  .let_ "a1" (.mul64 (v# 3) (v# 0)) <| .let_ "b1" (.mul64 (v# 3) (v# 1)) <|
  .unpack (names := ["Vh", "Vl"]) (farVC f T Td true (.succ .zero) .zero) <|
  sbackIR (.add64 (v# 1) (v# 0)) (.ofBits64 (.isub (v# 5) (.word 0x0040000000000000#64)))

/-- `lbetaF`, on `[y, x, …]`. -/
def lbetaIR (f : Bool) (T Td : List (BitVec 64)) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .ite (.expect (.lt64 (v# 0) (.f64 wM70L)) false)
    (.call (ps := [.f64, .f64]) (params := ["a", "b"]) (nmB f "lbeta_tiny") .cold (lTinyIR f Td) (.tcons (v# 1) (.tcons (v# 0) .tnil)))
    (.ite (.expect (.lt64 (v# 0) (.f64 w2p64)) true)
      (.unpack (names := ["h", "l"]) (lPairC f T Td (.succ .zero) .zero) <| .add64 (v# 1) (v# 0))
      (.call (ps := [.f64, .f64]) (params := ["a", "b"]) (nmB f "lbeta_huge") .cold (lHugeIR f T Td) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

/-- **The program.** -/
def lbetaFn (f : Bool) (T Td : List (BitVec 64)) (name : String) : Fn2D :=
  ⟨name, shellIR "lbeta_ends" (lbetaIR f T Td) 0xfff0000000000000#64⟩

/-! ## Its value -/

attribute [local irreducible] tPair tPairIR lPair lPairC lnCall lnF addDV farVC farV

theorem lTinyIR_eval (f : Bool) (Td : List (BitVec 64)) (x y : Binary64) :
    (lTinyIR f Td).evalP rwPool (.cons y (.cons x .nil)) = lTiny f Td x y := by
  unfold lTinyIR lTiny addLo
  refine (unpack2 (tPairIR_eval f x y)).trans ?_
  generalize tPair f x y = p
  refine (let1 (x := p.1 * d64 w488) (by simp only [Exp.evalP, d64, Env.get])).trans ?_
  refine (let1 (x := if y < d64 wM200T then p.1 * d64 w488 else p.1)
    (by simp only [Exp.evalP, d64, List.reverseAux, Env.get, decide_eq_true_eq])).trans ?_
  have h : ∀ R (ρ : Env [.f64, .f64, .f64, .f64, .f64, .f64]), ρ.get .zero = R →
      (lnCall f Td (v# 0)).evalP rwPool ρ = ((lnF f Td R).1, (lnF f Td R).2, ()) := fun R ρ e => by
    rw [lnCall_eval]; simp only [Exp.evalP, e]
  dsimp only
  generalize (if y < d64 wM200T then p.1 * d64 w488 else p.1) = R
  refine (unpack2 (h R _ rfl)).trans ?_
  generalize lnF f Td R = L
  refine (let1 (x := L.2 + p.2 / p.1) (by simp only [Exp.evalP, List.reverseAux, Env.get])).trans ?_
  generalize L.2 + p.2 / p.1 = l
  refine (let1 (x := if y < d64 wM200T then d64 wK122 else d64 0) (by simp only [Exp.evalP, d64, List.reverseAux, Env.get, decide_eq_true_eq])).trans ?_
  generalize (if y < d64 wM200T then d64 wK122 else d64 0) = K
  refine (unpack2 (addDV_eval _ _ _ _)).trans ?_
  simp only [Exp.evalP, List.reverseAux, Env.get]

theorem lHugeIR_eval (f : Bool) (T Td : List (BitVec 64)) (x y : Binary64) :
    (lHugeIR f T Td).evalP rwPool (.cons y (.cons x .nil)) = lHuge f T Td x y := by
  unfold lHugeIR lHuge hD hU
  refine (let1 (x := hE y) rfl).trans ?_
  generalize hE y = E
  refine (let1 (x := ExecFloat.Binary.ofNatBits (0x8020000000000000#64 - E).toNat) rfl).trans ?_
  generalize (ExecFloat.Binary.ofNatBits (0x8020000000000000#64 - E).toNat : Binary64) = D
  refine (let1 (x := x * D) rfl).trans ((let1 (x := y * D) rfl).trans ((unpack2 (farVC_eval f T Td true _ _ _)).trans ?_))
  refine (sbackIR_eval _ _ _ _).trans ?_
  rfl

attribute [local irreducible] lTinyIR lTiny lHugeIR lHuge

theorem lbetaIR_eval (f : Bool) (T Td : List (BitVec 64)) (x y : Binary64) (ρ : Env Γ) :
    (lbetaIR f T Td).evalP rwPool (.cons y (.cons x ρ)) = lbetaF f T Td x y := by
  unfold lbetaIR lbetaF
  exact ite_eval rfl (lTinyIR_eval f Td x y) (ite_eval rfl ((unpack2 (lPairC_eval f T Td _ _ _)).trans rfl) (lHugeIR_eval f T Td x y))

theorem lbetaFn_run (f : Bool) (T Td : List (BitVec 64)) (name : String) (a b : Binary64) :
    (lbetaFn f T Td name).run a b = shellF (lbetaF f T Td) 0xfff0000000000000#64 a b :=
  shellIR_eval (fun x y ρ => lbetaIR_eval f T Td x y ρ) a b

end Mathri.Special.Lbeta.F64
