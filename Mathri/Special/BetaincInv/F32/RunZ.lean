/-
The program from the start on (`restB` of `Prog.lean`) computes `ubF` or `zbF` (`HotF.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.RunM

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

/-- Two components bound, as variables. -/
theorem unpack2_step {Γ : List Ty} {t : Ty} {ns : List String} {e : Exp Γ (.tup [.f64, .f64])} {b : Exp (.f64 :: .f64 :: Γ) t} {ρ : Env Γ}
    {r : t.denote} (h : ∀ u g : Binary64, u = (e.evalP pool ρ).1 → g = (e.evalP pool ρ).2.1 → b.evalP pool (.cons g (.cons u ρ)) = r) :
    (Exp.unpack (ts := [.f64, .f64]) e b ns).evalP pool ρ = r := h _ _ rfl rfl

section
variable (n : Nms) (f uk un : Bool) (k0 s dd y x r q p b a : Binary64) (sw : Bool) (q0 p0 b0 a0 : Binary64)

/-- The nine values that `fin` works on. -/
abbrev Nine := Bool × Bool × Bool × Bool × Binary64 × Binary64 × Binary64 × Binary64 × Binary64 × Unit

theorem ub_eval : (ubT n f).evalP pool (.cons uk (.cons k0 (.cons s (.cons dd (.cons y (.cons x (.cons un (.cons r (.cons q (.cons p
      (.cons b (.cons a (.cons sw (.cons q0 (.cons p0 (.cons b0 (.cons a0 .nil))))))))))))))))) =
    ((xor (ge0 dd) sw, false, false, true, if ge0 dd then y else x, if ge0 dd then x else y, if ge0 dd then -dd else dd,
      uuF f a b dd s (if ge0 dd then q else p), ungF f a b dd s, ()) : Nine) := by
  rw [ubT]
  refine note_step ?_
  iterate 2 bind_let
  refine unpack2_step fun _ _ h1 h2 => ?_
  dsimp only [List.reverseAux]
  simp only [un_eval, Exp.evalP, Env.get] at h1 h2
  simp only [Exp.evalP, bwI_bw, bw_xor, bw_eq, Env.get]
  subst_vars
  rfl

/-- What `zbF` gives to `finF`. -/
def zbN (f : Bool) (A B P Q R X Y K0 : Binary64) (uk sw : Bool) : Nine :=
  let big := decide (c64 wHalf < X)
  let Z := zF X Y
  let Y1 := cN 1 - Z
  let A0 := if big then B else A
  let B0 := if big then A else B
  let D := lamF A0 B0 Z
  let up := sideIF A0 B0 Z Y1 R D
  let ok := andb (if c64 wHalf < Z then false else true) (orb (decide (A < cN 8)) (decide (s0F A0 B0 Z < c64 w3 * ab D)))
  let r := xor big up
  let A1 := if r then B else A
  let B1 := if r then A else B
  let V := if r then Q else P
  let W := if r then P else Q
  let z := if up then Y1 else Z
  let w := if up then Z else Y1
  let D1 := if up then -D else D
  let K := if xor r uk then kF A1 B1 V W else K0
  let U := atU f A1 B1 z w D1 R V K
  let tiny := andb ok (andb (if c64 w149 < Z then false else true) (decide ((if up then -U else U) < c64 wm20)))
  (xor r sw, up, tiny, ok, z, w, D1, U, atG f A1 B1 z w D1 R, ())

theorem zb_eval : (zbT n f).evalP pool (.cons uk (.cons k0 (.cons s (.cons dd (.cons y (.cons x (.cons un (.cons r (.cons q (.cons p
      (.cons b (.cons a (.cons sw (.cons q0 (.cons p0 (.cons b0 (.cons a0 .nil))))))))))))))))) = zbN f a b p q r x y k0 uk sw := by
  rw [zbT]
  refine note_step ?_
  iterate 19 bind_let
  refine unpack2_step fun _ _ h1 h2 => ?_
  dsimp only [List.reverseAux]
  rw [at_eval] at h1 h2
  simp only [Exp.evalP, k_eval, bwI_bw, bw_xor, bw_eq, Env.get] at h1 h2
  iterate 2 bind_let
  simp only [Exp.evalP, bwI_bw, bw_xor, bw_eq, Env.get]
  subst_vars
  rfl

end

end Mathri.Special.BetaincInv.F32
