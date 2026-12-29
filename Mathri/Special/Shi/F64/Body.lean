/-
What the binary64 `shi` and `chi` share (docs/shi.md): `F(a)` for `1/4 ≤ a < 718`, `F` one of the two, with FMA (`b`) or without:

    1/4 ≤ a < 19.875   the row of a: F(c + z), z = a - c exact (`hypDir`), 16 to a binade below 8, then centers k/4
    19.875 ≤ a < 22    the same, from the second table (`hypMid`)
    22 ≤ a < 718       Ei(a)/2 = (h(1/a)/2)/a·e^a (`hypFar`), as in `Mathri.Special.Expint.F64.Fn`

The helpers of the two functions, which have two tables of their own each (`Split`), are named by the prefix `pre`.
-/
module

public import Mathri.Special.Expint.F64.Fn
public import Mathri.Special.Expint.F64.Table

@[expose] public section

namespace Mathri.Special.Shi.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64 FloatLib.Floats

/-- The words of `19.875`, `22` and `718`, and `1.5·2^50`, which rounds `a` to the centers `k/4`. -/
def w19 : BitVec 64 := 0x4033e00000000000#64
def w22 : BitVec 64 := 0x4036000000000000#64
def wOv2 : BitVec 64 := 0x4086700000000000#64
def wM2 : ℕ := 0x4318000000000000

/-- `2^14`, with `2^31` in the exponent and `2^16` in the factor. -/
def wCh : ℕ := 0x40d0000000000000

/-! ## The models -/

/-- The row of `a < 22`, `u` its word. -/
def hypIdx (u : BitVec 64) (a : Binary64) : BitVec 32 :=
  if u.toNat < w8.toNat then topIdx 0x3fd0#32 u else rowIdx wM2 48#32 a

/-- `F(a)`, `1/4 ≤ a < 19.875`. -/
def hypDir (b : Bool) (T : List (BitVec 64)) (u : BitVec 64) (a : Binary64) : Binary64 := dirF b T (hypIdx u a) a

/-- `F(a)`, `19.875 ≤ a < 22`: the first center `20`, the row 0. -/
def hypMid (b : Bool) (T : List (BitVec 64)) (a : Binary64) : Binary64 := dirF b T (rowIdx wM2 4294967216#32 a) a

/-- `Ei(a)/2`, `22 ≤ a < 718`. -/
def hypFar (b : Bool) (T : List (BitVec 64)) (K : Ker64) (a : Binary64) : Binary64 :=
  let P := farP b T wM7 9#32 (d64 wKp) (d64 wKp) a
  expTimesL b K (d64 wCh) P.1 P.2 (a - d64 wLh) (d64 wLl)

/-- A table of 144 rows in two: the rows below 19.875, and the rest. -/
def Split (T lo hi : List (BitVec 64)) : Prop := (∀ j < 128, RowSame lo T j j) ∧ ∀ j < 16, RowSame hi T j (128 + j)

/-- The rows for large `a` are those of `expint`. -/
def FarSame (T : List (BitVec 64)) : Prop := ∀ k < 7, RowSame T Expint.F64.Table.T (9 + k) (161 + k)

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The kernel on a row, called. -/
def rowCall (pre : String) (b : Bool) (T : List (BitVec 64)) (a : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .u32]) (params := ["a", "r"]) (nm b (pre ++ "_row")) .hot (rowBody b T) (.tcons a (.tcons r .tnil))

theorem rowCall_eval (pre : String) (b : Bool) (T : List (BitVec 64)) (a : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (rowCall pre b T a r).evalP rwPool ρ =
      ((dirP b T (r.evalP rwPool ρ) (a.evalP rwPool ρ)).1, (dirP b T (r.evalP rwPool ρ) (a.evalP rwPool ρ)).2, ()) := by
  show (rowBody b T).evalP rwPool (.cons (r.evalP rwPool ρ) (.cons (a.evalP rwPool ρ) .nil)) = _
  exact rowBody_eval b T _ _

theorem rowUnpack_eval (pre : String) (b : Bool) (T : List (BitVec 64)) (a : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) {t : Ty}
    (B : Exp (.f64 :: .f64 :: Γ) t) (names : List String) :
    (Exp.unpack (ts := [.f64, .f64]) (rowCall pre b T a r) B names).evalP rwPool ρ =
      B.evalP rwPool (.cons (dirP b T (r.evalP rwPool ρ) (a.evalP rwPool ρ)).2
        (.cons (dirP b T (r.evalP rwPool ρ) (a.evalP rwPool ρ)).1 ρ)) := by
  show B.evalP rwPool (Env.pushT ((rowCall pre b T a r).evalP rwPool ρ) ρ) = _
  rw [rowCall_eval]; rfl

end

/-- `hypDir`, on `[a, u, …]`. -/
def hypDirIR (pre : String) (b : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .let_ "i" (.shl (.isub (.trunc (.shr (v# 1) 48)) (.word 0x3fd0#32)) 4) <|
  .let_ "k" (rowIdxIR (.f64 wM2) (.word 48#32) (v# 1)) <|
  .let_ "r" (.ite (.ult (v# 3) (.word w8)) (v# 1) (v# 0)) <|
  .unpack (names := ["s", "l"]) (rowCall pre b T (v# 3) (v# 0)) <|
  .add64 (v# 1) (v# 0)

/-- `hypMid`, on `[a, …]`. -/
def hypMidIR (pre : String) (b : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "r" (rowIdxIR (.f64 wM2) (.word 4294967216#32) (v# 0)) <|
  .unpack (names := ["s", "l"]) (rowCall (pre ++ "_hi") b T (v# 1) (v# 0)) <|
  .add64 (v# 1) (v# 0)

/-- The factor `2^16·φ(a)` of `farP`, on `[a, …]`. -/
def hypFacIR (pre : String) (b : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "u" (.div64 (.f64 wOne) (v# 0)) <|
  .let_ "r" (rowIdxIR (.f64 wM7) (.word 9#32) (v# 0)) <|
  .unpack (names := ["s", "l"]) (rowCall (pre ++ "_hi") b T (v# 1) (v# 0)) <|
  -- [l, s, r, u, a, …]
  .let_ "e" (if b then .fma64 (.neg64 (v# 4)) (v# 3) (.f64 wOne)
    else .let_ "au" (.mul64 (v# 4) (v# 3)) <| .sub64 (.sub64 (.f64 wOne) (v# 0)) (mulEIR b (v# 5) (v# 4) (v# 0))) <|
  .let_ "U" (.mul64 (v# 4) (.f64 wKp)) <|
  .let_ "p" (.mul64 (v# 0) (v# 3)) <|
  -- [p, U, e, l, s, r, u, a, …]
  .tcons (v# 0) (.tcons (.add64 (mulEIR b (v# 1) (v# 4) (v# 0))
    (.add64 (.mul64 (v# 1) (v# 3)) (.mul64 (.mul64 (v# 2) (.add64 (.sub64 (v# 4) (.f64 wOne)) (v# 3))) (.f64 wKp)))) .tnil)

/-- `hypFar`, on `[a, …]`. -/
def hypFarIR (pre : String) (b : Bool) (T : List (BitVec 64)) (KI : Ker64IR) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "c" (.f64 wCh) <|
  .unpack (names := ["p", "q"]) (.let_ "a1" (v# 1) (hypFacIR pre b T)) <|
  -- [q, p, c, a, …]
  .let_ "y" (.sub64 (v# 3) (.f64 wLh)) <|
  .let_ "d" (.f64 wLl) (expTimesLIR b KI)

theorem hypDirIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) {Γ : List Ty} (a : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (hypDirIR pre b T).evalP rwPool (.cons a (.cons (t := .u64) u ρ)) = hypDir b T u a := by
  unfold hypDirIR
  rw [let_eval, let_eval, let_eval]
  have e : ∀ (i k : BitVec 32), (Exp.ite (.ult (v# 3) (.word w8)) (v# 1) (v# 0) : Exp (.u32 :: .u32 :: .f64 :: .u64 :: Γ) .u32).evalP
      rwPool (.cons (t := .u32) k (.cons (t := .u32) i (.cons a (.cons (t := .u64) u ρ)))) =
      if u.toNat < w8.toNat then i else k := fun i k => ite_eval rfl rfl rfl
  refine (rowUnpack_eval pre b T (v# 3) (v# 0) _ (.add64 (v# 1) (v# 0)) _).trans ?_
  exact congrArg (fun r => (dirP b T r a).1 + (dirP b T r a).2) (e _ _)

theorem hypMidIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (hypMidIR pre b T).evalP rwPool (.cons a ρ) = hypMid b T a := by
  unfold hypMidIR
  rw [let_eval]
  exact (rowUnpack_eval (pre ++ "_hi") b T (v# 1) (v# 0) _ (.add64 (v# 1) (v# 0)) _).trans rfl

theorem hypFacIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (hypFacIR pre b T).evalP rwPool (.cons a ρ) =
      ((farP b T wM7 9#32 (d64 wKp) (d64 wKp) a).1, (farP b T wM7 9#32 (d64 wKp) (d64 wKp) a).2, ()) := by
  unfold hypFacIR
  rw [let_eval, let_eval, unpack_eval, rowCall_eval]
  cases b
  · simp only [Exp.evalP, mulEIR_eval, Env.pushT, List.reverseAux, Env.get, farP, resF, Bool.false_eq_true, ite_false, rowIdxIR, rowIdx, d64]
  · simp only [Exp.evalP, mulEIR_eval, Env.pushT, List.reverseAux, Env.get, farP, resF, ite_true, rowIdxIR, rowIdx, d64]

theorem hypFarIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K)
    {Γ : List Ty} (a : Binary64) (ρ : Env Γ) : (hypFarIR pre b T KI).evalP rwPool (.cons a ρ) = hypFar b T K a := by
  unfold hypFarIR hypFar
  have h := hypFacIR_eval pre b T a (Env.cons (t := .f64) (d64 wCh) (Env.cons (t := .f64) a ρ))
  show (expTimesLIR b KI).evalP rwPool (Env.cons (t := .f64) (d64 wLl) (Env.cons (t := .f64) (a - d64 wLh)
    (Env.pushT ((hypFacIR pre b T).evalP rwPool (Env.cons (t := .f64) a (Env.cons (t := .f64) (d64 wCh) (Env.cons (t := .f64) a ρ)))) (Env.cons (t := .f64) (d64 wCh) (Env.cons (t := .f64) a ρ))))) = _
  rw [h]
  exact expTimesLIR_eval b hK rwPool (d64 wCh) (farP b T wM7 9#32 (d64 wKp) (d64 wKp) a).1
    (farP b T wM7 9#32 (d64 wKp) (d64 wKp) a).2 (a - d64 wLh) (d64 wLl) (Env.cons (t := .f64) a ρ)

end Mathri.Special.Shi.F64
