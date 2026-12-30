/-
The program of `sideF` (`sideC`): the sides of the binary64 `betainc_reg` and its last step. The start of the recurrence and the kernel of two parameters
at least 8 are parameters, `StE` and `K2E`.
-/
module

public import Mathri.Special.BetaincReg.F64.Side
public import Mathri.Special.BetaincReg.F64.Ker1IR
import Mathri.Special.BetaincReg.F64.IREv
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-- A `K2F` in the program: of `a`, `b`, `x` and the pair `1 - x`. -/
abbrev K2E := ∀ {Γ : List Ty}, (a b x yh yl : Exp Γ .f64) → Exp Γ (.tup [.f64, .f64, .u64, .bool])

def K2Ev (J : K2E) (K2 : K2F) : Prop := ∀ {Γ : List Ty} (a b x yh yl : Exp Γ .f64) (ρ : Env Γ),
  (J a b x yh yl).evalP rwPool ρ = tK (K2 (a.evalP rwPool ρ) (b.evalP rwPool ρ) (x.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ))

/-- `sideF`, on `[x, b, a]`. -/
def sideB (b : Bool) (I : StE) (J : K2E) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "I_x(a, b) for finite a, b > 0 and 0 < x < 1.") <|
  .note (.rem "") <|
  .note (.rem "Below 2^-740 a parameter is scaled by 2^300, the other one too if it is below 2^-370. For both, I is the same;") <|
  .note (.rem "for b alone it is 2^300 times as large; for a alone it is 1. All of this to 2^-58.") <|
  .let_ "tinyb" (.lt64 (v# 1) (.f64 0x11b0000000000000)) <|
  .let_ "tinya" (.lt64 (v# 3) (.f64 0x11b0000000000000)) <|
  .let_ "lowa" (.lt64 (v# 4) (.f64 0x28d0000000000000)) <|
  .let_ "lowb" (.lt64 (v# 4) (.f64 0x28d0000000000000)) <|
  .let_ "as" (.mul64 (v# 6) (.ite (.ite (v# 3) (v# 1) (v# 2)) (.f64 0x52b0000000000000) (.f64 0x3ff0000000000000))) <|
  .let_ "bs" (.mul64 (v# 6) (.ite (.ite (v# 4) (.bconst true) (.ite (v# 3) (v# 1) (.bconst false))) (.f64 0x52b0000000000000) (.f64 0x3ff0000000000000))) <|
  .let_ "post" (.ite (.ite (v# 5) (.ite (v# 3) (.bconst false) (.bconst true)) (.bconst false)) (.f64 0x2d30000000000000) (.f64 0x3ff0000000000000)) <|
  .unpack (ts := [.f64, .f64]) (names := ["yh", "yl"]) (t2sC (.f64 0x3ff0000000000000) (.neg64 (v# 7))) <|
  .let_ "a8" (.lt64 (v# 4) (.f64 0x4020000000000000)) <|
  .let_ "b8" (.lt64 (v# 4) (.f64 0x4020000000000000)) <|
  .note (.rem "(vh + vl)*2^(k - 2048) is I, or 1 - I if comp is 1. With one parameter below 8 that one is the kernel's B: a and b, x and") <|
  .note (.rem "y are exchanged if it is a.") <|
  .unpack (ts := [.f64, .f64, .u64, .bool]) (names := ["vh", "vl", "k", "comp"])
    (.ite (.ite (v# 1) (.bconst true) (v# 0))
      (.let_ "swap" (.ite (v# 1) (.ite (v# 0) (.bconst false) (.bconst true)) (.bconst false)) <|
       .let_ "A" (.ite (v# 0) (v# 6) (v# 7)) <|
       .let_ "B" (.ite (v# 1) (v# 8) (v# 7)) <|
       .let_ "uh" (.ite (v# 2) (v# 14) (v# 6)) <|
       .let_ "ul" (.ite (v# 3) (.f64 0) (v# 6)) <|
       .let_ "wh" (.ite (v# 4) (v# 8) (v# 16)) <|
       .let_ "wl" (.ite (v# 5) (v# 8) (.f64 0)) <|
       .unpack (ts := [.f64, .f64, .u64, .bool]) (names := ["h", "l", "e", "lower"])
         (ker1C b I (.ite (v# 8) (v# 7) (.bconst false)) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
       .tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons
         (.ite (v# 11) (.ite (v# 12) (.bconst false) (v# 0)) (.ite (v# 0) (.bconst false) (.bconst true))) .tnil))))
      (J (v# 6) (v# 5) (v# 11) (v# 3) (v# 2))) <|
  .let_ "v" (.ite (v# 0)
    (.unpack (ts := [.f64, .f64]) (names := ["oh", "ol"]) (t2sC (.f64 0x3ff0000000000000) (.neg64 (scDIR (v# 1) (v# 3)))) <|
     .add64 (v# 1) (.sub64 (v# 0) (scDIR (v# 3) (v# 4))))
    (scDIR (v# 1) (.add64 (v# 3) (v# 2)))) <|
  .mul64 (v# 0) (v# 9)

@[inherit_doc sideB]
def sideC {Γ : List Ty} (b : Bool) (I : StE) (J : K2E) (a B x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["a", "b", "x"]) (nm b "betainc_core") .dontCare (sideB b I J) (.tcons a (.tcons B (.tcons x .tnil)))

private theorem ev_un4b {Γ : List Ty} {t : Ty} (ρ : Env Γ) (a : Exp Γ (.tup [.f64, .f64, .u64, .bool])) (B : Exp (.bool :: .u64 :: .f64 :: .f64 :: Γ) t)
    (nm : List String) :
    (Exp.unpack (ts := [.f64, .f64, .u64, .bool]) a B nm).evalP rwPool ρ =
      B.evalP rwPool (.cons (a.evalP rwPool ρ).2.2.2.1 (.cons (a.evalP rwPool ρ).2.2.1 (.cons (a.evalP rwPool ρ).2.1 (.cons (a.evalP rwPool ρ).1 ρ)))) := id rfl

private theorem b_not (d : Bool) : (if d = true then false else true) = !d := by cases d <;> rfl
private theorem b_and (d e : Bool) : (if d = true then e else false) = (d && e) := by cases d <;> rfl
private theorem b_or (d e : Bool) : (if d = true then true else e) = (d || e) := by cases d <;> rfl
private theorem b_nand (d e : Bool) : (if d = true then false else e) = (!d && e) := by cases d <;> rfl
private theorem ite_tK (d : Bool) (u v : KR) : (if d = true then tK u else tK v) = tK (if d then u else v) := by cases d <;> rfl

private theorem tK_1 (r : KR) : (tK r).1 = r.1 := rfl
private theorem tK_2 (r : KR) : (tK r).2.1 = r.2.1 := rfl
private theorem tK_3 (r : KR) : (tK r).2.2.1 = r.2.2.1 := rfl
private theorem tK_4 (r : KR) : (tK r).2.2.2.1 = r.2.2.2 := rfl

theorem sideB_eval (b : Bool) {I : StE} {St : StF} (hI : StEv I St) {J : K2E} {K2 : K2F} (hJ : K2Ev J K2) (a B x : Binary64) :
    (sideB b I J).evalP rwPool (.cons x (.cons B (.cons a .nil))) = sideF (fun bo a B y x => ker1 b bo St a B y x) K2 a B x := by
  have f1 : ∀ z, decide (z < d64 0x11b0000000000000) = tn740 z := fun _ => rfl
  have f2 : ∀ z, decide (z < d64 0x28d0000000000000) = tn370 z := fun _ => rfl
  have f3 : ∀ (t : Bool) (z : Binary64), z * (if t = true then d64 0x52b0000000000000 else d64 0x3ff0000000000000) = up300 t z := fun _ _ => rfl
  have f4 : ∀ (t : Bool) (z : Binary64) (y : Pair), ((if t = true then z else y.1), (if t = true then d64 0 else y.2)) = if t = true then (z, d64 0) else y :=
    fun t _ _ => by cases t <;> rfl
  have f5 : ∀ (t : Bool) (z : Binary64) (y : Pair), ((if t = true then y.1 else z), (if t = true then y.2 else d64 0)) = if t = true then y else (z, d64 0) :=
    fun t _ _ => by cases t <;> rfl
  have f6 : ∀ (p q : Binary64) (r : BitVec 64) (s : Bool), ((p, q, r, s, ()) : (Ty.tup [.f64, .f64, .u64, .bool]).denote) = tK (p, q, r, s) := fun _ _ _ _ => rfl
  have hJ : ∀ {Γ : List Ty} (a b x yh yl : Exp Γ .f64) (ρ : Env Γ),
      (J a b x yh yl).evalP rwPool ρ = tK (K2 (a.evalP rwPool ρ) (b.evalP rwPool ρ) (x.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ)) := hJ
  unfold sideB sideF sideK scA scB scQ lastF
  ir_ev [ev_un4b, t2sC_eval, ker1C_eval b hI, hJ, scDIR_eval, b_not, b_and, b_or, b_nand, Bool.and_true, f1, f2, f3, f4, f5, f6, ite_tK, tK_1, tK_2, tK_3, tK_4]
  generalize up300 (if tn740 B = true then tn370 a else tn740 a) a = A
  generalize up300 (tn740 B || tn740 a && tn370 B) B = B'
  generalize (if (decide (A < d64 4620693217682128896) && !decide (B' < d64 4620693217682128896)) = true then (x, d64 0) else t2s (d64 4607182418800017408) (-x)) = Y1
  generalize (if (decide (A < d64 4620693217682128896) && !decide (B' < d64 4620693217682128896)) = true then t2s (d64 4607182418800017408) (-x) else (x, d64 0)) = Y2
  generalize ker1 b _ St _ _ Y1 Y2 = K
  rw [ite_tK]

theorem sideC_eval {Γ : List Ty} (b : Bool) {I : StE} {St : StF} (hI : StEv I St) {J : K2E} {K2 : K2F} (hJ : K2Ev J K2) (a B x : Exp Γ .f64) (ρ : Env Γ) :
    (sideC b I J a B x).evalP rwPool ρ = sideF (fun bo a B y x => ker1 b bo St a B y x) K2 (a.evalP rwPool ρ) (B.evalP rwPool ρ) (x.evalP rwPool ρ) :=
  (call_ev _ _ _ _ _ ρ).trans (sideB_eval b hI hJ _ _ _)

end Mathri.Special.BetaincReg.F64
