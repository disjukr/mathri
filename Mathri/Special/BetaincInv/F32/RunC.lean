/-
The program for arguments in the domain (`coreB` of `Prog.lean`) computes `coreF`: the start, whose values no proof looks into, and `ubF` or
`zbF` (`HotF.lean`) from there.
-/
module

public import Mathri.Special.BetaincInv.F32.RunZ

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

/-- The values of the start: `(a+b) x - a`; `k` for a first parameter of 2 and more; `x` and `1 - x`. -/
def dsM (n : Nms) (A B P Q R : Binary64) : Binary64 := (dsB n).evalP pool (.cons R (.cons Q (.cons P (.cons B (.cons A .nil)))))
def k1M (n : Nms) (A B V : Binary64) : Binary64 := (k1B n).evalP pool (.cons V (.cons B (.cons A .nil)))
def xsM (n : Nms) (A B Q R K : Binary64) (up : Bool) : Binary64 × Binary64 × Unit :=
  (xsB n).evalP pool (.cons up (.cons K (.cons R (.cons Q (.cons B (.cons A .nil))))))

private theorem c5_eval (nm : String) (h : Inline) (ps : List String) {t : Ty} (e : Exp [.f64, .f64, .f64, .f64, .f64] t) {Γ : List Ty}
    (A B C D E : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ps) nm h e (.tcons A (.tcons B (.tcons C (.tcons D (.tcons E .tnil)))))).evalP pool ρ =
      e.evalP pool (.cons (E.evalP pool ρ) (.cons (D.evalP pool ρ) (.cons (C.evalP pool ρ) (.cons (B.evalP pool ρ) (.cons (A.evalP pool ρ) .nil))))) := rfl
private theorem c3_eval (nm : String) (h : Inline) (ps : List String) {t : Ty} (e : Exp [.f64, .f64, .f64] t) {Γ : List Ty}
    (A B C : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .f64, .f64]) (params := ps) nm h e (.tcons A (.tcons B (.tcons C .tnil)))).evalP pool ρ =
      e.evalP pool (.cons (C.evalP pool ρ) (.cons (B.evalP pool ρ) (.cons (A.evalP pool ρ) .nil))) := rfl
private theorem c6_eval (nm : String) (h : Inline) (ps : List String) {t : Ty} (e : Exp [.bool, .f64, .f64, .f64, .f64, .f64] t) {Γ : List Ty}
    (A B C D E : Exp Γ .f64) (F : Exp Γ .bool) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .f64, .f64, .f64, .f64, .bool]) (params := ps) nm h e
      (.tcons A (.tcons B (.tcons C (.tcons D (.tcons E (.tcons F .tnil))))))).evalP pool ρ =
      e.evalP pool (.cons (F.evalP pool ρ) (.cons (E.evalP pool ρ) (.cons (D.evalP pool ρ) (.cons (C.evalP pool ρ) (.cons (B.evalP pool ρ)
        (.cons (A.evalP pool ρ) .nil)))))) := rfl

theorem ds_eval (n : Nms) {Γ : List Ty} (A B P Q R : Exp Γ .f64) (ρ : Env Γ) :
    (dsC n A B P Q R).evalP pool ρ = dsM n (A.evalP pool ρ) (B.evalP pool ρ) (P.evalP pool ρ) (Q.evalP pool ρ) (R.evalP pool ρ) := by
  rw [dsC, c5_eval, dsM]
theorem k1_eval (n : Nms) {Γ : List Ty} (A B V : Exp Γ .f64) (ρ : Env Γ) :
    (k1C n A B V).evalP pool ρ = k1M n (A.evalP pool ρ) (B.evalP pool ρ) (V.evalP pool ρ) := by
  rw [k1C, c3_eval, k1M]
theorem xs_eval (n : Nms) {Γ : List Ty} (A B Q R K : Exp Γ .f64) (up : Exp Γ .bool) (ρ : Env Γ) :
    (xsC n A B Q R K up).evalP pool ρ =
      xsM n (A.evalP pool ρ) (B.evalP pool ρ) (Q.evalP pool ρ) (R.evalP pool ρ) (K.evalP pool ρ) (up.evalP pool ρ) := by
  rw [xsC, c6_eval, xsM]

/-- `finF` on the nine values. -/
def finT (T : Nine) (R : Binary64) (C : Binary32) : Binary32 :=
  finF T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2.1 T.2.2.2.2.2.2.1 R T.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2.1 C

theorem zbF_eq (f : Bool) (A B P Q R X Y K0 : Binary64) (uk sw : Bool) (C : Binary32) :
    zbF f A B P Q R X Y K0 uk sw C = finT (zbN f A B P Q R X Y K0 uk sw) R C := by unfold zbF finT zbN; rfl

/-- The program from the start on, on its values. -/
def restF (f un : Bool) (X Y D S K0 : Binary64) (uk : Bool) (A B P Q R : Binary64) (sw : Bool) (C : Binary32) : Binary32 :=
  if un then finT (xor (ge0 D) sw, false, false, true, if ge0 D then Y else X, if ge0 D then X else Y, if ge0 D then -D else D,
    uuF f A B D S (if ge0 D then Q else P), ungF f A B D S, ()) R C
  else zbF f A B P Q R X Y K0 uk sw C

theorem ite_eval {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (x y : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c x y).evalP pool ρ = if c.evalP pool ρ then x.evalP pool ρ else y.evalP pool ρ := rfl

/-- The nine values bound. -/
def push9 {Γ : List Ty} (T : Nine) (ρ : Env Γ) : Env (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .bool :: .bool :: .bool :: .bool :: Γ) :=
  .cons T.2.2.2.2.2.2.2.2.1 (.cons T.2.2.2.2.2.2.2.1 (.cons T.2.2.2.2.2.2.1 (.cons T.2.2.2.2.2.1 (.cons T.2.2.2.2.1 (.cons T.2.2.2.1
    (.cons T.2.2.1 (.cons T.2.1 (.cons T.1 ρ))))))))

theorem unpack9_eval {Γ : List Ty} {t : Ty} (ns : List String)
    (e : Exp Γ (.tup [.bool, .bool, .bool, .bool, .f64, .f64, .f64, .f64, .f64]))
    (b : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .bool :: .bool :: .bool :: .bool :: Γ) t) (ρ : Env Γ) :
    (Exp.unpack (ts := [.bool, .bool, .bool, .bool, .f64, .f64, .f64, .f64, .f64]) e b ns).evalP pool ρ =
      b.evalP pool (push9 (e.evalP pool ρ) ρ) := rfl

theorem finT_eval (n : Nms) (f : Bool) (T : Nine) (uk : Bool) (k0 s dd y x : Binary64) (un : Bool) (r q p b a : Binary64) (sw : Bool)
    (q0 p0 b0 a0 : Binary64) : (fin n f).evalP pool (push9 T (.cons uk (.cons k0 (.cons s (.cons dd (.cons y (.cons x (.cons un (.cons r
      (.cons q (.cons p (.cons b (.cons a (.cons sw (.cons q0 (.cons p0 (.cons b0 (.cons a0 .nil)))))))))))))))))) =
        finT T r (coldF f a0 b0 p0 q0) := by
  unfold push9 finT
  rw [fin_eval]

theorem rest_eval (n : Nms) (f uk un : Bool) (k0 s dd y x r q p b a : Binary64) (sw : Bool) (q0 p0 b0 a0 : Binary64) :
    (restB n f).evalP pool (.cons uk (.cons k0 (.cons s (.cons dd (.cons y (.cons x (.cons un (.cons r (.cons q (.cons p
      (.cons b (.cons a (.cons sw (.cons q0 (.cons p0 (.cons b0 (.cons a0 .nil))))))))))))))))) =
      restF f un x y dd s k0 uk a b p q r sw (coldF f a0 b0 p0 q0) := by
  rw [restB, unpack9_eval, ite_eval, ub_eval, zb_eval, restF]
  simp only [Exp.evalP, Env.get]
  refine (finT_eval n f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  cases un
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, zbF_eq]
  · rw [ite_eq_left rfl, ite_eq_left rfl]

/-- `a ≥ 2`, `b ≥ 8`, and the upper tail or for `a ≥ 8` the smaller one: the start from the mean. -/
def regU (A B P Q : Binary64) : Bool :=
  andb (if A < cN 2 then false else true) (andb (if B < cN 8 then false else true) (orb (if A < cN 8 then false else true) (decide (Q < P))))

/-- `2^-60`. -/
def wDs : Nat := 0x3c30000000000000

/-- The seven values of the start. -/
abbrev Seven := Bool × Binary64 × Binary64 × Binary64 × Binary64 × Binary64 × Bool × Unit

def d1M (n : Nms) (A B P Q R : Binary64) : Binary64 := if ab (dsM n A B P Q R) < c64 wDs then cN 0 else dsM n A B P Q R
def stUF (n : Nms) (A B P Q R : Binary64) : Seven :=
  let D := if P < Q then -d1M n A B P Q R else d1M n A B P Q R
  (uokF A B D R, uxF A D R, uxF B (-D) R, D, usF A B D R, cN 0, false, ())

/-- The side of `K`: the variable of `b`. -/
def ukM (A B P Q : Binary64) : Bool :=
  orb (andb (decide (A < cN 2)) (andb (decide (B < cN 2)) (decide (Q * B * (cN 1 + B * (c64 0x3fc3333333333333 + c64 0x3fd3333333333333 * B)) <
      P * A * (cN 1 + A * (c64 0x3fc3333333333333 + c64 0x3fd3333333333333 * A))))))
    (andb (if A < cN 2 then false else true) (decide (Q < c64 0x3fdae147ae147ae1)))
def stLF (n : Nms) (A B P Q R : Binary64) : Seven :=
  let uk := ukM A B P Q
  let A1 := if uk then B else A
  let B1 := if uk then A else B
  let V := if uk then Q else P
  let W := if uk then P else Q
  let K0 := if A1 < cN 2 then kF A1 B1 V W else k1M n A1 B1 V
  let X := xsM n A B Q R K0 uk
  (false, X.1, X.2.1, cN 0, cN 0, K0, uk, ())

private theorem uok_eval (A B D R : Binary64) :
    andb (if A < cN 8 then false else true) (andb (decide (c64 w3 * ab D < usF A B D R)) (decide (ab D < B))) = uokF A B D R := by
  unfold uokF
  by_cases h : A < cN 8
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

section
variable (n : Nms) (r q p b a : Binary64) (sw : Bool) (q0 p0 b0 a0 : Binary64)

theorem stU_eval : (stU n).evalP pool (.cons r (.cons q (.cons p (.cons b (.cons a (.cons sw (.cons q0 (.cons p0 (.cons b0 (.cons a0 .nil)))))))))) =
    stUF n a b p q r := by
  rw [stU]
  refine note_step ?_
  refine let_step fun _ h => ?_
  rw [ds_eval] at h
  simp only [Exp.evalP, Env.get] at h
  iterate 7 bind_let
  simp only [Exp.evalP, bwI_bw, bw_and, bw_not, bw_eq, Env.get]
  rw [stUF, ← uok_eval]
  subst_vars
  rfl

theorem stL_eval : (stL n).evalP pool (.cons r (.cons q (.cons p (.cons b (.cons a (.cons sw (.cons q0 (.cons p0 (.cons b0 (.cons a0 .nil)))))))))) =
    stLF n a b p q r := by
  rw [stL]
  refine note_step ?_
  iterate 5 bind_let
  refine let_step fun _ h => ?_
  simp only [Exp.evalP, k_eval, k1_eval, Env.get] at h
  refine unpack2_step fun _ _ h1 h2 => ?_
  dsimp only [List.reverseAux]
  rw [xs_eval] at h1 h2
  simp only [Exp.evalP, Env.get] at h1 h2
  simp only [Exp.evalP, Env.get]
  subst_vars
  rfl

theorem unpack7_eval {Γ : List Ty} {t : Ty} (ns : List String) (e : Exp Γ (.tup [.bool, .f64, .f64, .f64, .f64, .f64, .bool]))
    (b : Exp (.bool :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .bool :: Γ) t) (ρ : Env Γ) :
    (Exp.unpack (ts := [.bool, .f64, .f64, .f64, .f64, .f64, .bool]) e b ns).evalP pool ρ =
      b.evalP pool (.cons (e.evalP pool ρ).2.2.2.2.2.2.1 (.cons (e.evalP pool ρ).2.2.2.2.2.1 (.cons (e.evalP pool ρ).2.2.2.2.1
        (.cons (e.evalP pool ρ).2.2.2.1 (.cons (e.evalP pool ρ).2.2.1 (.cons (e.evalP pool ρ).2.1 (.cons (e.evalP pool ρ).1 ρ))))))) := rfl

/-- `restF` on the values of a start. -/
def ressF (f : Bool) (T : Seven) (A B P Q R : Binary64) (sw : Bool) (C : Binary32) : Binary32 :=
  restF f T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2.1 T.2.2.2.2.2.2.1 A B P Q R sw C

/-- **The program**, `a ≤ b` after the exchange `sw`. -/
def coreF (n : Nms) (f : Bool) (A0 B0 P0 Q0 : Binary64) : Binary32 :=
  let sw := decide (B0 < A0)
  let A := if sw then B0 else A0
  let B := if sw then A0 else B0
  let P := if sw then Q0 else P0
  let Q := if sw then P0 else Q0
  let R := A + B
  ressF f (if regU A B P Q then stUF n A B P Q R else stLF n A B P Q R) A B P Q R sw (coldF f A0 B0 P0 Q0)

theorem coreB_eval (f : Bool) : (coreB n f).evalP pool (.cons q0 (.cons p0 (.cons b0 (.cons a0 .nil)))) = coreF n f a0 b0 p0 q0 := by
  rw [coreB]
  refine note_step ?_
  iterate 6 bind_let
  rw [unpack7_eval, rest_eval, ite_eval, stU_eval, stL_eval]
  simp only [Exp.evalP, bwI_bw, bw_and, bw_or, bw_not, bw_eq, Env.get]
  subst_vars
  rfl

end

theorem core_eval (n : Nms) (f : Bool) {Γ : List Ty} (A B P Q : Exp Γ .f64) (ρ : Env Γ) :
    (coreC n f A B P Q).evalP pool ρ = coreF n f (A.evalP pool ρ) (B.evalP pool ρ) (P.evalP pool ρ) (Q.evalP pool ρ) := by
  rw [coreC, call4_eval, coreB_eval]

end Mathri.Special.BetaincInv.F32
