/-
The binary32 `jv` and `yv` from their parts: `jyV` for `|v| ≤ 2^24` and finite `x > 0`, the special values `coldJ`, `coldY`, and the
programs `jvFn`, `yvFn`. Beyond `|v| = 2^24` the result is a NaN.
-/
module

public import Mathri.Special.BesselJV.F32.FnRest
import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)

set_option maxRecDepth 4000

/-! ## Finite arguments, `x > 0` -/

/-- `a` for `v < 0`, otherwise 0; `uv` is the word of `v`. -/
def ngF (uv : BitVec 32) (a : Binary64) : Binary64 := if uv.toNat < (0x80000000#32).toNat then f64w 0 else a

/-- `sin(πr)` and `cos(πr)` for `|r| ≤ 1/2`. -/
def s1F (fma : Bool) (r : Binary64) : Binary64 := r * poF fma 3 OscData.siW (r * r)
def c1F (fma : Bool) (r : Binary64) : Binary64 :=
  s1F fma (if r < f64w 0 then f64w 0x3fe0000000000000 + r else f64w 0x3fe0000000000000 - r)

/-- Whether `y` is not an integer. -/
def fcF (y : Binary64) : Bool := if bt (frF y) <<< 1 = 0#64 then false else true

/-- `J_a` and `Y_a` outside the oscillating region; the one that is not asked for (`y`: `Y`) only if `nb`, otherwise 0. -/
noncomputable def prV (fma y nb : Bool) (a x d m : Binary64) : Binary64 × Binary64 × Unit :=
  if a < f64w 0x4018000000000000 then (smJ fma a x, ndF y nb (smY fma a x), ())
  else if tsE d m then (ndF (!y) nb (epJ fma a x d m), ndF y nb (epY fma a x d m), ())
  else (ndF (!y) nb (trV fma false a d), ndF y nb (trV fma true a d), ())

/-- `cos(πb)·J - sin(πb)·Y`, or `cos(πb)·Y + sin(πb)·J` for `y`. -/
def rfF (fma y : Bool) (b J Y : Binary64) : Binary64 :=
  if y then maM .nearest fma (flF (mgF b) (c1F fma (frF b))) Y (flF (mgF b) (s1F fma (frF b)) * J)
  else maM .nearest fma (flF (mgF b) (c1F fma (frF b))) J (-(flF (mgF b) (s1F fma (frF b)) * Y))

/-- `J_v x`, or `Y_v x` for `y`; `a = |v|`. -/
noncomputable def jyV (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) (uv ux : BitVec 32) (v a x : Binary64) : Binary64 :=
  let d := s2F x a
  let m := a * a
  let b := ngF uv a
  if tsO d m then osV fma HI MID y b v a x d m ux
  else rfF fma y b (prV fma y (fcF b) a x d m).1 (prV fma y (fcF b) a x d m).2.1

/-- `s1F` and `c1F`, on `[r, …]`. -/
def s1IR (fma : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 := .mul64 (v# 0) (.let_ "r2" (.mul64 (v# 0) (v# 0)) (poIR fma 3 OscData.siW))
def c1IR (fma : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "rp" (.add64 (.f64 0x3fe0000000000000) (v# 0)) <|
  .let_ "rm" (.sub64 (.f64 0x3fe0000000000000) (v# 1)) <|
  .let_ "rc" (.ite (.lt64 (v# 2) (.f64 0)) (v# 1) (v# 0)) (s1IR fma)

theorem s1IR_eval (fma : Bool) {Γ : List Ty} (r : Binary64) (ρ : Env Γ) :
    (s1IR fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = s1F fma r := by
  simp only [s1IR, Exp.evalM, Env.get, poIR_eval fma (by norm_num : 3 ≤ 4)]; rfl
theorem c1IR_eval (fma : Bool) {Γ : List Ty} (r : Binary64) (ρ : Env Γ) :
    (c1IR fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = c1F fma r := by
  simp only [c1IR, Exp.evalM, Env.get, s1IR_eval, decide_eq_true_eq]; rfl

/-- The names of the tables. -/
structure Nms where
  T : String := "iv_log"
  C : String := "iv_log_mid"
  E : String := "iv_exp"
  S : String := "jv_small"
  K : String := "jv_scale"
  P : String := "jv_mid"
  Y : String := "yv_left"
  B : String := "jnf_rcbrt"

/-- `prV`, on `[nb, m, d, x, a, …]`. -/
def prIR (n : Nms) (fma y : Bool) {Γ : List Ty} : Exp (.bool :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.lt64 (v# 4) (.f64 0x4018000000000000))
    (.let_ "n1" (v# 0) (.let_ "a1" (v# 5) (.let_ "x1" (v# 5) (smIR n.T n.C n.E n.S n.K fma y)))) <|
  .ite (.let_ "m1" (v# 1) (.let_ "d1" (v# 3) tsEIR))
    (.let_ "n1" (v# 0) (.let_ "a1" (v# 5) (.let_ "x1" (v# 5) (.let_ "m1" (v# 4) (.let_ "d1" (v# 6) (epIR n.T n.C n.E n.P n.Y fma (!y) y))))))
    (.let_ "n1" (v# 0) (.let_ "a1" (v# 5) (.let_ "d1" (v# 4) (trIR n.B n.P fma (!y) y))))

theorem prIR_eval (n : Nms) (fma y nb : Bool) {Γ : List Ty} (a x d m : Binary64) (ρ : Env Γ) :
    (prIR n fma y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons nb (.cons m (.cons d (.cons x (.cons a ρ))))) = prV fma y nb a x d m := by
  simp only [prIR, Exp.evalM, Env.get, tsEIR_eval, smIR_eval, epIR_eval, trIR_eval, decide_eq_true_eq]
  rfl

/-- `rfF`, on `[Y, J, r, mn, …]`, `mn` and `r` being `mgF b` and `frF b`. -/
def rfIR (fma y : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "v < 0: J_v = cos(pi*a)*J_a - sin(pi*a)*Y_a, Y_v = cos(pi*a)*Y_a + sin(pi*a)*J_a, by r = a - n, n the nearest integer") <|
  .let_ "s1" (.let_ "r1" (v# 2) (s1IR fma)) <|
  .let_ "c1" (.let_ "r1" (v# 3) (c1IR fma)) <|
  .let_ "S" (.ofBits64 (.xor (.bits64 (v# 1)) (.shl (.bits64 (v# 5)) 63))) <|
  .let_ "C" (.ofBits64 (.xor (.bits64 (v# 1)) (.shl (.bits64 (v# 6)) 63))) <|
  -- [C, S, c1, s1, Y, J, …]
  if y then maIR fma (v# 0) (v# 4) (.mul64 (v# 1) (v# 5)) else maIR fma (v# 0) (v# 5) (.neg64 (.mul64 (v# 1) (v# 4)))

theorem rfIR_eval (fma y : Bool) {Γ : List Ty} (b J Y : Binary64) (ρ : Env Γ) :
    (rfIR fma y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons J (.cons (frF b) (.cons (mgF b) ρ)))) = rfF fma y b J Y := by
  cases y <;> simp only [rfIR, Bool.false_eq_true, ite_false, ite_true, Exp.evalM, Env.get, s1IR_eval, c1IR_eval, maIR_evalM] <;> rfl

/-- `jyV`, on `[x, a, v, uv, ux, …]`. -/
def jyIR (n : Nms) (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .u32 :: .u32 :: Γ) .f64 :=
  .note (.rem "d = x^2 - a^2, m = a^2, b = a if v < 0, otherwise 0") <|
  .let_ "d" (.mul64 (.sub64 (v# 0) (v# 1)) (.add64 (v# 0) (v# 1))) <|
  .let_ "m" (.mul64 (v# 2) (v# 2)) <|
  .let_ "b" (.ite (.ult (v# 5) (.word 0x80000000#32)) (.f64 0) (v# 3)) <|
  -- [b, m, d, x, a, v, uv, ux, …]
  .ite (.let_ "m1" (v# 1) (.let_ "d1" (v# 3) tsOIR))
    (.let_ "ux1" (v# 7) <| .let_ "b2" (v# 1) <| .let_ "v2" (v# 7) <| .let_ "a2" (v# 7) <| .let_ "x2" (v# 7) <| .let_ "m2" (v# 6) <| .let_ "d2" (v# 8) <|
      osIR n.P fma HI MID y) <|
  .let_ "mn" (mgIR (v# 0)) <|
  .let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic))) <|
  .unpack (.let_ "a3" (v# 6) <| .let_ "x3" (v# 6) <| .let_ "d3" (v# 6) <| .let_ "m3" (v# 6) <|
      .let_ "nb" (.ite (.eq (.shl (.bits64 (v# 4)) 1) (.word 0#64)) (.bconst false) (.bconst true)) <| prIR n fma y) (rfIR fma y) ["J", "Y"]

theorem jyIR_eval (n : Nms) (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) {Γ : List Ty} (uv ux : BitVec 32) (v a x : Binary64) (ρ : Env Γ) :
    (jyIR n fma HI MID y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons a (.cons v (.cons uv (.cons ux ρ))))) =
      jyV fma HI MID y uv ux v a x := by
  simp only [jyIR, mgIR, Exp.evalM, Env.get, tsOIR_eval, osIR_eval, prIR_eval, decide_eq_true_eq]
  unfold jyV
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  exact rfIR_eval fma y _ _ _ _

end Mathri.Special.BesselJV.F32
