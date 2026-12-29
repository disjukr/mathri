/-
The binary32 `iv` and `kv` from their parts (`Mathri.Special.BesselV.F32.Fn`): `kvV` and `ivV` for finite arguments, the special values, and
the programs `ivFn` and `kvFn`.
-/
module

public import Mathri.Special.BesselV.F32.Fn
public import Mathri.Special.BesselN.F32.OscData
import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselI.F32 Mathri.Special.BesselN.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)

/-! ## `K_v` and `I_v` for finite arguments, `x > 0` -/

/-- Whether `K_a` is by the rows. -/
def SmF (a x : Binary64) : Prop := (if f64w 0x4000000000000000 < x then f64w 0x4010000000000000 else a) < f64w 0x4010000000000000
instance (a x : Binary64) : Decidable (SmF a x) := inferInstanceAs (Decidable (_ < _))

/-- `K_a(x)`. -/
noncomputable def kvV (fma : Bool) (a x : Binary64) : Binary64 :=
  let R := rV fma a x
  if SmF a x then ksG fma a x * exV fma (ksA fma a x) else kfG fma a x R * exV fma (kfA fma a x R)

/-- `kvV`, on `[x, a, …]`; `pre` binds what `preIR` does, or takes it from the context. -/
def kvIR (nT nC nE nK : String) (fma : Bool) {Γ : List Ty} (far : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64])) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .unpack (.ite (.lt64 (.ite (.lt64 (.f64 0x4000000000000000) (v# 0)) (.f64 0x4010000000000000) (v# 1)) (.f64 0x4010000000000000))
    (ksIR nT nC nE nK fma) far) (.mul64 (v# 1) (exVIR nE fma)) ["g", "v"]

theorem kvIR_eval (nT nC nE nK : String) (fma : Bool) {Γ : List Ty} {far : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (a x : Binary64) (ρ : Env Γ)
    (h : far.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons a ρ)) =
      (kfG fma a x (rV fma a x), kfA fma a x (rV fma a x), ())) :
    (kvIR nT nC nE nK fma far).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons a ρ)) = kvV fma a x := by
  simp only [kvIR, Exp.evalM, Env.get, ksIR_eval, h, decide_eq_true_eq]
  unfold kvV
  by_cases c : SmF a x
  · rw [ite_eq_left c, ite_eq_left (show _ < _ from c)]
    change _ * Exp.evalM _ _ (exVIR nE fma) (.cons _ (.cons _ _)) = _
    rw [exVIR_eval]; rfl
  · rw [ite_eq_right c, ite_eq_right (show ¬ _ < _ from c)]
    change _ * Exp.evalM _ _ (exVIR nE fma) (.cons _ (.cons _ _)) = _
    rw [exVIR_eval]; rfl

/-- `σ·2/π·sin(π·a)` for `v < 0`, `a < 2^23`, otherwise 0; and the sign of `(-1)^n` for the nearest `n`, by `m`. -/
def a1F (uv : BitVec 32) (a : Binary64) : Binary64 := if (uv - 0x80000000#32).toNat < (0x4b000000#32).toNat then a else f64w 0
def snF (fma : Bool) (r : Binary64) : Binary64 := r * poF fma 3 OscData.siW (r * r) * f64w 0x3fe45f306dc9c883

/-- `I_v(x)`; `uv` is the word of `v`. -/
noncomputable def ivV (fma : Bool) (uv : BitVec 32) (a x : Binary64) : Binary64 :=
  let I := icV fma a x (rV fma a x)
  let r := frF (a1F uv a)
  if bt r <<< 1 = 0#64 then I else maM .nearest fma (flF (mgF (a1F uv a)) (snF fma r)) (kvV fma a x) I

/-- `K_v(x)`, on `[x, a, …]`. -/
def kvBIR (nT nC nE nK : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  kvIR nT nC nE nK fma (preIR nT nC fma (.let_ "g" (kfGIR nK fma) (.let_ "b1" (v# 1) (.let_ "e1" (v# 3) (.let_ "b2" (v# 1)
    (.tcons (v# 3) (.tcons kfAIR .tnil)))))))

theorem kvBIR_eval (nT nC nE nK : String) (fma : Bool) {Γ : List Ty} (a x : Binary64) (ρ : Env Γ) :
    (kvBIR nT nC nE nK fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons a ρ)) = kvV fma a x :=
  kvIR_eval _ _ _ _ fma a x ρ (by simp only [preIR_eval, Exp.evalM, Env.get, kfGIR_eval, kfAIR_eval])

/-- `ivV`, on `[x, a, uv, …]`. -/
def ivBIR (nT nC nE nI nK : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  preIR nT nC fma <|
  .let_ "I" (icIR nI nE fma) <|
  .note (.rem "v < 0 and not an integer: I_v = I_a + 2/pi*sin(pi*a)*K_a, r = a less the nearest integer n") <|
  .let_ "a1" (.ite (.ult (.isub (v# 12) (.word 0x80000000#32)) (.word 0x4b000000#32)) (v# 11) (.f64 0)) <|
  .let_ "mn" (mgIR (v# 0)) <|
  .let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic))) <|
  -- [r, mn, a1, I, b, e, l, s, w, d, r1, R, h, x, a, uv, …]
  .ite (.eq (.shl (.bits64 (v# 0)) 1) (.word 0#64)) (v# 3) <|
  .let_ "sn" (.mul64 (.mul64 (v# 0) (.let_ "r2" (.mul64 (v# 0) (v# 0)) (poIR fma 3 OscData.siW))) (.f64 0x3fe45f306dc9c883)) <|
  .let_ "K" (.let_ "aa" (v# 15) (.let_ "xx" (v# 15) (kvIR nT nC nE nK fma
    (.tcons (.let_ "x3" (v# 0) (.let_ "h3" (v# 16) (.let_ "R3" (v# 16) (.let_ "r3" (v# 16) (.let_ "d3" (v# 16) (.let_ "w3" (v# 16)
        (.let_ "s3" (v# 16) (.let_ "l3" (v# 16) (.let_ "e3" (v# 16) (.let_ "b3" (v# 16) (kfGIR nK fma)))))))))))
      (.tcons (.let_ "e4" (v# 8) (.let_ "b4" (v# 8) kfAIR)) .tnil))))) <|
  maIR fma (.ofBits64 (.xor (.bits64 (v# 1)) (.shl (.bits64 (v# 3)) 63))) (v# 0) (v# 5)

theorem ivBIR_eval (nT nC nE nI nK : String) (fma : Bool) {Γ : List Ty} (uv : BitVec 32) (a x : Binary64) (ρ : Env Γ) :
    (ivBIR nT nC nE nI nK fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons a (.cons uv ρ))) = ivV fma uv a x := by
  rw [ivBIR, preIR_eval]
  simp only [Exp.evalM, Env.get, mgIR, maIR_evalM, icIR_eval, poIR_eval fma (by norm_num : 3 ≤ 4), decide_eq_true_eq]
  rw [kvIR_eval _ _ _ _ fma a x _ (by simp only [Exp.evalM, Env.get, kfGIR_eval, kfAIR_eval])]
  rfl

/-! ## The functions -/

/-- `v`, but 0 beyond `2^24`, where every binary32 is an even integer; the words of `|v|` and `v` are `av` and `uv`. -/
def acF (av : BitVec 32) (a : Binary64) : Binary64 := if av.toNat < (0x4b800000#32).toNat then a else f64w 0
/-- Whether `v` is an integer; the parity of the nearest one in the top bit. -/
def InF (av : BitVec 32) (a : Binary64) : Prop := bt (frF (acF av a)) <<< 1 = 0#64
instance (av : BitVec 32) (a : Binary64) : Decidable (InF av a) := inferInstanceAs (Decidable (_ = _))
def odF (y : Binary64) : BitVec 32 := ixW y <<< 31

/-- `I_v(x)` where `v` or `x` is not finite, or `x` a zero: the word of the result. -/
def coldI (ux uv : BitVec 32) (a : Binary64) : BitVec 32 :=
  let ax := ux &&& 0x7fffffff#32
  let av := uv &&& 0x7fffffff#32
  if (0x7f800000#32).toNat < ax.toNat then 0x7fc00000#32
  else if (0x7f800000#32).toNat < av.toNat then 0x7fc00000#32
  else if av = 0x7f800000#32 then (if ax = 0x7f800000#32 then 0x7fc00000#32 else 0#32)
  else if ax = 0#32 then
    (if InF av a then (if av = 0#32 then 0x3f800000#32 else ux &&& odF (acF av a))
      else if uv.toNat < (0x80000000#32).toNat then 0#32 else 0x7f800000#32 ^^^ odF (a - f64w 0x3fe0000000000000))
  else if ux = 0x7f800000#32 then ux
  else if InF av a then 0x7f800000#32 ^^^ odF (acF av a) else 0x7fc00000#32

/-- One condition for both arguments. -/
def HotF (w av : BitVec 32) : Prop := (if w.toNat < (0x7f7fffff#32).toNat then av else 0x7f800000#32).toNat < (0x7f800000#32).toNat
instance (w av : BitVec 32) : Decidable (HotF w av) := inferInstanceAs (Decidable (_ < _))

/-- The model of `I_v(x)`. -/
noncomputable def ivF (fma : Bool) (v x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let uv := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)
  let av := uv &&& 0x7fffffff#32
  let a := extF (ExecFloat.Binary.abs v)
  if HotF ((ux &&& 0x7fffffff#32) - 1#32) av then
    let f := ivV fma uv a (extF (ExecFloat.Binary.abs x))
    if ux.toNat < (0x80000000#32).toNat then rndF f
    else if InF av a then rndF (flF (mgF (acF av a)) f) else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else ExecFloat.Binary.ofNatBits (coldI ux uv a).toNat

/-- `K_v(x)` where `v` or `x` is not finite, or `x ≤ 0`: the word of the result. -/
def coldK (ux av : BitVec 32) : BitVec 32 :=
  if (0x7f800000#32).toNat < av.toNat then 0x7fc00000#32
  else if ux &&& 0x7fffffff#32 = 0#32 then 0x7f800000#32
  else if (0x7f800000#32).toNat < ux.toNat then 0x7fc00000#32
  else if av = 0x7f800000#32 then (if ux = 0x7f800000#32 then 0x7fc00000#32 else 0x7f800000#32) else 0#32

/-- The model of `K_v(x)`. -/
noncomputable def kvF (fma : Bool) (v x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let av := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v) &&& 0x7fffffff#32
  if HotF (ux - 1#32) av then rndF (kvV fma (extF (ExecFloat.Binary.abs v)) (extF x)) else ExecFloat.Binary.ofNatBits (coldK ux av).toNat

/-- `HotF`, on `[av, …]`. -/
def hotIR {Γ : List Ty} (w : Exp (.u32 :: Γ) .u32) : Exp (.u32 :: Γ) .bool :=
  .expect (.ult (.ite (.ult w (.word 0x7f7fffff#32)) (v# 0) (.word 0x7f800000#32)) (.word 0x7f800000#32)) true

/-- `coldI`, on `[av, a, uv, ux, …]`. -/
def coldIIR {Γ : List Ty} : Exp (.u32 :: .f64 :: .u32 :: .u32 :: Γ) .u32 :=
  .note (.rem "x = +-0, an infinite argument or a NaN") <|
  .let_ "ax" (.and (v# 3) (.word 0x7fffffff#32)) <|
  .let_ "ac" (.ite (.ult (v# 1) (.word 0x4b800000#32)) (v# 2) (.f64 0)) <|
  .let_ "mc" (mgIR (v# 0)) <|
  .let_ "isint" (.eq (.shl (.bits64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic)))) 1) (.word 0#64)) <|
  .let_ "od" (.shl (.trunc (.bits64 (v# 1))) 31) <|
  -- [od, isint, mc, ac, ax, av, a, uv, ux, x, v]
  .ite (.ult (.word 0x7f800000#32) (v# 4)) (.word 0x7fc00000#32) <|
  .ite (.ult (.word 0x7f800000#32) (v# 5)) (.word 0x7fc00000#32) <|
  .ite (.eq (v# 5) (.word 0x7f800000#32)) (.ite (.eq (v# 4) (.word 0x7f800000#32)) (.word 0x7fc00000#32) (.word 0#32)) <|
  .ite (.eq (v# 4) (.word 0#32))
    (.ite (v# 1) (.ite (.eq (v# 5) (.word 0#32)) (.word 0x3f800000#32) (.and (v# 8) (v# 0)))
      (.ite (.ult (v# 7) (.word 0x80000000#32)) (.word 0#32)
        (.xor (.word 0x7f800000#32) (.shl (.trunc (.bits64 (mgIR (.sub64 (v# 6) (.f64 0x3fe0000000000000))))) 31)))) <|
  .ite (.eq (v# 8) (.word 0x7f800000#32)) (v# 8) <|
  .ite (v# 1) (.xor (.word 0x7f800000#32) (v# 0)) (.word 0x7fc00000#32)

theorem coldIIR_eval {Γ : List Ty} (ux uv : BitVec 32) (a : Binary64) (ρ : Env Γ) :
    (coldIIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons (uv &&& 0x7fffffff#32) (.cons a (.cons uv (.cons ux ρ)))) =
      coldI ux uv a := by
  unfold coldIIR coldI
  simp only [Exp.evalM, Env.get, mgIR, decide_eq_true_eq]
  rfl

/-- The program of `I_v(x)`. -/
def ivFn (fma : Bool) (name : String) : Fn2 := ⟨name,
  -- [x, v]
  .let_ "ux" (.bits (v# 0)) <|
  .let_ "uv" (.bits (v# 2)) <|
  .let_ "a" (.ext (.abs (v# 3))) <|
  .let_ "av" (.and (v# 1) (.word 0x7fffffff#32)) <|
  -- [av, a, uv, ux, x, v]
  .ite (hotIR (.isub (.and (v# 3) (.word 0x7fffffff#32)) (.word 1#32)))
    (.let_ "f" (.let_ "uw" (v# 2) (.let_ "aa" (v# 2) (.let_ "ax" (.ext (.abs (v# 6))) (ivBIR "iv_log" "iv_log_mid" "iv_exp" "iv_far" "kv_all" fma)))) <|
     .ite (.expect (.ult (v# 4) (.word 0x80000000#32)) true) (.rnd (v# 0)) <|
     .note (.rem "x < 0: NaN if v is not an integer, otherwise the sign of an odd one") <|
     .let_ "ac" (.ite (.ult (v# 1) (.word 0x4b800000#32)) (v# 2) (.f64 0)) <|
     .let_ "mc" (mgIR (v# 0)) <|
     .ite (.eq (.shl (.bits64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic)))) 1) (.word 0#64))
       (.rnd (.ofBits64 (.xor (.bits64 (v# 2)) (.shl (.bits64 (v# 0)) 63)))) (.ofBits (.word 0x7fc00000#32)))
    (.ofBits coldIIR)⟩

theorem ivFn_run (fma : Bool) (name : String) (v x : Binary32) : (ivFn fma name).run v x = ivF fma v x := by
  rw [Fn2.run, Exp.eval, ← Exp.evalM_nearest]
  unfold ivFn ivF hotIR
  simp only [Exp.evalM, Env.get, mgIR, ivBIR_eval, coldIIR_eval, decide_eq_true_eq]
  rfl

/-- The program of `K_v(x)`. -/
def kvFn (fma : Bool) (name : String) : Fn2 := ⟨name,
  .let_ "ux" (.bits (v# 0)) <|
  .let_ "av" (.and (.bits (v# 2)) (.word 0x7fffffff#32)) <|
  -- [av, ux, x, v]
  .ite (hotIR (.isub (v# 1) (.word 1#32)))
    (.rnd (.let_ "a" (.ext (.abs (v# 3))) (.let_ "xd" (.ext (v# 3)) (kvBIR "iv_log" "iv_log_mid" "iv_exp" "kv_all" fma))))
    (.note (.rem "x <= 0, an infinite argument or a NaN") <|
     .ofBits <|
     .ite (.ult (.word 0x7f800000#32) (v# 0)) (.word 0x7fc00000#32) <|
     .ite (.eq (.and (v# 1) (.word 0x7fffffff#32)) (.word 0#32)) (.word 0x7f800000#32) <|
     .ite (.ult (.word 0x7f800000#32) (v# 1)) (.word 0x7fc00000#32) <|
     .ite (.eq (v# 0) (.word 0x7f800000#32)) (.ite (.eq (v# 1) (.word 0x7f800000#32)) (.word 0x7fc00000#32) (.word 0x7f800000#32)) (.word 0#32))⟩

theorem kvFn_run (fma : Bool) (name : String) (v x : Binary32) : (kvFn fma name).run v x = kvF fma v x := by
  rw [Fn2.run, Exp.eval, ← Exp.evalM_nearest]
  unfold kvFn kvF coldK hotIR
  simp only [Exp.evalM, Env.get, kvBIR_eval, decide_eq_true_eq]
  rfl

end Mathri.Special.BesselV.F32
