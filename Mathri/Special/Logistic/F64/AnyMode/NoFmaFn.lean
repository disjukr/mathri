/-
`logistic` of every rounding mode without FMA, faithful in the directed modes: `1` from `40` up,
`e^x` below `-707` (the faithful `exp`), and between them `e^(±x)` as `th + fl` from the FMA-free
kernel of `exp`, which is `e^x` below `-40`, and `1/(1 + e^-x)` above (`Mathri.Special.F64.qmF`).
-/
module

public import Mathri.Special.F64.QuotMaskM
public import Mathri.Exp.F64.AnyMode.NoFma.KerFn
public import Mathri.Exp.F64.AnyMode.NoFma.Inst

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp FloatLib.Floats

set_option maxRecDepth 20000

/-- `40`, `-40`, `-707`. -/
def w40 : Nat := 0x4044000000000000
def wM40 : Nat := 0xc044000000000000
def wFar : Nat := 0xc086180000000000

/-- `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-- The faithful `exp` of the far tail. -/
def expFar : Fn1D := Mathri.Exp.F64.AnyMode.NoFma.Inst.wide "exp_any_nf_wide"

/-- `2^ie` or `ie` in the exponent field, of the kernel's word. -/
def expW (sb : BitVec 64) : BitVec 64 := (sb >>> 12) <<< 52

/-- `s = 1 + h` for `h` the sum of `Th + Tl`. -/
noncomputable def lgS (m : Mode) (Th Tl : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits wOne) (ExecFloat.Binary.add Th Tl m) m

/-- The rest of `1 + Th + Tl` over `lgS`. -/
noncomputable def lgS2 (m : Mode) (Th Tl : Binary64) : Binary64 :=
  let h := ExecFloat.Binary.add Th Tl m
  let l := ExecFloat.Binary.sub Tl (ExecFloat.Binary.sub h Th m) m
  let one : Binary64 := ExecFloat.Binary.ofNatBits wOne
  let s := lgS m Th Tl
  let e := if decide (h < one) then ExecFloat.Binary.sub h (ExecFloat.Binary.sub s one m) m
    else ExecFloat.Binary.sub one (ExecFloat.Binary.sub s h m) m
  ExecFloat.Binary.add e l m

/-- `th + th'`, the renormalized double-double of `E = (th + fl)·2^ie`, and `1 + E`. -/
noncomputable def lgQ (m : Mode) (th fl : Binary64) (sb : BitVec 64) : Binary64 :=
  let S : Binary64 := ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 + expW sb).toNat
  let Th := ExecFloat.Binary.mul th S m
  let Tl := ExecFloat.Binary.mul fl S m
  qmF m (ExecFloat.Binary.ofNatBits wOne) (ExecFloat.Binary.ofNatBits 0) (lgS m Th Tl) (lgS2 m Th Tl)

/-- `(th + fl)·2^ie`, the far side. -/
noncomputable def lgE (m : Mode) (th fl : Binary64) (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (fixDD m th fl)) + expW sb).toNat

/-- The model. -/
noncomputable def lgF (F : Fn1D) (m : Mode) (x : Binary64) : Binary64 :=
  if decide (x < ExecFloat.Binary.ofNatBits w40) then
    if decide (x < ExecFloat.Binary.ofNatBits wFar) then F.runM m x
    else
      let t := acKerNf m (if decide (x < ExecFloat.Binary.ofNatBits wM40) then x else -x)
      if decide (x < ExecFloat.Binary.ofNatBits wM40) then lgE m t.1 t.2.1 t.2.2
      else lgQ m t.1 t.2.1 t.2.2
  else if decide (ExecFloat.Binary.ofNatBits wM40 < x) then ExecFloat.Binary.ofNatBits wOne
  else ExecFloat.Binary.add x x m

/-- `lgQ`, on `[sb, fl, th]`. -/
def lgQIR {Γ : List Ty} : Exp (.u64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "1/(1 + E) for E = e^-x = (th + fl)*2^ie, 1 + E as the double-double s + e2.") <|
  .let_ "S" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 0) 12) 52)))
  (.let_ "Th" (.mul64 (v# 3) (v# 0))
  (.let_ "Tl" (.mul64 (v# 3) (v# 1))
  (.let_ "h" (.add64 (v# 1) (v# 0))
  (.let_ "l" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  (.let_ "s" (.add64 (.f64 wOne) (v# 1))
  (.let_ "e" (.ite (.lt64 (v# 2) (.f64 wOne)) (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wOne)))
      (.sub64 (.f64 wOne) (.sub64 (v# 0) (v# 2))))
  (.let_ "N" (.f64 wOne)
  (.let_ "Ne" (.f64 0)
  (.let_ "D" (v# 3)
  (.let_ "De" (.add64 (v# 3) (v# 5)) qmIR))))))))))

/-- The arms of the kernel, on `[sb, fl, th, z, x]`. -/
def lgArmIR : Exp [.u64, .f64, .f64, .f64, .f64] .f64 :=
  .ite (.lt64 (v# 4) (.f64 wM40))
    (.note (.rem "Below -40 logistic x is e^x.")
      (.ofBits64 (.iadd (.bits64 (.let_ "y" (.add64 (v# 2) (v# 1))
          (.let_ "e" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2))
            (.add64 (v# 1) (.add64 (v# 0) (v# 0))))))
        (.shl (.shr (v# 0) 12) 52))))
    lgQIR

/-- The kernel of `exp` at `z` and the arm of `x`, on `[z, x]`. -/
def lgKerIR : Exp [.f64, .f64] .f64 :=
  .unpack (ts := [.f64, .f64, .u64]) (names := ["th", "fl", "sb"]) acKerNfIR lgArmIR

/-- The program, around the faithful `exp` `F` of the far tail. -/
def lgFnG (F : Fn1D) (K : Exp [.f64, .f64] .f64) (name : String) : Fn1D := ⟨name,
  .ite (.expect (.lt64 (v# 0) (.f64 w40)) true)
    (.ite (.expect (.lt64 (v# 0) (.f64 wFar)) false)
      (.note (.rem "logistic x = e^x/(1 + e^x), and e^x is below half an ulp of 1 here.")
        (.call (ps := [.f64]) (params := ["x"]) F.name .cold F.body (.tcons (v# 0) .tnil)))
      (.let_ "z" (.ite (.lt64 (v# 0) (.f64 wM40)) (v# 0) (.neg64 (v# 0))) K))
    (.ite (.lt64 (.f64 wM40) (v# 0)) (.f64 wOne)
      (.note (.rem "A NaN.") (.add64 (v# 0) (v# 0))))⟩

theorem lgQIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (th fl : Binary64)
    (sb : BitVec 64) (ρ : Env Γ) :
    lgQIR.evalM m pool (.cons sb (.cons fl (.cons th ρ))) = lgQ m th fl sb := by
  simp only [lgQIR, Exp.evalM, Env.get, qmIR_evalM]
  unfold lgQ lgS2 lgS
  rfl

def lgFn (F : Fn1D) (name : String) : Fn1D := lgFnG F lgKerIR name

/-- The model of `lgKerIR`. -/
noncomputable def lgK (m : Mode) (z x : Binary64) : Binary64 :=
  let t := acKerNf m z
  if decide (x < ExecFloat.Binary.ofNatBits wM40) then lgE m t.1 t.2.1 t.2.2
  else lgQ m t.1 t.2.1 t.2.2

theorem lgKerIR_evalM (m : Mode) (pool : Nat → Binary32) (z x : Binary64) :
    lgKerIR.evalM m pool (.cons z (.cons x .nil)) = lgK m z x := by
  have up : ∀ (e : Exp [.f64, .f64] (.tup [.f64, .f64, .u64]))
      (body : Exp [.u64, .f64, .f64, .f64, .f64] .f64) (names : List String) (ρ : Env [.f64, .f64]),
      (Exp.unpack (ts := [.f64, .f64, .u64]) e body names).evalM m pool ρ =
        body.evalM m pool (Env.pushT (e.evalM m pool ρ) ρ) := fun _ _ _ _ => rfl
  refine (up acKerNfIR lgArmIR _ _).trans ?_
  rw [acKerNfIR_evalM]
  simp only [lgArmIR, Exp.evalM, Env.get, Env.pushT, lgQIR_evalM]
  unfold lgK lgE fixDD expW
  split_ifs <;> rfl

private theorem lgFnG_runM (F : Fn1D) (K : Exp [.f64, .f64] .f64) (name : String) (m : Mode)
    (x : Binary64) (k : Binary64 → Binary64)
    (hK : ∀ z, K.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons x .nil)) = k z) :
    (lgFnG F K name).runM m x =
      if decide (x < ExecFloat.Binary.ofNatBits w40) then
        if decide (x < ExecFloat.Binary.ofNatBits wFar) then F.runM m x
        else k (if decide (x < ExecFloat.Binary.ofNatBits wM40) then x else -x)
      else if decide (ExecFloat.Binary.ofNatBits wM40 < x) then ExecFloat.Binary.ofNatBits wOne
      else ExecFloat.Binary.add x x m := by
  have hw : ∀ a : Binary64, F.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a .nil) = F.runM m a := fun _ => rfl
  have key : (lgFnG F K name).runM m x =
      if decide (x < ExecFloat.Binary.ofNatBits w40) = true then
        if decide (x < ExecFloat.Binary.ofNatBits wFar) = true then
          F.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
        else K.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (if decide (x < ExecFloat.Binary.ofNatBits wM40) = true then x else -x) (.cons x .nil))
      else if decide (ExecFloat.Binary.ofNatBits wM40 < x) = true then ExecFloat.Binary.ofNatBits wOne
      else ExecFloat.Binary.add x x m := rfl
  rw [key, hw, hK]

theorem lgFn_runM (F : Fn1D) (name : String) (m : Mode) (x : Binary64) :
    (lgFn F name).runM m x = lgF F m x := by
  rw [lgFn, lgFnG_runM F lgKerIR name m x (fun z => lgK m z x) (fun z => lgKerIR_evalM m _ z x)]
  unfold lgF lgK
  rfl

end Mathri.Special.Logistic.F64.AnyMode
