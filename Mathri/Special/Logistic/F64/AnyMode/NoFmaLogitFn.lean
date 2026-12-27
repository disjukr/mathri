/-
`logit` of every rounding mode without FMA, within 4 ulp. With `q = x/(1-x)` rounded and `c` the
logarithm of what it lacks, from the exact rest of the division, the result is `log q + c`, the
logarithm a double-double of the FMA-free `log` (`Mathri.Log.lnaPNF`). Within `2^-15` of `1/2` it is
`2u + 2u^3/3`, `u = 2x - 1`, and below `2^-400` it is `log x`.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaFn
public import Mathri.Special.Logistic.F64.Fn
public import Mathri.Log.F64.AnyMode.NoFma.Fn
public import Mathri.Log.F64.AnyMode.NoFma.Fns
public import Mathri.Log.F64.CR.NoFma.Data

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.NoFma FloatLib.Floats

set_option maxRecDepth 20000

/-- `2^-400`, `2^-14`. -/
def wLgTiny : Nat := 0x26f0000000000000
def wLgNear : BitVec 64 := 0x3f10000000000000#64

/-- `2/3`. -/
def wLg23 : Nat := 0x3fe5555555555555

/-- The logarithm of `q`'s lack: `(x - q (1 - x))/x`. -/
noncomputable def ltC (m : Mode) (x : Binary64) : Binary64 :=
  let one : Binary64 := ExecFloat.Binary.ofNatBits wOne
  let d := ExecFloat.Binary.sub one x m
  let ed := ExecFloat.Binary.sub (ExecFloat.Binary.sub one d m) x m
  let q := ExecFloat.Binary.div x d m
  let dh := hi d 27
  let dl := ExecFloat.Binary.sub d dh m
  let qh := hi q 27
  let ql := ExecFloat.Binary.sub q qh m
  let r := ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub
    (ExecFloat.Binary.sub x (ExecFloat.Binary.mul qh dh m) m) (ExecFloat.Binary.mul qh dl m) m)
    (ExecFloat.Binary.mul ql dh m) m) (ExecFloat.Binary.mul ql dl m) m
  ExecFloat.Binary.div (ExecFloat.Binary.sub r (ExecFloat.Binary.mul q ed m) m) x m

/-- `q = x/(1 - x)`. -/
noncomputable def ltQn (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.div x (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wOne) x m) m

/-- The main arm. -/
noncomputable def ltMain (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (lnaH m e P N (ltQn m x))
    (ExecFloat.Binary.add (lnaL m e P N (ltQn m x)) (ltC m x) m) m

/-- `ltMain`, on `[x]`. -/
def ltMainIR (e : Bool) (P : LFWords) (N : LFWordsN) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "q = x/d, d + ed = 1 - x, and c = (x - q*(d + ed))/x with the products split.") <|
  .let_ "d" (.sub64 (.f64 wOne) (v# 0))
  (.let_ "ed" (.sub64 (.sub64 (.f64 wOne) (v# 0)) (v# 1))
  (.let_ "q" (.div64 (v# 2) (v# 1))
  (.let_ "dh" (hiIR (v# 2) 27)
  (.let_ "dl" (.sub64 (v# 3) (v# 0))
  (.let_ "qh" (hiIR (v# 2) 27)
  (.let_ "ql" (.sub64 (v# 3) (v# 0))
  (.let_ "r" (.sub64 (.sub64 (.sub64 (.sub64 (v# 7) (.mul64 (v# 1) (v# 3)))
      (.mul64 (v# 1) (v# 2))) (.mul64 (v# 0) (v# 3))) (.mul64 (v# 0) (v# 2)))
  (.let_ "c" (.div64 (.sub64 (v# 0) (.mul64 (v# 5) (v# 6))) (v# 8))
  (.let_ "y" (v# 6)
    (lfCoreNIR e P N (.add64 (v# 2) (.add64 (v# 0) (v# 17)))))))))))))

/-- The model on a finite `x`. -/
noncomputable def ltF (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 :=
  let one : Binary64 := ExecFloat.Binary.ofNatBits wOne
  if decide (ExecFloat.Binary.ofNatBits 0 < x) && decide (x < one) then
    let u := ExecFloat.Binary.sub (ExecFloat.Binary.add x x m) one m
    if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) &&& 0x7fffffffffffffff#64).toNat
        < wLgNear.toNat) then
      if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) &&& 0x7fffffffffffffff#64).toNat < 1) then
        ExecFloat.Binary.ofNatBits 0
      else
        ExecFloat.Binary.add (ExecFloat.Binary.add u u m) (ExecFloat.Binary.mul
          (ExecFloat.Binary.mul (ExecFloat.Binary.mul u u m) u m)
          (ExecFloat.Binary.ofNatBits wLg23) m) m
    else if decide (x < ExecFloat.Binary.ofNatBits wLgTiny) then lnaPNF m e P N x
    else ltMain m e P N x
  else if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < 1) then
    ExecFloat.Binary.ofNatBits 0xfff0000000000000
  else if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 then
    ExecFloat.Binary.ofNatBits 0x7ff0000000000000
  else ExecFloat.Binary.ofNatBits 0x7ff8000000000000

/-- The program. -/
def ltFn (e : Bool) (P : LFWords) (N : LFWordsN) (name : String) : Fn1D :=
  ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.expect (.ite (.lt64 (.f64 0) (v# 1)) (.lt64 (v# 1) (.f64 wOne)) (.bconst false)) true)
    (.let_ "u" (.sub64 (.add64 (v# 1) (v# 1)) (.f64 wOne))
      (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLgNear)) false)
        (.note (.rem "Near 1/2: log((1+u)/(1-u)) = 2u + 2u^3/3 + ...")
          (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64)) (.f64 0)
            (.add64 (.add64 (v# 0) (v# 0))
              (.mul64 (.mul64 (.mul64 (v# 0) (v# 0)) (v# 0)) (.f64 wLg23)))))
        (.ite (.expect (.lt64 (v# 2) (.f64 wLgTiny)) false)
          (.note (.rem "Below 2^-400 logit(x) is log(x).")
            (callF "logit_log" (lnaPNFn e P N "logit_log") (v# 2) .cold))
          (.let_ "x" (v# 2) (ltMainIR e P N)))))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64)))
      (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64))
        (.flag .divByZero (v# 1) (.ofBits64 (.word 0x7ff0000000000000#64)))
        (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))))))⟩

end Mathri.Special.Logistic.F64.AnyMode
