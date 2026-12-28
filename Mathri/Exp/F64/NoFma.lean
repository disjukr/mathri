/-
The FMA-free binary64 `exp` (`p0` and `cr`): the programs of `Mathri.Exp.F64.Fn` around the kernel
without FMA, `efnKer64` (`Mathri.Exp.F64.NoFma.Kernel`), which keeps the bound of `efKer64`.
-/
module

public import Mathri.Exp2.F64.NoFma
public import Mathri.Exp.F64.NoFma.Kernel
public import Mathri.Exp.F64.CR.Spec

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.NoFma FloatLib.Floats

/-- The kernel without FMA on `x` on top of the context: the tuple `(th, fl, sb)`. -/
def efnKer64IR (En : E64enWords) : Ker64IR := fun {_} =>
  -- s: [s, x]
  .note (.rem "Kernel for e^x: s = 1.5*2^52 + k with k about x*4096/log(2).") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 En.E.wInv)) (.f64 wSH52))
  -- kd: [kd, s, x]
  (.let_ "kd" (.sub64 (v# 0) (.f64 wSH52))
  -- zh = x - kd·L2H: [zh, kd, s, x]
  (.note (.rem "Cody-Waite reduction: z = x - k*log(2)/4096.") <|
    .let_ "zh" (.sub64 (v# 2) (.mul64 (v# 0) (.f64 En.wL2H)))
  -- z = zh - kd·L2L: [z, zh, kd, s, x]
  (.let_ "z" (.sub64 (v# 0) (.mul64 (v# 1) (.f64 En.wL2L)))
  -- sb: [sb, z, zh, kd, s, x]
  (.note (.rem "T0[i0]*T1[i1] = th + tl is 2^(j/4096), the indices from the low bits of s.") <|
    .let_ "sb" (.bits64 (v# 3))
  -- t0h, t0l, t1h, t1l
  (.unpack (names := ["th", "tl"]) (tab4096NIR En.E.W (v# 0))
  (.note (.rem "q is about (e^z - 1 - z)/z.") <|
    .let_ "q" (.mul64 (v# 3) (.add64 (.f64 En.E.wC2)
      (.mul64 (v# 3) (.add64 (.f64 En.E.wC3) (.mul64 (v# 3) (.f64 En.E.wC4))))))
  (.let_ "tz" (.mul64 (v# 2) (v# 4))
  (.note (.rem "Return (th, fl, sb): th + fl is about the value before scaling by 2^ie.") <|
    .tcons (v# 3)
    (.tcons (.add64 (.add64 (v# 0) (.mul64 (v# 0) (v# 1))) (v# 2))
    (.tcons (v# 4) .tnil))))))))))

theorem efnKer64IR_Eval (En : E64enWords) : Ker64IR.Eval (efnKer64IR En) (efnKer64 En) := by
  intro pool Γ x ρ
  simp only [efnKer64IR, tab4096NIR, hiIR, tabIR, Exp.evalP, Env.pushT, Env.get]
  rfl

/-- `p0` without FMA. -/
def efnFn64 (En : E64enWords) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHiE64 wLoE64 (e64MainIRG wSubE64 (efnKer64IR En))⟩

/-- **`p0` without FMA is faithful.** -/
theorem efnFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) (name : String) :
    ExpSpec64 (efnFn64 En name).run 0 := by
  rw [show (efnFn64 En name).run = e64ShellG wHiE64 wLoE64 (e64MainG wSubE64 (efnKer64 En)) from
    funext fun x => e64ShellIRG_eval wHiE64 wLoE64
      (fun x ax => e64MainIRG_eval wSubE64 (efnKer64IR_Eval En) _ x ax) x]
  exact efFG_spec fun _ hx hl hhi => efnKer64_spec hI hN hx hl hhi

/-- `cr` without FMA. -/
def efnCRFn64 (En : E64enWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1D :=
  ⟨name, e64ShellIRG wHiE64 wLoE64 (e64CRMainIRG wSubE64 (efnKer64IR En) acc)⟩

/-- **`cr` without FMA is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem efnCRFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR acc accF) (hA : ExpAccSpec64 accF) (name : String) :
    ExpSpec64CR (efnCRFn64 En acc name).run := by
  rw [show (efnCRFn64 En acc name).run =
      e64ShellG wHiE64 wLoE64 (e64CRMainG wSubE64 (efnKer64 En) accF) from
    funext fun x => e64ShellIRG_eval wHiE64 wLoE64
      (fun x ax => e64CRMainIRG_eval wSubE64 (efnKer64IR_Eval En) hacc x ax) x]
  exact efCRFG_spec (fun _ hx hl hhi => efnKer64_spec hI hN hx hl hhi) hA

end Mathri.Exp
