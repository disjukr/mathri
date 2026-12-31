/-
The core of `geluf` with FMA: `Mathri.Special.Gelu.geluC` with Horner's scheme and the exponential on
FMAs (`Mathri.Exp10m1.hornerFM`, `Mathri.Exp.expFE`). Its error is within that of the FMA-free one
(`geluCF_err`), so the exceptions and the axiom of `mathri_geluf_cr` serve both.
-/
module

public import Mathri.Special.Gelu.F32.Kernel
public import Mathri.Special.F64.ExpEC
public import Mathri.Special.F64.HornerC

@[expose] public section

namespace Mathri.Special.Gelu

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Silu (CoreOK CoreErr)
open Mathri.Erf (erfTab hornerTFIR hornerTFIR_evalM)
open Mathri.Erfc (ErfcWords)
open Mathri.Exp10m1 (hornerFM)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

/-- The core's model with FMA. -/
noncomputable def geluCF (TE : List (BitVec 64)) (W : ErfcWords) (m : Mode) (p : Bool)
    (ax : BitVec 32) : Binary64 :=
  geluCG hornerFM (Exp.expFE TE) W m p ax

/-- `K`, on `a` in front of the context. -/
def geluKFIR (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- t: [t, za, …]
  .let_ "t" (.mul64 (v# 0) (.f64 wRS2)) <|
  -- i: [i, t, za, …]
  .let_ "i" (.and (.trunc (.shr (.bits64 (.add64 (v# 0) (.f64 wSix))) 44)) (.word 0xff#32)) <|
  -- h: [h, i, t, za, …]
  .let_ "h" (.sub64 (v# 1) (.ofBits64 (.table "" W.C (v# 0)))) <|
  -- P: [P, h, i, t, za, …]
  .let_ "P" (hornerTFIR (v# 0) (v# 1) W.T) <|
  -- E: [E, P, …]
  .let_ "E" (.let_ "" (.neg64 (.mul64 (.mul64 (v# 4) (.f64 wHalf)) (v# 4))) (Exp.expFEIR TE)) <|
  .mul64 (.mul64 (v# 0) (v# 1)) (.f64 wHalf)

/-- The core's program. -/
def geluCFIR (TE : List (BitVec 64)) (W : ErfcWords) : Exp [.bool, .u32, .u32, .f32] .f64 :=
  -- K: [K, p, ax, ux, x]
  .let_ "K" (.let_ "" (.ext (.ofBits (v# 1))) (geluKFIR TE W)) <|
  -- R: [R, K, p, …]
  .let_ "R" (.sub64 (.f64 wOne) (v# 0)) <|
  .ite (v# 2) (v# 0) (v# 1)

theorem geluCFIR_ok (TE : List (BitVec 64)) (W : ErfcWords) :
    CoreOK (geluCFIR TE W) (geluCF TE W) := by
  intro m p ax ux x
  simp only [geluCFIR, geluKFIR, Exp.evalM, Env.get, Exp.expFEIR_evalM, hornerTFIR_evalM, geluCF,
    geluCG, geluKG, geluPG, cellIdx]
  rfl

/-- `K` of `geluf` (`geluK`), with FMA or without. -/
noncomputable def geluKC (fm : Bool) (TE : List (BitVec 64)) (W : ErfcWords) (m : Mode)
    (za : Binary64) : Binary64 :=
  geluKG (hornerC fm) (Exp.expC fm TE) W m za

/-- `K`, on `a` in front of the context. -/
def geluKCIR (fm : Bool) (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  if fm then geluKFIR TE W else geluKIR TE W

theorem geluKCIR_evalM (fm : Bool) (TE : List (BitVec 64)) (W : ErfcWords) (m : Mode)
    {Γ : List Ty} (za : Binary64) (ρ : Env Γ) :
    (geluKCIR fm TE W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons za ρ) =
      geluKC fm TE W m za := by
  cases fm
  · show (geluKIR TE W).evalM m _ (.cons za ρ) = geluK TE W m za
    simp only [geluKIR, Exp.evalM, Env.get, Exp.expEIR_evalM, Mathri.Erf.hornerTIR_evalM, geluK,
      geluP, cellIdx]
    rfl
  · show (geluKFIR TE W).evalM m _ (.cons za ρ) =
      geluKG hornerFM (Exp.expFE TE) W m za
    simp only [geluKFIR, Exp.evalM, Env.get, Exp.expFEIR_evalM, hornerTFIR_evalM, geluKG, geluPG,
      cellIdx]
    rfl

theorem geluCF_err : CoreErr ncdf 6 (115 / 8) (geluCF T512 F32.Data.words) :=
  geluCG_err Mathri.Erf.hornerFM_HornerErr (Ex := Exp.expFE T512) fun m _ hx h =>
    have a := Exp.expFE_spec tab512OK m hx h
    ⟨a.1, a.2.1⟩

end Mathri.Special.Gelu
