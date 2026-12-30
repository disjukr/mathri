/-
The program of the start of the recurrence (`stE`): the table or fraction 1, by `R`. The two are parameters, `MdE` and `Fr1E`.
-/
module

public import Mathri.Special.BetaincReg.F64.KerIR
public import Mathri.Special.BetaincReg.F64.KerK
import Mathri.Special.BetaincReg.F64.IREv

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats

/-- `mdSt` in the program: of `B`, `l`, `a`, `y` and `x`. -/
abbrev MdE := ∀ {Γ : List Ty}, (B lh ll ah al yh yl xh xl : Exp Γ .f64) → Exp Γ (.tup [.f64, .f64, .f64, .f64])
/-- `fr1P` in the program: of `B`, `a`, `x` and `y·A`. -/
abbrev Fr1E := ∀ {Γ : List Ty}, (B ah al xh xl wh wl : Exp Γ .f64) → Exp Γ (.tup [.f64, .f64, .f64, .f64])

def MdEv (b : Bool) (M : MdE) : Prop := ∀ {Γ : List Ty} (B lh ll ah al yh yl xh xl : Exp Γ .f64) (ρ : Env Γ),
  (M B lh ll ah al yh yl xh xl).evalP rwPool ρ = tQ (mdSt b (B.evalP rwPool ρ) (lh.evalP rwPool ρ, ll.evalP rwPool ρ) (ah.evalP rwPool ρ, al.evalP rwPool ρ)
    (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ))

def Fr1Ev (b : Bool) (F : Fr1E) : Prop := ∀ {Γ : List Ty} (B ah al xh xl wh wl : Exp Γ .f64) (ρ : Env Γ),
  (F B ah al xh xl wh wl).evalP rwPool ρ = tQ (fr1P b (B.evalP rwPool ρ) (ah.evalP rwPool ρ, al.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ)
    (wh.evalP rwPool ρ, wl.evalP rwPool ρ))

/-- `kSt`. -/
def stE (M : MdE) (F : Fr1E) : StE := fun β lh ll ah al yh yl wh wl xh xl R =>
  .note (.rem "The start, for B in (0, 1]: a quotient p/q, from a table below R = 6.95 and from a continued fraction above.") <|
  .ite (.lt64 R (.f64 0x401bcccccccccccd)) (M β lh ll ah al yh yl xh xl) (F β ah al xh xl wh wl)

theorem stE_ev (b : Bool) {M : MdE} {F : Fr1E} (hM : MdEv b M) (hF : Fr1Ev b F) : StEv (stE M F) (kSt b) := by
  intro Γ β lh ll ah al yh yl wh wl xh xl R ρ
  unfold stE kSt stK
  rw [ev_note, ev_ite, ev_lt64, ev_f64, hM, hF, iteD (R.evalP rwPool ρ < d64 0x401bcccccccccccd)]
  split <;> rfl

end Mathri.Special.BetaincReg.F64
