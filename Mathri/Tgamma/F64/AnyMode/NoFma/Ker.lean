/-
What the program of the quick kernel of `tgamma` without FMA (`Mathri.Tgamma.F64.AnyMode.NoFma.kerIR`)
computes in a rounding mode: the model (`domM`, `kM`, `EM`) and `kerIR_evalM`.
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Fn
public import Mathri.Tgamma.F64.AnyMode.NoFma.Cell
public import Mathri.Tgamma.F64.AnyMode.NoFma.Div
public import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma Mathri.Tgamma FloatLib.Floats
open Mathri.Lgamma.F64.QuickData (tgT)

/-! ## The model -/

/-- The number of the cell. -/
noncomputable def jM (m : Mode) (x : Binary64) : BitVec 64 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add x (fw wM12) m)) -
    BitVec.ofNat 64 wJ) >>> 35

/-- `x` less the center of the cell. -/
noncomputable def zM (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub x (ExecFloat.Binary.sub
    (ExecFloat.Binary.ofNatBits (jM m x + BitVec.ofNat 64 (wQ47 - 51)).toNat) (fw wQ47) m) m

/-- The first factor of the divisor. -/
noncomputable def d1M (m : Mode) (x : Binary64) : Binary64 :=
  if (jM m x).toNat < 64 then x else fw 0x3ff0000000000000

/-- The second factor. -/
noncomputable def d2M (m : Mode) (x : Binary64) : Binary64 :=
  if (jM m x).toNat < 32 then ExecFloat.Binary.add x (fw 0x3ff0000000000000) m
  else fw 0x3ff0000000000000

/-- The divisor. -/
noncomputable def dM (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.mul (d1M m x) (d2M m x) m

/-- Where the kernel applies. -/
def domM (m : Mode) (x : Binary64) : Prop :=
  (jM m x).toNat < 128 ∧ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x4010000000000000#64).toNat ∧
    ExecFloat.Binary.abs (zM m x) < fw 0x3f90000000000000 ∧
    fw 0x3c30000000000000 < ExecFloat.Binary.abs (dM m x)

/-- The number of the row. -/
noncomputable def riM (m : Mode) (x : Binary64) : BitVec 32 := (qI (jM m x)).setWidth 32

/-- What the divisor lacks of `d₁·d₂`. -/
noncomputable def dlM (m : Mode) (x : Binary64) : Binary64 := dkPM m (d1M m x) (d2M m x) (dM m x)

/-- The cell. -/
noncomputable def chM (m : Mode) (x : Binary64) : Binary64 × Binary64 := qCellM m (row16 tgT 13 (riM m x)) (zM m x)

/-- The quotient. -/
noncomputable def qoM (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  qDivM m (chM m x).1 (chM m x).2 (dM m x) (dlM m x)

/-- The double-double of the kernel. -/
noncomputable def kM (m : Mode) (x : Binary64) : Binary64 × Binary64 := f2sM m (qoM m x).1 (qoM m x).2

/-- The width. -/
noncomputable def EM (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (fw ((row16 tgT 16 (riM m x)).getD 13 0)) (fw 0x4014000000000000) m

/-! ## The program computes the model -/

section

variable {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ)

theorem absD_evalM (a : Exp Γ .f64) :
    (absD a).evalM m pool ρ = ExecFloat.Binary.abs (a.evalM m pool ρ) := by
  have h := absD_eval (.var .zero : Exp [.f64] .f64) pool (.cons (a.evalM m pool ρ) .nil)
  simp only [absD, Exp.evalM, Exp.evalP, Env.get] at h ⊢
  exact h

theorem pdTPIR_evalM (a b p : Exp Γ .f64) :
    (pdTPIR true a b p).evalM m pool ρ =
      dkPM m (a.evalM m pool ρ) (b.evalM m pool ρ) (p.evalM m pool ρ) :=
  dkPCall_evalM m a b p pool ρ

-- the evaluations below are equal by unfolding the programs alone: never the arithmetic
attribute [local irreducible] ExecFloat.Binary.add ExecFloat.Binary.sub ExecFloat.Binary.mul
  ExecFloat.Binary.div ExecFloat.Binary.ofNatBits

theorem f2sIR_evalM (a b : Exp Γ .f64) :
    (f2sIR a b).evalM m pool ρ =
      ((f2sM m (a.evalM m pool ρ) (b.evalM m pool ρ)).1,
        (f2sM m (a.evalM m pool ρ) (b.evalM m pool ρ)).2, ()) := by
  simp only [f2sIR, f2sB, Exp.evalM, f2sM]
  rfl

theorem rowIR_evalM (T : List (BitVec 64)) (r : Exp Γ .u32) (i : BitVec 32) (k : ℕ) (hk : k < 16)
    (hn : r.noRnd = true) (hr : r.evalM m pool ρ = i <<< 4) :
    (rowIR T r k).evalM m pool ρ = fw ((row16 T 16 i).getD k 0) := by
  rw [Mathri.IR.Exp.evalM_of_noRnd m pool _ (show (rowIR T r k).noRnd = true by
    simpa [rowIR, Exp.noRnd] using hn)]
  rw [Mathri.IR.Exp.evalM_of_noRnd m pool _ hn] at hr
  exact rowIR_eval T r i k hk pool ρ hr

theorem qCellIR_evalM (name : String) (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32)
    (i : BitVec 32) (hr : r.evalM m pool ρ = i <<< 4) :
    (qCellIR true name T z r).evalM m pool ρ =
      ((qCellM m (row16 T 13 i) (z.evalM m pool ρ)).1,
        (qCellM m (row16 T 13 i) (z.evalM m pool ρ)).2, ()) := by
  simp only [qCellIR, Exp.evalM]
  rw [hr]
  rfl

theorem qDivIR_evalM (h l D Dl : Exp Γ .f64) :
    (qDivIR true h l D Dl).evalM m pool ρ =
      ((qDivM m (h.evalM m pool ρ) (l.evalM m pool ρ) (D.evalM m pool ρ) (Dl.evalM m pool ρ)).1,
        (qDivM m (h.evalM m pool ρ) (l.evalM m pool ρ) (D.evalM m pool ρ) (Dl.evalM m pool ρ)).2,
        ()) := by
  simp only [qDivIR, qDivB, pdMAIR, Exp.evalM]
  rfl

end

private theorem step {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (hb : P b)
    (ha : c → P a) : P (if c then a else b) := by
  split_ifs with h
  exacts [ha h, hb]

theorem kerIR_evalM {τ : Ty} (e : Exp ECtx τ) (no : (Γ : List Ty) → Exp Γ τ) (m : Mode)
    (pool : Nat → Binary32) (x : Binary64) (v : τ.denote)
    (hno : ∀ (Γ : List Ty) (ρ : Env Γ), (no Γ).evalM m pool ρ = v) :
    (kerIR e no).evalM m pool (.cons x .nil) = v ∨
      (domM m x ∧ ∃ ρ, (kerIR e no).evalM m pool (.cons x .nil) =
        e.evalM m pool (.cons (EM m x) (.cons (kM m x).2 (.cons (kM m x).1 ρ)))) := by
  suffices h : ∀ t, t = (kerIR e no).evalM m pool (.cons x .nil) →
      t = v ∨ (domM m x ∧ ∃ ρ, t =
        e.evalM m pool (.cons (EM m x) (.cons (kM m x).2 (.cons (kM m x).1 ρ)))) from h _ rfl
  intro t ht
  simp only [kerIR, Exp.evalM, Env.get, hno, absD_evalM] at ht
  revert ht
  refine step (P := fun w => t = w → _) (fun h => .inl h) fun h1 => ?_
  refine step (P := fun w => t = w → _) (fun h => .inl h) fun h2 ht => ?_
  have j128 : (jM m x).toNat < 128 := of_decide_eq_true h1
  have and3 : ∀ a b c : Bool, (if a = true then (if b = true then c else false) else false) = true →
      a = true ∧ b = true ∧ c = true := by decide
  have d : domM m x := by
    obtain ⟨a, b, c⟩ := and3 _ _ _ h2
    refine ⟨j128, of_decide_eq_true c, of_decide_eq_true a, ?_⟩
    have b' := of_decide_eq_true b
    have j64 : (64#64).toNat = 64 := rfl
    have j32 : (32#64).toNat = 32 := rfl
    simp only [decide_eq_true_eq, j64, j32] at b'
    exact b'
  refine .inr ⟨d, ?_⟩
  refine ⟨?_, ?_⟩
  rotate_left
  refine ht.trans ?_
  refine congrArg (fun ρ => Exp.evalM m pool e ρ) ?_
  rw [f2sIR_evalM, qDivIR_evalM, qCellIR_evalM (m := m) (pool := pool) (i := riM m x) (hr := by simp only [Exp.evalM, Env.get, decide_eq_true_eq]; rfl)]
  have j64 : (64#64).toNat = 64 := rfl
  have j32 : (32#64).toNat = 32 := rfl
  simp only [Exp.evalM, Env.get, Env.pushT, pdTPIR_evalM, decide_eq_true_eq, j64, j32]
  refine congrArg₂ (fun a b => Env.cons (t := Ty.f64) a b) ?hE ?rest
  case hE =>
    refine congrArg (fun a => ExecFloat.Binary.mul a (fw 0x4014000000000000) m) ?_
    exact rowIR_evalM (m := m) (pool := pool) (T := tgT) (i := riM m x) (k := 13) (hk := by norm_num)
      (hn := by rfl) (hr := by
        simp only [Exp.evalM]
        rfl) ..
  case rest => exact rfl

end Mathri.Tgamma.F64.AnyMode.NoFma
