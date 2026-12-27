/-
What the parts of the programs of `Mathri.Log1p.F64.AnyMode.NoFma.Fn` compute in a mode.
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Fn
public import Mathri.Log.F64.AnyMode.NoFma.Spec

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN Mathri.NoFma FloatLib.Floats

set_option maxRecDepth 20000

/-! ## The values -/

/-- `t` of the small arm. -/
noncomputable def smT (A : LPN) (m : Mode) (x : Binary64) : Binary64 :=
  if A.e then x else ExecFloat.Binary.mul (hi x 27) (d64 A.N.c0h) m

/-- `a` of the small arm. -/
noncomputable def smA (A : LPN) (m : Mode) (x : Binary64) : Binary64 :=
  if A.e then d64 0
  else ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (hi x 27) m) (d64 A.N.c0h) m)
    (ExecFloat.Binary.mul x (d64 A.N.c0l) m) m

/-- `1`, or `0` from `2^900` on. -/
def bigOne (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wHuge.toNat
  then d64 wOne64 else d64 0

/-- `u`. -/
noncomputable def bigU (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.add x (bigOne x) m

/-- `c`. -/
noncomputable def bigC (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3ff0000000000000#64).toNat then
    ExecFloat.Binary.sub x (ExecFloat.Binary.sub (bigU m x) (bigOne x) m) m
  else ExecFloat.Binary.sub (bigOne x) (ExecFloat.Binary.sub (bigU m x) x m) m

/-- `a` of the big arm: the kernel's on `u`, plus `c/u` in base `b`. -/
noncomputable def bigA (A : LPN) (m : Mode) (x : Binary64) : Binary64 :=
  let d := ExecFloat.Binary.div (bigC m x) (bigU m x) m
  ExecFloat.Binary.add (lnaA m A.e A.P A.N (bigU m x))
    (if A.e then d else ExecFloat.Binary.mul d (d64 A.P.c0h) m) m

/-! ## The parts -/

private theorem hi27_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64)
    (ρ : Env Γ) : (hi27IR a).evalM m pool ρ = hi (a.evalM m pool ρ) 27 :=
  hi27IR_eval (Γ := [.f64]) (v# 0) pool (.cons (a.evalM m pool ρ) .nil)

private theorem ite_evalM' (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (c : Prop)
    [Decidable c] (a b : Exp Γ .f64) (ρ : Env Γ) :
    (if c then a else b).evalM m pool ρ = if c then a.evalM m pool ρ else b.evalM m pool ρ := by
  split_ifs <;> rfl

theorem tailIR_evalM (m : Mode) (pool : Nat → Binary32) (P : LFWords) {Γ : List Ty} {τ : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ)
    (v s t a : Binary64) (ρ : Env Γ) :
    (tailIR P body).evalM m pool (.cons a (.cons t (.cons s (.cons v ρ)))) = body.evalM m pool
      (.cons (lnaLw m P v s t a) (.cons (ExecFloat.Binary.mul v v m) (.cons (lnaHi m s t)
        (.cons a (.cons t (.cons s (.cons v ρ))))))) := by
  simp only [tailIR, Exp.evalM, Env.get]
  rfl

theorem smallIR_evalM (m : Mode) (pool : Nat → Binary32) (A : LPN) {Γ : List Ty} {τ : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ)
    (x : Binary64) (ρ : Env Γ) :
    (smallIR A body).evalM m pool (.cons x ρ) = body.evalM m pool
      (.cons (lnaLw m A.P x (d64 0) (smT A m x) (smA A m x)) (.cons (ExecFloat.Binary.mul x x m)
        (.cons (lnaHi m (d64 0) (smT A m x)) (.cons (smA A m x) (.cons (smT A m x) (.cons (d64 0)
          (.cons x (.cons (smA A m x) (.cons (smT A m x) (.cons x ρ)))))))))) := by
  unfold smallIR smT smA
  cases h : A.e <;>
    simp only [Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte, hi27_evalM, d64] <;>
    exact tailIR_evalM m pool A.P body x _ _ _ _

theorem frontIR_evalM (m : Mode) (pool : Nat → Binary32) (A : LPN) {Γ : List Ty} {τ : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 ::
      .u64 :: .u64 :: .f64 :: .f64 :: Γ) τ) (u d : Binary64) (ρ : Env Γ) :
    (frontIR A body).evalM m pool (.cons u (.cons d ρ)) = body.evalM m pool
      (.cons (lnaT m A.e A.P A.N u) (.cons (lnaS m A.P u) (.cons (lnaV m A.P u) (.cons (lnaLo m A.P u)
        (.cons (lnaKf m u) (.cons (l64Tab A.P.R (lfI u)) (.cons (hi (lfZ u) 27) (.cons (lfZ u)
          (.cons (lfI u) (.cons (lfK u) (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) + wAdd)
            (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u)) (.cons u (.cons d ρ)))))))))))))) := by
  simp only [frontIR, Exp.evalM, l64TabIR, hi27_evalM, ite_evalM', Env.get]
  rfl

theorem bigTailIR_evalM (m : Mode) (pool : Nat → Binary32) (A : LPN) {Γ : List Ty} {τ : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: Γ) τ) (x : Binary64) (ρ : Env Γ) :
    (bigTailIR A body).evalM m pool (.cons (bigC m x) (.cons (bigU m x) (.cons (bigOne x)
          (.cons x ρ)))) =
        body.evalM m pool
          (.cons (lnaLw m A.P (lnaV m A.P (bigU m x)) (lnaS m A.P (bigU m x)) (lnaT m A.e A.P A.N (bigU m x)) (bigA A m x))
          (.cons (ExecFloat.Binary.mul (lnaV m A.P (bigU m x)) (lnaV m A.P (bigU m x)) m)
          (.cons (lnaHi m (lnaS m A.P (bigU m x)) (lnaT m A.e A.P A.N (bigU m x)))
          (.cons (bigA A m x)
          (.cons (lnaT m A.e A.P A.N (bigU m x))
          (.cons (lnaS m A.P (bigU m x))
          (.cons (lnaV m A.P (bigU m x))
          (.cons (lnaLo m A.P (bigU m x))
          (.cons (lnaKf m (bigU m x))
          (.cons (l64Tab A.P.R (lfI (bigU m x)))
          (.cons (hi (lfZ (bigU m x)) 27)
          (.cons (lfZ (bigU m x))
          (.cons (lfI (bigU m x))
          (.cons (lfK (bigU m x))
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bigU m x)) + wAdd)
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bigU m x)))
          (.cons (bigU m x)
          (.cons (ExecFloat.Binary.div (bigC m x) (bigU m x) m)
          (.cons (ExecFloat.Binary.div (bigC m x) (bigU m x) m)
          (.cons (bigC m x)
          (.cons (bigU m x)
          (.cons (bigOne x)
          (.cons x
          ρ))))))))))))))))))))))) := by
  unfold bigTailIR bigA
  have h13 : ∀ a b : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 ::
      .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64,
      ∀ ρ, (if A.e then a else b).evalM m pool ρ = if A.e then a.evalM m pool ρ else b.evalM m pool ρ :=
    fun a b ρ => ite_evalM' m pool _ a b ρ
  simp only [Exp.evalM, Env.get, frontIR_evalM]
  cases h : A.e <;>
    simp only [Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte, hi27_evalM, lnaA, lnaT] <;>
    exact tailIR_evalM m pool A.P body _ _ _ _ _

/-- The word `2^200`. -/
theorem wLpUp_spec : Fin64 (d64 wLpUp) ∧ val (d64 wLpUp) = 2 ^ 200 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLpUp) (q := 2 ^ 200) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; rfl⟩

/-- The word `2^-200`. -/
theorem wLpDown_spec : Fin64 (d64 wLpDown) ∧ val (d64 wLpDown) = 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLpDown) (q := 1 / 2 ^ 200) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; rfl⟩

end Mathri.Log1p.AnyMode.NoFma
