/-
An operation with an operand that is not finite gives the same result in every mode: the special arms
of the programs of the directed modes are those of round-to-nearest.
-/
module

public import Mathri.Complex.Basic
public import Mathri.IR.Mode
public import Mathri.F64.Mode
public import Mathri.F64.Cvt
import FloatLib

@[expose] public section

namespace Mathri.Complex

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem inf_of {fmt : FloatFormat} {x y : Model fmt} (h : x.isFinite = false)
    (hn : Model.chooseNaN2 x y = none) : x.isInfinite = true := by
  have h1 := (Model.chooseNaN2_eq_none_iff x y).1 hn
  by_contra c
  have := Model.isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x h1.1
    (Bool.eq_false_of_not_eq_true c)
  rw [h] at this
  exact Bool.false_ne_true this

theorem model_mul_nf {fmt : FloatFormat} (m : Mode) (x y : Model fmt)
    (h : x.isFinite = false) : Model.mul x y m = Model.mul x y .nearest := by
  have d : Model.toDyadic? x = none := Model.toDyadic?_eq_none_of_isFinite_eq_false h
  cases m
  case nearest => rfl
  all_goals
    rw [show Model.mul x y .nearest = Model.Spec.mul x y from Model.Proof.mul_eq_spec x y]
    unfold Model.mul
    unfold Model.Internal.Directed.mul Model.Spec.mul
    simp only [Model.withNaNSelection, d]
    by_cases hn : Model.chooseNaN2 x y = none
    · have hi := inf_of h hn
      rw [dite_eq_left hn]
      simp only [hn, hi, ite_true, dite_true]
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hn
      rw [dite_eq_right hn]
      simp [ha]

theorem model_add_nf {fmt : FloatFormat} (m : Mode) (x y : Model fmt)
    (h : x.isFinite = false) : Model.add x y m = Model.add x y .nearest := by
  have d : Model.toDyadic? x = none := Model.toDyadic?_eq_none_of_isFinite_eq_false h
  cases m
  case nearest => rfl
  all_goals
    rw [show Model.add x y .nearest = Model.Spec.add x y from Model.Proof.add_eq_spec x y]
    unfold Model.add Model.Internal.Directed.add Model.Spec.add
    simp only [Model.withNaNSelection, d]
    by_cases hn : Model.chooseNaN2 x y = none
    · have hi := inf_of h hn
      rw [dite_eq_left hn]
      simp only [hn, hi, ite_true, dite_true]
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hn
      rw [dite_eq_right hn]
      simp [ha]

private theorem inf_of' {fmt : FloatFormat} {x y : Model fmt} (h : y.isFinite = false)
    (hn : Model.chooseNaN2 x y = none) : y.isInfinite = true := by
  have h1 := (Model.chooseNaN2_eq_none_iff x y).1 hn
  by_contra c
  have := Model.isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false y h1.2
    (Bool.eq_false_of_not_eq_true c)
  rw [h] at this
  exact Bool.false_ne_true this

private theorem model_add_nf' {fmt : FloatFormat} (m : Mode) (x y : Model fmt)
    (h : y.isFinite = false) : Model.add x y m = Model.add x y .nearest := by
  have d : Model.toDyadic? y = none := Model.toDyadic?_eq_none_of_isFinite_eq_false h
  cases m
  case nearest => rfl
  all_goals
    rw [show Model.add x y .nearest = Model.Spec.add x y from Model.Proof.add_eq_spec x y]
    unfold Model.add Model.Internal.Directed.add Model.Spec.add
    simp only [Model.withNaNSelection, d]
    by_cases hn : Model.chooseNaN2 x y = none
    · have hi := inf_of' h hn
      rw [dite_eq_left hn]
      simp only [hn, hi, ite_true, dite_true]
      cases x.toDyadic? <;> rfl
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hn
      rw [dite_eq_right hn]
      simp [ha]

private theorem model_sub_add {fmt : FloatFormat} (m : Mode) (x y : Model fmt) :
    Model.sub x y m = Model.add x (Model.neg y) m := by
  cases m
  case nearest =>
    rw [show Model.sub x y .nearest = Model.Spec.sub x y from Model.Proof.sub_eq_spec x y,
      show Model.add x (Model.neg y) .nearest = Model.Spec.add x (Model.neg y) from
        Model.Proof.add_eq_spec _ _]
    rfl
  all_goals rfl

theorem model_sub_nf {fmt : FloatFormat} (m : Mode) (x y : Model fmt)
    (h : x.isFinite = false) : Model.sub x y m = Model.sub x y .nearest := by
  rw [model_sub_add, model_sub_add, model_add_nf m x _ h]

/-! ## The operations of the programs -/

theorem mul64_nf (m : Mode) (a b : Binary64) (h : ¬ F64.Fin64 a) :
    ExecFloat.Binary.mul a b m = a * b := by
  change _ = ExecFloat.Binary.mul a b .nearest
  refine Configured.Family.toModel_injective ?_
  change ExecFloat.Binary.toModel (ExecFloat.Binary.mul a b m) =
    ExecFloat.Binary.toModel (ExecFloat.Binary.mul a b .nearest)
  rw [ExecFloat.Binary.toModel_mul, ExecFloat.Binary.toModel_mul]
  exact model_mul_nf m _ _ (Bool.eq_false_of_not_eq_true h)

theorem mul32_nf (m : Mode) (a b : Binary32) (h : ¬ F32.Fin32 a) :
    ExecFloat.Binary.mul a b m = a * b := by
  change _ = ExecFloat.Binary.mul a b .nearest
  refine Configured.Family.toModel_injective ?_
  change ExecFloat.Binary.toModel (ExecFloat.Binary.mul a b m) =
    ExecFloat.Binary.toModel (ExecFloat.Binary.mul a b .nearest)
  rw [ExecFloat.Binary.toModel_mul, ExecFloat.Binary.toModel_mul]
  exact model_mul_nf m _ _ (Bool.eq_false_of_not_eq_true h)

theorem sub32_nf (m : Mode) (a b : Binary32) (h : ¬ F32.Fin32 a) :
    ExecFloat.Binary.sub a b m = a - b := by
  have e : ExecFloat.Binary.sub a b .nearest = a - b := by
    have t := Exp.evalM_nearest (fun _ => ExecFloat.Binary.ofNatBits 0)
      (.sub (v# 0) (v# 1)) (.cons a (.cons b .nil))
    simp only [Exp.evalM, Exp.evalP] at t
    exact t
  rw [← e]
  refine Configured.Family.toModel_injective ?_
  change ExecFloat.Binary.toModel (ExecFloat.Binary.sub a b m) =
    ExecFloat.Binary.toModel (ExecFloat.Binary.sub a b .nearest)
  rw [ExecFloat.Binary.toModel_sub, ExecFloat.Binary.toModel_sub]
  exact model_sub_nf m _ _ (Bool.eq_false_of_not_eq_true h)

theorem sub64_nf (m : Mode) (a b : Binary64) (h : ¬ F64.Fin64 a) :
    ExecFloat.Binary.sub a b m = a - b := by
  have e : ExecFloat.Binary.sub a b .nearest = a - b := by
    have t := Exp.evalM_nearest (fun _ => ExecFloat.Binary.ofNatBits 0)
      (.sub64 (v# 0) (v# 1)) (.cons a (.cons b .nil))
    simp only [Exp.evalM, Exp.evalP] at t
    exact t
  rw [← e]
  refine Configured.Family.toModel_injective ?_
  change ExecFloat.Binary.toModel (ExecFloat.Binary.sub a b m) =
    ExecFloat.Binary.toModel (ExecFloat.Binary.sub a b .nearest)
  rw [ExecFloat.Binary.toModel_sub, ExecFloat.Binary.toModel_sub]
  exact model_sub_nf m _ _ (Bool.eq_false_of_not_eq_true h)

theorem sub32_nf' (m : Mode) (a b : Binary32) (h : ¬ F32.Fin32 b) :
    ExecFloat.Binary.sub a b m = a - b := by
  have e : ExecFloat.Binary.sub a b .nearest = a - b := by
    have t := Exp.evalM_nearest (fun _ => ExecFloat.Binary.ofNatBits 0)
      (.sub (v# 0) (v# 1)) (.cons a (.cons b .nil))
    simp only [Exp.evalM, Exp.evalP] at t
    exact t
  rw [← e]
  refine Configured.Family.toModel_injective ?_
  change ExecFloat.Binary.toModel (ExecFloat.Binary.sub a b m) =
    ExecFloat.Binary.toModel (ExecFloat.Binary.sub a b .nearest)
  rw [ExecFloat.Binary.toModel_sub, ExecFloat.Binary.toModel_sub, model_sub_add, model_sub_add]
  refine model_add_nf' m _ _ ?_
  have hb : (ExecFloat.Binary.toModel b).isFinite = false := Bool.eq_false_of_not_eq_true h
  rwa [Model.isFinite_neg]

theorem sub64_nf' (m : Mode) (a b : Binary64) (h : ¬ F64.Fin64 b) :
    ExecFloat.Binary.sub a b m = a - b := by
  have e : ExecFloat.Binary.sub a b .nearest = a - b := by
    have t := Exp.evalM_nearest (fun _ => ExecFloat.Binary.ofNatBits 0)
      (.sub64 (v# 0) (v# 1)) (.cons a (.cons b .nil))
    simp only [Exp.evalM, Exp.evalP] at t
    exact t
  rw [← e]
  refine Configured.Family.toModel_injective ?_
  change ExecFloat.Binary.toModel (ExecFloat.Binary.sub a b m) =
    ExecFloat.Binary.toModel (ExecFloat.Binary.sub a b .nearest)
  rw [ExecFloat.Binary.toModel_sub, ExecFloat.Binary.toModel_sub, model_sub_add, model_sub_add]
  refine model_add_nf' m _ _ ?_
  have hb : (ExecFloat.Binary.toModel b).isFinite = false := Bool.eq_false_of_not_eq_true h
  rwa [Model.isFinite_neg]

private theorem cast_nf {s d : FloatFormat} (m : Mode) (x : Model s) (h : x.isFinite = false) :
    Model.cast s d x m = Model.cast s d x .nearest := by
  cases hn : x.isNaN
  · have hi : x.isInfinite = true := by
      by_contra c
      have := Model.isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hn
        (Bool.eq_false_of_not_eq_true c)
      rw [h] at this
      exact Bool.false_ne_true this
    rw [Model.cast_of_isInfinite (dst := d) hi m, Model.cast_of_isInfinite (dst := d) hi .nearest]
  · rw [Model.cast_of_isNaN x hn m, Model.cast_of_isNaN x hn .nearest]

theorem rndM_nf (m : Mode) (a : Binary64) (h : ¬ F64.Fin64 a) : F64.rndM m a = F64.rndF a := by
  unfold F64.rndM
  exact congrArg _ (cast_nf m _ (Bool.eq_false_of_not_eq_true h))

theorem extM_nf (m : Mode) (a : Binary32) (h : ¬ F32.Fin32 a) : F64.extM m a = F64.extF a := by
  unfold F64.extM
  exact congrArg _ (cast_nf m _ (Bool.eq_false_of_not_eq_true h))

/-! ## Products with a zero

Their sign is that of the operands in every mode. -/

private theorem model_mul_zero {fmt : FloatFormat} (m : Mode) (x y : Model fmt) (hx : x.isFinite = true)
    (hy : y.isFinite = true) {e : Int} {sg : Bool} (hz : y.toDyadic? = some ⟨sg, 0, e⟩) :
    Model.mul x y m = Model.mul x y .nearest := by
  obtain ⟨dx, hd⟩ := Model.exists_toDyadic?_of_isFinite (x := x) hx
  have hn : Model.chooseNaN2 x y = none := (Model.chooseNaN2_eq_none_iff x y).2
    ⟨Model.isNaN_eq_false_of_isFinite_eq_true x hx, Model.isNaN_eq_false_of_isFinite_eq_true y hy⟩
  have ix := Model.isInfinite_eq_false_of_isFinite_eq_true x hx
  have iy := Model.isInfinite_eq_false_of_isFinite_eq_true y hy
  cases m
  case nearest => rfl
  all_goals
    rw [show Model.mul x y .nearest = Model.Spec.mul x y from Model.Proof.mul_eq_spec x y]
    unfold Model.mul Model.Internal.Directed.mul Model.Spec.mul
    have fy : Model.finiteDyadic y hy = ⟨sg, 0, e⟩ := Model.finiteDyadic_eq_of_toDyadic hy hz
    have fx : Model.finiteDyadic x hx = dx := Model.finiteDyadic_eq_of_toDyadic hx hd
    simp only [Model.withNaNSelection, hn, hd, hz, ix, iy, Bool.false_eq_true, dite_true, dite_false,
      fy, fx, Nat.mul_zero, beq_self_eq_true, Bool.or_true, ite_true,
      Model.Internal.Directed.roundDyadic_zero]

private theorem model_zero_mul {fmt : FloatFormat} (m : Mode) (x y : Model fmt) (hx : x.isFinite = true)
    (hy : y.isFinite = true) {e : Int} {sg : Bool} (hz : x.toDyadic? = some ⟨sg, 0, e⟩) :
    Model.mul x y m = Model.mul x y .nearest := by
  obtain ⟨dy, hd⟩ := Model.exists_toDyadic?_of_isFinite (x := y) hy
  have hn : Model.chooseNaN2 x y = none := (Model.chooseNaN2_eq_none_iff x y).2
    ⟨Model.isNaN_eq_false_of_isFinite_eq_true x hx, Model.isNaN_eq_false_of_isFinite_eq_true y hy⟩
  have ix := Model.isInfinite_eq_false_of_isFinite_eq_true x hx
  have iy := Model.isInfinite_eq_false_of_isFinite_eq_true y hy
  cases m
  case nearest => rfl
  all_goals
    rw [show Model.mul x y .nearest = Model.Spec.mul x y from Model.Proof.mul_eq_spec x y]
    unfold Model.mul Model.Internal.Directed.mul Model.Spec.mul
    have fx : Model.finiteDyadic x hx = ⟨sg, 0, e⟩ := Model.finiteDyadic_eq_of_toDyadic hx hz
    have fy : Model.finiteDyadic y hy = dy := Model.finiteDyadic_eq_of_toDyadic hy hd
    simp only [Model.withNaNSelection, hn, hd, hz, ix, iy, Bool.false_eq_true, dite_true, dite_false,
      fy, fx, Nat.zero_mul, beq_self_eq_true, Bool.true_or, ite_true,
      Model.Internal.Directed.roundDyadic_zero]

theorem mul64_zero (m : Mode) (a : Binary64) (ha : F64.Fin64 a) {z : Binary64}
    (hz : z = ExecFloat.Binary.ofNatBits 0 ∨ z = ExecFloat.Binary.ofNatBits 0x8000000000000000) :
    ExecFloat.Binary.mul a z m = a * z := by
  have e : ExecFloat.Binary.mul a z .nearest = a * z := rfl
  rw [← e]
  refine Configured.Family.toModel_injective ?_
  change ExecFloat.Binary.toModel (ExecFloat.Binary.mul a z m) =
    ExecFloat.Binary.toModel (ExecFloat.Binary.mul a z .nearest)
  rw [ExecFloat.Binary.toModel_mul, ExecFloat.Binary.toModel_mul]
  obtain ⟨sg, ex, fz, d⟩ : ∃ sg ex, (ExecFloat.Binary.toModel z).isFinite = true ∧
      (ExecFloat.Binary.toModel z).toDyadic? = some ⟨sg, 0, ex⟩ := by
    rcases hz with rfl | rfl
    · exact ⟨false, _, by decide +kernel, rfl⟩
    · exact ⟨true, _, by decide +kernel, rfl⟩
  exact model_mul_zero m _ _ ha fz d

theorem zero_mul64 (m : Mode) (a : Binary64) (ha : F64.Fin64 a) {z : Binary64}
    (hz : z = ExecFloat.Binary.ofNatBits 0 ∨ z = ExecFloat.Binary.ofNatBits 0x8000000000000000) :
    ExecFloat.Binary.mul z a m = z * a := by
  have e : ExecFloat.Binary.mul z a .nearest = z * a := rfl
  rw [← e]
  refine Configured.Family.toModel_injective ?_
  change ExecFloat.Binary.toModel (ExecFloat.Binary.mul z a m) =
    ExecFloat.Binary.toModel (ExecFloat.Binary.mul z a .nearest)
  rw [ExecFloat.Binary.toModel_mul, ExecFloat.Binary.toModel_mul]
  obtain ⟨sg, ex, fz, d⟩ : ∃ sg ex, (ExecFloat.Binary.toModel z).isFinite = true ∧
      (ExecFloat.Binary.toModel z).toDyadic? = some ⟨sg, 0, ex⟩ := by
    rcases hz with rfl | rfl
    · exact ⟨false, _, by decide +kernel, rfl⟩
    · exact ⟨true, _, by decide +kernel, rfl⟩
  exact model_zero_mul m _ _ fz ha d

end Mathri.Complex
