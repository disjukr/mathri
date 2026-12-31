/-
`mathri_agmf_p0_any` (`anyFn`): `agmf` within an ulp in every rounding mode, without FMA and with
no axiom, which `mathri_agmf_p0` runs outside round-to-nearest: the program of the name in
binary64 in the caller's mode (`Mathri.Special.Agm.it_okM`), with its last rounding to nearest on
the words (`Mathri.Special.F32.lastIR`).
-/
module

public import Mathri.Special.Agm.Promise
public import Mathri.Special.Agm.F32.P0.Gen
public import Mathri.Special.Agm.F32.Spec
public import Mathri.Special.Agm.Mode
public import Mathri.Registry.Base
public import Mathri.Special.F32.AnyLast
public import Mathri.IR.Mode
import Mathri.Special.F32.Via64
import Mathri.F32.Ops

@[expose] public section

set_option exponentiation.threshold 700

namespace Mathri.Special.Agm.F32.P0.Any

open Mathri.IR Mathri.F32 Mathri.Real Mathri.Special.Agm FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.F32 (lastIR lastIR_evalM lastM lastM_fin lastM_nan lastM_inf lastM_zero
  extM_inf extM_ninf extM_nan)

/-- The program, on `[y, x]`. -/
def anyIR : Exp [.f32, .f32] .f32 :=
  .note (.rem "agm in binary64 in the current mode, rounded to nearest on the words.") <|
  .let_ "y" (.ext (v# 1)) (.let_ "x" (.ext (v# 1))
    (.let_ "r" (shellIR (clampIR (itIR false 9) (v# 2) (v# 1))) lastIR))

def anyFn : Fn2 := ⟨"mathri_agmf_p0_any", anyIR⟩

/-- The kernel's binary64 value in the mode `m`. -/
noncomputable def kerZ (m : IR.Mode) (X Y : Binary64) : Binary64 := clampV (itM m 9 X Y) X Y

noncomputable def anyF (m : IR.Mode) (x y : Binary32) : Binary32 :=
  lastM m (shellV (kerZ m) (F64.extM m x) (F64.extM m y))

private theorem shellIR_evalM (m : IR.Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (K : Exp (.f64 :: .f64 :: Γ) .f64) (x y : Binary64) (ρ : Env Γ)
    (k : Binary64 → Binary64 → Binary64)
    (h : K.evalM m pool (.cons y (.cons x ρ)) = k x y) :
    (shellIR K).evalM m pool (.cons y (.cons x ρ)) = shellV k x y := by
  unfold shellIR shellV endIR endV nan64
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, h]
  rfl

private theorem clampIR_evalM (m : IR.Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (X Y : Binary64) (ρ : Env Γ) :
    (clampIR (itIR false 9) (v# 2) (v# 1)).evalM m pool (.cons Y (.cons X ρ)) =
      kerZ m X Y := by
  unfold clampIR kerZ clampV minV maxV
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, itIR_evalM]

theorem anyFn_runM (m : IR.Mode) (x y : Binary32) : anyFn.runM m x y = anyF m x y := by
  have h := shellIR_evalM m (fun w => ExecFloat.Binary.ofNatBits w)
    (Γ := [.f32, .f32]) (clampIR (itIR false 9) (v# 2) (v# 1)) (F64.extM m x) (F64.extM m y)
    (.cons y (.cons x .nil)) (kerZ m) (clampIR_evalM m _ _ _ _)
  unfold anyFn Fn2.runM anyIR anyF
  simp only [Exp.evalM, Env.get, lastIR_evalM]
  exact congrArg (lastM m) h

/-- The kernel on binary32 values. -/
private theorem ker_ok (m : IR.Mode) {x y : Binary64} (fx : F64.Fin64 x) (fy : F64.Fin64 y)
    (hx : 1 / 2 ^ 149 ≤ F64.val x ∧ F64.val x ≤ 2 ^ 128)
    (hy : 1 / 2 ^ 149 ≤ F64.val y ∧ F64.val y ≤ 2 ^ 128) :
    F64.Fin64 (kerZ m x y) ∧ |F64.val (kerZ m x y) - agmR (F64.val x) (F64.val y)| ≤
      1 / 2 ^ 29 * agmR (F64.val x) (F64.val y) ∧
      F64.val (kerZ m x y) ≤ max (F64.val x) (F64.val y) := by
  have p : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  have px := p.trans_le hx.1
  have py := p.trans_le hy.1
  have e1 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
  have e2 : (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 := by norm_num
  have e3 : (2 : ℝ) ^ 277 * (1 / 2 ^ 149) = 2 ^ 128 := by
    rw [mul_one_div, div_eq_iff (by positivity), ← pow_add]
  have q : ∀ {a b : ℝ}, a ≤ 2 ^ 128 → 1 / 2 ^ 149 ≤ b → a ≤ 2 ^ 277 * b := fun ha hb =>
    (ha.trans e3.symm.le).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  obtain ⟨f, h⟩ := it_okM (m := m) (τ := 1 / 2 ^ 30) (by positivity) (by norm_num) ch32 (2 ^ 277)
    149 128 x y (by simp [ch32]) ch32_ok (by simp [ch32, Lim]) (by norm_num) (by norm_num)
    ⟨fx, by rw [e1]; exact hx.1, by rw [e2]; exact hx.2⟩
    ⟨fy, by rw [e1]; exact hy.1, by rw [e2]; exact hy.2⟩
    (q hx.2 hy.1) (q hy.2 hx.1)
  obtain ⟨g, k, mm⟩ := clamp_ok f fx fy (agmR_le_max px.le py.le)
  refine ⟨g, k.trans (h.trans (mul_le_mul_of_nonneg_right ?_ (NNReal.coe_nonneg _))), mm⟩
  simp only [ch32, List.length_cons, List.length_nil, Special.Agm.stepM]
  norm_num

/-- **`agmf` within an ulp** in every mode. -/
theorem anyFn_spec (m : IR.Mode) : AgmSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext₂ fun x y => anyFn_runM m x y]
  obtain ⟨e1, e2, e3, e4⟩ := shell_ends (kerZ m)
  have i1 : F64.extM m inf32 = FloatLib.Floats.ExecFloat.Binary.ofNatBits 0x7ff0000000000000 :=
    extM_inf m
  have i1' : F64.extM m inf32 = F64.inf64 := i1
  have i2 : F64.extM m ninf32 = F64.ninf64 := extM_ninf m
  have hbad : ∀ {x : Binary32}, Bad32 x → Bad64 (F64.extM m x) := by
    rintro x (⟨f, h⟩ | rfl | h)
    · obtain ⟨g, v⟩ := F64.extM_spec m f
      exact .inl ⟨g, by rw [v]; exact h⟩
    · exact .inr (.inl i2)
    · exact .inr (.inr (extM_nan m h))
  have nanv : ∀ v : Binary64, ExecFloat.Binary.isNaN v = true →
      ExecFloat.Binary.isNaN (lastM m v) = true := fun v h => lastM_nan m h
  refine ⟨fun x y fx fy hx hy => ?_, fun x y fx fy hx hy h => ?_, fun x y h => ?_,
    fun x y h => ?_, fun x y h => ?_⟩
  · obtain ⟨gx, vx⟩ := F64.extM_spec m fx
    obtain ⟨gy, vy⟩ := F64.extM_spec m fy
    have bx := abs_bounds32 fx hx.ne'
    have bY := abs_bounds32 fy hy.ne'
    rw [abs_of_pos hx] at bx
    rw [abs_of_pos hy] at bY
    obtain ⟨f, k, mm⟩ := ker_ok m gx gy (by rw [vx]; exact bx) (by rw [vy]; exact bY)
    unfold anyF
    rw [shell_pos _ gx gy (by rw [vx]; exact hx) (by rw [vy]; exact hy), zpow_zero, one_mul,
      lastM_fin m f]
    rw [vx, vy] at k mm
    have hF : 0 ≤ agmR (val x) (val y) := NNReal.coe_nonneg _
    have mx := (le_abs_self _).trans
      (Model.abs_toReal_le_posMaxFinite_of_isFinite _ fx)
    have my := (le_abs_self _).trans
      (Model.abs_toReal_le_posMaxFinite_of_isFinite _ fy)
    have hm := mm.trans (max_le mx my)
    refine Special.F32.rndW_faithful_max f ?_ ?_
    · rw [abs_of_nonneg (by linarith only [(abs_le.1 k).1, hF]), ← posMax_eq]; exact hm
    · rw [abs_of_nonneg hF]
      linarith only [k, hF]
  · obtain ⟨gx, vx⟩ := F64.extM_spec m fx
    obtain ⟨gy, vy⟩ := F64.extM_spec m fy
    unfold anyF
    rw [e1 _ _ gx gy (by rw [vx]; exact hx) (by rw [vy]; exact hy) (by rw [vx, vy]; exact h)]
    exact lastM_zero m
  · unfold anyF
    rw [e2 _ _ ?_]
    · exact lastM_inf m
    rcases h with ⟨rfl, rfl | ⟨f, h⟩⟩ | ⟨rfl, f, h⟩
    · exact .inl ⟨i1', .inl i1'⟩
    · obtain ⟨g, v⟩ := F64.extM_spec m f
      exact .inl ⟨i1', .inr ⟨g, by rw [v]; exact h⟩⟩
    · obtain ⟨g, v⟩ := F64.extM_spec m f
      exact .inr ⟨i1', g, by rw [v]; exact h⟩
  · refine nanv _ (e3 _ _ ?_)
    rcases h with ⟨rfl, f, h⟩ | ⟨rfl, f, h⟩ <;> obtain ⟨g, v⟩ := F64.extM_spec m f
    · exact .inl ⟨i1', g, by rw [v]; exact h⟩
    · exact .inr ⟨i1', g, by rw [v]; exact h⟩
  · exact nanv _ (e4 _ _ (h.imp hbad hbad))

/-! ## The registrations -/

open Mathri.Registry

def certified : CertifiedAgmf :=
  ⟨anyFn, 0, "Mathri.Special.Agm.F32.P0.Any.certified",
    (funext₂ anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest⟩

def alt : AnyMode32Of2 where
  F := Agm.agmf
  onRun f a := match a with
    | .cr => False
    | .p n => AgmSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Agm.ofAgmf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Agm.F32.P0.Any.anyFn_spec"

/-- `mathri_agmf_p0`, `alt` outside round-to-nearest. -/
def altP0 : AltMode32Of2 :=
  alt.alt (Agm.ofAgmf Gen.certified) rfl "Mathri.Special.Agm.F32.P0.Any.altP0"

end Mathri.Special.Agm.F32.P0.Any
