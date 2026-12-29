/-
`rel_entrf` and `kl_divf` around a kernel for finite `x, y > 0` (`shellIR`): the other inputs go to a
cold function (`coldIR`), which gives the results of `Mathri.Special.RelEntr.Ends32` (`shell_ends`).
-/
module

public import Mathri.Special.RelEntr.Spec
public import Mathri.Special.F32.Pair
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.RelEntr.F32

open Mathri.IR Mathri.F32 Mathri.F32.Pair Mathri.F32.XLog FloatLib.Floats

/-! ## The model -/

/-- The value of a word. -/
abbrev wv (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-- `x` is finite and positive: one comparison of its word. -/
def FinPos (x : Binary32) : Prop := (wd x - 1#32).toNat < (0x7f7fffff#32).toNat

instance (x : Binary32) : Decidable (FinPos x) := inferInstanceAs (Decidable (_ < _))

/-- The other inputs. -/
def cold (k : Bool) (x y : Binary32) : Binary32 :=
  if (0x7f800000#32).toNat < (wAbs x).toNat then wv 0x7fc00000#32
  else if (0x7f800000#32).toNat < (wAbs y).toNat then wv 0x7fc00000#32
  else if wAbs x = 0#32 then
    if (0x80000000#32).toNat < (wd y).toNat then wv 0x7f800000#32
    else if k then wv (wAbs y) else wv 0#32
  else if (0x80000000#32).toNat < (wd x).toNat then wv 0x7f800000#32
  else if wd y = 0x7f800000#32 then
    if wd x = 0x7f800000#32 then wv 0x7fc00000#32 else wv (if k then 0x7f800000#32 else 0xff800000#32)
  else wv 0x7f800000#32

/-- The whole function around the kernel `kr`. -/
def shell (k : Bool) (kr : Binary32 → Binary32 → Binary32) (x y : Binary32) : Binary32 :=
  if FinPos x then if FinPos y then kr x y else cold k x y else cold k x y

/-! ## The program -/

/-- `cold` on `[y, x]`. -/
def coldIR (k : Bool) : Exp [.f32, .f32] .f32 :=
  -- [ux, y, x]
  .let_ "ux" (.bits (v# 1))
  -- [uy, ux, y, x]
  (.let_ "uy" (.bits (v# 1))
  -- [ax, uy, ux, y, x]
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  -- [ay, ax, uy, ux, y, x]
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
    (.ite (.ult (.word 0x7f800000#32) (v# 1)) (.ofBits (.word 0x7fc00000#32))
    (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32))
    (.note (.rem (if k then "\nx = 0: y, or +inf for y < 0." else "\nx = 0: 0, or +inf for y < 0.")) <|
    .ite (.eq (v# 1) (.word 0#32))
      (.ite (.ult (.word 0x80000000#32) (v# 2)) (.ofBits (.word 0x7f800000#32))
        (if k then .ofBits (v# 0) else .ofBits (.word 0#32)))
    (.note (.rem "\nx < 0; then y = +inf, y <= 0 and x = +inf.") <|
    .ite (.ult (.word 0x80000000#32) (v# 3)) (.ofBits (.word 0x7f800000#32))
    (.ite (.eq (v# 2) (.word 0x7f800000#32))
      (.ite (.eq (v# 3) (.word 0x7f800000#32)) (.ofBits (.word 0x7fc00000#32))
        (.ofBits (.word (if k then 0x7f800000#32 else 0xff800000#32))))
      (.ofBits (.word 0x7f800000#32))))))))))

/-- The program around a kernel; `nm` begins the names of its C functions. -/
def shellIR (nm : String) (k : Bool) (kr : Exp [.f32, .f32] .f32) : Exp [.f32, .f32] .f32 :=
  let c : Exp [.f32, .f32] .f32 :=
    .note (.rem "\nZero, a negative argument, infinities and NaN.") <|
    .call (ps := [.f32, .f32]) (nm ++ "_cold") .cold (coldIR k) (.tcons (v# 1) (.tcons (v# 0) .tnil))
  .ite (.expect (.ult (.isub (.bits (v# 1)) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.ite (.expect (.ult (.isub (.bits (v# 0)) (.word 1#32)) (.word 0x7f7fffff#32)) true) kr c) c

private theorem coldIR_eval (k : Bool) (pool : Nat → Binary32) (x y : Binary32) :
    (coldIR k).evalP pool (.cons y (.cons x .nil)) = cold k x y := by
  unfold coldIR cold
  cases k <;> simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true, ite_false, Bool.false_eq_true]
    <;> rfl

theorem shellIR_eval (nm : String) (k : Bool) (kr : Exp [.f32, .f32] .f32) (pool : Nat → Binary32)
    (x y : Binary32) : (shellIR nm k kr).evalP pool (.cons y (.cons x .nil)) =
      shell k (fun x y => kr.evalP pool (.cons y (.cons x .nil))) x y := by
  unfold shellIR shell FinPos
  have hc : (Exp.call (ps := [.f32, .f32]) (nm ++ "_cold") .cold (coldIR k)
      (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP pool (Env.cons y (Env.cons x .nil)) = cold k x y :=
    coldIR_eval k pool x y
  simp only [Exp.evalP, Env.get, decide_eq_true_eq] at hc ⊢
  rw [hc]; rfl

/-! ## The other inputs -/

private theorem nan_nat {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    0x7f800000 < (wd x).toNat % 2 ^ 31 := by
  have := (nan_iff_wAbs x).1 h; rwa [wAbs_toNat, ← wd_toNat] at this

private theorem num_nat {x : Binary32} (h : ExecFloat.Binary.isNaN x = false) :
    (wd x).toNat % 2 ^ 31 ≤ 0x7f800000 := by
  rw [wd_toNat]; exact word_not_nan h

private theorem fin_nat {x : Binary32} (f : Fin32 x) : (wd x).toNat % 2 ^ 31 < 0x7f800000 := by
  rw [wd_toNat]; exact word_fin f

private theorem zero_nat {x : Binary32} (f : Fin32 x) (h : val x = 0) : (wd x).toNat % 2 ^ 31 = 0 := by
  rw [wd_toNat]; exact word_zero f h

private theorem pos_nat {x : Binary32} (h : Pos x) : 0 < (wd x).toNat ∧ (wd x).toNat ≤ 0x7f800000 := by
  rcases h with rfl | ⟨f, h⟩
  · decide
  · have h1 := fin_nat f
    obtain ⟨-, s2, -, s4⟩ := val_word_sign x f
    rw [← wd_toNat] at s2 s4
    have h2 : (wd x).toNat < 2 ^ 31 := by
      by_contra hc; exact absurd (s2 (not_lt.1 hc)) (not_le.2 h)
    have h3 : (wd x).toNat % 2 ^ 31 ≠ 0 := fun hc => h.ne' (s4 hc)
    omega

private theorem neg_nat {x : Binary32} (h : Neg x) : 0x80000000 < (wd x).toNat := by
  rcases h with rfl | ⟨f, h⟩
  · decide
  · obtain ⟨s1, -, -, s4⟩ := val_word_sign x f
    rw [← wd_toNat] at s1 s4
    have h2 : 2 ^ 31 ≤ (wd x).toNat := by
      by_contra hc; exact absurd (s1 (not_le.1 hc)) (not_le.2 h)
    have h3 : (wd x).toNat % 2 ^ 31 ≠ 0 := fun hc => h.ne (s4 hc)
    omega

/-- `FinPos` on the values. -/
theorem finPos_iff (x : Binary32) : FinPos x ↔ Fin32 x ∧ 0 < val x := by
  have lt := (wd x).isLt
  unfold FinPos
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  constructor
  · intro h
    have f : Fin32 x := fin_of_magword (by rw [← wd_toNat]; omega)
    obtain ⟨s1, -, s3, -⟩ := val_word_sign x f
    rw [← wd_toNat] at s1 s3
    exact ⟨f, lt_of_le_of_ne (s1 (by omega)) (Ne.symm (s3 (by omega)))⟩
  · rintro ⟨f, h⟩
    have h1 := pos_nat (.inr ⟨f, h⟩)
    have h2 := fin_nat f
    omega

/-- `cold` on the words as numbers. -/
private theorem cold_eq (k : Bool) (x y : Binary32) : cold k x y =
    if 0x7f800000 < (wd x).toNat % 2 ^ 31 then wv 0x7fc00000#32
    else if 0x7f800000 < (wd y).toNat % 2 ^ 31 then wv 0x7fc00000#32
    else if (wd x).toNat % 2 ^ 31 = 0 then
      if 0x80000000 < (wd y).toNat then inf32 else if k then ExecFloat.Binary.abs y else zero32
    else if 0x80000000 < (wd x).toNat then inf32
    else if (wd y).toNat = 0x7f800000 then
      if (wd x).toNat = 0x7f800000 then wv 0x7fc00000#32 else if k then inf32 else ninf32
    else inf32 := by
  have e : ∀ {a b : BitVec 32}, a = b ↔ a.toNat = b.toNat := fun {a b} => BitVec.toNat_inj.symm
  have ha : wv (wAbs y) = ExecFloat.Binary.abs y := by
    have : (wAbs y).toNat = ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs y) := (toNatBits_abs y).symm
    unfold wv; rw [this]; exact ExecFloat.Binary.ofNatBits_toNatBits _
  unfold cold
  simp only [e, wAbs_toNat, ← wd_toNat, ha]
  cases k <;> rfl

private theorem nan_wv : ExecFloat.Binary.isNaN (wv 0x7fc00000#32) = true := by decide

private theorem shell_cold {k : Bool} {kr : Binary32 → Binary32 → Binary32} {x y : Binary32}
    (h : ¬ ((Fin32 x ∧ 0 < val x) ∧ Fin32 y ∧ 0 < val y)) : shell k kr x y = cold k x y := by
  unfold shell
  split_ifs with h1 h2
  · exact absurd ⟨(finPos_iff x).1 h1, (finPos_iff y).1 h2⟩ h
  all_goals rfl

/-- The kernel is on finite `x, y > 0`. -/
theorem shell_main (k : Bool) (kr : Binary32 → Binary32 → Binary32) {x y : Binary32} (fx : Fin32 x)
    (fy : Fin32 y) (hx : 0 < val x) (hy : 0 < val y) : shell k kr x y = kr x y := by
  unfold shell
  rw [ite_eq_left ((finPos_iff x).2 ⟨fx, hx⟩), ite_eq_left ((finPos_iff y).2 ⟨fy, hy⟩)]

private theorem inf_nat : (wd inf32).toNat = 0x7f800000 := by decide

/-- **The other inputs.** -/
theorem shell_ends (k : Bool) (kr : Binary32 → Binary32 → Binary32) : Ends32 k (shell k kr) where
  nan x y h := by
    rw [shell_cold (fun h' => h.elim (nan_not_fin · h'.1.1) (nan_not_fin · h'.2.1)), cold_eq]
    rcases h with h | h
    · rw [ite_eq_left (nan_nat h)]; exact nan_wv
    · by_cases hx : 0x7f800000 < (wd x).toNat % 2 ^ 31
      · rw [ite_eq_left hx]; exact nan_wv
      · rw [ite_eq_right hx, ite_eq_left (nan_nat h)]; exact nan_wv
  zero x y fx hx hy := by
    rw [shell_cold (fun h' => h'.1.2.ne' hx), cold_eq]
    have h1 := zero_nat fx hx
    have h2 : (wd y).toNat % 2 ^ 31 ≤ 0x7f800000 ∧ ¬ 0x80000000 < (wd y).toNat := by
      rcases hy with rfl | ⟨fy, hy⟩
      · decide
      · refine ⟨(fin_nat fy).le, fun hc => ?_⟩
        obtain ⟨-, s2, s3, -⟩ := val_word_sign y fy
        rw [← wd_toNat] at s2 s3
        have := (wd y).isLt
        exact s3 (by omega) (le_antisymm (s2 (by omega)) hy)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1, ite_eq_right h2.2]
  neg x y nx ny h := by
    have h1 := num_nat nx
    have h2 := num_nat ny
    rw [shell_cold, cold_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rcases h with h | h
      · have := neg_nat h
        have lt := (wd x).isLt
        rw [ite_eq_right (by omega), ite_eq_left this]
      · have := neg_nat h
        rw [ite_eq_left this, ite_eq_right (by omega : ¬ (wd y).toNat = 0x7f800000)]
        split_ifs <;> rfl
    · rintro ⟨⟨fx, px⟩, fy, py⟩
      rcases h with h | h
      · have := neg_nat h; have := pos_nat (.inr ⟨fx, px⟩); omega
      · have := neg_nat h; have := pos_nat (.inr ⟨fy, py⟩); omega
  pole x y hx fy hy := by
    rw [shell_cold (fun h' => h'.2.2.ne' hy), cold_eq]
    have h1 := pos_nat hx
    have h2 := zero_nat fy hy
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  infx y fy hy := by
    rw [shell_cold (fun h' => absurd h'.1.1 (by decide)), cold_eq, inf_nat]
    have h2 := pos_nat (.inr ⟨fy, hy⟩)
    have h3 := fin_nat fy
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  infy x fx hx := by
    rw [shell_cold (fun h' => absurd h'.2.1 (by decide)), cold_eq, inf_nat]
    have h2 := pos_nat (.inr ⟨fx, hx⟩)
    have h3 := fin_nat fx
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, ite_eq_right (by omega)]
  both := by
    rw [shell_cold (fun h' => absurd h'.2.1 (by decide)), cold_eq, inf_nat]
    exact nan_wv

end Mathri.Special.RelEntr.F32
