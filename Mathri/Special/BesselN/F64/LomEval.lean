/-
The value of `lomB`: `lom_spec`, the promise of `J_n` and `Y_n` by Lommel's formula, `2 ≤ n ≤ 15`, from `XJ n/16` (`XY n/16`) to `55/2`.
-/
module

public import Mathri.Special.BesselN.F64.LomFn
import Mathri.Special.BesselJ.F64.Fn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Poly Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
open Mathri.IR.SL (word Ctx)
open Mathri.Special.Expint.F64 (bw)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

private theorem ker_ok (b : Bool) : kerOk 6 lomLd (lomK b) = true := by cases b <;> decide +kernel

private theorem ld_eq (n : ℕ) : ldW lomLd (BitVec.ofNat 32 n - 2#32) = (List.ofFn fun k : Fin 8 => word (lomWd n k)) ++ List.ofFn fun k : Fin 8 => word (lomWd n (8 + k)) := rfl

/-- 2 for an odd `n`, else 0. -/
def oV (n : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (((BitVec.ofNat 32 n &&& 1#32).setWidth 64) <<< 62).toNat

private theorem o_iff : ∀ n < 16, (word 0 < oV n ↔ loO n = 0) := by decide +kernel

/-- `lomK` on the pairs of the rows. -/
theorem lomE_eval (b : Bool) {n : ℕ} {ρ : Env (Ctx [.u32] 6)} {x : Binary64} {f1 f0 : Binary64 × Binary64} (hi : ixV 6 ρ = BitVec.ofNat 32 n - 2#32)
    (hρ : SL.vals 6 ρ = [x, f1.1, f1.2, f0.1, f0.2, oV n].reverse) :
    let i := recD b x
    let t := nrmD (pmul b i i)
    let s := lomV b f1 f0 (polD b (List.ofFn fun k : Fin 8 => word (lomWd n k)) t) (polD b (List.ofFn fun k : Fin 8 => word (lomWd n (8 + k))) t) i (word 0 < oV n)
    (kerE1 6 lomLd (lomK b)).evalP rw32 ρ = s.1 + s.2 := by
  intro i t s
  obtain ⟨r, hr, e⟩ := kerE1_eval (ker_ok b) rfl (as := [x, f1.1, f1.2, f0.1, f0.2, oV n]) rfl hρ (P := fun r => r = [s.1 + s.2]) fun g ts h1 h2 => by
    have k := lomK_w (g := g) b (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5) ts
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl] at h1
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := h1
    rw [h2, hi, ld_eq, g0, g1, g2, g3, g4, g5] at k
    exact k
  rw [e, hr]; rfl

theorem bitE_eval {Γ : List Ty} (m : Exp Γ .u32) (i : ℕ) (ρ : Env Γ) : (bitE m i).evalP rw32 ρ =
    ExecFloat.Binary.ofNatBits ((((if i = 0 then m.evalP rw32 ρ else (m.evalP rw32 ρ : BitVec 32) >>> i : BitVec 32) &&& 1#32).setWidth 64) <<< 62).toNat := by
  unfold bitE; split_ifs <;> rfl

/-- The last call of `lomB`, on `[g1, f1, g0, f0, r, x1, ux, x, m]`. -/
private theorem call_eval (b : Bool) (n : ℕ) (x x' : Binary64) (f1 f0 : Binary64 × Binary64) (r : BitVec 32) (u : BitVec 64) (nm : String) (h : Inline) (p : List String) :
    let i := recD b x
    let t := nrmD (pmul b i i)
    let s := lomV b f1 f0 (polD b (List.ofFn fun k : Fin 8 => word (lomWd n k)) t) (polD b (List.ofFn fun k : Fin 8 => word (lomWd n (8 + k))) t) i (word 0 < oV n)
    (Exp.call (Γ := [.f64, .f64, .f64, .f64, .u32, .f64, .u64, .f64, .u32]) (ps := [.u32, .f64, .f64, .f64, .f64, .f64, .f64]) nm h (kerE1 6 lomLd (lomK b))
      (.tcons (.isub (v# 8) (.word 2#32)) (.tcons (v# 7) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 3) (.tcons (v# 2) (.tcons (bitE (v# 8) 0) .tnil))))))) p).evalP rw32
      (.cons f1.2 (.cons f1.1 (.cons f0.2 (.cons f0.1 (.cons (t := .u32) r (.cons x' (.cons (t := .u64) u (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil))))))))) =
      s.1 + s.2 := by
  intro i t s
  refine (call_ev (ps := [.u32, .f64, .f64, .f64, .f64, .f64, .f64]) _ _ _ _ _ _).trans ?_
  have e := lomE_eval b (n := n) (x := x) (f1 := f1) (f0 := f0)
    (ρ := .cons (oV n) (.cons f0.2 (.cons f0.1 (.cons f1.2 (.cons f1.1 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n - 2#32) .nil))))))) rfl rfl
  refine Eq.trans (congrArg (fun ρ : Env (Ctx [.u32] 6) => (kerE1 6 lomLd (lomK b)).evalP rw32 ρ) ?_) e
  exact congrArg (fun v : Binary64 => (Env.cons (t := .f64) v (.cons f0.2 (.cons f0.1 (.cons f1.2 (.cons f1.1 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n - 2#32) .nil)))))) : Env (Ctx [.u32] 6)))
    ((bitE_eval (Γ := [.f64, .f64, .f64, .f64, .u32, .f64, .u64, .f64, .u32]) (v# 8) 0 _).trans rfl)

private theorem len (T : List (BitVec 64)) (h : (T.length == 2048) = true) : T.length = 2048 := beq_iff_eq.1 h

theorem lomJ_eval (b : Bool) (n : ℕ) (x : Binary64) :
    let i := recD b x
    let t := nrmD (pmul b i i)
    let j := (ixJ b x).toNat % 128
    let s := lomV b (rowV b Data.J1T j x) (rowV b Data.J0T j x)
      (polD b (List.ofFn fun k : Fin 8 => word (lomWd n k)) t) (polD b (List.ofFn fun k : Fin 8 => word (lomWd n (8 + k))) t) i (word 0 < oV n)
    (lomB b false).evalP rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil)) = s.1 + s.2 := by
  intro i t j s
  unfold lomB
  rw [let_ev, let_ev, let_ev, note_ev]
  have e : ∀ (x' : Binary64) (u : BitVec 64) (ρ : Env [.f64, .u32]), (if false = true then ixYIR b else ixJIR b (v# 0)).evalP rw32
      (.cons x' (.cons (t := .u64) u ρ)) = ixJ b x' := fun x' u ρ => ixJIR_eval b _ _
  rw [e]
  refine (unp_ev (p := rowV b Data.J0T j x) _ _ _ _ (by rw [ite_eq_right Bool.false_ne_true]; exact rowCall_eval _ b _ (len _ (by decide +kernel)) _ _ _)).trans ?_
  refine (unp_ev (p := rowV b Data.J1T j x) _ _ _ _ (by rw [ite_eq_right Bool.false_ne_true]; exact rowCall_eval _ b _ (len _ (by decide +kernel)) _ _ _)).trans ?_
  refine (note_ev _ _).trans ?_
  exact call_eval b n x x (rowV b Data.J1T j x) (rowV b Data.J0T j x) (ixJ b x) (bw x) _ _ _

theorem lomY_eval (b : Bool) (n : ℕ) (x : Binary64) :
    let i := recD b x
    let t := nrmD (pmul b i i)
    let j := (ixY b (bw x) x).toNat % 128
    let s := lomV b (rowV b Data.Y1T j x) (rowV b Data.Y0T j x)
      (polD b (List.ofFn fun k : Fin 8 => word (lomWd n k)) t) (polD b (List.ofFn fun k : Fin 8 => word (lomWd n (8 + k))) t) i (word 0 < oV n)
    (lomB b true).evalP rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil)) = s.1 + s.2 := by
  intro i t j s
  unfold lomB
  rw [let_ev, let_ev, let_ev, note_ev]
  have e : ∀ (x' : Binary64) (u : BitVec 64) (ρ : Env [.f64, .u32]), (if true = true then ixYIR b else ixJIR b (v# 0)).evalP rw32
      (.cons x' (.cons (t := .u64) u ρ)) = ixY b u x' := fun x' u ρ => ixYIR_eval b _ _ _
  rw [e]
  refine (unp_ev (p := rowV b Data.Y0T j x) _ _ _ _ (by rw [ite_eq_left rfl]; exact rowCall_eval _ b _ (len _ (by decide +kernel)) _ _ _)).trans ?_
  refine (unp_ev (p := rowV b Data.Y1T j x) _ _ _ _ (by rw [ite_eq_left rfl]; exact rowCall_eval _ b _ (len _ (by decide +kernel)) _ _ _)).trans ?_
  refine (note_ev _ _).trans ?_
  exact call_eval b n x x (rowV b Data.Y1T j x) (rowV b Data.Y0T j x) (ixY b (bw x) x) (bw x) _ _ _

/-! ## The promise -/

private theorem close {w : Binary64} {v D : ℝ} (h : Fin64 w ∧ |val w - v| ≤ ulp v + 1 / 2 ^ 53 * |D|) : F64.CondClose w v |D| 0 :=
  .inl ⟨h.1, h.2.trans (le_of_eq (by rw [zpow_zero, one_mul]; norm_num))⟩

theorem lomJ_spec (b : Bool) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : (XJ n : ℝ) / 16 ≤ val x) (h1 : val x ≤ 55 / 2) :
    F64.CondClose ((lomB b false).evalP rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil))) (jR n (val x)) |val x * deriv (jR n) (val x)| 0 := by
  have X19 : (19 : ℝ) ≤ XJ n := by exact_mod_cast (by unfold XJ; omega : 19 ≤ XJ n)
  have YJ : (XY n : ℝ) ≤ XJ n := by exact_mod_cast (by unfold XY XJ; omega : XY n ≤ XJ n)
  have x1 : 19 / 16 ≤ val x := by linarith only [X19, h0]
  have xp : 0 < val x := by linarith only [x1]
  obtain ⟨F0, F1⟩ := jR_le (x := val x) (by linarith only [x1])
  have m := lomV_ok b h2 h15 fx (by linarith only [YJ, h0]) (by linarith only [h1]) (amp_j h2 h15 h0 h1) F0 F1 (rows_j b fx x1 h1) (o_iff n (by omega))
  rw [sN_jR n xp, dN_jR n xp, ← deriv_jR n xp.ne'] at m
  rw [lomJ_eval]
  exact close m

theorem lomY_spec (b : Bool) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : (XY n : ℝ) / 16 ≤ val x) (h0' : 7 / 8 < val x) (h1 : val x ≤ 55 / 2) :
    F64.CondClose ((lomB b true).evalP rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil))) (yR n (val x)) |val x * deriv (yR n) (val x)| 0 := by
  have xp : 0 < val x := by linarith only [h0']
  obtain ⟨F0, F1⟩ := yR_le (x := val x) h0'.le
  have m := lomV_ok b h2 h15 fx h0 (by linarith only [h1]) (amp_y h2 h15 h0 h1) F0 F1 (rows_y b fx h0' h1) (o_iff n (by omega))
  rw [sN_yR n xp, dN_yR n xp, ← deriv_yR n xp] at m
  rw [lomY_eval]
  exact close m

end Mathri.Special.BesselN.F64
