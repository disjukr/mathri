/-
`mathri_sinhf_p0_dir` and `mathri_coshf_p0_dir`: the FMA-free programs `_cr` that round in every
mode (`Mathri.Sinh.F32.CR.CellPoly.GenSinh`, `GenCosh`) on `|x| < 88`, and the FMA-free faithful
`p0` programs (`Mathri.Sinh.F32.P0.Inst`) elsewhere. A correctly rounded program alone does not
keep the family's ends: past the overflow it gives `±MAX` in the modes that round towards zero,
where the families ask for `±∞`. Faithful in every rounding mode (`sinhf_any`, `coshf_any`): what
the FMA-free `mathri_sinhf_p0`, `mathri_coshf_p0` and `mathri_coshf_p2` run outside
round-to-nearest (`Mathri.Registry.altModes32NoFma`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.GenSinh
public import Mathri.Sinh.F32.CR.CellPoly.GenCosh
public import Mathri.Sinh.F32.P0.Inst
import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.F32.RoundUlp
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Sinh.F32.P0.DirInst

open Mathri.IR Mathri.F32 FloatLib.Floats Mathri.Sinh.F32.CR.CellPoly

/-- `near` on `|x| < 88`, `far` elsewhere. -/
def shellFn (name : String) (near far : Fn1) : Fn1 := ⟨name,
  .note (.rem "Below 88 nothing overflows: the correctly rounded program in every mode.") <|
  .note (.rem "Elsewhere the faithful program, for its ends.") <|
  .ite (.expect (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x42b00000#32)) true)
    near.body far.body⟩

theorem shellFn_runM (name : String) (near far : Fn1) (m : IR.Mode) (x : Binary32) :
    (shellFn name near far).runM m x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (BitVec.ofNat 32 0x42b00000).toNat
      then near.runM m x else far.runM m x := by
  simp only [shellFn, Fn1.runM, Exp.evalM, Env.get, decide_eq_true_eq]

private theorem near_bound {x : Binary32}
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (BitVec.ofNat 32 0x42b00000).toNat) : Fin32 x ∧ |val x| < 88 := by
  obtain ⟨hf, hb⟩ := Mathri.Exp2.e2_hot (by norm_num) (by norm_num) h
  exact ⟨hf, hb.trans_eq (by norm_num [wordAbs32])⟩

private theorem exp_abs_le {v : ℝ} (h : |v| < 88) : Real.exp |v| ≤ 2 ^ 127 := by
  have hl : (88 : ℝ) ≤ 127 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  calc Real.exp |v| ≤ Real.exp (127 * Real.log 2) := Real.exp_le_exp.2 (h.le.trans hl)
    _ = 2 ^ 127 := by
      rw [show (127 : ℝ) * Real.log 2 = (127 : ℕ) * Real.log 2 by norm_num, Real.exp_nat_mul,
        Real.exp_log two_pos]

private theorem cosh_le {v : ℝ} (h : |v| < 88) : Real.cosh v ≤ 2 ^ 127 := by
  refine le_trans ?_ (exp_abs_le h)
  have h1 := Real.exp_le_exp.2 (le_abs_self v)
  have h2 := Real.exp_le_exp.2 (neg_le_abs v)
  rw [Real.cosh_eq]
  linarith only [h1, h2]

private theorem abs_sinh_le {v : ℝ} (h : |v| < 88) : |Real.sinh v| ≤ 2 ^ 127 := by
  refine le_trans ?_ (exp_abs_le h)
  have h1 := Real.exp_le_exp.2 (le_abs_self v)
  have h2 := Real.exp_le_exp.2 (neg_le_abs v)
  have p1 := Real.exp_pos v
  have p2 := Real.exp_pos (-v)
  rw [Real.sinh_eq, abs_le]
  constructor <;> linarith only [h1, h2, p1, p2]

private theorem pow127_le_maxR : (2 : ℝ) ^ 127 ≤ maxR := by rw [maxR, posMax_eq]; norm_num

/-- `mathri_sinhf_p0_dir`. -/
def sinhf_fn : Fn1 := shellFn "mathri_sinhf_p0_dir" GenSinh.fn Inst.sinhf_p0NoFma.fn

private theorem sinhf_faithful (m : IR.Mode) : SinhSpec32 (sinhf_fn.runM m) 0 := by
  have p := Inst.sinhf_p0NoFma_any m
  have c := GenSinh.spec m
  have far : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 88) →
      sinhf_fn.runM m x = Inst.sinhf_p0NoFma.fn.runM m x := fun x h => by
    rw [sinhf_fn, shellFn_runM]
    exact ite_eq_right fun e => h (near_bound e)
  have near : ∀ x : Binary32, ∀ P : Binary32 → Prop, P (Inst.sinhf_p0NoFma.fn.runM m x) →
      (Fin32 x → |val x| < 88 → P (GenSinh.fn.runM m x)) → P (sinhf_fn.runM m x) := by
    intro x P hp hc
    rw [sinhf_fn, shellFn_runM]
    split_ifs with e
    · exact hc (near_bound e).1 (near_bound e).2
    · exact hp
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_, fun x hx => ?_,
    fun x fx h0 => ?_⟩
  · refine near x (fun y => Fin32 y ∧ |val y - Real.sinh (val x)| ≤
      2 ^ (0 : ℤ) * ulp (Real.sinh (val x))) (p.1 x fx hx) fun _ hb => ?_
    by_cases h0 : val x = 0
    · rw [c.2.2.2.2 x fx h0, h0, Real.sinh_zero, sub_zero, abs_zero, zpow_zero, one_mul]
      exact ⟨fx, (ulp_spec 0).elim fun c hc => hc.2.1 ▸ (two_zpow_pos c).le⟩
    · rw [zpow_zero, one_mul]
      exact Mathri.Exp2.isRound_err_ulp_abs (c.1 x fx h0) ((abs_sinh_le hb).trans pow127_le_maxR)
  · refine near x (fun y => y = inf32) (p.2.1 x fx hx) fun _ hb => ?_
    have h1 := (le_abs_self _).trans (abs_sinh_le hb)
    exact absurd (hx.trans h1) (by norm_num)
  · refine near x (fun y => y = ninf32) (p.2.2.1 x fx hx) fun _ hb => ?_
    have h1 := (neg_le_abs _).trans (abs_sinh_le hb)
    exact absurd ((le_neg_of_le_neg hx).trans h1) (by norm_num)
  · rw [far inf32 fun h => absurd h.1 (by decide)]; exact p.2.2.2.1
  · rw [far ninf32 fun h => absurd h.1 (by decide)]; exact p.2.2.2.2.1
  · refine near x (fun y => ExecFloat.Binary.isNaN y = true) (p.2.2.2.2.2.1 x hx) fun _ _ => ?_
    exact c.2.2.2.1 x hx
  · refine near x (fun y => y = x) (p.2.2.2.2.2.2 x fx h0) fun _ _ => ?_
    exact c.2.2.2.2 x fx h0

def sinhf_p0 : CertifiedSinhf where
  fn := sinhf_fn
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.DirInst.sinhf_p0"
  sound := by
    have h := sinhf_faithful .nearest
    rwa [show sinhf_fn.runM .nearest = sinhf_fn.run from funext sinhf_fn.runM_nearest] at h

/-- **Faithful in every rounding mode.** -/
theorem sinhf_any (m : IR.Mode) : SinhSpec32 (sinhf_p0.fn.runM m) sinhf_p0.p :=
  sinhf_faithful m

/-- `mathri_coshf_p0_dir`. -/
def coshf_fn : Fn1 := shellFn "mathri_coshf_p0_dir" GenCosh.fn Inst.coshf_p0NoFma.fn

private theorem coshf_faithful (m : IR.Mode) : CoshSpec32 (coshf_fn.runM m) 0 := by
  have p := Inst.coshf_p0NoFma_any m
  have c := GenCosh.spec m
  have far : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 88) →
      coshf_fn.runM m x = Inst.coshf_p0NoFma.fn.runM m x := fun x h => by
    rw [coshf_fn, shellFn_runM]
    exact ite_eq_right fun e => h (near_bound e)
  have near : ∀ x : Binary32, ∀ P : Binary32 → Prop, P (Inst.coshf_p0NoFma.fn.runM m x) →
      (Fin32 x → |val x| < 88 → P (GenCosh.fn.runM m x)) → P (coshf_fn.runM m x) := by
    intro x P hp hc
    rw [coshf_fn, shellFn_runM]
    split_ifs with e
    · exact hc (near_bound e).1 (near_bound e).2
    · exact hp
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · refine near x (fun y => Fin32 y ∧ |val y - Real.cosh (val x)| ≤
      2 ^ (0 : ℤ) * ulp (Real.cosh (val x))) (p.1 x fx hx) fun _ hb => ?_
    rw [zpow_zero, one_mul]
    exact Mathri.Exp2.isRound_err_ulp (c.1 x fx) (Real.cosh_pos _).le
      ((cosh_le hb).trans pow127_le_maxR)
  · refine near x (fun y => y = inf32) (p.2.1 x fx hx) fun _ hb => ?_
    exact absurd (hx.trans (cosh_le hb)) (by norm_num)
  · refine near x (fun y => ExecFloat.Binary.isNaN y = true) (p.2.2.1 x hx) fun _ _ => ?_
    exact c.2.1 x hx
  · rw [far inf32 fun h => absurd h.1 (by decide)]; exact p.2.2.2.1
  · rw [far ninf32 fun h => absurd h.1 (by decide)]; exact p.2.2.2.2

def coshf_p0 : CertifiedCoshf where
  fn := coshf_fn
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.DirInst.coshf_p0"
  sound := by
    have h := coshf_faithful .nearest
    rwa [show coshf_fn.runM .nearest = coshf_fn.run from funext coshf_fn.runM_nearest] at h

/-- **Faithful in every rounding mode.** -/
theorem coshf_any (m : IR.Mode) : CoshSpec32 (coshf_p0.fn.runM m) coshf_p0.p :=
  coshf_faithful m

end Mathri.Sinh.F32.P0.DirInst
