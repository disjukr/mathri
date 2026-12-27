/-
The binary32 powers within `2^14` ulp without FMA: `mathri_powf_p14`, `mathri_pownf_p14` and
`mathri_powrf_p14` for targets without hardware FMA, with no axiom. The fast path of
`Mathri.Pow.F32.PnFn`, all in binary32 as with FMA (`Mathri.Pow.F32.P14.Inst`), with

* the `log2` kernel of `log2f_p6` (`Mathri.Log2.F32.P6.Data.P2`) with a product and a sum per step
  (`Mathri.Pow.lgM`): relatively within `2^-18`, as the FMA kernel is in ulp
  (`Mathri.Pow.lgM_rel`, `Mathri.Pow.F32.P14.NoFma.LogCert`);
* the kernel `2^r` of the FMA-free powers within `2^9` ulp (`Mathri.Pow.F32.NoFma.ExpCert`);

and on the other inputs the FMA-free `_p14_f64` programs (`Mathri.Pow.F32.ClampInst.NoFma`, in
binary64 with the ends clamped), called once and on vectors (`Mathri.Pow.pzIR1`): these programs
serve the SPMD versions.
With `ρ = 2^-18` the error of `t = y·L` makes `a = 5677·2^-24` (`Mathri.Pow.PzBound`), and the total
is below `5740·2^-24`, within `2^14` ulp (and `2^13`).
-/
module

public import Mathri.Pow.F32.P14.NoFma.Log
public import Mathri.Pow.F32.NoFma.ExpCert
public import Mathri.Pow.F32.P9.NoFma
public import Mathri.Log2.F32.P6.Data
public import Mathri.Pow.F32.PnLanes
public import Mathri.Pow.F32.ClampInst
import Mathri.Pow.F32.P14.NoFma.LogCert

@[expose] public section

namespace Mathri.Pow.F32.P14.NoFma

open Mathri.Pow Mathri.IR FloatLib.Floats

/-- The `log2` kernel. -/
abbrev Lg : Binary32 → Binary32 := lgM Log2.F32.P6.Data.P2

theorem log_rel : PzLog Lg (2 ^ 6 / 2 ^ 24) :=
  lgM_rel Log2.F32.P6.Data.inst2 fun w hw => by
    have h := LogCert.cert w hw
    simp only [List.map_cons, List.map_nil]
    push_cast
    exact h.trans (by norm_num)

theorem bound : PzBound (2 ^ 6 / 2 ^ 24) F32.NoFma.ExpCert.ε 14 where
  ρ0 := by positivity
  ρ1 := by norm_num
  ε0 := by unfold F32.NoFma.ExpCert.ε; positivity
  ε8 := F32.NoFma.ExpCert.ε_le8
  N0 := by norm_num
  a := ⟨5677 / 2 ^ 24, by norm_num, by norm_num, by unfold F32.NoFma.ExpCert.ε; norm_num⟩

def powf_p14 : CertifiedPowf where
  fn := ⟨"mathri_powf_p14", pzIR1 (lgMIR Log2.F32.P6.Data.P2) (e2mKIR F32.NoFma.ExpCert.cw)
    "powf_p14_nf_clamp" ClampInst.NoFma.powf_p14_f64.fn.body⟩
  p := 14
  theorem_ := "Mathri.Pow.F32.P14.NoFma.powf_p14"
  sound := by
    have h : (⟨"mathri_powf_p14", pzIR1 (lgMIR Log2.F32.P6.Data.P2) (e2mKIR F32.NoFma.ExpCert.cw)
    "powf_p14_nf_clamp" ClampInst.NoFma.powf_p14_f64.fn.body⟩ : Fn2).run =
        pzG Lg P9.NoFma.K ClampInst.NoFma.powf_p14_f64.fn.run :=
      funext fun x => funext fun y =>
        pzIR1_eval (lgM_ok _) P9.NoFma.ker_ok _ (fun _ _ => rfl) x y
    rw [h]
    exact powSpec32_either (pzG_powf log_rel F32.NoFma.ExpCert.ker_ok bound
      (Mathri.Pow.powf_p0 (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst))
      ClampInst.NoFma.powf_p14_f64.sound (fun x y => pzG_either _ _ _ _ x y)

def pownf_p14 : CertifiedPownf where
  fn := ⟨"mathri_pownf_p14", pznIR1 (lgMIR Log2.F32.P6.Data.P2) (e2mKIR F32.NoFma.ExpCert.cw)
    "pownf_p14_nf_clamp" ClampInst.NoFma.pownf_p14_f64.fn.body⟩
  p := 14
  theorem_ := "Mathri.Pow.F32.P14.NoFma.pownf_p14"
  sound := by
    have h : (⟨"mathri_pownf_p14", pznIR1 (lgMIR Log2.F32.P6.Data.P2) (e2mKIR F32.NoFma.ExpCert.cw)
    "pownf_p14_nf_clamp" ClampInst.NoFma.pownf_p14_f64.fn.body⟩ : Fn2N).run =
        pznG Lg P9.NoFma.K ClampInst.NoFma.pownf_p14_f64.fn.run :=
      funext fun x => funext fun n =>
        pznIR1_eval (lgM_ok _) P9.NoFma.ker_ok _ (fun _ _ => rfl) x n
    rw [h]
    exact pownSpec32_either (pznG_pownf log_rel F32.NoFma.ExpCert.ker_ok bound
      (Mathri.Pow.pownf_p0 (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst))
      ClampInst.NoFma.pownf_p14_f64.sound (fun x n => pznG_either _ _ _ _ x n)

def powrf_p14 : CertifiedPowrf where
  fn := ⟨"mathri_powrf_p14", pzIR1 (lgMIR Log2.F32.P6.Data.P2) (e2mKIR F32.NoFma.ExpCert.cw)
    "powrf_p14_nf_clamp" ClampInst.NoFma.powrf_p14_f64.fn.body⟩
  p := 14
  theorem_ := "Mathri.Pow.F32.P14.NoFma.powrf_p14"
  sound := by
    have h : (⟨"mathri_powrf_p14", pzIR1 (lgMIR Log2.F32.P6.Data.P2) (e2mKIR F32.NoFma.ExpCert.cw)
    "powrf_p14_nf_clamp" ClampInst.NoFma.powrf_p14_f64.fn.body⟩ : Fn2).run =
        pzG Lg P9.NoFma.K ClampInst.NoFma.powrf_p14_f64.fn.run :=
      funext fun x => funext fun y =>
        pzIR1_eval (lgM_ok _) P9.NoFma.ker_ok _ (fun _ _ => rfl) x y
    rw [h]
    exact powrSpec32_either (pzG_powrf log_rel F32.NoFma.ExpCert.ker_ok bound
      (Mathri.Pow.powrf_p0 (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst))
      ClampInst.NoFma.powrf_p14_f64.sound (fun x y => pzG_either _ _ _ _ x y)

end Mathri.Pow.F32.P14.NoFma
