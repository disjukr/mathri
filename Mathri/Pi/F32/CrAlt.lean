/-
`sinpif`, `cospif` and `tanpif` correctly rounded in every mode are faithful in every mode: the
FMA-free `mathri_sinpif_cr`, `mathri_cospif_cr` and `mathri_tanpif_cr`
(`Mathri.Pi.F32.CR.CellPoly.Inst`) as `p0` programs proved in every mode. The FMA-free `_pN`
programs run them outside round-to-nearest (`Mathri.Registry.altModes32NoFma`), in place of the
slower `p0` programs. There, and only there, their promise rests on `cr`'s axioms.
-/
module

public import Mathri.Pi.Promise
public import Mathri.Pi.F32.CR.CellPoly.Inst
public import Mathri.Pi.F32.NoFma
public import Mathri.Pi.F32.P0.WideInst
public import Mathri.Pi.F32.P1.NoFma
public import Mathri.Pi.F32.P4.NoFma
public import Mathri.Pi.F32.P12.NoFma
public import Mathri.Pi.F32.P13.NoFma
import Mathri.Exp2.F32.AnyMode.CREnds

@[expose] public section

namespace Mathri.Pi.F32.CrAlt

open Mathri.F32 FloatLib.Floats Mathri.Pi.F32.CR.CellPoly

private theorem faithful_of_isRound {m : Mathri.IR.Mode} {y : Binary32} {v : ℝ} (h : IsRound m v y)
    (hv : |v| ≤ 2 ^ 60) : Acc32 (some 0) y v := by
  have hm : (2 : ℝ) ^ 60 ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  obtain ⟨hf, he⟩ := Exp2.isRound_err_ulp_abs h (hv.trans hm)
  refine ⟨hf, ?_⟩
  show |val y - v| ≤ 2 ^ (0 : ℤ) * ulp v
  rwa [zpow_zero, one_mul]

/-! A function correctly rounded in a mode is faithful. -/

theorem sinPiSpec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : SinPiSpec32RM m f) :
    SinPiSpec32 f (some 0) :=
  ⟨fun x hx hn => faithful_of_isRound (h.1 x hx hn) ((Real.abs_sin_le_one _).trans (by norm_num)),
    h.2.1, h.2.2⟩

theorem cosPiSpec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : CosPiSpec32RM m f) :
    CosPiSpec32 f (some 0) :=
  ⟨fun x hx hn => faithful_of_isRound (h.1 x hx hn) ((Real.abs_cos_le_one _).trans (by norm_num)),
    h.2.1, h.2.2⟩

theorem tanPiSpec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : TanPiSpec32RM m f) :
    TanPiSpec32 f (some 0) :=
  ⟨fun x hx h2 => faithful_of_isRound (h.1 x hx h2) (pt_tan_bounds hx h2).2, h.2.1, h.2.2.1,
    h.2.2.2⟩

/-! ## `sinpif` -/

/-- The FMA-free `mathri_sinpif_cr` as a `p0` program. Its `theorem_` is the `cr` program's, so that
the printer finds it among the correctly rounded ones. -/
def sinpifNoFma : CertifiedPi32 where
  which := .sin
  fn := CR.CellPoly.Inst.sinpif_fn
  p := some 0
  theorem_ := CR.CellPoly.Inst.sinpif_cr.theorem_
  axiom_ := CR.CellPoly.Inst.sinpif_cr.axiom_
  sound := (funext CR.CellPoly.Inst.sinpif_fn.runM_nearest : CR.CellPoly.Inst.sinpif_fn.runM .nearest = CR.CellPoly.Inst.sinpif_fn.run) ▸
    sinPiSpec32_of_RM (CR.CellPoly.Inst.sinpif_spec .nearest)

theorem sinpifNoFma_any (m : Mathri.IR.Mode) :
    PiSpec32 sinpifNoFma.which (sinpifNoFma.fn.runM m) sinpifNoFma.p :=
  sinPiSpec32_of_RM (CR.CellPoly.Inst.sinpif_spec m)

theorem sinpif_p0_wide_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .sin (P0.WideInst.sinpif_p0NoFma.fn.runAlt sinpifNoFma.fn m) (some 0) :=
  pi32_alt P0.WideInst.sinpif_p0NoFma sinpifNoFma rfl sinpifNoFma_any
    (show (0 : ℤ) ≤ 0 by decide) m

theorem sinpif_p12_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .sin (P12.NoFma.sinpif_p12.fn.runAlt sinpifNoFma.fn m) (some 12) :=
  pi32_alt P12.NoFma.sinpif_p12 sinpifNoFma rfl sinpifNoFma_any
    (show (0 : ℤ) ≤ 12 by decide) m

theorem sinpif_p2_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .sin (NoFma.sinpif_p2.fn.runAlt sinpifNoFma.fn m) (some 2) :=
  pi32_alt NoFma.sinpif_p2 sinpifNoFma rfl sinpifNoFma_any
    (show (0 : ℤ) ≤ 2 by decide) m

theorem sinpif_p1_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .sin (P1.NoFma.sinpif_p1.fn.runAlt sinpifNoFma.fn m) (some 1) :=
  pi32_alt P1.NoFma.sinpif_p1 sinpifNoFma rfl sinpifNoFma_any
    (show (0 : ℤ) ≤ 1 by decide) m

/-! ## `cospif` -/

/-- The FMA-free `mathri_cospif_cr` as a `p0` program. Its `theorem_` is the `cr` program's, so that
the printer finds it among the correctly rounded ones. -/
def cospifNoFma : CertifiedPi32 where
  which := .cos
  fn := CR.CellPoly.Inst.cospif_fn
  p := some 0
  theorem_ := CR.CellPoly.Inst.cospif_cr.theorem_
  axiom_ := CR.CellPoly.Inst.cospif_cr.axiom_
  sound := (funext CR.CellPoly.Inst.cospif_fn.runM_nearest : CR.CellPoly.Inst.cospif_fn.runM .nearest = CR.CellPoly.Inst.cospif_fn.run) ▸
    cosPiSpec32_of_RM (CR.CellPoly.Inst.cospif_spec .nearest)

theorem cospifNoFma_any (m : Mathri.IR.Mode) :
    PiSpec32 cospifNoFma.which (cospifNoFma.fn.runM m) cospifNoFma.p :=
  cosPiSpec32_of_RM (CR.CellPoly.Inst.cospif_spec m)

theorem cospif_p0_wide_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .cos (P0.WideInst.cospif_p0NoFma.fn.runAlt cospifNoFma.fn m) (some 0) :=
  pi32_alt P0.WideInst.cospif_p0NoFma cospifNoFma rfl cospifNoFma_any
    (show (0 : ℤ) ≤ 0 by decide) m

theorem cospif_p12_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .cos (P12.NoFma.cospif_p12.fn.runAlt cospifNoFma.fn m) (some 12) :=
  pi32_alt P12.NoFma.cospif_p12 cospifNoFma rfl cospifNoFma_any
    (show (0 : ℤ) ≤ 12 by decide) m

theorem cospif_p2_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .cos (NoFma.cospif_p2.fn.runAlt cospifNoFma.fn m) (some 2) :=
  pi32_alt NoFma.cospif_p2 cospifNoFma rfl cospifNoFma_any
    (show (0 : ℤ) ≤ 2 by decide) m

theorem cospif_p1_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .cos (P1.NoFma.cospif_p1.fn.runAlt cospifNoFma.fn m) (some 1) :=
  pi32_alt P1.NoFma.cospif_p1 cospifNoFma rfl cospifNoFma_any
    (show (0 : ℤ) ≤ 1 by decide) m

/-! ## `tanpif` -/

/-- The FMA-free `mathri_tanpif_cr` as a `p0` program. Its `theorem_` is the `cr` program's, so that
the printer finds it among the correctly rounded ones. -/
def tanpifNoFma : CertifiedPi32 where
  which := .tan
  fn := CR.CellPoly.Inst.tanpif_fn
  p := some 0
  theorem_ := CR.CellPoly.Inst.tanpif_cr.theorem_
  axiom_ := CR.CellPoly.Inst.tanpif_cr.axiom_
  sound := (funext CR.CellPoly.Inst.tanpif_fn.runM_nearest : CR.CellPoly.Inst.tanpif_fn.runM .nearest = CR.CellPoly.Inst.tanpif_fn.run) ▸
    tanPiSpec32_of_RM (CR.CellPoly.Inst.tanpif_spec .nearest)

theorem tanpifNoFma_any (m : Mathri.IR.Mode) :
    PiSpec32 tanpifNoFma.which (tanpifNoFma.fn.runM m) tanpifNoFma.p :=
  tanPiSpec32_of_RM (CR.CellPoly.Inst.tanpif_spec m)

theorem tanpif_p0_wide_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .tan (P0.WideInst.tanpif_p0NoFma.fn.runAlt tanpifNoFma.fn m) (some 0) :=
  pi32_alt P0.WideInst.tanpif_p0NoFma tanpifNoFma rfl tanpifNoFma_any
    (show (0 : ℤ) ≤ 0 by decide) m

theorem tanpif_p13_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .tan (P13.NoFma.tanpif_p13.fn.runAlt tanpifNoFma.fn m) (some 13) :=
  pi32_alt P13.NoFma.tanpif_p13 tanpifNoFma rfl tanpifNoFma_any
    (show (0 : ℤ) ≤ 13 by decide) m

theorem tanpif_p4_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .tan (P4.NoFma.tanpif_p4.fn.runAlt tanpifNoFma.fn m) (some 4) :=
  pi32_alt P4.NoFma.tanpif_p4 tanpifNoFma rfl tanpifNoFma_any
    (show (0 : ℤ) ≤ 4 by decide) m

theorem tanpif_p3_nf_any (m : Mathri.IR.Mode) :
    PiSpec32 .tan (NoFma.tanpif_p3.fn.runAlt tanpifNoFma.fn m) (some 3) :=
  pi32_alt NoFma.tanpif_p3 tanpifNoFma rfl tanpifNoFma_any
    (show (0 : ℤ) ≤ 3 by decide) m

end Mathri.Pi.F32.CrAlt
