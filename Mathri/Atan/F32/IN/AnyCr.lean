/-
`mathri_asinf_in` and `mathri_acosf_in` without FMA in every rounding mode, from the kernels of
`mathri_<f>_cr` (`Mathri.Atan.F32.CR.CellPoly`): the kernel's binary64 `v`, `c = v` rounded to
binary32 in the caller's mode, and the neighbour of `c` on the side of `v`. `v` and the exact result
lie strictly between the same two consecutive binary32 values (`Mathri.TMD.asinf_cell`,
`Mathri.TMD.acosf_cell`), so the neighbours of `v` are those of the result. The tiny inputs of
`asin` take the path of `mathri_asinf_in`, and the few inputs whose ends are constants those of
`Mathri.Atan.F32.IN.Inst`.
-/
module

public import Mathri.Atan.F32.IN.Inst
public import Mathri.Atan.F32.IN.AnyTail
import Mathri.Atan.F32.IN.AnyCrCert
public import Mathri.Atan.F32.CR.CellPoly.AsinGen
public import Mathri.Atan.F32.CR.CellPoly.AcosGen
public import Mathri.Promise.AnyModeIn
public import Mathri.Atan.Promise
import Mathri.F32.EndsX
import Mathri.F32.InTiny
import Mathri.Real.ArcTiny
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Atan.F32.IN.AnyCr

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.CellPoly
open Mathri.F32 (tinyAboveIR tinyAboveF endsWIR)
open Mathri.Atan.F32.IN.AnyCrCert

/-! ## The programs -/

/-- The ends for NaN. -/
def nanIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) := endsWIR 0x7fc00000#32 0x7fc00000#32

/-- The two exceptions `ux` with their ends, else `rest`. -/
def exsIR (u0 l0 h0 u1 l1 h1 : BitVec 32) (rest : Exp [.u32, .u32, .f32] (.tup [.f32, .f32])) :
    Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.eq (v# 1) (.word u0)) (endsWIR l0 h0) (.ite (.eq (v# 1) (.word u1)) (endsWIR l1 h1) rest)

/-- `asin x` for `2^-12 ≤ |x| < 1`, the exceptions apart. -/
def asinKerIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .let_ "v" (.let_ "y" (.call (ps := [.f32, .u32]) "asinf_in_ker" .hot
      (asinKerCPIR CR.CellPoly.AsinGen.W) (.tcons (v# 2) (.tcons (v# 1) .tnil)))
    (.ite (.ult (v# 2) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0)))) tailIR

def asinBody : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "asinf_in: bounds of asin(x) rounded down and up, in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x39800000#32)) tinyAboveIR
      (.ite (.ult (v# 0) (.word 0x3f800000#32))
        (exsIR 0x3f083a1a#32 0x3f0fa5b2#32 0x3f0fa5b3#32 0xbf083a1a#32 0xbf0fa5b3#32 0xbf0fa5b2#32
          asinKerIR)
        (exsIR 0x3f800000#32 0x3fc90fda#32 0x3fc90fdb#32 0xbf800000#32 0xbfc90fdb#32 0xbfc90fda#32
          nanIR))))

/-- `acos x` for `0 < |x| < 1`, the exceptions apart: besides those of `mathri_acosf_cr`, `0xbc406ccd`,
whose kernel value rounded up crosses a binary32 value. -/
def acosKerIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .let_ "v" (.call (ps := [.f32, .u32]) "acosf_in_ker" .hot
      (acosKerCPIR CR.CellPoly.AcosGen.W CR.CellPoly.AcosGen.Tn)
      (.tcons (v# 2) (.tcons (v# 1) .tnil))) tailIR

def acosBody : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "acosf_in: bounds of acos(x) rounded down and up, in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.eq (v# 0) (.word 0#32)) (endsWIR 0x3fc90fda#32 0x3fc90fdb#32)
      (.ite (.ult (v# 0) (.word 0x3f800000#32))
        (.ite (.eq (v# 1) (.word 0xbc406ccd#32)) (endsWIR 0x3fca90b6#32 0x3fca90b7#32)
          (exsIR 0x328885a3#32 0x3fc90fda#32 0x3fc90fdb#32 0x39826222#32 0x3fc907b4#32 0x3fc907b5#32
            acosKerIR))
        (exsIR 0x3f800000#32 0#32 0#32 0xbf800000#32 0x40490fda#32 0x40490fdb#32 nanIR))))

def asinFn : Fn1I := ⟨"mathri_asinf_in", asinBody⟩

def acosFn : Fn1I := ⟨"mathri_acosf_in", acosBody⟩

/-! ## The kernels of `mathri_<f>_cr` -/

private theorem near_of_cells {n : ℕ} {y : Binary64} {A : ℝ}
    (d : acpInCellM .down n y = true) (u : acpInCellM .up n y = true)
    (a1 : F32.g25 n < A) (a2 : A < F32.g25 (n + 1)) (lo : 1 / 2 ^ 99 ≤ A) (hi : A ≤ 4)
    (le : F64.val y ≤ 4) : Near (F64.val y) A := by
  obtain ⟨-, pos, -, hd⟩ := acpInCellM_spec d
  obtain ⟨-, -, -, hu⟩ := acpInCellM_spec u
  exact ⟨hd.trans (F32.roundAt_cell .down n a1 a2).symm,
    hu.trans (F32.roundAt_cell .up n a1 a2).symm, notGrid_of_cell a1 a2, lo, hi, pos, le⟩

private theorem asin_near (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000)
    (h0 : ExecFloat.Binary.toNatBits x ≠ 0x3f083a1a)
    (h1 : ExecFloat.Binary.toNatBits x ≠ 0xbf083a1a) :
    let y := asinKerCP m CR.CellPoly.AsinGen.W (F32.wordOf x &&& 0x7fffffff#32)
    F64.Fin64 y ∧ 0 < F64.val y ∧ Near (F64.val y) (Real.arcsin |F32.val x|) := by
  intro y
  obtain ⟨fy, hy⟩ := asinKer_acc m CR.CellPoly.AsinGen.inst CR.CellPoly.AsinGen.poly hx hw0 hw1
  obtain ⟨b1, b2, -, -⟩ := arc_abs_bounds hx
  have hA0 := b1 hw0
  have hA1 := b2 hw1
  set A := Real.arcsin |F32.val x| with hAdef
  have hApos : 0 < |F32.val x| := lt_of_lt_of_le (by norm_num) hA0
  have hA : 0 < A := Real.arcsin_pos.2 hApos
  have hlo : (1 : ℝ) / 2 ^ 99 ≤ A := by
    have h1 : |F32.val x| ≤ A := by
      have := Real.sin_le hA.le
      rw [hAdef, Real.sin_arcsin (by linarith only [hApos]) (by linarith only [hA1])] at this
      exact this
    exact le_trans (by norm_num) (hA0.trans h1)
  have hA2 : A < 2 := by
    have := Real.arcsin_le_pi_div_two |F32.val x|; have p := Real.pi_lt_d2; linarith only [this, p]
  have hyb := abs_le.1 hy
  have h49 : 1 / 2 ^ 49 * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right (by norm_num) hA.le
  have hy4 : F64.val y ≤ 4 := by linarith only [hyb.2, h49, hA2]
  have hax : (F32.wordOf x &&& 0x7fffffff#32) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, BitVec.toNat_ofNat]; omega
  have y0 : 0 < F64.val y := by linarith only [hyb.1, h49, hA]
  refine ⟨fy, y0, ?_⟩
  cases hl : Mathri.TMD.asinfCellNear.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
  | none =>
    obtain ⟨n, c1, c2⟩ := asin_ax_none Mathri.TMD.asinf_cell hx hw0 hw1 hl
    have hb : 0 < 1 / 2 ^ 49 * A := by positivity
    exact near_of_cell (n := n) (by linarith only [c1, hyb.1]) (by linarith only [c2, hyb.2])
      (by linarith only [c1, hb]) (by linarith only [c2, hb]) hlo (by linarith only [hA2]) y0 hy4
  | some n =>
    obtain ⟨c1, c2⟩ := asin_ax_some Mathri.TMD.asinf_cell hx hw0 hw1 hl
    have hc := List.all_eq_true.1 (asin_nearUD m) _ (Mathri.F32.lookup_mem hl)
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hskip | ⟨d, u⟩
    · exfalso
      have : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f083a1a := by
        simp only [asinSkip, CR.CellPoly.AsinGen.E, List.map_cons, List.map_nil,
          List.contains_cons, List.contains_nil, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true,
          beq_iff_eq] at hskip
        omega
      have := F32.bits32_lt x
      omega
    · rw [← hax] at d u
      exact near_of_cells d u c1 c2 hlo (by linarith only [hA2]) hy4

private theorem acos_near (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000)
    (h0 : ExecFloat.Binary.toNatBits x ≠ 0x328885a3)
    (h1 : ExecFloat.Binary.toNatBits x ≠ 0x39826222)
    (h2 : ExecFloat.Binary.toNatBits x ≠ 0xbc406ccd) :
    let y := acosKerCPM m CR.CellPoly.AcosGen.W CR.CellPoly.AcosGen.Tn (F32.wordOf x)
    F64.Fin64 y ∧ 0 < F64.val y ∧ Near (F64.val y) (Real.arccos (F32.val x)) := by
  intro y
  obtain ⟨fy, hy⟩ := acosKer_acc m CR.CellPoly.AcosGen.ok hx hx0 hw1
  obtain ⟨-, b2, -, -⟩ := arc_abs_bounds hx
  have hA1 := b2 hw1
  have hax := Mathri.TMD.acosf_cell x hx hx0 hA1
  set A := Real.arccos (F32.val x) with hAdef
  have hA : 0 < A := Real.arccos_pos.2 (lt_of_le_of_lt (le_abs_self _) hA1)
  have hlo : (1 : ℝ) / 2 ^ 99 ≤ A := by
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := hw1
    have h1 : F32.val x ≤ 1 - 1 / 2 ^ 24 := by
      obtain ⟨f1, v1⟩ := F32.val32_ofNatBits_normal false 127 0 (by norm_num) (by norm_num)
        (by norm_num)
      obtain ⟨-, v0⟩ := F32.val32_ofNatBits_normal false 126 0x7fffff (by norm_num) (by norm_num)
        (by norm_num)
      have e1 : ((if false then 2 ^ 31 else 0) + 127 * 2 ^ 23 + 0 : ℕ) = 0x3f800000 := by simp
      have e0 : ((if false then 2 ^ 31 else 0) + 126 * 2 ^ 23 + 0x7fffff : ℕ) = 0x3f7fffff := by
        simp
      rw [e1] at f1 v1
      rw [e0] at v0
      have v1' : F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := by
        rw [v1]; norm_num [zpow_neg]
      have v0' : F32.val (ExecFloat.Binary.ofNatBits 0x3f7fffff : Binary32) = 1 - 1 / 2 ^ 24 := by
        rw [v0]; norm_num [zpow_neg]
      obtain ⟨-, -, -, aP⟩ := F32.prev_spec (c := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32))
        (.inl ⟨f1, by rw [v1']; norm_num⟩)
      have := aP x hx (.inr (by rw [v1']; exact (le_abs_self _).trans_lt hA1))
      rwa [F32.bits_lt32 _ (by norm_num), show (0x3f800000 - 1 : ℕ) = 0x3f7fffff from rfl, v0']
        at this
    have h2 : 1 - A ^ 2 / 2 ≤ F32.val x := by
      have := Real.one_sub_sq_div_two_le_cos (x := A)
      rwa [hAdef, Real.cos_arccos (by linarith only [(abs_le.1 hA1.le).1])
        ((le_abs_self _).trans hA1.le), ← hAdef] at this
    by_contra hc
    push Not at hc
    have h3 : A ^ 2 ≤ 1 / 2 ^ 99 * (1 / 2 ^ 99) := by
      rw [sq]; exact mul_le_mul hc.le hc.le hA.le (by positivity)
    have h4 : (1 : ℝ) / 2 ^ 99 * (1 / 2 ^ 99) < 1 / 2 ^ 24 := by norm_num
    linarith only [h1, h2, h3, h4]
  have hA4 : A < 4 := by
    have := Real.arccos_le_pi (F32.val x); have p := Real.pi_lt_four
    linarith only [this, p, hAdef]
  have hyb := abs_le.1 hy
  have h49 : 1 / 2 ^ 49 * A ≤ 1 / 2 ^ 49 * 4 := mul_le_mul_of_nonneg_left hA4.le (by norm_num)
  have h49' : 1 / 2 ^ 49 * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right (by norm_num) hA.le
  have y0 : 0 < F64.val y := by linarith only [hyb.1, h49', hA]
  have hux : F32.wordOf x = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) := rfl
  have hA32 : A ≤ 3.2 := by
    have := Real.arccos_le_pi (F32.val x); have p := Real.pi_lt_d2
    linarith only [this, p, hAdef]
  have hy4 : F64.val y ≤ 4 := by
    have : 1 / 2 ^ 49 * A ≤ 1 / 2 * A := h49'
    linarith only [hyb.2, this, hA32]
  refine ⟨fy, y0, ?_⟩
  cases hl : Mathri.TMD.acosfCellNear.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hax
    obtain ⟨n, c1, c2⟩ := hax
    unfold Mathri.TMD.acosfCellB at c1 c2
    have hb : 0 < 1 / 2 ^ 49 * A := by positivity
    exact near_of_cell (n := n) (by linarith only [c1, hyb.1]) (by linarith only [c2, hyb.2])
      (by linarith only [c1, hb]) (by linarith only [c2, hb]) hlo hA4.le y0 hy4
  | some n =>
    rw [hl] at hax
    obtain ⟨c1, c2⟩ := hax
    have hc := List.all_eq_true.1 (acos_nearUD m) _ (Mathri.F32.lookup_mem hl)
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with (hskip | hbad) | ⟨d, u⟩
    · exfalso
      simp only [CR.CellPoly.AcosGen.E, List.map_cons, List.map_nil, List.contains_cons,
        List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hskip
      omega
    · exact absurd (beq_iff_eq.1 hbad) h2
    · rw [← hux] at d u
      exact near_of_cells d u c1 c2 hlo hA4.le hy4

/-! ## The programs keep the interval promises in every mode -/

private theorem tinyAbove_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    tinyAboveIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) = tinyAboveF ux := by
  simp only [tinyAboveIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold tinyAboveF Mathri.F32.endsW
  split_ifs <;> rfl

private theorem endsW_evalM (m : Mode) (l h : BitVec 32) {Γ : List Ty} (ρ : Env Γ) :
    (endsWIR l h).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (ExecFloat.Binary.ofNatBits l.toNat, ExecFloat.Binary.ofNatBits h.toNat, ()) := rfl

/-- An enclosure from the program of round-to-nearest, at a word whose ends are these. -/
private theorem const_of {f : Binary32 → Binary32 × Binary32} {F : ℝ → ℝ}
    (s : ∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 1 → F32.EnclX (f x).1 (f x).2 (F (F32.val x)))
    {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) (u l h : ℕ)
    (hu : ExecFloat.Binary.toNatBits x = u)
    (e : ExecFloat.Binary.toNatBits (f (ExecFloat.Binary.ofNatBits u)).1 = l ∧
      ExecFloat.Binary.toNatBits (f (ExecFloat.Binary.ofNatBits u)).2 = h) :
    F32.EnclX (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (F (F32.val x)) := by
  have ex : ExecFloat.Binary.ofNatBits u = x := by
    rw [← hu]; exact ExecFloat.Binary.ofNatBits_toNatBits _
  rw [← e.1, ← e.2, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits, ex]
  exact s x hx h1

private theorem asin_c (u l h : ℕ)
    (e : ExecFloat.Binary.toNatBits (Mathri.Atan.asinInF Mathri.Atan.F32.Data.W Inst.asinEx
        (ExecFloat.Binary.ofNatBits u)).1 = l ∧
      ExecFloat.Binary.toNatBits (Mathri.Atan.asinInF Mathri.Atan.F32.Data.W Inst.asinEx
        (ExecFloat.Binary.ofNatBits u)).2.1 = h) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| ≤ 1) (hu : ExecFloat.Binary.toNatBits x = u) :
    F32.EnclX (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
      (Real.arcsin (F32.val x)) := by
  refine const_of (f := Inst.asinf_in.fn.run) (F := Real.arcsin) Inst.asinf_in.sound.1 hx h1 u l h
    hu ?_
  rw [show Inst.asinf_in.fn = Mathri.Atan.asinInFn Mathri.Atan.F32.Data.W Inst.asinEx
    "mathri_asinf_in" from rfl, Mathri.Atan.asinInFn_run]
  exact e


private theorem acos_c (u l h : ℕ)
    (e : ExecFloat.Binary.toNatBits (Mathri.Atan.acosInF Mathri.Atan.F32.Data.W Inst.acosEx
        (ExecFloat.Binary.ofNatBits u)).1 = l ∧
      ExecFloat.Binary.toNatBits (Mathri.Atan.acosInF Mathri.Atan.F32.Data.W Inst.acosEx
        (ExecFloat.Binary.ofNatBits u)).2.1 = h) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| ≤ 1) (hu : ExecFloat.Binary.toNatBits x = u) :
    F32.EnclX (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
      (Real.arccos (F32.val x)) := by
  refine const_of (f := Inst.acosf_in.fn.run) (F := Real.arccos) Inst.acosf_in.sound.1 hx h1 u l h
    hu ?_
  rw [show Inst.acosf_in.fn = Mathri.Atan.acosInFn Mathri.Atan.F32.Data.W Inst.acosEx
    "mathri_acosf_in" Inst.acosH from rfl, Mathri.Atan.acosInFn_run]
  exact e

private theorem acos_k (u l h : ℕ) (mem : (u, l, h) ∈
    ([(0, 0x3fc90fda, 0x3fc90fdb), (0x80000000, 0x3fc90fda, 0x3fc90fdb),
      (0x328885a3, 0x3fc90fda, 0x3fc90fdb), (0x39826222, 0x3fc907b4, 0x3fc907b5),
      (0xbc406ccd, 0x3fca90b6, 0x3fca90b7), (0x3f800000, 0, 0), (0xbf800000, 0x40490fda, 0x40490fdb)] :
      List (ℕ × ℕ × ℕ))) {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1)
    (hu : ExecFloat.Binary.toNatBits x = u) :
    F32.EnclX (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
      (Real.arccos (F32.val x)) := by
  have := List.all_eq_true.1 acos_consts _ mem
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact acos_c u l h this hx h1 hu

private theorem asin_k (u l h : ℕ) (mem : (u, l, h) ∈
    ([(0x3f083a1a, 0x3f0fa5b2, 0x3f0fa5b3), (0xbf083a1a, 0xbf0fa5b3, 0xbf0fa5b2),
      (0x3f800000, 0x3fc90fda, 0x3fc90fdb), (0xbf800000, 0xbfc90fdb, 0xbfc90fda)] :
      List (ℕ × ℕ × ℕ))) {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1)
    (hu : ExecFloat.Binary.toNatBits x = u) :
    F32.EnclX (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
      (Real.arcsin (F32.val x)) := by
  have := List.all_eq_true.1 asin_consts _ mem
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact asin_c u l h this hx h1 hu

/-- The words of a finite `x` in `[-1, 1]`: its magnitude is at most that of `1`. -/
private theorem abs_le_one {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000 :=
  not_lt.1 fun h => absurd h1 (not_le.2 ((arc_abs_bounds hx).2.2.2 h))

/-- A word whose magnitude is at most that of `1` is finite and in `[-1, 1]`. -/
private theorem of_abs_le {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000) :
    F32.Fin32 x ∧ |F32.val x| ≤ 1 := by
  have f : F32.Fin32 x := by
    rw [F32.Fin32, F32.fin_iff_word]; omega
  refine ⟨f, ?_⟩
  rcases lt_or_eq_of_le h with h | h
  · exact ((arc_abs_bounds f).2.1 h).le
  · exact ((arc_abs_bounds f).2.2.1 h).le

private theorem asinBody_spec (m : Mode) (x : Binary32) :
    let r := asinBody.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    (F32.Fin32 x → |F32.val x| ≤ 1 → F32.EnclX r.1 r.2.1 (Real.arcsin (F32.val x))) ∧
      (¬ (F32.Fin32 x ∧ |F32.val x| ≤ 1) →
        ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2.1 = true) ∧
      (F32.Fin32 x → F32.val x = 0 → (r.1, r.2.1) = (x, x)) := by
  intro r
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  have u32 : u < 2 ^ 32 := hu ▸ F32.bits32_lt x
  have uxn : (BitVec.ofNat 32 u).toNat = u := by rw [BitVec.toNat_ofNat]; omega
  have axn : (BitVec.ofNat 32 u &&& 0x7fffffff#32).toNat = u % 2 ^ 31 := by
    have h := F32.ax_toNat x
    unfold F32.wordOf at h
    rwa [hu] at h
  have eq : ∀ k : ℕ, k < 2 ^ 32 → (BitVec.ofNat 32 u = BitVec.ofNat 32 k ↔ u = k) := by
    intro k hk
    rw [← BitVec.toNat_inj, uxn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have c1 : (0x39800000#32).toNat = 0x39800000 := rfl
  have c2 : (0x3f800000#32).toNat = 0x3f800000 := rfl
  have hr : r = (if u % 2 ^ 31 < 0x39800000 then tinyAboveF (BitVec.ofNat 32 u)
      else if u % 2 ^ 31 < 0x3f800000 then
        if u = 0x3f083a1a then (ExecFloat.Binary.ofNatBits 0x3f0fa5b2,
          ExecFloat.Binary.ofNatBits 0x3f0fa5b3, ())
        else if u = 0xbf083a1a then (ExecFloat.Binary.ofNatBits 0xbf0fa5b3,
          ExecFloat.Binary.ofNatBits 0xbf0fa5b2, ())
        else asinKerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (BitVec.ofNat 32 u &&& 0x7fffffff#32) (.cons (BitVec.ofNat 32 u) (.cons x .nil)))
      else if u = 0x3f800000 then (ExecFloat.Binary.ofNatBits 0x3fc90fda,
          ExecFloat.Binary.ofNatBits 0x3fc90fdb, ())
      else if u = 0xbf800000 then (ExecFloat.Binary.ofNatBits 0xbfc90fdb,
          ExecFloat.Binary.ofNatBits 0xbfc90fda, ())
      else (ExecFloat.Binary.ofNatBits 0x7fc00000, ExecFloat.Binary.ofNatBits 0x7fc00000, ())) := by
    simp only [r, asinBody, exsIR, nanIR, Exp.evalM, Env.get, decide_eq_true_eq, hu, axn, c1, c2,
      tinyAbove_evalM, endsW_evalM, eq _ (show 0x3f083a1a < 2 ^ 32 by norm_num),
      eq _ (show 0xbf083a1a < 2 ^ 32 by norm_num), eq _ (show 0x3f800000 < 2 ^ 32 by norm_num),
      eq _ (show 0xbf800000 < 2 ^ 32 by norm_num), BitVec.toNat_ofNat]
  have pair : r.1 = r.1 ∧ True := ⟨rfl, trivial⟩
  have main : F32.Fin32 x → |F32.val x| ≤ 1 →
      F32.EnclX r.1 r.2.1 (Real.arcsin (F32.val x)) := by
    intro hx h1
    have a1 := abs_le_one hx h1
    rw [hu] at a1
    rw [hr]
    by_cases t : u % 2 ^ 31 < 0x39800000
    · rw [ite_eq_left t]
      have ht : |F32.val x| < 1 / 4096 := by
        refine (F32.tiny_test hx).1 ?_
        rw [hu, axn, c1]; exact t
      have := F32.tinyAbove_enclX Real.arcsin_neg (fun t h0 h1 =>
        ⟨(Mathri.Real.arcsin_tiny h0 h1).1, (Mathri.Real.arcsin_tiny h0 h1).2.le⟩) hx ht
      rwa [hu] at this
    rw [ite_eq_right t]
    by_cases k : u % 2 ^ 31 < 0x3f800000
    · rw [ite_eq_left k]
      by_cases e0 : u = 0x3f083a1a
      · rw [ite_eq_left e0]
        exact asin_k u _ _ (by rw [e0]; simp) hx h1 hu
      rw [ite_eq_right e0]
      by_cases e1 : u = 0xbf083a1a
      · rw [ite_eq_left e1]
        exact asin_k u _ _ (by rw [e1]; simp) hx h1 hu
      rw [ite_eq_right e1]
      obtain ⟨fy, y0, near⟩ := asin_near m hx (by rw [hu]; omega) (by rw [hu]; exact k)
        (by rw [hu]; exact e0) (by rw [hu]; exact e1)
      have hax : (F32.wordOf x &&& 0x7fffffff#32) = BitVec.ofNat 32 u &&& 0x7fffffff#32 := by
        rw [← hu, F32.wordOf]
      rw [hax] at fy y0 near
      obtain ⟨y, hy⟩ : ∃ y, y = asinKerCP m CR.CellPoly.AsinGen.W (BitVec.ofNat 32 u &&& 0x7fffffff#32) := ⟨_, rfl⟩
      rw [← hy] at fy y0 near
      have ev : asinKerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (BitVec.ofNat 32 u &&& 0x7fffffff#32) (.cons (BitVec.ofNat 32 u) (.cons x .nil))) =
          tailIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
            (.cons (if u < 2 ^ 31 then y else -y) (.cons (BitVec.ofNat 32 u &&& 0x7fffffff#32)
              (.cons (BitVec.ofNat 32 u) (.cons x .nil)))) := by
        rw [hy, show asinKerCP m CR.CellPoly.AsinGen.W (BitVec.ofNat 32 u &&& 0x7fffffff#32) =
          (asinKerCPIR CR.CellPoly.AsinGen.W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
            (.cons (BitVec.ofNat 32 u) (.cons x .nil)) from
          (asinKerCPIR_evalM m _ _ _).symm]
        have c31 : (0x80000000#32).toNat = 2 ^ 31 := rfl
        simp only [asinKerIR, Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, uxn, c31]
        rfl
      rw [ev]
      have sg := F32.val_word_sign x hx
      rw [hu] at sg
      have hv : F64.Fin64 (if u < 2 ^ 31 then y else -y) ∧
          F64.val (if u < 2 ^ 31 then y else -y) =
            if decide (2 ^ 31 ≤ u) = true then -F64.val y else F64.val y := by
        by_cases p : u < 2 ^ 31
        · rw [ite_eq_left p]
          exact ⟨fy, by rw [decide_eq_false (by omega), ite_eq_right Bool.false_ne_true]⟩
        · rw [ite_eq_right p]
          exact ⟨F64.neg_fin fy, by rw [decide_eq_true (by omega), ite_eq_left rfl, F64.val_neg fy]⟩
      have hA : Real.arcsin (F32.val x) =
          if decide (2 ^ 31 ≤ u) = true then -Real.arcsin |F32.val x|
          else Real.arcsin |F32.val x| := by
        by_cases p : u < 2 ^ 31
        · rw [decide_eq_false (by omega), ite_eq_right Bool.false_ne_true, abs_of_nonneg (sg.1 p)]
        · rw [decide_eq_true (by omega), ite_eq_left rfl, abs_of_nonpos (sg.2.1 (by omega)),
            Real.arcsin_neg, neg_neg]
      rw [hA]
      exact tail_spec m hv.1 near _ hv.2 _ _ _
    · rw [ite_eq_right k]
      by_cases p1 : u = 0x3f800000
      · rw [ite_eq_left p1]
        exact asin_k u _ _ (by rw [p1]; simp) hx h1 hu
      rw [ite_eq_right p1]
      have p2 : u = 0xbf800000 := by omega
      rw [ite_eq_left p2]
      exact asin_k u _ _ (by rw [p2]; simp) hx h1 hu
  refine ⟨main, fun hn => ?_, fun hx h0 => ?_⟩
  · have a1 : 0x3f800000 < u % 2 ^ 31 := by
      by_contra h
      exact hn (of_abs_le (by rw [hu]; omega))
    rw [hr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    change ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) = true ∧
      ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) = true
    decide +kernel
  · have z : u % 2 ^ 31 = 0 := by
      by_contra h
      exact (F32.val_word_sign x hx).2.2.1 (by rw [hu]; exact h) h0
    have t : u % 2 ^ 31 < 0x39800000 := by omega
    rw [hr, ite_eq_left t]
    unfold tinyAboveF
    have z' : (BitVec.ofNat 32 u &&& 0x7fffffff#32).toNat < (1#32).toNat := by
      rw [axn, z]; decide
    rw [ite_eq_left z']
    change (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 u).toNat,
      ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 u).toNat) = ((x, x) : Binary32 × Binary32)
    rw [uxn, ← hu, ExecFloat.Binary.ofNatBits_toNatBits]

private theorem acosBody_spec (m : Mode) (x : Binary32) :
    let r := acosBody.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    (F32.Fin32 x → |F32.val x| ≤ 1 → F32.EnclX r.1 r.2.1 (Real.arccos (F32.val x))) ∧
      (¬ (F32.Fin32 x ∧ |F32.val x| ≤ 1) →
        ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2.1 = true) := by
  intro r
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  have u32 : u < 2 ^ 32 := hu ▸ F32.bits32_lt x
  have uxn : (BitVec.ofNat 32 u).toNat = u := by rw [BitVec.toNat_ofNat]; omega
  have axn : (BitVec.ofNat 32 u &&& 0x7fffffff#32).toNat = u % 2 ^ 31 := by
    have h := F32.ax_toNat x
    unfold F32.wordOf at h
    rwa [hu] at h
  have eq : ∀ k : ℕ, k < 2 ^ 32 → (BitVec.ofNat 32 u = BitVec.ofNat 32 k ↔ u = k) := by
    intro k hk
    rw [← BitVec.toNat_inj, uxn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have az : (BitVec.ofNat 32 u &&& 0x7fffffff#32 = 0#32) ↔ u % 2 ^ 31 = 0 := by
    rw [← BitVec.toNat_inj, axn]; rfl
  have c2 : (0x3f800000#32).toNat = 0x3f800000 := rfl
  have hr : r = (if u % 2 ^ 31 = 0 then (ExecFloat.Binary.ofNatBits 0x3fc90fda,
          ExecFloat.Binary.ofNatBits 0x3fc90fdb, ())
      else if u % 2 ^ 31 < 0x3f800000 then
        if u = 0xbc406ccd then (ExecFloat.Binary.ofNatBits 0x3fca90b6,
          ExecFloat.Binary.ofNatBits 0x3fca90b7, ())
        else if u = 0x328885a3 then (ExecFloat.Binary.ofNatBits 0x3fc90fda,
          ExecFloat.Binary.ofNatBits 0x3fc90fdb, ())
        else if u = 0x39826222 then (ExecFloat.Binary.ofNatBits 0x3fc907b4,
          ExecFloat.Binary.ofNatBits 0x3fc907b5, ())
        else acosKerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (BitVec.ofNat 32 u &&& 0x7fffffff#32) (.cons (BitVec.ofNat 32 u) (.cons x .nil)))
      else if u = 0x3f800000 then (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0, ())
      else if u = 0xbf800000 then (ExecFloat.Binary.ofNatBits 0x40490fda,
          ExecFloat.Binary.ofNatBits 0x40490fdb, ())
      else (ExecFloat.Binary.ofNatBits 0x7fc00000, ExecFloat.Binary.ofNatBits 0x7fc00000, ())) := by
    simp only [r, acosBody, exsIR, nanIR, Exp.evalM, Env.get, decide_eq_true_eq, hu, axn, az, c2,
      endsW_evalM, eq _ (show 0xbc406ccd < 2 ^ 32 by norm_num),
      eq _ (show 0x328885a3 < 2 ^ 32 by norm_num), eq _ (show 0x39826222 < 2 ^ 32 by norm_num),
      eq _ (show 0x3f800000 < 2 ^ 32 by norm_num), eq _ (show 0xbf800000 < 2 ^ 32 by norm_num),
      BitVec.toNat_ofNat]
  refine ⟨fun hx h1 => ?_, fun hn => ?_⟩
  · have a1 := abs_le_one hx h1
    rw [hu] at a1
    rw [hr]
    by_cases z : u % 2 ^ 31 = 0
    · rw [ite_eq_left z]
      have : u = 0 ∨ u = 0x80000000 := by omega
      rcases this with e | e
      · exact acos_k u _ _ (by rw [e]; simp) hx h1 hu
      · exact acos_k u _ _ (by rw [e]; simp) hx h1 hu
    rw [ite_eq_right z]
    by_cases k : u % 2 ^ 31 < 0x3f800000
    · rw [ite_eq_left k]
      by_cases e2 : u = 0xbc406ccd
      · rw [ite_eq_left e2]
        exact acos_k u _ _ (by rw [e2]; simp) hx h1 hu
      rw [ite_eq_right e2]
      by_cases e0 : u = 0x328885a3
      · rw [ite_eq_left e0]
        exact acos_k u _ _ (by rw [e0]; simp) hx h1 hu
      rw [ite_eq_right e0]
      by_cases e1 : u = 0x39826222
      · rw [ite_eq_left e1]
        exact acos_k u _ _ (by rw [e1]; simp) hx h1 hu
      rw [ite_eq_right e1]
      have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by rw [hu]; exact z)
      obtain ⟨fy, y0, near⟩ := acos_near m hx hx0 (by rw [hu]; exact k)
        (by rw [hu]; exact e0) (by rw [hu]; exact e1) (by rw [hu]; exact e2)
      have hax : F32.wordOf x = BitVec.ofNat 32 u := by rw [← hu, F32.wordOf]
      rw [hax] at fy y0 near
      obtain ⟨y, hy⟩ : ∃ y, y = acosKerCPM m CR.CellPoly.AcosGen.W CR.CellPoly.AcosGen.Tn (BitVec.ofNat 32 u) := ⟨_, rfl⟩
      rw [← hy] at fy y0 near
      have ev : acosKerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (BitVec.ofNat 32 u &&& 0x7fffffff#32) (.cons (BitVec.ofNat 32 u) (.cons x .nil))) =
          tailIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
            (.cons y (.cons (BitVec.ofNat 32 u &&& 0x7fffffff#32)
              (.cons (BitVec.ofNat 32 u) (.cons x .nil)))) := by
        rw [hy, show acosKerCPM m CR.CellPoly.AcosGen.W CR.CellPoly.AcosGen.Tn (BitVec.ofNat 32 u) =
          (acosKerCPIR CR.CellPoly.AcosGen.W CR.CellPoly.AcosGen.Tn).evalM m
            (fun w => ExecFloat.Binary.ofNatBits w) (.cons (BitVec.ofNat 32 u) (.cons x .nil)) from
          (acosKerCPIR_evalM m _ _ _ _).symm]
        simp only [acosKerIR, Exp.evalM, Env.get, Env.pushT]
        rfl
      rw [ev]
      exact tail_spec m fy near false rfl _ _ _
    · rw [ite_eq_right k]
      by_cases p1 : u = 0x3f800000
      · rw [ite_eq_left p1]
        exact acos_k u _ _ (by rw [p1]; simp) hx h1 hu
      rw [ite_eq_right p1]
      have p2 : u = 0xbf800000 := by omega
      rw [ite_eq_left p2]
      exact acos_k u _ _ (by rw [p2]; simp) hx h1 hu
  · have a1 : 0x3f800000 < u % 2 ^ 31 := by
      by_contra h
      exact hn (of_abs_le (by rw [hu]; omega))
    rw [hr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    change ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) = true ∧
      ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) = true
    decide +kernel

theorem asinFn_spec (m : Mode) : AsinSpec32In (asinFn.runM m) :=
  ⟨fun x hx h1 => (asinBody_spec m x).1 hx h1, fun x hn => (asinBody_spec m x).2.1 hn,
    fun x hx h0 => (asinBody_spec m x).2.2 hx h0⟩

theorem acosFn_spec (m : Mode) : AcosSpec32In (acosFn.runM m) :=
  ⟨fun x hx h1 => (acosBody_spec m x).1 hx h1, fun x hn => (acosBody_spec m x).2 hn⟩

/-- `mathri_asinf_in` without FMA outside round-to-nearest. -/
def asinf_in : AnyModeIn where
  F := Mathri.Atan.asinfIn
  onRun := AsinSpec32In
  promise_iff f := by
    change AsinSpec32In f.run ↔ AsinSpec32In (f.runM .nearest)
    rw [Fn1I.runM_nearest]
  fn := asinFn
  implThm := "Mathri.Atan.F32.IN.Inst.asinf_in"
  anyMode := asinFn_spec
  theorem_ := "Mathri.Atan.F32.IN.AnyCr.asinf_in"

/-- `mathri_acosf_in` without FMA outside round-to-nearest. -/
def acosf_in : AnyModeIn where
  F := Mathri.Atan.acosfIn
  onRun := AcosSpec32In
  promise_iff f := by
    change AcosSpec32In f.run ↔ AcosSpec32In (f.runM .nearest)
    rw [Fn1I.runM_nearest]
  fn := acosFn
  implThm := "Mathri.Atan.F32.IN.Inst.acosf_in"
  anyMode := acosFn_spec
  theorem_ := "Mathri.Atan.F32.IN.AnyCr.acosf_in"

end Mathri.Atan.F32.IN.AnyCr
