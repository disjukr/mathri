/-
The certified programs of every rounding mode of the binary64 `rootn`, `x > 0` and `0 < |n| ≤ 2^53`:
`fix_spec`, what every `mathri_rootn_pN` keeps with the faithful program tried first, and
`rootnDir`, what `mathri_rootn_cr` tries first. The lemmas take the programs, with FMA (`f`) or
without, so that `NoFma.Inst` states the same.
-/
module

public import Mathri.Rootn.Promise
public import Mathri.Rootn.F64.FsInst
public import Mathri.Rootn.F64.P12.LiteInst
public import Mathri.Rootn.F64.P25.Inst
public import Mathri.Promise.Try
public import Mathri.Rootn.F64.AnyMode.Fn
public import Mathri.Pow.F64.AnyMode.Inst
public import Mathri.Rootn.Spec
import Mathri.Rootn.F64.FsFns
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Rootn.F64.AnyMode.Inst

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
    FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rootn (rootR)

set_option exponentiation.threshold 2000

def rootnFix : Fn2ND := rootnFixFn true T0 E256 "mathri_rootn_any"
def rootnCr0 : Fn2ND := rootnCrFn true T0 E256 "mathri_rootn_cr_any"

/-- A rounded program, and the first root of `x`, exact. -/
def rootnCrOf (g : Fn2ND) : Fn2ND := onN 1#64 xPos (v# 2) g

def rootnCr : Fn2ND := rootnCrOf rootnCr0

private theorem nan_isNaN : ExecFloat.Binary.isNaN nanD = true := by decide +kernel
private theorem nan_isNaN' :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) =
      true := by
  decide +kernel

/-- The kernel of `rootn`. -/
private theorem rootn_ker (md : Mode) (f : Bool) {x : Binary64} {n : BitVec 64} (h : pownDom x n = true)
    (hr : kRange (kTh md (yM md n) (rM md f T0 x) (s0M md T0 x))
      (kTl md f (yM md n) (rM md f T0 x) (s0M md T0 x) (llR md f T0 x n))) :
    ∃ X : ℝ, (2 : ℝ) ^ X = rootR (val x) n.toInt ∧
      KerOK f X (kH E256 md f (yM md n) (rM md f T0 x) (s0M md T0 x) (llR md f T0 x n))
        (kL E256 md f (yM md n) (rM md f T0 x) (s0M md T0 x) (llR md f T0 x n))
        (kTl md f (yM md n) (rM md f T0 x) (s0M md T0 x) (llR md f T0 x n)) := by
  obtain ⟨-, x0, -, fy, y1, y2, L, H, hX⟩ := rootn_red md f h
  have eX : (2 : ℝ) ^ (1 / (n.toInt : ℝ) * Real.logb 2 (val x)) = rootR (val x) n.toInt := by
    unfold rootR
    split_ifs with c
    · exact absurd c (not_lt.2 x0.le)
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) x0]
  exact ⟨_, eX, ker_spec md f H fy y1 y2 hX hr⟩

private theorem fix_of (f : Bool) (name : String) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} {n : BitVec 64}
    (h : ExecFloat.Binary.isNaN ((rootnFixFn f T0 E256 name).runM m x n) = false) :
    pownDom x n = true ∧ Fin64 ((rootnFixFn f T0 E256 name).runM m x n) ∧
      |val ((rootnFixFn f T0 E256 name).runM m x n) - rootR (val x) n.toInt| ≤
        ulp (rootR (val x) n.toInt) := by
  rw [rootnFixFn_runM] at h ⊢
  by_cases hd : pownDom x n = true
  swap
  · rw [ite_eq_right hd, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hd] at h ⊢
  unfold kRun at h ⊢
  by_cases hr : kRange (kTh m (yM m n) (rM m f T0 x) (s0M m T0 x))
    (kTl m f (yM m n) (rM m f T0 x) (s0M m T0 x) (llR m f T0 x n))
  swap
  · rw [ite_eq_right hr, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hr]
  obtain ⟨X, eX, K⟩ := rootn_ker m f hd hr
  exact ⟨hd, fix_of_ker f hm K eX⟩

/-- Within an ulp is within `2^p` ulp for `p ≥ 0`. -/
private theorem close_of_ulp {z : Binary64} {v : ℝ} {p : ℤ} (hp : 0 ≤ p) (f : Fin64 z)
    (e : |val z - v| ≤ ulp v) : Close64 z v p := by
  have hu : 0 ≤ ulp v := by
    obtain ⟨k, -, hk, -⟩ := ulp_spec v
    exact hk ▸ (zpow_pos (by norm_num) k).le
  exact .inl ⟨f, e.trans (le_mul_of_one_le_left hu (one_le_zpow₀ (by norm_num) hp))⟩

/-- **What `mathri_rootn_pN` keeps** when it tries the faithful program outside round-to-nearest. -/
theorem try_spec (f : Bool) (name : String) (c : CertifiedRootn) (hp : 0 ≤ c.p) (m : Mode)
    (hm : m.InC) :
    RootnSpec64F (fun x n => Kind.runTry .f64n c.fn (rootnFixFn f T0 E256 name) m (x, n))
      c.fn.fails c.p := by
  set prog := rootnFixFn f T0 E256 name with hprog
  have cases : ∀ x n, Kind.runTry .f64n c.fn prog m (x, n) = c.fn.run x n ∨
      (pownDom x n = true ∧ Fin64 (Kind.runTry .f64n c.fn prog m (x, n)) ∧
        |val (Kind.runTry .f64n c.fn prog m (x, n)) - rootR (val x) n.toInt| ≤
          ulp (rootR (val x) n.toInt)) := by
    intro x n
    unfold Kind.runTry
    split_ifs with h
    · right
      have hm' : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h0 | h0
        · exact absurd h0 h.1
        · exact h0
      exact fix_of f name hm' h.2
    · exact .inl rfl
  refine ⟨fun x n hd _ => ?_, ?_, fun x n _ _ => c.noFail x n⟩
  · beta_reduce
    rcases cases x n with e | ⟨-, f, e⟩
    · rw [e]; exact c.sound.1 x n hd
    · exact close_of_ulp hp f e
  · exact Mathri.Rootn.F64.rootnEnds_patch c.sound.2 fun x n => (cases x n).imp_right fun h => h.1

theorem fix_spec (c : CertifiedRootn) (hp : 0 ≤ c.p) (m : Mode) (hm : m.InC) :
    RootnSpec64F (fun x n => Kind.runTry .f64n c.fn rootnFix m (x, n)) c.fn.fails c.p :=
  try_spec true _ c hp m hm

/-- What the rounded program returns: NaN, or the root rounded in the mode. -/
private theorem cr0_of (f : Bool) (name : String) (m : Mode) (x : Binary64) (n : BitVec 64) :
    ExecFloat.Binary.isNaN ((rootnCrFn f T0 E256 name).runM m x n) = true ∨ (Fin64 x ∧
      (val x ≠ 0 ∧ n.toInt ≠ 0 ∧ (0 < val x ∨ n.toInt % 2 = 1)) ∧
        IsRound m (rootR (val x) n.toInt) ((rootnCrFn f T0 E256 name).runM m x n)) := by
  rw [rootnCrFn_runM]
  by_cases hd : pownDom x n = true
  swap
  · rw [ite_eq_right hd]; exact .inl nan_isNaN
  rw [ite_eq_left hd]
  unfold kRun
  by_cases hr : kRange (kTh m (yM m n) (rM m f T0 x) (s0M m T0 x))
    (kTl m f (yM m n) (rM m f T0 x) (s0M m T0 x) (llR m f T0 x n))
  swap
  · rw [ite_eq_right hr]; exact .inl nan_isNaN
  rw [ite_eq_left hr]
  obtain ⟨fx, x0, n0, -⟩ := rootn_red m f hd
  obtain ⟨X, eX, K⟩ := rootn_ker m f hd hr
  rcases cr_of_ker f m K eX with e | e
  · left; rw [e]; exact nan_isNaN'
  · exact .inr ⟨fx, ⟨x0.ne', n0, .inl x0⟩, e⟩

/-- `_cr` in the directed modes: the rounded program. -/
def rootnDirOf (f : Bool) (name thm : String) : TryDir where
  k := .f64n
  func := "rootn"
  F := .mk fun d => rootR d.1 d.2
  dom := fun d => d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ (0 < d.1 ∨ d.2 % 2 = 1)
  alt := rootnCrOf (rootnCrFn f T0 E256 name)
  anyMode := fun m _ d => by
    obtain ⟨x, n⟩ := d
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN ((rootnCrOf (rootnCrFn f T0 E256 name)).runM m x n) = true ∨ (Fin64 x ∧
      (val x ≠ 0 ∧ n.toInt ≠ 0 ∧ (0 < val x ∨ n.toInt % 2 = 1)) ∧
        IsRound m (rootR (val x) n.toInt) ((rootnCrOf (rootnCrFn f T0 E256 name)).runM m x n))
    refine onN_dir (P := fun r => Fin64 x ∧ (val x ≠ 0 ∧ n.toInt ≠ 0 ∧ (0 < val x ∨ n.toInt % 2 = 1)) ∧
      IsRound m (rootR (val x) n.toInt) r) (cr0_of f name m x n) fun h r g => ?_
    obtain ⟨fx, x0⟩ := xPos_spec g
    rw [h, show (1#64).toInt = 1 from rfl]
    refine ⟨fx, ⟨x0.ne', one_ne_zero, .inl x0⟩, ?_⟩
    rw [show rootR (val x) 1 = val x by
      unfold rootR; rw [ite_eq_right (not_lt.2 x0.le), Int.cast_one, div_one, Real.rpow_one]]
    exact isRound_self m fx x0.ne'
  theorem_ := thm

/-- `mathri_rootn_cr` in the directed modes. -/
def rootnDir : TryDir := rootnDirOf true "mathri_rootn_cr_any" "Mathri.Rootn.F64.AnyMode.Inst.rootnDir"

/-! ## The `_pN` -/

/-- `c` after `rootnFix` outside round-to-nearest. -/
def tryRootn (c : CertifiedRootn) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := rootn
  onRun f g a := match a with
    | .cr => RootnSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => RootnSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofRootn c
  alt := rootnFix
  anyMode m hm := fix_spec c hp m hm
  theorem_ := thm

def rootn_p0 : TryMode := tryRootn Mathri.Rootn.F64.FsInst.rootn_p0 (by decide)
  "Mathri.Rootn.F64.AnyMode.Inst.rootn_p0"

def rootn_p12 : TryMode := tryRootn Mathri.Rootn.F64.P12.LiteInst.rootn_p12 (by decide)
  "Mathri.Rootn.F64.AnyMode.Inst.rootn_p12"

def rootn_p25 : TryMode := tryRootn Mathri.Rootn.F64.P25.Inst.rootn_p25 (by decide)
  "Mathri.Rootn.F64.AnyMode.Inst.rootn_p25"

end Mathri.Rootn.F64.AnyMode.Inst
