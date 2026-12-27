/-
The certified programs of every rounding mode of the binary64 `compoundn`: `fix_spec`, what every
`mathri_compoundn_pN` keeps with the faithful program tried first, and `compoundnDir`, what
`mathri_compoundn_cr` tries first. The lemmas take the programs, with FMA (`f`) or
without, so that `NoFma.Inst` states the same.
-/
module

public import Mathri.Compoundn.Promise
public import Mathri.Compoundn.F64.FsInst
public import Mathri.Compoundn.F64.P12.LiteInst
public import Mathri.Compoundn.F64.P25.Inst
public import Mathri.Promise.Try
public import Mathri.Compoundn.F64.AnyMode.Fn
public import Mathri.Pow.F64.AnyMode.Inst
public import Mathri.Compoundn.Spec
import Mathri.Compoundn.Patch
import Mathri.Pow.F64.CR.FastFns
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Compoundn.F64.AnyMode.Inst

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Compoundn.F64 (cnG_dom)
open Mathri.Pow.F64.Fs (w1)

set_option exponentiation.threshold 2000

def compoundnFix0 : Fn2ND := compoundnFixFn true T0 E256 "mathri_compoundn_any"
def compoundnCr0 : Fn2ND := compoundnCrFn true T0 E256 "mathri_compoundn_cr_any"

/-- What `cnG` asks of `x`: `2^-50 ≤ |x|`, `-1 < x`, on `[r, n, x]`. -/
def cnX : Exp [.f64, .u64, .f64] .bool :=
  .eq (.or
    (.ite (.ult (.isub (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64)) (.word 0x3cd0000000000000#64))
      (.word 0x3b40000000000000#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.bits64 (v# 2)) (.word 0xbff0000000000000#64)) (.word 0#64) (.word 1#64))) (.word 0#64)

/-- `compoundnFix0`, and `(1 + x)^0 = 1`. -/
def compoundnFix : Fn2ND := onN 0#64 cnX oneE compoundnFix0

/-- A rounded program, and `(1 + x)^0 = 1`, `(1 + x)^1` by one sum. -/
def compoundnCrOf (g : Fn2ND) : Fn2ND :=
  onN 1#64 cnX (.add64 (.f64 w1) (v# 2)) (onN 0#64 cnX oneE g)

def compoundnCr : Fn2ND := compoundnCrOf compoundnCr0

theorem cnX_spec {m : Mode} {r x : Binary64} {n : BitVec 64}
    (h : cnX.evalM m (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))
      (.cons r (.cons n (.cons x .nil))) = true) :
    Fin64 x ∧ -1 + 1 / 2 ^ 53 ≤ val x ∧ 1 / 2 ^ 50 ≤ |val x| ∧ |val x| ≤ 2 ^ 898 := by
  have g : Mathri.Compoundn.F64.cnG.evalP Mathri.Pow.F64.Fs.P0 (.cons 1#64 (.cons x .nil)) = true := by
    have z : (if decide ((1#64 + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat) = true then 0#64
        else 1#64) = 0#64 := by decide
    have z' : (if decide (1#64 = 0#64) = true then 1#64 else 0#64) = 0#64 := by decide
    refine decide_eq_true ?_
    refine (congrArg₂ (· ||| ·) (congrArg₂ (· ||| ·) (of_decide_eq_true h) z) z').trans ?_
    change (0#64 ||| 0#64 ||| 0#64 : BitVec 64) = 0#64
    decide
  obtain ⟨a, b, c, d, -⟩ := cnG_dom g
  exact ⟨a, b, c, d⟩

private theorem nan_isNaN : ExecFloat.Binary.isNaN nanD = true := by decide +kernel
private theorem nan_isNaN' :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) =
      true := by
  decide +kernel

/-- The kernel of `compoundn`. -/
private theorem cn_ker (md : Mode) (f : Bool) {x : Binary64} {n : BitVec 64} (h : cnDom x n = true)
    (hr : kRange (kTh md (cvt64M md n) (rC md f T0 x) (s0M md T0 (xM md x)))
      (kTl md f (cvt64M md n) (rC md f T0 x) (s0M md T0 (xM md x)) (llC md f T0 x))) :
    ∃ X : ℝ, (2 : ℝ) ^ X = (1 + val x) ^ n.toInt ∧
      KerOK f X (kH E256 md f (cvt64M md n) (rC md f T0 x) (s0M md T0 (xM md x)) (llC md f T0 x))
        (kL E256 md f (cvt64M md n) (rC md f T0 x) (s0M md T0 (xM md x)) (llC md f T0 x))
        (kTl md f (cvt64M md n) (rC md f T0 x) (s0M md T0 (xM md x)) (llC md f T0 x)) := by
  obtain ⟨-, xm, -, -, fy, vy, y1, y2, H⟩ := compoundn_red md f h
  have p : 0 < 1 + val x := by linarith only [xm]
  have eX : (2 : ℝ) ^ (val (cvt64M md n) * Real.logb 2 (1 + val x)) = (1 + val x) ^ n.toInt := by
    rw [vy, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) p,
      Real.rpow_intCast]
  refine ⟨_, eX, ker_spec md f H fy y1 y2 ?_ hr⟩
  rw [sub_self, abs_zero]; positivity

private theorem fix_of (f : Bool) (name : String) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} {n : BitVec 64}
    (h : ExecFloat.Binary.isNaN ((compoundnFixFn f T0 E256 name).runM m x n) = false) :
    cnDom x n = true ∧ Fin64 ((compoundnFixFn f T0 E256 name).runM m x n) ∧
      |val ((compoundnFixFn f T0 E256 name).runM m x n) - (1 + val x) ^ n.toInt| ≤
        ulp ((1 + val x) ^ n.toInt) := by
  rw [compoundnFixFn_runM] at h ⊢
  by_cases hd : cnDom x n = true
  swap
  · rw [ite_eq_right hd, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hd] at h ⊢
  unfold kRun at h ⊢
  by_cases hr : kRange (kTh m (cvt64M m n) (rC m f T0 x) (s0M m T0 (xM m x)))
    (kTl m f (cvt64M m n) (rC m f T0 x) (s0M m T0 (xM m x)) (llC m f T0 x))
  swap
  · rw [ite_eq_right hr, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hr]
  obtain ⟨X, eX, K⟩ := cn_ker m f hd hr
  exact ⟨hd, fix_of_ker f hm K eX⟩

/-- Within an ulp is within `2^p` ulp for `p ≥ 0`. -/
private theorem close_of_ulp {z : Binary64} {v : ℝ} {p : ℤ} (hp : 0 ≤ p) (f : Fin64 z)
    (e : |val z - v| ≤ ulp v) : Close64 z v p := by
  have hu : 0 ≤ ulp v := by
    obtain ⟨k, -, hk, -⟩ := ulp_spec v
    exact hk ▸ (zpow_pos (by norm_num) k).le
  exact .inl ⟨f, e.trans (le_mul_of_one_le_left hu (one_le_zpow₀ (by norm_num) hp))⟩

/-- **What `mathri_compoundn_pN` keeps** when it tries `(1 + x)^0 = 1`, else the faithful program,
outside round-to-nearest. -/
theorem try_spec (f : Bool) (name : String) (c : CertifiedCompoundn) (hp : 0 ≤ c.p) (m : Mode)
    (hm : m.InC) :
    CompoundnSpec64 (fun x n =>
      Kind.runTry .f64n c.fn (onN 0#64 cnX oneE (compoundnFixFn f T0 E256 name)) m (x, n)) c.p := by
  set prog := compoundnFixFn f T0 E256 name with hprog
  have cases0 : ∀ x n, Kind.runTry .f64n c.fn prog m (x, n) = c.fn.run x n ∨
      (cnDom x n = true ∧ Fin64 (Kind.runTry .f64n c.fn prog m (x, n)) ∧
        |val (Kind.runTry .f64n c.fn prog m (x, n)) - (1 + val x) ^ n.toInt| ≤
          ulp ((1 + val x) ^ n.toInt)) := by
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
  have cases : ∀ x n, Kind.runTry .f64n c.fn (onN 0#64 cnX oneE prog) m (x, n) = c.fn.run x n ∨
      (cnDom x n = true ∧ Fin64 (Kind.runTry .f64n c.fn (onN 0#64 cnX oneE prog) m (x, n)) ∧
        |val (Kind.runTry .f64n c.fn (onN 0#64 cnX oneE prog) m (x, n)) - (1 + val x) ^ n.toInt| ≤
          ulp ((1 + val x) ^ n.toInt)) := by
    intro x n
    have hs := onN_try (k := 0#64) (g := cnX) (e := oneE) (f := prog) (m := m) (x := x) (n := n)
      (c := c.fn) fun h r g => by
        obtain ⟨fx, x1, -⟩ := cnX_spec g
        rw [h]
        refine (c.sound.2.1 x ?_).symm
        rintro (⟨-, a⟩ | ⟨⟨a, -⟩, -⟩)
        · linarith only [a, x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
        · rw [show ExecFloat.Binary.isFinite x = true from fx] at a; cases a
    rcases hs with h | h
    · exact .inl h
    · rw [h]; exact cases0 x n
  refine ⟨fun x n hd => ?_, ?_⟩
  · beta_reduce
    rcases cases x n with e | ⟨-, f, e⟩
    · rw [e]; exact c.sound.1 x n hd
    · exact close_of_ulp hp f e
  · refine CompoundnEnds.patch c.sound.2 Mathri.Pow.F64.Fs.nan_fin64 fun x n => (cases x
      n).imp_right fun h => ?_
    have hg : Mathri.Compoundn.F64.cnG.evalP Mathri.Pow.F64.Fs.P0 (.cons n (.cons x .nil)) =
      true := h.1
    obtain ⟨fx, x1, x2, -, hn0, -⟩ := cnG_dom hg
    refine ⟨fx, ?_, fun h => ?_, hn0⟩
    · linarith only [x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
    · rw [h, abs_zero] at x2; norm_num at x2

theorem fix_spec (c : CertifiedCompoundn) (hp : 0 ≤ c.p) (m : Mode) (hm : m.InC) :
    CompoundnSpec64 (fun x n => Kind.runTry .f64n c.fn compoundnFix m (x, n)) c.p :=
  try_spec true _ c hp m hm

/-- What the rounded program returns: NaN, or the power rounded in the mode. -/
private theorem cr0_of (f : Bool) (name : String) (m : Mode) (x : Binary64) (n : BitVec 64) :
    ExecFloat.Binary.isNaN ((compoundnCrFn f T0 E256 name).runM m x n) = true ∨ (Fin64 x ∧
      (-1 < val x ∧ val x ≠ 0) ∧
        IsRound m ((1 + val x) ^ n.toInt) ((compoundnCrFn f T0 E256 name).runM m x n)) := by
  rw [compoundnCrFn_runM]
  by_cases hd : cnDom x n = true
  swap
  · rw [ite_eq_right hd]; exact .inl nan_isNaN
  rw [ite_eq_left hd]
  unfold kRun
  by_cases hr : kRange (kTh m (cvt64M m n) (rC m f T0 x) (s0M m T0 (xM m x)))
    (kTl m f (cvt64M m n) (rC m f T0 x) (s0M m T0 (xM m x)) (llC m f T0 x))
  swap
  · rw [ite_eq_right hr]; exact .inl nan_isNaN
  rw [ite_eq_left hr]
  obtain ⟨fx, xm, x0, -⟩ := compoundn_red m f hd
  obtain ⟨X, eX, K⟩ := cn_ker m f hd hr
  rcases cr_of_ker f m K eX with e | e
  · left; rw [e]; exact nan_isNaN'
  · exact .inr ⟨fx, ⟨xm, x0⟩, e⟩

/-- `1 + x` in the mode. -/
theorem isRound_succ (m : Mode) {x : Binary64} (fx : Fin64 x) (x1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (x3 : |val x| ≤ 2 ^ 898) : IsRound m (1 + val x) (xM m x) := by
  have o := of_decodes (w := w1) (q := 1) (by decide +kernel)
  have v1 : val (d64 w1) = 1 := by unfold d64; rw [o.2]; norm_num
  have p1 : (1 : ℝ) / 2 ^ 53 ≤ 1 + val x := by linarith only [x1]
  have p0 : 0 < 1 + val x := lt_of_lt_of_le (by positivity) p1
  have hi : 1 + val x ≤ 2 ^ 899 := by
    refine (add_le_add le_rfl (abs_le.1 x3).2).trans ?_
    rw [show (2 : ℝ) ^ 899 = 2 ^ 898 + 2 ^ 898 by rw [pow_succ]; ring]
    exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl
  obtain ⟨fX, vX⟩ := addM_spec m o.1 fx (by
    rw [show val _ = 1 from v1, abs_of_pos p0]; exact hi.trans (by norm_num))
  rw [show val _ = 1 from v1] at vX
  refine isRound_mid fX vX ?_ ?_ <;> rw [abs_of_pos p0]
  · exact le_trans (by norm_num) p1
  · exact hi.trans (by norm_num)

/-- `_cr` in the directed modes: the rounded program. -/
def compoundnDirOf (f : Bool) (name thm : String) : TryDir where
  k := .f64n
  func := "compoundn"
  F := .mk fun d => (1 + d.1) ^ d.2
  dom := fun d => -1 < d.1 ∧ d.1 ≠ 0
  alt := compoundnCrOf (compoundnCrFn f T0 E256 name)
  anyMode := fun m _ d => by
    obtain ⟨x, n⟩ := d
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN ((compoundnCrOf (compoundnCrFn f T0 E256 name)).runM m x n) = true ∨
      (Fin64 x ∧ (-1 < val x ∧ val x ≠ 0) ∧
        IsRound m ((1 + val x) ^ n.toInt) ((compoundnCrOf (compoundnCrFn f T0 E256 name)).runM m x n))
    have dom : ∀ {r}, cnX.evalM m (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))
        (.cons r (.cons n (.cons x .nil))) = true → -1 < val x ∧ val x ≠ 0 := fun g => by
      obtain ⟨-, x1, x2, -⟩ := cnX_spec g
      refine ⟨by linarith only [x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity], fun h => ?_⟩
      rw [h, abs_zero] at x2; norm_num at x2
    refine onN_dir (P := fun r => Fin64 x ∧ (-1 < val x ∧ val x ≠ 0) ∧ IsRound m ((1 + val x) ^ n.toInt) r)
      (onN_dir (P := fun r => Fin64 x ∧ (-1 < val x ∧ val x ≠ 0) ∧ IsRound m ((1 + val x) ^ n.toInt) r)
        (cr0_of f name m x n) fun h r g => ?_) fun h r g => ?_
    · refine ⟨(cnX_spec g).1, dom g, ?_⟩
      rw [h, show (0#64).toInt = 0 from rfl, zpow_zero]
      exact isRound_one m
    · obtain ⟨fx, x1, -, x3⟩ := cnX_spec g
      refine ⟨fx, dom g, ?_⟩
      rw [h, show (1#64).toInt = 1 from rfl, zpow_one]
      exact isRound_succ m fx x1 x3
  theorem_ := thm

/-- `mathri_compoundn_cr` in the directed modes. -/
def compoundnDir : TryDir :=
  compoundnDirOf true "mathri_compoundn_cr_any" "Mathri.Compoundn.F64.AnyMode.Inst.compoundnDir"

/-! ## The `_pN` -/

/-- `c` after `compoundnFix` outside round-to-nearest. -/
def tryCompoundn (c : CertifiedCompoundn) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := compoundn
  onRun f g a := match a with
    | .cr => CompoundnSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => CompoundnSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofCompoundn c
  alt := compoundnFix
  anyMode m hm := by
    have h := fix_spec c hp m hm
    exact ⟨fun x n hd _ => h.1 x n hd, h.2, fun x n _ => c.noFail x n⟩
  theorem_ := thm

def compoundn_p0 : TryMode := tryCompoundn Mathri.Compoundn.F64.FsInst.compoundn_p0 (by decide)
  "Mathri.Compoundn.F64.AnyMode.Inst.compoundn_p0"

def compoundn_p12 : TryMode := tryCompoundn Mathri.Compoundn.F64.P12.LiteInst.compoundn_p12 (by decide)
  "Mathri.Compoundn.F64.AnyMode.Inst.compoundn_p12"

def compoundn_p25 : TryMode := tryCompoundn Mathri.Compoundn.F64.P25.Inst.compoundn_p25 (by decide)
  "Mathri.Compoundn.F64.AnyMode.Inst.compoundn_p25"

end Mathri.Compoundn.F64.AnyMode.Inst
