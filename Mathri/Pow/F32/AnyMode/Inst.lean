/-
The programs of the caller's rounding mode for `mathri_powf_*` and `mathri_powrf_*`: the `TryMode`
of each `_pN` program (with FMA, or without in `NoFma`), and the `TryDir`s `powfDir`, `powrfDir` of
the correctly rounded ones.
-/
module

public import Mathri.Promise.Try
public import Mathri.Pow.Promise
public import Mathri.Pow.F32.AnyMode.Fn
public import Mathri.Log2.F64.Inst
public import Mathri.Pow.F32.ClampInst
public import Mathri.Pow.F32.P9.Inst
public import Mathri.Pow.F32.P9.NoFma
public import Mathri.Pow.F32.P14.Inst
public import Mathri.Pow.F32.P14.NoFma
import Mathri.Pow.F32.FastFns
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.F64.ModeRound
import Mathri.F32.Class
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Pow.F32.Fast FloatLib.Floats
    FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The table of `log2`. -/
def tab : List (BitVec 64) :=
  Fast.fkTab Log2.F64.Data.W.R Log2.F64.Data.W.Lh Log2.F64.Data.W.Ll

theorem tabOK :
    Log2.l64TabOK Log2.F64.Data.W.R Log2.F64.Data.W.Lh Log2.F64.Data.W.Ll = true :=
  Log2.F64.Inst.inst.tab

/-- The faithful program. -/
def pnFn (nf : Bool) (name : String) : Fn2 := ⟨name, powPnIR nf tab⟩

/-- The correctly rounded program. -/
def crFn (nf : Bool) (name : String) : Fn2 := ⟨name, powCrIR nf tab⟩

private theorem pn_run (nf : Bool) (name : String) (m : Mode) (x y : Binary32) :
    (pnFn nf name).runM m x y = powfPnM nf m tab x y :=
  powPnIR_evalM nf m tab x y

private theorem cr_run (nf : Bool) (name : String) (m : Mode) (x y : Binary32) :
    (crFn nf name).runM m x y = powfCrM nf m tab x y :=
  powCrIR_evalM nf m tab x y

/-- **The faithful program** is NaN or within `2^p` ulp, for every `p ≥ 0`, and NaN off its
domain. -/
private theorem pn_spec (nf : Bool) (name : String) (m : Mode) {p : ℤ} (hp : 0 ≤ p)
    {x y : Binary32} (h : ExecFloat.Binary.isNaN ((pnFn nf name).runM m x y) = false) :
    powfG'.evalP P0 (.cons y (.cons x .nil)) = true ∧
      Close32 ((pnFn nf name).runM m x y) (powR (F32.val x) (F32.val y)) p := by
  rw [pn_run] at h ⊢
  unfold powfPnM at h ⊢
  by_cases g : powfG'.evalP P0 (.cons y (.cons x .nil)) = true
  swap
  · rw [ite_eq_right g, nanF_isNaN] at h; exact (Bool.false_ne_true h.symm).elim
  rw [ite_eq_left g] at h ⊢
  refine ⟨g, ?_⟩
  obtain ⟨ft, et, -, -⟩ := powT_spec nf m tabOK g
  rcases pnM_spec m hp ft et with n | c
  · exact (Bool.false_ne_true (h.symm.trans n)).elim
  · rwa [two_X (powfG'_ends g).2.1] at c

/-- A `_pN` program of `powf` with the faithful program outside round-to-nearest. -/
def tryPowf (c : CertifiedPowf) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) : TryMode where
  F := Pow.powf
  onRun f _ a := match a with
    | .cr => PowSpec32CR fun x y => f (x, y)
    | .p n => PowSpec32 (fun x y => f (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowf c
  alt := pnFn nf name
  anyMode m _ := by
    change PowSpec32 (fun x y => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((pnFn nf name).runM m x y) = false
      then (pnFn nf name).runM m x y else c.fn.run x y) c.p
    refine ⟨fun x y hd => ?_, powEnds_patch c.sound.2 fun x y => ?_⟩
    · dsimp only
      split_ifs with h
      · exact (pn_spec nf name m hp h.2).2
      · exact c.sound.1 x y hd
    · split_ifs with h
      · exact .inr (pn_spec nf name m le_rfl h.2).1
      · exact .inl rfl
  theorem_ := thm

/-- A `_pN` program of `powrf` with the faithful program outside round-to-nearest. -/
def tryPowrf (c : CertifiedPowrf) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) : TryMode where
  F := Pow.powrf
  onRun f _ a := match a with
    | .cr => PowrSpec32CR fun x y => f (x, y)
    | .p n => PowrSpec32 (fun x y => f (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowrf c
  alt := pnFn nf name
  anyMode m _ := by
    change PowrSpec32 (fun x y => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((pnFn nf name).runM m x y) = false
      then (pnFn nf name).runM m x y else c.fn.run x y) c.p
    refine ⟨fun x y hd => ?_, powrEnds_patch c.sound.2 fun x y => ?_⟩
    · dsimp only
      split_ifs with h
      · exact (pn_spec nf name m hp h.2).2
      · exact c.sound.1 x y hd
    · split_ifs with h
      · exact .inr (pn_spec nf name m le_rfl h.2).1
      · exact .inl rfl
  theorem_ := thm

/-! ## Correctly rounded -/

/-- `x^1` and `x^2` of the exact test, rounded in `m`. -/
private theorem fb_spec (m : Mode) {x y : Binary32} (hx : F32.Fin32 x) (x0 : 0 < F32.val x) :
    ExecFloat.Binary.isNaN (powFb m x y) = true ∨
      F32.IsRound m ((2 : ℝ) ^ (F32.val y * Real.logb 2 (F32.val x))) (powFb m x y) := by
  rw [two_X x0]
  unfold powR
  obtain ⟨fa, va⟩ := extM_spec m hx
  have xm : F32.val x ≤ F32.maxR := (le_abs_self _).trans (F32.abs_val_le_max hx)
  have word : ∀ w : ℕ, BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) = BitVec.ofNat 32 w →
      w < 2 ^ 32 → y = ExecFloat.Binary.ofNatBits w := by
    intro w h hw
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt _),
      Nat.mod_eq_of_lt hw] at this
    rw [← ExecFloat.Binary.ofNatBits_toNatBits y, this]
  unfold powFb
  by_cases c1 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) = 0x3f800000#32
  · rw [ite_eq_left c1]
    right
    have y1 : F32.val y = 1 := by
      rw [word _ c1 (by norm_num)]
      have := (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
      exact this.trans (by push_cast; rfl)
    rw [y1, Real.rpow_one, ← va]
    exact F64.rndM_isRound m fa (va ▸ x0) (va ▸ xm) (va ▸ x0) rfl
  rw [ite_eq_right c1]
  by_cases c2 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) = 0x40000000#32
  swap
  · rw [ite_eq_right c2]; exact .inl nanF_isNaN
  rw [ite_eq_left c2]
  have y2 : F32.val y = 2 := by
    rw [word _ c2 (by norm_num)]
    have := (F32.of_decodes (w := 0x40000000) (q := 2) (by decide +kernel)).2
    exact this.trans (by push_cast; rfl)
  have g : OnGrid (val (extM m x) * val (extM m x)) := by
    obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
    have b : |n * n| < 2 ^ 53 := by
      have a : |n| ≤ 2 ^ 24 := by omega
      rw [abs_mul]
      exact (mul_le_mul a a (abs_nonneg _) (by positivity)).trans_lt (by norm_num)
    have := onGrid_of_int (n * n) (e + e) b (by omega)
    rw [va, hv]
    rwa [show (n : ℝ) * 2 ^ e * ((n : ℝ) * 2 ^ e) = ((n * n : ℤ) : ℝ) * 2 ^ (e + e) by
      rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  have sb : |val (extM m x) * val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    have a : |F32.val x| ≤ 2 ^ (128 : ℤ) := Mathri.Pow.abs_le_128 hx
    rw [va, abs_mul]
    exact (mul_le_mul a a (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fs, vs⟩ := mulM_exact m fa fa sb g
  by_cases c3 : mul64M m (extM m x) (extM m x) < f64w wTop
  swap
  · rw [ite_eq_right c3]; exact .inl nanF_isNaN
  rw [ite_eq_left c3]
  right
  have e2 : F32.val x ^ F32.val y = val (mul64M m (extM m x) (extM m x)) := by
    rw [y2, Real.rpow_two, sq]
    change _ = val (ExecFloat.Binary.mul (extM m x) (extM m x) m)
    rw [vs, va]
  have s0 : 0 < val (mul64M m (extM m x) (extM m x)) := by
    rw [← e2]; exact Real.rpow_pos_of_pos x0 _
  have sm : val (mul64M m (extM m x) (extM m x)) ≤ F32.maxR := by
    have t := (of_decodes (w := wTop) (q := 2 ^ 128 - 2 ^ 108) (by decide +kernel))
    have := (lt_iff fs t.1).1 c3
    change _ < val (f64w wTop) at this
    rw [show val (f64w wTop) = _ from t.2] at this
    refine this.le.trans ?_
    rw [F32.maxR, F32.posMax_eq]; push_cast; norm_num
  rw [e2]
  exact F64.rndM_isRound m fs s0 sm s0 rfl

/-- **The correctly rounded program** is NaN, or `x^y` rounded in the mode, on its domain. -/
private theorem cr_spec (nf : Bool) (name : String) (m : Mode) (x y : Binary32) :
    ExecFloat.Binary.isNaN ((crFn nf name).runM m x y) = true ∨
      (F32.Fin32 x ∧ F32.Fin32 y ∧ 0 < F32.val x ∧
        F32.IsRound m (powR (F32.val x) (F32.val y)) ((crFn nf name).runM m x y)) := by
  rw [cr_run]
  unfold powfCrM
  by_cases g : powfG'.evalP P0 (.cons y (.cons x .nil)) = true
  swap
  · rw [ite_eq_right g]; exact .inl nanF_isNaN
  rw [ite_eq_left g]
  obtain ⟨fx, x0, -, fy, -⟩ := powfG'_ends g
  obtain ⟨ft, et, X0, XB⟩ := powT_spec nf m tabOK g
  have v1 : val (f64w wOne) = 1 := by
    have := F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at this; exact this.2
  have fb := fb_spec m (y := y) fx x0
  rw [← one_mul ((2 : ℝ) ^ (F32.val y * Real.logb 2 (F32.val x))), ← v1] at fb
  rcases crM_spec m ft (.inl rfl) X0 XB et fb with n | c
  · exact .inl n
  · rw [v1, one_mul, two_X x0] at c
    exact .inr ⟨fx, fy, x0, c⟩

/-- `mathri_powf_cr` outside round-to-nearest: with FMA, or without (`nf`). -/
def powfTryDir (nf : Bool) (name thm : String) : TryDir where
  k := .f32x2
  func := "powf"
  F := .mk fun p : ℝ × ℝ => powR p.1 p.2
  dom p := p.1 ≠ 0 ∧ (0 < p.1 ∨ IsInt p.2)
  alt := crFn nf name
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((crFn nf name).runM m d.1 d.2) = true ∨ _
    refine (cr_spec nf _ m d.1 d.2).imp_right fun ⟨fx, fy, x0, r⟩ => ?_
    refine ⟨⟨fx, fy⟩, ⟨x0.ne', .inl x0⟩, ?_⟩
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℝ => powR p.1 p.2).out (F32.val d.1, F32.val d.2))
      ((crFn nf name).runM m d.1 d.2)
    rw [Erased.out_mk]; exact r
  theorem_ := thm

/-- `mathri_powrf_cr` outside round-to-nearest, as `powfTryDir`. -/
def powrfTryDir (nf : Bool) (name thm : String) : TryDir where
  k := .f32x2
  func := "powrf"
  F := .mk fun p : ℝ × ℝ => powR p.1 p.2
  dom p := 0 < p.1
  alt := crFn nf name
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((crFn nf name).runM m d.1 d.2) = true ∨ _
    refine (cr_spec nf _ m d.1 d.2).imp_right fun ⟨fx, fy, x0, r⟩ => ?_
    refine ⟨⟨fx, fy⟩, x0, ?_⟩
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℝ => powR p.1 p.2).out (F32.val d.1, F32.val d.2))
      ((crFn nf name).runM m d.1 d.2)
    rw [Erased.out_mk]; exact r
  theorem_ := thm

def powfDir : TryDir := powfTryDir false "mathri_powf_cr_any" "Mathri.Pow.F32.Any.powfDir"

def powrfDir : TryDir := powrfTryDir false "mathri_powrf_cr_any" "Mathri.Pow.F32.Any.powrfDir"

/-! ## The instances -/

def powf_p0 : TryMode := tryPowf ClampInst.powf_p0_f64 (by decide) false "mathri_powf_p0_any"
  "Mathri.Pow.F32.Any.powf_p0"
def powf_p7 : TryMode := tryPowf ClampInst.powf_p7 (by decide) false "mathri_powf_p7_any"
  "Mathri.Pow.F32.Any.powf_p7"
def powf_p9 : TryMode := tryPowf P9.Inst.powf_p9 (by decide) false "mathri_powf_p9_any"
  "Mathri.Pow.F32.Any.powf_p9"
def powf_p14 : TryMode := tryPowf P14.Inst.powf_p14 (by decide) false "mathri_powf_p14_any"
  "Mathri.Pow.F32.Any.powf_p14"
def powf_p14_f64 : TryMode := tryPowf ClampInst.powf_p14_f64 (by decide) false
  "mathri_powf_p14_f64_any" "Mathri.Pow.F32.Any.powf_p14_f64"

def powrf_p0 : TryMode := tryPowrf ClampInst.powrf_p0_f64 (by decide) false "mathri_powrf_p0_any"
  "Mathri.Pow.F32.Any.powrf_p0"
def powrf_p7 : TryMode := tryPowrf ClampInst.powrf_p7 (by decide) false "mathri_powrf_p7_any"
  "Mathri.Pow.F32.Any.powrf_p7"
def powrf_p9 : TryMode := tryPowrf P9.Inst.powrf_p9 (by decide) false "mathri_powrf_p9_any"
  "Mathri.Pow.F32.Any.powrf_p9"
def powrf_p14 : TryMode := tryPowrf P14.Inst.powrf_p14 (by decide) false "mathri_powrf_p14_any"
  "Mathri.Pow.F32.Any.powrf_p14"
def powrf_p14_f64 : TryMode := tryPowrf ClampInst.powrf_p14_f64 (by decide) false
  "mathri_powrf_p14_f64_any" "Mathri.Pow.F32.Any.powrf_p14_f64"

namespace NoFma

def powf_p0 : TryMode := tryPowf ClampInst.NoFma.powf_p0_f64 (by decide) true
  "mathri_powf_p0_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p0"
def powf_p7 : TryMode := tryPowf ClampInst.NoFma.powf_p7 (by decide) true
  "mathri_powf_p7_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p7"
def powf_p9 : TryMode := tryPowf P9.NoFma.powf_p9 (by decide) true
  "mathri_powf_p9_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p9"
def powf_p14 : TryMode := tryPowf P14.NoFma.powf_p14 (by decide) true
  "mathri_powf_p14_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p14"
def powf_p14_f64 : TryMode := tryPowf ClampInst.NoFma.powf_p14_f64 (by decide) true
  "mathri_powf_p14_f64_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p14_f64"

def powrf_p0 : TryMode := tryPowrf ClampInst.NoFma.powrf_p0_f64 (by decide) true
  "mathri_powrf_p0_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p0"
def powrf_p7 : TryMode := tryPowrf ClampInst.NoFma.powrf_p7 (by decide) true
  "mathri_powrf_p7_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p7"
def powrf_p9 : TryMode := tryPowrf P9.NoFma.powrf_p9 (by decide) true
  "mathri_powrf_p9_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p9"
def powrf_p14 : TryMode := tryPowrf P14.NoFma.powrf_p14 (by decide) true
  "mathri_powrf_p14_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p14"
def powrf_p14_f64 : TryMode := tryPowrf ClampInst.NoFma.powrf_p14_f64 (by decide) true
  "mathri_powrf_p14_f64_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p14_f64"

def powfDir : TryDir :=
  powfTryDir true "mathri_powf_cr_nofma_any" "Mathri.Pow.F32.Any.NoFma.powfDir"

def powrfDir : TryDir :=
  powrfTryDir true "mathri_powrf_cr_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrfDir"

end NoFma

end Mathri.Pow.F32.Any
