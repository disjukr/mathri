/-
`p0` without unpredictable branches, the programs: the gate, then the kernel of `Mathri.Pow.F64.SelP0Ker` on
`|x|`, and the old program, cold, where the gate fails or the kernel's flag is not `0`. `pow` and `powr` take
the gates of `Mathri.Pow.F64.SelKer`. In `pown`, `|n| > 2^53` (`n` then rounds) goes to the old program only for
`|th| < 1080`, by the flag.
-/
module

public import Mathri.Pow.F64.SelP0Ker
public import Mathri.Pow.F64.SelFns
public import Mathri.Pow.F64.CR.FastFns
public import Mathri.Pow.F32.ClampFns
import Mathri.Pow.F64.SelP0Spec
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F32.Shell
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64.Fs (P0 fsExp)
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK ddIn rOf)

/-! ## The program in front -/

/-- `k` gives a value and a flag: `slow` runs, cold, where `g` fails or the flag is not `0`. -/
def frontP {α : Ty} (g : Exp [α, .f64] .bool) (k : Exp [α, .f64] (.tup [.f64, .u64]))
    (name : String) (slow : Exp [α, .f64] .f64) : Exp [α, .f64] .f64 :=
  .ite g (.unpack (names := ["value", "cold"]) k
      (.ite (.expect (.eq (.var .zero) (.word 0#64)) true) (.var (.succ .zero))
        (.call (ps := [.f64, α]) (params := argNames α) name .cold slow
          (.tcons (.var (.succ (.succ (.succ .zero)))) (.tcons (.var (.succ (.succ .zero))) .tnil)))))
    (.call (ps := [.f64, α]) (params := argNames α) name .cold slow (.tcons (.var (.succ .zero)) (.tcons (.var
        .zero) .tnil)))

theorem frontP_eval {α : Ty} (g : Exp [α, .f64] .bool) (k : Exp [α, .f64] (.tup [.f64, .u64]))
    (name : String) (slow : Exp [α, .f64] .f64) (pool : Nat → Binary32) (ρ : Env [α, .f64]) :
    (frontP g k name slow).evalP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.1 = 0#64 then (k.evalP pool ρ).1 else slow.evalP pool ρ := by
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [frontP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; simp_all)

theorem frontP_fails {α : Ty} (g : Exp [α, .f64] .bool) (hg : g.hasFail = false)
    (k : Exp [α, .f64] (.tup [.f64, .u64])) (hk : k.hasFail = false) (name : String)
    (slow : Exp [α, .f64] .f64) (pool : Nat → Binary32) (ρ : Env [α, .f64]) (hs : slow.failsP pool ρ = false) :
    (frontP g k name slow).failsP pool ρ = false := by
  have e1 := Exp.failsP_of_hasFail pool _ hg ρ
  have e2 := Exp.failsP_of_hasFail pool _ hk ρ
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [frontP, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, e1, e2,
    Bool.false_or, Bool.or_false]
  split_ifs <;> first | rfl | exact hs

/-! ## The kernels -/

/-- `(y, r, s0, ll)`: the reduction of `|x|`, `x` the variable `x` of `Γ`, and `y`. -/
def redP (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} (x : Var Γ .f64) (y : Var Γ .f64) :
    Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .let_ "ax" (.ofBits64 (.and (.bits64 (.var x)) (.word mask)))
    (Fs.ddInIR nf T (.tcons (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ y))))))))
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

/-- On `[y, x]`, for `pow` and `powr`. -/
def powP (nf : Bool) (T E : List (BitVec 64)) : Exp [.f64, .f64] (.tup [.f64, .u64]) :=
  .unpack (names := ["y", "r", "s0", "ll"]) (redP nf T (.succ .zero) .zero) (p0CoreIR nf E (Fs.Red.bP0 nf))

/-- On `[n, x]`, for `pown`: the kernel on `n` and `|x|`, with the sign of `x^n` in `T` and in the value of the
select. -/
def pownP (nf : Bool) (T E : List (BitVec 64)) : Exp [.u64, .f64] (.tup [.f64, .u64]) :=
  .note (.rem "sg: the sign of x^n, the sign word of x times the low bit of n") <|
  .let_ "sg" (.and (.bits64 (v# 1)) (.shl (v# 0) 63))
  (.unpack (names := ["y", "r", "s0", "ll"])
    (.let_ "y" (.cvt64 (v# 1)) (redP nf T (.succ (.succ (.succ .zero))) .zero))
    (p0CoreSIR nf E (Fs.Red.bP0 nf)))

theorem redP_eval (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} (x : Var Γ .f64)
    (y : Var Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (redP nf T x y).evalP pool ρ =
      (ρ.get y, rOf nf T (absX (ρ.get x)), (ddIn T (absX (ρ.get x))).2.1, (ddIn T (absX (ρ.get x))).2.2, ()) := by
  unfold redP
  simp only [Exp.evalP]
  rw [show (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ρ.get x)) &&& mask).toNat :
    Binary64) = absX (ρ.get x) from rfl]
  rw [Fs.ddInIR_eval nf T (absX (ρ.get x)) ρ (f := fun r s0 ll => (ρ.get y, r, s0, ll, ()))
    (fun _ _ _ _ _ _ => rfl)]

theorem powP_eval (nf : Bool) (T E : List (BitVec 64)) (x y : Binary64) :
    (powP nf T E).evalP P0 (.cons y (.cons x .nil)) =
      p0Run nf E (Fs.Red.bP0 nf) y (rOf nf T (absX x)) (ddIn T (absX x)).2.1 (ddIn T (absX x)).2.2 := by
  unfold powP
  simp only [Exp.evalP]
  rw [redP_eval nf T]
  exact p0CoreIR_eval nf E _ _ _ _ _ _

theorem pownP_eval (nf : Bool) (T E : List (BitVec 64)) (x : Binary64) (n : BitVec 64) :
    (pownP nf T E).evalP P0 (.cons n (.cons x .nil)) =
      p0RunS nf E (Fs.Red.bP0 nf) (sgW x n) n (cvt64F n) (rOf nf T (absX x)) (ddIn T (absX x)).2.1
        (ddIn T (absX x)).2.2 := by
  unfold pownP
  simp only [Exp.evalP, Env.get]
  rw [redP_eval nf T]
  exact p0CoreSIR_eval nf E _ _ _ _ _ _ _ _

/-! ## The certified programs -/

variable {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
  (h1 : TabZ E) {p : ℤ}

include hT hE hE' h1 in
private theorem powP_spec (nf : Bool) (hp : 0 ≤ p) {x y : Binary64} (nx : Norm x) (fy : Fin64 y)
    (h : ((powP nf T (E)).evalP P0 (.cons y (.cons x .nil))).2.1 = 0#64) :
    Close64 ((powP nf T E).evalP P0 (.cons y (.cons x .nil))).1 ((2 : ℝ) ^ (val y * Real.logb 2 (val x))) p ∧
      (val y = 0 ∨ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 →
        ((powP nf T E).evalP P0 (.cons y (.cons x .nil))).1 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
  obtain ⟨fa, va, la⟩ := nx.absX
  have L : Real.logb 2 (val (absX x)) = Real.logb 2 (val x) := by rw [va, Real.logb_abs]
  rw [powP_eval] at h ⊢
  obtain ⟨a, b, -, -⟩ := p0_spec nf hT hE hE' h1 fy fa la hp rfl h
  rw [L] at a
  refine ⟨a, fun g => b (g.imp_right fun g => ?_)⟩
  have : x = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, g]
  rw [va, this, show val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 from one_val64.2, abs_one]

theorem powR_abs' {x y : ℝ} (x0 : x ≠ 0) (hy : x < 0 → ∃ m : ℤ, y = (2 * m : ℤ)) :
    powR x y = (2 : ℝ) ^ (y * Real.logb 2 x) := by
  have d : 0 < x ∨ IsInt y := by
    rcases lt_or_gt_of_ne x0 with g | g
    · obtain ⟨m, hm⟩ := hy g
      exact .inr ⟨_, hm⟩
    · exact .inl g
  have no : ¬(x < 0 ∧ IsOddInt y) := fun ⟨g, k, hk⟩ => by
    obtain ⟨m, hm⟩ := hy g
    rw [hk] at hm
    have : (2 * k + 1 : ℤ) = 2 * m := by exact_mod_cast hm
    omega
  rw [powR_sign x0 d, ite_eq_right no, one_mul, ← Real.logb_abs, mul_comm y,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (abs_pos.2 x0)]

def powP0 (nf : Bool) (p : ℤ) (hp : 0 ≤ p) (name slowName thm : String) (C : CertifiedPow) (hC : C.p ≤ p)
    (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) (h1 : TabZ E) : CertifiedPow where
  fn := ⟨name, frontP powG (powP nf T E) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2D.run ⟨name, frontP powG (powP nf T E) slowName C.fn.body⟩ x y = _ :=
      fun x y => frontP_eval powG _ slowName C.fn.body _ _
    refine ⟨fun x y hd => ?_, PowEnds.patchExact C.sound.2 Fs.nan_fin64 Fs.one_bits64 fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · obtain ⟨nx, fy, ev⟩ := powG_spec h.1
        rw [powR_abs' nx.ne ev]
        exact (powP_spec hT hE hE' h1 nf hp nx fy h.2).1
      · exact (C.sound.1 x y hd).mono hC
    · rw [e]; split_ifs with h
      · obtain ⟨nx, fy, ev⟩ := powG_spec h.1
        refine .inr ⟨nx.fin, nx.ne, fy, fun g => ?_, fun g => (powP_spec hT hE hE' h1 nf hp nx fy h.2).2 g⟩
        obtain ⟨m, hm⟩ := ev g
        exact ⟨_, hm⟩
      · exact .inl rfl
  noFail x y := by
    refine frontP_fails powG rfl _ ?_ _ _ _ _ (C.noFail x y)
    cases nf <;> rfl

def powrP0 (nf : Bool) (p : ℤ) (hp : 0 ≤ p) (name slowName thm : String) (C : CertifiedPowr) (hC : C.p ≤ p)
    (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) (h1 : TabZ E) : CertifiedPowr where
  fn := ⟨name, frontP powrG (powP nf T E) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2D.run ⟨name, frontP powrG (powP nf T E) slowName C.fn.body⟩ x y = _ :=
      fun x y => frontP_eval powrG _ slowName C.fn.body _ _
    refine ⟨fun x y hd => ?_, PowrEnds.patchExact C.sound.2 Fs.nan_fin64 Fs.one_bits64 fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · obtain ⟨nx, x0, fy⟩ := powrG_spec h.1
        rw [powR_abs' nx.ne fun g => absurd g (not_lt.2 x0.le)]
        exact (powP_spec hT hE hE' h1 nf hp nx fy h.2).1
      · exact (C.sound.1 x y hd).mono hC
    · rw [e]; split_ifs with h
      · obtain ⟨nx, x0, fy⟩ := powrG_spec h.1
        exact .inr ⟨nx.fin, x0, fy, fun g => (powP_spec hT hE hE' h1 nf hp nx fy h.2).2 g⟩
      · exact .inl rfl
  noFail x y := by
    refine frontP_fails powrG rfl _ ?_ _ _ _ _ (C.noFail x y)
    cases nf <;> rfl

/-- `n` with `n + 2^53 ≤ 2^54` as words. -/
private theorem small_n {n : BitVec 64} (h : (n + 0x20000000000000#64).toNat < 0x40000000000001) :
    |n.toInt| ≤ 2 ^ 53 := by
  have hn := n.isLt
  rw [BitVec.toNat_add, show (0x20000000000000#64).toNat = 2 ^ 53 from rfl] at h
  rw [abs_le, BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

include hT hE hE' h1 in
/-- The kernel of `pown` without its sign. -/
private theorem pownV_spec (nf : Bool) (hp : 0 ≤ p) {x : Binary64} (n : BitVec 64) (nx : Norm x)
    (h : ((pownP nf T E).evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64) :
    ∃ v : Binary64, ((pownP nf T E).evalP P0 (.cons n (.cons x .nil))).1 = sgnV x n v ∧
      Close64 v ((2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (val x))) p ∧
      (n = 0#64 → v = ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
  obtain ⟨fa, va, la⟩ := nx.absX
  have L : Real.logb 2 (val (absX x)) = Real.logb 2 (val x) := by rw [va, Real.logb_abs]
  have hs : IsSign (sgW x n) := by
    unfold sgW IsSign
    rw [sign_and nx]
    split_ifs
    exacts [.inr rfl, .inl rfl]
  rw [pownP_eval] at h ⊢
  change coldN (Fs.Red.bP0 nf) (absW (cvt64F n * Fs.fsSh (rOf nf T (absX x)) (ddIn T (absX x)).2.1))
    (absW (Fs.fsTl nf (cvt64F n) (Fs.fsSh (rOf nf T (absX x)) (ddIn T (absX x)).2.1)
      (Fs.fsLo nf (rOf nf T (absX x)) (ddIn T (absX x)).2.1 (ddIn T (absX x)).2.2))) n = 0#64 at h
  have hl : (Fs.Red.bP0 nf).toNat ≤ w1080.toNat := by cases nf <;> decide
  have cz := coldN_zero h
  by_cases hn : |n.toInt| ≤ 2 ^ 53
  · obtain ⟨fy, ny⟩ := cvt64_small hn
    have h' : (p0Run nf E (Fs.Red.bP0 nf) (cvt64F n) (rOf nf T (absX x)) (ddIn T (absX x)).2.1
        (ddIn T (absX x)).2.2).2.1 = 0#64 := coldW_of hl (cz.imp_right fun c => ⟨c.1, c.2.1⟩)
    obtain ⟨a, b, fs, nz⟩ := p0_spec nf hT hE hE' h1 fy fa la hp rfl h'
    rw [p0RunS_eq nf E (Fs.Red.bP0 nf) n hs fy fs nz]
    rw [L, ny] at a
    refine ⟨_, rfl, a, fun n0 => b (.inl ?_)⟩
    have z : n.toInt = 0 := by rw [n0]; rfl
    rw [ny, z, Int.cast_zero]
  · have n0 : n ≠ 0#64 := fun c => hn (by rw [c]; decide)
    have big_ : ¬ (absW (cvt64F n * Fs.fsSh (rOf nf T (absX x)) (ddIn T (absX x)).2.1)).toNat < w1080.toNat :=
      cz.resolve_right fun c => hn (small_n c.2.2)
    obtain ⟨fy, ne, -, -⟩ := cvt64_near n0
    have X : |(n.toInt : ℝ) * Real.logb 2 (val x) - val (cvt64F n) * Real.logb 2 (val (absX x))| ≤
        1 / 2 ^ 34 * |val (cvt64F n) * Real.logb 2 (val (absX x))| := by
      rw [L]
      exact (cvt_mul ne _).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    obtain ⟨fs, a⟩ := p0_sat nf hT fy fa la hp X big_
    refine ⟨satV (cvt64F n * Fs.fsSh (rOf nf T (absX x)) (ddIn T (absX x)).2.1), ?_, a, fun c => absurd c n0⟩
    unfold p0RunS
    simp only
    rw [ite_eq_right (fun c => big_ (of_decide_eq_true c))]
    exact satS_eq _ fy fs big_

include hT hE hE' h1 in
private theorem pownP_spec (nf : Bool) (hp : 0 ≤ p) {x : Binary64} (n : BitVec 64) (nx : Norm x)
    (h : ((pownP nf T E).evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64) :
    Close64 ((pownP nf T E).evalP P0 (.cons n (.cons x .nil))).1 (val x ^ n.toInt) p ∧
      (n = 0#64 → ((pownP nf T E).evalP P0 (.cons n (.cons x .nil))).1 =
        ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
  obtain ⟨v, ev, a, b⟩ := pownV_spec hT hE hE' h1 nf hp n nx h
  rw [ev]
  have x0 := nx.ne
  have pos : (0 : ℝ) < |val x| ^ n.toInt := zpow_pos (abs_pos.2 x0) _
  have pw : (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (val x)) = |val x| ^ n.toInt := by
    rw [← Real.logb_abs, mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (abs_pos.2 x0), Real.rpow_intCast]
  rw [pw] at a
  rw [sgnV_eq nx]
  constructor
  · rcases lt_or_gt_of_ne x0 with g | g
    · by_cases o : n.toInt % 2 = 1
      · rw [ite_eq_left ⟨g, o⟩]
        have od : Odd n.toInt := Int.odd_iff.2 o
        have : val x ^ n.toInt = -|val x| ^ n.toInt := by
          rw [abs_of_neg g, od.neg_zpow, neg_neg]
        rw [this]
        exact close_neg pos.ne' a
      · rw [ite_eq_right fun c => o c.2]
        have ev : Even n.toInt := Int.even_iff.2 (by omega)
        rw [← ev.zpow_abs]; exact a
    · rw [ite_eq_right fun c => absurd c.1 (not_lt.2 g.le), ← abs_of_pos g]
      simpa only [abs_abs] using a
  · intro n0
    have z : n.toInt = 0 := by rw [n0]; rfl
    rw [ite_eq_right (fun c => by rw [z] at c; exact absurd c.2 (by norm_num))]
    exact b n0

def pownP0 (nf : Bool) (p : ℤ) (hp : 0 ≤ p) (name slowName thm : String) (C : CertifiedPown) (hC : C.p ≤ p)
    (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) (h1 : TabZ E) : CertifiedPown where
  fn := ⟨name, frontP pownG (pownP nf T E) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, frontP pownG (pownP nf T E) slowName C.fn.body⟩ x n = _ :=
      fun x n => frontP_eval pownG _ slowName C.fn.body _ _
    refine ⟨fun x n fx hx => ?_, PownEnds.patchExact C.sound.2 Fs.nan_fin64 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · exact (pownP_spec hT hE hE' h1 nf hp n (pownG_spec h.1) h.2).1
      · exact (C.sound.1 x n fx hx).mono hC
    · rw [e]; split_ifs with h
      · have nx := pownG_spec h.1
        exact .inr ⟨nx.fin, nx.ne, fun g => (pownP_spec hT hE hE' h1 nf hp n nx h.2).2 g⟩
      · exact .inl rfl
  noFail x n := by
    refine frontP_fails pownG rfl _ ?_ _ _ _ _ (C.noFail x n)
    cases nf <;> rfl

end Mathri.Pow.F64.Sel
