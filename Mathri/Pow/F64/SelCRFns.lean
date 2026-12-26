/-
The correctly rounded binary64 powers without unpredictable branches, the programs: the gate, then the kernel
of `Mathri.Pow.F64.SelCRKer` on `|x|`, and the slow program, cold, where the gate fails or the kernel's flag is
not `0`. `pow` and `powr` take the gates of `Mathri.Pow.F64.SelKer`, `pown` every normal `|x|`, with the sign of
`x^n` in the kernel.
-/
module

public import Mathri.Pow.F64.SelCRKer
public import Mathri.Pow.F64.SelCRNear
public import Mathri.Pow.F64.SelFns
public import Mathri.Pow.F64.SelP0Fns
public import Mathri.Pow.F64.CR.FastFns
public import Mathri.Pow.F32.ClampFns
import Mathri.Pow.F64.SelP0Spec
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.FastStage
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.Far
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44 p0TabOK)
open Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK ddIn rOf)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-! ## The programs -/

/-- On `[y, x]`, for `pow` and `powr`: the kernel on `y` and `|x|`. -/
def powC (nf : Bool) (T E : List (BitVec 64)) : Exp [.f64, .f64] (.tup [.f64, .u64]) :=
  .unpack (names := ["y", "r", "s0", "ll"]) (redP nf T (.succ .zero) .zero) (crCoreIR nf (fsExp E) (Red.bCr nf))

/-- On `[n, x]`, for `pown`: the kernel on `n` and `|x|`, with the sign of `x^n` in `T` and in the value of the
select. -/
def pownC (nf : Bool) (T E : List (BitVec 64)) : Exp [.u64, .f64] (.tup [.f64, .u64]) :=
  .note (.rem "sg: the sign of x^n, the sign word of x times the low bit of n") <|
  .let_ "sg" (.and (.bits64 (v# 1)) (.shl (v# 0) 63))
  (.unpack (names := ["y", "r", "s0", "ll"])
    (.let_ "y" (.cvt64 (v# 1)) (redP nf T (.succ (.succ (.succ .zero))) .zero))
    (crCoreSIR nf (fsExp E) (Red.bCr nf)))

theorem powC_eval (nf : Bool) (T E : List (BitVec 64)) (x y : Binary64) :
    (powC nf T E).evalP P0 (.cons y (.cons x .nil)) =
      crRun nf (fsExp E) y (rOf nf T (absX x)) (ddIn T (absX x)).2.1 (ddIn T (absX x)).2.2 := by
  unfold powC
  simp only [Exp.evalP]
  rw [redP_eval nf T]
  exact crCoreIR_eval nf _ _ _ _ _ _ rfl _

theorem pownC_eval (nf : Bool) (T E : List (BitVec 64)) (x : Binary64) (n : BitVec 64) :
    (pownC nf T E).evalP P0 (.cons n (.cons x .nil)) =
      crRunS nf (fsExp E) (sgW x n) n (cvt64F n) (rOf nf T (absX x)) (ddIn T (absX x)).2.1
        (ddIn T (absX x)).2.2 := by
  unfold pownC
  simp only [Exp.evalP, Env.get]
  rw [redP_eval nf T]
  exact crCoreSIR_eval nf _ _ _ _ _ _ _ _ rfl _

/-! ## The flags -/

private theorem coldC_zero {a atH atL z : BitVec 64} (h : coldC a atH atL z = 0#64) :
    ¬ atH.toNat < w1080.toNat ∨ (atH.toNat < a.toNat ∧ atL.toNat < wTl.toNat ∧ 1#64 &&& z = 0#64) := by
  by_cases g : atH.toNat < w1080.toNat
  swap
  · exact .inl g
  refine .inr ?_
  unfold coldC at h
  rw [ite_eq_left (decide_eq_true g)] at h
  by_cases p : atH.toNat < a.toNat <;> by_cases q : atL.toNat < wTl.toNat <;>
    simp only [p, q, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] at h
  · rw [BitVec.zero_or, BitVec.zero_or] at h; exact ⟨p, q, h⟩
  all_goals
    exfalso
    have := congrArg (fun w : BitVec 64 => w.getLsbD 0) h
    simp at this

private theorem end01 (nf : Bool) (T q e : Binary64) : (fsEnd nf T q e).2 = 0#64 ∨ (fsEnd nf T q e).2 = 1#64 := by
  unfold fsEnd
  simp only
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

private theorem and01 {z : BitVec 64} (hz : z = 0#64 ∨ z = 1#64) (h : 1#64 &&& z = 0#64) : z = 0#64 := by
  rcases hz with e | e
  · exact e
  · rw [e] at h; exact absurd h (by decide)

/-! ## `pow` and `powr` -/

variable {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
  (h1 : TabZ E)

/-- `1` rounds to the float `1`. -/
private theorem eq_one {v : Binary64} (h : RN64 v ((2 : ℝ) ^ (0 : ℝ))) : v = d64 0x3ff0000000000000 := by
  rw [Real.rpow_zero] at h
  obtain ⟨-, e⟩ := h.1 (by rw [abs_one]; exact one_lt_ovf)
  have g : OnGrid (1 : ℝ) := by
    have := onGrid_val one_val64.1
    rwa [one_val64.2] at this
  rw [roundAt_of_onGrid g] at e
  exact eq_of_val (e.trans one_val64.2.symm) (by rw [one_val64.2]; norm_num)

include hT hE hE' h1 in
private theorem powC_spec (nf : Bool) {x y : Binary64} (nx : Norm x) (fy : Fin64 y)
    (h : ((powC nf T E).evalP P0 (.cons y (.cons x .nil))).2.1 = 0#64) :
    RN64 ((powC nf T E).evalP P0 (.cons y (.cons x .nil))).1 ((2 : ℝ) ^ (val y * Real.logb 2 (val x))) := by
  obtain ⟨fa, va, la⟩ := nx.absX
  have L : Real.logb 2 (val (absX x)) = Real.logb 2 (val x) := by rw [va, Real.logb_abs]
  rw [← L]
  rw [powC_eval] at h ⊢
  unfold crRun at h ⊢
  simp only at h ⊢
  by_cases at0 : (absW (y * fsSh (rOf nf T (absX x)) (ddIn T (absX x)).2.1)).toNat < w1080.toNat
  swap
  · rw [ite_eq_right (fun c => at0 (of_decide_eq_true c))]
    obtain ⟨-, k⟩ := p0_far nf hT fy fa la (X := val y * Real.logb 2 (val (absX x)))
      (by rw [sub_self, abs_zero]; positivity) at0
    rcases k with ⟨e, k⟩ | ⟨e, k⟩
    · rw [e]; exact low_rn k
    · rw [e]; exact high_rn k
  rw [ite_eq_left (decide_eq_true at0)]
  obtain ⟨a, b, z⟩ := (coldC_zero h).resolve_left (not_not.2 at0)
  have z := and01 (end01 _ _ _ _) z
  exact (near nf hT hE hE' h1 fy fa la a b).2 z

def powCRs (name slowName thm : String) (C : CertifiedPowCR) (nf : Bool) (hT : ddTabOK T = true)
    (hE : p0TabOK E = true) (hE' : ddExpOK E = true) (h1 : TabZ E) : CertifiedPowCR where
  fn := ⟨name, front1 powG (powC nf T E) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have hk : (powC nf T E).hasFail = false := by cases nf <;> rfl
    have e : ∀ x y, Fn2D.run ⟨name, front1 powG (powC nf T E) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1_eval powG slowName _ C.fn.body _
    have hf : ∀ x y, Fn2D.fails ⟨name, front1 powG (powC nf T E) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1_fails powG slowName rfl _ hk C.fn.body _
    refine ⟨fun x y hd hF => ?_, Mathri.Pow.PowEnds.patchExact C.sound.2.1 nan_fin64 one_bits64 fun x y => ?_,
      fun x y hy => ?_⟩
    · rw [hf] at hF; rw [e]
      split_ifs at hF ⊢ with h
      · obtain ⟨nx, fy, ev⟩ := powG_spec h.1
        rw [powR_abs' nx.ne ev]
        exact powC_spec hT hE hE' h1 nf nx fy h.2
      · exact C.sound.1 x y hd hF
    · rw [e]; split_ifs with h
      · obtain ⟨nx, fy, ev⟩ := powG_spec h.1
        refine .inr ⟨nx.fin, nx.ne, fy, fun g => ?_, fun g => ?_⟩
        · obtain ⟨m, hm⟩ := ev g
          exact ⟨_, hm⟩
        · have X : val y * Real.logb 2 (val x) = 0 := by
            rcases g with c | c
            · rw [c, zero_mul]
            · have : x = d64 0x3ff0000000000000 := by
                rw [← ExecFloat.Binary.ofNatBits_toNatBits x, c]
                rfl
              rw [this, one_val64.2, Real.logb_one, mul_zero]
          have r := powC_spec hT hE hE' h1 nf nx fy h.2
          rw [X] at r
          exact eq_one r
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · exact C.sound.2.2 x y hy

def powrCRs (name slowName thm : String) (C : CertifiedPowrCR) (nf : Bool) (hT : ddTabOK T = true)
    (hE : p0TabOK E = true) (hE' : ddExpOK E = true) (h1 : TabZ E) : CertifiedPowrCR where
  fn := ⟨name, front1 powrG (powC nf T E) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have hk : (powC nf T E).hasFail = false := by cases nf <;> rfl
    have e : ∀ x y, Fn2D.run ⟨name, front1 powrG (powC nf T E) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1_eval powrG slowName _ C.fn.body _
    have hf : ∀ x y, Fn2D.fails ⟨name, front1 powrG (powC nf T E) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1_fails powrG slowName rfl _ hk C.fn.body _
    refine ⟨fun x y hd hF => ?_, Mathri.Pow.PowrEnds.patchExact C.sound.2.1 nan_fin64 one_bits64 fun x y => ?_,
      fun x y hy => ?_⟩
    · rw [hf] at hF; rw [e]
      split_ifs at hF ⊢ with h
      · obtain ⟨nx, x0, fy⟩ := powrG_spec h.1
        rw [powR_abs' nx.ne fun g => absurd g (not_lt.2 x0.le)]
        exact powC_spec hT hE hE' h1 nf nx fy h.2
      · exact C.sound.1 x y hd hF
    · rw [e]; split_ifs with h
      · obtain ⟨nx, x0, fy⟩ := powrG_spec h.1
        refine .inr ⟨nx.fin, x0, fy, fun g => ?_⟩
        have X : val y * Real.logb 2 (val x) = 0 := by
          rcases g with c | c
          · rw [c, zero_mul]
          · have : x = d64 0x3ff0000000000000 := by
              rw [← ExecFloat.Binary.ofNatBits_toNatBits x, c]
              rfl
            rw [this, one_val64.2, Real.logb_one, mul_zero]
        have r := powC_spec hT hE hE' h1 nf nx fy h.2
        rw [X] at r
        exact eq_one r
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · exact C.sound.2.2 x y hy

/-! ## `pown` -/

private theorem coldS_zero {a atH atL z n : BitVec 64} (hz : z = 0#64 ∨ z = 1#64) (h : coldS a atH atL z n = 0#64) :
    ¬ atH.toNat < w1080.toNat ∨ (atH.toNat < a.toNat ∧ atL.toNat < wTl.toNat ∧ z = 0#64 ∧
      (n + 0x20000000000000#64).toNat < 0x40000000000001) := by
  unfold coldS at h
  rcases coldC_zero h with g | ⟨p, q, r⟩
  · exact .inl g
  refine .inr ⟨p, q, ?_⟩
  by_cases hn : (n + 0x20000000000000#64).toNat < 0x40000000000001 <;>
    simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] at r
  · rw [BitVec.or_zero] at r
    exact ⟨and01 hz r, hn⟩
  · rcases hz with e | e <;> rw [e] at r <;> exact absurd r (by decide)

/-- The two words that `fsEnd` compares and its value take the sign of `T`. -/
private theorem fsEnd_xor (nf : Bool) {sg : BitVec 64} (hs : IsSign sg) {T q e : Binary64}
    (h : ∀ s : Binary64, s = q - e ∨ s = q + e ∨ s = q → Fin64 (ma nf T s T) ∧ val (ma nf T s T) ≠ 0) :
    fsEnd nf (xorV sg T) q e = (xorV sg (fsEnd nf T q e).1, (fsEnd nf T q e).2) := by
  have m : ∀ s : Binary64, s = q - e ∨ s = q + e ∨ s = q →
      ma nf (xorV sg T) s (xorV sg T) = xorV sg (ma nf T s T)
    := fun s g => ma_xor nf hs (h s g).1 (h s g).2
  have m1 : ma nf (xorV sg T) (if nf then q + e else q) (xorV sg T) = xorV sg (ma nf T (if nf then q + e else q) T) :=
    m _ (by split_ifs; exacts [.inr (.inl rfl), .inr (.inr rfl)])
  have inj : ∀ a b : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (xorV sg a)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (xorV sg b))) =
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) := by
    intro a b
    have w : ∀ a : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (xorV sg a)) =
        sg ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) := fun a => by
      unfold xorV
      rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [w, w]
    exact propext (BitVec.xor_right_inj sg)
  unfold fsEnd
  rw [m1, m _ (.inl rfl), m _ (.inr (.inl rfl))]
  simp only [inj]

theorem rn64_neg_val {z : Binary64} {r : ℝ} (hr : r ≠ 0) (h : RN64 z r) : RN64 (-z) (-r) := by
  refine ⟨fun g => ?_, fun g => ?_⟩
  · rw [abs_neg] at g
    obtain ⟨hf, hv⟩ := h.1 g
    exact ⟨neg_fin hf, by rw [val_neg hf, hv, Model.roundAt_neg_nearest]⟩
  · rw [abs_neg] at g
    have n1 : -(ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) =
        ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by decide
    have n2 : -(ExecFloat.Binary.ofNatBits 0xfff0000000000000 : Binary64) =
        ExecFloat.Binary.ofNatBits 0x7ff0000000000000 := by decide
    rw [h.2 g]
    unfold infOf64
    rcases lt_or_gt_of_ne hr with c | c
    · rw [ite_eq_left c, ite_eq_right (by linarith : ¬ -r < 0)]; exact n2
    · rw [ite_eq_right (not_lt.2 c.le), ite_eq_left (by linarith : -r < 0)]; exact n1

include hT hE hE' h1 in
/-- The kernel of `pown` without its sign. -/
private theorem pownV_cr (nf : Bool) {x : Binary64} {n : BitVec 64} (nx : Norm x)
    (h : ((pownC nf T E).evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64) :
    ∃ v : Binary64, ((pownC nf T E).evalP P0 (.cons n (.cons x .nil))).1 = sgnV x n v ∧
      RN64 v ((2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (val x))) := by
  obtain ⟨fa, va, la⟩ := nx.absX
  have L : Real.logb 2 (val (absX x)) = Real.logb 2 (val x) := by rw [va, Real.logb_abs]
  have hs : IsSign (sgW x n) := by
    unfold sgW IsSign
    rw [sign_and nx]
    split_ifs
    exacts [.inr rfl, .inl rfl]
  rw [pownC_eval] at h ⊢
  unfold crRunS at h ⊢
  simp only at h ⊢
  have cz := coldS_zero (end01 nf _ _ _) h
  by_cases at0 : (absW (cvt64F n * fsSh (rOf nf T (absX x)) (ddIn T (absX x)).2.1)).toNat < w1080.toNat
  swap
  · have X : ∃ fy : Fin64 (cvt64F n), |(n.toInt : ℝ) * Real.logb 2 (val x) -
        val (cvt64F n) * Real.logb 2 (val (absX x))| ≤
          1 / 2 ^ 34 * |val (cvt64F n) * Real.logb 2 (val (absX x))| := by
      by_cases hn : |n.toInt| ≤ 2 ^ 53
      · obtain ⟨fy, ny⟩ := cvt64_small hn
        exact ⟨fy, by rw [L, ny, sub_self, abs_zero]; positivity⟩
      · have n0 : n ≠ 0#64 := fun c => hn (by rw [c]; decide)
        obtain ⟨fy, ne, -, -⟩ := cvt64_near n0
        refine ⟨fy, ?_⟩
        rw [L]
        exact (cvt_mul ne _).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    obtain ⟨fy, X⟩ := X
    obtain ⟨fs, k⟩ := p0_far nf hT fy fa la X at0
    refine ⟨satV (cvt64F n * fsSh (rOf nf T (absX x)) (ddIn T (absX x)).2.1), ?_, ?_⟩
    · rw [ite_eq_right (fun c => at0 (of_decide_eq_true c))]
      exact satS_eq _ fy fs at0
    · rcases k with ⟨e, k⟩ | ⟨e, k⟩
      · rw [e]; exact low_rn k
      · rw [e]; exact high_rn k
  rw [ite_eq_left (decide_eq_true at0)]
  obtain ⟨a, b, z, hn⟩ := cz.resolve_left (not_not.2 at0)
  have small : |n.toInt| ≤ 2 ^ 53 := by
    have hn' := n.isLt
    rw [BitVec.toNat_add, show (0x20000000000000#64).toNat = 2 ^ 53 from rfl] at hn
    rw [abs_le, BitVec.toInt_eq_toNat_cond]
    split_ifs <;> omega
  obtain ⟨fy, ny⟩ := cvt64_small small
  have N := near nf hT hE hE' h1 fy fa la a b
  rw [ny, L] at N
  simp only [crLast, nT, nQ, nE] at N z ⊢
  have xe := fsEnd_xor nf hs N.1
  rw [xe] at z ⊢
  exact ⟨_, rfl, N.2 z⟩

include hT hE hE' h1 in
private theorem pownC_spec (nf : Bool) {x : Binary64} {n : BitVec 64} (nx : Norm x)
    (h : ((pownC nf T E).evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64) :
    RN64 ((pownC nf T E).evalP P0 (.cons n (.cons x .nil))).1 (val x ^ n.toInt) := by
  obtain ⟨v, ev, a⟩ := pownV_cr hT hE hE' h1 nf nx h
  rw [ev]
  have x0 := nx.ne
  have pos : (0 : ℝ) < |val x| ^ n.toInt := zpow_pos (abs_pos.2 x0) _
  have pw : (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (val x)) = |val x| ^ n.toInt := by
    rw [← Real.logb_abs, mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (abs_pos.2 x0), Real.rpow_intCast]
  rw [pw] at a
  rw [sgnV_eq nx]
  rcases lt_or_gt_of_ne x0 with g | g
  · by_cases o : n.toInt % 2 = 1
    · rw [ite_eq_left ⟨g, o⟩]
      have od : Odd n.toInt := Int.odd_iff.2 o
      have : val x ^ n.toInt = -|val x| ^ n.toInt := by
        rw [abs_of_neg g, od.neg_zpow, neg_neg]
      rw [this]
      exact rn64_neg_val pos.ne' a
    · rw [ite_eq_right fun c => o c.2]
      have ev : Even n.toInt := Int.even_iff.2 (by omega)
      rw [← ev.zpow_abs]; exact a
  · rw [ite_eq_right fun c => absurd c.1 (not_lt.2 g.le), ← abs_of_pos g]
    simpa only [abs_abs] using a

def pownCRs (name slowName thm : String) (C : CertifiedPownCR) (nf : Bool) (hT : ddTabOK T = true)
    (hE : p0TabOK E = true) (hE' : ddExpOK E = true) (h1 : TabZ E) : CertifiedPownCR where
  fn := ⟨name, front1 pownG (pownC nf T E) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have hk : (pownC nf T E).hasFail = false := by cases nf <;> rfl
    have e : ∀ x n, Fn2ND.run ⟨name, front1 pownG (pownC nf T E) slowName C.fn.body⟩ x n = _ :=
      fun x n => front1_eval pownG slowName _ C.fn.body _
    have hf : ∀ x n, Fn2ND.fails ⟨name, front1 pownG (pownC nf T E) slowName C.fn.body⟩ x n = _ :=
      fun x n => front1_fails pownG slowName rfl _ hk C.fn.body _
    refine ⟨fun x n fx hx hF => ?_,
      Mathri.Pow.PownEnds.patchExact C.sound.2.1 nan_fin64 fun x n => ?_, fun x n hn => ?_⟩
    · rw [hf] at hF; rw [e]
      split_ifs at hF ⊢ with h
      · exact pownC_spec hT hE hE' h1 nf (pownG_spec h.1) h.2
      · exact C.sound.1 x n fx hx hF
    · rw [e]; split_ifs with h
      · have nx := pownG_spec h.1
        refine .inr ⟨nx.fin, nx.ne, fun g => ?_⟩
        have r := pownC_spec hT hE hE' h1 nf nx h.2
        have X : val x ^ n.toInt = (2 : ℝ) ^ (0 : ℝ) := by
          have z : n.toInt = 0 := by rw [g]; decide
          rw [z, zpow_zero, Real.rpow_zero]
        rw [X] at r
        exact eq_one r
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · exact C.sound.2.2 x n hn

end Mathri.Pow.F64.Sel
