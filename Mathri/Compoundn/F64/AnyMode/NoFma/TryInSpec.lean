/-
The fast path of `Mathri.Compoundn.F64.AnyMode.NoFma.TryIn` keeps the promise of the interval version: what
it returns when the lower end is not NaN, and the `Mathri.TryInF` entry.
-/
module

public import Mathri.Compoundn.F64.AnyMode.NoFma.TryIn
public import Mathri.Promise.TryInF
public import Mathri.Compoundn.Promise
import Mathri.Compoundn.F64.AnyMode.NoFma.Inst
import Mathri.Compoundn.F64.AnyMode.Inst
import Mathri.Compoundn.Patch
import Mathri.Pow.F64.Far
import Mathri.F64.EndsZ
import Mathri.F64.EndsSIR
import Mathri.F64.ModeDD
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Compoundn.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.AnyMode.NoFma (nanIR finT outT sureIR sureIR_evalM SureW wMag wSgn)
open Mathri.Expm1 (nanPIR)

private abbrev P : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

/-! ## `n = 1`: the ends of `1 + x` -/

/-- Fast2Sum's ends with a zero correction are the sum. -/
private theorem endsSF_zero (c : Binary64) {e : BitVec 64} (h : e &&& 0x7fffffffffffffff#64 = 0) :
    endsSF c e = (c, c) := by
  have t : e >>> 63 = 0#64 ∨ e >>> 63 = 1#64 := by
    have : (e >>> 63).toNat < 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := e.isLt; omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 this with h | h
    · exact .inl (BitVec.eq_of_toNat_eq (show (e >>> 63).toNat = 0 by omega))
    · exact .inr (BitVec.eq_of_toNat_eq h)
  unfold endsSF
  dsimp only
  generalize hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) = w
  have r : (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = c := by
    rw [← hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 c), ExecFloat.Binary.ofNatBits_toNatBits]
  have nz : (e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64 = 0x7fffffffffffffff#64 := by
    rw [h]; decide
  have z : ∀ m : BitVec 64, (0#64 ^^^ m) - m = 0#64 := fun m => by rw [BitVec.zero_xor, BitVec.sub_self]
  have n0 : (0x7fffffffffffffff#64 : BitVec 64) >>> 63 = 0#64 := by decide
  have d : (0#64 + e >>> 63) >>> 1 = 0#64 := by
    rcases t with t | t <;> rw [t] <;> decide
  rw [nz, n0, d, show (0#64 - 0#64 : BitVec 64) = 0#64 by decide]
  simp only [z, BitVec.sub_zero, BitVec.add_zero, r]

private theorem two_pows {a b k : ℕ} (ha : a < k) (hb : b < k) : (2 : ℝ) ^ a + 2 ^ b ≤ 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have x := pow_le_pow_right₀ (M₀ := ℝ) (one_le_two) (Nat.lt_succ_iff.1 ha)
  have y := pow_le_pow_right₀ (M₀ := ℝ) (one_le_two) (Nat.lt_succ_iff.1 hb)
  rw [pow_succ, mul_two]
  exact add_le_add x y

/-- The sum, its small term and its correction. -/
private def sumS (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.add (d64 0x3ff0000000000000) x m

private def sumD (m : Mode) (big small x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub small (ExecFloat.Binary.sub (sumS m x) big m) m

/-- **The ends of `1 + x`**, from the sum of its two terms, `big` the larger one. -/
private theorem sum_encl (m : Mode) {x big small : Binary64} (fx : Fin64 x) (x1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (x2 : |val x| ≤ 2 ^ 898) (fb : Fin64 big) (fs : Fin64 small) (sum : val big + val small = 1 + val x)
    (le : |val small| ≤ |val big|) (b1 : 1 ≤ |val big|) (bb : |val big| ≤ 2 ^ (899 : ℕ)) :
    EnclX (endsSF (sumS m x) (word64 (sumD m big small x))).1
      (endsSF (sumS m x) (word64 (sumD m big small x))).2 (1 + val x) := by
  obtain ⟨f1, v1⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by unfold d64; rw [this.2]; norm_num⟩
  set v := 1 + val x with hv
  have big898 : (2 : ℝ) ^ 898 + 1 ≤ 2 ^ (900 : ℕ) := by
    simpa only [pow_zero] using two_pows (a := 898) (b := 0) (k := 900) (by norm_num) (by norm_num)
  have va : |v| ≤ 2 ^ (900 : ℕ) := by
    refine (abs_add_le _ _).trans (le_trans ?_ big898)
    rw [abs_one, add_comm (2 ^ 898 : ℝ)]; exact add_le_add le_rfl x2
  have H : (2 : ℝ) ^ (903 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have G : (2 : ℝ) ^ (900 : ℕ) ≤ 2 ^ (903 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fS, vS⟩ := addM_spec m f1 fx (by rw [v1, ← hv]; exact va.trans (G.trans H))
  rw [v1, ← hv] at vS
  change Fin64 (sumS m x) at fS
  change val (sumS m x) = _ at vS
  set s := sumS m x with hs
  have g53 : OnGrid ((2 : ℝ) ^ (-53 : ℤ)) := by
    have := onGrid_of_int 1 (-53) (by norm_num) (by norm_num)
    simpa using this
  have s0 : 0 < val s := by
    have le53 : (2 : ℝ) ^ (-53 : ℤ) ≤ v := by
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; rfl]
      linarith only [x1, hv]
    have := Model.roundAt_mono fmt le53 m
    rw [roundAtM_of_onGrid m g53, ← vS] at this
    exact lt_of_lt_of_le (zpow_pos (by norm_num) _) this
  have sb : |val s| ≤ 2 ^ (901 : ℕ) := by
    have gp : OnGrid ((2 : ℝ) ^ (900 : ℤ)) := by
      have := onGrid_of_int 1 900 (by norm_num) (by norm_num)
      simpa using this
    have := Model.roundAt_mono fmt (show v ≤ (2 : ℝ) ^ (900 : ℤ) from le_trans (le_abs_self v) va) m
    rw [roundAtM_of_onGrid m gp, ← vS] at this
    rw [abs_of_pos s0]
    exact this.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 900 ≤ 901 by norm_num))
  have gr : OnGrid (val s - val big) := by
    have h := f2s_first_onGrid m (onGrid_val fb) (onGrid_val fs) le
      (le_trans (by rw [zpow_neg]; exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by norm_num))) b1)
    rw [sum, ← vS] at h
    have := onGrid_neg h
    rwa [neg_sub] at this
  have r1 : |val s - val big| ≤ 2 ^ (903 : ℕ) := by
    refine (abs_sub _ _).trans ?_
    have a := two_pows (a := 901) (b := 899) (k := 903) (by norm_num) (by norm_num)
    exact (add_le_add sb bb).trans a
  obtain ⟨ft, vt⟩ := subM_exact m fS fb (r1.trans H) gr
  have sm : |val small - (val s - val big)| ≤ 2 ^ (903 : ℕ) := by
    have e : val small - (val s - val big) = v - val s := by rw [← sum]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have a := two_pows (a := 900) (b := 901) (k := 903) (by norm_num) (by norm_num)
    exact (add_le_add va sb).trans a
  obtain ⟨fd, vd⟩ := subM_spec m fs ft (by rw [vt]; exact sm.trans H)
  have vd' : val (sumD m big small x) = Model.roundAt fmt (v - val s) m := by
    change val (ExecFloat.Binary.sub small (ExecFloat.Binary.sub s big m) m) = _
    rw [vd, vt]
    congr 1
    rw [← sum]; ring
  change Fin64 (sumD m big small x) at fd
  set d := sumD m big small x with hd
  by_cases c : v = val s
  · have d0 : val d = 0 := by
      rw [vd', c, sub_self]
      exact roundAtM_of_onGrid m (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))
    have w : word64 d &&& 0x7fffffffffffffff#64 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [and_mask, word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 d)]
      by_contra h
      exact (val_word_sign d fd).2.2.1 h d0
    rw [endsSF_zero s w, c]
    exact enclX_self fS
  -- `v - s` is a multiple of `2^-1074`
  have gap : (2 : ℝ) ^ (-1074 : ℤ) ≤ |v - val s| := by
    have mul : ∀ y : Binary64, Fin64 y → ∃ k : ℤ, val y = k * 2 ^ (-1074 : ℤ) := by
      intro y fy
      obtain ⟨mm, e, h, -, he⟩ := onGrid_val fy
      obtain ⟨t, ht⟩ : ∃ t : ℕ, e = (t : ℤ) + -1074 := ⟨(e + 1074).toNat, by omega⟩
      refine ⟨mm * 2 ^ t, ?_⟩
      rw [h, ht, zpow_add₀ (by norm_num), zpow_natCast]
      push_cast; ring
    obtain ⟨a, ha⟩ := mul x fx
    obtain ⟨b, hb⟩ := mul s fS
    obtain ⟨o, ho⟩ := mul _ f1
    rw [v1] at ho
    have e : v - val s = ((o + a - b : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by
      rw [hv, ha, hb]; push_cast; linear_combination ho
    have q : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
    have n0 : o + a - b ≠ 0 := by
      intro h
      rw [h, Int.cast_zero, zero_mul, sub_eq_zero] at e
      exact c e
    rw [e, abs_mul, abs_of_pos q, ← Int.cast_abs]
    exact le_mul_of_one_le_left q.le (by exact_mod_cast Int.one_le_abs n0)
  have gq : OnGrid ((2 : ℝ) ^ (-1074 : ℤ)) := by
    simpa using onGrid_of_int 1 (-1074) (by norm_num) (by norm_num)
  have q : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have pos : val s < v → 0 < val d := fun h => by
    rw [abs_of_pos (sub_pos.2 h)] at gap
    have := Model.roundAt_mono fmt gap m
    rw [roundAtM_of_onGrid m gq, ← vd'] at this
    exact lt_of_lt_of_le q this
  have neg : v < val s → val d < 0 := fun h => by
    rw [abs_of_neg (sub_neg.2 h)] at gap
    have := Model.roundAt_mono fmt (show v - val s ≤ -2 ^ (-1074 : ℤ) by linarith only [gap]) m
    rw [roundAtM_of_onGrid m (onGrid_neg gq), ← vd'] at this
    exact lt_of_le_of_lt this (neg_lt_zero.2 q)
  have d0 : val d ≠ 0 := by
    rcases lt_or_gt_of_ne c with h | h
    · exact (neg h).ne
    · exact (pos h).ne'
  have sg : SignW (word64 d) (v - val s) := by
    refine signW_of_val fd d0 (fun h => ?_) (fun h => ?_)
    · rcases lt_or_gt_of_ne c with g | g
      · exact absurd (neg g) (not_lt.2 h.le)
      · exact sub_pos.2 g
    · rcases lt_or_gt_of_ne c with g | g
      · exact sub_neg.2 g
      · exact absurd (pos g) (not_lt.2 h.le)
  refine enclX_ends ⟨fS, s0.ne', fun z fz => ⟨fun h => ?_, fun h => ?_⟩, sg, fun w fw h => c ?_⟩
  · by_contra g
    have := Model.roundAt_mono fmt (not_le.1 g).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vS] at this
    exact absurd h (not_lt.2 this)
  · by_contra g
    have := Model.roundAt_mono fmt (not_le.1 g).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vS] at this
    exact absurd h (not_lt.2 this)
  · rw [vS, ← h, roundAtM_of_onGrid m (onGrid_val fw)]

/-- `succIR` gives the ends of `1 + x`. -/
private theorem succ_encl (m : Mode) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) (fx : Fin64 x)
    (x1 : -1 + 1 / 2 ^ 53 ≤ val x) (x2 : |val x| ≤ 2 ^ 898) :
    EnclX ((succIR (Γ := Γ)).evalM m P (.cons (t := .f64) x ρ)).1
      ((succIR (Γ := Γ)).evalM m P (.cons (t := .f64) x ρ)).2.1 (1 + val x) := by
  set one : Binary64 := d64 0x3ff0000000000000 with hone
  obtain ⟨f1, v1⟩ : Fin64 one ∧ val one = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [hone]; unfold d64; rw [this.2]; norm_num⟩
  set lt : Bool := BitVec.ult (word64 x &&& wMag) 0x3ff0000000000000#64 with hlt
  set big : Binary64 := if lt = true then one else x with hbig
  set small : Binary64 := if lt = true then x else one with hsmall
  have free : ∀ {Δ : List Ty}, (endsSIR (Γ := Δ)).noRnd = true := rfl
  have e : (succIR (Γ := Γ)).evalM m P (.cons (t := .f64) x ρ) =
      ((endsSF (sumS m x) (word64 (sumD m big small x))).1,
        (endsSF (sumS m x) (word64 (sumD m big small x))).2, ()) := by
    change endsSIR.evalM m P (.cons (t := .u64) (word64 (sumD m big small x))
      (.cons (t := .f64) (sumS m x) (.cons (t := .f64) (sumD m big small x) (.cons (t := .f64) (sumS m x)
        (.cons (t := .f64) small (.cons (t := .f64) big (.cons (t := .bool) lt (.cons (t := .f64) x ρ)))))))) = _
    rw [Exp.evalM_of_noRnd m _ _ free, endsSIR_eval]
  rw [e]
  have w : (word64 x &&& wMag).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [word64, wMag, word64_abs_toNat]
  have a1 : wordVal 0x3ff0000000000000 = 1 := by unfold wordVal wordAbs; norm_num
  have L : lt = true ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
    rw [hlt, BitVec.ult_eq_decide, decide_eq_true_eq, w]; rfl
  have ax := abs_val_word fx
  by_cases c : lt = true
  · have h : |val x| ≤ 1 := by rw [ax, ← a1]; exact wordVal_le (L.1 c).le
    rw [hbig, hsmall, ite_eq_left c, ite_eq_left c]
    exact sum_encl m fx x1 x2 f1 fx (by rw [v1]) (by rw [v1, abs_one]; exact h) (by rw [v1, abs_one])
      (by rw [v1, abs_one]; exact one_le_pow₀ (by norm_num))
  · have h : 1 ≤ |val x| := by rw [ax, ← a1]; exact wordVal_le (not_lt.1 (mt L.2 c))
    rw [hbig, hsmall, ite_eq_right c, ite_eq_right c]
    exact sum_encl m fx x1 x2 fx f1 (by rw [v1, add_comm]) (by rw [v1, abs_one]; exact h) h
      (x2.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 898 ≤ 899 by norm_num)))

/-! ## The kernel -/

private theorem tail_evalM (m : Mode) (l h tl th : Binary64) (n : BitVec 64) (x : Binary64) :
    inTailIR.evalM m P (.cons (t := .f64) l (.cons (t := .f64) h (.cons (t := .f64) tl (.cons (t := .f64) th
        (.cons (t := .u64) n (.cons (t := .f64) x .nil)))))) =
      if SureW th then
        ((bigV false (decide (ExecFloat.Binary.toNatBits th < 2 ^ 63))).1,
          (bigV false (decide (ExecFloat.Binary.toNatBits th < 2 ^ 63))).2, ())
      else if w54.toNat < (n + w53).toNat then (Mathri.Expm1.nanB, Mathri.Expm1.nanB, ())
      else ((inEndV m h l tl).1, (inEndV m h l tl).2, ()) := by
  simp only [inTailIR, Exp.evalM]
  rw [inEndIR_evalM]
  simp only [Env.pushT, List.reverseAux, Exp.evalM, Env.get, sureIR_evalM, decide_eq_true_eq]
  by_cases s : SureW th
  · rw [ite_eq_left s, ite_eq_left s]
    refine bigPIR_evalM m P _ _ _ false _ (iff_of_true rfl rfl) ?_
    have w : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)).toNat = ExecFloat.Binary.toNatBits th := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    change BitVec.ult (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)) wSgn = _
    rw [BitVec.ult_eq_decide, w, show wSgn.toNat = 2 ^ 63 from rfl]
  rw [ite_eq_right s, ite_eq_right s]
  have c : BitVec.ult w54 (n + w53) = decide (w54.toNat < (n + w53).toNat) := BitVec.ult_eq_decide ..
  split_ifs <;> rfl

private theorem kern_evalM (m : Mode) (x : Binary64) (n : BitVec 64) :
    inKernIR.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil)) =
      if kRange (thC m x n) (kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))
          (llC m false T0 x)) then
        if SureW (d64 0) then
          ((bigV false (decide (ExecFloat.Binary.toNatBits (d64 0) < 2 ^ 63))).1,
            (bigV false (decide (ExecFloat.Binary.toNatBits (d64 0) < 2 ^ 63))).2, ())
        else if w54.toNat < (n + w53).toNat then (Mathri.Expm1.nanB, Mathri.Expm1.nanB, ())
        else
          let H := kH E256 m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x)) (llC m false T0 x)
          let L := kL E256 m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x)) (llC m false T0 x)
          let T := kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x)) (llC m false T0 x)
          ((inEndV m H L T).1, (inEndV m H L T).2, ())
      else if SureW (thC m x n) then
        ((bigV false (decide (ExecFloat.Binary.toNatBits (thC m x n) < 2 ^ 63))).1,
          (bigV false (decide (ExecFloat.Binary.toNatBits (thC m x n) < 2 ^ 63))).2, ())
      else if w54.toNat < (n + w53).toNat then (Mathri.Expm1.nanB, Mathri.Expm1.nanB, ())
      else ((inEndV m nanD (d64 0) (d64 0)).1, (inEndV m nanD (d64 0) (d64 0)).2, ()) := by
  have R := cnRedIR_evalM false T0 E256 m P finT outT (fun h l tl => (d64 0, tl, h, l, ()))
    (fun th _ => (th, d64 0, nanD, d64 0, ())) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) x n
  simp only [inKernIR, Exp.evalM]
  rw [R]
  by_cases hr : kRange (thC m x n) (kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))
      (llC m false T0 x))
  · rw [ite_eq_left (show kRange (kTh m (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))) _ from hr),
      ite_eq_left hr]
    exact tail_evalM m _ _ _ (d64 0) n x
  rw [ite_eq_right (show ¬ kRange (kTh m (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))) _ from hr),
    ite_eq_right hr]
  exact tail_evalM m (d64 0) nanD (d64 0) (thC m x n) n x

/-! ## What the program returns -/

/-- `nanPIR` gives a NaN. -/
private theorem nanP (m : Mode) {Γ : List Ty} (ρ : Env Γ) :
    ExecFloat.Binary.isNaN ((nanPIR : Exp Γ (.tup [.f64, .f64])).evalM m P ρ).1 = false → False := by
  have e : ExecFloat.Binary.isNaN ((nanPIR : Exp Γ (.tup [.f64, .f64])).evalM m P ρ).1 = true := by
    change ExecFloat.Binary.isNaN Mathri.Expm1.nanB = true
    decide +kernel
  rw [e]; exact fun h => Bool.noConfusion h

/-- What a decided run gives. -/
structure InDec (x : Binary64) (n : BitVec 64) (lo hi : Binary64) : Prop where
  fx : Fin64 x
  x1 : -1 < val x
  x0 : val x ≠ 0
  n0 : n ≠ 0#64
  encl : EnclX lo hi ((1 + val x) ^ n.toInt)

/-- The kernel, under its guard. -/
private theorem kern_dec (m : Mode) (x : Binary64) (n : BitVec 64) (G : XOK x) (n0 : n ≠ 0#64)
    (h : ExecFloat.Binary.isNaN (inKernIR.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil))).1 = false) :
    InDec x n (inKernIR.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil))).1
      (inKernIR.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil))).2.1 := by
  obtain ⟨fx, x1, x0, -⟩ := x_in m G
  have s0 : ¬ SureW (d64 0) := by unfold SureW; decide +kernel
  have nn : ExecFloat.Binary.isNaN Mathri.Expm1.nanB = true := by decide +kernel
  have mk : ∀ lo hi : Binary64, EnclX lo hi ((1 + val x) ^ n.toInt) → InDec x n lo hi := fun lo hi c =>
    ⟨fx, x1, x0, n0, c⟩
  rw [kern_evalM] at h ⊢
  by_cases hr : kRange (thC m x n) (kTl m false (cvt64M m n) (rC m false T0 x) (s0M m T0 (xM m x))
    (llC m false T0 x))
  · rw [ite_eq_left hr, ite_eq_right s0] at h ⊢
    by_cases b : w54.toNat < (n + w53).toNat
    · rw [ite_eq_left b] at h; exact absurd (h.symm.trans nn) (by simp)
    rw [ite_eq_right b] at h ⊢
    obtain ⟨X, e, K⟩ := kern_ok m G n0 b hr
    exact mk _ _ (inEnd_encl m (K.toSg e) h)
  rw [ite_eq_right hr] at h ⊢
  by_cases hs : SureW (thC m x n)
  swap
  · rw [ite_eq_right hs] at h
    split_ifs at h
    · exact absurd (h.symm.trans nn) (by simp)
    · exact absurd (h.symm.trans (inEnd_nan m)) (by simp)
  rw [ite_eq_left hs]
  obtain ⟨X, u, l, e⟩ := sure_ok m G n0 hs
  refine mk _ _ ?_
  rw [e]
  exact big_encl false (fun c => u (of_decide_eq_true c)) (fun c => l (of_decide_eq_false c))

/-- Outside the guard. -/
private theorem out_dec (m : Mode) (x : Binary64) (n : BitVec 64)
    (h : ExecFloat.Binary.isNaN (inOutIR.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil))).1 = false) :
    InDec x n (inOutIR.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil))).1
      (inOutIR.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil))).2.1 := by
  set ρ : Env [.u64, .f64] := .cons (t := .u64) n (.cons (t := .f64) x .nil) with hρ
  have U : upIR.evalM m P ρ = upC x n := by
    have wx : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = (word64 x).toNat := rfl
    have e : ∀ (a b : Prop) [Decidable a] [Decidable b],
        ((if a then 1#64 else 0#64) = (if b then 1#64 else 0#64)) ↔ (a ↔ b) := by
      intro a b _ _
      by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
    simp only [hρ, upIR, upC, Exp.evalM, Env.get]
    rw [decide_eq_decide, e, decide_eq_true_eq, decide_eq_true_eq]
    rfl
  have o : inOutIR.evalM m P ρ =
      if tinyC.evalM m P ρ = true then
        ((if upIR.evalM m P ρ = true then d64 0x3ff0000000000000 else d64 0x3fefffffffffffff),
          (if upIR.evalM m P ρ = true then d64 0x3ff0000000000001 else d64 0x3ff0000000000000), ())
      else if hugeC.evalM m P ρ = true then (bigPIR (.word 0#64) (.ult (v# 0) (.word wSgn))).evalM m P ρ
      else (nanPIR : Exp [.u64, .f64] _).evalM m P ρ := rfl
  rw [o] at h ⊢
  by_cases ht : tinyC.evalM m P ρ = true
  · rw [ite_eq_left ht, U]
    obtain ⟨fx, x0, n0, x1, up, down, X, sm, e⟩ := tiny_spec m P ht
    refine ⟨fx, x1, x0, n0, ?_⟩
    have O := Mathri.Pow.F64.one_in sm
    rw [← e] at O
    cases c : upC x n
    · have lt := (down c).2
      have X0 : X < 0 := by
        by_contra g
        have := Real.one_le_rpow (show (1 : ℝ) ≤ 2 by norm_num) (not_lt.1 g)
        rw [← e] at this
        exact absurd lt (not_lt.2 this)
      exact O.2 X0
    · have lt := (up c).1
      have X0 : 0 < X := by
        by_contra g
        have := Real.rpow_le_one_of_one_le_of_nonpos (show (1 : ℝ) ≤ 2 by norm_num) (not_lt.1 g)
        rw [← e] at this
        exact absurd lt (not_lt.2 this)
      exact O.1 X0
  rw [ite_eq_right ht] at h ⊢
  by_cases hg : hugeC.evalM m P ρ = true
  swap
  · rw [ite_eq_right hg] at h
    exact (nanP m _ h).elim
  rw [ite_eq_left hg]
  obtain ⟨fx, x0, n0, x1, X, e, u, l⟩ := huge_spec m P hg
  have B := bigPIR_evalM m P (.word 0#64) (.ult (v# 0) (.word wSgn)) ρ false (decide (n.toNat < 2 ^ 63))
    (iff_of_true rfl rfl) (show BitVec.ult n wSgn = _ by
      rw [BitVec.ult_eq_decide, show wSgn.toNat = 2 ^ 63 from rfl])
  rw [B]
  refine ⟨fx, x1, x0, n0, ?_⟩
  rw [e]
  exact big_encl false (fun c => u (of_decide_eq_true c)) (fun c => l (of_decide_eq_false c))

/-- `cnxE` is the guard `cnX`. -/
private theorem cnx_spec (m : Mode) {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ)
    (h : (cnxE x).evalM m P ρ = true) :
    Fin64 (x.evalM m P ρ) ∧ -1 + 1 / 2 ^ 53 ≤ val (x.evalM m P ρ) ∧ 1 / 2 ^ 50 ≤ |val (x.evalM m P ρ)| ∧
      |val (x.evalM m P ρ)| ≤ 2 ^ 898 :=
  Mathri.Compoundn.F64.AnyMode.Inst.cnX_spec (m := m) (r := x.evalM m P ρ) (n := 0#64) (x := x.evalM m P ρ) h

private theorem sel_runM (name : String) (c : IR.Note) (e : Exp [.u64, .f64] (.tup [.f64, .f64])) (m : Mode)
    (x : Binary64) (n : BitVec 64) (ρ : Env [.u64, .f64])
    (hρ : ρ = .cons (t := .u64) n (.cons (t := .f64) x .nil)) :
    (⟨name, .note c (inSelIR e)⟩ : Fn2NDI).runM m x n =
      if 1 < n.toNat then ((e.evalM m P ρ).1, (e.evalM m P ρ).2.1)
      else if (cnxE (v# 1)).evalM m P ρ = true then
        if n = 0#64 then (d64 0x3ff0000000000000, d64 0x3ff0000000000000)
        else
          let k := e.evalM m P ρ
          let τ : Env [.bool, .f64, .f64, .u64, .f64] := .cons (t := .bool) ((cnxE (v# 1)).evalM m P ρ)
            (.cons (t := .f64) k.2.1 (.cons (t := .f64) k.1 (.cons (t := .u64) n (.cons (t := .f64) x .nil))))
          ((succIR.evalM m P (.cons (t := .f64) x τ)).1, (succIR.evalM m P (.cons (t := .f64) x τ)).2.1)
      else ((e.evalM m P ρ).1, (e.evalM m P ρ).2.1) := by
  subst hρ
  set k := e.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil)) with hk
  set cnx := (cnxE (v# 1)).evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil)) with hcnx
  have u : BitVec.ult 1#64 n = decide (1 < n.toNat) := BitVec.ult_eq_decide ..
  have one : (1#64 : BitVec 64).toNat = 1 := rfl
  have hc : (cnxE (v# 3)).evalM m P (.cons (t := .f64) k.2.1 (.cons (t := .f64) k.1
      (.cons (t := .u64) n (.cons (t := .f64) x .nil)))) = cnx := rfl
  simp only [Fn2NDI.runM, inSelIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux, ← hk,
    decide_eq_true_eq, hc, one]
  by_cases c1 : 1 < n.toNat
  · simp only [c1, ite_true]
  simp only [c1, ite_false]
  by_cases c : cnx = true
  swap
  · simp only [c, Bool.false_eq_true, ite_false]
  simp only [c, ite_true]
  by_cases n0 : n = 0#64
  · simp only [n0, ite_true]
  simp only [n0, ite_false]

theorem in_dec (name : String) (m : Mode) (x : Binary64) (n : BitVec 64)
    (h : ExecFloat.Binary.isNaN ((⟨name, inIR⟩ : Fn2NDI).runM m x n).1 = false) :
    (Fin64 x ∧ -1 + 1 / 2 ^ 53 ≤ val x ∧ n = 0#64 ∧
        (⟨name, inIR⟩ : Fn2NDI).runM m x n = (d64 0x3ff0000000000000, d64 0x3ff0000000000000)) ∨
      InDec x n ((⟨name, inIR⟩ : Fn2NDI).runM m x n).1 ((⟨name, inIR⟩ : Fn2NDI).runM m x n).2 := by
  set ρ : Env [.u64, .f64] := .cons (t := .u64) n (.cons (t := .f64) x .nil) with hρ
  have g : (⟨name, inIR⟩ : Fn2NDI).runM m x n = _ :=
    sel_runM name (.rem "(1 + x)^n in an interval, or (NaN, NaN) where undecided, in the caller's rounding mode.")
      (.ite cnGd inKernIR inOutIR) m x n ρ hρ
  rw [g] at h ⊢
  set k := (Exp.ite cnGd inKernIR inOutIR).evalM m P ρ with hk
  have kern : ExecFloat.Binary.isNaN k.1 = false → InDec x n k.1 k.2.1 := by
    intro hk1
    have e : k = if cnGd.evalM m P ρ = true then inKernIR.evalM m P ρ else inOutIR.evalM m P ρ := by
      rw [hk]; rfl
    by_cases hd : cnGd.evalM m P ρ = true
    · rw [e, ite_eq_left hd] at hk1 ⊢
      obtain ⟨G, n0⟩ := gd_spec hd
      exact kern_dec m x n G n0 hk1
    · rw [e, ite_eq_right hd] at hk1 ⊢
      exact out_dec m x n hk1
  by_cases c1 : 1 < n.toNat
  · rw [ite_eq_left c1] at h ⊢
    exact .inr (kern h)
  rw [ite_eq_right c1] at h ⊢
  by_cases cx : (cnxE (v# 1)).evalM m P ρ = true
  swap
  · rw [ite_eq_right cx] at h ⊢
    exact .inr (kern h)
  rw [ite_eq_left cx] at h ⊢
  obtain ⟨fx, x1, x2, x3⟩ := cnx_spec m (v# 1) ρ cx
  change Fin64 x at fx
  change -1 + 1 / 2 ^ 53 ≤ val x at x1
  change 1 / 2 ^ 50 ≤ |val x| at x2
  change |val x| ≤ 2 ^ 898 at x3
  by_cases n0 : n = 0#64
  · rw [ite_eq_left n0]
    exact .inl ⟨fx, x1, n0, rfl⟩
  rw [ite_eq_right n0]
  have n1 : n = 1#64 := by
    have : n.toNat ≠ 0 := fun h => n0 (BitVec.eq_of_toNat_eq h)
    exact BitVec.eq_of_toNat_eq (show n.toNat = 1 by omega)
  refine .inr ⟨fx, ?_, fun h => ?_, n0, ?_⟩
  · have : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
    linarith only [x1, this]
  · rw [h, abs_zero] at x2
    exact absurd x2 (not_le.2 (by positivity))
  rw [n1, show (1#64).toInt = 1 from rfl, zpow_one]
  exact succ_encl m x _ fx x1 x3

def tryIn : Mathri.TryInF where
  F := Mathri.Compoundn.compoundnIn
  onRun := CompoundnSpec64In
  promise_iff f := by
    change CompoundnSpec64In f.run f.fails ↔ CompoundnSpec64In (f.runM .nearest) f.fails
    rw [Fn2NDI.runM_nearest]
  fn := inFn
  anyMode m f fl hf := by
    obtain ⟨e, b1, b2, nf⟩ := hf
    have d := fun x n => in_dec "mathri_compoundn_in" m x n
    change CompoundnSpec64In (fun x n => if ExecFloat.Binary.isNaN (inFn.runM m x n).1 then f x n
        else inFn.runM m x n)
      (fun x n => if ExecFloat.Binary.isNaN (inFn.runM m x n).1 then fl x n else false)
    refine ⟨fun x n hd nofail => ?_, ?_, ?_, fun x n h => ?_⟩
    · cases c : ExecFloat.Binary.isNaN (inFn.runM m x n).1
      · simp only [c, Bool.false_eq_true, ite_false]
        rcases d x n c with ⟨-, -, n0, -⟩ | D
        · exact absurd n0 hd.2.2.2
        · exact D.encl
      · simp only [c, ite_true] at nofail ⊢; exact e x n hd nofail
    · refine Mathri.Compoundn.CompoundnEnds.patch b1 Mathri.Pow.F64.Fs.nan_fin64 fun x n => ?_
      cases c : ExecFloat.Binary.isNaN (inFn.runM m x n).1
      · rcases d x n c with ⟨fx, x1, n0, r⟩ | D
        · refine .inl ?_
          have one : (f x n).1 = d64 0x3ff0000000000000 := by
            rw [n0]
            refine b1.1 x ?_
            rintro (⟨-, a⟩ | ⟨⟨a, -⟩, -⟩)
            · linarith only [a, x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
            · rw [show ExecFloat.Binary.isFinite x = true from fx] at a; cases a
          change (if ExecFloat.Binary.isNaN (inFn.runM m x n).1 = true then f x n else inFn.runM m x n).1 = _
          rw [c, one, ite_eq_right Bool.false_ne_true]
          exact congrArg Prod.fst r
        · exact .inr ⟨D.fx, D.x1, D.x0, D.n0⟩
      · exact .inl (by simp only [c, ite_true])
    · refine Mathri.Compoundn.CompoundnEnds.patch b2 Mathri.Pow.F64.Fs.nan_fin64 fun x n => ?_
      cases c : ExecFloat.Binary.isNaN (inFn.runM m x n).1
      · rcases d x n c with ⟨fx, x1, n0, r⟩ | D
        · refine .inl ?_
          have one : (f x n).2 = d64 0x3ff0000000000000 := by
            rw [n0]
            refine b2.1 x ?_
            rintro (⟨-, a⟩ | ⟨⟨a, -⟩, -⟩)
            · linarith only [a, x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
            · rw [show ExecFloat.Binary.isFinite x = true from fx] at a; cases a
          change (if ExecFloat.Binary.isNaN (inFn.runM m x n).1 = true then f x n else inFn.runM m x n).2 = _
          rw [c, one, ite_eq_right Bool.false_ne_true]
          exact congrArg Prod.snd r
        · exact .inr ⟨D.fx, D.x1, D.x0, D.n0⟩
      · exact .inl (by simp only [c, ite_true])
    · change (if ExecFloat.Binary.isNaN (inFn.runM m x n).1 then fl x n else false) = false
      split_ifs
      · exact nf x n h
      · rfl
  theorem_ := "Mathri.Compoundn.F64.AnyMode.NoFma.tryIn"

end Mathri.Compoundn.F64.AnyMode.NoFma
