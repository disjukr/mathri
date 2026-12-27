/-
The ends of the fast paths of the directed roundings of the binary64 `_cr` exponentials, `cosh` and
`sinh` without FMA (`widen`): where `|x|`'s word is below the bound of a `Mathri.AltDir64`, its program;
beyond, a result that overflows or underflows as the mode says, and NaN between.

    |x| < B          the program of the entry
    x ≥ tp           wp * wp in the mode, which overflows: the largest finite value or +inf
    x ≤ -tn          (wn with the sign of x, for sinh) * wn in the mode: overflow or underflow
    else             NaN, undecided

`widenOver` adds the overflow end alone, for `b^x - 1`. The factor takes its last bit from `x`, so that the compiler cannot work out the product on constants,
which it would do in round-to-nearest.
-/
module

public import Mathri.Promise.AltDir64
public import Mathri.F64.Scale
import Mathri.Exp2.F64.IN.Spec
import Mathri.F64.Bits
import Mathri.F64.EnclNeg
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.NoFmaEnds

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The thresholds and factors of the ends: `tp`, `tn` the words of `|x|` from which the result for a
positive and a negative `x` is that of the ends, `wp`, `wn` their factors, and `sg` the sign bit of
`x` that the first factor takes (`sinh`), else `0`. -/
structure Ends where
  tp : BitVec 64
  tn : BitVec 64
  wp : BitVec 64
  wn : BitVec 64
  sg : BitVec 64

/-- The factor of the ends: `w` with its last bit from `x`. -/
def factor (w bx : BitVec 64) : BitVec 64 := w ||| (bx &&& 1#64)

/-- The ends on `x` (variable 0). -/
def endsIR (e : Ends) : Exp [.f64] .f64 :=
  .note (.rem "Far from 0: overflow or underflow by a product in the mode, else NaN (undecided).") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- neg: [ax, x]
  (.let_ "neg" (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 1)))
  -- near: [neg, ax, x]
  (.let_ "near" (.ult (v# 1) (.ite (v# 0) (.word e.tn) (.word e.tp)))
  -- u: [near, neg, ax, x]
  (.note (.rem "1 where x is not at an end, so that the product raises no flag.") <|
    .let_ "u" (.ite (v# 0) (.f64 0x3ff0000000000000)
      (.ofBits64 (.or (.ite (v# 1) (.word e.wn) (.word e.wp))
        (.and (.bits64 (v# 3)) (.word 1#64)))))
  -- s: [u, near, neg, ax, x]
  (.let_ "s" (.ofBits64 (.or (.bits64 (v# 0)) (.and (.bits64 (v# 4)) (.word e.sg))))
  -- r: [s, u, near, neg, ax, x]
  (.let_ "r" (.mul64 (v# 0) (v# 1))
  (.ite (v# 3) (.ofBits64 (.word 0x7ff8000000000000#64)) (v# 0)))))))

/-- The program of `f` below the word `B` of `|x|`, the ends beyond. -/
def withEnds (B : BitVec 64) (e : Ends) (f : Fn1D) : Fn1D :=
  ⟨f.name, .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word B)) true)
    f.body (endsIR e)⟩

/-! ## The products -/

private theorem bit (bx : BitVec 64) : bx &&& 1#64 = 0#64 ∨ bx &&& 1#64 = 1#64 := by
  rcases Nat.mod_two_eq_zero_or_one bx.toNat with h | h
  · left
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, h]; rfl
  · right
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, h]

/-- The product of the two factors in the mode. -/
noncomputable abbrev prod (m : Mode) (s u : BitVec 64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits s.toNat : Binary64)
    (ExecFloat.Binary.ofNatBits u.toNat) m

/-- `2^1023` squared is the rounding of every value from `2^1024` up. -/
theorem isRound_over {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (bx : BitVec 64)
    {v : ℝ} (h : 2 ^ 1024 ≤ v) :
    F64.IsRound m v (prod m (factor 0x7fe0000000000000#64 bx) (factor 0x7fe0000000000000#64 bx)) := by
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h
  have hX : (1024 : ℝ) ≤ Real.logb 2 v := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hv,
      show (1024 : ℝ) = ((1024 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h
  have hE := Mathri.Exp2.enclX_max64 hX
  rw [Real.rpow_logb (by norm_num) (by norm_num) hv] at hE
  have hr := F64.sel_spec hm hE hv.ne'
  have e : prod m (factor 0x7fe0000000000000#64 bx) (factor 0x7fe0000000000000#64 bx) =
      F64.sel m (ExecFloat.Binary.ofNatBits Mathri.Exp2.wMax64.toNat)
        (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat) := by
    unfold factor
    rcases bit bx with b | b <;> rcases hm with rfl | rfl | rfl <;> rw [b] <;> decide +kernel
  rwa [e]

/-- `-2^1023` times `2^1023` is the rounding of every value from `-2^1024` down. -/
theorem isRound_overNeg {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (bx : BitVec 64)
    {v : ℝ} (h : 2 ^ 1024 ≤ v) :
    F64.IsRound m (-v) (prod m (factor 0x7fe0000000000000#64 bx ||| 0x8000000000000000#64)
      (factor 0x7fe0000000000000#64 bx)) := by
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h
  have hX : (1024 : ℝ) ≤ Real.logb 2 v := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hv,
      show (1024 : ℝ) = ((1024 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h
  have hE := Mathri.Exp2.enclX_max64 hX
  rw [Real.rpow_logb (by norm_num) (by norm_num) hv] at hE
  have hr := F64.sel_spec hm (F64.enclX_neg hE) (neg_ne_zero.2 hv.ne')
  have e : prod m (factor 0x7fe0000000000000#64 bx ||| 0x8000000000000000#64)
        (factor 0x7fe0000000000000#64 bx) =
      F64.sel m (-ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)
        (-ExecFloat.Binary.ofNatBits Mathri.Exp2.wMax64.toNat) := by
    unfold factor
    rcases bit bx with b | b <;> rcases hm with rfl | rfl | rfl <;> rw [b] <;> decide +kernel
  rwa [e]

/-- `2^-1022` squared is the rounding of every positive value below `2^-1074`. -/
theorem isRound_under {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (bx : BitVec 64)
    {v : ℝ} (hv : 0 < v) (h : v < 2 ^ (-1074 : ℤ)) :
    F64.IsRound m v (prod m (factor 0x0010000000000000#64 bx) (factor 0x0010000000000000#64 bx)) := by
  have hX : Real.logb 2 v < -1074 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hv,
      show (-1074 : ℝ) = ((-1074 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact h
  have hE := Mathri.Exp2.enclX_min hX
  rw [Real.rpow_logb (by norm_num) (by norm_num) hv] at hE
  have hr := F64.sel_spec hm hE hv.ne'
  have e : prod m (factor 0x0010000000000000#64 bx) (factor 0x0010000000000000#64 bx) =
      F64.sel m (F64.d64 0) (F64.d64 1) := by
    unfold factor
    rcases bit bx with b | b <;> rcases hm with rfl | rfl | rfl <;> rw [b] <;> decide +kernel
  rwa [e]

/-! ## The program -/

/-- What the ends give at `x` when `|x|`'s word `a` reaches the threshold of its side. -/
noncomputable def endVal (e : Ends) (m : Mode) (bx : BitVec 64) : Binary64 :=
  let w := if (0x7fffffffffffffff#64 : BitVec 64).toNat < bx.toNat then e.wn else e.wp
  prod m (factor w bx ||| (bx &&& e.sg)) (factor w bx)

theorem withEnds_runM (B : BitVec 64) (e : Ends) (f : Fn1D) (m : Mode) (x : Binary64)
    (bx : BitVec 64) (hbx : bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    (withEnds B e f).runM m x =
      if (bx &&& 0x7fffffffffffffff#64).toNat < B.toNat then f.runM m x
      else if (bx &&& 0x7fffffffffffffff#64).toNat <
          (if (0x7fffffffffffffff#64 : BitVec 64).toNat < bx.toNat then e.tn else e.tp).toNat
        then altNaN64 else endVal e m bx := by
  unfold withEnds Fn1D.runM
  by_cases h : (bx &&& 0x7fffffffffffffff#64).toNat < B.toNat
  · rw [ite_eq_left h]
    simp only [Exp.evalM]
    refine ite_eq_left ?_
    simp only [Env.get, ← hbx, decide_eq_true h]
  · rw [ite_eq_right h]
    simp only [Exp.evalM]
    refine (ite_eq_right ?_).trans ?_
    · simp only [Env.get, ← hbx, decide_eq_false h, Bool.false_eq_true, not_false_eq_true]
    unfold endsIR endVal factor altNaN64
    have w : ∀ w : BitVec 64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.ofNatBits w.toNat : Binary64)) = w := fun w => by
      rw [toNatBits_ofNatBits64 _ w.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [Exp.evalM, Env.get, ← hbx, decide_eq_true_eq]
    by_cases hn : (0x7fffffffffffffff#64 : BitVec 64).toNat < bx.toNat
    · simp only [hn, ite_true]
      split_ifs <;> first | rfl | (erw [w])
    · simp only [hn, ite_false]
      split_ifs <;> first | rfl | (erw [w])

/-- The word of `+inf`: every finite `x`. -/
def wInf : BitVec 64 := 0x7ff0000000000000#64

/-- **The entry with its ends**: `d` below its bound, and beyond it the ends, when the products round
`d.F` there. -/
def widen (d : AltDir64) (e : Ends)
    (hpos : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, F64.Fin64 x →
      ∀ bx : BitVec 64, bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → bx.toNat < 2 ^ 63 →
      e.tp.toNat ≤ (bx &&& 0x7fffffffffffffff#64).toNat →
      F64.IsRound m (d.F.out (F64.val x)) (endVal e m bx))
    (hneg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, F64.Fin64 x →
      ∀ bx : BitVec 64, bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → 2 ^ 63 ≤ bx.toNat →
      e.tn.toNat ≤ (bx &&& 0x7fffffffffffffff#64).toNat →
      F64.IsRound m (d.F.out (F64.val x)) (endVal e m bx)) : AltDir64 where
  func := d.func
  F := d.F
  alt := withEnds d.bound e d.alt
  lo := d.lo
  bound := wInf
  special := d.special
  anyMode := fun m hm x hx hl _ => by
    obtain ⟨bx, hbx⟩ : ∃ bx : BitVec 64, bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) :=
      ⟨_, rfl⟩
    rw [withEnds_runM d.bound e d.alt m x bx hbx]
    split_ifs with h hn hf hf
    · refine d.anyMode m hm x hx hl ?_
      unfold alt64Cond; rwa [← hbx]
    · exact Or.inl rfl
    · exact Or.inr (.of <| .inl <| hneg m hm x hx bx hbx (by
        rw [show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl] at hn; omega)
        (not_lt.1 hf))
    · exact Or.inl rfl
    · exact Or.inr (.of <| .inl <| hpos m hm x hx bx hbx (by
        rw [show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl] at hn; omega)
        (not_lt.1 hf))
  worth := wInf
  theorem_ := d.theorem_

/-- `|x|` from the threshold `t` of value `T`, on the side of the sign of `x`. -/
theorem side {x : Binary64} (hx : F64.Fin64 x) {bx t : BitVec 64}
    (hbx : bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (ht : 2 ^ 52 ≤ t.toNat) {T : ℝ}
    (hT : wordAbs t.toNat = T) (h : t.toNat ≤ (bx &&& 0x7fffffffffffffff#64).toNat) :
    (bx.toNat < 2 ^ 63 → T ≤ F64.val x) ∧ (2 ^ 63 ≤ bx.toNat → F64.val x ≤ -T) := by
  have hb : bx.toNat = ExecFloat.Binary.toNatBits x := by
    rw [hbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  rw [hbx, word64_abs_toNat] at h
  have ha : T ≤ |F64.val x| := by
    obtain ⟨-, h2, h3⟩ := word_cmp hx ht
    rcases lt_or_eq_of_le h with h' | h'
    · exact hT ▸ (h3 h').le
    · exact hT ▸ (h2 h'.symm).ge
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  rw [hb]
  exact ⟨fun p => by rwa [abs_of_nonneg (s1 p)] at ha,
    fun p => by rw [abs_of_nonpos (s2 p)] at ha; linarith only [ha]⟩

/-- The ends of a positive `x`. -/
theorem endVal_pos (e : Ends) (m : Mode) {bx : BitVec 64} (h : bx.toNat < 2 ^ 63)
    (hsg : bx &&& e.sg = 0#64) : endVal e m bx = prod m (factor e.wp bx) (factor e.wp bx) := by
  unfold endVal
  dsimp only
  rw [ite_eq_right (show ¬ (0x7fffffffffffffff#64 : BitVec 64).toNat < bx.toNat by
    rw [show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl]; omega), hsg,
    BitVec.or_zero]

/-- The ends of a negative `x`. -/
theorem endVal_neg (e : Ends) (m : Mode) {bx s : BitVec 64} (h : 2 ^ 63 ≤ bx.toNat)
    (hsg : bx &&& e.sg = s) : endVal e m bx = prod m (factor e.wn bx ||| s) (factor e.wn bx) := by
  unfold endVal
  dsimp only
  rw [ite_eq_left (show (0x7fffffffffffffff#64 : BitVec 64).toNat < bx.toNat by
    rw [show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl]; omega), hsg]

/-! ## The overflow end alone

For `b^x - 1`, whose program takes every `x` below the overflow end by itself. -/

/-- Whether `x` is positive with its word from `t`. -/
def isOverIR (t : BitVec 64) {Γ : List Ty} : Exp (.f64 :: Γ) .bool :=
  .ult (.isub (.bits64 (v# 0)) (.word t)) (.word (0x8000000000000000#64 - t))

/-- The overflow of the mode on `x` (variable 0), positive with its word from `t`. -/
def overIR (t : BitVec 64) : Exp [.f64] .f64 :=
  .note (.rem "Far above 0: the overflow of the mode, by a product.") <|
  .let_ "u" (.ite (isOverIR t)
    (.ofBits64 (.or (.word 0x7fe0000000000000#64) (.and (.bits64 (v# 0)) (.word 1#64))))
    (.f64 0x3ff0000000000000))
  (.mul64 (v# 0) (v# 0))

/-- The program of `f`, and the overflow from the word `t` of a positive `x` up. -/
def withOver (t : BitVec 64) (f : Fn1D) : Fn1D :=
  ⟨f.name, .ite (.expect (isOverIR t) false) (overIR t) f.body⟩

theorem withOver_runM {t : BitVec 64} (ht : t.toNat < 2 ^ 63) (f : Fn1D) (m : Mode) (x : Binary64)
    (bx : BitVec 64) (hbx : bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    (withOver t f).runM m x =
      if t.toNat ≤ bx.toNat ∧ bx.toNat < 2 ^ 63 then
        prod m (factor 0x7fe0000000000000#64 bx) (factor 0x7fe0000000000000#64 bx)
      else f.runM m x := by
  have hc : (bx - t).toNat < (0x8000000000000000#64 - t).toNat ↔
      t.toNat ≤ bx.toNat ∧ bx.toNat < 2 ^ 63 := by
    have h1 := bx.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_sub,
      show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 from rfl]
    omega
  unfold withOver Fn1D.runM
  by_cases h : t.toNat ≤ bx.toNat ∧ bx.toNat < 2 ^ 63
  · rw [ite_eq_left h]
    simp only [Exp.evalM]
    refine (ite_eq_left ?_).trans ?_
    · simp only [isOverIR, Exp.evalM, Env.get, ← hbx, decide_eq_true (hc.2 h)]
    unfold overIR isOverIR factor
    simp only [Exp.evalM, Env.get, ← hbx, decide_eq_true_eq, ite_eq_left (hc.2 h)]
  · rw [ite_eq_right h]
    simp only [Exp.evalM]
    refine ite_eq_right ?_
    simp only [isOverIR, Exp.evalM, Env.get, ← hbx, decide_eq_false (mt hc.1 h),
      Bool.false_eq_true, not_false_eq_true]

/-- **The entry with its overflow end**: `d`, and from the word `t` of a positive `x` up the product,
which rounds `d.F` there when that reaches `2^1024` from `tv`, the value of `t`. -/
def widenOver (d : AltDir64) (t : BitVec 64) (tv : ℝ) (ht : 2 ^ 52 ≤ t.toNat)
    (ht' : t.toNat < 2 ^ 63) (htv : wordAbs t.toNat = tv)
    (hF : ∀ v : ℝ, tv ≤ v → 2 ^ 1024 ≤ d.F.out v) : AltDir64 where
  func := d.func
  F := d.F
  alt := withOver t d.alt
  lo := d.lo
  bound := d.bound
  special := d.special
  anyMode := fun m hm x hx hl hc => by
    obtain ⟨bx, hbx⟩ : ∃ bx : BitVec 64, bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) :=
      ⟨_, rfl⟩
    rw [withOver_runM ht' d.alt m x bx hbx]
    split_ifs with h
    · refine Or.inr (.of <| .inl <| isRound_over hm bx (hF _ ?_))
      refine (side hx hbx ht htv ?_).1 h.2
      rw [BitVec.toNat_and, show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h.2]
      exact h.1
    · exact d.anyMode m hm x hx hl hc
  worth := d.worth
  theorem_ := d.theorem_

/-! ## The exponentials -/

/-- `2^1024 ≤ e^t` from `t ≥ 1024 log 2`. -/
theorem two_pow_le_exp {n : ℕ} {t : ℝ} (h : n * Real.log 2 ≤ t) : (2 : ℝ) ^ n ≤ Real.exp t := by
  have := Real.exp_le_exp.2 h
  rwa [Real.exp_nat_mul, Real.exp_log (by norm_num)] at this

/-- `e^-t < 2^-1074` from `t > 1074 log 2`. -/
theorem exp_neg_lt {t : ℝ} (h : 1074 * Real.log 2 < t) : Real.exp (-t) < 2 ^ (-1074 : ℤ) := by
  rw [show (2 : ℝ) ^ (-1074 : ℤ) = Real.exp (-(1074 * Real.log 2)) by
    rw [Real.exp_neg, zpow_neg]
    congr 1
    rw [show (1074 : ℝ) = ((1074 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
    norm_cast]
  exact Real.exp_lt_exp.2 (by linarith only [h])

end Mathri.Exp2.NoFmaEnds
