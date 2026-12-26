/-
What the binary64 powers without unpredictable branches share: the gates, the final select between the
exponential and `+∞` or `+0`, and, for the tiers in plain binary64 (`p12`, `p25`), the kernel.

One gate of two compares on words lets in the normal `|x|` and the finite `y`, `x < 0` only for `|y| ≥ 2^53`
(then `y` is an even integer). The kernel takes `log2|x|`, `t = y·l`, and the formula of
`Mathri.Pow.F64.LiteKer` for `2^t` with no test at all; a select on `|t| < 1080` takes it, or `sat`. The
word of `|t|` is returned beside it: the program in front (`Mathri.Pow.F64.SelFns`) runs the old one for
`lim ≤ |t| < 1080`.

`big` and `sat_close` are about `t = y·l` alone, so a kernel with a pair `(th, tl)` can use them on `th`.
-/
module

public import Mathri.Pow.F64.LiteRed
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.Far
import Mathri.F64.Ovf
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Exp2 (wSH44 p0TabOK)
open Mathri.Pow.F64.Fs (P0 fsExp fsT)
open Mathri.Pow.F64.Dd (ddTabOK ddTab4OK ddExpOK ddIn)
open Mathri.Pow.F64.Lite

set_option exponentiation.threshold 2000

/-! ## Words -/

def mask : BitVec 64 := 0x7fffffffffffffff#64

/-- The word of `|x|`. -/
def absW (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& mask

theorem absW_toNat (x : Binary64) : (absW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  word64_abs_toNat x

/-- `|x|`, as the program makes it. -/
def absX (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (absW x).toNat

theorem absX_eq (x : Binary64) : absX x = ExecFloat.Binary.abs x := by
  rw [abs_eq_word, absX, absW_toNat]

/-! ## The gates -/

/-- `0` for `x ≥ +0`, the word of `2^53` for the others: the least word of `|y|` that the gate takes. -/
def loW (x : Binary64) : BitVec 64 :=
  (0#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 63)) &&& 0x4340000000000000#64

/-- On `[y, x]`, for `pow`. -/
def powG : Exp [.f64, .f64] .bool :=
  .let_ "lo" (.and (.isub (.word 0#64) (.shr (.bits64 (v# 1)) 63)) (.word 0x4340000000000000#64))
  (.eq (.or
    (.ite (.ult (.isub (.and (.bits64 (v# 2)) (.word mask)) (.word 0x0010000000000000#64))
      (.word 0x7fe0000000000000#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word mask)) (v# 0)) (.isub (.word 0x7ff0000000000000#64) (v# 0)))
      (.word 0#64) (.word 1#64))) (.word 0#64))

/-- On `[y, x]`, for `powr`: `x` positive and normal, `y` finite. -/
def powrG : Exp [.f64, .f64] .bool :=
  .eq (.or
    (.ite (.ult (.isub (.bits64 (v# 1)) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word mask)) (.word 0x7ff0000000000000#64)) (.word 0#64) (.word 1#64)))
    (.word 0#64)

/-- On `[n, x]`, for `pown`: `|x|` normal and finite. -/
def pownG : Exp [.u64, .f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 1)) (.word mask)) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64)

private theorem or01 {p q : Prop} [Decidable p] [Decidable q]
    (h : ((if p then 0#64 else 1#64) ||| (if q then 0#64 else 1#64) : BitVec 64) = 0#64) : p ∧ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ite_true, ite_false] at h
  · exact ⟨hp, hq⟩
  all_goals exact absurd h (by decide)

/-- `|x|` normal and finite. -/
structure Norm (x : Binary64) : Prop where
  fin : Fin64 x
  abs : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x|

theorem Norm.ne {x : Binary64} (h : Norm x) : val x ≠ 0 :=
  abs_pos.1 (lt_of_lt_of_le (two_zpow_pos _) h.abs)

theorem Norm.absX {x : Binary64} (h : Norm x) :
    Fin64 (Sel.absX x) ∧ val (Sel.absX x) = |val x| ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val (Sel.absX x) := by
  rw [absX_eq]
  exact ⟨abs_fin h.fin, val_abs h.fin, by rw [val_abs h.fin]; exact h.abs⟩

theorem norm_of_word {x : Binary64}
    (h : (absW x - 0x0010000000000000#64).toNat < 0x7fe0000000000000) : Norm x := by
  have hw := (absW x).isLt
  rw [BitVec.toNat_sub, show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl] at h
  have h1 : 2 ^ 52 ≤ (absW x).toNat ∧ (absW x).toNat < 0x7ff0000000000000 := by omega
  rw [absW_toNat] at h1
  have fx : Fin64 x := fin_of_magword h1.2
  refine ⟨fx, ?_⟩
  obtain ⟨-, w2, w3⟩ := word_cmp fx (c := 2 ^ 52) le_rfl
  have e : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
  rw [e] at w2 w3
  rcases eq_or_lt_of_le h1.1 with g | g
  · exact (w2 g.symm).symm.le
  · exact (w3 g).le

/-- A finite binary64 of magnitude `2^53` or more is an even integer. -/
theorem even_of_big {y : Binary64} (fy : Fin64 y) (h : (2 : ℝ) ^ 53 ≤ |val y|) : ∃ m : ℤ, val y = (2 * m : ℤ)
    := by
  obtain ⟨m, e, ey, hm, -⟩ := onGrid_val fy
  have e1 : 1 ≤ e := by
    by_contra hc
    have a : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have b : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    rw [ey, abs_mul, abs_of_pos (two_zpow_pos e)] at h
    have := mul_le_mul_of_nonneg_left a (abs_nonneg (m : ℝ))
    linarith only [this, b, h]
  refine ⟨m * 2 ^ (e - 1).toNat, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, e = (k : ℤ) + 1 := ⟨(e - 1).toNat, by omega⟩
  rw [ey, hk, show (k : ℤ) + 1 - 1 = (k : ℤ) by ring, Int.toNat_natCast, zpow_add_one₀ (by norm_num),
    zpow_natCast]
  push_cast; ring

/-- What the gate of `pow` gives. -/
theorem powG_spec {x y : Binary64} (h : powG.evalP P0 (.cons y (.cons x .nil)) = true) :
    Norm x ∧ Fin64 y ∧ (val x < 0 → ∃ m : ℤ, val y = (2 * m : ℤ)) := by
  have h' : ((if (absW x - 0x0010000000000000#64).toNat < 0x7fe0000000000000 then 0#64 else 1#64) |||
      (if (absW y - loW x).toNat < (0x7ff0000000000000#64 - loW x).toNat then 0#64 else 1#64) : BitVec 64) =
        0#64 := by
    have := of_decide_eq_true h
    simp only [Exp.evalP, Env.get, decide_eq_true_eq] at this
    exact this
  obtain ⟨h1, h2⟩ := or01 h'
  have nx := norm_of_word h1
  have hN : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    have hw' := (absW x).isLt
    have h1' := h1
    rw [BitVec.toNat_sub, show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl, absW_toNat] at h1'
    omega
  have hb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    sp64_bits x
  have hx := toNatBits_lt64 x
  have ay := (absW y).isLt
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have lo : loW x = 0#64 := by
      have : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 63 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hs]; rfl
      unfold loW; rw [this]; rfl
    rw [lo, BitVec.sub_zero, BitVec.sub_zero, absW_toNat] at h2
    exact ⟨nx, fin_of_magword h2, fun g => absurd ((sign_word nx.fin hN).1 hs) (not_lt.2 g.le)⟩
  · have lo : loW x = 0x4340000000000000#64 := by
      have : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 63 = 1#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow,
          show (1#64).toNat = 1 from rfl]
        omega
      unfold loW; rw [this]; rfl
    rw [lo, BitVec.toNat_sub, show (0x4340000000000000#64).toNat = 0x4340000000000000 from rfl,
      show (0x7ff0000000000000#64 - 0x4340000000000000#64 : BitVec 64).toNat = 0x3cb0000000000000 by decide] at h2
    have h3 : 0x4340000000000000 ≤ (absW y).toNat ∧ (absW y).toNat < 0x7ff0000000000000 := by omega
    rw [absW_toNat] at h3
    have fy : Fin64 y := fin_of_magword h3.2
    refine ⟨nx, fy, fun _ => even_of_big fy ?_⟩
    obtain ⟨-, w2, w3⟩ := word_cmp fy (c := 0x4340000000000000) (by norm_num)
    have e : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num
    rw [e] at w2 w3
    rcases eq_or_lt_of_le h3.1 with g | g
    · exact (w2 g.symm).symm.le
    · exact (w3 g).le

/-- What the gate of `powr` gives. -/
theorem powrG_spec {x y : Binary64} (h : powrG.evalP P0 (.cons y (.cons x .nil)) = true) :
    Norm x ∧ 0 < val x ∧ Fin64 y := by
  have h' : ((if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 0x0010000000000000#64).toNat <
        0x7fe0000000000000 then 0#64 else 1#64) |||
      (if (absW y).toNat < 0x7ff0000000000000 then 0#64 else 1#64) : BitVec 64) = 0#64 := by
    have := of_decide_eq_true h
    simp only [Exp.evalP, Env.get, decide_eq_true_eq] at this
    exact this
  obtain ⟨h1, h2⟩ := or01 h'
  have hb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    sp64_bits x
  have hx := toNatBits_lt64 x
  rw [BitVec.toNat_sub, show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl, hb] at h1
  have h3 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by omega
  have nx : Norm x := by
    refine norm_of_word ?_
    rw [BitVec.toNat_sub, show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl, absW_toNat,
      Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x < 2 ^ 63)]
    omega
  rw [absW_toNat] at h2
  exact ⟨nx, (sign_word nx.fin (by rw [Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x < 2 ^ 63)]; omega)).1
    (by omega), fin_of_magword h2⟩

/-- What the gate of `pown` gives. -/
theorem pownG_spec {x : Binary64} {n : BitVec 64} (h : pownG.evalP P0 (.cons n (.cons x .nil)) = true) :
    Norm x := by
  apply norm_of_word
  have : (absW x - 0x0010000000000000#64) < 0x7fe0000000000000#64 := of_decide_eq_true h
  exact this

/-! ## The product and the select -/

/-- `1080`. -/
def w1080 : BitVec 64 := 0x4090e00000000000#64

/-- `+0` below `0`, else `+∞`. -/
def satV (t : Binary64) : Binary64 :=
  if decide (t < d64 0) then d64 0 else ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat

/-- A product of finite operands that is not `0`: rounded once, or the infinity of its sign. -/
theorem mul_cases {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : val a * val b ≠ 0) :
    (Fin64 (a * b) ∧ val (a * b) = Model.roundAt fmt (val a * val b)) ∨
      (1080 < |val a * val b| ∧ a * b = ExecFloat.Binary.ofNatBits
        (if val a * val b < 0 then 0xfff0000000000000 else 0x7ff0000000000000)) := by
  obtain ⟨dx, hdx⟩ := Model.exists_toDyadic?_of_isFinite ha
  obtain ⟨dy, hdy⟩ := Model.exists_toDyadic?_of_isFinite hb
  have hv := Model.toReal_mulDyadic_of_toDyadic?_some hdx hdy
  have hva : Model.toReal (ExecFloat.Binary.toModel a) * Model.toReal (ExecFloat.Binary.toModel b) =
      val a * val b := rfl
  rw [hva] at hv
  have hs : (dx.significand == 0 || dy.significand == 0) = false := by
    by_contra hc
    simp only [Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hc
    apply h0
    rw [← hv]
    rcases hc with hc | hc <;> simp [Dyadic.toReal, hc]
  obtain ⟨d, hd, hdv⟩ : ∃ d : FloatLib.Numerics.Dyadic, ExecFloat.Binary.toModel (a * b) = Model.roundDyadic
      fmt d ∧
      d.toReal = val a * val b := by
    refine ⟨_, ?_, hv⟩
    rw [ExecFloat.Binary.toModel_hMul, Model.Proof.mul_eq_spec]
    simp only [Model.Spec.mul, hdx, hdy, hs, Bool.false_eq_true, ↓reduceIte]
    rfl
  by_cases hle : |Model.roundAt fmt d.toReal| ≤ (Model.posMaxFinite fmt).toReal
  · obtain ⟨h1, -⟩ := (Model.roundDyadic_spec fmt d).1 hle
    have hf : Fin64 (a * b) := by
      unfold Fin64 ExecFloat.Binary.isFinite; rw [hd]; exact h1
    exact .inl ⟨hf, mul_val hf⟩
  · right
    have big : 1080 < |val a * val b| := by
      by_contra hc
      obtain ⟨c1, c2⟩ := abs_le.1 (not_lt.1 hc)
      have u := Model.roundAt_mono fmt c2
      have l := Model.roundAt_mono fmt c1
      have gp : OnGrid (1080 : ℝ) := by
        simpa using onGrid_of_int 1080 0 (by norm_num) (by norm_num)
      have gn : OnGrid (-1080 : ℝ) := by
        simpa using onGrid_of_int (-1080) 0 (by norm_num) (by norm_num)
      rw [roundAt_of_onGrid gp] at u
      rw [roundAt_of_onGrid gn] at l
      refine hle ?_
      rw [hdv, posMax_eq]
      exact (abs_le.2 ⟨l, u⟩).trans (by norm_num)
    refine ⟨big, ?_⟩
    have ho := (Model.roundDyadic_spec fmt d).2 (lt_of_not_ge hle)
    have hn : d.negative = decide (val a * val b < 0) := by
      rw [← hdv]
      rw [← hdv] at h0
      rcases d with ⟨s, m, e⟩
      have q : (0 : ℝ) ≤ (m : ℝ) * 2 ^ e := mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
      cases s
      · simp only [Dyadic.toReal, Dyadic.cast_signedSignificand, Bool.false_eq_true, ite_false, one_mul] at h0 ⊢
        exact (decide_eq_false (not_lt.2 q)).symm
      · simp only [Dyadic.toReal, Dyadic.cast_signedSignificand, ite_true, neg_mul, one_mul] at h0 ⊢
        exact (decide_eq_true (lt_of_le_of_ne (neg_nonpos.2 q) h0)).symm
    rw [hn] at ho
    rw [← ExecFloat.Binary.ofModel_toModel (a * b), hd, ho]
    by_cases g : val a * val b < 0
    · rw [decide_eq_true g, ite_eq_left g]; decide
    · rw [decide_eq_false g, ite_eq_right g]; decide

private theorem zero64 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w1080_abs : wordAbs w1080.toNat = 1080 := by
  change wordAbs 0x4090e00000000000 = 1080; unfold wordAbs; norm_num

/-- **The product `t = y·l`** against the real `y·l`, by the word of `|t|`. -/
theorem big {y l : Binary64} (fy : Fin64 y) (fl : Fin64 l) :
    ((absW (y * l)).toNat < w1080.toNat → |val y * val l| ≤ 1100) ∧
    (¬ (absW (y * l)).toNat < w1080.toNat →
      1079 ≤ |val y * val l| ∧ (satV (y * l) = if val y * val l < 0 then d64 0
        else ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)) := by
  have rn : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 :=
    fun z => weaken_η (roundAt_err z)
  constructor
  · intro h
    obtain ⟨ft, ht⟩ := Fs.fs_lt (by decide) (by decide) h
    rw [w1080_abs, mul_val ft] at ht
    have e := rn (val y * val l)
    have a := abs_sub_abs_le_abs_sub (val y * val l) (Model.roundAt fmt (val y * val l))
    rw [abs_sub_comm] at a
    linarith only [e, a, ht]
  · intro h
    have nb : Fin64 (y * l) → 1080 ≤ |val (y * l)| := fun ft => by
      obtain ⟨-, w2, w3⟩ := word_cmp ft (c := w1080.toNat) (by decide)
      rw [← absW_toNat] at w2 w3
      rw [w1080_abs] at w2 w3
      rcases eq_or_lt_of_le (not_lt.1 h) with g | g
      · exact (w2 g.symm).symm.le
      · exact (w3 g).le
    have z0 : val y * val l ≠ 0 := fun g => by
      have ft : Fin64 (y * l) := mul_fin fy fl (by rw [g, abs_zero]; positivity)
      have := nb ft
      rw [mul_val ft, g, show Model.roundAt fmt 0 = 0 from roundAt_of_onGrid onGrid_zero, abs_zero] at this
      norm_num at this
    rcases mul_cases fy fl z0 with ⟨ft, vt⟩ | ⟨b, et⟩
    · have h1 := nb ft
      have e := rn (val y * val l)
      rw [← vt] at e
      have a := abs_sub_abs_le_abs_sub (val (y * l)) (val y * val l)
      refine ⟨by linarith only [e, a, h1], ?_⟩
      have sg : y * l < d64 0 ↔ val y * val l < 0 := by
        rw [lt_iff ft zero64.1, zero64.2]
        constructor
        · intro g
          by_contra c
          have := roundAt_nonneg (not_lt.1 c)
          rw [← vt] at this
          linarith only [this, g]
        · intro g
          have := Model.roundAt_mono fmt g.le
          rw [show Model.roundAt fmt 0 = 0 from roundAt_of_onGrid onGrid_zero, ← vt] at this
          refine lt_of_le_of_ne this fun c => ?_
          rw [c, abs_zero] at h1
          norm_num at h1
      unfold satV
      by_cases g : val y * val l < 0
      · rw [ite_eq_left g]; exact ite_eq_left (decide_eq_true (sg.2 g))
      · rw [ite_eq_right g]; exact ite_eq_right (by rw [decide_eq_true_iff]; exact fun c => g (sg.1 c))
    · refine ⟨by linarith only [b], ?_⟩
      rw [et]
      unfold satV
      by_cases g : val y * val l < 0
      · rw [ite_eq_left g, ite_eq_left g]
        exact ite_eq_left (by decide)
      · rw [ite_eq_right g, ite_eq_right g]
        exact ite_eq_right (by decide)

/-- **The select**, for `|t| ≥ 1080`: `l` is next to `L` relatively, and `X` next to `y·L`. -/
theorem sat_close {y l : Binary64} {L X w : ℝ} {p : ℤ} (hp : 0 ≤ p) (fy : Fin64 y) (fl : Fin64 l)
    (hl : |val l - L| ≤ |L| / 2 ^ 20) (hw : w ≤ 1 / 2 ^ 34) (hX : |X - val y * L| ≤ w * |val y * L|)
    (h : ¬ (absW (y * l)).toNat < w1080.toNat) : Close64 (satV (y * l)) ((2 : ℝ) ^ X) p := by
  obtain ⟨h1, h2⟩ := (big fy fl).2 h
  rw [h2]
  have a := mul_le_mul_of_nonneg_left hl (abs_nonneg (val y))
  rw [← abs_mul, mul_sub, mul_div_assoc', ← abs_mul] at a
  have b := mul_le_mul_of_nonneg_right hw (abs_nonneg (val y * L))
  have c := hX.trans b
  generalize val y * val l = Z at *
  generalize val y * L = Y at *
  split_ifs with g
  · rw [abs_of_neg g] at h1
    have : Y < 0 := by
      by_contra n
      rw [abs_of_nonneg (not_lt.1 n)] at a
      have := (abs_le.1 a).1
      linarith only [this, g, h1, not_lt.1 n]
    rw [abs_of_neg this] at a c
    have a1 := abs_le.1 a
    have c1 := abs_le.1 c
    exact low_close hp (by linarith only [a1.1, a1.2, c1.1, c1.2, h1, this])
  · rw [abs_of_nonneg (not_lt.1 g)] at h1
    have : 0 ≤ Y := by
      by_contra n
      rw [abs_of_neg (not_le.1 n)] at a
      have := (abs_le.1 a).2
      linarith only [this, g, h1, not_le.1 n]
    rw [abs_of_nonneg this] at a c
    have a1 := abs_le.1 a
    have c1 := abs_le.1 c
    exact high_close p (by linarith only [a1.1, a1.2, c1.1, c1.2, h1, this])

/-- `log2` of a positive binary64 other than `1` is at least `2^-53` away from `0`. -/
theorem log_ne_one {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≠ 1) :
    1 / 2 ^ 53 ≤ |Real.logb 2 (val x)| := by
  have far : val x ≤ 1 - 1 / 2 ^ 53 ∨ 1 + 1 / 2 ^ 53 ≤ val x := by
    by_contra c
    rw [not_or, not_le, not_le] at c
    obtain ⟨m, e, ex, hm, -⟩ := onGrid_val fx
    have m2 : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    by_cases he : -53 ≤ e
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, e = (k : ℤ) - 53 := ⟨(e + 53).toNat, by omega⟩
      have v : val x * 2 ^ 53 = ((m * 2 ^ k : ℤ) : ℝ) := by
        rw [ex, hk, zpow_sub₀ (by norm_num), zpow_natCast, show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_cast]
        push_cast; field_simp
      have l : (2 ^ 53 - 1 : ℤ) < m * 2 ^ k := by
        have : ((2 ^ 53 - 1 : ℤ) : ℝ) < ((m * 2 ^ k : ℤ) : ℝ) := by
          rw [← v]; push_cast; linarith only [c.1]
        exact_mod_cast this
      have u : m * 2 ^ k < (2 ^ 53 + 1 : ℤ) := by
        have : ((m * 2 ^ k : ℤ) : ℝ) < ((2 ^ 53 + 1 : ℤ) : ℝ) := by
          rw [← v]; push_cast; linarith only [c.2]
        exact_mod_cast this
      have : m * 2 ^ k = 2 ^ 53 := by omega
      rw [this] at v
      refine h1 ?_
      push_cast at v
      linarith only [v]
    · have a : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have b := mul_le_mul m2.le a (two_zpow_pos e).le (by positivity)
      have c' : val x ≤ |(m : ℝ)| * 2 ^ e := by
        rw [ex]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (two_zpow_pos e).le
      have h2 : (2 : ℝ) ^ 53 * 2 ^ (-54 : ℤ) = 1 / 2 := by norm_num
      have h3 := (c'.trans b).trans_eq h2
      have h4 : (1 : ℝ) / 2 ^ 53 ≤ 1 / 4 := by norm_num
      linarith only [h3, h4, c.1]
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have key : 1 / 2 ^ 53 / (1 + 1 / 2 ^ 53) ≤ |Real.log (val x)| := by
    rcases far with g | g
    · have a := Real.log_le_sub_one_of_pos h0
      have : 1 / 2 ^ 53 / (1 + 1 / 2 ^ 53) ≤ (1 : ℝ) / 2 ^ 53 := div_le_self (by positivity) (by norm_num)
      exact le_trans (by linarith only [a, g, this]) (neg_le_abs _)
    · have a := Real.one_sub_inv_le_log_of_pos h0
      have b : (val x)⁻¹ ≤ (1 + 1 / 2 ^ 53)⁻¹ := inv_anti₀ (by positivity) g
      have e : 1 - (1 + 1 / 2 ^ 53 : ℝ)⁻¹ = 1 / 2 ^ 53 / (1 + 1 / 2 ^ 53) := by
        rw [inv_eq_one_div]; field_simp; ring
      exact le_trans (by linarith only [a, b, e]) (le_abs_self _)
  rw [Real.logb, abs_div, abs_of_pos l2, le_div_iff₀ l2]
  have l3 : Real.log 2 ≤ 6932 / 10000 := by
    have := Real.log_two_lt_d9
    linarith only [this]
  have : (1 : ℝ) / 2 ^ 53 * (6932 / 10000) ≤ 1 / 2 ^ 53 / (1 + 1 / 2 ^ 53) := by norm_num
  exact le_trans (mul_le_mul_of_nonneg_left l3 (by positivity)) (this.trans key)

/-! ## The kernel in plain binary64 -/

/-- `2^t` by the formula of `Mathri.Pow.F64.LiteKer`, for any `t`. -/
def expV (nf : Bool) (E : List (BitVec 64)) (S : Poly) (t : Binary64) : Binary64 :=
  let v := t + d64 wSH44
  let rr := t - (v - d64 wSH44)
  ma nf (fsT E v) (rr * S.P rr) (fsT E v)

/-- The select, and the word of `|t|`. -/
def selRun (nf : Bool) (E : List (BitVec 64)) (S : Poly) (y r s : Binary64) : Binary64 × BitVec 64 × Unit :=
  let t := y * ltL nf S r s
  (if decide ((absW t).toNat < w1080.toNat) then expV nf E S t else satV t, absW t, ())

/-- On `[s, r, y, …]`. -/
def selIR (nf : Bool) (E : List (BitVec 64)) (S : Poly) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  -- r2: [s, r, y]; l: [r2, s, r, y]; t: [l, r2, s, r, y]; at: [t, l, …]; v: [at, t, …]; rr: [v, at, t, …]
  .note (.rem "t = y*(s + log2(1 + r)) = y*log2|x|") <|
  .let_ "r2" (.mul64 (v# 1) (v# 1))
  (.let_ "l" (maIR nf (v# 0) (S.QIR (v# 2) (v# 0)) (maIR nf (v# 2) (.f64 Fs.wC1h) (v# 1)))
  (.let_ "t" (.mul64 (v# 4) (v# 0))
  (.let_ "at" (.and (.bits64 (v# 0)) (.word mask))
  (.note (.rem "2^t = T*(1 + rr*P(rr)): T from the table, rr the rest of t. This runs for every t: for") <|
   .note (.rem "|t| >= 1080 the select at the end drops the result") <|
  .let_ "v" (.add64 (v# 1) (.f64 wSH44))
  (.let_ "rr" (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
  -- b: [rr, v, at, t, …]; T: [b, rr, …]; e: [T, b, rr, v, at, t, …]; sat: [e, …]
  (.let_ "b" (.bits64 (v# 1))
  (.let_ "T" (.ofBits64 (.iadd (.shl (v# 0) 44) (.table "" E (.trunc (.shl (.and (v# 0) (.word 255#64)) 1)))))
  (.let_ "e" (maIR nf (v# 0) (.mul64 (v# 2) (S.PIR (v# 2))) (v# 0))
  (.let_ "sat" (.ite (.lt64 (v# 6) (.f64 0)) (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
  (.tcons (.ite (.ult (v# 6) (.word w1080)) (v# 1) (v# 0)) (.tcons (v# 6) .tnil)))))))))))

theorem selIR_eval (nf : Bool) (E : List (BitVec 64)) (S : Poly) {Γ : List Ty}
    (y r s : Binary64) (ρ : Env Γ) : (selIR nf E S).evalP P0 (.cons s (.cons r (.cons y ρ))) =
      selRun nf E S y r s := by
  simp only [selIR, Exp.evalP, Env.get, S.evQ, S.evP, maIR_eval, decide_eq_true_eq]
  unfold selRun expV satV
  simp only [decide_eq_true_eq]
  rfl

/-! ### Its values -/

/-- The first entry of the table of `2^(j/256)` is `1`. -/
def TabOne (E : List (BitVec 64)) : Prop := (fsExp E).getD 0 0 = 0x3ff0000000000000#64

theorem one_val64 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem eq_of_val {x w : Binary64} (h : val x = val w) (h0 : val w ≠ 0) : x = w := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel w) h (fun h' => h0 (h.symm.trans h'))
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits w]
  change ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel x).bits.toNat = _
  rw [this]; rfl

private theorem sh_val : Fin64 (d64 wSH44) ∧ val (d64 wSH44) = 3 * 2 ^ 43 := by
  have := of_decodes (w := wSH44) (q := 3 * 2 ^ 43) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem round0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero

/-- **`2^0` is `1` exactly.** -/
theorem expV_zero (nf : Bool) {E : List (BitVec 64)} (h1 : TabOne E) {S : Poly} {κ ε : ℝ} (hS : S.OK κ ε)
    {t : Binary64} (ft : Fin64 t) (vt : val t = 0) : expV nf (fsExp E) S t = d64 0x3ff0000000000000 := by
  obtain ⟨fsh, vsh⟩ := sh_val
  have grid : OnGrid (3 * 2 ^ 43 : ℝ) := by rw [← vsh]; exact onGrid_val fsh
  have fv : Fin64 (t + d64 wSH44) := add_fin ft fsh (by rw [vt, vsh]; norm_num)
  have vv : val (t + d64 wSH44) = 3 * 2 ^ 43 := by
    rw [add_val fv, vt, vsh, zero_add, roundAt_of_onGrid grid]
  have ev : t + d64 wSH44 = d64 wSH44 :=
    eq_of_val (by rw [vv, vsh]) (by rw [vsh]; positivity)
  unfold expV
  simp only [ev]
  have eT : fsT (fsExp E) (d64 wSH44) = d64 0x3ff0000000000000 := by
    have b : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 wSH44)) = 0x42b8000000000000#64 := by
      unfold d64; rw [toNatBits_ofNatBits_lt _ (by decide)]; rfl
    unfold fsT
    simp only [b]
    rw [show ((((0x42b8000000000000#64 : BitVec 64) &&& 255#64) <<< 1).setWidth 32).toNat = 0 by decide,
      Nat.zero_mod, h1,
      show ((0x42b8000000000000#64 : BitVec 64) <<< 44) + 0x3ff0000000000000#64 = 0x3ff0000000000000#64 by decide]
    rfl
  rw [eT]
  have fd : Fin64 (d64 wSH44 - d64 wSH44) := sub_fin fsh fsh (by rw [sub_self, abs_zero]; positivity)
  have vd : val (d64 wSH44 - d64 wSH44) = 0 := by rw [sub_val fd, sub_self, round0]
  have frr : Fin64 (t - (d64 wSH44 - d64 wSH44)) := sub_fin ft fd (by rw [vt, vd, sub_self, abs_zero]; positivity)
  have vrr : val (t - (d64 wSH44 - d64 wSH44)) = 0 := by rw [sub_val frr, vt, vd, sub_self, round0]
  generalize t - (d64 wSH44 - d64 wSH44) = rr at *
  obtain ⟨fq, -, -⟩ := hS.p rr frr (by rw [vrr, abs_zero]; norm_num)
  have vq : val (rr * S.P rr) = 0 := by rw [mul_val fq, vrr, zero_mul, round0]
  generalize rr * S.P rr = q at *
  obtain ⟨f1, v1⟩ := one_val64
  have g1 : OnGrid (1 : ℝ) := by rw [← v1]; exact onGrid_val f1
  have r1 : Model.roundAt fmt 1 = 1 := roundAt_of_onGrid g1
  refine eq_of_val ?_ (by rw [v1]; norm_num)
  cases nf
  · have f : Fin64 (ExecFloat.Binary.fma (d64 0x3ff0000000000000) q (d64 0x3ff0000000000000)) :=
      fma_fin f1 fq f1 (by rw [v1, vq]; norm_num)
    change val (ExecFloat.Binary.fma (d64 0x3ff0000000000000) q (d64 0x3ff0000000000000)) =
      val (d64 0x3ff0000000000000)
    rw [fma_val f, v1, vq, mul_zero, zero_add, r1]
  · have fm : Fin64 (d64 0x3ff0000000000000 * q) := mul_fin f1 fq (by rw [v1, vq]; norm_num)
    have vm : val (d64 0x3ff0000000000000 * q) = 0 := by rw [mul_val fm, v1, vq, mul_zero, round0]
    have f : Fin64 (d64 0x3ff0000000000000 * q + d64 0x3ff0000000000000) :=
      add_fin fm f1 (by rw [vm, v1]; norm_num)
    change val (d64 0x3ff0000000000000 * q + d64 0x3ff0000000000000) = val (d64 0x3ff0000000000000)
    rw [add_val f, vm, v1, zero_add, r1]

/-! ### `x = ±1` -/

/-- At `|x| = 1` the reduction gives `r = s = 0` exactly. -/
theorem red_one (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true)
    {x : Binary64} (fx : Fin64 x) (hx : val x = 1) :
    (Fin64 (Dd.rOf nf T x) ∧ val (Dd.rOf nf T x) = 0) ∧ Fin64 (sOf T x) ∧ val (sOf T x) = 0 := by
  have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x := by
    rw [hx]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have I := Dd.ddIn_spec hT fx h
  have r := Dd.rOf_val nf hT fx h
  rcases I.cs with ⟨s0, l0, eL⟩ | ⟨-, -, -, -, -, b⟩
  · rw [hx, Real.logb_one] at eL
    have hr := I.hr
    obtain ⟨a, b⟩ := abs_le.1 hr
    have pos : 0 < 1 + val (ddIn T x).1 := by linarith only [a]
    have : val (ddIn T x).1 = 0 := by
      have e := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) pos
      rw [← eL, Real.rpow_zero] at e
      linarith only [e]
    exact ⟨⟨r.1, r.2.trans this⟩, sOf_zero hT h4 fx h s0 l0⟩
  · rw [hx, Real.logb_one, abs_zero] at b
    norm_num at b

/-- Then the logarithm is `0`. -/
theorem ltL_zero (nf : Bool) {S : Poly} {κ ε : ℝ} (hS : S.OK κ ε) {r s : Binary64} (fr : Fin64 r)
    (vr : val r = 0) (fs : Fin64 s) (vs : val s = 0) :
    Fin64 (ltL nf S r s) ∧ val (ltL nf S r s) = 0 := by
  obtain ⟨fQ, -, -⟩ := hS.q r fr (by rw [vr, abs_zero]; norm_num)
  have fr2 : Fin64 (r * r) := mul_fin fr fr (by rw [vr, mul_zero, abs_zero]; positivity)
  have vr2 : val (r * r) = 0 := by rw [mul_val fr2, vr, mul_zero, round0]
  have c1 : Fin64 (d64 Fs.wC1h) := (of_decodes (w := Fs.wC1h)
    (q := 3248660424278399 / 2251799813685248) (by decide +kernel)).1
  have z : ∀ a b c : Binary64, Fin64 a → Fin64 b → Fin64 c → val a * val b = 0 → val c = 0 →
      Fin64 (ma nf a b c) ∧ val (ma nf a b c) = 0 := by
    intro a b c fa fb fc hab hc
    cases nf
    · have f : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (by rw [hab, hc, add_zero, abs_zero]; positivity)
      exact ⟨f, (fma_val f).trans (by rw [hab, hc, add_zero, round0])⟩
    · have fm : Fin64 (a * b) := mul_fin fa fb (by rw [hab, abs_zero]; positivity)
      have vm : val (a * b) = 0 := by rw [mul_val fm, hab, round0]
      have f : Fin64 (a * b + c) := add_fin fm fc (by rw [vm, hc, add_zero, abs_zero]; positivity)
      exact ⟨f, (add_val f).trans (by rw [vm, hc, add_zero, round0])⟩
  obtain ⟨fp, vp⟩ := z r (d64 Fs.wC1h) s fr c1 fs (by rw [vr, zero_mul]) vs
  unfold ltL
  exact z _ _ _ fr2 fQ fp (by rw [vr2, zero_mul]) vp

/-! ### The promise -/

theorem one_close (p : ℤ) : Close64 (d64 0x3ff0000000000000) ((2 : ℝ) ^ (0 : ℝ)) p := by
  rw [Real.rpow_zero]
  refine .inl ⟨one_val64.1, ?_⟩
  rw [one_val64.2, sub_self, abs_zero]
  exact mul_nonneg (two_zpow_pos p).le ((two_zpow_pos _).le.trans (ulp64_ge_min _))

/-- **The kernel**, where the word of `|t|` is not between `lim` and `1080`: within `2^p` ulp of `2^X`, and
exactly `1` for `y = 0` and `|x| = 1`. `K` is the tier of `Mathri.Pow.F64.LiteRed` with the one bound `lim`,
whose kernel is this one where `|t| < lim`. -/
theorem sel_spec {K : Tier} {p : ℤ} {e d w κ ε : ℝ} {lim : BitVec 64} (hK : K.OK p e (53 / 100 / 2 ^ 53) d w)
    (hA : K.A = Lim.one lim) (hl : lim.toNat ≤ w1080.toNat) (hp : 0 ≤ p)
    (hS : K.S.OK κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 34) (he : 26 / 10 / 2 ^ 53 ≤ e) (hd : 0 ≤ d)
    (hw : w ≤ 1 / 2 ^ 34) {T E : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true)
    (hE : p0TabOK E = true) (hE' : ddExpOK E = true) (h1 : TabOne E)
    {y ax : Binary64} (fy : Fin64 y) (fx : Fin64 ax) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ax) {X : ℝ}
    (hX : |X - val y * Real.logb 2 (val ax)| ≤ w * |val y * Real.logb 2 (val ax)|)
    (hXs : |val y| < 1536 → X = val y * Real.logb 2 (val ax))
    (h : ¬ (lim.toNat ≤ (selRun K.nf (fsExp E) K.S y (Dd.rOf K.nf T ax) (sOf T ax)).2.1.toNat ∧
      (selRun K.nf (fsExp E) K.S y (Dd.rOf K.nf T ax) (sOf T ax)).2.1.toNat < w1080.toNat)) :
    Close64 (selRun K.nf (fsExp E) K.S y (Dd.rOf K.nf T ax) (sOf T ax)).1 ((2 : ℝ) ^ X) p ∧
      (val y = 0 ∨ val ax = 1 →
        (selRun K.nf (fsExp E) K.S y (Dd.rOf K.nf T ax) (sOf T ax)).1 = d64 0x3ff0000000000000) := by
  have pos : 0 < val ax := lt_of_lt_of_le (two_zpow_pos _) hx
  unfold selRun at h ⊢
  simp only at h ⊢
  set r := Dd.rOf K.nf T ax with er
  set s := sOf T ax with es
  set t := y * ltL K.nf K.S r s with et
  have test : (absW t).toNat < lim.toNat → (absW t).toNat < w1080.toNat := fun g => lt_of_lt_of_le g hl
  -- where `t = ±0`
  have zero : Fin64 (ltL K.nf K.S r s) → val y * val (ltL K.nf K.S r s) = 0 →
      (absW t).toNat < w1080.toNat ∧ expV K.nf (fsExp E) K.S t = d64 0x3ff0000000000000 := fun fl z => by
    have ft : Fin64 t := mul_fin fy fl (by rw [z, abs_zero]; positivity)
    have vt : val t = 0 := by rw [et, mul_val ft, z, round0]
    refine ⟨?_, expV_zero K.nf h1 hS ft vt⟩
    by_contra c
    obtain ⟨-, w2, w3⟩ := word_cmp ft (c := w1080.toNat) (by decide)
    rw [← absW_toNat, w1080_abs, vt, abs_zero] at w2 w3
    rcases eq_or_lt_of_le (not_lt.1 c) with g | g
    · exact absurd (w2 g.symm) (by norm_num)
    · exact absurd (w3 g) (by norm_num)
  by_cases hx1 : val ax = 1
  · obtain ⟨⟨fr, vr⟩, fs, vs⟩ := red_one K.nf hT h4 fx hx1
    obtain ⟨fl, vl⟩ := ltL_zero K.nf hS fr vr fs vs
    obtain ⟨a, b⟩ := zero fl (by rw [vl, mul_zero])
    have X0 : X = 0 := by
      rw [hx1, Real.logb_one, mul_zero, abs_zero, mul_zero, sub_zero] at hX
      exact abs_nonpos_iff.1 hX
    rw [ite_eq_left (decide_eq_true a), b, X0]
    exact ⟨one_close p, fun _ => rfl⟩
  have hL0 : Real.logb 2 (val ax) ≠ 0 := Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) pos hx1
  have H := inS_r K.nf hT h4 fx hx hL0
  rw [← er, ← es] at H
  obtain ⟨fl, el⟩ := ltL_spec K.nf hS hκ0 (hκ.trans (by norm_num)) (e := 26 / 10 / 2 ^ 53) (by norm_num) H
  have near : |val (ltL K.nf K.S r s) - Real.logb 2 (val ax)| ≤ |Real.logb 2 (val ax)| / 2 ^ 20 := by
    have tot := (H.tot K.nf).1
    have xe0 : xe K.nf ≤ 161 / 100 / 2 ^ 53 := by unfold xe; split_ifs <;> norm_num
    have l0 := abs_nonneg (Real.logb 2 (val ax))
    have a := tot.trans (mul_le_mul_of_nonneg_right (add_le_add_right xe0 _) l0)
    have b := mul_le_mul_of_nonneg_right hκ l0
    linarith only [el, a, b, l0]
  by_cases hy0 : val y = 0
  · obtain ⟨a, b⟩ := zero fl (by rw [hy0, zero_mul])
    have X0 : X = 0 := (hXs (by rw [hy0, abs_zero]; norm_num)).trans (by rw [hy0, zero_mul])
    rw [ite_eq_left (decide_eq_true a), b, X0]
    exact ⟨one_close p, fun _ => rfl⟩
  refine ⟨?_, fun g => absurd g (not_or.2 ⟨hy0, hx1⟩)⟩
  by_cases hlim : (absW t).toNat < lim.toNat
  · rw [ite_eq_left (decide_eq_true (test hlim))]
    -- `|y| ≤ 2^64`, or `t` would be large
    have y64 : |val y| ≤ 2 ^ 64 := by
      by_contra c
      have small := (big fy fl).1 (test hlim)
      have L53 := log_ne_one fx pos hx1
      have l53 : 9 / 10 / 2 ^ 53 ≤ |val (ltL K.nf K.S r s)| := by
        have a := abs_sub_abs_le_abs_sub (Real.logb 2 (val ax)) (val (ltL K.nf K.S r s))
        rw [abs_sub_comm] at a
        linarith only [a, near, L53]
      rw [abs_mul] at small
      have := mul_le_mul (not_le.1 c).le l53 (by positivity) (abs_nonneg (val y))
      linarith only [this, small]
    have hY : YErr d w (val y) (Real.logb 2 (val ax)) X :=
      ⟨hX.trans (le_add_of_nonneg_left hd), fun g => by rw [hXs g, sub_self, abs_zero]; exact hd⟩
    have c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat < (K.A.A y).toNat := by
      rw [hA]; exact hlim
    have run : ltRun K.nf (fsExp E) K.A K.S y r s = (expV K.nf (fsExp E) K.S t, 0#64, ()) := by
      unfold ltRun expV
      simp only
      rw [← et, ite_eq_left c]
    have := hK.2 hE hE' (H.mono he) fy y64 hY (by rw [run])
    rwa [run] at this
  · have out : ¬ (absW t).toNat < w1080.toNat := fun g => h ⟨not_lt.1 hlim, g⟩
    rw [ite_eq_right (by rw [decide_eq_true_iff]; exact out)]
    exact sat_close hp fy fl near hw hX out

end Mathri.Pow.F64.Sel
