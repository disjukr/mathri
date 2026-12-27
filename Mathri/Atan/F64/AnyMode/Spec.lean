/-
**The specification of the binary64 `atan` in every rounding mode**: `amHL_spec`, a double-double
within `2^-63` of `arctan x`; `amF` within an ulp of it, and `amCR` rounded in the mode or NaN.
-/
module

public import Mathri.Atan.Spec
public import Mathri.Atan.F64.AnyMode.Fn
public import Mathri.F64.ModeOut
public import Mathri.Promise.Alt64
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan.F64.AnyMode.SpecFar
import Mathri.Atan.F64.AnyMode.KernelErr
import Mathri.Atan.F64.SpecWord
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Class
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `2^-27`, below which `atan x` is `x` or its neighbour. -/
def wAmLo : BitVec 64 := 0x3e40000000000000#64

/-- `2^400`, the end of the domain. -/
def wAmHi : BitVec 64 := 0x58f0000000000000#64

theorem am_hi_cond {x : Binary64} (h : alt64Cond wAmHi x) : Fin64 x ∧ |val x| < 2 ^ 400 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAmHi.toNat = 1423 * 2 ^ 52 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have := abs_lt_of_word hf (T := 1423) (by norm_num) (by omega)
  rw [show ((1423 : ℕ) : ℤ) - 1023 = (400 : ℕ) by norm_num, zpow_natCast] at this
  exact ⟨hf, this⟩

theorem am_lo_cond {x : Binary64} (hx : Fin64 x) :
    (alt64Cond wAmLo x → |val x| < 1 / 2 ^ 27) ∧ (¬ alt64Cond wAmLo x → 1 / 2 ^ 27 ≤ |val x|) := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wAmLo.toNat = 996 * 2 ^ 52 from rfl]
  have hw := toNatBits_lt64 x
  have e : (2 : ℝ) ^ (((996 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 27 := by norm_num
  constructor
  · intro h
    have := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
    rwa [e] at this
  · intro h
    have := (word_cmp hx (c := 996 * 2 ^ 52) (by norm_num))
    have ew : wordAbs (996 * 2 ^ 52) = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
    rcases (not_lt.1 h).lt_or_eq with h' | h'
    · rw [← ew]; exact (this.2.2 h').le
    · rw [← ew]; exact (this.2.1 h'.symm).ge

private theorem am_zero : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
  have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- **`(h, l)` for `|x|`**, within `2^-63` of `arctan |x|`, for `2^-27 ≤ |x| < 2^400`. -/
private theorem am_pos (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| < 2 ^ 400) :
    Fin64 (amPos m x).1 ∧ Fin64 (amPos m x).2 ∧
      |val (amPos m x).1 + val (amPos m x).2 - arctan (|val x|)| ≤ arctan (|val x|) / 2 ^ 63 ∧
      |val (amPos m x).2| ≤ arctan |val x| / 2 ^ 16 := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h2 := abs_val_lt_of_word (x := x) (by omega)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 27 := by norm_num
    exact absurd (h2.trans h3) (not_lt.2 h0)
  obtain ⟨fa, ta, va, vx⟩ := sp64_abs hx hn
  rw [← vx] at va
  unfold amPos
  dsimp only
  generalize d64 (absW x).toNat = a at *
  rw [← va] at h0 h1 ⊢
  have ha : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hbit : 2 ^ 52 ≤ (bits64 a).toNat ∧ val a = wordAbs (bits64 a).toNat :=
    am_word fa (le_trans (by norm_num) h0)
  have w255 : wordAbs wX255 = 255 := by unfold wordAbs wX255; norm_num
  split_ifs with hb
  · have ha255 : val a < 255 := by
      rw [hbit.2, ← w255]; exact wordAbs_lt hbit.1 hb
    obtain ⟨z0, z1⟩ := am_zero
    obtain ⟨f1, f2, e, el⟩ := amK_spec m fa z0 (le_trans (by norm_num) h0) ha255
      (by rw [z1, abs_zero]; positivity)
    rw [z1, add_zero] at e el
    have A0 : 0 ≤ arctan (val a) := arctan_nonneg.2 ha.le
    exact ⟨f1, f2, e.trans (by linarith only [A0]), el⟩
  · have ha255 : 255 ≤ val a := by
      rw [hbit.2, ← w255]; exact sp64_le (by unfold wX255; norm_num) (not_lt.1 hb)
    obtain ⟨f1, f2, e, el⟩ := am_far m fa ha255 h1
    have A1 : 1 / 2 ≤ arctan (val a) := by
      have : arctan 1 ≤ arctan (val a) := arctan_strictMono.monotone (by linarith only [ha255])
      rw [arctan_one] at this
      linarith only [this, pi_gt_d2]
    exact ⟨f1, f2, e.trans (by linarith only [A1]), el.trans (by linarith only [A1])⟩

/-- A double-double times a sign. -/
private theorem am_sgn {x r : Binary64} (hr : Fin64 r) :
    Fin64 (a64Sgn r x) ∧
      val (a64Sgn r x) = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) * val r := by
  rw [sp64_sgn]
  split_ifs
  · exact ⟨hr, (one_mul _).symm⟩
  · exact ⟨neg_fin hr, by rw [val_neg hr, neg_one_mul]⟩

/-- **`(h, l)`**, within `2^-63` of `arctan x`, in every rounding mode. -/
theorem amHL_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| < 2 ^ 400) :
    Fin64 (amHL m x).1 ∧ Fin64 (amHL m x).2 ∧
      |val (amHL m x).1 + val (amHL m x).2 - arctan (val x)| ≤ |arctan (val x)| / 2 ^ 63 ∧
      |val (amHL m x).2| ≤ |arctan (val x)| / 2 ^ 16 := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h2 := abs_val_lt_of_word (x := x) (by omega)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 27 := by norm_num
    exact absurd (h2.trans h3) (not_lt.2 h0)
  obtain ⟨f1, f2, e, el⟩ := am_pos m hx h0 h1
  have vx := sp64_val_sign hx hn
  rw [← (sp64_abs hx hn).2.2.2] at vx
  obtain ⟨s1, v1⟩ := am_sgn (x := x) f1
  obtain ⟨s2, v2⟩ := am_sgn (x := x) f2
  refine ⟨s1, s2, ?_⟩
  unfold amHL
  dsimp only
  rw [v1, v2]
  have A0 : 0 ≤ arctan |val x| := arctan_nonneg.2 (abs_nonneg _)
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → val x = σ * |val x| →
      |σ * val (amPos m x).1 + σ * val (amPos m x).2 - arctan (val x)| ≤
          |arctan (val x)| / 2 ^ 63 ∧ |σ * val (amPos m x).2| ≤ |arctan (val x)| / 2 ^ 16 := by
    intro σ hσ hv
    have A : arctan (val x) = σ * arctan |val x| := by
      conv_lhs => rw [hv]
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul]
      · rw [neg_one_mul, neg_one_mul, arctan_neg]
    have σ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [A, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_mul, σ1, one_mul, one_mul, one_mul,
      abs_of_nonneg A0]
    exact ⟨e, el⟩
  refine key _ ?_ vx
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

/-- `|x - arctan x| ≤ |arctan x|/2^53` below `2^-27`. -/
private theorem am_tiny {z : ℝ} (hz : |z| < 1 / 2 ^ 27) :
    |z - arctan z| ≤ 2 ^ (-53 : ℤ) * |arctan z| := by
  have h := am_series (z := z) (hz.le.trans (by norm_num))
  have zz : |z * z| ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := am_mul hz.le hz.le
  have z3 : |z * (z * z)| ≤ |z| * (1 / 2 ^ 27 * (1 / 2 ^ 27)) := am_mul le_rfl zz
  have zP : |amPe (z * z)| ≤ 35 / 100 := by
    have z1 : |z * z| ≤ 1 := zz.trans (by norm_num)
    have a := abs_le.1 zz
    have b : |(z * z) * (z * z)| ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := (am_mul zz z1).trans (by norm_num)
    have c : |(z * z) * (z * z) * (z * z)| ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) :=
      (am_mul b z1).trans (by norm_num)
    have b' := abs_le.1 b
    have c' := abs_le.1 c
    have e : amPe (z * z) = -1 / 3 + (z * z) * (1 / 5) + (z * z) * (z * z) * (-1 / 7) +
        (z * z) * (z * z) * (z * z) * (1 / 9) := by unfold amPe; ring
    rw [e, abs_le]
    constructor <;> linarith only [a.1, a.2, b'.1, b'.2, c'.1, c'.2]
  have p : |z * (z * z) * amPe (z * z)| ≤ |z| * (1 / 2 ^ 27 * (1 / 2 ^ 27)) * (35 / 100) :=
    am_mul z3 zP
  have q : |z| * (z * z) ≤ |z| * (1 / 2 ^ 27 * (1 / 2 ^ 27)) :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) zz) (abs_nonneg _)
  have k : |z - arctan z| ≤ |z| / 2 ^ 55 := by
    have s := abs_sub_le z (z + z * (z * z) * amPe (z * z)) (arctan z)
    rw [show z - (z + z * (z * z) * amPe (z * z)) = -(z * (z * z) * amPe (z * z)) by ring,
      abs_neg, abs_sub_comm (z + _)] at s
    linarith only [s, h, p, q, abs_nonneg z]
  have l := abs_sub_abs_le_abs_sub z (arctan z)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  linarith only [k, l, abs_nonneg z]

/-- `|arctan x| ≥ 2^-29` from `2^-27`. -/
private theorem am_low {z : ℝ} (h : 1 / 2 ^ 27 ≤ |z|) : 1 / 2 ^ 28 ≤ |arctan z| := by
  have e : |arctan z| = arctan |z| := by
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (arctan_nonneg.2 h0)]
    · rw [abs_of_nonpos h0, arctan_neg, abs_of_nonpos]
      rw [← arctan_zero]; exact arctan_strictMono.monotone h0
  rw [e]
  refine le_trans ?_ (arctan_strictMono.monotone h)
  refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by positivity))
  norm_num

private theorem am_arctan_le2 (z : ℝ) : |arctan z| ≤ 2 := by
  have h1 := arctan_lt_pi_div_two z
  have h2 := neg_pi_div_two_lt_arctan z
  rw [abs_le]
  constructor <;> linarith only [h1, h2, pi_lt_d2]

/-- The sizes the two endings need. -/
private theorem am_end {x : Binary64} {h l : ℝ} (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (e : |h + l - arctan (val x)| ≤ |arctan (val x)| / 2 ^ 63)
    (el : |l| ≤ |arctan (val x)| / 2 ^ 16) :
    1 / 2 ^ 29 ≤ |h| ∧ |h| ≤ 3 ∧ |l| ≤ |h| / 4 := by
  have A0 := am_low h0
  have A1 := am_arctan_le2 (val x)
  have t1 := abs_sub_abs_le_abs_sub (arctan (val x)) (h + l)
  have t2 := abs_sub_abs_le_abs_sub (h + l) (arctan (val x))
  have t3 := abs_add_le h l
  have t4 := abs_sub_abs_le_abs_sub h (-l)
  rw [abs_sub_comm] at t1
  rw [abs_neg, sub_neg_eq_add] at t4
  have t5 := abs_sub_abs_le_abs_sub (h + l) l
  rw [add_sub_cancel_right] at t5
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [A0, A1, t1, t2, t3, t4, t5, e, el]

/-- **`atan` in a directed mode**, within an ulp, up to `2^400`. -/
theorem amF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hc : alt64Cond wAmHi x) :
    Fin64 (amF m x) ∧ |val (amF m x) - arctan (val x)| ≤ ulp (arctan (val x)) ∧
      (val x = 0 → amF m x = x) := by
  obtain ⟨hx, hhi⟩ := am_hi_cond hc
  by_cases h : alt64Cond wAmLo x
  · have e : amF m x = x := by unfold alt64Cond at h; exact ite_eq_left h
    rw [e]
    exact ⟨hx, (am_tiny ((am_lo_cond hx).1 h)).trans (ulp_ge _), fun _ => rfl⟩
  · have hlo := (am_lo_cond hx).2 h
    have e : amF m x = fixDD m (amHL m x).1 (amHL m x).2 := by
      unfold alt64Cond at h; exact ite_eq_right h
    rw [e]
    obtain ⟨f1, f2, er, el⟩ := amHL_spec m hx hlo hhi
    obtain ⟨b1, b2, b3⟩ := am_end hlo er el
    have A0 := am_low hlo
    have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 29 := by norm_num
    have big : (3 : ℝ) ≤ 2 ^ (1000 : ℤ) := by norm_num
    have r := fixDD_faithful hm f1 f2 (small.trans b1) (b2.trans big) b3 (v := arctan (val x))
      (small.trans (le_trans (by norm_num) A0))
      (er.trans (by linarith only [abs_nonneg (arctan (val x))]))
    refine ⟨r.1, r.2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

/-- **`atan` rounded in any mode**, or NaN, from `2^-27` to `2^400`. -/
theorem amCR_spec (m : Mode) {x : Binary64} (hl : ¬ alt64Cond wAmLo x) (hc : alt64Cond wAmHi x) :
    amCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (arctan (val x)) (amCR m x) := by
  obtain ⟨hx, hhi⟩ := am_hi_cond hc
  have hlo := (am_lo_cond hx).2 hl
  obtain ⟨f1, f2, er, el⟩ := amHL_spec m hx hlo hhi
  have A0 := am_low hlo
  have A1 := am_arctan_le2 (val x)
  obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wAmE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAmE : Binary64) = 1 / 2 ^ 62 := by
    have := of_decodes (w := wAmE) (q := 1 / 2 ^ 62) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  unfold amCR
  dsimp only
  refine zivDD_spec m f1 f2 fE vE (by norm_num) (B := 1 / 2 ^ 63) (by norm_num) (by norm_num)
    (by rw [one_div_mul_eq_div]; exact er)
    (el.trans (by linarith only [abs_nonneg (arctan (val x))]))
    (le_trans (by norm_num) A0) (A1.trans (by norm_num))

/-- A program of `atan` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `amFn` below
`2^400` (`Mathri.AltMode64`). -/
theorem atan_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AtanSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) : AtanSpec64 (f.runAlt64 (amFn name) wAmHi m) p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have key : ∀ x, f.runAlt64 (amFn name) wAmHi m x = f.run x ∨
      (alt64Cond wAmHi x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 (amFn name) wAmHi m x = amF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, amFn_runM ..⟩
    · exact .inl rfl
  have out : ∀ x : Binary64, ¬ alt64Cond wAmHi x → f.runAlt64 (amFn name) wAmHi m x = f.run x :=
    fun x hn => (key x).resolve_right fun h => hn h.1
  refine ⟨fun x hx => ?_, ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨g1, g2, -⟩ := amF_spec hd hc
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rw [out x fun h => nan_not_fin hx (am_hi_cond h).1]
    exact h2 x hx
  · rw [out _ (by unfold alt64Cond; decide +kernel)]; exact h3
  · rw [out _ (by unfold alt64Cond; decide +kernel)]; exact h4
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h5 x hx h0
    · exact (amF_spec hd hc).2.2 h0

end Mathri.Atan
