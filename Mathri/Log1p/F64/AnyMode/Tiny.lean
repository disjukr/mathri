/-
The tiny arm of `Mathri.Log1p.lpF`, `|x| < 2^-56`, is faithful (`lp_tiny`): `x` itself for `log1p`,
and for `log2p1` and `log10p1` the integer arm or the scaled double-double.
-/
module

public import Mathri.Log1p.F64.AnyMode.Spec
import Mathri.F64.ModeDD
import Mathri.F64.ModeOut
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p.AnyMode

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `log(1 + x)` is `x` up to `2^-55` relative. -/
private theorem log1p_tiny {x : ℝ} (h : |x| ≤ 1 / 2 ^ 56) :
    |Real.log (1 + x) - x| ≤ |x| / 2 ^ 55 ∧ |x| * (99 / 100) ≤ |Real.log (1 + x)| := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -x) (by
    rw [abs_neg]; exact lt_of_le_of_lt h (by norm_num)) 1
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, pow_one,
    div_one, sub_neg_eq_add, abs_neg, Nat.reduceAdd, sq_abs] at h1
  rw [show -x + Real.log (1 + x) = Real.log (1 + x) - x by ring] at h1
  have hx := abs_nonneg x
  have h2 : |Real.log (1 + x) - x| ≤ |x| / 2 ^ 55 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith only [h]), ← sq_abs, pow_two]
    have a := mul_le_mul_of_nonneg_left h hx
    have b := mul_le_mul_of_nonneg_left (show |x| ≤ 1 / 2 by linarith only [h]) hx
    linarith only [a, b]
  refine ⟨h2, ?_⟩
  have := abs_sub_abs_le_abs_sub x (Real.log (1 + x))
  rw [abs_sub_comm] at this
  linarith only [this, h2, hx]

/-- Words below `3·2^52` with a sign. -/
private theorem val_small {s : Bool} {w : ℕ} (hw : w ≤ 2 ^ 53) :
    Fin64 (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 63 else 0) + w) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 63 else 0) + w) : Binary64) =
        (if s then -1 else 1) * (w : ℝ) * 2 ^ (-1074 : ℤ) := by
  have := val_ofNatBits_grid s 0 w hw (by norm_num) (.inl rfl)
  simpa using this

/-- The integer of a small word: `|x| = n·2^-1074`. -/
private theorem lp_n {x : Binary64} {ax : ℕ}
    (hax : ax = ExecFloat.Binary.toNatBits x % 2 ^ 63) (h : ax < 3 * 2 ^ 52) :
    ∃ n : ℕ, n = (if ax < 2 ^ 53 then ax else (ax - 2 ^ 52) * 2) ∧ n < 2 ^ 54 ∧
      val x = (if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then -1 else 1) * (n : ℝ) *
        2 ^ (-1074 : ℤ) := by
  refine ⟨_, rfl, by split <;> omega, ?_⟩
  have h64 := toNatBits_lt64 x
  have ex : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) : Binary64) = x :=
    ExecFloat.Binary.ofNatBits_toNatBits x
  set w := ExecFloat.Binary.toNatBits x with hw
  set s : Bool := decide (2 ^ 63 ≤ w) with hs
  have ew : w = (if s then 2 ^ 63 else 0) + ax := by
    rw [hs]; simp only [decide_eq_true_eq]; split <;> omega
  have es : (if 2 ^ 63 ≤ w then (-1 : ℝ) else 1) = (if s then -1 else 1) := by
    rw [hs]; simp only [decide_eq_true_eq]
  rw [es]
  conv_lhs => rw [← ex]
  by_cases h53 : ax < 2 ^ 53
  · rw [ite_eq_left h53, ew]
    exact (val_small (s := s) (w := ax) (le_of_lt h53)).2
  · rw [ite_eq_right h53]
    have e2 : (if s then 2 ^ 63 else 0) + 1 * 2 ^ 52 + (ax - 2 ^ 52) = w := by
      rw [one_mul, Nat.add_assoc, show 2 ^ 52 + (ax - 2 ^ 52) = ax by omega, ← ew]
    have := (val_ofNatBits_grid s 1 (ax - 2 ^ 52) (by omega) (by norm_num)
      (.inr (by omega))).2
    rw [e2] at this
    rw [this, show ((1 : ℕ) : ℤ) - 1074 = -1074 + 1 by norm_num, zpow_add_one₀ (by norm_num),
      Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- `lpInt` on the words. -/
private theorem lpInt_toNat {C ax : BitVec 64} (h : ax.toNat < 3 * 2 ^ 52) :
    (lpInt C ax).toNat =
      ((if ax.toNat < 2 ^ 53 then ax.toNat else (ax.toNat - 2 ^ 52) * 2) * 4 * C.toNat / 2 ^ 64 +
        1) / 2 := by
  have hC := C.isLt
  set n := if ax.toNat < 2 ^ 53 then ax.toNat else (ax.toNat - 2 ^ 52) * 2 with hn
  have n54 : n < 2 ^ 54 := by rw [hn]; split <;> omega
  have e : (if ax.toNat < (0x0020000000000000#64).toNat then ax
      else (ax - 0x0010000000000000#64) <<< 1).toNat = n := by
    rw [show (0x0020000000000000#64).toNat = 2 ^ 53 from rfl, hn]
    split
    · rfl
    · rename_i h53
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub,
        show (0x0010000000000000#64).toNat = 2 ^ 52 from rfl, Nat.shiftLeft_eq]
      omega
  have q : n * 4 * C.toNat / 2 ^ 64 < 2 ^ 63 := by
    refine Nat.div_lt_of_lt_mul ?_
    have := Nat.mul_lt_mul_of_lt_of_le (show n * 4 < 2 ^ 56 by omega) hC.le (by norm_num)
    exact lt_of_lt_of_le this (by norm_num)
  unfold lpInt
  simp only
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, e,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl]
  rw [Nat.mod_eq_of_lt (show n * 2 ^ 2 < 2 ^ 64 by omega), show (2 : ℕ) ^ 2 = 4 from rfl,
    Nat.mod_eq_of_lt (show n * 4 * C.toNat / 2 ^ 64 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega), pow_one]

/-- The integer arm: the nearest integer to `n / L`, up to `0.51`. -/
private theorem lp_round {n C : ℕ} {L : ℝ} (hn : n < 2 ^ 54) (hL : 69 / 100 ≤ L)
    (hC : |(C : ℝ) * L - 2 ^ 63| ≤ 2) :
    |(((n * 4 * C / 2 ^ 64 + 1) / 2 : ℕ) : ℝ) - n / L| ≤ 51 / 100 := by
  have hL0 : 0 < L := by linarith only [hL]
  set q := n * 4 * C / 2 ^ 64 with hq
  have q1 : (q : ℝ) * 2 ^ 64 ≤ n * 4 * C := by exact_mod_cast Nat.div_mul_le_self _ _
  have q2 : (n : ℝ) * 4 * C < (q + 1) * 2 ^ 64 := by
    have : n * 4 * C < (q + 1) * 2 ^ 64 := by
      have h1 := Nat.lt_div_mul_add (a := n * 4 * C) (show 0 < 2 ^ 64 by positivity)
      rw [← hq] at h1
      exact h1.trans_eq (by ring)
    exact_mod_cast this
  have hk : (q : ℝ) ≤ 2 * ((q + 1) / 2 : ℕ) ∧ 2 * (((q + 1) / 2 : ℕ) : ℝ) ≤ q + 1 := by
    constructor
    · exact_mod_cast (show q ≤ 2 * ((q + 1) / 2) by omega)
    · exact_mod_cast (show 2 * ((q + 1) / 2) ≤ q + 1 by omega)
  have hn' : (n : ℝ) ≤ 2 ^ 54 := by exact_mod_cast hn.le
  have hnC : |(n : ℝ) * C / 2 ^ 62 - 2 * (n / L)| ≤ 1 / 50 := by
    have e : (n : ℝ) * C / 2 ^ 62 - 2 * (n / L) = n * ((C : ℝ) * L - 2 ^ 63) / (2 ^ 62 * L) := by
      field_simp
    rw [e, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_pos (show (0 : ℝ) < 2 ^ 62 * L by positivity), div_le_iff₀ (by positivity)]
    have := mul_le_mul hn' hC (abs_nonneg _) (by positivity)
    have h62 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 2 ^ 62 by positivity)
    have c : (2 : ℝ) ^ 54 * 2 ≤ 1 / 50 * (2 ^ 62 * (69 / 100)) := by norm_num
    exact this.trans (c.trans (mul_le_mul_of_nonneg_left h62 (by norm_num)))
  have e4 : (n : ℝ) * C / 2 ^ 62 = n * 4 * C / 2 ^ 64 := by ring
  have r1 : (q : ℝ) ≤ n * C / 2 ^ 62 := by
    rw [e4, le_div_iff₀ (by positivity)]; exact q1
  have r2 : (n : ℝ) * C / 2 ^ 62 < q + 1 := by
    rw [e4, div_lt_iff₀ (by positivity)]; exact q2
  have := abs_le.1 hnC
  rw [abs_le]
  constructor <;> linarith only [this.1, this.2, r1, r2, hk.1, hk.2]

private theorem ulp_small {v : ℝ} (hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v|) : ulp v ≤ |v| / 2 ^ 52 := by
  have v0 : 0 < |v| := lt_of_lt_of_le (two_zpow_pos _) hv
  obtain ⟨E, h1, h2⟩ := exists_mem_Ico_zpow v0 (one_lt_two (α := ℝ))
  have hE : -1000 < E + 1 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (hv.trans_lt h2)
  have := ulp_le_of_lt (abs_pos.1 v0) (by omega) h2
  refine this.trans ?_
  rw [show E + 1 - 53 = E + -52 by ring, zpow_add₀ (by norm_num),
    show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num, mul_one_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- The scaled double-double: faithful. -/
private theorem lp_scaled (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {A : LPArgs}
    {L : ℝ} (hA : LFAll A.P L) {x : Binary64} (hx : Fin64 x) (h1 : |val x| ≤ 1 / 2 ^ 56)
    (h0 : 2 ^ (-1022 : ℤ) * (4 / 3) * L ≤ |val x|) :
    Fin64 (lpScaled A m x) ∧
      |val (lpScaled A m x) - Real.log (1 + val x) / L| ≤ ulp (Real.log (1 + val x) / L) := by
  obtain ⟨c0h, c0l, fch, vch, fcl, vcl, hL1, hL2, hc0, hc1, hcl, hcc⟩ := lp_consts hA
  have hL0 : 0 < L := by linarith only [hL1]
  have ax := abs_nonneg (val x)
  have hη : (0 : ℝ) < 2 ^ (-1022 : ℤ) := two_zpow_pos _
  have hxn : 2 ^ (-1022 : ℤ) * (9 / 10) ≤ |val x| := by
    refine le_trans ?_ h0
    have := mul_le_mul_of_nonneg_left hL1 hη.le
    linarith only [this, hη]
  obtain ⟨fup, vup⟩ := of_decodes (w := wLpUp) (q := 2 ^ 200) (by decide +kernel)
  obtain ⟨fdn, vdn⟩ := of_decodes (w := wLpDown) (q := 1 / 2 ^ 200) (by decide +kernel)
  push_cast at vup vdn
  have e200 : (2 : ℝ) ^ (200 : ℤ) = 2 ^ 200 := zpow_natCast _ _
  set X := val x * 2 ^ 200 with hX
  have aX : |X| = |val x| * 2 ^ 200 := by
    rw [hX, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
  have Xhi : |X| ≤ 2 ^ 144 := by
    rw [aX, show (2 : ℝ) ^ 144 = 1 / 2 ^ 56 * 2 ^ 200 by norm_num]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have Xlo : (2 : ℝ) ^ (-823 : ℤ) ≤ |X| := by
    rw [aX, show (-823 : ℤ) = -1022 + 199 by norm_num, zpow_add₀ (by norm_num),
      show (2 : ℝ) ^ (199 : ℤ) = 2 ^ 199 from zpow_natCast _ _]
    have := mul_le_mul_of_nonneg_right hxn (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
    refine le_trans ?_ this
    rw [show (2 : ℝ) ^ 200 = 2 ^ 199 * 2 by rw [pow_succ]]
    have := mul_nonneg hη.le (show (0 : ℝ) ≤ 2 ^ 199 by positivity)
    linarith only [this]
  have big144 : ∀ {y : ℝ}, |y| ≤ 2 ^ 145 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => by
    refine h.trans ?_
    rw [show (2 : ℝ) ^ 145 = 2 ^ (145 : ℤ) from (zpow_natCast _ _).symm]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have gX : OnGrid X := by
    obtain ⟨n, e, h, hn, he⟩ := onGrid_val hx
    exact ⟨n, e + 200, by rw [hX, h, zpow_add₀ (by norm_num), e200]; ring, hn, by omega⟩
  have h200 : val x * val (d64 wLpUp) = X := by rw [vup]
  obtain ⟨fxs, vxs⟩ := mulM_exact m hx fup (by
    rw [h200]; exact big144 (Xhi.trans (by norm_num))) (by rw [h200]; exact gX)
  rw [h200] at vxs
  set xs := ExecFloat.Binary.mul x (d64 wLpUp) m with hxs
  have hcv : |val (d64 A.P.c0h)| ≤ 3 / 2 := by
    rw [vch, abs_of_nonneg (by linarith only [hc0])]; exact hc1
  have b1 : |val xs * val (d64 A.P.c0h)| ≤ |X| * (3 / 2) := by
    rw [abs_mul, vxs]; exact mul_le_mul_of_nonneg_left hcv (abs_nonneg _)
  have b145 : |X| * (3 / 2) ≤ 2 ^ 145 := by
    rw [pow_succ]; linarith only [Xhi, abs_nonneg X]
  obtain ⟨fh, vh⟩ := mulM_spec m fxs fch (big144 (b1.trans b145))
  set h := ExecFloat.Binary.mul xs (d64 A.P.c0h) m with hh
  have gerr : OnGrid (val h - val xs * val (d64 A.P.c0h)) := by
    rw [vh]
    refine mul_err_onGridM m (onGrid_val fxs) (onGrid_val fch) (Ea := -823) (Eb := -2)
      (by rw [vxs]; exact Xlo) ?_ (by norm_num)
    rw [vch, abs_of_nonneg (by linarith only [hc0]), show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
    linarith only [hc0]
  have Xlo' : (2 : ℝ) ^ (-823 : ℤ) * (4 / 10) ≤ |val xs * val (d64 A.P.c0h)| := by
    rw [abs_mul, vxs, vch, abs_of_nonneg (show (0 : ℝ) ≤ c0h by linarith only [hc0])]
    exact mul_le_mul Xlo hc0 (by norm_num) (abs_nonneg _)
  have h1000 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val xs * val (d64 A.P.c0h)| := by
    refine le_trans ?_ Xlo'
    rw [show (-823 : ℤ) = -1022 + 199 by norm_num, zpow_add₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ 2 ^ (199 : ℤ) * (4 / 10) by norm_num) hη.le
    linarith only [this]
  have rh : |val h - val xs * val (d64 A.P.c0h)| ≤ |val xs * val (d64 A.P.c0h)| / 2 ^ 52 := by
    have := roundAtM_relErr m h1000
    rw [← vh, show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at this
    linarith only [this]
  have rh' : |val h - X * c0h| ≤ |X| * (3 / 2) / 2 ^ 52 := by
    have := rh
    rw [vxs, vch] at this b1
    linarith only [this, b1]
  have hhlo : |X| * (399 / 1000) ≤ |val h| := by
    have a := abs_sub_abs_le_abs_sub (X * c0h) (val h)
    rw [abs_sub_comm (X * c0h), abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ c0h by
      linarith only [hc0])] at a
    have := mul_le_mul_of_nonneg_left hc0 (abs_nonneg X)
    linarith only [a, rh', this, abs_nonneg X]
  have hhhi : |val h| ≤ |X| * 2 := by
    have a := abs_sub_abs_le_abs_sub (val h) (X * c0h)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ c0h by linarith only [hc0])] at a
    have := mul_le_mul_of_nonneg_left hc1 (abs_nonneg X)
    linarith only [a, rh', this, abs_nonneg X]
  have big2 : |X| * 2 ≤ 2 ^ 145 := by rw [pow_succ]; linarith only [Xhi]
  have nh : val (-h) = -val h := val_neg fh
  have fnh : Fin64 (-h) := neg_fin fh
  have eterr : val xs * val (d64 A.P.c0h) + val (-h) =
      -(val h - val xs * val (d64 A.P.c0h)) := by rw [nh]; ring
  obtain ⟨ft, vt⟩ := fmaM_val m fxs fch fnh (by
    rw [eterr, abs_neg]
    refine big144 (rh.trans ?_)
    rw [div_le_iff₀ (by positivity)]
    refine le_trans b1 (le_trans b145 (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num)))))
  rw [eterr, roundAtM_of_onGrid m (onGrid_neg gerr)] at vt
  set tl := ExecFloat.Binary.fma xs (d64 A.P.c0h) (-h) m with htl
  have vt' : val tl = X * c0h - val h := by rw [vt, vxs, vch]; ring
  have btl : |val tl| ≤ |X| * (3 / 2) / 2 ^ 52 := by
    rw [vt', abs_sub_comm]; exact rh'
  have hclb : |X * (c0l : ℝ)| ≤ |X| / 2 ^ 53 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hcl (abs_nonneg X)
    linarith only [this]
  have bs : |val xs * val (d64 A.P.c0l) + val tl| ≤ |X| / 2 ^ 50 := by
    rw [vxs, vcl]
    have := abs_add_le (X * c0l) (val tl)
    linarith only [this, hclb, btl, abs_nonneg X]
  have hX145 : |X| / 2 ^ 50 ≤ 2 ^ 145 := by
    rw [div_le_iff₀ (by positivity)]
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 ^ 145 by positivity)
      (one_le_pow₀ (M₀ := ℝ) (n := 50) (by norm_num : (1 : ℝ) ≤ 2))
    linarith only [this, Xhi, pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show 144 ≤ 145 by norm_num)]
  obtain ⟨fl, vl⟩ := fmaM_val m fxs fcl ft (big144 (bs.trans hX145))
  set l := ExecFloat.Binary.fma xs (d64 A.P.c0l) tl m with hl
  have rl : |val l - (X * c0l + val tl)| ≤ |X| / 2 ^ 101 + 1 / 2 ^ 1000 := by
    have r := roundAtM_err m (val xs * val (d64 A.P.c0l) + val tl)
    have hη' : 2 * η ≤ 1 / 2 ^ 1000 := by
      rw [η, show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by
          rw [zpow_neg, one_div]; congr 1,
        show (2 : ℝ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
          rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have e : val xs * val (d64 A.P.c0l) + val tl = X * c0l + val tl := by rw [vxs, vcl]
    have e52 : (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 := by rw [Mathri.F64.u]; norm_num
    rw [← vl, e, e52] at r
    rw [e] at bs
    refine r.trans (add_le_add ?_ hη')
    refine (mul_le_mul_of_nonneg_left bs (by positivity)).trans ?_
    rw [show (1 : ℝ) / 2 ^ 52 * (|X| / 2 ^ 50) = |X| / 2 ^ 102 by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg X) (by positivity)
      (pow_le_pow_right₀ one_le_two (by norm_num))
  have hXs : (1 : ℝ) / 2 ^ 900 ≤ |X| := by
    refine le_trans ?_ Xlo
    rw [show (1 : ℝ) / 2 ^ 900 = 2 ^ (-900 : ℤ) by rw [zpow_neg, one_div]; congr 1]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have blh : |val l| ≤ |val h| / 4 := by
    have a := abs_sub_abs_le_abs_sub (val l) (X * c0l + val tl)
    have b := abs_add_le (X * c0l) (val tl)
    have c : (1 : ℝ) / 2 ^ 1000 ≤ |X| / 2 ^ 100 := by
      have := div_le_div_of_nonneg_right hXs (show (0 : ℝ) ≤ 2 ^ 100 by positivity)
      rwa [div_div, ← pow_add] at this
    linarith only [a, b, c, rl, hclb, btl, hhlo, abs_nonneg X]
  -- the true value
  set y := Real.log (1 + val x) / L with hy
  set Y := y * 2 ^ 200 with hYd
  obtain ⟨t1, t2⟩ := log1p_tiny h1
  have eY : |Y - X / L| ≤ |X| / 2 ^ 55 / L := by
    have e : Y - X / L = (Real.log (1 + val x) - val x) * 2 ^ 200 / L := by
      rw [hYd, hy, hX]; ring
    rw [e, aX, abs_div, abs_mul, abs_of_pos hL0,
      abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have := mul_le_mul_of_nonneg_right t1 (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
    linarith only [this]
  have aY : |X| * (99 / 100) / L ≤ |Y| := by
    have e : |Y| = |Real.log (1 + val x)| * 2 ^ 200 / L := by
      rw [hYd, hy, abs_mul, abs_div, abs_of_pos hL0,
        abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
      ring
    rw [e, aX]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have := mul_le_mul_of_nonneg_right t2 (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
    linarith only [this]
  have aY' : |X| * (4 / 10) ≤ |Y| := by
    refine le_trans ?_ aY
    rw [le_div_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg X)
    linarith only [this, abs_nonneg X]
  have hV : |val h + val l - Y| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Y| := by
    have e : val h + val l - Y = (val l - (X * c0l + val tl)) + X * (((c0h : ℝ) + c0l) - 1 / L) -
        (Y - X / L) := by rw [vt']; ring
    have d3 : |X * (((c0h : ℝ) + c0l) - 1 / L)| ≤ |X| / 2 ^ 98 := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hcc (abs_nonneg X)
      linarith only [this]
    have d4 : |X| / 2 ^ 55 / L ≤ |Y| * (100 / 99) / 2 ^ 55 := by
      have : |X| / L ≤ |Y| * (100 / 99) := by
        have e : |X| * (99 / 100) / L = |X| / L * (99 / 100) := by ring
        rw [e] at aY
        linarith only [aY]
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right this (by positivity)
    have c : (1 : ℝ) / 2 ^ 1000 ≤ |X| / 2 ^ 100 := by
      have := div_le_div_of_nonneg_right hXs (show (0 : ℝ) ≤ 2 ^ 100 by positivity)
      rwa [div_div, ← pow_add] at this
    rw [e]
    refine (abs_sub _ _).trans ?_
    have a1 := abs_add_le (val l - (X * c0l + val tl)) (X * (((c0h : ℝ) + c0l) - 1 / L))
    linarith only [a1, rl, d3, eY, d4, c, aY', abs_nonneg X, abs_nonneg Y]
  have hY822 : (2 : ℝ) ^ (-825 : ℤ) ≤ |Y| := by
    refine le_trans ?_ aY'
    rw [show (-825 : ℤ) = -823 + -2 by norm_num, zpow_add₀ (by norm_num),
      show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
    exact mul_le_mul Xlo (by norm_num) (by norm_num) (abs_nonneg _)
  have h1000' : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-825 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hhm : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h| := by
    refine le_trans (h1000'.trans ?_) hhlo
    rw [show (-825 : ℤ) = -823 + -2 by norm_num, zpow_add₀ (by norm_num),
      show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
    exact mul_le_mul Xlo (by norm_num) (by norm_num) (abs_nonneg _)
  obtain ⟨fr, er⟩ := fixDD_faithful hm fh fl hhm (by
    refine hhhi.trans (big2.trans ?_)
    rw [show (2 : ℝ) ^ 145 = 2 ^ (145 : ℤ) from (zpow_natCast _ _).symm]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) blh (h1000'.trans hY822) hV
  set r := fixDD m h l with hr
  -- scale back
  have hy13 : (2 : ℝ) ^ (-1022 : ℤ) * (13 / 10) ≤ |y| := by
    rw [hy, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    refine le_trans ?_ t2
    have := mul_le_mul_of_nonneg_right h0 (show (0 : ℝ) ≤ 99 / 100 by norm_num)
    refine le_trans ?_ this
    rw [show ∀ e : ℝ, e * (13 / 10) * L = e * L * (13 / 10) from fun e => by ring,
      show ∀ e : ℝ, e * (4 / 3) * L * (99 / 100) = e * L * (132 / 100) from fun e => by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg hη.le hL0.le)
  have hy1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |y| :=
    le_trans (le_mul_of_one_le_right hη.le (by norm_num)) hy13
  have u : ulp Y ≤ |Y| / 2 ^ 52 := ulp_small (h1000'.trans hY822)
  have hrlo : (2 : ℝ) ^ (-822 : ℤ) ≤ |val r| := by
    have a := abs_sub_abs_le_abs_sub Y (val r)
    rw [abs_sub_comm] at a
    have b : |Y| * (99 / 100) ≤ |val r| := by linarith only [a, er, u, abs_nonneg Y]
    refine le_trans ?_ b
    have e : |Y| = |y| * 2 ^ 200 := by
      rw [hYd, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
    have c : (2 : ℝ) ^ (-822 : ℤ) = 2 ^ (-1022 : ℤ) * 2 ^ 200 := by
      rw [← e200, ← zpow_add₀ (by norm_num)]; congr 1
    rw [c, e]
    have := mul_le_mul_of_nonneg_right hy13 (show (0 : ℝ) ≤ 2 ^ 200 * (99 / 100) by positivity)
    refine le_trans ?_ (this.trans_eq (by ring))
    rw [show ∀ a b : ℝ, a * (13 / 10) * (b * (99 / 100)) = a * b * (1287 / 1000) from
      fun a b => by ring]
    exact le_mul_of_one_le_right (mul_nonneg hη.le (by positivity)) (by norm_num)
  have gr : OnGrid (val r * (1 / 2 ^ 200)) := by
    obtain ⟨n, e, h', hn, he⟩ := onGrid_val fr
    have he' : -874 ≤ e := by
      by_contra hc
      have : |val r| < 2 ^ (e + 53) := by
        rw [h', abs_mul, abs_of_pos (two_zpow_pos _), zpow_add₀ (by norm_num), mul_comm]
        refine mul_lt_mul_of_pos_left ?_ (two_zpow_pos _)
        rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 from zpow_natCast _ _]
        exact_mod_cast hn
      have le : (2 : ℝ) ^ (e + 53) ≤ 2 ^ (-822 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact absurd (lt_of_lt_of_le this (le.trans hrlo)) (lt_irrefl _)
    refine ⟨n, e - 200, ?_, hn, by omega⟩
    rw [h', sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, e200]
    ring
  have er' : val r * val (d64 wLpDown) = val r * (1 / 2 ^ 200) := by rw [vdn]
  have hrb : |val r * (1 / 2 ^ 200)| ≤ 2 ^ (1023 : ℤ) := by
    refine big144 ?_
    have a := abs_sub_abs_le_abs_sub (val r) Y
    have Yhi : |Y| ≤ |X| * 2 := by
      have b := abs_sub_abs_le_abs_sub Y (X / L)
      have c : |X / L| ≤ |X| * (3 / 2) := by
        rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
        have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg X)
        linarith only [this, abs_nonneg X]
      have d : |X| / 2 ^ 55 / L ≤ |X| / 4 := by
        rw [div_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left
          (show (4 : ℝ) ≤ 2 ^ 55 * L by linarith only [hL1]) (abs_nonneg X)
        linarith only [this]
      linarith only [b, c, d, eY, abs_nonneg X]
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 200 by positivity)]
    have : |val r| ≤ 2 ^ 145 * 4 := by linarith only [a, er, u, Yhi, big2, abs_nonneg Y]
    refine le_trans (mul_le_mul_of_nonneg_right this (by positivity)) ?_
    refine le_trans (show (2 : ℝ) ^ 145 * 4 * (1 / 2 ^ 200) ≤ 1 by norm_num)
      (one_le_pow₀ (by norm_num))
  obtain ⟨ff, vf⟩ := mulM_exact m fr fdn (by rw [er']; exact hrb) (by rw [er']; exact gr)
  rw [er'] at vf
  have ee : lpScaled A m x = ExecFloat.Binary.mul r (d64 wLpDown) m := rfl
  rw [ee]
  refine ⟨ff, ?_⟩
  have e200n : (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 := by rw [zpow_neg, one_div]; congr 1
  have yY : y = Y * 2 ^ (-200 : ℤ) := by rw [hYd, e200n]; field_simp
  have hu : ulp y = ulp Y * (1 / 2 ^ 200) := by
    rw [yY, ulp_mul_two_zpow (-200) (le_trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1000))
      (h1000'.trans hY822)) (by rw [← yY]; exact hy1022), e200n]
  have ey : y = Y * (1 / 2 ^ 200) := by rw [yY, e200n]
  rw [vf, hu, ey, ← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 200 by positivity)]
  exact mul_le_mul_of_nonneg_right er (by positivity)

/-- **The tiny arm is faithful.** -/
theorem lp_tiny (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {A : LPArgs} {L : ℝ}
    (hA : LPOK A L) {x : Binary64} (hx : Fin64 x) (h1 : |val x| ≤ 1 / 2 ^ 56) :
    (Fin64 (lpTiny A m x) ∧
      |val (lpTiny A m x) - Real.log (1 + val x) / L| ≤ ulp (Real.log (1 + val x) / L)) ∧
      (val x = 0 → lpTiny A m x = x) := by
  obtain ⟨t1, t2⟩ := log1p_tiny h1
  have ax := abs_nonneg (val x)
  cases he : A.e
  swap
  · have hL := hA.base he
    subst hL
    simp only [lpTiny, he, ↓reduceIte, div_one]
    refine ⟨⟨hx, ?_⟩, fun _ => trivial⟩
    have u := ulp_ge (Real.log (1 + val x))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
    rw [abs_sub_comm]
    linarith only [t1, t2, u, ax]
  · obtain ⟨c0h, c0l, -, -, -, -, hL1, hL2, -⟩ := lp_consts hA.all
    have hL0 : 0 < L := by linarith only [hL1]
    obtain ⟨T, hT, hTL, hLT, hC⟩ := hA.int he
    have hT1 : 1 ≤ T := by omega
    have hT3 : T ≤ 3 := by omega
    have h64 := toNatBits_lt64 x
    have eax := ax_toNat x
    have hη : (0 : ℝ) < 2 ^ (-1022 : ℤ) := two_zpow_pos _
    by_cases hlt : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
        0x7fffffffffffffff#64).toNat < A.wT.toNat
    swap
    · have hz : ¬val x = 0 ∧ 2 ^ (-1022 : ℤ) * (4 / 3) * L ≤ |val x| := by
        rw [eax, hT] at hlt
        have l := le_abs_of_ax hx hT1 (by omega) (not_lt.1 hlt)
        have p : (2 : ℝ) ^ (-1022 : ℤ) * (4 / 3) * L ≤ 2 ^ ((T : ℤ) - 1023) := by
          have e : (2 : ℝ) ^ ((T : ℤ) - 1023) = 2 ^ (-1022 : ℤ) * 2 ^ (T - 1) := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
            congr 1; omega
          rw [e, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith only [hLT]) hη.le
        refine ⟨fun h0 => ?_, p.trans l⟩
        rw [h0, abs_zero] at l
        exact absurd l (not_le.2 (two_zpow_pos _))
      have e : lpTiny A m x = lpScaled A m x := by
        simp only [lpTiny, he, Bool.false_eq_true, ↓reduceIte, hlt]
      rw [e]
      exact ⟨lp_scaled m hm hA.all hx h1 hz.2, fun h => absurd h hz.1⟩
    · have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
          0x7fffffffffffffff#64).toNat < 3 * 2 ^ 52 := by omega
      obtain ⟨n, hn, n54, vx⟩ := lp_n eax hax
      have ki := lpInt_toNat (C := A.C) hax
      rw [← hn] at ki
      set k := (n * 4 * A.C.toNat / 2 ^ 64 + 1) / 2 with hk
      have rk := lp_round n54 hL1 hC
      rw [← hk] at rk
      have hn3 : n < 2 ^ 54 := n54
      have k53 : k ≤ 2 ^ 53 := by
        have hnL : (n : ℝ) / L ≤ 2 ^ 53 - 1 := by
          rw [div_le_iff₀ hL0]
          rcases hTL with h | ⟨h, hL21⟩
          · have h' : n ≤ 2 ^ 52 := by rw [hn]; split <;> omega
            have : (n : ℝ) ≤ 2 ^ 52 := by exact_mod_cast h'
            linarith only [this, hL1]
          · have : (n : ℝ) ≤ 2 ^ 54 := by exact_mod_cast n54.le
            linarith only [this, hL21]
        have := (abs_le.1 rk).2
        have : (k : ℝ) ≤ 2 ^ 53 := by linarith only [this, hnL]
        exact_mod_cast this
      set s : Bool := decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) with hs
      have hsgn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
          0x8000000000000000#64).toNat = if s then 2 ^ 63 else 0 := by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64,
          show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow,
          Nat.testBit_eq_decide_div_mod_eq, hs]
        by_cases h : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
        · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 % 2 = 1 by omega, decide_eq_true h]
          rfl
        · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 % 2 = 0 by omega, decide_eq_false h]
          rfl
      have eres : lpTiny A m x =
          ExecFloat.Binary.ofNatBits ((if s then 2 ^ 63 else 0) + k) := by
        simp only [lpTiny, he, Bool.false_eq_true, ↓reduceIte, hlt]
        congr 1
        rw [BitVec.toNat_or, ki, hsgn]
        cases s
        · simp
        · simp only [↓reduceIte]
          rw [Nat.or_comm]
          have := Nat.two_pow_add_eq_or_of_lt (i := 63) (b := k) (by omega) 1
          simpa using this.symm
      obtain ⟨fr, vr⟩ := val_small (s := s) k53
      rw [← eres] at fr vr
      have es : (if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then (-1 : ℝ) else 1) =
          (if s then -1 else 1) := by rw [hs]; simp only [decide_eq_true_eq]
      rw [es] at vx
      refine ⟨⟨fr, ?_⟩, fun h0 => ?_⟩
      · set sg : ℝ := if s then -1 else 1 with hsg
        have asg : |sg| = 1 := by rw [hsg]; split <;> norm_num
        set E : ℝ := 2 ^ (-1074 : ℤ) with hE
        have E0 : 0 < E := two_zpow_pos _
        have aE : |val x| = n * E := by
          rw [vx, abs_mul, abs_mul, asg, one_mul, abs_of_nonneg (Nat.cast_nonneg n),
            abs_of_pos E0]
        have hulp : E ≤ ulp (Real.log (1 + val x) / L) := ulp64_ge_min _
        have hx1000 : |val x| ≤ 1 / 2 ^ 1000 := by
          have h' : (n : ℝ) ≤ 2 ^ 54 := by exact_mod_cast n54.le
          have eE : (2 : ℝ) ^ 54 * E = 1 / 2 ^ 1020 := by
            rw [hE, zpow_neg, show (2 : ℝ) ^ (1074 : ℤ) = 2 ^ 1020 * 2 ^ 54 by
              rw [← pow_add]; exact zpow_natCast _ _]
            field_simp
          rw [aE]
          refine (mul_le_mul_of_nonneg_right h' E0.le).trans (eE.trans_le ?_)
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by norm_num))
        have d : |sg * n * E / L - Real.log (1 + val x) / L| ≤ E / 100 := by
          rw [← vx, div_sub_div_same, abs_div, abs_of_pos hL0, div_le_iff₀ hL0, abs_sub_comm]
          have h6 : |val x| ≤ 1 / 2 ^ 6 := hx1000.trans
            (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
              (by norm_num)))
          refine (log_near h6).trans ?_
          have sq : val x * val x ≤ (n : ℝ) * E * (1 / 2 ^ 1000) := by
            rw [← abs_mul_abs_self (val x), ← aE]
            exact mul_le_mul_of_nonneg_left hx1000 ax
          have h' : (n : ℝ) ≤ 2 ^ 54 := by exact_mod_cast n54.le
          have : (n : ℝ) * E * (1 / 2 ^ 1000) ≤ E * (1 / 2 ^ 900) := by
            have c : (n : ℝ) * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 900 := by
              refine (mul_le_mul_of_nonneg_right h' (by positivity)).trans ?_
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
                ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by norm_num)
            have := mul_le_mul_of_nonneg_left c E0.le
            linarith only [this]
          have c9 : E * (1 / 2 ^ 900) ≤ E * (1 / 1000) := by
            refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) ?_) E0.le
            exact le_trans (by norm_num : (1000 : ℝ) ≤ 2 ^ 10)
              (pow_le_pow_right₀ (by norm_num) (by norm_num))
          have := mul_le_mul_of_nonneg_left hL1 E0.le
          linarith only [sq, this, c9, ‹(n : ℝ) * E * (1 / 2 ^ 1000) ≤ E * (1 / 2 ^ 900)›, E0]
        have m' : |sg * k * E - sg * n * E / L| ≤ 51 / 100 * E := by
          have e : sg * k * E - sg * n * E / L = sg * ((k : ℝ) - n / L) * E := by ring
          rw [e, abs_mul, abs_mul, asg, one_mul, abs_of_pos E0]
          exact mul_le_mul_of_nonneg_right rk E0.le
        rw [vr]
        have a := abs_sub_le (sg * k * E) (sg * n * E / L) (Real.log (1 + val x) / L)
        linarith only [a, m', d, hulp, E0]
      · have n0 : n = 0 := by
          rw [h0] at vx
          have : (n : ℝ) = 0 := by
            have e := vx.symm
            rcases mul_eq_zero.1 e with h | h
            · rcases mul_eq_zero.1 h with h | h
              · split at h <;> norm_num at h
              · exact h
            · exact absurd h (two_zpow_pos _).ne'
          exact_mod_cast this
        have k0 : k = 0 := by rw [hk, n0]; simp
        have w0 : ExecFloat.Binary.toNatBits x = if s then 2 ^ 63 else 0 := by
          have : n = 0 := n0
          rw [hn] at this
          rw [hs]
          simp only [decide_eq_true_eq]
          split at this <;> split <;> omega
        rw [eres, k0, add_zero, ← w0]
        exact ExecFloat.Binary.ofNatBits_toNatBits x

end Mathri.Log1p.AnyMode
