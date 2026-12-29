/-
`Mathri.Pow.F64.Fs.fk_idx`, the index and the reduced argument of the kernel of `mathri_pow_p0`, for
`|th| < 1160` instead of `1090`: the kernel with a shifted table index (`Mathri.Special.F64.PowPair`) reaches
powers below the least subnormal number. The proofs are those of `Mathri.Pow.F64.CR.FastMul` and `FastKer`, with
the wider bounds.
-/
module

public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.FastLog
public import Mathri.Pow.F64.CR.FastMul
import Mathri.Pow.F64.CR.DdMul
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Special.F64.PowPair

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44)
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (big90 err_rel)

set_option exponentiation.threshold 2000

/-- The multiple of `1/256` in `v = RN(Z + 3·2^43)`. -/
private theorem index {v : Binary64} (fv : Fin64 v) {Z : ℝ}
    (hv : val v = Model.roundAt fmt (Z + 26388279066624)) (hZ : |Z| ≤ 1170) :
    ∃ n : ℤ, val v = 26388279066624 + n / 256 ∧ |Z - n / 256| ≤ 1 / 512 ∧
      (ExecFloat.Binary.toNatBits v : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  obtain ⟨z1, z2⟩ := abs_le.1 hZ
  have p0 : 0 ≤ Z + 26388279066624 := by linarith only [z1]
  obtain ⟨e, m, hm⟩ := round_near (Z + 26388279066624) 44 (by norm_num)
    (by rw [abs_of_nonneg p0]; norm_num; linarith only [z1])
    (by rw [abs_of_nonneg p0]; norm_num; linarith only [z2])
  rw [← hv] at e hm
  rw [show (44 : ℤ) - 53 = -9 by norm_num, show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num] at e
  rw [show (44 : ℤ) - 52 = -8 by norm_num] at hm
  have h8 : (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
  have hn : val v = 26388279066624 + ((m - 6755399441055744 : ℤ) : ℝ) / 256 := by
    rw [hm, h8]; push_cast; ring
  have hd : |Z - ((m - 6755399441055744 : ℤ) : ℝ) / 256| ≤ 1 / 512 := by
    rw [hn, abs_sub_comm] at e
    rwa [show Z + 26388279066624 - (26388279066624 + ((m - 6755399441055744 : ℤ) : ℝ) / 256) =
      Z - ((m - 6755399441055744 : ℤ) : ℝ) / 256 by ring] at e
  have hb : |m - 6755399441055744| ≤ 299600 := by
    have a := abs_sub Z (Z - ((m - 6755399441055744 : ℤ) : ℝ) / 256)
    rw [sub_sub_cancel, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at a
    have : |((m - 6755399441055744 : ℤ) : ℝ)| ≤ 299600 := by linarith only [a, hd, hZ]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  refine ⟨_, hn, hd, ?_⟩
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  rw [toNatBits_mod_normal v fv m (-8) hm (by omega) (by omega) (by norm_num)]
  ring

/-- **The product and the index.** -/
private theorem mul_wide (nf : Bool) {y sh lo m : Binary64} {L R X : ℝ} (fy : Fin64 y) (fs : Fin64 sh) (fl : Fin64 lo)
    (fm : Fin64 m) (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64) (s1 : 1 / 2 ^ 62 ≤ |val sh|)
    (s2 : |val sh| ≤ 1101) (hl : |val lo| ≤ |val sh| / 2 ^ 7)
    (hL : |val sh + val lo - L| ≤ cL nf / 2 ^ 53 * R + |val sh| / 2 ^ 80)
    (hR : R ≤ 10 / 7 * |val lo| + |val sh| / 2 ^ 28)
    (hm : |val m - (val sh + val lo)| ≤ 22 / 10000 * |val lo| + |val sh| / 2 ^ 28)
    (hX : |X - val y * L| ≤ 1 / 2 ^ 90) (h1 : |val (y * sh)| < 1160) (h2 : |val (fsTl nf y sh lo)| < 1 / 64) :
    Fin64 (fsTl nf y sh lo) ∧ Fin64 (fsV nf y m) ∧
      |val (y * sh) + val (fsTl nf y sh lo) - X| ≤
        cM nf / 2 ^ 53 * |val (fsTl nf y sh lo)| + 1 / 2 ^ 68 ∧
      ∃ n : ℤ, val (fsV nf y m) = 26388279066624 + n / 256 ∧
        |val (y * sh) - n / 256 + val (fsTl nf y sh lo)| ≤ 1 / 501 ∧
        (ExecFloat.Binary.toNatBits (fsV nf y m) : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  have hy0 := abs_nonneg (val y)
  have hs0 := abs_nonneg (val sh)
  have hl0 := abs_nonneg (val lo)
  -- `th` and its error
  have m1 : |val y * val sh| = |val y| * |val sh| := abs_mul _ _
  have p1 : |val y * val sh| ≤ 2 ^ 64 * 1101 := by rw [m1]; exact mul_le_mul y2 s2 hs0 (by norm_num)
  have p2 : 1 / 2 ^ 70 * (1 / 2 ^ 62) ≤ |val y * val sh| := by
    rw [m1]; exact mul_le_mul y1 s1 (by positivity) hy0
  have fP : Fin64 (y * sh) := mul_fin fy fs (big90 (p1.trans (by norm_num)))
  have vP := mul_val fP
  have eP := err_rel (roundAt_err (val y * val sh)) (le_trans (by norm_num) p2)
  rw [← vP] at eP
  have gP : OnGrid (val y * val sh + val (-(y * sh))) := by
    rw [val_neg fP, vP, ← sub_eq_add_neg, ← neg_sub]
    refine onGrid_neg (mul_err_onGrid (onGrid_val fy) (onGrid_val fs) (Ea := -70) (Eb := -62) ?_ ?_
      (by norm_num))
    · rw [show (2 : ℝ) ^ (-70 : ℤ) = 1 / 2 ^ 70 by norm_num]; exact y1
    · rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]; exact s1
  have hq := abs_nonneg (val y * val sh)
  have q1 : |val y * val sh| ≤ 1161 := by
    have := abs_sub_abs_le_abs_sub (val y * val sh) (val (y * sh)); rw [abs_sub_comm] at this
    linarith only [this, eP, hq, h1]
  have eD : val y * val sh + val (-(y * sh)) = val y * val sh - val (y * sh) := by rw [val_neg fP]; ring
  have bD : |val y * val sh + val (-(y * sh))| ≤ 1 / 2 ^ 42 := by
    rw [eD, abs_sub_comm]; exact eP.trans (by linarith only [q1])
  have tp : Fin64 (pdTP nf y sh (y * sh)) ∧
      val (pdTP nf y sh (y * sh)) = val y * val sh + val (-(y * sh)) := by
    cases nf
    · have fD := fma_fin fy fs (neg_fin fP) (big90 (bD.trans (by norm_num)))
      exact ⟨fD, fma_exact fD gP⟩
    · have z : ∀ {n : ℕ} {k : ℤ}, (n : ℤ) ≤ k → (2 : ℝ) ^ n ≤ 2 ^ k := fun h => by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) h
      have w : ∀ {k : ℤ}, (-484 : ℤ) ≤ k → (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ k :=
        fun h => zpow_le_zpow_right₀ (by norm_num) h
      obtain ⟨-, a, b⟩ := dkP_spec fy fs
        ((w (by norm_num : (-484 : ℤ) ≤ -70)).trans ((le_of_eq (by norm_num)).trans y1)) (y2.trans (z (by norm_num)))
        ((w (by norm_num : (-484 : ℤ) ≤ -62)).trans ((le_of_eq (by norm_num)).trans s1))
        ((s2.trans (by norm_num : (1101 : ℝ) ≤ 2 ^ 11)).trans (z (by norm_num)))
        ((q1.trans (by norm_num : (1161 : ℝ) ≤ 2 ^ 11)).trans (z (by norm_num)))
      exact ⟨a, b.trans eD.symm⟩
  obtain ⟨fD, vD⟩ := tp
  rw [← vD] at bD
  rw [eD] at vD
  unfold fsTl at h2 ⊢
  generalize pdTP nf y sh (y * sh) = td at *
  -- `tl`
  have m2 : |val y * val lo| ≤ |val y * val sh| / 2 ^ 7 := by
    rw [abs_mul, m1, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hl hy0
  have bS := abs_add_le (val y * val lo) (val td)
  obtain ⟨fT, eT⟩ := ma_err' nf (C := 1) fy fl fD (m2.trans (div_le_div_of_nonneg_right q1 (by norm_num)))
    (bD.trans (by norm_num)) (by norm_num)
  have xt : xtr nf |val y * val lo| ≤ 1001 / 1000 / 9007199254740992 * |val y * val lo| := by
    unfold xtr; split_ifs
    · exact le_rfl
    · positivity
  generalize ma nf y lo td = tl at *
  -- `y·lo` against `tl`
  have t0 := abs_nonneg (val tl)
  have w1 : |val y * val lo| ≤ |val tl| * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 41 := by
    have a1 := abs_sub_abs_le_abs_sub (val y * val lo + val td) (val tl)
    rw [abs_sub_comm] at a1
    have a2 := abs_sub (val y * val lo + val td) (val td)
    rw [add_sub_cancel_right] at a2
    linarith only [a1, a2, eT, xt, bS, bD, t0, abs_nonneg (val y * val lo + val td), abs_nonneg (val y * val lo)]
  have n1 : |val y| * |val lo| = |val y * val lo| := (abs_mul _ _).symm
  have E : |val (y * sh) + val tl - X| ≤ cM nf / 2 ^ 53 * |val tl| + 1 / 2 ^ 68 := by
    have a1 := mul_le_mul_of_nonneg_left hL hy0
    have a2 := mul_le_mul_of_nonneg_left hR hy0
    rw [← abs_mul] at a1
    rw [mul_add, mul_left_comm, mul_div_assoc', ← m1] at a1
    rw [mul_add, mul_left_comm, n1, mul_div_assoc', ← m1] at a2
    have a3 := abs_add_le (val tl - (val y * val lo + val td)) (val y * (val sh + val lo - L))
    rw [show val tl - (val y * val lo + val td) + val y * (val sh + val lo - L) =
      val (y * sh) + val tl - val y * L by rw [vD]; ring] at a3
    have a4 := abs_sub (val (y * sh) + val tl - val y * L) (X - val y * L)
    rw [sub_sub_sub_cancel_right] at a4
    have n0 := abs_nonneg (val y * val lo)
    cases nf
    · rw [cL, ite_eq_right (by decide)] at a1
      rw [xtr, ite_eq_right (by decide)] at eT
      rw [cM, ite_eq_right (by decide)]
      linarith only [a4, hX, a1, a2, a3, eT, bS, bD, w1, q1, t0]
    · rw [cL, ite_eq_left rfl] at a1
      rw [xtr, ite_eq_left rfl] at eT
      rw [cM, ite_eq_left rfl]
      linarith only [a4, hX, a1, a2, a3, eT, bS, bD, w1, q1, t0]
  -- `v`
  have b1 := mul_le_mul_of_nonneg_left hm hy0
  rw [← abs_mul, mul_add, mul_left_comm, n1, mul_div_assoc', ← m1] at b1
  have b2 : |val y * val m - (val (y * sh) + val tl)| ≤ 40 / 1000000 := by
    have a := abs_sub (val y * (val m - (val sh + val lo))) (val tl - (val y * val lo + val td))
    rw [show val y * (val m - (val sh + val lo)) - (val tl - (val y * val lo + val td)) =
      val y * val m - (val (y * sh) + val tl) by rw [vD]; ring] at a
    linarith only [a, b1, eT, xt, bS, bD, w1, q1, h2, t0]
  have b3 : |val y * val m| ≤ 11699 / 10 := by
    have a := abs_le_of_sub b2
    have b := abs_add_le (val (y * sh)) (val tl)
    linarith only [a, b, h1, h2]
  obtain ⟨fS, vS⟩ := wSH_spec
  have hV : Fin64 (fsV nf y m) ∧ ∃ Z : ℝ, val (fsV nf y m) = Model.roundAt fmt (Z + 26388279066624) ∧
      |Z - val y * val m| ≤ 1 / 2 ^ 40 := by
    have hz : ∀ Z : ℝ, |Z| ≤ 1171 → |Z + val (d64 wSH44)| ≤ 2 ^ 90 := fun Z hZ => by
      have := abs_add_le Z (val (d64 wSH44))
      rw [vS] at this ⊢
      refine this.trans ((add_le_add hZ (le_refl _)).trans ?_)
      norm_num
    cases nf
    · have fV : Fin64 (fsV false y m) := fma_fin fy fm fS (big90 (hz _ (b3.trans (by norm_num))))
      exact ⟨fV, _, by rw [← vS]; exact fma_val fV, by rw [sub_self, abs_zero]; positivity⟩
    · have fp := mul_fin fy fm (big90 (b3.trans (by norm_num)))
      have ep := weaken_η (roundAt_err (val y * val m))
      rw [← mul_val fp] at ep
      have ep' : |val (y * m) - val y * val m| ≤ 1 / 2 ^ 40 := by linarith only [ep, b3]
      have b := abs_le_of_sub ep'
      have fV : Fin64 (fsV true y m) := add_fin fp fS (big90 (hz _ (by linarith only [b, b3])))
      exact ⟨fV, _, by rw [← vS]; exact add_val fV, ep'⟩
  obtain ⟨fV, Z, vV, hZ⟩ := hV
  have b2 : |Z - (val (y * sh) + val tl)| ≤ 41 / 1000000 := by
    have := abs_add_le (Z - val y * val m) (val y * val m - (val (y * sh) + val tl))
    rw [sub_add_sub_cancel] at this
    linarith only [this, hZ, b2]
  obtain ⟨n, c2, c3, c4⟩ := index fV vV (by have := abs_le_of_sub hZ; linarith only [this, b3])
  refine ⟨fT, fV, E, n, c2, ?_, c4⟩
  have a := abs_sub (Z - n / 256) (Z - (val (y * sh) + val tl))
  rw [show Z - n / 256 - (Z - (val (y * sh) + val tl)) =
    val (y * sh) - n / 256 + val tl by ring] at a
  linarith only [a, b2, c3]

/-- The index `n`, and what does not depend on `T`. -/
theorem idx_wide (nf : Bool) {y r s0 ll : Binary64} {L X : ℝ} (H : InL L r s0 ll) (fy : Fin64 y) (y1 : 1 / 2 ^ 70 ≤ |val y|)
    (y2 : |val y| ≤ 2 ^ 64) (hX : |X - val y * L| ≤ 1 / 2 ^ 90)
    (a1 : |val (y * fsSh r s0)| < 1160) (a2 : |val (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))| < 1 / 64)
    (fP : Fin64 (y * fsSh r s0)) :
    let v := fsV nf y (fsM nf r s0)
    let rr := y * fsSh r s0 - (v - d64 Exp2.wSH44)
    let tl := fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)
    ∃ n : ℤ, (ExecFloat.Binary.toNatBits v : ℤ) % 4503599627370496 = 2251799813685248 + n ∧ Fin64 rr ∧ Fin64 tl ∧
      |val rr - (val (y * fsSh r s0) - n / 256)| ≤
        1 / 9007199254740992 * |val (y * fsSh r s0) - n / 256| + 1 / 2 ^ 200 ∧
      |val (y * fsSh r s0) - n / 256 + val tl| ≤ 1 / 501 ∧
      |X - n / 256 - (val (y * fsSh r s0) - n / 256 + val tl)| ≤ cM nf / 2 ^ 53 * |val tl| + 1 / 2 ^ 68 := by
  intro v rr tl
  obtain ⟨g1, g2, g3, s1, s2, l1, l2, l3, l4⟩ := fsLog_spec nf H
  obtain ⟨ft, fv, m1, n, c2, c3, c4⟩ :=
    mul_wide nf fy g1 g2 g3 y1 y2 s1 s2 l1 l2 l3 l4 hX a1 a2
  obtain ⟨fS, vS⟩ := wSH_spec
  have hn1 : |(n : ℝ) / 256| ≤ 1161 := by
    have t1 := abs_sub (val (y * fsSh r s0)) (val (y * fsSh r s0) - n / 256 + val tl)
    have t2 := abs_sub (val (y * fsSh r s0) - (val (y * fsSh r s0) - n / 256 + val tl)) (-val tl)
    rw [show val (y * fsSh r s0) - (val (y * fsSh r s0) - n / 256 + val tl) - -val tl = (n : ℝ) / 256 by ring,
      abs_neg] at t2
    linarith only [t1, t2, c3, a1, a2]
  have c1 : |n| ≤ 297216 := by
    have : |(n : ℝ)| ≤ 297216 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at hn1; linarith only [hn1]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have e1 : val v - val (d64 Exp2.wSH44) = n / 256 := by rw [c2, vS]; ring
  have f1 := sub_fin fv fS (by rw [e1]; exact hn1.trans (by norm_num))
  have v1 : val (v - d64 Exp2.wSH44) = n / 256 := by
    rw [sub_exact f1 ?_, e1]
    rw [e1]
    have := onGrid_of_int n (-8) (c1.trans_lt (by norm_num)) (by norm_num)
    rwa [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num, mul_one_div] at this
  obtain ⟨fr, er, -⟩ := rn_sub (B := 1161) fP f1 a1.le (by rw [v1]; exact hn1) (by norm_num)
  have er := weaken_η er
  rw [v1] at er
  refine ⟨n, c4, fr, ft, er, c3, ?_⟩
  rw [abs_sub_comm, show val (y * fsSh r s0) - n / 256 + val tl - (X - n / 256) =
    val (y * fsSh r s0) + val tl - X by ring]
  exact m1

end Mathri.Special.F64.PowPair
