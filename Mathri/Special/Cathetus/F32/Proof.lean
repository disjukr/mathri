/-
**`cathetusf` is correctly rounded** (`cathF_spec`), with no axiom: the argument of `hypotf`
(`Mathri.Hypot.F32`) with `x² − y²` in place of the sum of the squares.
-/
module

public import Mathri.Special.Cathetus.F32.Fn
public import Mathri.Special.Cathetus.F32.Words
import Mathri.Special.F32.RootRound
import Mathri.Hypot.F32.CR.Spec
import Mathri.F64.FastSum
import Mathri.F64.Cvt
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Special.Cathetus.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Hypot.F32
open Mathri.F32 (inf32 zero32)

set_option exponentiation.threshold 2000

/-- `s - (P - Q)` of the rounded difference: `(P - s) - Q` is exactly the rest `P - Q - s`. -/
theorem sl_exact {P Q : Binary64} (fP : Fin64 P) (fQ : Fin64 Q) (hQ : 0 ≤ val Q)
    (hQP : val Q ≤ val P) (hP : val P ≤ 2 ^ (1000 : ℤ)) (gP2 : OnGrid (val P / 2)) :
    Fin64 (P - Q) ∧ val (P - Q) = Model.roundAt fmt (val P - val Q) ∧ Fin64 ((P - (P - Q)) - Q) ∧
      val ((P - (P - Q)) - Q) = val P - val Q - val (P - Q) := by
  have e2 : (8 : ℝ) * 2 ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1000 + 23 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have T0 := two_zpow_pos (1000 : ℤ)
  have big : ∀ v : ℝ, |v| ≤ 4 * 2 ^ (1000 : ℤ) → |v| ≤ 2 ^ (1023 : ℤ) := fun v hv => by
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at e2 T0 hv
    linarith only [hv, e2, T0]
  have hP0 : 0 ≤ val P := hQ.trans hQP
  have fs : Fin64 (P - Q) := sub_fin fP fQ (big _ (by
    rw [abs_of_nonneg (by linarith only [hQP])]
    linarith only [hQ, hP, T0]))
  have vs := sub_val fs
  have s0 : 0 ≤ val (P - Q) := vs ▸ roundAt_nonneg (by linarith only [hQP])
  have sP : val (P - Q) ≤ val P := by
    rw [vs]
    conv_rhs => rw [← roundAt_of_onGrid (onGrid_val fP)]
    exact Model.roundAt_mono fmt (by linarith only [hQ])
  -- `P - s` is exact
  have ex : Model.roundAt fmt (val P - val (P - Q)) = val P - val (P - Q) := by
    by_cases hh : 2 * val Q ≤ val P
    · have h2 : val P / 2 ≤ val (P - Q) := by
        rw [vs, ← roundAt_of_onGrid gP2]
        exact Model.roundAt_mono fmt (by linarith only [hh])
      exact sterbenz (onGrid_val fP) (onGrid_val fs) (by linarith only [h2]) (by linarith only [sP, hP0])
    · have e : Model.roundAt fmt (val P - val Q) = val P - val Q :=
        sterbenz (onGrid_val fP) (onGrid_val fQ) (by linarith only [hh, hQ]) (by linarith only [hQP, hP0])
      rw [vs, e, show val P - (val P - val Q) = val Q by ring, roundAt_of_onGrid (onGrid_val fQ)]
  have f1 : Fin64 (P - (P - Q)) := sub_fin fP fs (big _ (by
    rw [abs_of_nonneg (by linarith only [sP])]; linarith only [s0, hP, T0]))
  have v1 : val (P - (P - Q)) = val P - val (P - Q) := by rw [sub_val f1, ex]
  have gerr : OnGrid (val P - val Q - val (P - Q)) := by
    have := add_err_onGrid (onGrid_val fP) (onGrid_neg (onGrid_val fQ))
    rwa [← sub_eq_add_neg, ← vs] at this
  have eq : val (P - (P - Q)) - val Q = val P - val Q - val (P - Q) := by rw [v1]; ring
  have hsl : |val P - val (P - Q) - val Q| ≤ 4 * 2 ^ (1000 : ℤ) := by
    rw [abs_le]; constructor <;> linarith only [s0, sP, hQ, hQP, hP, T0]
  have f2 : Fin64 ((P - (P - Q)) - Q) := sub_fin f1 fQ (big _ (v1 ▸ hsl))
  exact ⟨fs, vs, f2, by rw [sub_val f2, eq, roundAt_of_onGrid gerr]⟩

set_option maxRecDepth 8000 in
/-- The squares of `|y| < |x|`: `x² − y²` is at least `2^-298`, and `x²/2` is a binary64. -/
theorem sq_facts {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h : |F32.val y| < |F32.val x|) :
    (2 : ℝ) ^ (-298 : ℤ) ≤ F32.val x ^ 2 - F32.val y ^ 2 ∧ OnGrid (F32.val x ^ 2 / 2) ∧
      F32.val x ^ 2 ≤ 2 ^ (1000 : ℤ) ∧ F32.val y ^ 2 ≤ F32.val x ^ 2 ∧
      ∃ a b : ℤ, F32.val x = a * (2 * 2 ^ (-150 : ℤ)) ∧ F32.val y = b * (2 * 2 ^ (-150 : ℤ)) := by
  have e149 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
    rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have e298 : (2 : ℝ) ^ (-298 : ℤ) = (2 ^ (-149 : ℤ)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  have hyx : F32.val y ^ 2 < F32.val x ^ 2 := sq_lt_sq.2 h
  obtain ⟨a, ha⟩ := F32_onGrid_int (F32.onGrid_val hx)
  obtain ⟨b, hb⟩ := F32_onGrid_int (F32.onGrid_val hy)
  have gap : (2 : ℝ) ^ (-298 : ℤ) ≤ F32.val x ^ 2 - F32.val y ^ 2 := by
    have hp := two_zpow_pos (-298 : ℤ)
    have e : F32.val x ^ 2 - F32.val y ^ 2 = ((a ^ 2 - b ^ 2 : ℤ) : ℝ) * 2 ^ (-298 : ℤ) := by
      rw [e298, ha, hb]; push_cast; ring
    have h0 : (0 : ℝ) < ((a ^ 2 - b ^ 2 : ℤ) : ℝ) := by
      refine pos_of_mul_pos_left (b := (2 : ℝ) ^ (-298 : ℤ)) ?_ hp.le
      rw [← e]; linarith only [hyx]
    have : (1 : ℝ) ≤ ((a ^ 2 - b ^ 2 : ℤ) : ℝ) := by
      have h1 : (0 : ℤ) < a ^ 2 - b ^ 2 := by exact_mod_cast h0
      exact_mod_cast (show (1 : ℤ) ≤ a ^ 2 - b ^ 2 by omega)
    rw [e]; exact le_mul_of_one_le_left hp.le this
  refine ⟨gap, ?_, ?_, hyx.le, a, b, e149 ▸ ha, e149 ▸ hb⟩
  · obtain ⟨M, E, hv, hM, hE⟩ := F32.onGrid_val hx
    refine ⟨M * M, 2 * E - 1, ?_, ?_, by omega⟩
    · rw [hv, zpow_sub_one₀ (by norm_num), show (2 : ℤ) * E = E + E by ring, zpow_add₀ (by norm_num)]
      push_cast; ring
    · rw [abs_mul]
      have : |M| * |M| < 2 ^ 24 * 2 ^ 24 := mul_lt_mul'' hM hM (abs_nonneg _) (abs_nonneg _)
      omega
  · refine (sq_le hx).trans ?_
    rw [← zpow_natCast, ← zpow_mul]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `RN(√RN(x² − y²))`. -/
private def rD (x y : Binary32) : Binary64 := ExecFloat.Binary.sqrt (sqF x - sqF y)

set_option maxRecDepth 8000 in
/-- **The kernel rounds as `h`.** -/
private theorem hk_round {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hlt : |F32.val y| < |F32.val x|) :
    Fin64 (hkF (X64 x) (X64 y)) ∧ 0 ≤ val (hkF (X64 x) (X64 y)) ∧
      Model.roundAt F32.fmt (cath (F32.val x) (F32.val y)) =
        Model.roundAt F32.fmt (val (hkF (X64 x) (X64 y))) := by
  obtain ⟨gap, gP2, bP, hyx, a, b, ha, hb⟩ := sq_facts hx hy hlt
  obtain ⟨fP, vP⟩ := sqF_spec hx
  obtain ⟨fQ, vQ⟩ := sqF_spec hy
  obtain ⟨fs, vs, fsl, vsl⟩ := sl_exact fP fQ (vQ ▸ sq_nonneg _) (by rw [vP, vQ]; exact hyx)
    (vP ▸ bP) (vP ▸ gP2)
  rw [vP, vQ] at vs vsl
  obtain ⟨N, hN⟩ : ∃ N, N = F32.val x ^ 2 - F32.val y ^ 2 := ⟨_, rfl⟩
  have hNx : N ≤ 2 ^ (1000 : ℤ) := by rw [hN]; linarith only [bP, sq_nonneg (F32.val y)]
  rw [← hN] at gap vs vsl
  have hN0 : 0 < N := lt_of_lt_of_le (two_zpow_pos _) gap
  set s := sqF x - sqF y with hsdef
  have gs : (2 : ℝ) ^ (-298 : ℤ) ≤ val s := by
    have g1 : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
      simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
    rw [vs, ← roundAt_of_onGrid g1]; exact Model.roundAt_mono fmt gap
  have hs0 : 0 < val s := lt_of_lt_of_le (two_zpow_pos _) gs
  have sN : val s ≤ 2 ^ (1000 : ℤ) := by
    have g1 : OnGrid ((2 : ℝ) ^ (1000 : ℤ)) := by
      simpa using onGrid_of_int 1 1000 (by norm_num) (by norm_num)
    rw [vs, ← roundAt_of_onGrid g1]; exact Model.roundAt_mono fmt hNx
  -- `r`
  have fr : Fin64 (rD x y) := sqrt_fin fs hs0.le
  have vr : val (rD x y) = Model.roundAt fmt (Real.sqrt (val s)) := sqrt_val fs hs0.le
  have r149 : (2 : ℝ) ^ (-149 : ℤ) ≤ val (rD x y) := by
    have g2 : OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
      simpa using onGrid_of_int 1 (-149) (by norm_num) (by norm_num)
    rw [vr, ← roundAt_of_onGrid g2]
    refine Model.roundAt_mono fmt (Real.le_sqrt_of_sq_le ?_)
    rw [← zpow_natCast, ← zpow_mul, show (-149 : ℤ) * ((2 : ℕ) : ℤ) = -298 by norm_num]; exact gs
  have r0 : 0 ≤ val (rD x y) := (two_zpow_pos _).le.trans r149
  have herr : |val (rD x y) - Real.sqrt N| ≤ (3 / 2 + 1 / 2 ^ 28) * 2 ^ (-53 : ℤ) * Real.sqrt N := by
    have hsq : (2 : ℝ) ^ (-149 : ℤ) ≤ Real.sqrt N := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← zpow_natCast, ← zpow_mul, show (-149 : ℤ) * ((2 : ℕ) : ℤ) = -298 by norm_num]; exact gap
    have hu : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 ^ 50 := by
      rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hηN : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * N / 2 ^ 40 := by
      have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * 2 ^ (-298 : ℤ) / 2 ^ 40 := by
        rw [← zpow_add₀ (by norm_num), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
          ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this.trans (by gcongr)
    have hηh : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * Real.sqrt N / 2 ^ 40 := by
      have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * 2 ^ (-149 : ℤ) / 2 ^ 40 := by
        rw [← zpow_add₀ (by norm_num), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
          ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this.trans (by gcongr)
    have hsN : |val s - N| ≤ 2 ^ (-53 : ℤ) * N + 2 ^ (-1075 : ℤ) := by
      have := round_err N
      rwa [← vs, abs_of_pos hN0] at this
    have hr : |val (rD x y) - Real.sqrt (val s)| ≤
        2 ^ (-53 : ℤ) * Real.sqrt (val s) + 2 ^ (-1075 : ℤ) := by
      have := round_err (Real.sqrt (val s))
      rwa [← vr, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    exact Mathri.Special.RootRound.sqrt_chain (two_zpow_pos _).le hu hN0 hηN hηh hs0.le hsN hr
  have hcath : cath (F32.val x) (F32.val y) = Real.sqrt N := by rw [cath, hN]
  rw [hcath]
  have hh := rel_flip (Real.sqrt_nonneg _) herr
  have e : hkF (X64 x) (X64 y) =
      if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rD x y)) + wNear) &&&
          0x1fffffff#64).toNat < (5#64).toNat then
        hkSlow (sqF x) (sqF y) s (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rD x y)))
      else rD x y := by
    unfold hkF
    dsimp only
    rw [toNat_ofNat_bits, ExecFloat.Binary.ofNatBits_toNatBits]; rfl
  rw [e]
  simp only [near_iff, toNat_ofNat_bits]
  by_cases hr : (2 : ℝ) ^ (-126 : ℤ) ≤ val (rD x y)
  swap
  · -- below `2^-126`
    have ht : Model.roundAt F32.fmt (Real.sqrt N) = Model.roundAt F32.fmt (val (rD x y)) := by
      have hM : (Real.sqrt N) ^ 2 = 4 * ((a ^ 2 - b ^ 2 : ℤ) : ℝ) * (2 ^ (-150 : ℤ)) ^ 2 := by
        rw [Real.sq_sqrt hN0.le, hN, ha, hb]; push_cast; ring
      refine Mathri.Special.RootRound.round_tiny_sq (Real.sqrt_nonneg _) hM r0 (not_le.1 hr) ?_
      refine herr.trans ?_
      have e53 : (3 / 2 + 1 / 2 ^ 28) * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 ^ 51 := by rw [zpow_neg]; norm_num
      calc (3 / 2 + 1 / 2 ^ 28) * 2 ^ (-53 : ℤ) * Real.sqrt N ≤ 1 / 2 ^ 51 * Real.sqrt N :=
            mul_le_mul_of_nonneg_right e53 (Real.sqrt_nonneg _)
        _ = Real.sqrt N / 2 ^ 51 := by ring
    split_ifs
    · have hW : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rD x y))).toNat < wSub.toNat := by
        rw [toNat_ofNat_bits, show wSub.toNat = 0x3810000000000000 from rfl]
        obtain ⟨-, hw52, hwv⟩ := pos_word fr
          ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ -149 by norm_num)).trans r149)
        by_contra hc
        have hbb := (wordAbs_bounds 0x3810000000000000).1
        have hle : wordAbs 0x3810000000000000 ≤ val (rD x y) := by
          rw [hwv]
          rcases eq_or_lt_of_le (not_lt.1 hc) with h | h
          · rw [h]
          · exact (wordAbs_lt (by norm_num) h).le
        refine hr (le_trans ?_ (hbb.trans hle))
        norm_num
      unfold hkSlow
      rw [ite_eq_left hW, toNat_ofNat_bits, ExecFloat.Binary.ofNatBits_toNatBits]
      exact ⟨fr, r0, ht⟩
    · exact ⟨fr, r0, ht⟩
  split_ifs with hn
  swap
  · exact ⟨fr, r0, round_fast fr hr hh hn⟩
  -- near a midpoint
  obtain ⟨hs63, hE, -⟩ := word_normal fr hr
  obtain ⟨fm, fp, fn, ⟨j, f, hm, hj0, hj, hf⟩, pp, pn, hmr, hup, hdn⟩ := round_mid fr hr hh hn
  have hms : |val (ExecFloat.Binary.ofNatBits (midWord (rD x y)) : Binary64) - Real.sqrt (val s)| ≤
      Real.sqrt (val s) / 8 := by
    have hp := two_zpow_pos (-126)
    have hq := round_err (Real.sqrt (val s))
    rw [← vr, abs_of_nonneg (Real.sqrt_nonneg _)] at hq
    refine mid_close (Real.sqrt_nonneg _) (hp.le.trans hr) ?_ hq ?_ ?_ hmr
    · rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-126 : ℤ) / 2 ^ 40 := by
        rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this.trans (by gcongr)
    · rw [one_div, ← zpow_natCast, ← zpow_neg,
        show (2 : ℝ) * 2 ^ (-52 : ℤ) = 2 ^ (-51 : ℤ) by
          rw [show (-51 : ℤ) = -52 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hm0 : 0 < val (ExecFloat.Binary.ofNatBits (midWord (rD x y)) : Binary64) := by
    rw [hm]; exact mul_pos (by exact_mod_cast hj0) (two_zpow_pos _)
  obtain ⟨fd, vd⟩ := mm_exact fm fs hm hj0 hj hf hs0 hms sN
  obtain ⟨b1, b2, b3⟩ := mb_toNat (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rD x y)))
    (by rw [toNat_ofNat_bits]; exact hs63)
  rw [toNat_ofNat_bits] at b1 b2 b3
  unfold hkSlow
  have hW : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rD x y))).toNat < wSub.toNat := by
    rw [toNat_ofNat_bits, show wSub.toNat = 0x3810000000000000 from rfl]; omega
  rw [ite_eq_right hW]
  dsimp only
  rw [b1, b2, b3]
  unfold midWord at fm fp fn pp pn hup hdn hm0 fd vd hm hms
  set m : Binary64 := ExecFloat.Binary.ofNatBits
    (ExecFloat.Binary.toNatBits (rD x y) / 2 ^ 29 * 2 ^ 29 + 2 ^ 28) with hmdef
  have hm2 : val m ^ 2 ≤ 4 * val s := by
    have q0 := Real.sqrt_nonneg (val s)
    have qq := Real.sq_sqrt hs0.le
    have := abs_le.1 hms
    nlinarith only [this.1, this.2, q0, qq, hs0]
  have e2 : (8 : ℝ) * 2 ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1000 + 23 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have ve0 : val (((sqF x - s) - sqF y)) - val (m * m - s) = N - val m ^ 2 := by rw [vsl, vd]; ring
  have fe : Fin64 (((sqF x - s) - sqF y) - (m * m - s)) := sub_fin fsl fd (by
    rw [ve0, abs_le]
    have T0 := two_zpow_pos (1000 : ℤ)
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at e2 sN hNx T0
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    constructor <;> linarith only [e2, sN, hNx, hm2, sq_nonneg (val m), hN0, T0])
  have ve : val (((sqF x - s) - sqF y) - (m * m - s)) = Model.roundAt fmt (N - val m ^ 2) := by
    rw [sub_val fe, ve0]
  have gapv : N - val m ^ 2 = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |N - val m ^ 2| := by
    refine int_gap (M := 4 * (a ^ 2 - b ^ 2) - j ^ 2 * 2 ^ (2 * f + 300).toNat) ?_
    rw [hN, ha, hb, hm]
    have e5 : ((2 : ℝ) ^ (-150 : ℤ)) ^ 2 = 2 ^ (-300 : ℤ) := by
      rw [← zpow_natCast ((2 : ℝ) ^ (-150 : ℤ)) 2, ← zpow_mul]; norm_num
    have e4 : ((2 : ℝ) ^ f) ^ 2 = 2 ^ (2 * f + 300).toNat * 2 ^ (-300 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) (2 * f + 300).toNat, Int.toNat_of_nonneg (by omega),
        ← zpow_add₀ (by norm_num), ← zpow_natCast ((2 : ℝ) ^ f) 2, ← zpow_mul]
      rw [show (2 * f + 300 + -300 : ℤ) = f * ((2 : ℕ) : ℤ) by push_cast; ring]
    simp only [mul_pow, e4, e5]
    push_cast; ring
  have st := sign_test fe ve gapv
  rcases lt_trichotomy (N - val m ^ 2) 0 with hv0 | hv0 | hv0
  · rw [ite_eq_right (fun h => hv0.ne (st.1.1 h)),
      ite_eq_right (fun h => absurd ((st.2 hv0.ne).1 h) (not_lt.2 hv0.le))]
    refine ⟨fn, pn.le, hdn ?_⟩
    rw [Real.sqrt_lt' hm0]; linarith only [hv0]
  · rw [ite_eq_left (st.1.2 hv0)]
    refine ⟨fm, hm0.le, ?_⟩
    rw [show N = val m ^ 2 by linarith only [hv0], Real.sqrt_sq hm0.le]
  · rw [ite_eq_right (fun h => hv0.ne' (st.1.1 h)), ite_eq_left ((st.2 hv0.ne').2 hv0)]
    refine ⟨fp, pp.le, hup ?_⟩
    rw [Real.lt_sqrt hm0.le]; linarith only [hv0]

/-- The overflow threshold as a numeral. -/
private theorem ovf32_eq : Mathri.Hypot.ovf32 = 340282356779733661637539395458142568448 := by
  rw [Mathri.Hypot.ovf32_def]; norm_num

set_option maxRecDepth 8000 in
/-- **The binary32 kernel** on finite `|y| < |x|`. -/
theorem ker_spec {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hlt : |F32.val y| < |F32.val x|) :
    F32.Fin32 (ker x y) ∧ F32.val (ker x y) = Model.roundAt F32.fmt (cath (F32.val x) (F32.val y)) := by
  obtain ⟨fz, z0, hz⟩ := hk_round hx hy hlt
  have hh0 : 0 ≤ cath (F32.val x) (F32.val y) := Real.sqrt_nonneg _
  have hhx : cath (F32.val x) (F32.val y) ≤ |F32.val x| := by
    rw [cath, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (F32.val y)])
  have hl : cath (F32.val x) (F32.val y) < 340282356779733661637539395458142568448 := by
    have h1 := F32.abs_val_le_max hx
    have h2 : F32.maxR < 340282356779733661637539395458142568448 := by
      unfold F32.maxR; rw [F32.posMax_eq]; norm_num
    linarith only [hhx, h1, h2]
  change F32.Fin32 (rndF (hkF (X64 x) (X64 y))) ∧ F32.val (rndF (hkF (X64 x) (X64 y))) = _
  generalize hkF (X64 x) (X64 y) = z at fz z0 hz
  generalize cath (F32.val x) (F32.val y) = h at hz hh0 hl
  have hzl : val z < 340282356779733661637539395458142568448 := by
    by_contra hzl
    have h1 := round32_le_max hh0 hl
    rw [hz] at h1
    exact round32_gt_max (not_lt.1 hzl) ((le_abs_self _).trans h1)
  obtain ⟨f1, v1⟩ := rnd_spec_ovf fz z0 hzl
  exact ⟨f1, v1.trans hz.symm⟩

/-- **`cathetusf` is correctly rounded.** -/
theorem cathF_spec : Spec32CR cathF := by
  have T : ∀ (x y : Binary32), (wAbs x).toNat < 2 ^ 31 := fun x _ => by
    rw [wAbs_toNat]; exact Nat.mod_lt _ (by norm_num)
  have test : ∀ x y : Binary32, ((wAbs x - wAbs y - 1#32) ||| (wAbs x + 0x800000#32)).toNat <
      (0x80000000#32).toNat ↔ (wAbs y).toNat < (wAbs x).toNat ∧ (wAbs x).toNat < 0x7f800000 := by
    intro x y
    have hx := T x y
    have hy := T y x
    have ex : (wAbs x + 0x800000#32).toNat = (wAbs x).toNat + 2 ^ 23 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have ed : (wAbs x - wAbs y - 1#32).toNat =
        ((2 ^ 32 - 1) + (((2 ^ 32 - (wAbs y).toNat) + (wAbs x).toNat) % 2 ^ 32)) % 2 ^ 32 := by
      rw [BitVec.toNat_sub, BitVec.toNat_sub]; rfl
    rw [BitVec.toNat_or, ex, ed, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    constructor
    · intro h
      have h1 := (Nat.left_le_or.trans_lt h)
      have h2 := (Nat.right_le_or.trans_lt h)
      omega
    · intro ⟨h1, h2⟩
      exact Nat.or_lt_two_pow (by omega) (by omega)
  have w7 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  have lt7 : ∀ x : Binary32, (wAbs x < 0x7f800000#32) ↔ (wAbs x).toNat < 0x7f800000 := fun x => by
    rw [BitVec.lt_def, w7]
  have nanq : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by
    decide
  -- the branches past the kernel
  have other : ∀ x y : Binary32, ¬ ((wAbs y).toNat < (wAbs x).toNat ∧ (wAbs x).toNat < 0x7f800000) →
      cathF x y = if (wAbs x).toNat < 0x7f800000 then
          if wAbs x = wAbs y then ExecFloat.Binary.ofNatBits (0#32).toNat
          else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
        else if wAbs x = 0x7f800000#32 then
          if (wAbs y).toNat < 0x7f800000 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
          else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
        else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
    intro x y h
    unfold cathF
    rw [ite_eq_right (fun h' => h ((test x y).1 (of_decide_eq_true h')))]
    simp only [decide_eq_true_eq, lt7]
  refine ⟨fun x y hx hy hle => ?_, fun x y hx hy => ?_, fun x y hy => ?_, fun x y hn => ?_,
    fun x y hx hy hlt => ?_, fun x y hx hy heq => ?_⟩
  · have fx := (fin_iff_wAbs x).1 hx
    rcases eq_or_lt_of_le hle with e | e
    · have w := (wAbs_cmp hy hx).2.1 e
      rw [other x y (by rw [w]; omega), ite_eq_left fx, ite_eq_left w.symm]
      have hz : F32.val (ExecFloat.Binary.ofNatBits (0#32).toNat : Binary32) = 0 := by
        have : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits 0 : Binary32) = some 0 := by
          decide +kernel
        simpa using ExecFloat.Binary.toReal_of_toRat?_eq_some this
      refine ⟨by decide, ?_⟩
      have hc : cath (F32.val x) (F32.val y) = 0 := by
        rw [cath, ← sq_abs (F32.val y), e, sq_abs, sub_self, Real.sqrt_zero]
      rw [hz, hc]
      exact (F32.roundAt_of_onGrid F32.onGrid_zero).symm
    · have w := (wAbs_cmp hy hx).1 e
      have : cathF x y = ker x y := by
        unfold cathF
        rw [ite_eq_left (decide_eq_true ((test x y).2 ⟨w, fx⟩))]
      rw [this]; exact ker_spec hx hy e
  · have ix := (inf_iff_wAbs x).1 hx
    have fy := (fin_iff_wAbs y).1 hy
    have h7 : (wAbs x).toNat = 0x7f800000 := by rw [ix]; rfl
    rw [other x y (by omega), ite_eq_right (by omega), ite_eq_left ix, ite_eq_left fy]; rfl
  · have iy := (inf_iff_wAbs y).1 hy
    have h7 : (wAbs y).toNat = 0x7f800000 := by rw [iy]; rfl
    rw [other x y (by omega)]
    split_ifs with a b c d
    · exact absurd (h7 ▸ congrArg BitVec.toNat b) (by omega)
    all_goals first | exact nanq | omega
  · have hn' : 0x7f800000 < (wAbs x).toNat ∨ 0x7f800000 < (wAbs y).toNat :=
      hn.imp nan_wAbs nan_wAbs
    have ne7 : 0x7f800000 < (wAbs x).toNat → wAbs x ≠ 0x7f800000#32 := fun h e => by
      rw [e, w7] at h; exact lt_irrefl _ h
    rw [other x y (by omega)]
    split_ifs with a b c d
    · have := congrArg BitVec.toNat b; omega
    · exact nanq
    · have : (wAbs x).toNat = 0x7f800000 := by rw [c]; rfl
      omega
    all_goals exact nanq
  · have fx := (fin_iff_wAbs x).1 hx
    have w := (wAbs_cmp hx hy).1 hlt
    have ne : wAbs x ≠ wAbs y := fun h => by rw [h] at w; exact lt_irrefl _ w
    rw [other x y (by omega), ite_eq_left fx, ite_eq_right ne]; exact nanq
  · have fx := (fin_iff_wAbs x).1 hx
    have w := (wAbs_cmp hx hy).2.1 heq
    rw [other x y (by rw [w]; omega), ite_eq_left fx, ite_eq_left w]
    decide

end Mathri.Special.Cathetus.F32
