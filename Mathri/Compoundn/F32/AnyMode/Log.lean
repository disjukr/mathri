/-
`log2(1 + x)` in any rounding mode `m`, for a finite binary32 `x > -1`, `x ≠ 0`: the reduction of
`Mathri.Compoundn.F32.FastRed` on `X = 1 + x` rounded in `m`,

    log2 X = kt + log2(1 + w),  w = z·R[j] - 1  (`x` itself for `|x| < 2^-20`),

(`redX_spec`), and the polynomial of `Mathri.Pow.F32.AnyMode.Poly` with the weaker bounds of this
reduction (`gC_spec`):

    |g - log2(1 + x)| ≤ 240·2^-53·|log2(1 + x)|   (`logX_spec`)
-/
module

public import Mathri.Pow.F32.AnyMode.Poly
public import Mathri.Compoundn.F32.AnyMode.Red
public import Mathri.Compoundn.F32.FastRed
public import Mathri.F64.Mode
public import Mathri.F64.ModeRound
import Mathri.F32.Class
import Mathri.F32.Directed
import Mathri.F32.Bits
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Cvt
import Mathri.Real.Log2
import Mathri.Log2.Table
import Mathri.Log2.Red
import Mathri.Pow.F32.CR.Fma.FastRed

@[expose] public section

namespace Mathri.Compoundn.F32.Any

open Mathri.IR Mathri.F64 Mathri.Pow.F32.Any Mathri.Pow.F32.Fast Mathri.Compoundn.F32
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd wOff l64TabOK l2TabP_spec l2EntryG_spec l2_red_word f64_word zLo zHi)

set_option exponentiation.threshold 2000

/-! ## The reduction -/

/-- What the reduction gives in any mode. -/
structure InC (L : ℝ) (w kt : Binary64) : Prop where
  fw : Fin64 w
  fk : Fin64 kt
  hw : |val w| ≤ 1 / 256
  wL : |val w| ≤ 112 / 100 * |L|
  L0 : 1 / 2 ^ 150 ≤ |L|
  hL : |L| ≤ 131
  err : |val kt + Real.logb 2 (1 + val w) - L| ≤ 34 / 2 ^ 53 * |L|

/-- `log2(1 + w)` for a `w` next to `w0`. -/
private theorem log_near {w w0 δ : ℝ} (hw : |w0| ≤ 1 / 256) (hδ : |w - w0| ≤ δ)
    (h1 : δ ≤ 1 / 2 ^ 20) :
    |Real.logb 2 (1 + w) - Real.logb 2 (1 + w0)| ≤ 146 / 100 * δ := by
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have p1 : 255 / 256 ≤ 1 + w0 := by linarith only [w1]
  have p2 : 0 < 1 + w0 := by linarith only [p1]
  have d0 := (abs_nonneg _).trans hδ
  have b : |(w - w0) / (1 + w0)| ≤ 1004 / 1000 * δ := by
    rw [abs_div, abs_of_pos p2, div_le_iff₀ p2]
    have := mul_le_mul_of_nonneg_left p1 (by linarith only [d0] : 0 ≤ 1004 / 1000 * δ)
    linarith only [this, hδ, d0]
  have hs : |(w - w0) / (1 + w0)| ≤ 1 / 256 := b.trans (by linarith only [h1])
  have l := Mathri.Real.abs_logb2_one_add_le hs
  have p5 : 0 < 1 + (w - w0) / (1 + w0) := by linarith only [(abs_le.1 hs).1]
  rw [show 1 + w = (1 + w0) * (1 + (w - w0) / (1 + w0)) by field_simp; ring,
    Real.logb_mul p2.ne' p5.ne', add_sub_cancel_left]
  linarith only [l, b, d0]

variable {R Lh Ll : List (BitVec 64)}

set_option maxRecDepth 8000 in
/-- **The reduction in any mode.** -/
theorem redX_spec (nf : Bool) (m : Mode) (hT : l64TabOK R Lh Ll = true) {x : Binary32}
    (fx : F32.Fin32 x) (h : -1 < F32.val x) (x0 : F32.val x ≠ 0) :
    InC (Real.logb 2 (1 + F32.val x)) (wC nf m (fkTab R Lh Ll) x) (ktC m (fkTab R Lh Ll) x) := by
  obtain ⟨fX, X1, X2, Xs, Xb⟩ := xM_spec m fx h
  obtain ⟨-, -, -, hrow⟩ := l2TabP_spec hT
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have K := cnfIn_spec hT fX X1 X2
  obtain ⟨hbl, -, hval⟩ := Mathri.F64.pos_word fX (h0.trans X1)
  obtain ⟨fe, ve⟩ := extM_spec m fx
  have small := small_iff fx
  have tiny := tiny_le fx x0
  have xq : (2 : ℝ) ^ (-20 : ℤ) = 1 / 2 ^ 20 := by norm_num
  unfold wC ktC
  generalize xM m x = X at *
  obtain ⟨b, hb⟩ : ∃ b, b = ExecFloat.Binary.toNatBits X := ⟨_, rfl⟩
  have hbf := word_fin fX
  rw [← hb] at hbl hbf
  obtain ⟨q, j, zw, q1, q2, hj, z1, z2, hq, hi, hzw, -⟩ := l2_red_word b (by omega)
  obtain ⟨r, lh, ll, fR, vR, fh, vh, fl, vl, H⟩ := hrow j hj
  obtain ⟨c1, c2, r0, r1, ⟨nr, gr⟩, -, l1, l2, w1, -, -, -⟩ := l2EntryG_spec H
  have hoff : wOff = 4604484950273206955 := rfl
  have zz : 4602678819172646912 ≤ zw ∧ zw < 4611686018427387904 := by
    clear hbl; constructor <;> omega
  obtain ⟨fz, vz⟩ := f64_word (a := zw) (by omega) (by omega)
  obtain ⟨hlen, tR, -⟩ := fkTab_get (R := R) (Lh := Lh) (Ll := Ll) hj
  have i0 : (((BitVec.ofNat 64 b + wAdd) >>> 45).setWidth 32 &&& 127#32).toNat = j := by
    rw [BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact hi
  have i1 : (jX X).toNat = 2 * j := by
    unfold jX uX ixX; rw [← hb, BitVec.toNat_shiftLeft, i0, Nat.shiftLeft_eq]; omega
  have i2 : (jX X + 1#32).toNat = 2 * j + 1 := by
    rw [BitVec.toNat_add, i1, show (1#32).toNat = 1 from rfl]; omega
  have eR : tab32 (fkTab R Lh Ll) (jX X) = wd R j := by
    rw [tab32_get hlen i1 (by omega)]; unfold wd; rw [tR]
  have eT : tab32 (fkTab R Lh Ll) (jX X + 1#32) = wd Lh j + wd Ll j := by
    rw [tab32_get hlen i2 (by omega), wd_sum hj]
  have ez : zX X = ExecFloat.Binary.ofNatBits zw := by
    unfold zX uX ixX; rw [← hb, hzw]
  -- the program in round-to-nearest
  have n1 : (cnfIn (fkTab R Lh Ll) X).1 =
      ExecFloat.Binary.fma (zX X) (tab32 (fkTab R Lh Ll) (jX X)) (d64 wM1) := rfl
  have n2 : (cnfIn (fkTab R Lh Ll) X).2 =
      (ExecFloat.Binary.ofNatBits (0x4338000000000000#64 + uX X >>> 52).toNat - d64 wK2) +
        tab32 (fkTab R Lh Ll) (jX X + 1#32) := rfl
  rw [eR, ez] at n1
  rw [eT] at n2
  rw [eR, eT, ez]
  have fR' : Fin64 (wd R j) := fR
  have vR' : val (wd R j) = r := vR
  have fh' : Fin64 (wd Lh j) := fh
  have vh' : val (wd Lh j) = lh := vh
  have fl' : Fin64 (wd Ll j) := fl
  have vl' : val (wd Ll j) = ll := vl
  push_cast at l2
  -- `k` and `T`
  obtain ⟨n, hn, en⟩ : ∃ n, n < 4096 ∧
      (0x4338000000000000#64 + uX X >>> 52).toNat = 4843621399236968448 + n := by
    refine ⟨(uX X >>> 52).toNat, ?_, ?_⟩
    · have := (uX X).isLt
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    · have := (uX X).isLt
      rw [BitVec.toNat_add, show (0x4338000000000000#64).toNat = 4843621399236968448 from rfl,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
  rw [en] at n2 ⊢
  have fk : Fin64 (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) =
        6755399441055744 + n := by
    have := val_ofNatBits_normal false 1075 (2251799813685248 + n) (by norm_num) (by norm_num)
      (by omega)
    simp only [Bool.false_eq_true, ite_false, zero_add] at this
    rw [show 1075 * 2 ^ 52 + (2251799813685248 + n) = 4843621399236968448 + n by ring] at this
    refine ⟨this.1, this.2.trans ?_⟩
    norm_num; ring
  set K0 : Binary64 := ExecFloat.Binary.ofNatBits (4843621399236968448 + n)
  have fC : Fin64 (d64 wK2) ∧ val (d64 wK2) = 6755399441056768 := by
    have := of_decodes (w := wK2) (q := 6755399441056768) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have ek : val K0 - val (d64 wK2) = ((n : ℤ) - 1024 : ℤ) := by
    rw [fk.2, fC.2]; push_cast; ring
  have hk : |(((n : ℤ) - 1024 : ℤ) : ℝ)| ≤ 4096 := by
    have a : |(n : ℤ) - 1024| ≤ 4096 := by rw [abs_le]; constructor <;> omega
    rw [← Int.cast_abs]; exact_mod_cast a
  have gk : OnGrid (((n : ℤ) - 1024 : ℤ) : ℝ) := by
    have a : |(n : ℤ) - 1024| < 2 ^ 53 := by rw [abs_lt]; constructor <;> omega
    have := onGrid_of_int ((n : ℤ) - 1024) 0 a (by norm_num)
    rwa [zpow_zero, mul_one] at this
  have big : |val K0 - val (d64 wK2)| ≤ 2 ^ (1023 : ℤ) := by
    rw [ek]; exact hk.trans (by norm_num)
  obtain ⟨fA, vA⟩ := subM_exact m fk.1 fC.1 big (by rw [ek]; exact gk)
  have fAn := sub_fin fk.1 fC.1 big
  have vAn : val (K0 - d64 wK2) = val K0 - val (d64 wK2) :=
    sub_exact fAn (by rw [ek]; exact gk)
  obtain ⟨fT, -, -⟩ := rn_add (A := 52 / 100) (B := 1 / 2 ^ 43) fh' fl' (by rw [vh']; exact l1)
    (by rw [vl']; exact l2) (by norm_num)
  have bT : |val (wd Lh j + wd Ll j)| ≤ 1 := by
    obtain ⟨-, e, -⟩ := rn_add (A := 52 / 100) (B := 1 / 2 ^ 43) fh' fl' (by rw [vh']; exact l1)
      (by rw [vl']; exact l2) (by norm_num)
    have e := weaken_η e
    rw [vh', vl'] at e
    have a := abs_le_of_sub e
    have s : |(lh : ℝ) + ll| ≤ 53 / 100 := (abs_add_le _ _).trans (by linarith only [l1, l2])
    linarith only [a, s]
  set T : Binary64 := wd Lh j + wd Ll j
  change val (sub64M m K0 (d64 wK2)) = _ at vA
  change Fin64 (sub64M m K0 (d64 wK2)) at fA
  have vAA : val (sub64M m K0 (d64 wK2)) = val (K0 - d64 wK2) := vA.trans vAn.symm
  have sb : |val (K0 - d64 wK2) + val T| ≤ 4097 := by
    refine (abs_add_le _ _).trans ?_
    rw [vAn, ek]; linarith only [hk, bT]
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have hη : (η : ℝ) ≤ 1 / 2 ^ 300 := eta_small.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fm, em⟩ := addM_err m fA fT (by rw [vAA]; exact sb.trans (by norm_num))
  change Fin64 (add64M m (sub64M m K0 (d64 wK2)) T) at fm
  change |val (add64M m (sub64M m K0 (d64 wK2)) T) -
    (val (sub64M m K0 (d64 wK2)) + val T)| ≤ _ at em
  rw [vAA] at em
  have en' : |val (K0 - d64 wK2 + T) - (val (K0 - d64 wK2) + val T)| ≤ u * |val (K0 - d64 wK2) +
      val T| + η := by
    obtain ⟨-, e, -⟩ := rn_add (A := 4096) (B := 1) fAn fT (by rw [vAn, ek]; exact hk) bT
      (by norm_num)
    exact e
  have ktm : |val (add64M m (sub64M m K0 (d64 wK2)) T) - val (cnfIn (fkTab R Lh Ll) X).2| ≤
      4 / 2 ^ 53 * |val (cnfIn (fkTab R Lh Ll) X).2| + 4 / 2 ^ 300 := by
    rw [n2]
    have s0 := abs_nonneg (val (K0 - d64 wK2) + val T)
    have s1 : |val (K0 - d64 wK2) + val T| ≤ 101 / 100 * |val (K0 - d64 wK2 + T)| + 2 * η := by
      have a := abs_sub_abs_le_abs_sub (val (K0 - d64 wK2) + val T) (val (K0 - d64 wK2 + T))
      rw [abs_sub_comm (val (K0 - d64 wK2) + val T)] at a
      rw [hu] at en'
      norm_num at en' ⊢
      linarith only [a, en', s0]
    have t := abs_sub_le (val (add64M m (sub64M m K0 (d64 wK2)) T))
      (val (K0 - d64 wK2) + val T) (val (K0 - d64 wK2 + T))
    rw [abs_sub_comm (val (K0 - d64 wK2) + val T)] at t
    have a0 := abs_nonneg (val (K0 - d64 wK2 + T))
    rw [hu] at em en'
    norm_num at em en' s1 hη ⊢
    linarith only [t, em, en', s1, hη, a0]
  -- `z` and `w`
  have d1 : (zLo j : ℝ) ≤ val (ExecFloat.Binary.ofNatBits zw : Binary64) := by
    rw [vz, zLo, ← Mathri.Log2.wordAbs_eq]
    rcases Nat.lt_or_eq_of_le z1 with g | g
    · exact (F64.wordAbs_lt (by omega) g).le
    · rw [g]
  have d2 : val (ExecFloat.Binary.ofNatBits zw : Binary64) ≤ (zHi j : ℝ) := by
    rw [vz, zHi, ← Mathri.Log2.wordAbs_eq]; exact (F64.wordAbs_lt (by omega) z2).le
  have hw := w1 _ d1 d2
  have hwv : |val (ExecFloat.Binary.ofNatBits zw : Binary64) * val (wd R j) - 1| ≤ 1 / 256 := by
    rw [vR']; exact hw
  have W := wzM_spec nf m (zw := zw) (R := wd R j) (nr := nr) (le_trans (by norm_num) zz.1)
    (zz.2.trans_le (by norm_num)) fR' (by rw [vR']; exact gr) (by rw [vR']; exact r0)
    (by rw [vR']; exact r1) hwv
  dsimp only at W
  have wn : |val (cnfIn (fkTab R Lh Ll) X).1 -
      (val (ExecFloat.Binary.ofNatBits zw : Binary64) * val (wd R j) - 1)| ≤
      1 / 2 ^ 53 * |val (ExecFloat.Binary.ofNatBits zw : Binary64) * val (wd R j) - 1| + η := by
    have er : val (ExecFloat.Binary.ofNatBits zw : Binary64) * val (wd R j) + val (d64 wM1) =
        val (ExecFloat.Binary.ofNatBits zw : Binary64) * val (wd R j) - 1 := by
      have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
      rw [show val (d64 wM1) = ((-1 : ℚ) : ℝ) from this.2]; push_cast; ring
    have fM : Fin64 (d64 wM1) := (of_decodes (w := wM1) (q := -1) (by decide +kernel)).1
    have fw := fma_fin fz fR' fM (by rw [er]; exact hwv.trans (by norm_num))
    have vw := fma_val fw
    rw [er] at vw
    rw [n1, vw, ← hu]
    exact roundAt_err _
  generalize wzM nf m (ExecFloat.Binary.ofNatBits zw : Binary64) (wd R j) = wm at *
  generalize add64M m (sub64M m K0 (d64 wK2)) T = km at *
  generalize val (ExecFloat.Binary.ofNatBits zw : Binary64) * val (wd R j) - 1 = w0 at *
  obtain ⟨p1, p2⟩ : 0 < 1 + F32.val x ∧ F32.val x ≤ 2 ^ (128 : ℤ) := by
    refine ⟨by linarith only [h], ?_⟩
    exact (le_abs_self _).trans ((F32.abs_val_lt x fx).le.trans (by norm_num))
  have L131 : |Real.logb 2 (1 + F32.val x)| ≤ 131 := by
    have a : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 + F32.val x := above fx h
    have g1 := (Real.le_logb_iff_rpow_le (b := 2) (x := -30) (by norm_num) p1).2 (by
      rw [show (-30 : ℝ) = ((-30 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; exact a)
    have g2 := (Real.logb_le_iff_le_rpow (b := 2) (y := 129) (by norm_num) p1).2 (by
      rw [show (129 : ℝ) = ((129 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      have : (1 : ℝ) + 2 ^ (128 : ℤ) ≤ 2 ^ (129 : ℤ) := by norm_num
      linarith only [p2, this])
    rw [abs_le]; constructor <;> linarith only [g1, g2]
  have tail : (4 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 150) := by norm_num
  by_cases hsm : decide (ExecFloat.Binary.abs x < P0 0x35800000) = true
  · -- `w = x`
    have g := small.1 hsm
    rw [xq] at g
    rw [ite_eq_left hsm]
    obtain ⟨-, vk⟩ := K.2 (Xs g.le)
    rw [vk, sub_zero, abs_zero, mul_zero, zero_add] at ktm
    obtain ⟨m1, -, m3, -⟩ := fk_near (X := 1 + F32.val x) (w := F32.val x) (kt := 0)
      (δ := 1 / 2 ^ 149) rfl rfl (g.le.trans (by norm_num)) (le_trans (le_of_eq (by norm_num)) tiny)
    have L0 : 1 / 2 ^ 150 ≤ |Real.logb 2 (1 + F32.val x)| := le_trans (by norm_num) m3
    refine ⟨fe, fm, by rw [ve]; exact g.le.trans (by norm_num), ?_, L0, L131, ?_⟩
    · rw [ve]; linarith only [m1, abs_nonneg (Real.logb 2 (1 + F32.val x))]
    · rw [ve, add_sub_cancel_right]
      have := mul_le_mul_of_nonneg_left L0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      have l0 := abs_nonneg (Real.logb 2 (1 + F32.val x))
      linarith only [ktm, tail, this, l0]
  rw [ite_eq_right hsm]
  have big : 1 / 2 ^ 20 ≤ |F32.val x| := by
    rw [← xq]; exact le_of_not_gt fun c => hsm (small.2 c)
  obtain ⟨X30, Lx⟩ := Xb big
  have I := K.1 X30
  obtain ⟨wf, wb, we⟩ := W
  have wL := I.wL
  have err := I.err
  have hw256 := I.hw
  generalize (cnfIn (fkTab R Lh Ll) X).1 = wN at *
  generalize (cnfIn (fkTab R Lh Ll) X).2 = kN at *
  -- `|x| ≤ |log2(1 + x)|·(..)`
  have L21 : 1 / 2 ^ 21 ≤ |Real.logb 2 (1 + F32.val x)| := by
    have c : 1 + 1 / 2 ^ 20 ≤ 1 + F32.val x ∨ 1 + F32.val x ≤ 1 - 1 / 2 ^ 20 := by
      rcases abs_cases (F32.val x) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at big
      · exact .inl (by linarith only [big])
      · exact .inr (by linarith only [big])
    have small1 : |(1 : ℝ) / 2 ^ 20| ≤ 1 / 256 := by
      rw [abs_of_pos (by positivity)]; norm_num
    rcases c with c | c
    · have a := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) c
      have d := Mathri.Real.logb2_near (z := 1 + 1 / 2 ^ 20) (by norm_num) (by norm_num)
      rw [add_sub_cancel_left, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 20)] at d
      have e : 0 ≤ Real.logb 2 (1 + 1 / 2 ^ 20) :=
        Real.logb_nonneg (by norm_num) (by norm_num)
      rw [abs_of_nonneg e] at d
      rw [abs_of_nonneg (e.trans a)]
      norm_num at a d ⊢
      linarith only [a, d]
    · have a := Real.logb_le_logb_of_le (b := 2) (by norm_num) p1 c
      have d := Mathri.Real.logb2_near (z := 1 - 1 / 2 ^ 20) (by norm_num) (by norm_num)
      rw [show (1 : ℝ) - 1 / 2 ^ 20 - 1 = -(1 / 2 ^ 20) by ring, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 20)] at d
      have e : Real.logb 2 (1 - 1 / 2 ^ 20) ≤ 0 :=
        (Real.logb_nonpos_iff (by norm_num) (by norm_num)).2 (by norm_num)
      rw [abs_of_nonpos e] at d
      rw [abs_of_nonpos (a.trans e)]
      norm_num at a d ⊢
      linarith only [a, d]
  generalize Real.logb 2 (1 + F32.val x) = L at *
  generalize Real.logb 2 (val X) = V at *
  have L0 := abs_nonneg L
  have V1 : |V| ≤ 1001 / 1000 * |L| := by
    have a := abs_le_of_sub Lx
    linarith only [a, L0]
  have V0 := abs_nonneg V
  have w0L : |w0| ≤ 1102 / 1000 * |V| := by
    have a := abs_sub_abs_le_abs_sub w0 (val wN)
    rw [abs_sub_comm] at a
    have hη' : (η : ℝ) ≤ 1 / 2 ^ 80 * |V| := by
      have v21 : 1 / 2 ^ 22 ≤ |V| := by
        have a := abs_sub_abs_le_abs_sub L V
        rw [abs_sub_comm] at a
        norm_num at Lx L21 a ⊢
        linarith only [a, Lx, L21]
      refine hη.trans (le_trans ?_ (mul_le_mul_of_nonneg_left v21 (by positivity)))
      norm_num
    have w00 := abs_nonneg w0
    norm_num at a wn hη' ⊢
    linarith only [a, wn, wL, hη', w00, V0]
  have big71 : (1 : ℝ) / 2 ^ 72 ≤ 1 / 2 ^ 51 * |L| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left L21 (by positivity))
    norm_num
  have hη80 : (η : ℝ) ≤ 1 / 2 ^ 80 * |L| := by
    refine hη.trans (le_trans ?_ (mul_le_mul_of_nonneg_left L21 (by positivity)))
    norm_num
  have dw : |val wm - val wN| ≤ 9 / 2 ^ 53 * |L| := by
    have t := abs_sub_le (val wm) w0 (val wN)
    rw [abs_sub_comm w0] at t
    have w00 := abs_nonneg w0
    generalize (η : ℝ) = e at wn hη80
    linarith only [t, we, wn, big71, hη80, w0L, V1, w00, L0]
  have lw := log_near (w := val wm) hw256 dw (by
    norm_num at L131 ⊢
    linarith only [L131])
  have bkn : |val kN| ≤ 27 / 10 * |L| := by
    have a := abs_le_of_sub err
    have b := abs_sub (val kN + Real.logb 2 (1 + val wN)) (Real.logb 2 (1 + val wN))
    rw [add_sub_cancel_right] at b
    have c := Mathri.Real.abs_logb2_one_add_le hw256
    norm_num at a ⊢
    linarith only [a, b, c, wL, V1, V0, L0]
  have dk : |val km - val kN| ≤ 11 / 2 ^ 53 * |L| := by
    refine ktm.trans ?_
    have c : (4 : ℝ) / 2 ^ 300 ≤ 1 / 100 / 2 ^ 53 * |L| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left L21 (by positivity))
      norm_num
    norm_num at c ⊢
    linarith only [c, bkn, L0]
  have wL' : |val wm| ≤ 112 / 100 * |L| := by
    have a := abs_le_of_sub dw
    norm_num at a ⊢
    linarith only [a, wL, V1, L0]
  refine ⟨wf, fm, wb, wL', le_trans (by norm_num) L21, L131, ?_⟩
  have t1 := abs_add_le (val km - val kN)
    (Real.logb 2 (1 + val wm) - Real.logb 2 (1 + val wN))
  have t2 := abs_add_le (val km - val kN + (Real.logb 2 (1 + val wm) - Real.logb 2 (1 + val wN)))
    (val kN + Real.logb 2 (1 + val wN) - V)
  have t3 := abs_add_le (val km - val kN + (Real.logb 2 (1 + val wm) - Real.logb 2 (1 + val wN)) +
    (val kN + Real.logb 2 (1 + val wN) - V)) (V - L)
  rw [show val km - val kN + (Real.logb 2 (1 + val wm) - Real.logb 2 (1 + val wN)) +
    (val kN + Real.logb 2 (1 + val wN) - V) + (V - L) =
    val km + Real.logb 2 (1 + val wm) - L by ring] at t3
  norm_num at t1 t2 t3 lw dk err Lx V1 ⊢
  linarith only [t1, t2, t3, lw, dk, err, Lx, V1, L0]

end Mathri.Compoundn.F32.Any
