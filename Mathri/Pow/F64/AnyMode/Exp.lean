/-
The exponential of the binary64 powers in any rounding mode: `h + l` within
`15.1·2^-53·|tl| + 0.92·2^-60` of `2^X`, relatively, for `X` near `y·L` (`ker_spec`).
-/
module

public import Mathri.Pow.F64.AnyMode.Log
public import Mathri.Pow.F64.AnyMode.Bracket
import Mathri.Pow.F64.AnyMode.Parts
public import Mathri.Pow.F64.CR.FastKer
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data
public import Mathri.F64.ModeNear
import Mathri.Pow.F64.CR.FastPoly
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (InL fE fE_spec LN_spec fsExp fsT fsTt fsT_spec or_zero ite_zero fs_lt wLN
    wE2 wE3
  wE4 wE5 w1)
open Mathri.Exp2 (tabW)

set_option exponentiation.threshold 2000

/-! ## The kernel -/

/-- What the kernel gives for `2^X`: `h + l` within `15.1·2^-53·|tl| + 0.92·2^-60` of it,
relatively. -/
structure KerOK (X : ℝ) (h l tl : Binary64) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  ft : Fin64 tl
  tl_le : |val tl| ≤ 1 / 64
  X_le : |X| ≤ 897
  err : |val h + val l - (2 : ℝ) ^ X| ≤
    (151 / 10 / 2 ^ 53 * |val tl| + 92 / 100 / 2 ^ 60) * (2 : ℝ) ^ X
  l_le : |val l| ≤ (2 : ℝ) ^ X / 2 ^ 49

/-! ## The whole kernel -/

/-- The table of the kernel. -/
def E256 : List (BitVec 64) := fsExp Mathri.Exp2.F64.P0.Data.T256

/-- The range test is that of the fast path. -/
private theorem range_iff (th tl : Binary64) :
    kRange th tl → Mathri.Pow.F64.Fs.fsRangeW wThA wTlA th tl = true := by
  intro h
  unfold kRange at h
  unfold Mathri.Pow.F64.Fs.fsRangeW
  simp only [decide_eq_true_eq]
  exact h

private theorem consts : wordAbs wThA.toNat = 896 ∧ wordAbs wTlA.toNat = 1 / 64 := by
  rw [show wThA.toNat = 1032 * 2 ^ 52 + 3 * 2 ^ 50 from rfl,
    show wTlA.toNat = 1017 * 2 ^ 52 from rfl]
  unfold wordAbs
  norm_num

/-- **The kernel**: `h + l` of `2^X` for `X` near `y·L`, when the range test passes. -/
theorem ker_spec (md : Mode) {y r s0 ll : Binary64} {L X : ℝ} (H : InLm L r s0 ll) (fy : Fin64 y)
    (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64) (hX : |X - val y * L| ≤ 1 / 2 ^ 90)
    (hr : kRange (kTh md y r s0) (kTl md y r s0 ll)) :
    KerOK X (kH E256 md y r s0 ll) (kL E256 md y r s0 ll) (kTl md y r s0 ll) := by
  have LG := log_spec md H
  obtain ⟨fsh, flo, fm, s1, s2, lle, lerr, sqle, m2n⟩ := LG
  have hE : Mathri.Exp2.p0TabOK Mathri.Exp2.F64.P0.Data.T256 = true :=
      Mathri.Exp2.F64.P0.Data.tab256OK
  have hE' := Mathri.Pow.F64.CR.DdData.expOK
  have a0 := abs_nonneg (val y)
  -- `th`, and the error of the product
  have ash : |val y * val (lSh md r s0)| ≤ 2 ^ 75 :=
    (pm y2 s2).trans (by norm_num)
  have alo : |val (lLo md r s0 ll)| ≤ 9 := lle.trans (by linarith only [s2])
  have alop : |val y * val (lLo md r s0 ll)| ≤ 2 ^ 68 := (pm y2 alo).trans (by norm_num)
  obtain ⟨fth, eth⟩ := mulM_err md fy fsh (ash.trans (by norm_num))
  have vth := (mulM_spec md fy fsh (ash.trans (by norm_num))).2
  change Fin64 (kTh md y r s0) at fth
  change |val (kTh md y r s0) - _| ≤ _ at eth
  change val (kTh md y r s0) = _ at vth
  have eth' : |val (kTh md y r s0) - val y * val (lSh md r s0)| ≤
      1 / 4503599627370496 * |val y * val (lSh md r s0)| + 1 / 2 ^ 1060 :=
    eth.trans (add_le_add (le_of_eq (by rw [u]; norm_num)) (by rw [η]; norm_num))
  have bth : |val (kTh md y r s0)| ≤ 2 ^ 76 := by
    have := abs_le_of_sub eth'; linarith only [this, ash]
  have big1 : |val y * val (lSh md r s0) + val (-kTh md y r s0)| ≤ 2 ^ (1023 : ℤ) := by
    rw [val_neg fth]
    have := abs_add_le (val y * val (lSh md r s0)) (-val (kTh md y r s0))
    rw [abs_neg] at this
    exact this.trans ((add_le_add ash bth).trans (by norm_num))
  obtain ⟨fe, ve⟩ := fmaM_val md fy fsh (neg_fin fth) big1
  set e := ExecFloat.Binary.fma y (lSh md r s0) (-(kTh md y r s0)) md with he
  have gE : OnGrid (val y * val (lSh md r s0) - val (kTh md y r s0)) := by
    have gp := mul_err_onGridM md (onGrid_val fy) (onGrid_val fsh) (Ea := -70) (Eb := -62)
      (by rw [zpow_neg, ← one_div]; exact y1) (by rw [zpow_neg, ← one_div]; exact s1) (by norm_num)
    have := onGrid_neg gp
    rw [neg_sub, ← vth] at this
    exact this
  have ee : val e = val y * val (lSh md r s0) - val (kTh md y r s0) := by
    rw [ve, val_neg fth, ← sub_eq_add_neg]; exact roundAtM_of_onGrid md gE
  have be : |val e| ≤ 1 / 4503599627370496 * |val y * val (lSh md r s0)| + 1 / 2 ^ 1060 := by
    rw [ee, abs_sub_comm]; exact eth'
  have be' : |val e| ≤ 2 ^ 24 := by linarith only [be, ash]
  have big2 : |val y * val (lLo md r s0 ll) + val e| ≤ 2 ^ (1023 : ℤ) :=
    (abs_add_le _ _).trans ((add_le_add alop be').trans (by norm_num))
  obtain ⟨ftl, vtl⟩ := fmaM_val md fy flo fe big2
  change Fin64 (kTl md y r s0 ll) at ftl
  change val (kTl md y r s0 ll) = _ at vtl
  have etl : |val (kTl md y r s0 ll) - (val y * val (lLo md r s0 ll) + val e)| ≤
      1 / 4503599627370496 * |val y * val (lLo md r s0 ll) + val e| + 1 / 2 ^ 1060 := by
    rw [vtl]; exact rnd' md _
  -- the range
  obtain ⟨c896, c64⟩ := consts
  obtain ⟨⟨-, rth⟩, -, rtl⟩ := Mathri.Pow.F64.Fs.fsRangeW_spec (a := wThA) (b := wTlA)
    (by decide) (by decide) (by decide) (by decide) (range_iff _ _ hr)
  rw [c896] at rth
  rw [c64] at rtl
  have aysh : |val y * val (lSh md r s0)| ≤ 897 := by
    have a := abs_sub (val (kTh md y r s0)) (val (kTh md y r s0) - val y * val (lSh md r s0))
    rw [sub_sub_cancel] at a
    linarith only [a, eth', rth]
  have be2 : |val e| ≤ 1 / 2 ^ 42 := by linarith only [be, aysh]
  have t0 := abs_nonneg (val (kTl md y r s0 ll))
  have aylo : |val y * val (lLo md r s0 ll)| ≤ 1001 / 1000 * |val (kTl md y r s0 ll)| +
      1 / 2 ^ 41 := by
    have a := abs_sub (val (kTl md y r s0 ll)) (val (kTl md y r s0 ll) -
      (val y * val (lLo md r s0 ll) + val e))
    rw [sub_sub_cancel] at a
    have b := abs_sub (val y * val (lLo md r s0 ll) + val e) (val e)
    rw [add_sub_cancel_right] at b
    linarith only [a, b, etl, be2, t0]
  have ay7 : |val y * val (lLo md r s0 ll)| ≤ 8 := by linarith only [aylo, rtl]
  -- `δ`
  have δ : |X - val (kTh md y r s0) - val (kTl md y r s0 ll)| ≤
      12 / 2 ^ 53 * |val (kTl md y r s0 ll)| + 1 / 2 ^ 67 := by
    have m1 : |val y * (val (lSh md r s0) + val (lLo md r s0 ll) - L)| ≤
        86 / 10 / 2 ^ 53 * |val y * val (lLo md r s0 ll)| + 35 / 10 / 2 ^ 79 * |val y * val (lSh md
            r s0)| := by
      have h : |val (lSh md r s0) + val (lLo md r s0 ll) - L| ≤
          86 / 10 / 2 ^ 53 * |val (lLo md r s0 ll)| + 35 / 10 / 2 ^ 79 * |val (lSh md r s0)| := by
        have := abs_nonneg (val (lSh md r s0))
        have := abs_nonneg (val (lLo md r s0 ll))
        linarith only [lerr, sqle, this, ‹0 ≤ |val (lSh md r s0)|›]
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h a0).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul]; ring
    have p : X - val (kTh md y r s0) - val (kTl md y r s0 ll) = (X - val y * L) -
        val y * (val (lSh md r s0) + val (lLo md r s0 ll) - L) +
        ((val y * val (lLo md r s0 ll) + val e) - val (kTl md y r s0 ll)) := by rw [ee]; ring
    rw [p]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    have q : |val y * val (lLo md r s0 ll) + val e| ≤
        1001 / 1000 * |val (kTl md y r s0 ll)| + 1 / 2 ^ 40 := by
      linarith only [abs_add_le (val y * val (lLo md r s0 ll)) (val e), aylo, be2]
    rw [abs_sub_comm] at etl
    linarith only [hX, m1, etl, q, aylo, aysh, t0]
  -- `N`
  have v256 : Fin64 (d64 w256) ∧ val (d64 w256) = 256 := by
    have := of_decodes (w := w256) (q := 256) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have g256 : OnGrid (val y * val (d64 w256)) := by
    obtain ⟨a, b, hab, ha, hb⟩ := onGrid_val fy
    exact ⟨a, b + 8, by rw [v256.2, hab, zpow_add₀ (by norm_num)]; norm_num; ring, ha, by omega⟩
  have b256 : |val y * val (d64 w256)| ≤ 2 ^ 72 := by
    rw [v256.2]
    exact (pm y2 (by norm_num : |(256 : ℝ)| ≤ 256)).trans (by norm_num)
  obtain ⟨fy2, vy2⟩ := mulM_exact md fy v256.1 (b256.trans (by norm_num)) g256
  set y256 := ExecFloat.Binary.mul y (d64 w256) md with hy256
  rw [v256.2] at vy2
  have fm' : Fin64 (kM md r s0) := fm
  have m2e : |val y * val (kM md r s0) - (val (kTh md y r s0) + val (kTl md y r s0 ll))| ≤
      23 / 10000 * |val (kTl md y r s0 ll)| + 1 / 2 ^ 17 := by
    have h : |val y * (val (kM md r s0) - (val (lSh md r s0) + val (lLo md r s0 ll)))| ≤
        22 / 10000 * |val y * val (lLo md r s0 ll)| + |val y * val (lSh md r s0)| / 2 ^ 28 := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left m2n a0).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul]; ring
    have id : val y * val (kM md r s0) - (val (kTh md y r s0) + val (kTl md y r s0 ll)) =
        val y * (val (kM md r s0) - (val (lSh md r s0) + val (lLo md r s0 ll))) +
        ((val y * val (lLo md r s0 ll) + val e) - val (kTl md y r s0 ll)) := by rw [ee]; ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    have q : |val y * val (lLo md r s0 ll) + val e| ≤ 9 := by
      linarith only [abs_add_le (val y * val (lLo md r s0 ll)) (val e), ay7, be2]
    rw [abs_sub_comm] at etl
    linarith only [h, etl, q, aylo, aysh, t0]
  have aym : |val y * val (kM md r s0)| ≤ 89602 / 100 := by
    have a := abs_sub (val (kTh md y r s0) + val (kTl md y r s0 ll))
      (val (kTh md y r s0) + val (kTl md y r s0 ll) - val y * val (kM md r s0))
    rw [sub_sub_cancel] at a
    have b := abs_add_le (val (kTh md y r s0)) (val (kTl md y r s0 ll))
    rw [abs_sub_comm] at m2e
    linarith only [a, b, m2e, rth, rtl]
  have p256 : val y256 * val (kM md r s0) = 256 * (val y * val (kM md r s0)) := by rw [vy2]; ring
  have hp : |val y256 * val (kM md r s0)| ≤ 2 ^ 35 - 1 := by
    rw [p256, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    linarith only [aym]
  obtain ⟨fS, vS⟩ := wSh36_val
  have bV : |val y256 * val (kM md r s0) + val (ExecFloat.Binary.ofNatBits wSh36 : Binary64)| ≤
      2 ^ (1023 : ℤ) := by
    rw [vS]
    refine (abs_add_le _ _).trans ((add_le_add hp (le_of_eq (abs_of_pos (by norm_num)))).trans ?_)
    norm_num
  obtain ⟨fV, vV⟩ := fmaM_val md fy2 fm' fS bV
  change Fin64 (kV md y r s0) at fV
  change val (kV md y r s0) = _ at vV
  rw [vS] at vV
  obtain ⟨K, hK, fK, vK, nK, -⟩ := near36_spec md fV hp vV
  rw [p256] at nK
  have nK' : |(K : ℝ) / 256 - val y * val (kM md r s0)| ≤ 1 / 512 + 1 / 2 ^ 24 := by
    rw [show (K : ℝ) / 256 - val y * val (kM md r s0) =
      ((K : ℝ) - 256 * (val y * val (kM md r s0))) / 256 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 256), div_le_iff₀ (by norm_num)]
    exact nK.trans (by norm_num)
  have hKb : |K| ≤ 261376 := by
    have a := abs_sub_abs_le_abs_sub ((K : ℝ) / 256) (val y * val (kM md r s0))
    have : |(K : ℝ) / 256| ≤ 897 := by linarith only [a, nK', aym]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), div_le_iff₀ (by norm_num)] at this
    have : |(K : ℝ)| ≤ 261376 := by
      have h : |(K : ℝ)| ≤ 897 * 256 := this
      have h2 : |(K : ℝ) - 256 * (val y * val (kM md r s0))| ≤ 1 := nK.trans (by norm_num)
      have h3 := abs_sub_abs_le_abs_sub (K : ℝ) (256 * (val y * val (kM md r s0)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at h3
      linarith only [h2, h3, aym]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  -- `n/256` and `rr`
  have v8 : Fin64 (d64 wI256) ∧ val (d64 wI256) = 1 / 256 := by
    have := of_decodes (w := wI256) (q := 1 / 256) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have gK : OnGrid ((K : ℝ) * (1 / 256)) := by
    have := onGrid_of_int K (-8) (lt_of_le_of_lt hKb (by norm_num)) (by norm_num)
    rwa [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num] at this
  have bK : |(K : ℝ) / 256| ≤ 1022 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), div_le_iff₀ (by norm_num),
        ← Int.cast_abs]
    exact (show ((|K| : ℤ) : ℝ) ≤ 261376 by exact_mod_cast hKb).trans (by norm_num)
  have ek : kKd md y r s0 = ExecFloat.Binary.mul (near36K md (kV md y r s0)) (d64 wI256) md := rfl
  obtain ⟨fkd, vkd⟩ := mulM_exact md fK v8.1 (by
    rw [vK, v8.2, mul_one_div]; exact bK.trans (by norm_num)) (by rw [vK, v8.2]; exact gK)
  rw [← ek, vK, v8.2, mul_one_div] at vkd
  rw [← ek] at fkd
  obtain ⟨frr, err⟩ := subM_err md fth fkd (by
    rw [vkd]
    exact (abs_sub _ _).trans ((add_le_add bth bK).trans (by norm_num)))
  change Fin64 (kRr md y r s0) at frr
  change |val (kRr md y r s0) - _| ≤ _ at err
  rw [vkd] at err
  have err' : |val (kRr md y r s0) - (val (kTh md y r s0) - (K : ℝ) / 256)| ≤
      1 / 4503599627370496 * |val (kTh md y r s0) - (K : ℝ) / 256| + 1 / 2 ^ 200 :=
    err.trans (add_le_add (le_of_eq (by rw [u]; norm_num)) (by rw [η]; norm_num))
  have hρ : |val (kTh md y r s0) - (K : ℝ) / 256 + val (kTl md y r s0 ll)| ≤ 1998 / 1000000 := by
    have id : val (kTh md y r s0) - (K : ℝ) / 256 + val (kTl md y r s0 ll) =
        -((val y * val (kM md r s0) - (val (kTh md y r s0) + val (kTl md y r s0 ll)))) -
          ((K : ℝ) / 256 - val y * val (kM md r s0)) := by ring
    rw [id]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [m2e, nK', rtl]
  -- the table
  have eW : ((kW md y r s0).toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32 := hK
  obtain ⟨v, v1, v2, v3⟩ := word_of hKb eW
  have eT : kT E256 md y r s0 = fsT E256 v := by
    unfold kT fsT kJ
    simp only [v2, v3]
  have eTt : kTt E256 md y r s0 = fsTt E256 v := by
    unfold kTt fsTt kJ
    simp only [v3]
  obtain ⟨fT, fTt, T0, T1, Tt1, tab⟩ := fsT_spec hE hE' hKb v1
  have eQ : kQ E256 md y r s0 ll = kq md (kRr md y r s0) (kTl md y r s0 ll) (kTt E256 md y r s0) :=
      rfl
  change Fin64 (fsT E256 v) at fT
  change Fin64 (fsTt E256 v) at fTt
  change 0 < val (fsT E256 v) at T0
  change val (fsT E256 v) ≤ 2 ^ (1022 : ℤ) at T1
  change |val (fsTt E256 v)| ≤ 1 / 2 ^ 53 at Tt1
  change |val (fsT E256 v) * (1 + val (fsTt E256 v)) - (2 : ℝ) ^ ((K : ℝ) / 256)| ≤
    val (fsT E256 v) / 2 ^ 89 at tab
  rw [← eT] at fT T0 T1 tab
  rw [← eTt] at fTt Tt1 tab
  set τ := X - (K : ℝ) / 256 with hτd
  have hτ : |τ - (val (kTh md y r s0) - (K : ℝ) / 256 + val (kTl md y r s0 ll))| ≤
      12 / 2 ^ 53 * |val (kTl md y r s0 ll)| + 1 / 2 ^ 67 := by
    rw [show τ - (val (kTh md y r s0) - (K : ℝ) / 256 + val (kTl md y r s0 ll)) =
      X - val (kTh md y r s0) - val (kTl md y r s0 ll) by rw [hτd]; ring]
    exact δ
  have τb : |τ| ≤ 1 / 500 := by
    have := abs_le_of_sub hτ
    linarith only [this, hρ, rtl]
  have tl64 : |val (kTl md y r s0 ll)| ≤ 1 / 64 := rtl.le
  obtain ⟨fq, q1, q2⟩ := kq_spec md frr ftl fTt err' hρ tl64 Tt1 hτ
  rw [← eQ] at fq q1 q2
  have XK : X = (K : ℝ) / 256 + τ := by rw [hτd]; ring
  have Xb : |X| ≤ 897 := by
    have a := abs_add_le (val (kTh md y r s0) + val (kTl md y r s0 ll))
      (X - val (kTh md y r s0) - val (kTl md y r s0 ll))
    rw [show val (kTh md y r s0) + val (kTl md y r s0 ll) +
      (X - val (kTh md y r s0) - val (kTl md y r s0 ll)) = X by ring] at a
    have b := abs_add_le (val (kTh md y r s0)) (val (kTl md y r s0 ll))
    linarith only [a, b, δ, rth, rtl]
  have TN := entry_size (kT E256 md y r s0) (kTt E256 md y r s0) K T0 tab Tt1 (by
    have := abs_sub X τ
    rw [show X - τ = (K : ℝ) / 256 by rw [hτd]; ring] at this
    linarith only [this, Xb, τb])
  have T900 : (1 : ℝ) / 2 ^ 900 ≤ val (kT E256 md y r s0) := by
    have := TN.1
    rwa [zpow_neg, ← one_div] at this
  set κ := 15 / 2 ^ 53 * |val (kTl md y r s0 ll)| + 9 / 10 / 2 ^ 60 with hκ
  obtain ⟨fh, fl, herr, hl⟩ := two_part md (N := (K : ℝ) / 256) (τ := τ) (κ := κ) (X :=
      X) fT fq T900
    TN.2 q1 Tt1 tab q2 τb XK
  refine ⟨fh, fl, ftl, tl64, Xb, herr.trans ?_, hl⟩
  refine mul_le_mul_of_nonneg_right ?_ (Mathri.Real.two_rpow_pos X).le
  rw [hκ]
  linarith only [t0]

end Mathri.Pow.F64.AnyMode
