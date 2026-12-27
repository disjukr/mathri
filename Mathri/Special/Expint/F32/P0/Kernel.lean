/-
The kernels of the binary32 `expint` for `x > 0` (`Mathri.Special.Expint.posM`) against `Ei`, in
round-to-nearest, for any binary64 `log` within 2 ulp: `ser_spec` (the series), `zero_spec32` (around the
zero) and `large_spec` (from `12` on), all within `2^-26·|Ei(x)|`; `expintR_over`, `expintR_under`: the
ends of the range.
-/
module

public import Mathri.Special.Expint.F32.P0.Cert
public import Mathri.Log.Spec
public import Mathri.Special.Expint.F32.P0.KernelReal
public import Mathri.Special.Expint.F32.P0.KernelZero
public import Mathri.Special.F32.LogAt
import Mathri.Special.ExpintE1.F32.P0.Kernel
import Mathri.Real.ErfcxTay
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F32.Grid
import Mathri.F32.Directed
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.Expint

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv decodes_dq)
open Mathri.Special.Dawson (pvQ pvQ_cast)
open Mathri.Special.Shi (farM far_err)
open Mathri.Special.ExpintE1 (exp_neg_le expintE1R expintE1R_le expintE1R_nonneg)
open Mathri.Special.Expint.F32.P0.Data (S wG wZH wZL R P)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## The kernels -/

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem hη : 2 * η ≤ 1 / 2 ^ 700 := by norm_num [η]

/-- The `log` of a binary32. -/
private theorem log_err {L : Binary64 → Binary64} (hL : Mathri.Special.F32.LogAt L) {z : Binary64}
    (zf : Fin64 z) (h0 : 1 / 2 ^ 149 ≤ val z) (h4 : val z ≤ 16) :
    Fin64 (L z) ∧ |val (L z) - Real.log (val z)| ≤ 1 / 2 ^ 42 ∧ |Real.log (val z)| ≤ 120 := by
  have hz : 0 < val z := lt_of_lt_of_le (by positivity) h0
  obtain ⟨f, e⟩ := hL z zf h0
  have hb : |Real.log (val z)| ≤ 120 := by
    have l2 : Real.log 2 ≤ 7 / 10 := by
      have := Real.log_two_lt_d9; norm_num at this ⊢; linarith only [this]
    have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have a1 := Real.log_le_log (by positivity) h0
    have a2 := Real.log_le_log hz h4
    rw [one_div, Real.log_inv, Real.log_pow] at a1
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at a2
    push_cast at a1 a2
    rw [abs_le]; constructor <;> linarith only [a1, a2, l2, l0]
  refine ⟨f, e.trans ?_, hb⟩
  have key : F64.ulp (Real.log (val z)) ≤ 1 / 2 ^ 46 := by
    by_cases hv : Real.log (val z) = 0
    · rw [hv]
      have h1 : F64.ulp 0 ≤ 1 / 2 ^ 52 := by
        have : F64.ulp 0 = 1 / 2 ^ 1074 := by
          unfold F64.ulp
          rw [Formats.BinaryInterchange.Model.ulpAt_zero, fmt_minSub, bpow_two]; norm_num
        rw [this]; norm_num
      norm_num at h1 ⊢; linarith only [h1]
    · have h := F64.ulp_le_of_lt (E := 7) hv (by norm_num)
        (by have : (2 : ℝ) ^ (7 : ℤ) = 128 := by norm_num
            rw [this]; linarith only [hb])
      have h2 : (2 : ℝ) ^ ((7 : ℤ) - 53) = 1 / 2 ^ 46 := by norm_num
      rw [h2] at h
      norm_num at h ⊢; linarith only [h]
  norm_num at key ⊢
  linarith only [key]

private theorem val_min {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a) :
    1 / 2 ^ 149 ≤ F32.val a := by
  have := F32.min_le_abs_val ha hp.ne'
  rw [abs_of_pos hp] at this
  refine le_trans (le_of_eq ?_) this
  rw [zpow_neg, one_div]; norm_cast

/-- The errors of the series put together, on reals. -/
private theorem ser_err {x A T H q M s l g lx y F : ℝ} (hx : 1 / 2 ^ 149 ≤ x)
    (hA : A = 2 ^ 30 * x) (hT : |T - A| ≤ 1 / 2 ^ 51 * A) (hH : |H - q| ≤ 1 / 2 ^ 60)
    (hH1 : |H| ≤ 1 / 2 ^ 18) (hM : |M - T * H| ≤ 2 * u * |T * H| + 2 * η) (hg : |g| ≤ 1)
    (hl : |l - lx| ≤ 1 / 2 ^ 42) (hlx : |lx| ≤ 120) (hs : |s - (g + l)| ≤ 2 * u * |g + l| + 2 * η)
    (hy : |y - (M + s)| ≤ 2 * u * |M + s| + 2 * η)
    (hr : |A * q + (g + lx) - F| ≤ 1 / 2 ^ 40 * x + 1 / 2 ^ 50) :
    |y - F| ≤ 1 / 2 ^ 28 * x + 1 / 2 ^ 40 := by
  rw [hu] at hM hs hy
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hA0 : 0 < A := by rw [hA]; positivity
  have hη1 : 2 * η ≤ 1 / 2 ^ 60 := hη.trans (by norm_num)
  have hη2 : 2 * η ≤ 1 / 2 ^ 100 * x := by
    have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 149) := by norm_num
    linarith only [this, hx, hη]
  have h1 : |(T - A) * H| ≤ 1 / 2 ^ 51 * A * (1 / 2 ^ 18) := by
    rw [abs_mul]; exact mul_le_mul hT hH1 (abs_nonneg _) (by positivity)
  have h2 : |A * (H - q)| ≤ A * (1 / 2 ^ 60) := by
    rw [abs_mul, abs_of_pos hA0]; exact mul_le_mul_of_nonneg_left hH hA0.le
  have h3 : |A * H| ≤ A * (1 / 2 ^ 18) := by
    rw [abs_mul, abs_of_pos hA0]; exact mul_le_mul_of_nonneg_left hH1 hA0.le
  have h4 : |T * H| ≤ 2 * (A * (1 / 2 ^ 18)) := by
    have := abs_add_le ((T - A) * H) (A * H)
    rw [show (T - A) * H + A * H = T * H by ring] at this
    have hs : 1 / 2 ^ 51 * A * (1 / 2 ^ 18) ≤ A * (1 / 2 ^ 18) := by
      have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1)
        (mul_nonneg hA0.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 18))
      linarith only [this]
    linarith only [this, h1, h3, hs]
  have h5 : |M - A * q| ≤ 1 / 2 ^ 29 * x := by
    have a1 := abs_sub_le M (T * H) (A * q)
    have a2 := abs_add_le ((T - A) * H) (A * (H - q))
    rw [show (T - A) * H + A * (H - q) = T * H - A * q by ring] at a2
    linarith only [a1, a2, hM, h1, h2, h4, hη2, hA, hx0]
  have h6 : |M| ≤ 2 ^ 14 * x + 1 := by
    have := abs_sub_abs_le_abs_sub M (T * H)
    linarith only [this, hM, h4, hη1, hA, hx0]
  have h7 : |g + l| ≤ 122 := by
    have a1 := abs_add_le g l
    have a2 := abs_sub_abs_le_abs_sub l lx
    linarith only [a1, a2, hg, hl, hlx]
  have h8 : |s| ≤ 123 := by
    have := abs_sub_abs_le_abs_sub s (g + l)
    linarith only [this, hs, h7, hη1]
  have h9 := abs_add_le M s
  obtain ⟨a1, a2⟩ := abs_le.1 h5
  obtain ⟨b1, b2⟩ := abs_le.1 hs
  obtain ⟨c1, c2⟩ := abs_le.1 hy
  obtain ⟨d1, d2⟩ := abs_le.1 hr
  obtain ⟨e1, e2⟩ := abs_le.1 hl
  rw [abs_le]
  constructor <;>
    linarith only [a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, h6, h7, h8, h9, hη1, hx0]

/-- **The series**: below `1/4` and from `1/2` to `12`. -/
theorem ser_spec (m : Mode) {L : Binary64 → Binary64} (hL : Mathri.Special.F32.LogAt L) {a : Binary32}
    (ha : F32.Fin32 a) (hp : 0 < F32.val a) (h12 : F32.val a ≤ 12)
    (hz : F32.val a ≤ 1 / 4 ∨ 1 / 2 ≤ F32.val a) :
    Fin64 (serM m L (extM m a)) ∧
      |val (serM m L (extM m a)) - expintR (F32.val a)| ≤ 1 / 2 ^ 26 * |expintR (F32.val a)| ∧
      |expintR (F32.val a)| ≤ 2 ^ 100 := by
  obtain ⟨zf, zv⟩ := extM_spec m ha
  have hmin := val_min ha hp
  obtain ⟨Lf, Le, Lb⟩ := log_err hL zf (by rw [zv]; exact hmin) (by rw [zv]; linarith only [h12])
  rw [zv] at Le Lb
  obtain ⟨cf, cv⟩ := of_decodes (w := w30) (q := 2 ^ 30) (by decide +kernel)
  obtain ⟨df, dv⟩ := of_decodes (w := wm5) (q := 1 / 32) (by decide +kernel)
  obtain ⟨gf, gv⟩ := of_decodes (decodes_dq G_ok.1)
  have g1 : |(dq wG : ℝ)| ≤ 1 := by exact_mod_cast G_ok.2.1
  change Fin64 (f64w w30) at cf
  change val (f64w w30) = _ at cv
  change Fin64 (f64w wm5) at df
  change val (f64w wm5) = _ at dv
  change Fin64 (f64w wG) at gf
  change val (f64w wG) = _ at gv
  push_cast at cv dv
  have hr := ser_real hp h12
  have hge := abs_ei_ge hp
  unfold serM
  set b := F32.val a
  have hη' : 2 * η ≤ 1 / 2 ^ 60 := hη.trans (by norm_num)
  -- w = a/32
  have eW : b * (1 / 32) = b / 32 := by ring
  have hW0 : 0 < b / 32 := by positivity
  have hW1 : b / 32 ≤ 3 / 8 := by linarith only [h12]
  obtain ⟨wf, we⟩ := mulM_exact (m := m) zf df
    (by rw [zv, dv, eW, abs_of_pos hW0, h1023]; exact hW1.trans (by norm_num))
    (by rw [zv, dv, eW]
        obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val ha
        have : b / 32 = (mm : ℝ) * 2 ^ (ee - 5) := by
          rw [show b = _ from he, zpow_sub₀ (by norm_num)]; norm_num; ring
        rw [this]
        exact onGrid_of_int _ _ (by omega) (by omega))
  rw [zv, dv, eW] at we
  change Fin64 (mul64M m (extM m a) (f64w wm5)) at wf
  change val (mul64M m (extM m a) (f64w wm5)) = _ at we
  set w := mul64M m (extM m a) (f64w wm5)
  have hWR : |b / 32| ≤ ((3 / 8 : ℚ) : ℝ) := by rw [abs_of_pos hW0]; push_cast; exact hW1
  -- H
  obtain ⟨S1, S2, S3, S4, S5⟩ := S_ok
  obtain ⟨Hf, He⟩ := Erf.hornerM_HornerErr m (R := 3 / 8) (by norm_num) (by norm_num) wf
    (by rw [we]; exact hWR) (forall₂_dq S1)
    (fun c hc => of_decide_eq_true (List.all_eq_true.1 S2 c hc)) (by decide)
  rw [hornerR_eq_pv, we] at He
  have S3' := (Rat.cast_le (K := ℝ)).2 S3
  have S4' := (Rat.cast_le (K := ℝ)).2 S4
  have S5' := (Rat.cast_le (K := ℝ)).2 S5
  push_cast at S3' S4' S5'
  have hG := (abs_pv_le hWR (S.map dq)).trans S4'
  have hD := (abs_pv_le hWR (padd (S.map dq) (psmul (-1) serT))).trans S5'
  rw [pv_padd, pv_psmul, Rat.cast_neg, Rat.cast_one] at hD
  set p := pv (S.map dq) (b / 32)
  set q := pv serT (b / 32)
  set H := hornerM m w S
  have h1 := He.trans S3'
  have hH : |val H - q| ≤ 1 / 2 ^ 60 := by
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 hD
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]
  have hHb : |val H| ≤ 1 / 2 ^ 18 := by
    have := abs_sub_abs_le_abs_sub (val H) p
    have hs : (1 : ℝ) / 2 ^ 61 + 1 / 2 ^ 19 ≤ 1 / 2 ^ 18 := by norm_num
    linarith only [this, h1, hG, hs]
  -- T = 2^30·a
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ 30 * b := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have eA : b * 2 ^ 30 = A := by rw [hA]; ring
  rw [← hA] at hr
  obtain ⟨Tf, Te⟩ := mulM_err (m := m) zf cf
    (by rw [zv, cv, eA, abs_of_pos hA0, h1023]
        exact (by linarith only [h12, hA] : A ≤ 12 * 2 ^ 30).trans (by norm_num))
  rw [zv, cv, eA, abs_of_pos hA0, hu] at Te
  change Fin64 (mul64M m (extM m a) (f64w w30)) at Tf
  change |val (mul64M m (extM m a) (f64w w30)) - _| ≤ _ at Te
  set T := mul64M m (extM m a) (f64w w30)
  have Te' : |val T - A| ≤ 1 / 2 ^ 51 * A := by
    have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 149) := by norm_num
    linarith only [Te, this, hmin, hη, hp, hA]
  have hTb : |val T| ≤ 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub (val T) A
    rw [abs_of_pos hA0] at this
    linarith only [this, Te', h12, hp, hA]
  have hTH : |val T * val H| ≤ 2 ^ 40 * (1 / 2 ^ 18) := by
    rw [abs_mul]; exact mul_le_mul hTb hHb (abs_nonneg _) (by positivity)
  obtain ⟨Mf, Me⟩ := mulM_err (m := m) Tf Hf (hTH.trans (by rw [h1023]; norm_num))
  change Fin64 (mul64M m T H) at Mf
  change |val (mul64M m T H) - _| ≤ _ at Me
  set M := mul64M m T H
  have hMb : |val M| ≤ 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub (val M) (val T * val H)
    rw [hu] at Me
    linarith only [this, Me, hTH, hη']
  -- s = Γ + l
  have hgl : |(dq wG : ℝ) + val (L (extM m a))| ≤ 122 := by
    have a1 := abs_add_le (dq wG : ℝ) (val (L (extM m a)))
    have a2 := abs_sub_abs_le_abs_sub (val (L (extM m a))) (Real.log b)
    linarith only [a1, a2, g1, Le, Lb]
  obtain ⟨sf, se⟩ := addM_err (m := m) gf Lf
    (by rw [gv, h1023]; exact hgl.trans (by norm_num))
  rw [gv] at se
  change Fin64 (add64M m (f64w wG) (L (extM m a))) at sf
  change |val (add64M m (f64w wG) (L (extM m a))) - _| ≤ _ at se
  set s := add64M m (f64w wG) (L (extM m a))
  have hsb : |val s| ≤ 123 := by
    have := abs_sub_abs_le_abs_sub (val s) (dq wG + val (L (extM m a)))
    rw [hu] at se
    linarith only [this, se, hgl, hη']
  obtain ⟨yf, ye⟩ := addM_err (m := m) Mf sf
    (((abs_add_le _ _).trans (add_le_add hMb hsb)).trans (by rw [h1023]; norm_num))
  have hfin := ser_err hmin hA Te' hH hHb Me g1 Le Lb se ye hr
  refine ⟨yf, ?_, ?_⟩
  · refine le_trans hfin ?_
    obtain ⟨-, -, z3, z4⟩ := zq_mem
    rcases hz with h | h
    · rw [abs_of_nonpos (by linarith only [h, z3] : b - zq ≤ 0)] at hge
      linarith only [hge, h, z3, hp]
    · rw [abs_of_nonneg (by linarith only [h, z4] : 0 ≤ b - zq)] at hge
      linarith only [hge, h, z4, hp]
  · have hyb : |val (add64M m M s)| ≤ 2 ^ 40 := by
      have a1 := abs_sub_abs_le_abs_sub (val (add64M m M s)) (val M + val s)
      have a2 := abs_add_le (val M) (val s)
      change |val (add64M m M s) - _| ≤ _ at ye
      rw [hu] at ye
      linarith only [a1, a2, ye, hMb, hsb, hη']
    have a3 := abs_sub_abs_le_abs_sub (expintR b) (val (add64M m M s))
    rw [abs_sub_comm] at a3
    have a4 : |val (add64M m M s) - expintR b| ≤ _ := hfin
    linarith only [a3, a4, hyb, h12]

private theorem qconst : dq w12 = 12 ∧ dq wC = 9 / 16 := by decide +kernel

/-- **Large `a`.** -/
theorem large_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (h12 : 12 ≤ F32.val a)
    (h96 : F32.val a ≤ 96) :
    let y := farM m w12 wC P (extM m a) (Mathri.Exp.expE T512 m (extM m a))
    Fin64 y ∧ |val y - expintR (F32.val a)| ≤ 1 / 2 ^ 26 * expintR (F32.val a) := by
  intro y
  obtain ⟨zf, zv⟩ := extM_spec m ha
  set b := F32.val a
  have hb0 : 0 < b := by linarith only [h12]
  obtain ⟨Ef, Ee, -⟩ := Mathri.Exp.expE_spec tab512OK m zf
    (by rw [zv, abs_of_pos hb0]; linarith only [h96])
  rw [zv] at Ee
  have hw1 : 1 / 8 ≤ 12 / b := by rw [le_div_iff₀ hb0]; linarith only [h96]
  have hw2 : 12 / b ≤ 1 := by rw [div_le_iff₀ hb0]; linarith only [h12]
  have hX1 : 1 / 2 ^ 500 ≤ Real.exp b := by
    refine le_trans (by norm_num) (Real.one_le_exp hb0.le)
  have hX2 : Real.exp b ≤ 2 ^ 500 := by
    have h : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith only [this]
    calc Real.exp b ≤ Real.exp ((96 : ℕ) * 1) := Real.exp_le_exp.2 (by push_cast; linarith only [h96])
      _ = Real.exp 1 ^ 96 := Real.exp_nat_mul _ _
      _ ≤ 3 ^ 96 := pow_le_pow_left₀ (Real.exp_pos 1).le h _
      _ ≤ _ := by norm_num
  obtain ⟨q1, q2⟩ := qconst
  have q1' : (dq w12 : ℝ) = 12 := by rw [q1]; norm_num
  have q2' : (dq wC : ℝ) = 9 / 16 := by rw [q2]; norm_num
  obtain ⟨yf, ye⟩ := far_err P_ok m ha (by linarith only [h12]) (by linarith only [h96]) Ef hX1 hX2 Ee
    (by rw [q1', q2', abs_le]; constructor <;> linarith only [hw1, hw2])
  rw [q1', q2'] at ye
  refine ⟨yf, ?_⟩
  have h1 := P_spec h12 h96
  have h2 := P_ge h12 h96
  change |_ - Real.exp b * pv Pq (12 / b - 9 / 16) / b| ≤ _ at ye
  have hXa : 0 < Real.exp b / b := div_pos (Real.exp_pos b) hb0
  have h3 := mul_le_mul_of_nonneg_left h2 hXa.le
  have e : Real.exp b * pv Pq (12 / b - 9 / 16) / b =
      Real.exp b / b * pv Pq (12 / b - 9 / 16) := by ring
  rw [e] at h1 ye
  have h4 := abs_sub_le (val y) (Real.exp b / b * pv Pq (12 / b - 9 / 16)) (expintR b)
  have h5 := (abs_le.1 h1).2
  have ye' : |val y - Real.exp b / b * pv Pq (12 / b - 9 / 16)| ≤ 1 / 2 ^ 44 * (Real.exp b / b) := ye
  linarith only [h1, h3, h4, h5, ye', hXa]

end Mathri.Special.Expint
