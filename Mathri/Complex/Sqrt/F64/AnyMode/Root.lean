/-
The larger part of the root in `csqrt_pe2` for the directed modes: within `1.75·2^-52` of the value,
to the side of the mode.
-/
module

public import Mathri.Complex.Sqrt.F64.AnyMode.Newton
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Sqrt

open Mathri.IR FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.F64 (Fin64 val zero64 hi26 OnGrid)

set_option exponentiation.threshold 2000

private theorem hi26_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (a : Exp Γ .f64)
    (ρ : Env Γ) : (Mathri.F64.hi26IR a).evalM m pool ρ = hi26 (a.evalM m pool ρ) := rfl

private theorem rootE_ev (m : Mode) (a b xc s h g t w e2 : Binary64)
    (es : s = sumE.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons b (.cons a .nil)))
    (eh : h = ExecFloat.Binary.sqrt s m) (eg : g = if h < xc then xc else h)
    (et : t = ExecFloat.Binary.add g xc m)
    (ew : w = ExecFloat.Binary.mul t (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) m)
    (ee : e2 = ExecFloat.Binary.sub xc (ExecFloat.Binary.sub t g m) m) :
    rootE.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons xc (.cons b (.cons a .nil))) =
      newtonF m w e2 := by
  subst ee ew et eg eh es
  unfold rootE newtonF
  generalize sumE = S
  generalize residE = R
  simp only [Exp.evalM, Env.get, Env.pushT, hi26_evalM, decide_eq_true_eq]
  rfl

/-- **The larger part of the root** in a directed mode. -/
theorem root_dir {m : Mode} (hm : m.Dir) {a b xc : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (hc : Fin64 xc)
    (lo : (2 : ℝ) ^ (-400 : ℤ) ≤ val a) (hi : val a ≤ 2 ^ (430 : ℤ))
    (rb : b = zero64 ∨ (2 : ℝ) ^ (-460 : ℤ) ≤ val b) (hba : val b ≤ val a)
    (c0 : 0 ≤ val xc) (ca : val xc ≤ val a) :
    let T := rootE.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons xc (.cons b (.cons a .nil)))
    let V := √((√(val a ^ 2 + val b ^ 2) + val xc) / 2)
    Fin64 T ∧ (1 + 7 / 4 * dlo m - 1 / 2 ^ 62) * V ≤ val T ∧
      val T ≤ (1 + 7 / 4 * dhi m + 1 / 2 ^ 62) * V := by
  intro T V
  obtain ⟨fs, sl, sh⟩ := sum_dir hm ha hb lo hi rb hba
  set s := sumE.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons b (.cons a .nil)) with hs
  set va := val a with hva
  set vc := val xc with hvc
  set S := va ^ 2 + val b ^ 2 with hS
  set H := √S with hH
  have a0 : 0 < va := lt_of_lt_of_le (by positivity) lo
  have aH : va ≤ H := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have H0 : 0 ≤ H := Real.sqrt_nonneg _
  have S0 : 0 ≤ S := by positivity
  have udv : ud = 1 / 4503599627370496 := ud_eq
  have s0 : 0 ≤ val s := by
    refine le_trans (mul_nonneg ?_ (mul_nonneg (by norm_num) S0)) sl
    sides hm
  -- the root of the sum
  have zl : (1 + dlo m / 2 - 1 / 2 ^ 66) * H ≤ √(val s) := by
    refine sqrt_lo ?_ (by sides hm)
    refine le_trans (mul_le_mul_of_nonneg_right
      (show _ ≤ (1 + dlo m) * (1 - 1 / 2 ^ 67) by sides hm) S0) ?_
    rw [mul_assoc]; exact sl
  have zh : √(val s) ≤ (1 + dhi m / 2 + 1 / 2 ^ 66) * H := by
    refine sqrt_hi ?_ (by sides hm)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (1 + dhi m) * (1 + 1 / 2 ^ 67) ≤ _ by sides hm) S0)
    rw [mul_assoc]; exact sh
  have H1 : (2 : ℝ) ^ (-400 : ℤ) ≤ H := lo.trans aH
  have H2 : H ≤ 2 ^ (431 : ℤ) := by
    have h : H ≤ 2 * va := by
      rw [hH, Real.sqrt_le_left (by positivity)]
      have := pow_le_pow_left₀ (show 0 ≤ val b by
        rcases rb with rfl | r
        · rw [F64.zero64_spec.2]
        · exact le_trans (by positivity) r) hba 2
      rw [hS]; linarith only [this, sq_nonneg va]
    refine h.trans ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans (le_of_eq ?_))
    rw [← zpow_one_add₀ (by norm_num)]; norm_num
  have half_le : ∀ x : ℝ, 1 / 2 * H ≤ x → (2 : ℝ) ^ (-401 : ℤ) ≤ x := fun x h => by
    refine le_trans ?_ h
    rw [show (-401 : ℤ) = -1 + -400 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul (by norm_num) H1 (by positivity) (by norm_num)
  have sqH : (1 / 2) * H ≤ √(val s) :=
    le_trans (mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ _ by sides hm) H0) zl
  have zn : (2 : ℝ) ^ (-1022 : ℤ) ≤ √(val s) :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (half_le _ sqH)
  obtain ⟨fh, eh⟩ := F64.sqrtM_spec m fs s0
  set h := ExecFloat.Binary.sqrt s m with hh
  have rh := round_dir hm zn
  rw [← eh] at rh
  have hl : (1 + 3 / 2 * dlo m - 1 / 2 ^ 65) * H ≤ val h :=
    chain_lo rh.1 zl (by sides hm) H0 (by sides hm)
  have hu' : val h ≤ (1 + 3 / 2 * dhi m + 1 / 2 ^ 65) * H :=
    chain_hi rh.2 zh (by sides hm) H0 (by sides hm)
  -- the larger of h and xc
  set g := (if h < xc then xc else h : Binary64) with hg
  have fg : Fin64 g := by rw [hg]; split; exacts [hc, fh]
  have gmax : val g = max (val h) vc := by
    rw [hg]
    split
    · rename_i c
      rw [max_eq_right ((F64.lt_iff fh hc).1 c).le]
    · rename_i c
      rw [max_eq_left (not_lt.1 fun c' => c ((F64.lt_iff fh hc).2 c'))]
  have gl : (1 + 3 / 2 * dlo m - 1 / 2 ^ 65) * H ≤ val g := by
    rw [gmax]; exact hl.trans (le_max_left _ _)
  have gu : val g ≤ (1 + 3 / 2 * dhi m + 1 / 2 ^ 65) * H := by
    rw [gmax]
    refine max_le hu' (ca.trans (aH.trans ?_))
    exact le_trans (by rw [one_mul]) (mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ _ by sides hm) H0)
  have cg : vc ≤ val g := by rw [gmax]; exact le_max_right _ _
  have gh : (1 / 2) * H ≤ val g :=
    le_trans (mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ _ by sides hm) H0) gl
  have g0 : 0 ≤ val g := c0.trans cg
  have gub : val g ≤ 2 ^ (432 : ℤ) := by
    refine gu.trans ((mul_le_mul (show _ ≤ (2 : ℝ) by sides hm) H2 H0 (by norm_num)).trans ?_)
    rw [← zpow_one_add₀ (by norm_num)]; norm_num
  -- W = (g + xc)/2 against V^2
  set W := (val g + vc) / 2 with hW
  have Vsq : V ^ 2 = (H + vc) / 2 := Real.sq_sqrt (by positivity)
  have V0 : 0 ≤ V := Real.sqrt_nonneg _
  have HV : H / 2 ≤ V ^ 2 := by rw [Vsq]; linarith only [c0]
  have Wl : (1 + 3 / 2 * dlo m - 1 / 2 ^ 65) * V ^ 2 ≤ W := by
    have k : 0 ≤ 1 - (1 + 3 / 2 * dlo m - 1 / 2 ^ 65) := by sides hm
    have := mul_le_mul_of_nonneg_left HV k
    rw [hW]; linarith only [this, gl, Vsq]
  have Wu : W ≤ (1 + 3 / 2 * dhi m + 1 / 2 ^ 65) * V ^ 2 := by
    have k : 0 ≤ (1 + 3 / 2 * dhi m + 1 / 2 ^ 65) - 1 := by sides hm
    have := mul_le_mul_of_nonneg_left HV k
    rw [hW]; linarith only [this, gu, Vsq]
  have Wlo : (2 : ℝ) ^ (-403 : ℤ) ≤ W := by
    have h1 : (1 / 4) * H ≤ W := by rw [hW]; linarith only [gh, c0]
    refine le_trans ?_ h1
    rw [show (-403 : ℤ) = -2 + -401 by norm_num, zpow_add₀ (by norm_num)]
    have : (2 : ℝ) ^ (-401 : ℤ) ≤ H :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) H1
    exact mul_le_mul (by norm_num) this (by positivity) (by norm_num)
  have Whi : W ≤ 2 ^ (432 : ℤ) := by rw [hW]; linarith only [gub, cg]
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) Wlo
  -- t and the error of the sum
  have gc : |val g + vc| ≤ 2 ^ (900 : ℤ) := by
    rw [abs_of_nonneg (by linarith only [g0, c0])]
    refine (show val g + vc ≤ 2 * W by rw [hW]; linarith only []).trans ?_
    refine (mul_le_mul_of_nonneg_left Whi (by norm_num)).trans ?_
    rw [← zpow_one_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨ft, et⟩ := F64.addM_spec m fg hc (gc.trans (zpow_le_zpow_right₀ (by norm_num)
    (by norm_num)))
  set t := ExecFloat.Binary.add g xc m with ht
  have gG : OnGrid (val g) := F64.onGrid_val fg
  have tb := F64.roundAtM_between m gG (F64.onGrid_two_mul gG)
    (show val g ≤ val g + vc by linarith only [c0])
    (show val g + vc ≤ 2 * val g by linarith only [cg])
  rw [← et] at tb
  have sum_n : (2 : ℝ) ^ (-1022 : ℤ) ≤ val g + vc := by
    have : val g + vc = 2 * W := by rw [hW]; ring
    rw [this]
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -403)) ?_
    linarith only [Wlo, W0]
  have rt' := round_dir hm sum_n
  rw [← et] at rt'
  have gz : OnGrid (val t - val g) := by
    have := F64.sterbenz (F64.onGrid_val ft) gG tb.2 (by linarith only [tb.1, g0])
    rw [← this]; exact F64.onGrid_roundAtM _ _
  obtain ⟨fz, ez⟩ := F64.subM_exact m ft fg (by
    rw [abs_of_nonneg (by linarith only [tb.1])]
    refine (show val t - val g ≤ val g by linarith only [tb.2]).trans
      (gub.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))) gz
  set z := ExecFloat.Binary.sub t g m with hz
  -- the error term
  have udl : -ud ≤ dlo m := by sides hm
  have udh : dhi m ≤ ud := by sides hm
  have dterr : |val g + vc - val t| ≤ ud * (2 * W) := by
    have e2W : val g + vc = 2 * W := by rw [hW]; ring
    rw [e2W] at rt' ⊢
    have h1 := mul_le_mul_of_nonneg_right udl (show (0 : ℝ) ≤ 2 * W by positivity)
    have h2 := mul_le_mul_of_nonneg_right udh (show (0 : ℝ) ≤ 2 * W by positivity)
    rw [abs_le]
    constructor <;> linarith only [rt'.1, rt'.2, h1, h2]
  have eta : (2 : ℝ) ^ (-1074 : ℤ) ≤ W / 2 ^ 600 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ Wlo
    rw [← zpow_natCast (2 : ℝ) 600, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have zerr : |vc - val z| ≤ W / 2 ^ 50 := by
    rw [ez, show vc - (val t - val g) = val g + vc - val t by ring]
    refine dterr.trans ?_
    rw [udv]; linarith only [W0]
  have Wfit : ∀ x : ℝ, |x| ≤ 8 * W → |x| ≤ 2 ^ (900 : ℤ) := fun x h => by
    refine h.trans ((mul_le_mul_of_nonneg_left Whi (by norm_num)).trans ?_)
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fe2, ee2⟩ := sub_near m hc fz (Wfit _ (zerr.trans (by linarith only [W0])))
  set e2 := ExecFloat.Binary.sub xc z m with he2
  have e2err : |val e2 - (val g + vc - val t)| ≤ W / 2 ^ 100 := by
    have : vc - val z = val g + vc - val t := by rw [ez]; ring
    rw [← this]
    refine ee2.err zerr ?_
    have := eta
    generalize (2 : ℝ) ^ (-1074 : ℤ) = e at this ⊢
    rw [udv]; linarith only [this, W0]
  have e2le : |val e2| ≤ W / 2 ^ 48 := by
    have h := abs_sub_abs_le_abs_sub (val e2) (val g + vc - val t)
    have d' : |val g + vc - val t| ≤ W / 2 ^ 50 := by
      refine dterr.trans ?_; rw [udv]; linarith only [W0]
    linarith only [h, d', e2err, W0]
  -- w = t/2
  have tn : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val t| := by
    have h1 : (1 / 2) * H ≤ val t := gh.trans tb.1
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (le_trans (half_le _ h1)
      (le_abs_self _))
  have hf : Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = 1 / 2 :=
    half_val
  have hv := hf.2
  have tg : OnGrid (val t / 2) := F64.onGrid_half (F64.onGrid_val ft) tn
  have tub : val t ≤ 2 ^ (433 : ℤ) := by
    refine tb.2.trans ((mul_le_mul_of_nonneg_left gub (by norm_num)).trans (le_of_eq ?_))
    rw [← zpow_one_add₀ (by norm_num)]; norm_num
  have t0 : 0 ≤ val t := g0.trans tb.1
  have thalf : val t * val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) =
      val t / 2 := by rw [hv]; ring
  obtain ⟨fw, ew⟩ := F64.mulM_exact m ft hf.1 (by
    rw [thalf, abs_of_nonneg (by positivity)]
    exact (show val t / 2 ≤ val t by linarith only [t0]).trans
      (tub.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))) (by rw [thalf]; exact tg)
  set w := ExecFloat.Binary.mul t (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) m
    with hw
  rw [thalf] at ew
  have wl : (1 + dlo m) * W ≤ val w := by
    have e2W : val g + vc = 2 * W := by rw [hW]; ring
    have := rt'.1
    rw [e2W] at this
    rw [ew]; linarith only [this]
  have wu : val w ≤ (1 + dhi m) * W := by
    have e2W : val g + vc = 2 * W := by rw [hW]; ring
    have := rt'.2
    rw [e2W] at this
    rw [ew]; linarith only [this]
  have w0 : 0 ≤ val w := by rw [ew]; positivity
  have eW : |val w + val e2 / 2 - W| ≤ W / 2 ^ 100 := by
    have e : val w + val e2 / 2 - W = (val e2 - (val g + vc - val t)) / 2 := by rw [ew, hW]; ring
    rw [e, abs_div, abs_two]
    linarith only [e2err, W0]
  obtain ⟨fT, Tl, Tu⟩ := newton_dir hm fw fe2 Wlo Whi wl wu e2le eW
  have eq' : T = newtonF m w e2 := rootE_ev m a b xc s h g t w e2 hs hh hg ht hw he2
  rw [← eq'] at fT Tl Tu
  have RV : (1 + 3 / 4 * dlo m - 1 / 2 ^ 65) * V ≤ √W := by
    have h1 : (1 + 3 / 4 * dlo m - 1 / 2 ^ 65) * √(V ^ 2) ≤ √W := by
      refine sqrt_lo (le_trans (mul_le_mul_of_nonneg_right
        (show _ ≤ (1 + 3 / 2 * dlo m - 1 / 2 ^ 65) by sides hm) (sq_nonneg _)) Wl) (by sides hm)
    rwa [Real.sqrt_sq V0] at h1
  have VR : √W ≤ (1 + 3 / 4 * dhi m + 1 / 2 ^ 65) * V := by
    have h1 : √W ≤ (1 + 3 / 4 * dhi m + 1 / 2 ^ 65) * √(V ^ 2) := by
      refine sqrt_hi (Wu.trans (mul_le_mul_of_nonneg_right
        (show (1 + 3 / 2 * dhi m + 1 / 2 ^ 65) ≤ _ by sides hm) (sq_nonneg _))) (by sides hm)
    rwa [Real.sqrt_sq V0] at h1
  refine ⟨fT, ?_, ?_⟩
  · exact chain_lo Tl RV (by sides hm) V0 (by sides hm)
  · exact chain_hi Tu VR (by sides hm) V0 (by sides hm)

end Mathri.Complex.Sqrt
