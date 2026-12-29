/-
The limits of the approximation `iT` of `I_v`: `iT/(D·I_v) → 1` at `∞` for `D = T(0, 0)` (`iq_inf`); near 0 `iT/I_v` is bounded
(`iq_bdd`), and `x·(iT)'·I_v - iT·x·I_v' → 0` (`iWr_zero`).
-/
module

public import Mathri.Special.BesselV.FarIFn
import Mathri.Special.BesselV.Lim
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN Set Filter Topology

variable {v x : ℝ}

/-! ## At infinity -/

theorem iJ_inf (f : List (List ℤ) → List (List ℤ)) (v : ℝ) : Tendsto (iJ f v) atTop (𝓝 (ev2 0 0 (f iQ0))) := by
  have h := (aS_inf v).const_mul (3 / 2)
  rw [mul_zero] at h
  refine (ev2_lim h (aP_inf v) (f iQ0)).congr' ?_
  filter_upwards [h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 9)] with x hx
  rw [iJ, iKx, ite_eq_left hx.le]; rfl

private theorem iF_inf (v : ℝ) : Tendsto (fun x => √x * (Real.exp (-x) * iF v x)) atTop (𝓝 (1 / √(2 * Real.pi))) := by
  have h := ((aE_inf v).rexp.mul (aC_inf v).sqrt).const_mul (1 / √(2 * Real.pi))
  rw [Real.exp_zero, Real.sqrt_one, one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [iF, aC, Real.sqrt_div hx.le, sub_eq_add_neg, Real.exp_add]; ring

theorem iq_inf (hv : 0 ≤ v) (hD : ev2 0 0 iQ0 ≠ 0) : Tendsto (fun x => iT v x / ev2 0 0 iQ0 / iV v x) atTop (𝓝 1) := by
  have p0 : 1 / √(2 * Real.pi) ≠ 0 := (one_div_pos.2 (Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos))).ne'
  have := ((iF_inf v).mul ((iJ_inf id v).div_const (ev2 0 0 iQ0))).div (iV_inf hv) p0
  rw [id, div_self hD, mul_one, div_self p0] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have := Real.sqrt_pos.2 hx
  have := Real.exp_pos (-x)
  have := iV_pos (by linarith only [hv] : -1 < v) hx
  simp only [Pi.div_apply, iT]
  field_simp

/-! ## At 0 -/

private theorem ev2_bdd (M : List (List ℤ)) : ∃ B, ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |ev2 a b M| ≤ B := by
  have h1 : ∀ r : List ℤ, ∃ B, ∀ b : ℝ, 0 ≤ b → b ≤ 1 → |ev1 b r| ≤ B := fun r => by
    induction r with
    | nil => exact ⟨0, fun b _ _ => by rw [ev1, abs_zero]⟩
    | cons c r ih =>
      obtain ⟨B, h⟩ := ih
      refine ⟨|(c : ℝ)| + B, fun b h0 h1 => ?_⟩
      rw [ev1]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (h b h0 h1)
  induction M with
  | nil => exact ⟨0, fun a b _ _ _ _ => by rw [ev2, abs_zero]⟩
  | cons r M ih =>
    obtain ⟨B, h⟩ := ih
    obtain ⟨B', h'⟩ := h1 r
    refine ⟨B' + B, fun a b a0 a1 b0 b1 => ?_⟩
    rw [ev2]
    refine (abs_add_le _ _).trans (add_le_add (h' b b0 b1) ?_)
    rw [abs_mul, abs_of_nonneg a0]
    exact (mul_le_of_le_one_left (abs_nonneg _) a1).trans (h a b a0 a1 b0 b1)

theorem ia_le (hv : 0 ≤ v) (hx : 0 < x) : 3 / 2 * aS v x ≤ 1 := by
  have hR : 1 / 2 ≤ aR v x := by linarith only [b_lt_aR v hx, hv]
  have : aS v x ≤ 1 / (3 / 2) := one_div_le_one_div_of_le (by norm_num) (by linarith only [hR])
  linarith only [this]

private theorem iJ_bdd (f : List (List ℤ) → List (List ℤ)) (hv : 0 ≤ v) : ∃ B, ∀ x, 0 < x → |iJ f v x| ≤ B := by
  obtain ⟨B0, h0⟩ := ev2_bdd (f (iPc 0))
  obtain ⟨B1, h1⟩ := ev2_bdd (f (iPc 1))
  obtain ⟨B2, h2⟩ := ev2_bdd (f (iPc 2))
  refine ⟨max B0 (max B1 B2), fun x hx => ?_⟩
  have a0 : 0 ≤ 3 / 2 * aS v x := mul_nonneg (by norm_num) (aS_pos v hx).le
  have a1 := ia_le hv hx
  have b0 := (aP_pos hv hx).le
  have b1 := (aP_lt v hx).le
  rw [iJ, iKx]
  split_ifs
  · exact (h0 _ _ a0 a1 b0 b1).trans (le_max_left _ _)
  · exact (h1 _ _ a0 a1 b0 b1).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 _ _ a0 a1 b0 b1).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- `iF/I_v`, continuous down to 0. -/
private noncomputable def iG (v x : ℝ) : ℝ :=
  1 / √(2 * Real.pi) * (Real.exp (aR v x) * (2 / (v + 1 / 2 + aR v x)) ^ v / √(aR v x)) / gE v (x ^ 2 / 4)

private theorem iG_eq (hv : 0 ≤ v) (hx : 0 < x) : iF v x = iG v x * iV v x := by
  have hR := aR_pos v hx
  have hb : 0 < v + 1 / 2 + aR v x := by linarith only [hR, hv]
  have g0 := gE_pos (by linarith only [hv] : -1 < v) (by positivity : 0 ≤ x ^ 2 / 4)
  have e : Real.exp (aE v x) = Real.exp (aR v x) * ((2 / (v + 1 / 2 + aR v x)) ^ v * (x / 2) ^ v) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), Real.rpow_def_of_pos (by positivity), ← Real.exp_add, aE]
    congr 1
    rw [show 2 / (v + 1 / 2 + aR v x) * (x / 2) = ((v + 1 / 2 + aR v x) / x)⁻¹ by field_simp, Real.log_inv]; ring
  rw [iF, iG, iV_eq, e]
  field_simp

private theorem aR_cont (v : ℝ) : Continuous (aR v) := by unfold aR; fun_prop

private theorem aR_ge (v x : ℝ) : v + 1 / 2 ≤ aR v x := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg x))

private theorem iG_bdd (hv : 0 ≤ v) : ∃ B, ∀ x, 0 < x → x ≤ 1 → |iG v x| ≤ B := by
  have r0 : ∀ x, 0 < aR v x := fun x => by linarith only [aR_ge v x, hv]
  have hc : Continuous (iG v) := by
    unfold iG
    refine (continuous_const.mul (((aR_cont v).rexp.mul ((continuous_const.div (continuous_const.add (aR_cont v)) fun x => ?_).rpow_const
      fun x => .inr hv)).div (aR_cont v).sqrt fun x => (Real.sqrt_pos.2 (r0 x)).ne')).div ((gE_cont v).comp (by fun_prop)) fun x =>
        (gE_pos (by linarith only [hv]) (by positivity)).ne'
    exact (by linarith only [r0 x, hv] : 0 < v + 1 / 2 + aR v x).ne'
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B, fun x h0 h1 => hB x ⟨h0.le, h1⟩⟩

theorem iq_bdd (hv : 0 ≤ v) (D : ℝ) : ∃ B, ∀ x, 0 < x → x ≤ 1 → iT v x / D / iV v x ≤ B := by
  obtain ⟨B, h⟩ := iG_bdd hv
  obtain ⟨C, h'⟩ := iJ_bdd id hv
  refine ⟨B * C / |D|, fun x hx h1 => ?_⟩
  have hI := iV_pos (by linarith only [hv] : -1 < v) hx
  rw [iT, iG_eq hv hx, show iG v x * iV v x * iJ id v x / D / iV v x = iG v x * iJ id v x / D by field_simp]
  refine (le_abs_self _).trans ?_
  rw [abs_div, abs_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul (h x hx h1) (h' x hx) (abs_nonneg _) ((abs_nonneg _).trans (h x hx h1))) (abs_nonneg _)

theorem aC_zero (hv : 0 ≤ v) : Tendsto (aC v) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (aC v) := continuous_id.div (aR_cont v) fun x => by linarith [aR_ge v x]
  have := h.tendsto 0
  rw [show aC v 0 = 0 from zero_div _] at this
  exact this.mono_left nhdsWithin_le_nhds

private theorem aR_zero (hv : 0 ≤ v) : Tendsto (aR v) (𝓝[>] 0) (𝓝 (v + 1 / 2)) := by
  have := (aR_cont v).tendsto 0
  rw [show aR v 0 = v + 1 / 2 by rw [aR, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith only [hv])]] at this
  exact this.mono_left nhdsWithin_le_nhds

private theorem aP_zero (hv : 0 ≤ v) : Tendsto (aP v) (𝓝[>] 0) (𝓝 1) := by
  have h0 : v + 1 / 2 ≠ 0 := by linarith only [hv]
  have := (tendsto_const_nhds (x := v + 1 / 2)).div (aR_zero hv) h0
  rwa [div_self h0] at this

theorem mul_zero_lim {f g : ℝ → ℝ} {B : ℝ} (hf : ∀ x, 0 < x → x ≤ 1 → |f x| ≤ B) (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x => f x * g x) (𝓝[>] 0) (𝓝 0) := by
  have h := hg.abs.const_mul B
  rw [abs_zero, mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hf x hx.1 hx.2.le) (abs_nonneg _)

theorem iWr_zero (hv : 0 ≤ v) : Tendsto (fun x => iTD v x * iV v x - iT v x * iD v x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, h1, h2⟩ := iV_c0 hv
  obtain ⟨B, hB⟩ := iG_bdd hv
  obtain ⟨T, hT⟩ := iJ_bdd id hv
  obtain ⟨A, hA⟩ := iJ_bdd tA hv
  obtain ⟨A', hA'⟩ := iJ_bdd tB hv
  have c0 := (aC_zero hv).pow 2
  rw [zero_pow two_ne_zero] at c0
  have a : Tendsto (fun x => aR v x - aP v x / 2 - aC v x ^ 2 / 2 - v) (𝓝[>] 0) (𝓝 0) := by
    have := (((aR_zero hv).sub ((aP_zero hv).div_const 2)).sub (c0.div_const 2)).sub_const v
    rwa [show v + 1 / 2 - 1 / 2 - 0 / 2 - v = 0 by ring] at this
  have t := mul_zero_lim (fun x hx _ => hT x hx) a
  have dA := mul_zero_lim (B := A) (f := fun x => (1 - aS v x) * iJ tA v x) (fun x hx _ => by
    rw [abs_mul, abs_of_pos (sub_pos.2 (aS_lt v hx))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [aS_pos v hx])).trans (hA x hx)) c0
  have dB := mul_zero_lim (fun x hx _ => hA' x hx) c0
  have s := ((t.sub (dA.add dB)).mul h1).sub (mul_zero_lim (fun x hx _ => hT x hx) h2)
  rw [show (0 - (0 + 0)) * c - (0 : ℝ) = 0 by ring] at s
  have fI := mul_zero_lim hB (g := fun x => _) (by simpa only [zero_mul] using s.mul h1)
  refine fI.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [iTD, iT, iG_eq hv hx, iD, iDD]
  ring

end Mathri.Special.BesselV
