/-
The binary64 `ellint_3`: the ends (`pi3F_ends`), and the three promises (`pi3F_strong`, `pi3F_ulp`, `pi3F_spec`).
-/
module

public import Mathri.Special.Ellint3.F64.Far
import Mathri.Special.Real.EllPCond
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats _root_.Real
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Special.Expint.F64 (bw ofW)

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {k n x : Binary64} {Q : QF} {b : Bool}

/-- `farF` answers. -/
private theorem to_far (hk : ¬0x3ff0000000000000#64 < aw k) (hq : ¬Quick n x) (hh : ¬Hot k n x) : pi3F b W Q k n x =
    if Sgn64 x then -farF b W Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x) else farF b W Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x) := by
  unfold pi3F
  rw [ite_eq_right hk, ite_eq_right hq, ite_eq_right hh]
  exact sgn_back _ _

private theorem big_w (h : 0x3ff0000000000000#64 ≤ aw x) : ¬Quick n x ∧ ¬aw x = 0#64 := by
  constructor
  · rintro ⟨a, -⟩; exact absurd (BitVec.le_trans (by decide) h) (BitVec.not_le.2 a)
  · intro e; rw [e] at h; exact absurd h (by decide)

private theorem inf_x (h : Inf64 x) : aw x = 0x7ff0000000000000#64 ∧ ¬Quick n x ∧ ¬Hot k n x := by
  have e := inf_w h
  refine ⟨e, (big_w (by rw [e]; decide)).1, ?_⟩
  rintro ⟨-, -, a, -⟩; rw [e] at a; exact absurd a (by decide)

private theorem inf_n (h : Inf64 n) : aw n = 0x7ff0000000000000#64 ∧ ¬Quick n x ∧ ¬Hot k n x := by
  have e := inf_w h
  refine ⟨e, ?_, ?_⟩
  · rintro ⟨-, a, -⟩; rw [e] at a; exact absurd a (by decide)
  · rintro ⟨-, -, -, a, -⟩; rw [e] at a; exact absurd a (by decide)

private theorem past (hx : Fin64 x) (h : π / 2 ≤ |val x|) : d64 0x3ff921fb54442d18 < ExecFloat.Binary.abs x ∧ 0x3ff0000000000000#64 ≤ aw x := by
  have p := pi_gt_three
  refine ⟨(far_iff (abs_fin hx) (by rw [val_abs hx]; linarith only [h, p])).2 (by rwa [val_abs hx]), BitVec.not_lt.1 fun t => ?_⟩
  have := (k_lt hx).1 t
  linarith only [this, h, p]

private theorem nan_d : ExecFloat.Binary.isNaN (d64 0x7ff8000000000000) = true := by decide +kernel

theorem pi3F_ends (hQ : QFn Q) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : Ends64 (pi3F b W Q) := by
  refine ⟨fun k n x hk k1 hn hx h0 => ?_, fun k n x hk k1 hn h => ?_, fun k x hk k1 hx h0 h => ?_, fun k n x hk k1 hn h => ?_,
    fun k n x hk hn hx hd hw => ?_, fun k n x h => ?_⟩
  · have e := (aw_zero hx).2 h0
    by_cases q : Quick n x
    · unfold pi3F; rw [ite_eq_right (k_le hk k1), ite_eq_left q]
    · rw [to_far (k_le hk k1) q (by rintro ⟨-, a, -⟩; rw [e] at a; exact absurd a (by decide)), ← sgn_back]
      unfold farF
      rw [aw_abs, ite_eq_right (fin_or hn), ite_eq_right (by rw [e]; decide), ite_eq_left e]
      exact abs_bw x
  · have cn := fin_w hn
    have key : (Inf64 x → 1 < val n → val k = 0 → farF b W Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x) = d64 0x7ff8000000000000) ∧
        ((Inf64 x → 1 < val n → val k ≠ 0) → farF b W Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x) = if 1 < val n then ninf64 else inf64) ∧
        ¬Quick n x ∧ ¬Hot k n x := by
      rcases h with h | ⟨hx, h, e⟩
      · obtain ⟨e, q, hh⟩ := inf_x (k := k) (n := n) h
        refine ⟨fun _ t z => ?_, fun z => ?_, q, hh⟩
        · unfold farF
          rw [aw_abs, aw_abs, ite_eq_right (BitVec.lt_asymm cn), e, ite_eq_right (BitVec.lt_irrefl _), ite_eq_right (by decide), ite_eq_left rfl,
            ite_eq_right (BitVec.ne_of_lt cn), ite_eq_left ((one_lt_w hn).2 t), ite_eq_left ((aw_zero hk).2 z)]
        · unfold farF
          rw [aw_abs, aw_abs, ite_eq_right (BitVec.lt_asymm cn), e, ite_eq_right (BitVec.lt_irrefl _), ite_eq_right (by decide), ite_eq_left rfl,
            ite_eq_right (BitVec.ne_of_lt cn)]
          by_cases t : 1 < val n
          · rw [ite_eq_left ((one_lt_w hn).2 t), ite_eq_right (mt (aw_zero hk).1 (z h t)), ite_eq_left t]; rfl
          · rw [ite_eq_right (mt (one_lt_w hn).1 t), ite_eq_right t]; rfl
      · obtain ⟨p, w⟩ := past hx h
        have cx := fin_w hx
        refine ⟨fun t => absurd (inf_w t) (BitVec.ne_of_lt cx), fun _ => ?_, (big_w w).1, ?_⟩
        · unfold farF
          rw [aw_abs, aw_abs, ite_eq_right (BitVec.lt_asymm cn), ite_eq_right (BitVec.lt_asymm cx), ite_eq_right (big_w (n := n) w).2,
            ite_eq_right (BitVec.ne_of_lt cx), ite_eq_right (BitVec.ne_of_lt cn), ite_eq_left ⟨p, e.imp (k_one hk).2 (bw_one hn).2⟩]
          by_cases t : 1 < val n
          · rw [ite_eq_left ((one_lt_w hn).2 t), ite_eq_left t]; rfl
          · rw [ite_eq_right (mt (one_lt_w hn).1 t), ite_eq_right t]; rfl
        · rintro ⟨a, -, -, -, a'⟩
          rcases e with e | e
          · exact absurd ((k_one hk).2 e) (BitVec.ne_of_lt a)
          · exact a' ((bw_one hn).2 e)
    obtain ⟨f1, f2, q, hh⟩ := key
    rw [to_far (k_le hk k1) q hh]
    refine ⟨fun t => ?_, fun t hz => ?_, fun t hi hz => ?_⟩
    · rw [f2 fun _ u => absurd u (not_lt.2 t), ite_eq_right (not_lt.2 t)]; exact (inf_like x).1
    · rw [f2 fun u _ => hz u, ite_eq_left t]; exact (inf_like x).2
    · rw [f1 hi t hz]; exact nan_sgn x nan_d
  · have r : ∀ n, Inf64 n → pi3F b W Q k n x = if Sgn64 x then -(if n < d64 0 then d64 0 else d64 0x8000000000000000) else
        if n < d64 0 then d64 0 else d64 0x8000000000000000 := fun n hn => by
      obtain ⟨e, q, hh⟩ := inf_n (k := k) (x := x) hn
      have cx := fin_w hx
      rw [to_far (k_le hk k1) q hh]
      have : farF b W Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x) = if n < d64 0 then d64 0 else d64 0x8000000000000000 := by
        unfold farF
        rw [aw_abs, aw_abs, e, ite_eq_right (BitVec.lt_irrefl _), ite_eq_right (BitVec.lt_asymm cx), ite_eq_right (mt (aw_zero hx).1 h0),
          ite_eq_right (BitVec.ne_of_lt cx), ite_eq_left rfl, ite_eq_right]
        rintro ⟨p, c⟩
        have p := (far_iff (abs_fin hx) (by rw [val_abs hx]; exact abs_pos.2 h0)).1 p
        rw [val_abs hx] at p
        rcases h with h | h
        · exact h.ne ((k_one hk).1 c)
        · exact absurd p (not_le.2 h)
      rw [this]
    rw [r _ (.inr rfl), r _ (.inl rfl), ite_eq_left (by decide +kernel : ninf64 < d64 0), ite_eq_right (by decide +kernel : ¬inf64 < d64 0)]
    exact zero_like x
  · obtain ⟨e, q, hh⟩ := inf_n (k := k) (x := x) hn
    rw [to_far (k_le hk k1) q hh]
    refine nan_sgn x (Eq.trans (congrArg _ ?_) nan_d)
    unfold farF
    rw [aw_abs, aw_abs, e, ite_eq_right (BitVec.lt_irrefl _)]
    rcases h with h | ⟨hx, e', h⟩
    · rw [inf_w h, ite_eq_right (BitVec.lt_irrefl _), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
    · obtain ⟨p, w⟩ := past hx h
      have cx := fin_w hx
      rw [ite_eq_right (BitVec.lt_asymm cx), ite_eq_right (big_w (n := n) w).2, ite_eq_right (BitVec.ne_of_lt cx), ite_eq_left rfl,
        ite_eq_left ⟨p, (k_one hk).2 e'⟩]
  · refine (pi3F_res hQ hI hk hn hx hd fun t => ?_).1
    rw [t, sin_zero] at hw; norm_num at hw
  · by_cases c : 0x3ff0000000000000#64 < aw k
    · unfold pi3F; rw [ite_eq_left c]; exact nan_or x
    · have h := h.resolve_left fun t => c (k_bad t)
      have q : ¬Quick n x := by
        rintro ⟨a, a', -⟩
        rcases h with h | h
        · exact absurd (nan_w h) (BitVec.lt_asymm a')
        · exact absurd (nan_w h) (BitVec.lt_asymm (BitVec.lt_trans a (by decide)))
      have hh : ¬Hot k n x := by
        rintro ⟨-, -, a, a', -⟩
        rcases h with h | h
        · exact absurd (nan_w h) (BitVec.lt_asymm (BitVec.lt_trans a' (by decide)))
        · exact absurd (nan_w h) (BitVec.lt_asymm (BitVec.lt_trans a (by decide)))
      rw [to_far c q hh]
      refine nan_sgn x (Eq.trans (congrArg _ ?_) nan_d)
      unfold farF
      by_cases c2 : 0x7ff0000000000000#64 < aw n
      · exact ite_eq_left c2
      · rw [ite_eq_right c2, aw_abs x]
        exact ite_eq_left (nan_w (h.resolve_left fun t => c2 (nan_w t)))

/-! ## The promises -/

/-- `Δ` stays off 0 in `Dom`. -/
private theorem dlow {k ν φ : ℝ} (hd : Dom k ν φ) : ∃ d : ℝ, 0 < d ∧ ∀ θ ∈ Set.uIcc 0 φ, d ≤ 1 - k ^ 2 * sin θ ^ 2 := by
  have m1 : k ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hd.1
  rcases hd.2 with h | ⟨h, -⟩
  · have c0 : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith only [(abs_lt.1 h).1], (abs_lt.1 h).2⟩
    refine ⟨cos φ ^ 2, pow_pos c0 2, fun θ hθ => ?_⟩
    have a : |θ| ≤ |φ| := by have := Set.abs_sub_left_of_mem_uIcc hθ; rwa [sub_zero, sub_zero] at this
    have b : cos φ ≤ cos θ := by
      rw [← cos_abs φ, ← cos_abs θ]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [h, pi_pos]) a
    have c := pow_le_pow_left₀ c0.le b 2
    have e := mul_le_mul_of_nonneg_right m1 (sq_nonneg (sin θ))
    linarith only [c, e, sin_sq_add_cos_sq θ]
  · have m : k ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) h (by norm_num)
    exact ⟨1 - k ^ 2, by linarith only [m], fun θ _ => by linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one θ) (sq_nonneg k)]⟩

private theorem zero_val (ν m : ℝ) : incP ν m 0 = 0 := by
  refine incP_eq (tendsto_const_nhds.congr fun ε => ?_)
  unfold cutP; exact intervalIntegral.integral_same.symm

/-- `gD` is `|φ·∂Π/∂φ|`. -/
private theorem gD_deriv {ν m φ d : ℝ} (dp : 0 < d) (hd : ∀ θ ∈ Set.uIcc 0 φ, d ≤ 1 - m * sin θ ^ 2)
    (hL : Filter.Tendsto (cutP ν m φ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP ν m φ))) (hw : 1 - ν * sin φ ^ 2 ≠ 0) :
    gD ν m φ = |φ * deriv (incP ν m) φ| := by
  rw [(incP_deriv dp hd hL hw).deriv, abs_mul]
  unfold gD piI dl
  rw [abs_inv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (1 - m * sin φ ^ 2)), div_eq_mul_inv]

private theorem at_zero (hx : Fin64 x) (h0 : val x = 0) {D : ℝ} (D0 : 0 ≤ D) : CondClose x (pi3 (val k) (val n) (val x)) D 0 := by
  refine .of_ulp hx ?_ D0
  unfold pi3
  rw [h0, zero_val, sub_self, abs_zero]
  exact mul_nonneg (by positivity) ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0))

/-- **Within `ulp Π + 2^-53·|φ·∂Π/∂φ|`.** -/
theorem pi3F_strong (hQ : QFn Q) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : Strong64 (pi3F b W Q) 0 := by
  intro k n x hk hn hx hd hw
  have D0 : 0 ≤ sensφ (val k) (val n) (val x) := abs_nonneg _
  by_cases h0 : val x = 0
  · rw [(pi3F_ends hQ hI).1 k n x hk hd.1 (not_nan_of_fin hn) hx h0]
    exact at_zero hx h0 D0
  · have hw' : 1 - val n * sin (val x) ^ 2 ≠ 0 := fun t => hw (by linarith only [t])
    obtain ⟨l, -, c⟩ := (pi3F_res (b := b) hQ hI hk hn hx hd h0).2 hw'
    obtain ⟨d, d0, hd⟩ := dlow hd
    exact c.mono (gD_nn _ _ _) (gD_deriv d0 hd l hw').le le_rfl

/-- **Within one ulp** for `ν ≤ 1`. -/
theorem pi3F_ulp (hQ : QFn Q) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : Ulp64 (pi3F b W Q) 0 := by
  intro k n x hk hn hx hd hw hu
  by_cases h0 : val x = 0
  · rw [(pi3F_ends hQ hI).1 k n x hk hd.1 (not_nan_of_fin hn) hx h0]
    exact at_zero hx h0 le_rfl
  · exact ((pi3F_res (b := b) hQ hI hk hn hx hd h0).2 fun t => hw (by linarith only [t])).2.1 hu

/-- **The promise.** -/
theorem pi3F_spec (hQ : QFn Q) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : Spec64 (pi3F b W Q) 0 := by
  refine ⟨fun k n x hk hn hx hd hw => ?_, pi3F_ends hQ hI⟩
  refine (pi3F_strong hQ hI k n x hk hn hx hd hw).mono (abs_nonneg _) ?_ le_rfl
  unfold sens
  exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))

end Mathri.Special.Ellint3.F64
