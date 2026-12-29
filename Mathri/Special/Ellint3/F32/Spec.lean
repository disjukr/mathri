/-
`ellint_3f`: the ends (`pi3F_ends`), and the three promises (`pi3F_strong`, `pi3F_ulp`, `pi3F_spec`).
-/
module

public import Mathri.Special.Ellint3.F32.Proof
import Mathri.F32.Class
import Mathri.F32.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 Mathri.Sin.Row FloatLib.Floats _root_.Real

variable {sinD cosD : Binary64 → Binary64} {p q : ℤ} {k n x : Binary32}

/-- `farF` answers unless `|k| < 1`, `ν` is finite and not 1, and `φ` is finite and at least `2^-12`. -/
private theorem to_far (b : Bool) (h : ax k < 0x3f800000#32 → 0x39800000#32 ≤ ax x → ax x < 0x7f800000#32 → ax n < 0x7f800000#32 → wd n = 0x3f800000#32) :
    pi3F b sinD cosD k n x = farF b sinD cosD k n x := by
  unfold pi3F
  by_cases c : hotW b k n x < 0x80000000#32
  · rw [ite_eq_left c]
    obtain ⟨a1, a2, a3, a4⟩ := (hot_iff b k n x).1 c
    refine ite_eq_left (h a1 a2 ?_ a4)
    cases b
    · exact a3
    · exact BitVec.lt_trans a3 (by decide)
  · exact ite_eq_right c

private theorem inf_big (h : ax x = 0x7f800000#32) : ¬ax x = 0#32 ∧ ¬ax x < 0x3fc90fdb#32 ∧ ¬ax x < 0x39800000#32 := by rw [h]; decide

private theorem far_inf (b : Bool) (hk : F32.Fin32 k) (k1 : |F32.val k| ≤ 1) (hn : F32.Fin32 n)
    (h : Inf32 x ∨ (F32.Fin32 x ∧ π / 2 ≤ |F32.val x| ∧ (|F32.val k| = 1 ∨ F32.val n = 1))) :
    pi3F b sinD cosD k n x = infF k n x ∧ (ax x = 0x7f800000#32 ↔ Inf32 x) := by
  have cn := fin_w hn
  have ck := k_le hk k1
  rcases h with h | ⟨hx, h, e⟩
  · obtain ⟨a, e⟩ := inf_w h
    refine ⟨?_, fun _ => h, fun _ => e⟩
    rw [to_far b fun _ _ t _ => absurd t (by rw [e]; decide)]
    unfold farF
    rw [ite_eq_right ck, ite_eq_right cn.1, ite_eq_right a, ite_eq_right (inf_big e).1, ite_eq_right cn.2, ite_eq_right (inf_big e).2.2, ite_eq_right (inf_big e).2.1,
      ite_eq_left e]
  · have cx := fin_w hx
    have cp : ¬ax x < 0x3fc90fdb#32 := fun t => absurd ((pi_w hx).1 t) (not_lt.2 h)
    have ct : ¬ax x < 0x39800000#32 := fun t => cp (BitVec.lt_trans t (by decide))
    have c0 : ¬ax x = 0#32 := fun t => cp (by rw [t]; decide)
    refine ⟨?_, fun t => absurd t cx.2, fun t => absurd (inf_w t).2 cx.2⟩
    rw [to_far b fun t _ _ _ => (wd_one hn).2 (e.resolve_left fun u => absurd ((k_one hk).2 u) (BitVec.ne_of_lt t))]
    unfold farF
    rw [ite_eq_right ck, ite_eq_right cn.1, ite_eq_right cx.1, ite_eq_right c0, ite_eq_right cn.2, ite_eq_right ct, ite_eq_right cp,
      ite_eq_right cx.2]
    by_cases c : ax k = 0x3f800000#32
    · exact ite_eq_left c
    · rw [ite_eq_right c]
      exact ite_eq_left ((wd_one hn).2 (e.resolve_left fun u => c ((k_one hk).2 u)))

private theorem gt_one (hn : F32.Fin32 n) : one < extF n ↔ 1 < F32.val n := by
  have o : Fin64 one ∧ val one = 1 := by
    obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by exact_mod_cast e⟩
  rw [lt_iff o.1 (ext_spec hn).1, o.2, (ext_spec hn).2]

private theorem nan_nan : ExecFloat.Binary.isNaN F32.nan32 = true := F32.nan32_isNaN

private theorem far_nu (b : Bool) (hk : F32.Fin32 k) (k1 : |F32.val k| ≤ 1) (hn : Inf32 n) (hx : ¬0x7f800000#32 < ax x) (h0 : ¬ax x = 0#32) :
    pi3F b sinD cosD k n x = nuF k n x := by
  obtain ⟨a, e⟩ := inf_w hn
  rw [to_far b fun _ _ _ t => absurd t (by rw [e]; decide)]
  unfold farF
  rw [ite_eq_right (k_le hk k1), ite_eq_right a, ite_eq_right hx, ite_eq_right h0, ite_eq_left e]

theorem pi3F_ends (b : Bool) (hs : Sin.SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) : Ends32 (pi3F b sinD cosD) := by
  refine ⟨fun k n x hk k1 hn hx h0 => ?_, fun k n x hk k1 hn h => ?_, fun k x hk k1 hx h0 h => ?_, fun k n x hk k1 hn h => ?_,
    fun k n x hk hn hx hd hw => ?_, fun k n x h => ?_⟩
  · have e := (ax_zero hx).2 h0
    rw [to_far b fun _ t _ _ => absurd t (by rw [e]; decide)]
    unfold farF
    rw [ite_eq_right (k_le hk k1), ite_eq_right (fin_or hn), ite_eq_right (fin_w hx).1, ite_eq_left e]
  · obtain ⟨e, i⟩ := far_inf (sinD := sinD) (cosD := cosD) b hk k1 hn h
    rw [e]
    unfold infF
    refine ⟨fun t => ?_, fun t hz => ?_, fun t hi hz => ?_⟩
    · rw [ite_eq_right (mt (gt_one hn).1 (not_lt.2 t))]; exact (inf_like x).1
    · rw [ite_eq_left ((gt_one hn).2 t)]
      by_cases c : ax x = 0x7f800000#32
      · rw [ite_eq_left c, ite_eq_right (mt (ax_zero hk).1 (hz (i.1 c)))]; exact (inf_like x).2
      · rw [ite_eq_right c]; exact (inf_like x).2
    · rw [ite_eq_left ((gt_one hn).2 t), ite_eq_left (i.2 hi), ite_eq_left ((ax_zero hk).2 hz)]; exact nan_nan
  · have r : ∀ n, Inf32 n → pi3F b sinD cosD k n x = ofW32 ((wd x ^^^ (wd n ^^^ 0xffffffff#32)) &&& 0x80000000#32) := fun n hn => by
      rw [far_nu b hk k1 hn (fin_w hx).1 (mt (ax_zero hx).1 h0)]
      unfold nuF
      rw [ite_eq_right (fin_w hx).2]
      by_cases c : ax k = 0x3f800000#32
      · rw [ite_eq_left c, ite_eq_left ((pi_w hx).2 (h.resolve_left fun t => t.ne ((k_one hk).1 c)))]
      · rw [ite_eq_right c]
    rw [r _ (.inr rfl), r _ (.inl rfl)]
    exact zero_like x
  · rcases h with h | ⟨hx, e, h⟩
    · obtain ⟨a, e⟩ := inf_w h
      rw [far_nu b hk k1 hn a (inf_big e).1]
      unfold nuF
      rw [ite_eq_left e]; exact nan_nan
    · have cp : ¬ax x < 0x3fc90fdb#32 := fun t => absurd ((pi_w hx).1 t) (not_lt.2 h)
      rw [far_nu b hk k1 hn (fin_w hx).1 fun t => cp (by rw [t]; decide)]
      unfold nuF
      rw [ite_eq_right (fin_w hx).2, ite_eq_left ((k_one hk).2 e), ite_eq_right cp]; exact nan_nan
  · refine (pi3F_res b hs hc hp hq hk hn hx hd fun t => ?_).num
    rw [t, sin_zero] at hw; norm_num at hw
  · have e : pi3F b sinD cosD k n x = F32.nan32 := by
      rw [to_far b fun a1 _ a3 a4 => ?_]
      · unfold farF
        by_cases c1 : 0x3f800000#32 < ax k
        · exact ite_eq_left c1
        rw [ite_eq_right c1]
        by_cases c2 : 0x7f800000#32 < ax n
        · exact ite_eq_left c2
        rw [ite_eq_right c2]
        exact ite_eq_left (nan_w ((h.resolve_left fun t => c1 (k_bad t)).resolve_left fun t => c2 (nan_w t)))
      · rcases h with h | h | h
        · exact absurd (k_bad h) (BitVec.lt_asymm a1)
        · exact absurd (nan_w h) (BitVec.lt_asymm a4)
        · exact absurd (nan_w h) (BitVec.lt_asymm a3)
    rw [e]; exact nan_nan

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

/-- **Within `ulp Π + 2^-24·|φ·∂Π/∂φ|`.** -/
theorem pi3F_strong (b : Bool) (hs : Sin.SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) : Strong32 (pi3F b sinD cosD) 0 := by
  intro k n x hk hn hx hd hw
  have D0 : 0 ≤ sensφ (F32.val k) (F32.val n) (F32.val x) := abs_nonneg _
  by_cases h0 : F32.val x = 0
  · rw [(pi3F_ends b hs hc hp hq).1 k n x hk hd.1 (F32.not_nan_of_fin hn) hx h0]
    refine .of_ulp hx ?_ D0
    unfold pi3
    rw [h0, zero_val, sub_self, abs_zero]
    exact mul_nonneg (by positivity) ((mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge 0))
  · have r := pi3F_res b hs hc hp hq hk hn hx hd h0
    have hw' : 1 - F32.val n * sin (F32.val x) ^ 2 ≠ 0 := fun t => hw (by linarith only [t])
    rcases r with ⟨y, e, f, g⟩ | r
    · obtain ⟨d, d0, hd⟩ := dlow hd
      rw [e]
      exact (g hw').cond (gR_deriv d0 hd (g hw').lim hw')
    · refine (Res.pure' r).mono le_rfl D0 le_rfl

/-- **Within one ulp** for `ν ≤ 1`, and before a pole. -/
theorem pi3F_ulp (b : Bool) (hs : Sin.SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) : Ulp32 (pi3F b sinD cosD) 0 := by
  intro k n x hk hn hx hd hw hu
  by_cases h0 : F32.val x = 0
  · rw [(pi3F_ends b hs hc hp hq).1 k n x hk hd.1 (F32.not_nan_of_fin hn) hx h0]
    refine .of_ulp hx ?_ le_rfl
    unfold pi3
    rw [h0, zero_val, sub_self, abs_zero]
    exact mul_nonneg (by positivity) ((mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge 0))
  · exact (pi3F_res b hs hc hp hq hk hn hx hd h0).pure (fun t => hw (by linarith only [t])) hu

/-- **The promise.** -/
theorem pi3F_spec (b : Bool) (hs : Sin.SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) : Spec32 (pi3F b sinD cosD) 0 := by
  refine ⟨fun k n x hk hn hx hd hw => ?_, pi3F_ends b hs hc hp hq⟩
  refine (pi3F_strong b hs hc hp hq k n x hk hn hx hd hw).mono (abs_nonneg _) ?_ le_rfl
  unfold sens
  exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))

end Mathri.Special.Ellint3.F32
