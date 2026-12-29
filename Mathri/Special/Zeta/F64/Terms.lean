/-
The powers of `zeta(s, q)` with direct terms: each is the pair of `x^-s` for an `x` next to `q + n` (`term`, `last`),
and no larger than the first (`Pk.le`).
-/
module

public import Mathri.Special.Zeta.F64.Rest
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The arguments of `nearF`. -/
structure Dom (s q : Binary64) : Prop where
  fs : Fin64 s
  fq : Fin64 q
  s0 : 1 + 1 / 2 ^ 52 ≤ val s
  s1 : val s ≤ 2048
  q0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val q
  q1 : val q ≤ 2 ^ 13
  r : val q ≤ 14 * val s

theorem Dom.pos {s q : Binary64} (D : Dom s q) : 0 < val q := lt_of_lt_of_le (two_zpow_pos _) D.q0
theorem Dom.one {s q : Binary64} (D : Dom s q) : 1 < val s := by
  have := D.s0; have e : (0 : ℝ) < 1 / 2 ^ 52 := by positivity
  linarith only [this, e]

/-- `P` is the pair of `2^K·x^-s`. -/
structure Pk (K : ℤ) (s x : ℝ) (P : Binary64 × Binary64 × Binary64) : Prop where
  x0 : 0 < x
  T : Trm (2 ^ K * x ^ (-s)) P.1 P.2.1
  fth : Fin64 P.2.2
  near : |val P.2.2 - -s * Real.logb 2 x| ≤ 1 / 70
  z : val P.2.2 < -880 - K → val P.1 = 0
  nz : -880 - K ≤ (val P.2.2 : ℝ) → val P.1 ≠ 0

theorem Trm.le {Y : ℝ} {T W : Binary64} (h : Trm Y T W) : val T ≤ 1002 / 1000 * Y := by
  have Y0 := h.Y0
  rcases h.cs with ⟨a, -⟩ | ⟨a, b⟩
  · rw [a]; positivity
  · have T0 := (two_zpow_pos _).trans_le a
    have h1 := (abs_le.1 h.aW).1
    have h2 := (abs_le.1 b).1
    linarith only [h1, h2, T0]

theorem Trm.ge {Y : ℝ} {T W : Binary64} (h : Trm Y T W) (h0 : val T ≠ 0) : Y ≤ 1002 / 1000 * val T := by
  rcases h.cs with ⟨a, -⟩ | ⟨a, b⟩
  · exact (h0 a).elim
  · have T0 := (two_zpow_pos _).trans_le a
    have h1 := (abs_le.1 h.aW).2
    have h2 := (abs_le.1 b).2
    linarith only [h1, h2, T0]

theorem Trm.err {Y : ℝ} {T W : Binary64} (h : Trm Y T W) :
    |Y - (val T + val W)| ≤ val T * (1 / 2 ^ 55 - 1 / 2 ^ 62) + (2 : ℝ) ^ (-879 : ℤ) := by
  rcases h.cs with ⟨a, b⟩ | ⟨a, b⟩
  · have w := h.aW
    rw [a, mul_zero] at w
    rw [a, abs_eq_zero.1 (le_antisymm w (abs_nonneg _)), add_zero, sub_zero, zero_mul, zero_add, abs_of_pos h.Y0]
    exact b
  · exact b.trans (le_add_of_nonneg_right (two_zpow_pos _).le)

/-- A smaller power has the smaller leading part. -/
theorem Pk.le {K : ℤ} {s x x' : ℝ} {P P' : Binary64 × Binary64 × Binary64} (h : Pk K s x P) (h' : Pk K s x' P')
    (hr : x' ^ (-s) ≤ 14 / 15 * x ^ (-s)) : val P'.1 ≤ val P.1 := by
  by_cases c : val P'.1 = 0
  · rw [c]; exact h.T.T0
  have l0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have t1 : -880 - K ≤ (val P'.2.2 : ℝ) := not_lt.1 fun g => c (h'.z g)
  have p' := Real.rpow_pos_of_pos h'.x0 (-s)
  have p := Real.rpow_pos_of_pos h.x0 (-s)
  have lg : -s * Real.logb 2 x' + 1 / 15 ≤ -s * Real.logb 2 x := by
    have a := Real.log_le_log p' hr
    rw [Real.log_mul (by norm_num) p.ne', Real.log_rpow h'.x0, Real.log_rpow h.x0] at a
    have b := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 14 / 15 by norm_num)
    have c : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith only [this]
    unfold Real.logb
    rw [← mul_div_assoc, ← mul_div_assoc, div_add' _ _ _ l0.ne', div_le_div_iff_of_pos_right l0]
    linarith only [a, b, c]
  have t0 : -880 - K ≤ (val P.2.2 : ℝ) := by
    have a := (abs_le.1 h.near).1
    have b := (abs_le.1 h'.near).2
    linarith only [a, b, lg, t1]
  have g := h.T.ge (h.nz t0)
  have g' := h'.T.cs
  rcases g' with ⟨a, -⟩ | ⟨a, b⟩
  · exact (c a).elim
  have T0 := (two_zpow_pos _).trans_le a
  have h1 := (abs_le.1 h'.T.aW).1
  have h2 := (abs_le.1 b).1
  have h3 := mul_le_mul_of_nonneg_left hr (two_zpow_pos K).le
  linarith only [g, h1, h2, h3, T0]

theorem two_pow_K (K : ℤ) (hK : K = 0 ∨ K = 256) : (1 : ℝ) ≤ 2 ^ K := by
  rcases hK with h | h <;> rw [h] <;> norm_num

/-- The scale. -/
theorem scl (q : Binary64) (fq : Fin64 q) : ∃ K : ℤ, Scl (upF q) (thrF q) K ∧ Fin64 (backF q) ∧ val (backF q) = 2 ^ (-K) ∧
    ((K = 0 ∧ val q ≤ 1) ∨ (K = 256 ∧ 1 < val q)) := by
  obtain ⟨f1, e1⟩ := v1
  have a := of_decodes (w := wLo) (q := -1136) (by decide +kernel)
  have b := of_decodes (w := wLo1) (q := -880) (by decide +kernel)
  have c := of_decodes (w := wBack) (q := 1 / 2 ^ 256) (by decide +kernel)
  by_cases h : d64 wOne < q
  · refine ⟨256, ?_, ?_, ?_, .inr ⟨rfl, by rwa [← e1, ← lt_iff f1 fq]⟩⟩
    · unfold upF thrF
      rw [ite_eq_left h, ite_eq_left h]
      exact ⟨a.1, .inr ⟨rfl, rfl, by rw [show val (d64 wLo) = ((-1136 : ℚ) : ℝ) from a.2]; norm_num⟩⟩
    · unfold backF; rw [ite_eq_left h]; exact c.1
    · unfold backF; rw [ite_eq_left h, show val (d64 wBack) = ((1 / 2 ^ 256 : ℚ) : ℝ) from c.2]; norm_num
  · refine ⟨0, ?_, ?_, ?_, .inl ⟨rfl, not_lt.1 (by rwa [← e1, ← lt_iff f1 fq])⟩⟩
    · unfold upF thrF
      rw [ite_eq_right h, ite_eq_right h]
      exact ⟨b.1, .inl ⟨rfl, rfl, by rw [show val (d64 wLo1) = ((-880 : ℚ) : ℝ) from b.2]; norm_num⟩⟩
    · unfold backF; rw [ite_eq_right h]; exact f1
    · unfold backF; rw [ite_eq_right h, e1]; norm_num

/-- `pk_spec` for the exponent `-s`. -/
theorem pk_neg (b : Bool) {up : BitVec 64} {thr s dl X : Binary64} {K : ℤ} (S : Scl up thr K) (fs : Fin64 s) (s0 : 1 ≤ val s)
    (s1 : val s ≤ 2048) (fX : Fin64 X) (hX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X) (fd : Fin64 dl) {x : ℝ} (x0 : 0 < x)
    (h : (val dl = 0 ∧ x = val X) ∨ (1 + 1 / 300 ≤ val X ∧ |val dl| ≤ 1 / 2 ^ 42 ∧
      |Real.logb 2 x - Real.logb 2 (val X) - val dl| ≤ 1 / 2 ^ 93)) (one : val X = 1 → K = 0)
    (hi : -val s * Real.logb 2 x + K ≤ 900) : Pk K (val s) x (pkF b up thr (-s) dl X) := by
  have v := val_neg fs
  have a : |val (-s)| = val s := by rw [v, abs_neg, abs_of_pos (by linarith only [s0])]
  obtain ⟨h1, h2, h3, h4, h5⟩ := pk_spec b S fX hX fd x0 h (neg_fin fs) (by rw [a]; exact le_trans (by norm_num) s0)
    (by rw [a]; exact s1) one (by rw [v]; exact hi)
  rw [v] at h1 h3
  exact ⟨x0, h1, h2, h3, h4, h5⟩

/-- `x^-s` for `x ≥ q + 1`. -/
theorem ratio {s q x : ℝ} (hs : 1 ≤ s) (hq : 0 < q) (hx : q + 1 ≤ x) (hr : q ≤ 14 * s) : x ^ (-s) ≤ 14 / 15 * q ^ (-s) := by
  have x0 : 0 < x := by linarith only [hq, hx]
  have e : x = q * (1 + (x - q) / q) := by field_simp; ring
  have t : 1 / 14 ≤ s * ((x - q) / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ x - q by linarith only [hx]) (show 0 ≤ s by linarith only [hs])
    linarith only [this, hr]
  have d : 0 ≤ (x - q) / q := div_nonneg (by linarith only [hx]) hq.le
  have b := one_add_mul_self_le_rpow_one_add (s := (x - q) / q) (by linarith only [d]) hs
  have p := Real.rpow_pos_of_pos hq (-s)
  rw [e, Real.mul_rpow hq.le (by linarith only [d]), Real.rpow_neg (x := 1 + (x - q) / q) (by linarith only [d]) s, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ p.le
  rw [inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith only [d]) _) (by norm_num)]
  norm_num; linarith only [b, t]

/-- `x^-s` is `s`-Lipschitz above 1. -/
theorem lip {s u v : ℝ} (hs : 1 ≤ s) (hu : 1 ≤ u) (hv : 1 ≤ v) : |u ^ (-s) - v ^ (-s)| ≤ s * |u - v| := by
  have key : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v → |u ^ (-s) - v ^ (-s)| ≤ s * |u - v| := by
    intro u v hu h
    have u0 : 0 < u := by linarith only [hu]
    have v0 : 0 < v := by linarith only [hu, h]
    have m := Real.rpow_le_rpow_of_nonpos u0 h (by linarith only [hs] : -s ≤ 0)
    rw [abs_of_nonneg (sub_nonneg.2 m), abs_of_nonpos (by linarith only [h])]
    have t0 : 0 ≤ u / v := by positivity
    have b := one_add_mul_self_le_rpow_one_add (s := u / v - 1) (by linarith only [t0]) hs
    rw [show 1 + (u / v - 1) = u / v by ring, Real.div_rpow u0.le v0.le] at b
    have e : u ^ (-s) - v ^ (-s) = u ^ (-s) * (1 - u ^ s / v ^ s) := by
      have := Real.rpow_pos_of_pos u0 s
      have := Real.rpow_pos_of_pos v0 s
      rw [Real.rpow_neg u0.le, Real.rpow_neg v0.le]; field_simp
    have l1 : u ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith only [hs])
    have p1 := Real.rpow_nonneg u0.le (-s)
    have d : 1 - u / v ≤ v - u := by
      rw [show 1 - u / v = (v - u) / v by field_simp, div_le_iff₀ v0]
      have := mul_le_mul_of_nonneg_left (show 1 ≤ v by linarith only [hu, h]) (sub_nonneg.2 h)
      linarith only [this]
    have d0 : 0 ≤ s * (v - u) := mul_nonneg (by linarith only [hs]) (sub_nonneg.2 h)
    have f : 1 - u ^ s / v ^ s ≤ s * (v - u) := by
      have := mul_le_mul_of_nonneg_left d (show 0 ≤ s by linarith only [hs]); linarith only [b, this]
    rw [e]
    calc _ ≤ u ^ (-s) * (s * (v - u)) := mul_le_mul_of_nonneg_left f p1
      _ ≤ 1 * (s * (v - u)) := mul_le_mul_of_nonneg_right l1 d0
      _ = _ := by ring
  rcases le_total u v with h | h
  · exact key hu h
  · rw [abs_sub_comm, abs_sub_comm u]; exact key hv h

private theorem hi_of {s x : ℝ} {K : ℤ} (hs : 1 ≤ s) (hx : 1 ≤ x) (hK : K = 0 ∨ K = 256) : -s * Real.logb 2 x + K ≤ 900 := by
  have := mul_nonneg (show 0 ≤ s by linarith only [hs]) (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx)
  rcases hK with h | h <;> rw [h] <;> push_cast <;> linarith only [this]

theorem cw : Fin64 (d64 wT8) ∧ val (d64 wT8) = 1 / 256 := by
  have := of_decodes (w := wT8) (q := 1 / 256) (by decide +kernel)
  exact ⟨this.1, by rw [show val (d64 wT8) = ((1 / 256 : ℚ) : ℝ) from this.2]; norm_num⟩

/-- **The direct terms** `n ≥ 1`. -/
theorem term (b : Bool) {s q : Binary64} (D : Dom s q) {K : ℤ} (S : Scl (upF q) (thrF q) K)
    (hK : (K = 0 ∧ val q ≤ 1) ∨ (K = 256 ∧ 1 < val q)) {n : ℕ} (n1 : 1 ≤ n) (n7 : n ≤ 7) {c : Binary64}
    (hc : (c = (q - qhF q) * d64 wC ∧ (n = 1 → 1 / 256 ≤ val q)) ∨ (n = 1 ∧ val q < 1 / 256 ∧ c = d64 0)) :
    ∃ x, Pk K (val s) x (pkF b (upF q) (thrF q) (-s) (c / (qhF q + d64 (wN n))) (qhF q + d64 (wN n))) ∧
      x ^ (-val s) ≤ 14 / 15 * val q ^ (-val s) ∧
      |x ^ (-val s) - (val q + n) ^ (-val s)| ≤ if n = 1 then 101 / 100 / 2 ^ 59 * val q ^ (-val s) else 0 := by
  have q0 := D.pos
  have s0 := D.one.le
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have kk : K = 0 ∨ K = 256 := hK.imp And.left And.left
  obtain ⟨-, h0, -, vl, l1, l2, gr⟩ := split D.fq q0 D.q1
  obtain ⟨fX, vX⟩ := gr n n1 n7
  have X1 : 1 ≤ val (qhF q + d64 (wN n)) := by rw [vX]; linarith only [h0, n1']
  have hX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (qhF q + d64 (wN n)) :=
    le_trans (by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ 0 by norm_num)) X1
  rw [vl] at l1 l2
  have one : val (qhF q + d64 (wN n)) = 1 → K = 0 := fun h => by
    rcases hK with k | k
    · exact k.1
    · exfalso
      rw [vX] at h
      have := (abs_le.1 l1).2
      linarith only [this, h, k.2, n1', D.q1]
  have pQ := Real.rpow_pos_of_pos q0 (-val s)
  rcases hc with ⟨hc, hn⟩ | ⟨hn1, hq, hc⟩
  · obtain ⟨⟨fd, d1, d2⟩, -⟩ := dl D.fq q0 D.q1 n1 n7 v1.1 v1.2
    refine ⟨val q + n, ?_, ratio s0 q0 (by linarith only [n1']) D.r, ?_⟩
    · rw [hc]
      refine pk_neg b S D.fs s0 D.s1 fX hX fd (by linarith only [q0, n1']) (.inr ⟨?_, d1, d2⟩) one
        (hi_of s0 (by linarith only [q0, n1']) kk)
      rw [vX]
      by_cases c1 : n = 1
      · have a := hn c1
        have := (abs_le.1 l1).2
        rw [c1]; push_cast
        linarith only [this, a, D.q1]
      · have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        linarith only [this, h0]
    · rw [sub_self, abs_zero]; split_ifs <;> positivity
  · subst hn1
    have k0 : K = 0 := by
      rcases hK with k | k
      · exact k.1
      · exfalso; linarith only [k.2, hq]
    have zf : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
      have := of_decodes (w := 0) (q := 0) (by decide +kernel)
      exact ⟨this.1, by rw [show val (d64 0) = ((0 : ℚ) : ℝ) from this.2]; norm_num⟩
    have X0 : val (qhF q + d64 (wN 1)) ≠ 0 := by linarith only [X1]
    have fd : Fin64 (d64 0 / (qhF q + d64 (wN 1))) := div_fin zf.1 fX X0 (by rw [zf.2, zero_div, abs_zero]; positivity)
    have vd : val (d64 0 / (qhF q + d64 (wN 1))) = 0 := by
      rw [div_val fX fd, zf.2, zero_div]; exact roundAt_of_onGrid onGrid_zero
    -- `q^-s ≥ 255 s`
    have big : 255 * val s ≤ val q ^ (-val s) := by
      have m := Real.rpow_le_rpow_of_nonpos q0 hq.le (by linarith only [s0] : -val s ≤ 0)
      refine le_trans ?_ m
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), show ((1 : ℝ) / 256)⁻¹ = 1 + 255 by norm_num]
      have b := one_add_mul_self_le_rpow_one_add (s := (255 : ℝ)) (by norm_num) s0
      linarith only [b]
    refine ⟨val (qhF q + d64 (wN 1)), ?_, ?_, ?_⟩
    · rw [hc]
      exact pk_neg b S D.fs s0 D.s1 fX hX fd (by linarith only [X1]) (.inl ⟨vd, rfl⟩) one (hi_of s0 X1 kk)
    · have := Real.rpow_le_one_of_one_le_of_nonpos X1 (by linarith only [s0] : -val s ≤ 0)
      linarith only [this, big, s0]
    · rw [ite_eq_left rfl]
      refine (lip s0 X1 (by push_cast; linarith only [q0])).trans ?_
      rw [vX, abs_sub_comm, show val q + ((1 : ℕ) : ℝ) - (val (qhF q) + ((1 : ℕ) : ℝ)) = val q - val (qhF q) by ring]
      have := mul_le_mul_of_nonneg_left (l2 hq) (show 0 ≤ val s by linarith only [s0])
      linarith only [this, big, s0]

/-- **The last power**, with a product for the quotient. -/
theorem last (b : Bool) {s q : Binary64} (D : Dom s q) {K : ℤ} (S : Scl (upF q) (thrF q) K)
    (hK : (K = 0 ∧ val q ≤ 1) ∨ (K = 256 ∧ 1 < val q)) :
    Pk K (val s) (val q + 7) (pkF b (upF q) (thrF q) (-s) ((q - qhF q) * d64 wC * (d64 wOne / (qhF q + d64 (wN 7))))
      (qhF q + d64 (wN 7))) := by
  have q0 := D.pos
  have s0 := D.one.le
  obtain ⟨-, h0, -, vl, l1, l2, gr⟩ := split D.fq q0 D.q1
  obtain ⟨fX, vX⟩ := gr 7 (by norm_num) le_rfl
  have X1 : 7 ≤ val (qhF q + d64 (wN 7)) := by rw [vX]; push_cast; linarith only [h0]
  have hX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (qhF q + d64 (wN 7)) :=
    le_trans (by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ 0 by norm_num))
      (show (1 : ℝ) ≤ _ by linarith only [X1])
  obtain ⟨-, fd, d1, d2⟩ := dl D.fq q0 D.q1 (n := 7) (by norm_num) le_rfl v1.1 v1.2
  push_cast at d2
  exact pk_neg b S D.fs s0 D.s1 fX hX fd (by linarith only [q0]) (.inr ⟨by linarith only [X1], d1, d2⟩)
    (fun h => by exfalso; linarith only [h, X1]) (hi_of s0 (by linarith only [q0]) (hK.imp And.left And.left))

end Mathri.Special.Zeta.F64
