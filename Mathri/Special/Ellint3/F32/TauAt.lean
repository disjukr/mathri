/-
`T/sin φ` of `ellint_3f` for `ν ≤ 1` (`tauB_at`): the arctangent.
-/
module

public import Mathri.Special.Ellint3.F32.Tau
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem pi2 : Fin64 (d64 0x3ff921fb54442d18) ∧ |val (d64 0x3ff921fb54442d18) - Real.pi / 2| ≤ 1 / 2 ^ 52 := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [show val (d64 0x3ff921fb54442d18) = val (ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18) from rfl, e]
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  rw [abs_le]; push_cast; constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]

private theorem quot_le {x y : Binary64} {X Y k : ℝ} {n : ℕ} (hx : Ap k n x X) (hy : Ap k n y Y) (Y0 : 0 < Y) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 19) (hn : 2 * n ≤ 1000)
    (h : val x ≤ val y) : val (x / y) ≤ 1 := by
  have q := hx.div hy Y0 k0 k0 (hk.trans (by norm_num)) (hk.trans (by norm_num)) (by omega)
  have y0 : 0 < val y := by
    have := (abs_le.1 hy.err).1
    have d : k / 2 ^ 52 * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right (by norm_num at hk ⊢; linarith only [hk]) Y0.le
    linarith only [this, d, Y0]
  rw [div_val hy.fin q.fin]
  have := Formats.BinaryInterchange.Model.roundAt_mono fmt (show val x / val y ≤ 1 from (div_le_one y0).2 h)
  rwa [roundAt_of_onGrid (show OnGrid (1 : ℝ) by exact_mod_cast onGrid_int 1 (by norm_num))] at this

/-- Where the computed order is not the true one, the two are close. -/
private theorem near_one {x y : Binary64} {X Y : ℝ} (hx : Ap 5124 210 x X) (hy : Ap 5124 210 y Y) (Y0 : 0 < Y) (h : X ≤ Y) (h' : val y ≤ val x) :
    1 - X / Y ≤ 10248 / 2 ^ 52 := by
  have a := (abs_le.1 hx.err).2
  have b := (abs_le.1 hy.err).1
  rw [show 1 - X / Y = (Y - X) / Y by field_simp, div_le_iff₀ Y0]
  linarith only [a, b, h, h']

/-- `π/2 - a` or `a` against the arctangent. -/
private theorem pick {A : Binary64} {Q τ : ℝ} (a : Ap 20505 191 A (Real.arctan Q)) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1) :
    (Fin64 (d64 0x3ff921fb54442d18 - A) ∧ (τ = Real.pi / 2 - Real.arctan Q ∨ τ = Real.arctan Q ∧ 1 - Q ≤ 10248 / 2 ^ 52 →
      |val (d64 0x3ff921fb54442d18 - A) - τ| ≤ 50000 / 2 ^ 52 * τ)) ∧
    (τ = Real.arctan Q ∨ τ = Real.pi / 2 - Real.arctan Q ∧ 1 - Q ≤ 10248 / 2 ^ 52 → |val A - τ| ≤ 50000 / 2 ^ 52 * τ) := by
  obtain ⟨fp, ep⟩ := pi2
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have L0 := a.nn
  have L1 : Real.arctan Q ≤ Real.pi / 4 := by rw [← Real.arctan_one]; exact Real.arctan_mono Q1
  have n1 := (atan_near (a := 1) Q0 Q1).1
  rw [Real.arctan_one, abs_of_nonneg (by linarith only [L1]), abs_of_nonneg (by linarith only [Q1])] at n1
  have ea := a.err
  have bA : |val A| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val A) (Real.arctan Q)
    rw [abs_of_nonneg L0] at this
    norm_num at this ea p2 ⊢; linarith only [this, ea, L1, p2]
  have bp : |val (d64 0x3ff921fb54442d18)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (d64 0x3ff921fb54442d18)) (Real.pi / 2)
    rw [abs_of_nonneg (by linarith only [p1] : 0 ≤ Real.pi / 2)] at this
    norm_num at this ep p2 ⊢; linarith only [this, ep, p2]
  have bs := (abs_sub (val (d64 0x3ff921fb54442d18)) (val A)).trans (add_le_add bp bA)
  obtain ⟨f, e⟩ := sub_ok fp a.fin (bs.trans (by norm_num))
  have r := rn_err (val (d64 0x3ff921fb54442d18) - val A)
  rw [← e] at r
  have ep := abs_le.1 ep
  have ea := abs_le.1 ea
  have r := abs_le.1 r
  refine ⟨⟨f, fun h => ?_⟩, fun h => ?_⟩ <;> rw [abs_le]
  · rcases h with h | ⟨h, g⟩ <;> rw [h] <;> norm_num at ep ea r bs p1 p2 L1 n1 h ⊢
    · constructor <;> linarith only [ep.1, ep.2, ea.1, ea.2, r.1, r.2, bs, p1, p2, L0, L1]
    · norm_num at g
      constructor <;> linarith only [ep.1, ep.2, ea.1, ea.2, r.1, r.2, bs, p1, p2, L0, L1, n1, g]
  · rcases h with h | ⟨h, g⟩ <;> rw [h] <;> norm_num at ea p1 p2 L1 n1 h ⊢
    · constructor <;> linarith only [ea.1, ea.2, L0]
    · norm_num at g
      constructor <;> linarith only [ea.1, ea.2, p1, p2, L0, L1, n1, g]

/-- The arctangent of `B/E`, over `B`. -/
theorem at_core {b E' : Binary64} {B E : ℝ} (hb : Ap 1040 210 b B) (hE : Ap 5124 128 E' E) (B0 : 1 / 2 ^ 160 ≤ B) (B1 : B ≤ 2 ^ 66) (E0 : 1 / 2 ^ 74 ≤ E) (E1 : E ≤ 1) :
    Ap 51100 420 ((if E' < b then d64 0x3ff921fb54442d18 - atn (mn E' b / mx E' b) else atn (mn E' b / mx E' b)) / b) (Real.arctan (B / E) / B) := by
  have Bp : 0 < B := lt_of_lt_of_le (by positivity) B0
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  have hb' := hb.mono (by norm_num : (1040 : ℝ) ≤ 5124) (le_refl 210)
  have hE' := hE.mono (le_refl (5124 : ℝ)) (by norm_num : 128 ≤ 210)
  obtain ⟨lo, vl⟩ := mn_ap (by norm_num) (by norm_num) hE' hb'
  obtain ⟨hi, vh⟩ := mx_ap (by norm_num) hE' hb'
  have M0 : 0 < max E B := lt_max_of_lt_left Ep
  have m0 : 0 < min E B := lt_min Ep Bp
  have q := lo.div hi M0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q1 := quot_le lo hi M0 (by norm_num) (by norm_num) (by norm_num) (by rw [vl, vh]; exact min_le_max)
  set Q := min E B / max E B with hQ
  have Q1 : Q ≤ 1 := (div_le_one M0).2 min_le_max
  have Qlo : 1 / 2 ^ 190 ≤ Q := by
    rw [hQ]
    rcases le_total B E with h | h
    · rw [min_eq_right h, max_eq_left h, le_div_iff₀ Ep]
      exact (mul_le_mul_of_nonneg_left E1 (by positivity)).trans (le_trans (by norm_num) B0)
    · rw [min_eq_left h, max_eq_right h, le_div_iff₀ Bp]
      exact (mul_le_mul_of_nonneg_left B1 (by positivity)).trans (le_trans (by norm_num) E0)
  have a := at_ap (q.range Qlo (Q1.trans (by norm_num))) Q1 q1 (by norm_num) (by norm_num) le_rfl
  have a := a.mono (by norm_num : (2 : ℝ) * (5124 + 5124 + 2) + 5 ≤ 20505) (le_refl _)
  set A := atn (mn E' b / mx E' b)
  have Q0 : 0 ≤ Q := le_trans (by positivity) Qlo
  obtain ⟨⟨f1, g1⟩, g2⟩ := pick (τ := Real.arctan (B / E)) a Q0 Q1
  have fA := a.fin
  have t1 : E ≤ B → Real.arctan (B / E) = Real.pi / 2 - Real.arctan Q := fun h => by
    rw [hQ, min_eq_left h, max_eq_right h, ← Real.arctan_inv_of_pos (div_pos Ep Bp), inv_div]
  have t2 : B ≤ E → Real.arctan (B / E) = Real.arctan Q := fun h => by rw [hQ, min_eq_right h, max_eq_left h]
  have num : Fin64 (if E' < b then d64 0x3ff921fb54442d18 - A else A) ∧
      |val (if E' < b then d64 0x3ff921fb54442d18 - A else A) - Real.arctan (B / E)| ≤ 50000 / 2 ^ 52 * Real.arctan (B / E) := by
    split_ifs with c <;> rw [lt_iff hE.fin hb.fin] at c
    · refine ⟨f1, g1 ?_⟩
      rcases le_total E B with h | h
      · exact .inl (t1 h)
      · refine .inr ⟨t2 h, ?_⟩
        rw [hQ, min_eq_right h, max_eq_left h]; exact near_one hb' hE' Ep h c.le
    · refine ⟨fA, g2 ?_⟩
      rcases le_total E B with h | h
      · refine .inr ⟨t1 h, ?_⟩
        rw [hQ, min_eq_left h, max_eq_right h]; exact near_one hE' hb' Bp h (not_lt.1 c)
      · exact .inl (t2 h)
  have low : 1 / 2 ^ 191 ≤ Real.arctan (B / E) := by
    have l := a.lo.resolve_left (by have := Real.arctan_pos.2 (lt_of_lt_of_le (by positivity) Qlo : 0 < Q); exact this.ne')
    refine l.trans (Real.arctan_mono ?_)
    rw [hQ]; exact div_le_div₀ Bp.le (min_le_right _ _) Ep (le_max_left _ _)
  have n : Ap 50000 191 (if E' < b then d64 0x3ff921fb54442d18 - A else A) (Real.arctan (B / E)) :=
    ⟨num.1, le_trans (by positivity) low, .inr low, by
      have := Real.arctan_lt_pi_div_two (B / E); have := Real.pi_lt_four; norm_num; linarith only [this, Real.arctan_lt_pi_div_two (B / E)], num.2⟩
  exact (n.div hb Bp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)

private theorem not_pos {x : Binary64} {X : ℝ} {n : ℕ} (h : Rp 1 n x X) (h0 : X ≤ 0) : ¬ d64 0 < x := by
  obtain ⟨f, e⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [lt_iff f h.fin, show val (d64 0) = val (ExecFloat.Binary.ofNatBits 0) from rfl, e]
  have := (abs_le.1 h.err).2
  rw [abs_of_nonpos h0] at this
  push_cast; norm_num at this ⊢; linarith only [this, h0]

variable {ν m σ C Δ : ℝ} {c D s2 n1 oN p : Binary64}

theorem TIn.bnd (h : TIn ν m σ C Δ c D s2 n1 oN p) : Δ * C ≤ 1 ∧ bR ν m σ ≤ 2 ^ 66 ∧ (ν ≠ 1 → 1 / 2 ^ 105 ≤ bR ν m σ) := by
  have σ1 : σ ≤ 1 := by linarith only [h.hC, sq_nonneg C]
  have C1 : C ≤ 1 := by have := h.C0; nlinarith only [h.hC, h.s0, h.C0]
  have Δ1 : Δ ≤ 1 := by nlinarith only [h.hΔ, mul_nonneg h.m0 h.s0.le, h.Δ0]
  refine ⟨(mul_le_mul Δ1 C1 h.C0.le zero_le_one).trans (one_mul 1).le, ?_, fun hne => ?_⟩
  · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have a : |ν - 1| ≤ 2 ^ 128 + 1 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [h.hν])
    have b : |1 - m / ν| ≤ 2 := by rw [abs_of_nonneg h.hN.nn]; exact h.hN2
    have c := mul_le_mul (mul_le_mul a b (abs_nonneg _) (by positivity)) σ1 h.s0.le (by positivity)
    rw [abs_mul]
    exact c.trans (by norm_num)
  · refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul (h.hP.resolve_left hne) (h.hs.lo.resolve_left h.s0.ne') (by positivity) (abs_nonneg _)
    exact le_trans (by norm_num) this

/-- **`T/sin φ` for `ν < 1`.** -/
theorem tauB_at (h : TIn ν m σ C Δ c D s2 n1 oN p) (hν : ν < 1) :
    Ap 51100 420 (tauB c D s2 n1 oN p) (Real.arctan (bR ν m σ / (Δ * C)) / bR ν m σ) := by
  obtain ⟨a, b, l⟩ := h.bnd
  have := at_core (b_ap h hν.ne) (E_ap h) (le_trans (by norm_num) (l hν.ne)) b h.low a
  unfold tauB
  simp only [ite_eq_right (not_pos h.h1 (by linarith only [hν]))]
  exact this

/-- **`T/sin φ` for `ν = 1`.** -/
theorem tauB_one (h : TIn 1 m σ C Δ c D s2 n1 oN p) : Ap 51104 420 (tauB c D s2 n1 oN p) (1 / (Δ * C)) := by
  obtain ⟨a, -, -⟩ := h.bnd
  have P := abs_apR ((h.h1.mul h.hN.rp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  rw [show |((1 : ℝ) - 1) * (1 - m / 1)| = 0 by simp] at P
  have t := (P.mono (by norm_num : (1 : ℝ) + 8 + 2 ≤ 11) le_rfl).add ((tiny_ap.mono (by norm_num : (0 : ℝ) ≤ 11) (by norm_num : 160 ≤ 130 + 130))) (by norm_num) (by norm_num)
  rw [zero_add] at t
  have q := t.mul h.hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have σ1 : σ ≤ 1 := by linarith only [h.hC, sq_nonneg C]
  have σl := h.hs.lo.resolve_left h.s0.ne'
  have g := (q.range (l := 2 * 160) (le_trans (by norm_num) (mul_le_mul_of_nonneg_left σl (by positivity)))
    ((mul_le_mul_of_nonneg_left σ1 (by positivity)).trans (by norm_num))).sqrt (by norm_num) (by norm_num)
  set B := √(1 / 2 ^ 160 * σ) with hB
  have B0 : 1 / 2 ^ 160 ≤ B := Real.le_sqrt_of_sq_le (le_trans (by norm_num) (mul_le_mul_of_nonneg_left σl (by positivity)))
  have B1 : B ≤ 1 / 2 ^ 80 := Real.sqrt_le_iff.2 ⟨by positivity, (mul_le_mul_of_nonneg_left σ1 (by positivity)).trans (by norm_num)⟩
  have r := at_core (g.mono (by norm_num) (by norm_num : 160 ≤ 210)) (E_ap h) B0 (B1.trans (by norm_num)) h.low a
  have r : Ap 51100 420 (tauB c D s2 n1 oN p) (Real.arctan (B / (Δ * C)) / B) := by
    unfold tauB
    simp only [ite_eq_right (not_pos h.h1 (sub_self (1 : ℝ)).le)]
    exact r
  have ΔC : C ≤ Δ := by
    refine (sq_le_sq₀ h.C0.le h.Δ0.le).1 ?_
    rw [h.hC, h.hΔ]; linarith only [mul_le_mul_of_nonneg_right h.m1 h.s0.le]
  have El : 1 / 2 ^ 52 ≤ Δ * C := by
    have := h.one rfl
    exact le_trans (by norm_num) (mul_le_mul (this.trans ΔC) this (by positivity) h.Δ0.le)
  set E := Δ * C
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) El
  have Bp : 0 < B := lt_of_lt_of_le (by positivity) B0
  have x0 : 0 ≤ B / E := by positivity
  have x1 : B / E ≤ 1 / 2 ^ 28 := by
    rw [div_le_iff₀ Ep]
    exact B1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left El (by positivity)))
  have hi : Real.arctan (B / E) / B ≤ 1 / E := by
    have := (atan_near (a := B / E) le_rfl zero_le_one).1
    rw [Real.arctan_zero, sub_zero, sub_zero, abs_of_nonneg x0, abs_of_nonneg (Real.arctan_nonneg.2 x0)] at this
    rw [div_le_iff₀ Bp, one_div_mul_eq_div]; exact this
  have lo : (1 - 1 / 2 ^ 56) * (1 / E) ≤ Real.arctan (B / E) / B := by
    have l := le_arctan x0
    rw [le_div_iff₀ Bp]
    refine le_trans ?_ l
    rw [mul_assoc, one_div_mul_eq_div, div_eq_mul_inv (B / E), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ x0
    rw [← one_div, le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ x0 x1 2
    nlinarith only [this, sq_nonneg (B / E)]
  have E1 : 0 < 1 / E := by positivity
  refine ⟨r.fin, E1.le, .inr ?_, ?_, ?_⟩
  · refine le_trans ?_ (one_le_one_div Ep a); norm_num
  · rw [div_le_iff₀ Ep]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left El (by positivity))
  · have t := abs_le.1 r.err
    generalize 1 / E = e at *
    generalize Real.arctan (B / E) / B = X at *
    norm_num at t lo ⊢
    rw [abs_le]; constructor <;> linarith only [t.1, t.2, hi, lo, E1]

end Mathri.Special.Ellint3.F32
