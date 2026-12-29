/-
The end of the binary64 `ellint_1(k, φ)` (docs/ellint64.md): from the values after the last step (`EndOK`) and the angle `th`
in a pair, scaled by `ς`, the last sum is within half an ulp of `ς·F(k, φ)` before its rounding (`f_end`).
-/
module

public import Mathri.Special.F64.EllScale
public import Mathri.Special.F64.EllSumF
public import Mathri.Special.F64.EllFin
public import Mathri.Special.F64.EllStart
public import Mathri.Special.Real.EllGaussFin
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `nπ + σθ` against `X = nπ + σr`, where `sin θ` is not much smaller than `sin r`. -/
theorem ellT_size {n : ℕ} {σ r θ X : ℝ} (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) (hX : X = n * Real.pi + σ * r) (r0 : 0 < r) (r1 : r ≤ Real.pi / 2)
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ Real.pi / 2) (hs : Real.sin r / 80 ≤ θ) : X / 200 ≤ ellT n σ θ ∧ ellT n σ θ ≤ X + 2 := by
  have p3 := Real.pi_lt_d2
  have pp := Real.pi_pos
  have p0 := Real.pi_gt_three
  have q : r / 2 ≤ Real.sin r := by
    refine le_trans ?_ (Real.mul_le_sin r0.le r1)
    have : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) pp]; linarith only [p3]
    have := mul_le_mul_of_nonneg_right this r0.le
    linarith only [this]
  unfold ellT
  by_cases h : n = 0
  · rw [hX, hn h, h, Nat.cast_zero, zero_mul, zero_add, zero_add, one_mul, one_mul]
    constructor <;> linarith only [q, hs, r0, θ1, p3]
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have := mul_le_mul_of_nonneg_right n1 pp.le
    rw [hX]
    rcases hσ with q | q <;> rw [q] <;> constructor <;> linarith only [this, r0, r1, θ0, θ1, p3, pp]

/-- The budget of `F`, over `ς`: `q` is `sin r`. -/
theorem f_budget {ς Θ V Φ D q c Y Z δ ρ B G η : ℝ} (ς0 : 0 < ς) (η0 : 0 ≤ η) (q0 : 0 ≤ q) (D0 : 0 ≤ D) (V0 : 0 < V) (Φ0 : 0 < Φ) (hY : |Y - ς * Z| ≤ (1001 / 1000 * δ + 4 / 100 / 2 ^ 53) * (ς * Θ * V))
    (hδ : δ * Θ = D * q + η * Θ) (hZ : |Z - Φ| ≤ c * (Θ * V) + 401 / 10000 / 2 ^ 53 * q) (c0 : 0 ≤ c) (hc : c ≤ G / 2 ^ 53) (hΘ : Θ * V ≤ 1001 / 1000 * Φ)
    (hq : q ≤ ρ * Φ) (hD : ρ * (1002 / 1000 * D * V + 401 / 10000 / 2 ^ 53) + 1003 / 1000 * η ≤ B / 2 ^ 53) (hB : B + 1001 / 1000 * (4 / 100 + G) ≤ 4999 / 10000) :
    |Y - ς * Φ| ≤ 4999 / 10000 / 2 ^ 53 * (ς * Φ) := by
  have k1 : (1001 / 1000 * δ + 4 / 100 / 2 ^ 53) * (ς * Θ * V) = ς * (1001 / 1000 * D * V * q + (4 / 100 / 2 ^ 53 + 1001 / 1000 * η) * (Θ * V)) := by
    linear_combination 1001 / 1000 * ς * V * hδ
  have k2 : |ς * Z - ς * Φ| ≤ ς * (c * (Θ * V) + 401 / 10000 / 2 ^ 53 * q) := by
    rw [← mul_sub, abs_mul, abs_of_pos ς0]; exact mul_le_mul_of_nonneg_left hZ ς0.le
  have := abs_add_le (Y - ς * Z) (ς * Z - ς * Φ)
  rw [sub_add_sub_cancel] at this
  rw [k1] at hY
  have k3 : (1002 / 1000 * D * V + 401 / 10000 / 2 ^ 53) * q ≤ (B / 2 ^ 53 - 1003 / 1000 * η) * Φ := by
    have a := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1002 / 1000 * D * V + 401 / 10000 / 2 ^ 53 by positivity)
    have b := mul_le_mul_of_nonneg_right hD Φ0.le
    linarith only [a, b]
  have k4 : (4 / 100 / 2 ^ 53 + c) * (Θ * V) ≤ (4 / 100 / 2 ^ 53 + G / 2 ^ 53) * (1001 / 1000 * Φ) :=
    (mul_le_mul_of_nonneg_left hΘ (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity))
  have k5 := mul_le_mul_of_nonneg_right hB Φ0.le
  have k9 := mul_le_mul_of_nonneg_left hΘ η0
  have k10 := mul_nonneg η0 Φ0.le
  have k6 : 0 ≤ D * V * q := by positivity
  have k7 : 1001 / 1000 * D * V * q + (4 / 100 / 2 ^ 53 + 1001 / 1000 * η) * (Θ * V) + (c * (Θ * V) + 401 / 10000 / 2 ^ 53 * q) ≤ 4999 / 10000 / 2 ^ 53 * Φ := by
    linarith only [k3, k4, k5, k6, k9, k10, q0, hΘ, Φ0]
  have k8 := mul_le_mul_of_nonneg_left k7 ς0.le
  linarith only [this, hY, k2, k8]

/-- The end of `F`: the last sum, scaled back. -/
def fEnd (b : Bool) (s : Pair) (w : EndV) (th : Pair) (τ is : Binary64) : Binary64 :=
  let ia := pInv b w.a
  let z := sumF b th ia (sumV b ia.1 w.f w.a.1 w.U.1 s.1 w.C.1 τ)
  (z.1 + z.2) * is

private theorem mul_le1 {x y : ℝ} (hx : x ≤ 1) (y0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 := by
  have := mul_le_mul_of_nonneg_right hx y0; linarith only [this, hy]

theorem scA_mem {ps pc : Pair} {r : ℝ} (h : SCOK ps pc r) : 0 ≤ scA ps pc ∧ scA ps pc ≤ Real.pi / 2 :=
  ⟨Real.arcsin_nonneg.2 (div_nonneg (mul_nonneg zero_le_one h.hs.pos.le) h.norm.1.le), Real.arcsin_le_pi_div_two _⟩

/-- **The end.** `D` bounds the error of the angle. -/
theorem f_end (b : Bool) {ps pc : Pair} {r ς σ X D η b₀ a' b' f U' C' V' Ws Ts : ℝ} {n i : ℕ} {k sc is τ : Binary64} {w : EndV} {th : Pair} (h : SCOK ps pc r)
    (ha : ∃ K, 0 ≤ K ∧ K + 32 ≤ 2 ^ 30 ∧ Prn K 28 w.a a')
    (ff : Fin64 w.f) (hwf : |val w.f - f| ≤ 13 / 100 / 2 ^ 53 * a') (f0 : 0 ≤ f) (f1 : f ≤ 381 / 10000 * a') (C0 : 0 < C') (hCh : Fin64 w.C.1 ∧ |val w.C.1 - C'| ≤ 4 / 2 ^ 53 * C') (g : GRun b₀ (scA ps pc) i (pv2 ps) a' b' U' V' C' Ws Ts) (hb : b₀ ^ 2 = 1 - val k ^ 2) (k1 : val k ^ 2 < 1)
    (a0 : 1 / 32 ≤ a') (a1 : a' ≤ 1) (hf : a' ^ 2 - b' ^ 2 = f ^ 2) (hz : ScOK sc is ς X) (X0 : 1 / 2 ^ 26 ≤ X) (X1 : X ≤ 2 ^ 1024)
    (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) (hX : X = n * Real.pi + σ * r) (fτ : Fin64 τ) (vτ : val τ = σ * ς)
    (U0 : 1 / 2 ^ 40 ≤ U') (U1 : U' ≤ 2) (hUh : Fin64 w.U.1 ∧ |val w.U.1 - U'| ≤ 4 / 2 ^ 53 * U')
    (ft : Fin64 th.1) (fl : Fin64 th.2) (D0 : 0 ≤ D) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2 ^ 53) (hth : |val th.1 + val th.2 - ς * ellT n σ (gAng (pv2 ps) a' U')| ≤ ς * (D * Real.sin r + η * ellT n σ (gAng (pv2 ps) a' U')))
    (hl : |val th.2| ≤ 1 / 2 ^ 44 * (ς * ellT n σ (gAng (pv2 ps) a' U')))
    (hD : (if n = 0 then 1 else 64 / 100) * (1002 / 1000 * D * (1 / a') + 401 / 10000 / 2 ^ 53) + 1003 / 1000 * η ≤ (if n = 0 then 4355 / 10000 else 388 / 1000) / 2 ^ 53) :
    Close64 (fEnd b ps w th τ is) (incF (val k ^ 2) X) 0 := by
  obtain ⟨K, K0, K1, ha⟩ := ha
  obtain ⟨ς0, ς1, -⟩ := hz.bounds
  obtain ⟨y1, y2, y3, y4, y5⟩ := pInv_near b ha K0 (by linarith only [K1, (by norm_num : (2 : ℝ) ^ 30 ≤ 2 ^ 38)]) (by norm_num) a0 a1
  have z := g.toGSt
  have ap := z.a0
  have s0 := h.hs.pos
  obtain ⟨S1, C1⟩ := h.size
  have σ1 : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
  have SU : a' * pv2 ps ≤ U' := by have := z.sin_le; rwa [div_le_one z.U0] at this
  have t : |val τ| ≤ 1 := by rw [vτ, abs_mul, σ1, one_mul, abs_of_pos ς0]; exact ς1
  have so := sumV_ok b a0 a1 y1 y3 ff hwf f0 f1 ha.fh (ha.headT (by linarith only [K1, (by norm_num : (2 : ℝ) ^ 30 ≤ 2 ^ 40)])) hUh.1 hUh.2 h.hs.fh
    (h.hs.headT (by norm_num)) hCh.1 hCh.2 U0 U1 s0 (S1.trans (by norm_num)) C0 SU z.CU fτ t
  set μ := (f / a') ^ 2 with hμ
  have μ0 : 0 ≤ μ := sq_nonneg _
  have v1 : f / a' ≤ 381 / 10000 := by rw [div_le_iff₀ ap]; exact f1
  have μ1 : μ ≤ 146 / 100000 := (pow_le_pow_left₀ (div_nonneg f0 ap.le) v1 2).trans (by norm_num)
  have hμ' : a' ^ 2 - b' ^ 2 = μ * a' ^ 2 := by rw [hf, hμ, div_pow, div_mul_cancel₀ _ (by positivity)]
  have S0 := z.sin_nonneg
  have S9 := z.sin_le
  obtain ⟨X8, X9⟩ := ellX_le μ0 μ1 (sq_nonneg (a' * pv2 ps / U')) (pow_le_one₀ S0 S9)
  have A : Ang (val k ^ 2) r := ⟨sq_nonneg _, k1.le, h.r0.le, h.r1, by
    have := mul_le_mul k1.le (Real.sin_sq_le_one r) (sq_nonneg _) (by norm_num)
    have q := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one r) (sq_nonneg (val k)); linarith only [q, k1]⟩
  have R := scA_mem h
  obtain ⟨F1, F2⟩ := g.F_near (δ := (2 + 1 / 2 ^ 20) * (41 / 2 ^ 64)) (n := n) hb A k1 h.c0 R (by norm_num) (by norm_num) h.near hσ hn μ0 μ1 hμ' X9 X8
  have Fl := le_incF_turns A k1 hσ hn
  rw [← hX] at F1 F2 Fl
  have θ0 := z.ang_nonneg
  have q0 := h.sin0
  have Sθ : Real.sin r / 80 ≤ gAng (pv2 ps) a' U' := by
    refine le_trans ?_ (Real.sin_le θ0)
    rw [z.sin, div_le_div_iff₀ (by norm_num) z.U0]
    have e := (abs_le.1 h.es).1
    have a9 := mul_le_mul_of_nonneg_right a0 s0.le
    have a8 := mul_le_mul_of_nonneg_left U1 q0.le
    linarith only [e, a9, a8, q0]
  obtain ⟨T1, T2⟩ := ellT_size hσ hn hX h.r0 h.r1 θ0 z.ang_le Sθ
  obtain ⟨T3, -, -, T4⟩ := ellT_ge hσ hn θ0 z.ang_le
  have Rr := (ellT_ge hσ hn h.r0.le h.r1).1
  have T5 := (ellT_ge hσ hn h.r0.le h.r1).2.2.2
  have Fr : Real.sin r ≤ incF (val k ^ 2) X := (Real.sin_le h.r0.le).trans (Rr.trans (by unfold ellT; rw [← hX]; exact Fl))
  have Fn : n ≠ 0 → Real.pi / 2 ≤ incF (val k ^ 2) X := fun q => (T5 q).trans (by unfold ellT; rw [← hX]; exact Fl)
  have p31 := Real.pi_gt_d2
  have p32 := Real.pi_lt_d2
  have xp : 0 < X := lt_of_lt_of_le (by positivity) X0
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = ellT n σ (gAng (pv2 ps) a' U') := ⟨_, rfl⟩
  have Vp : 0 < 1 / a' := by positivity
  have aV : a' * (1 / a') = 1 := by field_simp
  have V1 : 1 ≤ 1 / a' := by rw [le_div_iff₀ ap]; linarith only [a1]
  have V2 : 1 / a' ≤ 32 := by rw [div_le_iff₀ ap]; linarith only [a0]
  have Xl : X ≤ incF (val k ^ 2) X := Fl
  rw [← hΘ] at hth hl F1 F2 T1 T2 T3 T4
  have Θ0 : 0 < Θ := lt_of_lt_of_le (by positivity) T1
  have T0 : 1 / 2 ^ 470 ≤ ς * Θ ∧ ς * Θ ≤ 2 ^ 498 := by
    rcases hz.h with ⟨a, -, c⟩ | ⟨a, -, c⟩
    · rw [a, one_mul]
      have : (2 : ℝ) ^ 100 + 2 ≤ 2 ^ 498 := by norm_num
      exact ⟨le_trans (by norm_num) ((div_le_div_of_nonneg_right X0 (by norm_num : (0 : ℝ) ≤ 200)).trans T1), by linarith only [T2, this, c]⟩
    · rw [a]
      constructor
      · have := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right c (by norm_num : (0 : ℝ) ≤ 200)).trans T1) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 530)
        exact le_trans (by norm_num) this
      · have := mul_le_mul_of_nonneg_left (T2.trans (add_le_add_left X1 2)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 530)
        exact this.trans (by norm_num)
  have R0 : 0 ≤ C' / U' := div_nonneg C0.le z.U0.le
  have R1 : C' / U' ≤ 1 := by rw [div_le_one z.U0]; exact z.CU
  have WT : |val τ * (a' * pv2 ps / U')| ≤ ς * Θ := by
    rw [vτ, abs_mul, abs_mul, σ1, one_mul, abs_of_pos ς0, abs_of_nonneg S0]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ T3) ς0.le
    rw [← z.sin]; exact Real.sin_le θ0
  have DV : D * (1 / a') ≤ 1 / 2 ^ 53 := by
    by_cases q : n = 0
    · rw [ite_eq_left q, ite_eq_left q] at hD; linarith only [hD, η0, mul_nonneg D0 Vp.le]
    · rw [ite_eq_right q, ite_eq_right q] at hD; linarith only [hD, η0, mul_nonneg D0 Vp.le]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D * Real.sin r / Θ + η := ⟨_, rfl⟩
  have δΘ : δ * Θ = D * Real.sin r + η * Θ := by rw [hδ, add_mul, div_mul_cancel₀ _ Θ0.ne']
  have δ1 : δ ≤ 1 / 2 ^ 48 := by
    suffices D * Real.sin r / Θ ≤ 1 / 2 ^ 49 by rw [hδ]; linarith only [this, η1]
    rw [div_le_iff₀ Θ0]
    have e := (abs_le.1 h.es).1
    have u1 : D * Real.sin r ≤ 1 / 2 ^ 53 * (a' * Real.sin r) := by
      have := mul_le_mul_of_nonneg_right DV (mul_nonneg ap.le q0.le)
      linarith only [this, show D * (1 / a') * (a' * Real.sin r) = D * Real.sin r by linear_combination D * Real.sin r * aV]
    have u2 : a' * Real.sin r ≤ 2 * (a' * pv2 ps) := by
      have := mul_le_mul_of_nonneg_left (show Real.sin r ≤ 2 * pv2 ps by linarith only [e, q0]) ap.le; linarith only [this]
    have u3 : a' * pv2 ps ≤ 2 * Θ := by
      have v := (Real.sin_le θ0).trans T3
      rw [z.sin, div_le_iff₀ z.U0] at v
      have := mul_le_mul_of_nonneg_left U1 Θ0.le; linarith only [v, this]
    linarith only [u1, u2, u3, Θ0]
  obtain ⟨g1, g2, -, g4⟩ := sumF_near b (th := th) (ia := pInv b w.a) so μ0 μ1 S0 S9 R0 R1 WT V1 V2 y1 y2 y3 y4 y5 T0.1 T0.2 ft fl
    hl δ1 (hth.trans (le_of_eq (by linear_combination -ς * δΘ)))
  have Φ0 : 0 < incF (val k ^ 2) X := lt_of_lt_of_le xp Xl
  have c6 : μ ^ 6 ≤ 873 / 10000 / 2 ^ 53 := (pow_le_pow_left₀ μ0 μ1 6).trans (by norm_num)
  have c60 : 0 ≤ μ ^ 6 := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = if n = 0 then 1 else 64 / 100 := ⟨_, rfl⟩
  have qρ : Real.sin r ≤ ρ * incF (val k ^ 2) X := by
    rw [hρ]
    split_ifs with q
    · rw [one_mul]; exact Fr
    · linarith only [Fn q, p31, Real.sin_le_one r]
  have key : |val (sumF b th (pInv b w.a) (sumV b (pInv b w.a).1 w.f w.a.1 w.U.1 ps.1 w.C.1 τ)).1 +
      val (sumF b th (pInv b w.a) (sumV b (pInv b w.a).1 w.f w.a.1 w.U.1 ps.1 w.C.1 τ)).2 - ς * incF (val k ^ 2) X| ≤
      4999 / 10000 / 2 ^ 53 * (ς * incF (val k ^ 2) X) := by
    refine f_budget (Θ := Θ) (V := 1 / a') (D := D) (q := Real.sin r) (δ := δ) (ρ := ρ) (c := (if n = 0 then 27 / 100 else 81 / 100) * μ ^ 6)
      (B := if n = 0 then 4355 / 10000 else 388 / 1000) (G := if n = 0 then 236 / 10000 else 708 / 10000)
      (Z := (Θ * ellP μ - σ * (a' * pv2 ps / U' * (C' / U') * μ * ellX μ ((a' * pv2 ps / U') ^ 2))) * (1 / a'))
      ς0 η0 q0.le D0 Vp Φ0 ?_ δΘ (F1.trans ?_) ?_ ?_ F2 qρ (by rw [hρ]; exact hD) ?_
    · refine le_trans (le_of_eq ?_) g4
      congr 1; rw [vτ]; ring
    · linarith only [q0]
    · split_ifs <;> linarith only [c60]
    · split_ifs <;> linarith only [c6]
    · split_ifs <;> norm_num
  refine final_close hz g1 g2 (le_trans (by norm_num) X0) X1 (le_trans (by linarith only [xp]) Xl) ?_ key
  -- a coarse upper bound of `F`
  have l1 := (abs_le.1 F1).1
  obtain ⟨P1, P2⟩ := ellP_le μ0 μ1
  have Q0 : 0 ≤ a' * pv2 ps / U' * (C' / U') * μ * ellX μ ((a' * pv2 ps / U') ^ 2) := by positivity
  have Q1 : a' * pv2 ps / U' * (C' / U') * μ * ellX μ ((a' * pv2 ps / U') ^ 2) ≤ 1 :=
    mul_le1 (mul_le1 (mul_le1 S9 R0 R1) μ0
      (μ1.trans (by norm_num))) X8 (X9.trans (by norm_num))
  generalize a' * pv2 ps / U' * (C' / U') * μ * ellX μ ((a' * pv2 ps / U') ^ 2) = Q at *
  have a1' : Θ * ellP μ ≤ 2 * Θ := by have := mul_le_mul_of_nonneg_left P2 Θ0.le; linarith only [this, Θ0]
  have a2 : (Θ * ellP μ - σ * Q) * (1 / a') ≤ (2 * Θ + 1) * 32 := by
    refine (mul_le_mul_of_nonneg_right (show _ ≤ 2 * Θ + 1 by rcases hσ with q | q <;> rw [q] <;> linarith only [a1', Q0, Q1]) Vp.le).trans ?_
    exact mul_le_mul_of_nonneg_left V2 (by linarith only [Θ0])
  have a3 : (if n = 0 then (27 / 100 : ℝ) else 81 / 100) * μ ^ 6 * (Θ * (1 / a')) ≤ 1 * (Θ * 32) :=
    mul_le_mul (by split_ifs <;> linarith only [c6, c60]) (mul_le_mul_of_nonneg_left V2 Θ0.le) (by positivity) (by norm_num)
  have a4 := Real.sin_le_one r
  linarith only [l1, a2, a3, a4, T2, xp, q0]

end Mathri.Special.F64
