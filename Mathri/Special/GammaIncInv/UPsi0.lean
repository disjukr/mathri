/-
The check of `UZero.lean` bounds `Ψ` at `η = 0` (`Base.psi0`).
-/
module

public import Mathri.Special.GammaIncInv.UZero
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb Mathri.Real Set

namespace Base

/-- `I·Ψ` at `η = 0` by the logarithms of `v = R`, of `d = R'` (or `4·R'`), of `s = 1 + N·I` and of the product. -/
theorem psiU_zero (un : Bool) {I v d : ℝ} (hI : 0 < I) (hv : 0 < v) (hd : 0 < d) (N : ℕ) :
    psiU I 0 (lamU un v) (lamU1 un v d) = (-((if un then v ^ 4 else v) - 1) + ((if un then 4 else 1) * (1 - I) + (if un then 3 else 0) * I) * Real.log v +
      I * Real.log ((if un then 4 else 1) * d) - (1 + (N - 1 / 2) * I) * Real.log (1 + N * I) + N * I + I * Real.log (prodI I N) - I * lnG (1 / I + N)) / I := by
  have a0 : 0 < 1 / I := by positivity
  have sh := lnG_shift a0 N
  rw [one_div_one_div] at sh
  rw [psiU, sh]
  cases un
  · simp only [lamU, lamU1, Bool.false_eq_true, ite_false, one_mul]
    field_simp; ring
  · simp only [lamU, lamU1, ite_true]
    rw [Real.log_pow, show 4 * v ^ 3 * d = v ^ 3 * (4 * d) by ring, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    field_simp; ring

/-- The errors taken out. -/
private theorem split_err {i lam fg lv ld ls lp lg N tv td ts tp pr : ℝ} :
    -(lam - 1) + fg * lv + i * ld - (1 + (N - 1 / 2) * i) * ls + N * i + i * lp - i * lg =
      (-(lam - 1) + fg * tv + i * (td + tp) - (1 + (N - 1 / 2) * i) * ts + N * i + i * pr) + fg * (lv - tv) + i * ((ld - td) + (lp - tp)) -
        (1 + (N - 1 / 2) * i) * (ls - ts) - i * (lg + pr) := by ring

private theorem cancel {c Sc U s X M : ℝ} (c0 : 0 < c) (Sc0 : 0 < Sc) (hU : c ≤ U * s) (h : |U * (X * s * Sc)| ≤ M * (c * Sc)) : |X| ≤ M := by
  rw [show U * (X * s * Sc) = X * (U * s) * Sc by ring, abs_mul, abs_mul, abs_of_pos Sc0, abs_of_pos (c0.trans_le hU)] at h
  refine le_of_mul_le_mul_right ?_ (mul_pos c0 Sc0)
  refine le_trans ?_ h
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (abs_nonneg _)) Sc0.le

theorem psi0 {un : Bool} {I : AI} {B : Base} {P : UP} (h : B.ok un I P = true) {w : ℝ} (hw : |w| ≤ 2) (hI : 0 < (I.am + I.ah * w) / I.q1) :
    |psiU ((I.am + I.ah * w) / I.q1) 0 (lamU un (P.R w 0)) (lamU1 un (P.R w 0) (P.R1 w 0))| ≤ 1 / 2 ^ 34 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨u1, u2⟩⟩, ⟨⟨t1, t2⟩, t3⟩, t4⟩, ⟨⟨o1, o2⟩, o3⟩, o4⟩, hE⟩, hN⟩ := h
  have q0 : (0 : ℝ) < I.q1 := by exact_mod_cast h4
  have a0 : (0 : ℝ) < I.ah := by exact_mod_cast h5
  have th0 : (0 : ℝ) < P.th := by exact_mod_cast h2
  have p0 : (0 : ℝ) < P.q0 := by exact_mod_cast h3
  have K0 : (0 : ℝ) < 2 ^ P.k := by positivity
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have iu : (I.am + I.ah * w : ℝ) ≤ I.am + 2 * I.ah := by have := mul_le_mul_of_nonneg_left w2 a0.le; linarith only [this]
  have i1 : (I.am + I.ah * w) / I.q1 ≤ (1 : ℝ) := by
    rw [div_le_one q0]
    have : (I.am + 2 * I.ah : ℝ) ≤ I.q1 := by exact_mod_cast h7
    linarith only [this, iu]
  have i8 : 8 ≤ 1 / ((I.am + I.ah * w) / I.q1) + (B.N : ℝ) := by
    have m0 : (0 : ℝ) < I.am + I.ah * w := by have := mul_pos hI q0; rwa [div_mul_cancel₀ _ q0.ne'] at this
    rw [one_div_div, ← sub_le_iff_le_add, le_div_iff₀ m0]
    have k : (8 * (I.am + 2 * I.ah) : ℝ) ≤ I.q1 + B.N * (I.am + 2 * I.ah) := by exact_mod_cast h8
    rcases le_total (8 : ℝ) B.N with c | c
    · have := mul_nonneg (by linarith only [c] : (0 : ℝ) ≤ B.N - 8) m0.le
      linarith only [this, q0]
    · have := mul_le_mul_of_nonneg_left iu (by linarith only [c] : (0 : ℝ) ≤ 8 - B.N)
      linarith only [this, k]
  -- the values at `η = 0`
  have z0 : P.z 0 = ((-2 : Int) : ℝ) := by
    rw [UP.z, show (P.tm : ℝ) = 2 * P.th by exact_mod_cast h1]; push_cast; field_simp; ring
  have ev' : P.R w 0 = rv (pat (-2) P.Q) w / ((2 ^ P.k : ℕ) : ℝ) := by rw [UP.R, z0, rv_pat]; push_cast; rfl
  have ed : (if un then 4 else 1) * P.R1 w 0 =
      rv (rsc ((if un then 4 else 1) * P.q0) (pat (-2) (pmap rder P.Q))) w / ((P.th * 2 ^ P.k : ℕ) : ℝ) := by
    rw [UP.R1, z0, rv_rsc, rv_pat]
    cases un
    · simp only [Bool.false_eq_true, ite_false]; push_cast; field_simp
    · simp only [ite_true]; push_cast; field_simp
  obtain ⟨v1, v2⟩ := LogP.near o1 hw
  obtain ⟨d1, d2⟩ := LogP.near o2 hw
  obtain ⟨s1, s2⟩ := LogP.near o3 hw
  obtain ⟨r1, r2⟩ := LogP.near o4 hw
  have V0 : 0 < P.R w 0 := by rw [ev']; exact div_pos v1 (by positivity)
  have D0 : 0 < P.R1 w 0 := by
    have : 0 < (if un then 4 else 1) * P.R1 w 0 := by rw [ed]; exact div_pos d1 (by positivity)
    cases un <;> simpa using this
  have es : rv [((I.q1 : Int) + B.N * I.am), (B.N * I.ah : Int)] w / (I.q1 : ℝ) = 1 + B.N * ((I.am + I.ah * w) / I.q1) := by
    simp only [rv]; push_cast; field_simp; ring
  have ep : rv (prodR I.am I.ah I.q1 B.N) w / ((I.q1 ^ B.N : ℕ) : ℝ) = prodI ((I.am + I.ah * w) / I.q1) B.N := by
    rw [rv_prodR _ _ _ h4]; push_cast; field_simp
  rw [← ev'] at v2
  rw [← ed] at d2
  rw [es] at s2
  rw [ep] at r2
  rw [t1] at v2
  rw [t2] at d2
  rw [t3] at s2
  rw [t4] at r2
  have N0 : (0 : ℝ) ≤ B.N := Nat.cast_nonneg _
  have den0 : 0 < (if un then 2 ^ (4 * P.k) else 2 ^ P.k : ℕ) := by cases un <;> simp
  have key := ev_num un B (pat (-2) P.Q) h4 den0 w (by
    have := mul_nonneg N0 (div_pos_iff_of_pos_right q0 |>.1 hI).le
    linarith only [this, q0] |> ne_of_gt)
  have hNN : (I.am = 2 * I.ah → B.V.w0 = -2 ∧ B.V.e = 0) ∧ (I.am = 2 * I.ah → B.S.w0 = -2 ∧ B.S.e = 0) := by
    constructor <;> intro c <;> rw [decide_eq_true c, Bool.cond_true] at hN <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
    · exact ⟨hN.1.1.1, hN.1.1.2.1⟩
    · exact hN.1.1.2.2
  have hN' := num_le (n := Ex.mul (Ex.poly [B.U]) (num un I B (pat (-2) P.Q) (if un then 2 ^ (4 * P.k) else 2 ^ P.k))) (u := B.u)
    (Sc := B.c * (2 * I.q1 ^ 10 * 2 ^ B.t * (if un then 2 ^ (4 * P.k) else 2 ^ P.k) * 166320)) h4 h5 (by positivity) (by
      cases c : decide (I.am = 2 * I.ah) with
      | true => rw [c] at hN; simp only [Bool.cond_true, Bool.and_eq_true] at hN ⊢; exact ⟨hN.1.2, hN.2⟩
      | false => rw [c] at hN; simp only [Bool.cond_false] at hN ⊢; exact hN) h6 hw
  rw [Ex.ev, ev_row, key] at hN'
  have hU := c_le h4 u2 hw
  have c0 : (0 : ℝ) < B.c := by exact_mod_cast u1
  have lamE : (if un then rv (pat (-2) P.Q) w ^ 4 else rv (pat (-2) P.Q) w) / ((if un then 2 ^ (4 * P.k) else 2 ^ P.k : ℕ) : ℝ) =
      if un then P.R w 0 ^ 4 else P.R w 0 := by
    rw [ev']; cases un
    · simp
    · simp only [ite_true]; push_cast; rw [div_pow, ← pow_mul, mul_comm]
  rw [lamE] at hN'
  have g8 := lnG_eight i8
  rw [show 1 / (1 / ((I.am + I.ah * w) / I.q1) + (B.N : ℝ)) = (I.am + I.ah * w) / I.q1 / (1 + B.N * ((I.am + I.ah * w) / I.q1)) by
    generalize (I.am + I.ah * w) / I.q1 = i at hI; field_simp] at g8
  have ov := over_le h4 h5 h6 hNN.1 (LogP_e o1).1 (LogP_e o1).2 hw v2
  have os := over_le h4 h5 h6 hNN.2 (LogP_e o3).1 (LogP_e o3).2 hw s2
  have four : ∀ {L : LogP} {x : ℝ}, |(L.w0 : ℝ)| ≤ 2 → |x| ≤ L.e + 1 / 2 ^ L.s * |w - L.w0| → |x| ≤ ((L.e + 4 / 2 ^ L.s : ℚ) : ℝ) := fun {L x} h0 h => by
    have k1 : |w - L.w0| ≤ 4 := (abs_sub _ _).trans (by linarith only [hw, h0])
    have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ L.s)
    push_cast
    rw [show (4 : ℝ) / 2 ^ L.s = 1 / 2 ^ L.s * 4 by ring]
    exact h.trans (add_le_add le_rfl k2)
  have od := four (LogP_e o2).2 d2
  have op := four (LogP_e o4).2 r2
  rw [psiU_zero un hI V0 D0 B.N, split_err (tv := rv B.V.T w / 2 ^ B.t) (td := rv B.D.T w / 2 ^ B.t) (ts := rv B.S.T w / 2 ^ B.t) (tp := rv B.P.T w / 2 ^ B.t)
    (pr := pv stL ((I.am + I.ah * w) / I.q1 / (1 + B.N * ((I.am + I.ah * w) / I.q1))))]
  have hT : (4 * (B.V.over I : ℝ) + ((B.D.e + 4 / 2 ^ B.D.s : ℚ) : ℝ) + (1 + (B.N : ℝ)) * (B.S.over I : ℝ) + ((B.P.e + 4 / 2 ^ B.P.s : ℚ) : ℝ) +
      13 / 10 ^ 12 + 1 / 2 ^ B.u : ℝ) ≤ 1 / 2 ^ 34 := by
    have := (Rat.cast_le (K := ℝ)).2 hE
    push_cast at this ⊢; linarith only [this]
  generalize (I.am + I.ah * w) / I.q1 = i at *
  refine sum_err hI i1 ?_ N0 ov od os op g8 ?_ hT
  · cases un
    · simp only [Bool.false_eq_true, ite_false]; rw [abs_le]; constructor <;> linarith only [hI, i1]
    · simp only [ite_true]; rw [abs_le]; constructor <;> linarith only [hI, i1]
  · have Sc0 : (0 : ℝ) < ((2 * I.q1 ^ 10 * 2 ^ B.t * (if un then 2 ^ (4 * P.k) else 2 ^ P.k) * 166320 : ℕ) : ℝ) := by
      have : 0 < 2 * I.q1 ^ 10 * 2 ^ B.t * (if un then 2 ^ (4 * P.k) else 2 ^ P.k) * 166320 := by positivity
      exact_mod_cast this
    rw [show (2 * (I.q1 : ℝ) ^ 10 * 2 ^ B.t * ((if un then 2 ^ (4 * P.k) else 2 ^ P.k : ℕ) : ℝ) * 166320) =
      ((2 * I.q1 ^ 10 * 2 ^ B.t * (if un then 2 ^ (4 * P.k) else 2 ^ P.k) * 166320 : ℕ) : ℝ) by push_cast; rfl, Nat.cast_mul B.c] at hN'
    generalize ((2 * I.q1 ^ 10 * 2 ^ B.t * (if un then 2 ^ (4 * P.k) else 2 ^ P.k) * 166320 : ℕ) : ℝ) = Sc at hN' Sc0
    exact cancel c0 Sc0 hU hN'

end Base

end Mathri.Special.GammaIncInv
