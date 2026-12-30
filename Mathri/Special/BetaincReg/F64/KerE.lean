/-
The start and the recurrence on the kernel's input: `kF` (`kF_spec`), with its error against `V` and against `1 - V`.
-/
module

public import Mathri.Special.BetaincReg.F64.KerD
import Mathri.Special.BetaincReg.F64.KerV
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `R` in doubles. -/
private theorem R_near {l : Pair} {yx : Binary64} {L q : ℝ} (hl : Dw 8 l L) (L0 : 1 ≤ L) (L1 : L ≤ 2 ^ 836) (fy : Fin64 yx)
    (hy : |val yx - q| ≤ 1 / 2 ^ 40 * q + 1 / 2 ^ 1000)
    (r0 : 1 / 4 ≤ L * q) (r1 : L * q ≤ 1505) : Fin64 (l.1 * yx) ∧ |val (l.1 * yx) - L * q| ≤ 1 / 2 ^ 30 * (L * q) := by
  have Lp : 0 < L := by linarith only [L0]
  have h1 := (Dw.head hl (by norm_num)).2.2
  rw [abs_of_pos Lp] at h1
  have q0 : 0 < q := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos Lp.le (not_lt.1 c); linarith only [this, r0]
  have t1 : (1 : ℝ) / 2 ^ 1000 * L ≤ 1 / 2 ^ 100 := (mul_le_mul_of_nonneg_left L1 (by positivity)).trans (by norm_num)
  have h2 : |L * (val yx - q)| ≤ 1 / 2 ^ 40 * (L * q) + 1 / 2 ^ 100 := by
    rw [abs_mul, abs_of_pos Lp]
    have := mul_le_mul_of_nonneg_left hy Lp.le
    linarith only [this, t1]
  have ay : |val yx| * L ≤ 2 * (L * q) := by
    have a := T h2 (abs_of_pos (mul_pos Lp q0)).le
    rw [← mul_add, sub_add_cancel, abs_mul, abs_of_pos Lp] at a
    linarith only [a, r0, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1 / 16)]
  have h3 : |(val l.1 - L) * val yx| ≤ 1 / 2 ^ 40 * (L * q) := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (val yx))
    have lq := mul_pos Lp q0
    refine this.trans ?_
    have e : 1 / 2 ^ 49 * L * |val yx| = 1 / 2 ^ 49 * (|val yx| * L) := by ring
    linarith only [e, ay, lq]
  have h4 := T h3 h2
  rw [show (val l.1 - L) * val yx + L * (val yx - q) = val l.1 * val yx - L * q by ring] at h4
  have lq := mul_pos Lp q0
  have h5 := T h4 (abs_of_pos lq).le
  rw [sub_add_cancel] at h5
  have o := op_mul hl.fh fy (h5.trans (by linarith only [r1, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1), (by norm_num : (5000 : ℝ) ≤ 2 ^ 1000)]))
  refine ⟨o.1, ?_⟩
  have r := roundAt_err (val l.1 * val yx)
  rw [show u = 1 / 2 ^ 53 by rw [u_eq]; norm_num, ← o.2.1] at r
  have r := T r h4
  rw [sub_add_sub_cancel] at r
  refine r.trans ?_
  have e' : η ≤ 1 / 2 ^ 100 := by unfold η; norm_num
  linarith only [e', h5, r0, lq, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 40 * (1 / 4))]

/-- `R` for `b` from `R` for `b + m`. -/
private theorem Rb {A b B X : ℝ} {m : ℕ} (hA : 8 ≤ A) (b0 : 0 < b) (hB : B = b + m) (X0 : 0 < X) (h : 1 ≤ m) (hr : B * (1 - 1 / 2 ^ 20) ≤ rR0 A B X) :
    7 / 8 ≤ rR0 A b X := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast h
  have x1 : 0 < 1 + X := by linarith only [X0]
  obtain ⟨l, hl⟩ : ∃ l, l = lm A b := ⟨_, rfl⟩
  have l7 : 15 / 2 ≤ l := by rw [hl, lm]; linarith only [hA, b0]
  have e : lm A B = l + m / 2 := by rw [hl, lm, lm, hB]; ring
  rw [rR0, e, le_div_iff₀ x1] at hr
  rw [rR0, ← hl, le_div_iff₀ x1]
  have L0 : 0 < l + m / 2 := by linarith only [l7, m1]
  refine le_of_mul_le_mul_right (a := l + m / 2) ?_ L0
  have k1 := mul_le_mul_of_nonneg_right hr (by linarith only [l7] : 0 ≤ l)
  have k2 : 7 / 8 * (l + m / 2) ≤ B * (1 - 1 / 2 ^ 20) * l := by
    have a := mul_nonneg (by linarith only [m1] : (0 : ℝ) ≤ m - 1) (by linarith only [l7] : 0 ≤ l - 15 / 2)
    have c := mul_nonneg b0.le (by linarith only [l7] : 0 ≤ l)
    rw [hB]
    linarith only [a, c, l7, m1]
  have k3 := mul_le_mul_of_nonneg_right k2 x1.le
  linarith only [k1, k3]

theorem rho_le {c : ℕ} (hc : c < 8) : ((ggRho c : ℝ) + 40) / 1000 ≤ 114 / 100 := by
  have : ∀ c < 8, ggRho c ≤ 1100 := by decide
  have : (ggRho c : ℝ) ≤ 1100 := by exact_mod_cast this c hc
  linarith only [this]

/-- **The table, the fraction and the recurrence.** `δ`, up to 1.14, is the error of the front factor. -/
theorem kF_spec (b : Bool) {bo : Bool} {St : StF} (hSt : StOn St (4998 / 10000) 1505 eSt) {a B : Binary64} {ap y x ys : Pair} {yx : Binary64} {A X : ℝ}
    (h : KIn bo a B ap y x yx A X)
    (p : KPre b B ap y ((lamP ap B).1 * yx) A X) (eys : ys = pSd y (w300 (kt ((lamP ap B).1 * yx))))
    (hP : (if 1 < val B then val B else 1 / 2) < val ((lamP ap B).1 * yx)) :
    ∃ f e : ℝ, 0 < f ∧ 1 / 2 ^ 812 ≤ f ∧ f ≤ 2 ^ 70 ∧ f ≤ 2 ^ 64 * val B ∧ Da ((e / 2 ^ 53 + 1 / 2 ^ 69) * f) (kF b St B ap ys x yx) f ∧ Nm (kF b St B ap ys x yx) ∧
      srT A (val B) (1 - X) * f = betainc A (val B) X ∧ 0 ≤ e ∧ e ≤ 563 / 100 ∧ (114 / 100 + e) * betainc A (val B) X ≤ 7025 / 1000 * (1 - betainc A (val B) X) ∧
      betainc A (val B) X ≤ 61 / 100 := by
  obtain ⟨R, eR⟩ : ∃ R, R = (lamP ap B).1 * yx := ⟨_, rfl⟩
  have hR := abs_le.1 h.hR
  have fR := h.fR
  rw [← eR] at p eys hP hR fR
  have y0 := p.Y0
  have X0 := p.X0
  have X1 : X < 1 := by linarith only [y0]
  have x1 : 0 < 1 + X := by linarith only [X0]
  have A8 := h.A8
  have t700 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 40 * (1 / 4) := by norm_num
  have R5 : 1 / 2 < val R := by split_ifs at hP with c <;> linarith only [hP, c]
  -- nothing is scaled
  have t : kt R = false := by
    obtain ⟨f1, v1⟩ := of_decodes (w := 0x1a70000000000000) (q := 1 / 2 ^ 600) (by decide +kernel)
    push_cast at v1
    refine decide_eq_false fun k => ?_
    have := (lt_iff fR f1).1 k
    rw [v1] at this
    linarith only [this, R5, (by norm_num : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2)]
  have hy := p.hy
  have ny := p.ny
  rw [← eys, t] at hy
  rw [← eys] at ny
  simp only [s300, Bool.false_eq_true, ite_false, mul_one] at hy
  obtain ⟨m, m7, fβ, β0, β1, hB, hβ⟩ := uR_spec h.fB p.B0 h.B8
  obtain ⟨β, eβ⟩ : ∃ β, β = B - uR B := ⟨_, rfl⟩
  rw [← eβ] at fβ β0 β1 hB hβ
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  -- `R` for `B` and for `β`
  obtain ⟨r, er⟩ : ∃ r, r = rR0 A (val B) X := ⟨_, rfl⟩
  have r1 := p.R1
  rw [← er] at hR r1
  have r5 : 49999 / 100000 ≤ r := by linarith only [hR.2, R5, r1, t700]
  have eβL : lm A (val B) = lm A (val β) + m / 2 := by rw [lm, lm, hB]; ring
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * (1 - X) / (1 + X) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact div_pos (by linarith only [y0]) x1
  have rq : ∀ B, rR0 A B X = lm A B * q := fun B => by rw [rR0, hq]; ring
  have L7 : 15 / 2 ≤ lm A (val β) := by unfold lm; linarith only [A8, β0]
  have LA : lm A (val β) ≤ A := by unfold lm; linarith only [β1]
  have rb1 : rR0 A (val β) X ≤ r := by
    rw [er, rq, rq]; exact mul_le_mul_of_nonneg_right (by linarith only [eβL, m0]) q0.le
  have hm : 1 ≤ m → val B * (1 - 1 / 2 ^ 20) ≤ r := fun k => by
    have : (1 : ℝ) ≤ m := by exact_mod_cast k
    rw [ite_eq_left (by linarith only [hB, this, β0])] at hP
    linarith only [hP, hR.2, r1, p.B0, h.B8, hB, this, β0, t700]
  have rb : 49999 / 100000 ≤ rR0 A (val β) X ∧ (1 ≤ m → 7 / 8 ≤ rR0 A (val β) X) := by
    have k : 1 ≤ m → 7 / 8 ≤ rR0 A (val β) X := fun k => Rb A8 β0 hB X0 k (by rw [← er]; exact hm k)
    refine ⟨?_, k⟩
    by_cases c : 1 ≤ m
    · linarith only [k c]
    · have : m = 0 := by omega
      rw [this, Nat.cast_zero, add_zero] at hB
      rw [← hB, ← er]; exact r5
  have yb : 1 / 2 ^ 838 ≤ 1 - X := by
    have a := rb.1
    rw [rq] at a
    have q2 : q ≤ 2 * (1 - X) := by rw [hq, div_le_iff₀ x1]; linarith only [mul_pos y0 X0]
    have := mul_le_mul (LA.trans h.A1) q2 q0.le (by positivity)
    have e : (1 : ℝ) / 2 ^ 838 = 1 / 16 * (1 / 2 ^ 834) := by norm_num
    rw [e, one_div_mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [a, this]
  have rY : Rg (1 - X) := ⟨by
    rw [abs_of_pos y0]; exact le_trans (by norm_num) yb, by rw [abs_of_pos y0]; linarith only [X0, (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 890)]⟩
  have A0 : 0 < A := by linarith only [A8]
  have big : (2 : ℝ) ^ 834 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have rA : Rg A := ⟨by rw [abs_of_pos A0]; linarith only [A8, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1)], by rw [abs_of_pos A0]; exact h.A1.trans big⟩
  have lβ : lm A (val β) * (1 - X) = rR0 A (val β) X * (1 + X) / 2 := by rw [rR0]; field_simp
  have rX := mul_pos (by linarith only [rb.1] : 0 < rR0 A (val β) X) X0
  have W0 : 1 / 8 ≤ (1 - X) * A := by linarith only [mul_le_mul_of_nonneg_right LA y0.le, lβ, rX, rb.1]
  have W1 : (1 - X) * A ≤ 1501 := by linarith only [p.aY]
  have rW : Rg ((1 - X) * A) := ⟨by rw [abs_of_pos (by linarith only [W0])]; linarith only [W0, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 8)],
    by rw [abs_of_pos (by linarith only [W0])]; linarith only [W1, (by norm_num : (1501 : ℝ) ≤ 2 ^ 890)]⟩
  obtain ⟨hw, nw⟩ := Dw.mul b hy h.hap (by norm_num) (by norm_num) rY rA rW
  have hw := hw.mono (by norm_num : (8 : ℝ) + 0 + 2 ≤ 2 ^ 8)
  have A1' := h.A1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 834 ≤ 2 ^ 835)
  obtain ⟨hl, nl⟩ := lamP_spec h.hap h.nap A8 A1' fβ (by
    by_cases c : 0 < m
    · exact le_trans (by norm_num) (hβ c)
    · have : m = 0 := by omega
      rw [this, Nat.cast_zero, add_zero] at hB
      rw [← hB]; exact le_trans (by norm_num) h.B0) (by linarith only [β1])
  obtain ⟨fRb, hRb⟩ := R_near (q := q) hl (by linarith only [L7]) (LA.trans (h.A1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) h.fyx (by rw [hq]; exact h.hyx)
    (by rw [← rq]; linarith only [rb.1]) (by rw [← rq]; linarith only [rb1, r1])
  rw [← rq] at hRb
  obtain ⟨e, M, w, D, e0, e1, w0, w1, w2, hM⟩ := hSt fβ β0 β1 A8 h.A1 h.hap h.nap hl nl hy ny h.hx h.nx hw nw X0 X1 (le_trans (by norm_num) yb) fRb hRb (by
    linarith only [rb.1])
    (by linarith only [rb1, r1])
  have e2 : e ≤ 563 / 100 := e1.trans (by unfold eSt; split_ifs <;> norm_num)
  obtain ⟨f, f0, f1, f2, f3, d, n, i⟩ := dnR_spec b A8 X0 X1 fβ β0 β1 m7 hβ h.fB hB h.B0 (hy.mono (by norm_num)) (hw.mono (by norm_num)) yb W0 w0 w1 w2 hM D
    (by positivity)
    (by linarith only [e2, (by norm_num : (563 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 2 ^ 40)])
  have ek : kF b St B ap ys x yx = dnF b B (pMul b ys ap) (dnL b β ys (pMul b ys ap) (St β (lamP ap β) ap ys (pMul b ys ap) x ((lamP ap β).1 * yx)) m) := by
    rw [← dnG_eq b h.fB β0 β1 hB 7 0 (Nat.zero_le _) (by omega) (by norm_num)]
    unfold kF; rw [← eβ]; rfl
  rw [← ek] at d n
  refine ⟨f, e, f0, f1, f2, f3, d, n, i, e0, e2, ?_⟩
  -- against `1 - V`
  have V0 := betainc_nonneg (a := A) (b := val B) (x := X) A0 p.B0 X0.le X1.le
  by_cases c : 1 ≤ m
  · have mm : (1 : ℝ) ≤ m := by exact_mod_cast c
    have a := ampB A8 (by linarith only [hB, mm, β0]) h.B8 X0 X1 (by rw [← er]; exact hm c)
    have e3 : e ≤ 448 / 100 := by unfold eSt at e1; rwa [ite_eq_left (rb.2 c)] at e1
    have := mul_le_mul_of_nonneg_right (by linarith only [e3] : 114 / 100 + e ≤ 562 / 100) V0
    exact ⟨by linarith only [this, a, V0], by linarith only [a]⟩
  · have m0 : m = 0 := by omega
    rw [m0, Nat.cast_zero, add_zero] at hB
    rw [← hB] at β1 e1
    obtain ⟨a1, a2, a3⟩ := amp1 A8 p.B0 β1 X0 X1 (by rw [← er]; exact r5)
    have a4 := amp2 A8 p.B0 β1 X0 X1
    have k : ∀ {g : ℝ}, e ≤ g → (114 / 100 + e) * betainc A (val B) X ≤ (114 / 100 + g) * betainc A (val B) X := fun h => mul_le_mul_of_nonneg_right (by
      linarith only [h]) V0
    refine ⟨?_, by linarith only [a3]⟩
    unfold eSt at e1
    split_ifs at e1 with c1 c2 c3
    · have := k e1
      linarith only [this, a4 (by linarith only [c1]), V0]
    · linarith only [k e1, a3, V0]
    · linarith only [k e1, a2 (not_le.1 c2).le, V0]
    · linarith only [k e1, a1 (not_le.1 c3).le, V0]

end Mathri.Special.BetaincReg.F64
