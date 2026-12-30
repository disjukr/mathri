/-
`I_x(A, B)` for `A ≥ 8`, `0 < B ≤ 1` and every `x` with `t ≤ 25/37`, that is `2λ(1-x)/(1+x) ≥ 12/25`, by the tables of
`Mathri.Special.BetaincReg.F64.MidData`, within `2^-53` of its value (`mid_near`).
-/
module

public import Mathri.Special.BetaincReg.F64.Mid
public import Mathri.Special.BetaincReg.F64.MidData
import Mathri.Special.BetaincReg.F64.Cert.MidA1
import Mathri.Special.BetaincReg.F64.Cert.MidA2
import Mathri.Special.BetaincReg.F64.Cert.MidAB
import Mathri.Special.BetaincReg.F64.Cert.MidB
import Mathri.Special.BetaincReg.F64.Cert.MidBC
import Mathri.Special.BetaincReg.F64.Cert.MidC
import Mathri.Special.BetaincReg.F64.Cert.MidCD
import Mathri.Special.BetaincReg.F64.Cert.MidD
import Mathri.Special.BetaincReg.F64.Cert.MidDE
import Mathri.Special.BetaincReg.F64.Cert.MidE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Set

/-- A checked cell, for the interval `[l/q, h/g)`. -/
private theorem cell {P : List (List (List ℤ))} {e T W D E : ℕ} {l h q g : ℤ} (k : mBox P e T ⟨W, D, E, ⟨l, h, q, g⟩, ⟨1, 0, 1, 1⟩, ⟨0, 1, 1, 56⟩⟩ = true)
    (hW : 0 < W) (hq : 0 < q) (hg : 0 < g) {n B t0 t1 : ℝ} (h0 : (l : ℝ) ≤ t0 * q) (h1 : t1 * g ≤ h) (n0 : 0 ≤ n) (n1 : n * 56 < 1)
    (B0 : 0 < B) (B1 : B ≤ 1) : MOk P (1 / 2 ^ e) n B t0 t1 := fun t g0 g1 =>
  mBox_spec k hW
    (Iv.in_up hq hg (h0.trans (mul_le_mul_of_nonneg_right g0 (by exact_mod_cast hq.le)))
      ((mul_lt_mul_of_pos_right g1 (by exact_mod_cast hg)).trans_le h1))
    (Iv.in_down Int.one_pos Int.one_pos (by simpa using B1) (by simpa using B0))
    (Iv.in_up Int.one_pos (show (0 : ℤ) < 56 by decide) (by simpa using n0) (by simpa using n1))

/-- From one table to the next. -/
private theorem jump {P Q : List (List (List ℤ))} {A B x δ ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hl : 0 < lm A B) (h0 : 0 < x) (h1 : x < 1)
    (d0 : 0 ≤ δ) (hj : |mR P (1 / lm A B ^ 2) B (mt (lm A B) x) - mR Q (1 / lm A B ^ 2) B (mt (lm A B) x)| ≤
      mR P (1 / lm A B ^ 2) B (mt (lm A B) x) * δ)
    (h : |betainc A B x - dn A B x * mV P A B x| ≤ ε * betainc A B x) :
    |betainc A B x - dn A B x * mV Q A B x| ≤ (ε + δ * (1 + ε)) * betainc A B x := by
  have w : 0 < lm A B * (1 - x) := mul_pos hl (sub_pos.2 h1)
  have p := dn_pos hA hB h0 h1
  have e1 : |dn A B x * mV P A B x - dn A B x * mV Q A B x| ≤ δ * (dn A B x * mV P A B x) := by
    rw [← mul_sub, abs_mul, abs_of_pos p, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    unfold mV
    rw [← sub_div, abs_div, abs_of_pos w, ← mul_div_assoc, mul_comm δ]
    exact div_le_div_of_nonneg_right hj w.le
  have e2 := mul_le_mul_of_nonneg_left (abs_le.1 h).1 d0
  have e3 := abs_sub_le (betainc A B x) (dn A B x * mV P A B x) (dn A B x * mV Q A B x)
  linarith only [e1, e2, e3, h]

/-- The table `P` in place of `F` gives `I_x` within `0.85·2^-53`, for `t` in `[t0, t1]`. -/
def MNear (P : List (List (List ℤ))) (t0 t1 : ℝ) : Prop := ∀ A B x : ℝ, 8 ≤ A → 0 < B → B ≤ 1 → 0 < x → x < 1 →
  t0 ≤ mt (lm A B) x → mt (lm A B) x ≤ t1 →
    |betainc A B x - dn A B x * mV P A B x| ≤ 85 / 100 / 2 ^ 53 * betainc A B x

section
variable {A B : ℝ}

private theorem lm_ge (hA : 8 ≤ A) (hB : 0 < B) : 15 / 2 < lm A B := by unfold lm; linarith only [hA, hB]

private theorem n_ok (hA : 8 ≤ A) (hB : 0 < B) : 0 ≤ 1 / lm A B ^ 2 ∧ 1 / lm A B ^ 2 * 56 < 1 := by
  have h := lm_ge hA hB
  have h2 : (56 : ℝ) < lm A B ^ 2 := by nlinarith only [h]
  refine ⟨by positivity, ?_⟩
  rw [one_div, inv_mul_eq_div, div_lt_one (by linarith only [h2])]; exact h2

/-- `mx` for `t ≥ 1/8`. -/
private theorem mx_pos {l t : ℝ} (hl : 15 / 2 < l) (h0 : 1 / 8 ≤ t) (h1 : t < 1) : 0 < mx l t := by
  have := mul_le_mul_of_nonneg_right h0 (show 0 ≤ 1 + 2 * l by linarith only [hl])
  have := mul_pos (show 0 < l by linarith only [hl]) (show 0 < t by linarith only [h0])
  unfold mx; exact div_pos (by linarith only [‹1 / 8 * (1 + 2 * l) ≤ t * (1 + 2 * l)›, hl]) (by linarith only [this, h1])

private theorem mx_le {l x y : ℝ} (hl : 0 < l) (h0 : 0 ≤ y) (y1 : y < 1) (x1 : x < 1) (h : mt l x ≤ mt l y) (hx : 0 ≤ x) : x ≤ y := by
  unfold mt at h
  rw [div_le_div_iff₀ (mt_den hl hx x1) (mt_den hl h0 y1)] at h
  have : 0 ≤ (4 * l) * (y - x) := by linarith only [h]
  linarith only [nonneg_of_mul_nonneg_right this (by positivity)]

/-- The first cell, from `x = 0`. -/
private theorem first {P : List (List (List ℤ))} {ε t1 : ℝ} (hA : 8 ≤ A) (hB : 0 < B) (h : MOk P ε (1 / lm A B ^ 2) B 0 t1) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) (hx : mt (lm A B) x ≤ t1) : |betainc A B x - dn A B x * mV P A B x| ≤ ε * betainc A B x := by
  have hl : 0 < lm A B := lt_trans (by norm_num) (lm_ge hA hB)
  have a0 : 0 < A := by linarith only [hA]
  refine mid_step a0 hB hl le_rfl h0 h1 (fun t g0 g1 => h t (le_trans ?_ g0) (g1.trans_le hx)) ?_
  · unfold mt; positivity
  · rw [dn_zero a0, betainc_zero]; simp

/-- A cell and the jump after it. -/
private theorem next {P Q : List (List (List ℤ))} {δ ε ε' t0 t1 : ℝ} (hA : 8 ≤ A) (hB : 0 < B) (ht : 1 / 8 ≤ t0) (ht1 : t0 < 1) (d0 : 0 ≤ δ)
    (hs : |betainc A B (mx (lm A B) t0) - dn A B (mx (lm A B) t0) * mV P A B (mx (lm A B) t0)| ≤ ε * betainc A B (mx (lm A B) t0))
    (hj : |mR P (1 / lm A B ^ 2) B t0 - mR Q (1 / lm A B ^ 2) B t0| ≤ mR P (1 / lm A B ^ 2) B t0 * δ) (he : ε + δ * (1 + ε) ≤ ε')
    {e : ℕ} (h : MOk Q (1 / 2 ^ e) (1 / lm A B ^ 2) B t0 t1) (hee : 1 / 2 ^ e ≤ ε') {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (g0 : t0 ≤ mt (lm A B) x)
    (g1 : mt (lm A B) x ≤ t1) : |betainc A B x - dn A B x * mV Q A B x| ≤ ε' * betainc A B x := by
  have hL := lm_ge hA hB
  have hl : 0 < lm A B := lt_trans (by norm_num) hL
  have a0 : 0 < A := by linarith only [hA]
  have t00 : 0 < t0 := by linarith only [ht]
  have p0 := mx_pos hL ht ht1
  have p1 := mx_lt hl t00 ht1
  have em := mt_mx hl t00 ht1
  have j := jump a0 hB hl p0 p1 d0 (by rw [em]; exact hj) hs
  refine mid_step a0 hB hl p0.le (mx_le hl h0.le h1 p1 (by rw [em]; exact g0) p0.le) h1 (fun t q0 q1 => ?_)
    (j.trans (mul_le_mul_of_nonneg_right he (betainc_nonneg a0 hB p0.le p1.le)))
  rw [em] at q0
  obtain ⟨f', d, r⟩ := h t q0 (q1.trans_le g1)
  refine ⟨f', d, r.trans (mul_le_mul_of_nonneg_left hee ?_)⟩
  have hD := mt_den hl h0.le h1
  have : mt (lm A B) x < 1 := by unfold mt; rw [div_lt_one hD]; linarith only [mul_pos hl (sub_pos.2 h1)]
  linarith only [this, q1]
end

private theorem jmp {P Q : List (List (List ℤ))} {e T W D E : ℕ} {l q : ℤ} (k : jBox P Q e T ⟨W, D, E, ⟨l, 0, q, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 1, 1, 56⟩⟩ = true)
    (hW : 0 < W) (hq : 0 < q) {n B : ℝ} (n0 : 0 ≤ n) (n1 : n * 56 < 1) (B0 : 0 < B) (B1 : B ≤ 1) :
    |mR P n B (l / q) - mR Q n B (l / q)| ≤ mR P n B (l / q) * (1 / 2 ^ e) :=
  jBox_spec k hW (Iv.in_pt l hq) (Iv.in_down Int.one_pos Int.one_pos (by simpa using B1) (by simpa using B0))
    (Iv.in_up Int.one_pos (show (0 : ℤ) < 56 by decide) (by simpa using n0) (by simpa using n1))

/-- The errors along the chain: `2^-54`, and `2^-55` and `2^-58` at the jumps. -/
private noncomputable def ea : ℝ := 1 / 2 ^ 54
private noncomputable def eb : ℝ := ea + 1 / 2 ^ 55 * (1 + ea)
private noncomputable def ec : ℝ := eb + 1 / 2 ^ 58 * (1 + eb)
private noncomputable def ed : ℝ := ec + 1 / 2 ^ 58 * (1 + ec)
private noncomputable def ee : ℝ := ed + 1 / 2 ^ 58 * (1 + ed)

/-- Every cell of the chain. -/
private theorem chain {A B : ℝ} (hA : 8 ≤ A) (hB : 0 < B) (hB1 : B ≤ 1) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (mt (lm A B) x ≤ 1 / 8 → |betainc A B x - dn A B x * mV mA A B x| ≤ ea * betainc A B x) ∧
    (1 / 8 ≤ mt (lm A B) x → mt (lm A B) x ≤ 1 / 5 → |betainc A B x - dn A B x * mV mB A B x| ≤ eb * betainc A B x) ∧
    (1 / 5 ≤ mt (lm A B) x → mt (lm A B) x ≤ 5 / 14 → |betainc A B x - dn A B x * mV mC A B x| ≤ ec * betainc A B x) ∧
    (5 / 14 ≤ mt (lm A B) x → mt (lm A B) x ≤ 1 / 2 → |betainc A B x - dn A B x * mV mD A B x| ≤ ed * betainc A B x) ∧
    (1 / 2 ≤ mt (lm A B) x → mt (lm A B) x ≤ 25 / 37 → |betainc A B x - dn A B x * mV mE A B x| ≤ ee * betainc A B x) := by
  obtain ⟨n0, n1⟩ := n_ok hA hB
  have hL := lm_ge hA hB
  have hl : 0 < lm A B := lt_trans (by norm_num) hL
  have at_ : ∀ {t : ℝ}, 1 / 8 ≤ t → t < 1 → 0 < mx (lm A B) t ∧ mx (lm A B) t < 1 ∧ mt (lm A B) (mx (lm A B) t) = t := fun g0 g1 =>
    ⟨mx_pos hL g0 g1, mx_lt hl (by linarith only [g0]) g1, mt_mx hl (by linarith only [g0]) g1⟩
  have cA : MOk mA ea (1 / lm A B ^ 2) B 0 (1 / 8) := fun t g0 g1 => (lt_or_ge t (1 / 16)).elim
    (fun h => cell kA1 (by decide) (by decide) (by decide) (t0 := 0) (t1 := 1 / 16) (by norm_num) (by norm_num) n0 n1 hB hB1 t g0 h)
    (fun h => cell kA2 (by decide) (by decide) (by decide) (t0 := 1 / 16) (t1 := 1 / 8) (by norm_num) (by norm_num) n0 n1 hB hB1 t h g1)
  have cB := cell kB (by decide) (by decide) (by decide) (t0 := 1 / 8) (t1 := 1 / 5) (by norm_num) (by norm_num) n0 n1 hB hB1
  have cC := cell kC (by decide) (by decide) (by decide) (t0 := 1 / 5) (t1 := 5 / 14) (by norm_num) (by norm_num) n0 n1 hB hB1
  have cD := cell kD (by decide) (by decide) (by decide) (t0 := 5 / 14) (t1 := 1 / 2) (by norm_num) (by norm_num) n0 n1 hB hB1
  have cE := cell kE (by decide) (by decide) (by decide) (t0 := 1 / 2) (t1 := 25 / 37) (by norm_num) (by norm_num) n0 n1 hB hB1
  have jB := jmp kAB (by decide) (by decide) n0 n1 hB hB1
  have jC := jmp kBC (by decide) (by decide) n0 n1 hB hB1
  have jD := jmp kCD (by decide) (by decide) n0 n1 hB hB1
  have jE := jmp kDE (by decide) (by decide) n0 n1 hB hB1
  push_cast at jB jC jD jE
  have rA : ∀ {y : ℝ}, 0 < y → y < 1 → mt (lm A B) y ≤ 1 / 8 → _ := fun {y} g0 g1 g => first hA hB cA (x := y) g0.le g1 g
  obtain ⟨a1, a2, a3⟩ := at_ (t := 1 / 8) (by norm_num) (by norm_num)
  have rB : ∀ {y : ℝ}, 0 < y → y < 1 → _ → mt (lm A B) y ≤ 1 / 5 → _ := fun {y} g0 g1 =>
    next hA hB (by norm_num) (by norm_num) (by norm_num) (rA a1 a2 a3.le) jB (ε' := eb) le_rfl cB (by norm_num [eb, ea]) (x := y) g0 g1
  obtain ⟨b1, b2, b3⟩ := at_ (t := 1 / 5) (by norm_num) (by norm_num)
  have rC : ∀ {y : ℝ}, 0 < y → y < 1 → _ → mt (lm A B) y ≤ 5 / 14 → _ := fun {y} g0 g1 =>
    next hA hB (by norm_num) (by norm_num) (by norm_num) (rB b1 b2 (by rw [b3]; norm_num) b3.le) jC (ε' := ec) le_rfl cC (by norm_num [ec, eb, ea]) (x := y) g0 g1
  obtain ⟨c1, c2, c3⟩ := at_ (t := 5 / 14) (by norm_num) (by norm_num)
  have rD : ∀ {y : ℝ}, 0 < y → y < 1 → _ → mt (lm A B) y ≤ 1 / 2 → _ := fun {y} g0 g1 =>
    next hA hB (by norm_num) (by norm_num) (by norm_num) (rC c1 c2 (by rw [c3]; norm_num) c3.le) jD (ε' := ed) le_rfl cD (by norm_num [ed, ec, eb, ea]) (x := y) g0 g1
  obtain ⟨d1, d2, d3⟩ := at_ (t := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨rA h0 h1, rB h0 h1, rC h0 h1, rD h0 h1,
    next hA hB (by norm_num) (by norm_num) (by norm_num) (rD d1 d2 (by rw [d3]; norm_num) d3.le) jE (ε' := ee) le_rfl cE (by norm_num [ee, ed, ec, eb, ea]) h0 h1⟩

private theorem err : ea ≤ 85 / 100 / 2 ^ 53 ∧ eb ≤ 85 / 100 / 2 ^ 53 ∧ ec ≤ 85 / 100 / 2 ^ 53 ∧ ed ≤ 85 / 100 / 2 ^ 53 ∧
    ee ≤ 85 / 100 / 2 ^ 53 := by
  norm_num [ee, ed, ec, eb, ea]

/-- **`I_x` by the five tables**, for `t ≤ 25/37`. -/
theorem mid_near : MNear mA 0 (1 / 8) ∧ MNear mB (1 / 8) (1 / 5) ∧ MNear mC (1 / 5) (5 / 14) ∧ MNear mD (5 / 14) (1 / 2) ∧
    MNear mE (1 / 2) (25 / 37) := by
  obtain ⟨a, b, c, d, e⟩ := err
  have p : ∀ {A B x : ℝ}, 8 ≤ A → 0 < B → 0 < x → x < 1 → 0 ≤ betainc A B x := fun hA hB h0 h1 =>
    betainc_nonneg (by linarith only [hA]) hB h0.le h1.le
  exact ⟨fun A B x hA h hB h0 h1 _ g => ((chain hA h hB h0 h1).1 g).trans (mul_le_mul_of_nonneg_right a (p hA h h0 h1)),
    fun A B x hA h hB h0 h1 g' g => ((chain hA h hB h0 h1).2.1 g' g).trans (mul_le_mul_of_nonneg_right b (p hA h h0 h1)),
    fun A B x hA h hB h0 h1 g' g => ((chain hA h hB h0 h1).2.2.1 g' g).trans (mul_le_mul_of_nonneg_right c (p hA h h0 h1)),
    fun A B x hA h hB h0 h1 g' g => ((chain hA h hB h0 h1).2.2.2.1 g' g).trans (mul_le_mul_of_nonneg_right d (p hA h h0 h1)),
    fun A B x hA h hB h0 h1 g' g => ((chain hA h hB h0 h1).2.2.2.2 g' g).trans (mul_le_mul_of_nonneg_right e (p hA h h0 h1))⟩

end Mathri.Special.BetaincReg.F64
