/-
The recurrence in `B` of the binary64 `betainc_reg` on `F = p/q`, `F(B) = I_x(A, B)·A·(1-x)·Beta(A, B)/(x^A·(1-x)^B)` (`bPhi`):
`F(B+1) = (y·A + B·F(B))/(y·A + B·y)`. No step cancels, so that the relative error of the start is kept (`dnL_spec`), and the result times the front factor
is `I_x(A, B)` (`dnF_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.MidStart
public import Mathri.Special.BetaincReg.F64.SerReal
public import Mathri.Special.BetaincReg.F64.SerD
public import Mathri.Special.BetaincReg.F64.DWDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {A B x : ℝ}

/-- `dn` with the parameters exchanged. -/
theorem srT_dn (A B y : ℝ) : srT A B y = dn A B (1 - y) / B := by
  rw [srT, dn, dn, ProbabilityTheory.beta, ProbabilityTheory.beta, sub_sub_cancel, add_comm B A, mul_comm (y ^ B), mul_comm (Real.Gamma B)]

/-- `I_x(A, B+1) = I_x(A, B) + x^A·y^B/(B·Beta(A, B))`. -/
theorem inc_succ (hA : 0 < A) (hB : 0 < B) (h0 : 0 < x) (h1 : x < 1) : betainc A (B + 1) x = betainc A B x + dn A B x / B := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have y1 : 1 - x < 1 := by linarith only [h0]
  obtain ⟨e1, e2⟩ := co_step (B := B + 1) hA (by linarith only [hB]) y0 y1
  rw [← e2, add_sub_cancel_right, srT_dn, sub_sub_cancel] at e1
  have s1 := betainc_add_betainc (a := A) (b := B) hA hB h0.le h1.le
  have s2 := betainc_add_betainc (a := A) (b := B + 1) hA (by linarith only [hB]) h0.le h1.le
  linarith only [e1, s1, s2]

/-- **The recurrence.** -/
theorem bPhi_succ (hA : 0 < A) (hB : 0 < B) (h0 : 0 < x) (h1 : x < 1) :
    bPhi A (B + 1) x = ((1 - x) * A + B * bPhi A B x) / ((1 - x) * A + B * (1 - x)) := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have D := dn_pos hA hB h0 h1
  have AB : 0 < A + B := by linarith only [hA, hB]
  have e : dn A (B + 1) x = dn A B x * ((1 - x) * (A + B) / B) := by
    rw [dn, dn, ProbabilityTheory.beta, ProbabilityTheory.beta, ← add_assoc, Real.Gamma_add_one hB.ne', Real.Gamma_add_one AB.ne', Real.rpow_add_one y0.ne']
    have g1 := (Real.Gamma_pos_of_pos hA).ne'
    have g2 := (Real.Gamma_pos_of_pos hB).ne'
    have g3 := (Real.Gamma_pos_of_pos AB).ne'
    field_simp
  rw [bPhi, bPhi, inc_succ hA hB h0 h1, e, show (1 - x) * A + B * (1 - x) = (1 - x) * (A + B) by ring]
  generalize dn A B x = D at *
  field_simp
  ring

/-- `F` stays of moderate size. -/
theorem bPhi_range (hA : 8 ≤ A) (hB : 0 < B) (B1 : B ≤ 1) (h0 : 0 < x) (h1 : x < 1) (W0 : 1 / 8 ≤ (1 - x) * A) (F0 : 1 / 2 ^ 10 ≤ bPhi A B x) (F1 : bPhi A B x ≤ 2 ^ 10) :
    ∀ m : ℕ, m ≤ 7 → 1 / 2 ^ 10 ≤ bPhi A (B + m) x ∧ bPhi A (B + m) x ≤ 2 ^ (10 + 7 * m) := by
  intro m
  induction m with
  | zero => intro _; rw [Nat.cast_zero, add_zero]; exact ⟨F0, F1⟩
  | succ m ih =>
    intro hm
    obtain ⟨i0, i1⟩ := ih (by omega)
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (m : ℝ) ≤ 6 := by exact_mod_cast (by omega : m ≤ 6)
    have y0 : 0 < 1 - x := by linarith only [h1]
    have b := bPhi_succ (B := B + m) (by linarith only [hA] : 0 < A) (by linarith only [hB, m0]) h0 h1
    have F' : 0 < bPhi A (B + m) x := lt_of_lt_of_le (by positivity) i0
    have s0 : 0 < B + m := by linarith only [hB, m0]
    have t := mul_pos s0 y0
    have t2 := mul_pos s0 F'
    have yA : 8 * (1 - x) ≤ (1 - x) * A := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hA y0.le
    have t3 := mul_le_mul_of_nonneg_right (by linarith only [B1, m1] : B + m ≤ 7) y0.le
    rw [Nat.cast_succ, ← add_assoc, b, le_div_iff₀ (by linarith only [t, W0]), div_le_iff₀ (by linarith only [t, W0])]
    refine ⟨by linarith only [t2, t3, yA, W0], ?_⟩
    have t4 := mul_le_mul_of_nonneg_right (by linarith only [B1, m1] : B + m ≤ 7) F'.le
    have t5 := mul_le_mul_of_nonneg_left W0 (by positivity : (0 : ℝ) ≤ 2 ^ (10 + 7 * m))
    have t6 : (1 : ℝ) ≤ 2 ^ (10 + 7 * m) := one_le_pow₀ (by norm_num)
    have t7 := mul_le_mul_of_nonneg_right t6 (by linarith only [W0] : 0 ≤ (1 - x) * A)
    have t8 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (10 + 7 * m)) t.le
    rw [show 10 + 7 * (m + 1) = 10 + 7 * m + 7 by ring, pow_add _ _ 7]
    linarith only [t4, i1, t5, t6, t7, t8]

/-! ## The program -/

/-- One step, `s = b + j`. -/
def dnS (b : Bool) (B K : Binary64) (y yA : Pair) (F : Pair × Pair) : Pair × Pair :=
  let s := t2s B K
  (pAd2 (pMul b yA F.2) (pMul b s F.1), pMul b (pAd2 yA (pMul b s y)) F.2)

/-- `m` steps from `b`. -/
def dnL (b : Bool) (B : Binary64) (y yA : Pair) (F : Pair × Pair) : ℕ → Pair × Pair
  | 0 => F
  | j + 1 => dnS b B (dK j) y yA (dnL b B y yA F j)

/-- The factor of the front: `B·F/(y·A)`. -/
def dnF (b : Bool) (B : Binary64) (yA : Pair) (F : Pair × Pair) : Pair := pDivN b (pMulD b F.1 B) (pMul b F.2 yA)

private theorem rgP {z : ℝ} (h0 : 1 / 2 ^ 890 ≤ z) (h1 : z ≤ 2 ^ 890) : Rg z := by
  have : 0 < z := lt_of_lt_of_le (by positivity) h0
  exact ⟨by rwa [abs_of_pos this], by rwa [abs_of_pos this]⟩

private theorem two18 : (2 : ℝ) ^ 10 + 2 ^ 15 + 2 ≤ 2 ^ 18 := by norm_num

private theorem dw82 {p : Pair} {X k : ℝ} (h : Dw k p X) (hk : k ≤ 2 ^ 18) (X0 : 0 < X) : Da (1 / 2 ^ 82 * X) p X := by
  have e : k / 2 ^ 100 ≤ 1 / 2 ^ 82 := by rw [div_le_iff₀ (by positivity), show (1 : ℝ) / 2 ^ 82 * 2 ^ 100 = 2 ^ 18 by norm_num]; exact hk
  exact Da.mono h (by rw [abs_of_pos X0]; exact mul_le_mul_of_nonneg_right e X0.le)

private theorem two40 : (2 : ℝ) ^ 15 ≤ 2 ^ 40 := by norm_num

/-- A pair within `e·X`, `e` not small enough for `Dw`, times one that is. -/
private theorem mulE_da (b : Bool) {p q : Pair} {e k X Y : ℝ} (hq : Dw k q Y) (hp : Da (e * X) p X) (hk : k ≤ 2 ^ 20) (e1 : e ≤ 1 / 2 ^ 20)
    (X0 : 0 < X) (Y0 : 1 / 2 ^ 890 ≤ Y) (Y1 : Y ≤ 2 ^ 890) (Xl : 1 / 2 ^ 888 ≤ X) (Xh : X ≤ 2 ^ 888) (P0 : 1 / 2 ^ 888 ≤ Y * X) (P1 : Y * X ≤ 2 ^ 888) :
    Da ((e + 1 / 2 ^ 78) * (Y * X)) (pMul b q p) (Y * X) := by
  have y0 : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  have r := hp.err
  have hp := hp.self
  generalize val p.1 + val p.2 = V at *
  have m := mul_le_mul_of_nonneg_right e1 X0.le
  have r' := abs_le.1 r
  have v0 : X / 2 ≤ V := by linarith only [r'.1, m, X0]
  have v1 : V ≤ 2 * X := by linarith only [r'.2, m, X0]
  have V0 : 0 < V := by linarith only [v0, X0]
  have c0 := mul_le_mul_of_nonneg_left v0 y0.le
  have c1 := mul_le_mul_of_nonneg_left v1 y0.le
  have l1 : (1 : ℝ) / 2 ^ 890 * 4 = 1 / 2 ^ 888 := by norm_num
  have l2 : (2 : ℝ) ^ 888 * 4 = 2 ^ 890 := by norm_num
  have l3 : (0 : ℝ) < 1 / 2 ^ 890 := by positivity
  have l4 : (0 : ℝ) < 2 ^ 888 := by positivity
  obtain ⟨d, -⟩ := Dw.mul b hq hp (hk.trans (by norm_num)) (by norm_num) (rgP Y0 Y1) (rgP (by linarith only [v0, Xl, l1, l3]) (by linarith only [v1, Xh, l2, l4]))
    (rgP (by linarith only [c0, P0, l1, l3]) (by linarith only [c1, P1, l2, l4]))
  have t : |Y * V - Y * X| ≤ e * (Y * X) := by
    rw [← mul_sub, abs_mul, abs_of_pos y0]
    have := mul_le_mul_of_nonneg_left r y0.le
    linarith only [this]
  refine (Da.to d t).mono ?_
  rw [abs_of_pos (mul_pos y0 V0)]
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hk] : k + 0 + 2 ≤ 2 ^ 20 + 2) (by positivity : (0 : ℝ) ≤ 2 ^ 100)) (mul_pos y0 V0).le
  linarith only [this, c1, mul_pos y0 X0]

/-- **A step.** -/
theorem dnS_spec (b : Bool) {B K : Binary64} {y yA : Pair} {F : Pair × Pair} {s Y W Q P e κ : ℝ} (hs : Dw 0 (t2s B K) s) (s0 : 1 / 2 ^ 52 ≤ s) (s1 : s ≤ 8)
    (hy : Dw (2 ^ 10) y Y) (hw : Dw (2 ^ 10) yA W) (Y0 : 1 / 2 ^ 838 ≤ Y) (Y1 : Y ≤ 1) (W0 : 1 / 8 ≤ W) (W1 : W ≤ 2 ^ 11) (hq : Dw κ F.2 Q) (hp : Da (e * P) F.1 P)
    (κ1 : κ ≤ 2 ^ 15) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 30) (Q0 : 1 / 2 ^ 100 ≤ Q) (Q1 : Q ≤ 2 ^ 860) (P0 : 1 / 2 ^ 100 ≤ P) (P1 : P ≤ 2 ^ 880) :
    Da ((e + 1 / 2 ^ 76) * (W * Q + s * P)) (dnS b B K y yA F).1 (W * Q + s * P) ∧ Dw (κ + 2 ^ 11) (dnS b B K y yA F).2 ((W + s * Y) * Q) := by
  have s' : 0 < s := lt_of_lt_of_le (by positivity) s0
  have Y' : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  have W' : 0 < W := by linarith only [W0]
  have Q' : 0 < Q := lt_of_lt_of_le (by positivity) Q0
  have P' : 0 < P := lt_of_lt_of_le (by positivity) P0
  have a1 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 838 * (1 / 2 ^ 52) := by norm_num
  have a2 : (1 : ℝ) / 2 ^ 888 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 52) := by norm_num
  have a3 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 52 := by norm_num
  have a4 : (1 : ℝ) / 2 ^ 888 ≤ 1 / 2 ^ 100 := by norm_num
  have a5 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 888 := by norm_num
  have b1 : (8 : ℝ) * 2 ^ 880 ≤ 2 ^ 888 := by norm_num
  have b2 : (2 : ℝ) ^ 12 * 2 ^ 860 ≤ 2 ^ 888 := by norm_num
  have b3 : (2 : ℝ) ^ 888 * 2 ≤ 2 ^ 890 := by norm_num
  have b4 : (2 : ℝ) ^ 12 ≤ 2 ^ 888 := by norm_num
  have b5 : (2 : ℝ) ^ 860 ≤ 2 ^ 888 := by norm_num
  have b6 : (2 : ℝ) ^ 880 ≤ 2 ^ 888 := by norm_num
  have sY : s * Y ≤ 8 * 1 := mul_le_mul s1 Y1 Y'.le (by norm_num)
  have sY0 : 1 / 2 ^ 838 * (1 / 2 ^ 52) ≤ s * Y := by rw [mul_comm s]; exact mul_le_mul Y0 s0 (by positivity) Y'.le
  have WQ : W * Q ≤ 2 ^ 12 * 2 ^ 860 := mul_le_mul (by linarith only [W1]) Q1 Q'.le (by positivity)
  have WQ0 : 1 / 2 ^ 100 * (1 / 2 ^ 52) ≤ W * Q := by
    have := mul_le_mul W0 Q0 (by positivity) W'.le
    exact le_trans (by norm_num) this
  have sP : s * P ≤ 8 * 2 ^ 880 := mul_le_mul s1 P1 P'.le (by norm_num)
  have sP0 : 1 / 2 ^ 100 * (1 / 2 ^ 52) ≤ s * P := by rw [mul_comm s]; exact mul_le_mul P0 s0 (by positivity) P'.le
  have V' : 0 < W + s * Y := by linarith only [W', mul_pos s' Y']
  have VQ : (W + s * Y) * Q ≤ 2 ^ 12 * 2 ^ 860 := mul_le_mul (by linarith only [W1, sY]) Q1 Q'.le (by positivity)
  have VQ0 : W * Q ≤ (W + s * Y) * Q := mul_le_mul_of_nonneg_right (by linarith only [mul_pos s' Y']) Q'.le
  have rW : Rg W := rgP (by linarith only [W0, a3]) (by linarith only [W1, b4, b3])
  have rQ : Rg Q := rgP (by linarith only [Q0, a4, a5]) (by linarith only [Q1, b5, b3])
  constructor
  · obtain ⟨m1, -⟩ := Dw.mul b hw hq (by norm_num) (κ1.trans two40) rW rQ (rgP (by linarith only [WQ0, a2, a5]) (by linarith only [WQ, b2, b3]))
    have m2 := mulE_da b hs hp (by norm_num) (e1.trans (by norm_num)) P' (by linarith only [s0, a3]) (by linarith only [s1, b4, b3]) (by linarith only [P0, a4])
      (by linarith only [P1, b6]) (by linarith only [sP0, a2]) (by linarith only [sP, b1])
    have eP := mul_nonneg e0 (mul_pos s' P').le
    have eQ := mul_nonneg e0 (mul_pos W' Q').le
    have eP1 := mul_le_mul_of_nonneg_right e1 (mul_pos s' P').le
    have m1' := dw82 m1 (by linarith only [κ1, two18]) (mul_pos W' Q')
    have b7 : (2 : ℝ) ^ 890 * 512 = 2 ^ 899 := by norm_num
    obtain ⟨a, -⟩ := Da.add m1' m2 (by rw [abs_of_pos (mul_pos W' Q')]; linarith only [WQ, b2, b3, b7, mul_pos W' Q'])
      (by rw [abs_of_pos (mul_pos s' P')]; linarith only [sP, b1, b3, b7, mul_pos s' P', eP1])
    refine a.mono ?_
    rw [abs_of_pos (mul_pos W' Q'), abs_of_pos (mul_pos s' P')]
    linarith only [eP, eQ, eP1, mul_pos W' Q', mul_pos s' P']
  · obtain ⟨m1, -⟩ := Dw.mul b hs hy (by norm_num) (by norm_num) (rgP (by linarith only [s0, a3]) (by linarith only [s1, b4, b3]))
      (rgP (Y0.trans' (by norm_num)) (by linarith only [Y1, b4, b3])) (rgP (a1.trans sY0) (by linarith only [sY, b4, b3]))
    obtain ⟨m2, -⟩ := Dw.add (m := 2 ^ 10 + 2) hw m1 (mul_pos W' (mul_pos s' Y')).le (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_of_pos W']; linarith only [W1, b4, b3]) (by rw [abs_of_pos (mul_pos s' Y')]; linarith only [sY, b4, b3])
    obtain ⟨m3, -⟩ := Dw.mul b m2 hq (by norm_num) (κ1.trans two40) (rgP (by linarith only [W0, a3, mul_pos s' Y']) (by linarith only [W1, sY, b4, b3])) rQ
      (rgP (by linarith only [WQ0, VQ0, a2, a5]) (by linarith only [VQ, b2, b3]))
    exact m3.mono (by linarith only)

/-- **The steps**: `W = y·A`, `w` a bound of `W + 8`. -/
theorem dnL_spec (b : Bool) {B : Binary64} {y yA : Pair} {F : Pair × Pair} {Q P e w M : ℝ} (hA : 8 ≤ A) (x0 : 0 < x) (x1 : x < 1) (fB : Fin64 B)
    (B0 : 1 / 2 ^ 52 ≤ val B) (B1 : val B ≤ 1) (hy : Dw (2 ^ 10) y (1 - x)) (hw : Dw (2 ^ 10) yA ((1 - x) * A)) (Y0 : 1 / 2 ^ 838 ≤ 1 - x) (W0 : 1 / 8 ≤ (1 - x) * A)
    (w0 : 16 ≤ w) (W1 : (1 - x) * A + 8 ≤ w) (w1 : w ≤ 2 ^ 11) (hM : M * w ^ 7 ≤ 2 ^ 864)
    (hq : Dw (2 ^ 10) F.2 Q) (hp : Da (e * P) F.1 P) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 40) (Q0 : 1 / 2 ^ 10 ≤ Q) (Q1 : Q ≤ M) (P0 : 1 / 2 ^ 10 ≤ P) (P1 : P ≤ 16 * M)
    (hP : P = bPhi A (val B) x * Q) : ∀ m : ℕ, m ≤ 7 → ∃ Q' P', Dw (2 ^ 10 + m * 2 ^ 11) (dnL b B y yA F m).2 Q' ∧ Da ((e + m / 2 ^ 76) * P') (dnL b B y yA F m).1 P' ∧
      1 / 2 ^ (10 + 3 * m) ≤ Q' ∧ Q' ≤ M * w ^ m ∧ 1 / 2 ^ (10 + 3 * m) ≤ P' ∧ P' ≤ 16 * (M * w ^ m) ∧ P' = bPhi A (val B + m) x * Q' := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨Q, P, by simpa [dnL] using hq, by simpa [dnL] using hp, by simpa using Q0, by simpa using Q1, by simpa using P0, by simpa using P1, by simpa using hP⟩
  | succ m ih =>
    intro hm
    obtain ⟨Q', P', q, p, q0, q1, p0, p1, h⟩ := ih (by omega)
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (m : ℝ) ≤ 6 := by exact_mod_cast (by omega : m ≤ 6)
    have M0 : 0 < M := lt_of_lt_of_le (by positivity) (Q0.trans Q1)
    have wp : 0 < w := by linarith only [w0]
    have Mw : M * w ^ m * w ≤ 2 ^ 864 := by
      rw [mul_assoc, ← pow_succ]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [w0]) hm) M0.le).trans hM
    have Mw' := mul_le_mul_of_nonneg_left w0 (by positivity : 0 ≤ M * w ^ m)
    have Mw2 : M * w ^ m ≤ 2 ^ 860 := by
      have : (2 : ℝ) ^ 864 = 2 ^ 860 * 16 := by norm_num
      linarith only [Mw, Mw', this]
    have l1 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ (10 + 3 * m) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have l2 : (1 : ℝ) / 2 ^ (10 + 3 * (m + 1)) = 1 / 8 * (1 / 2 ^ (10 + 3 * m)) := by
      rw [show 10 + 3 * (m + 1) = 3 + (10 + 3 * m) by ring, pow_add]; field_simp; norm_num
    obtain ⟨fK, vK⟩ := dK_ok (k := m) (by omega)
    have bp : 0 < val B := lt_of_lt_of_le (by positivity) B0
    have hs := (Dw.two (a := B) (b := dK m) fB fK (by rw [abs_of_pos bp]; exact B1.trans (one_le_pow₀ (by norm_num)))
      (by rw [vK, abs_of_nonneg m0]; exact m1.trans (le_trans (by norm_num : (6 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))))).1
    rw [vK] at hs
    have b2 : (16 : ℝ) * 2 ^ 860 ≤ 2 ^ 880 := by norm_num
    obtain ⟨r1, r2⟩ := dnS_spec b hs (by linarith only [B0, m0]) (by linarith only [B1, m1]) hy hw Y0 (by linarith only [x0]) W0 (by linarith only [W1, w1]) q p
      (by linarith only [m1, (by norm_num : (2 : ℝ) ^ 10 + 6 * 2 ^ 11 ≤ 2 ^ 15)]) (by positivity)
      (by linarith only [e1, m1, (by norm_num : (1 : ℝ) / 2 ^ 40 + 6 / 2 ^ 76 ≤ 1 / 2 ^ 30)]) (l1.trans q0) (q1.trans Mw2) (l1.trans p0)
      (by linarith only [p1, Mw2, b2])
    have Q2 : 0 < Q' := lt_of_lt_of_le (by positivity) q0
    have P2 : 0 < P' := lt_of_lt_of_le (by positivity) p0
    have y0 : 0 < 1 - x := by linarith only [x1]
    have s0 : 0 < val B + m := by linarith only [bp, m0]
    have sy : (val B + m) * (1 - x) ≤ 8 * 1 := mul_le_mul (by linarith only [B1, m1]) (by linarith only [x0]) y0.le (by norm_num)
    have sy0 := mul_pos s0 y0
    have wq := mul_le_mul_of_nonneg_right W0 Q2.le
    have sp : (val B + m) * P' ≤ w / 2 * (16 * (M * w ^ m)) := mul_le_mul (by linarith only [B1, m1, w0]) p1 P2.le (by positivity)
    have wq2 : (1 - x) * A * Q' ≤ w * (M * w ^ m) := mul_le_mul (by linarith only [W1]) q1 Q2.le wp.le
    refine ⟨((1 - x) * A + (val B + m) * (1 - x)) * Q', (1 - x) * A * Q' + (val B + m) * P', r2.mono (by push_cast; linarith only), r1.mono ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_right (by push_cast; linarith only) (by positivity)
    · rw [l2]; linarith only [wq, q0, mul_pos sy0 Q2]
    · rw [pow_succ]
      have := mul_le_mul (by linarith only [W1, sy] : (1 - x) * A + (val B + m) * (1 - x) ≤ w) q1 Q2.le wp.le
      linarith only [this]
    · rw [l2]; linarith only [wq, q0, mul_pos s0 P2]
    · rw [pow_succ]; linarith only [sp, wq2, mul_pos (by positivity : 0 < M * w ^ m) wp]
    · have b := bPhi_succ (B := val B + m) (by linarith only [hA] : 0 < A) s0 x0 x1
      rw [Nat.cast_succ, ← add_assoc, b, h]
      have : (1 - x) * A + (val B + m) * (1 - x) ≠ 0 := by linarith only [sy0, W0]
      field_simp

/-- **The factor of the front.** `P/Q` is `F`: the pair is within `e + 2^-70` of `B·F/(y·A)`, and that times `x^A·y^B/(B·Beta(A, B))` is `I_x(A, B)`. -/
theorem dnF_spec (b : Bool) {B : Binary64} {yA : Pair} {F : Pair × Pair} {Q P e κ : ℝ} (hA : 8 ≤ A) (x0 : 0 < x) (x1 : x < 1) (fB : Fin64 B)
    (B0 : 1 / 2 ^ 780 ≤ val B) (B1 : val B ≤ 8) (hw : Dw (2 ^ 10) yA ((1 - x) * A)) (W0 : 1 / 8 ≤ (1 - x) * A) (W1 : (1 - x) * A ≤ 2 ^ 11)
    (hq : Dw κ F.2 Q) (hp : Da (e * P) F.1 P) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 2 ^ 15) (e1 : e ≤ 1 / 2 ^ 30) (Q0 : 1 / 2 ^ 40 ≤ Q) (Q1 : Q ≤ 2 ^ 864)
    (P0 : 1 / 2 ^ 40 ≤ P) (P1 : P ≤ 2 ^ 868) (hP : P = bPhi A (val B) x * Q) (F0 : 1 / 2 ^ 20 ≤ bPhi A (val B) x) (F1 : bPhi A (val B) x ≤ 2 ^ 60) :
    Da ((e + 1 / 2 ^ 70) * (val B * bPhi A (val B) x / ((1 - x) * A))) (dnF b B yA F) (val B * bPhi A (val B) x / ((1 - x) * A)) ∧ Nm (dnF b B yA F) ∧
      srT A (val B) (1 - x) * (val B * bPhi A (val B) x / ((1 - x) * A)) = betainc A (val B) x := by
  have A0 : 0 < A := by linarith only [hA]
  have bp : 0 < val B := lt_of_lt_of_le (by positivity) B0
  have y0 : 0 < 1 - x := by linarith only [x1]
  have W' : 0 < (1 - x) * A := by positivity
  have Q' : 0 < Q := lt_of_lt_of_le (by positivity) Q0
  have P' : 0 < P := lt_of_lt_of_le (by positivity) P0
  have F' : 0 < bPhi A (val B) x := lt_of_lt_of_le (by positivity) F0
  have ident : srT A (val B) (1 - x) * (val B * bPhi A (val B) x / ((1 - x) * A)) = betainc A (val B) x := by
    rw [srT_dn, sub_sub_cancel, bPhi]
    have := (dn_pos A0 bp x0 x1).ne'
    field_simp
  have r := hp.err
  have hp := hp.self
  obtain ⟨V, hV⟩ : ∃ V, V = val F.1.1 + val F.1.2 := ⟨_, rfl⟩
  rw [← hV] at r hp
  have m := mul_le_mul_of_nonneg_right e1 P'.le
  have r' := abs_le.1 r
  have v0 : P / 2 ≤ V := by linarith only [r'.1, m, P']
  have v1 : V ≤ 2 * P := by linarith only [r'.2, m, P']
  have V0 : 0 < V := by linarith only [v0, P']
  have a0 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 41 * (1 / 2 ^ 780) := by norm_num
  have a1 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 43 := by norm_num
  have a2 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 780 := by norm_num
  have a3 : (2 : ℝ) ^ 869 * 8 ≤ 2 ^ 890 := by norm_num
  have a4 : (2 : ℝ) ^ 869 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have a5 : (2 : ℝ) ^ 864 * 2 ^ 11 ≤ 2 ^ 890 := by norm_num
  have a6 : (2 : ℝ) ^ 864 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have a7 : (8 : ℝ) ≤ 2 ^ 890 := by norm_num
  have a8 : (2 : ℝ) ^ 11 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have a9 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 41 := by norm_num
  have v2 : 1 / 2 ^ 41 ≤ V := by linarith only [v0, P0]
  have v3 : V ≤ 2 ^ 869 := by linarith only [v1, P1]
  have q3 : 1 / 2 ^ 43 ≤ Q * ((1 - x) * A) := le_trans (by norm_num) (mul_le_mul Q0 W0 (by norm_num) Q'.le)
  obtain ⟨n1, -⟩ := Dw.mulD b hp fB (by norm_num) (rgP (a9.trans v2) (v3.trans a4)) (rgP (a2.trans B0) (B1.trans a7))
    (rgP (a0.trans (mul_le_mul v2 B0 (by positivity) V0.le)) ((mul_le_mul v3 B1 bp.le (by positivity)).trans a3))
  obtain ⟨n2, -⟩ := Dw.mul b hq hw (κ1.trans two40) (by norm_num) (rgP (by linarith only [Q0, a1]) (Q1.trans a6)) (rgP (by linarith only [W0, a1]) (W1.trans a8))
    (rgP (a1.trans q3) ((mul_le_mul Q1 W1 W'.le (by positivity)).trans a5))
  obtain ⟨G, hG⟩ : ∃ G, G = val B * bPhi A (val B) x / ((1 - x) * A) := ⟨_, rfl⟩
  have G0 : 1 / 2 ^ 812 ≤ G := by
    rw [hG, le_div_iff₀ W']
    have := mul_le_mul B0 F0 (by positivity) bp.le
    have t : (1 : ℝ) / 2 ^ 812 * 2 ^ 11 ≤ 1 / 2 ^ 780 * (1 / 2 ^ 20) := by norm_num
    linarith only [this, t, mul_le_mul_of_nonneg_left W1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 812)]
  have G1 : G ≤ 2 ^ 70 := by
    rw [hG, div_le_iff₀ W']
    have := mul_le_mul B1 F1 F'.le (by norm_num)
    linarith only [this, W0]
  have g0 : 0 < G := lt_of_lt_of_le (by positivity) G0
  have e2 : V * val B / (Q * ((1 - x) * A)) = V / P * G := by rw [hG, hP]; field_simp
  have w1 : |V / P * G - G| ≤ e * G := by
    rw [show V / P * G - G = (V - P) / P * G by field_simp, abs_mul, abs_of_pos g0, abs_div, abs_of_pos P']
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ P').2 r) g0.le
  have w2 := abs_le.1 w1
  have m2 := mul_le_mul_of_nonneg_right e1 g0.le
  have a10 : (1 : ℝ) / 2 ^ 890 * 2 ≤ 1 / 2 ^ 812 := by norm_num
  have a11 : (2 : ℝ) ^ 70 * 2 ≤ 2 ^ 890 := by norm_num
  obtain ⟨d, n⟩ := Dw.div b n1 n2 (by norm_num) (by linarith only [κ1, two18, (by norm_num : (2 : ℝ) ^ 18 ≤ 2 ^ 40)]) (by norm_num) (by positivity)
    (rgP (a0.trans (mul_le_mul v2 B0 (by positivity) V0.le)) ((mul_le_mul v3 B1 bp.le (by positivity)).trans a3))
    (rgP (a1.trans q3) ((mul_le_mul Q1 W1 W'.le (by positivity)).trans a5))
    (by rw [e2]; exact rgP (by linarith only [w2.1, m2, G0, a10, g0]) (by linarith only [w2.2, m2, G1, a11, g0]))
  refine ⟨?_, n, ident⟩
  rw [← hG]
  rw [e2] at d
  have p0 : 0 < V / P * G := by positivity
  refine (Da.to (dw82 d (by linarith only [κ1, (by norm_num : (2 : ℝ) ^ 10 + 2 ^ 15 + 9 ≤ 2 ^ 18)]) p0) w1).mono ?_
  linarith only [w2.2, m2, g0]

end Mathri.Special.BetaincReg.F64
