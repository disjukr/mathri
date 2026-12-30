/-
`I_x(a, B)` for a small `a`: eight terms and `I_x(a + 8, B)` (`inc_sum8`), in pairs (`s8L_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.Down
import Mathri.Special.BetaincReg.F64.DWAny
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {a B x : ℝ}

/-- `I_x(a, B) = I_x(a+1, B) + x^a·y^B/(a·Beta(a, B))`. -/
theorem inc_succ_left (ha : 0 < a) (hB : 0 < B) (h0 : 0 < x) (h1 : x < 1) : betainc a B x = betainc (a + 1) B x + dn a B x / a := by
  have h := inc_succ (x := 1 - x) hB ha (by linarith only [h1]) (by linarith only [h0])
  have s1 := betainc_add_betainc (a := a) (b := B) ha hB h0.le h1.le
  have s2 := betainc_add_betainc (a := a + 1) (b := B) (by linarith only [ha]) hB h0.le h1.le
  have e : dn B a (1 - x) = dn a B x := by
    rw [dn, dn, ProbabilityTheory.beta, ProbabilityTheory.beta, sub_sub_cancel, add_comm B a, mul_comm (x ^ a), mul_comm (Real.Gamma a)]
  rw [e] at h
  linarith only [h, s1, s2]

theorem dn_succ_left (ha : 0 < a) (hB : 0 < B) (h0 : 0 < x) : dn (a + 1) B x / (a + 1) = dn a B x / a * (x * (a + B) / (a + 1)) := by
  have AB : 0 < a + B := by linarith only [ha, hB]
  have a1 : 0 < a + 1 := by linarith only [ha]
  rw [dn, dn, ProbabilityTheory.beta, ProbabilityTheory.beta, show a + 1 + B = a + B + 1 by ring, Real.Gamma_add_one ha.ne', Real.Gamma_add_one AB.ne',
    Real.rpow_add_one h0.ne']
  have g1 := (Real.Gamma_pos_of_pos ha).ne'
  have g2 := (Real.Gamma_pos_of_pos hB).ne'
  have g3 := (Real.Gamma_pos_of_pos AB).ne'
  field_simp

/-- The sums by Horner's scheme, `(p, q)`, from `j = 7` down. -/
noncomputable def s8R (a B x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | i + 1 => ((a + B + (6 - i)) * x * (s8R a B x i).1 + (a + (7 - i)) * (s8R a B x i).2, (s8R a B x i).2 * (a + (7 - i)))

theorem s8R_pos (ha : 0 < a) (hB : 0 < B) (h0 : 0 < x) : ∀ i : ℕ, i ≤ 7 → 1 ≤ (s8R a B x i).1 ∧ 1 ≤ (s8R a B x i).2
  | 0, _ => ⟨le_rfl, le_rfl⟩
  | i + 1, hi => by
    obtain ⟨p, q⟩ := s8R_pos ha hB h0 i (by omega)
    have i1 : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
    have t := one_le_mul_of_one_le_of_one_le q (by linarith only [ha, i1] : 1 ≤ a + (7 - i))
    have u : 0 < (a + B + (6 - i)) * x * (s8R a B x i).1 := mul_pos (mul_pos (by linarith only [ha, hB, i1]) h0) (by linarith only [p])
    exact ⟨by rw [s8R]; linarith only [t, u], by rw [s8R]; exact t⟩

theorem s8R_sum (ha : 0 < a) (hB : 0 < B) (h0 : 0 < x) (h1 : x < 1) : ∀ i : ℕ, i ≤ 7 →
    betainc (a + (7 - i)) B x = betainc (a + 8) B x + dn (a + (7 - i)) B x / (a + (7 - i)) * ((s8R a B x i).1 / (s8R a B x i).2)
  | 0, _ => by
    rw [Nat.cast_zero, sub_zero, s8R, div_one, mul_one, inc_succ_left (by linarith only [ha] : 0 < a + 7) hB h0 h1, show a + 7 + 1 = a + 8 by ring]
  | i + 1, hi => by
    have h := s8R_sum ha hB h0 h1 i (by omega)
    obtain ⟨p, q⟩ := s8R_pos ha hB h0 i (by omega)
    have i1 : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
    have c : 0 < a + (6 - i) := by linarith only [ha, i1]
    have e : a + (7 - i) = a + (6 - i) + 1 := by ring
    have e' : a + (7 - ((i + 1 : ℕ) : ℝ)) = a + (6 - i) := by push_cast; ring
    rw [e'] 
    rw [e, dn_succ_left c hB h0] at h
    rw [inc_succ_left c hB h0 h1, h, s8R, e]
    dsimp only
    have q' : (s8R a B x i).2 ≠ 0 := by linarith only [q]
    have c' : a + (6 - i) + 1 ≠ 0 := by linarith only [c]
    rw [show a + B + (6 - i) = a + (6 - i) + B by ring]
    field_simp
    ring

/-- **Eight terms.** `D` is the front factor of `I_x(a + 8, B)` with `x^a`. -/
theorem inc_sum8 (ha : 0 < a) (hB : 0 < B) (h0 : 0 < x) (h1 : x < 1) :
    betainc a B x = betainc (a + 8) B x + x ^ a * (1 - x) ^ B * Real.Gamma (a + 8 + B) / (Real.Gamma (a + 8) * Real.Gamma (1 + B)) *
      ((s8R a B x 7).1 / ((a + B + 7) * (a + B + 6) * (a + B + 5) * (a + B + 4) * (a + B + 3) * (a + B + 2) * (a + B + 1)) * (B / (a + B))) := by
  have h := s8R_sum ha hB h0 h1 7 le_rfl
  have e0 : a + (7 - ((7 : ℕ) : ℝ)) = a := by push_cast; ring
  rw [e0] at h
  rw [h]
  congr 1
  have q : (s8R a B x 7).2 = (a + 7) * (a + 6) * (a + 5) * (a + 4) * (a + 3) * (a + 2) * (a + 1) := by
    simp only [s8R]; push_cast; ring
  have AB : 0 < a + B := by linarith only [ha, hB]
  have g1 := (Real.Gamma_pos_of_pos ha).ne'
  have g2 := (Real.Gamma_pos_of_pos hB).ne'
  have g3 := (Real.Gamma_pos_of_pos AB).ne'
  have G : ∀ c : ℝ, 0 < c → Real.Gamma (c + 8) = (c + 7) * (c + 6) * (c + 5) * (c + 4) * (c + 3) * (c + 2) * (c + 1) * c * Real.Gamma c := by
    intro c hc
    have s : ∀ k : ℝ, 0 ≤ k → Real.Gamma (c + (k + 1)) = (c + k) * Real.Gamma (c + k) := fun k hk => by
      rw [← add_assoc]; exact Real.Gamma_add_one (by linarith only [hc, hk])
    rw [show (8 : ℝ) = 7 + 1 by norm_num, s 7 (by norm_num), show (7 : ℝ) = 6 + 1 by norm_num, s 6 (by norm_num), show (6 : ℝ) = 5 + 1 by norm_num, s 5 (by norm_num),
      show (5 : ℝ) = 4 + 1 by norm_num, s 4 (by norm_num), show (4 : ℝ) = 3 + 1 by norm_num, s 3 (by norm_num), show (3 : ℝ) = 2 + 1 by norm_num, s 2 (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, s 1 (by norm_num), Real.Gamma_add_one hc.ne']
    ring
  rw [q, show a + 8 + B = a + B + 8 by ring, G a ha, G (a + B) AB, dn, ProbabilityTheory.beta, add_comm 1 B, Real.Gamma_add_one hB.ne']
  generalize (s8R a B x 7).1 = P
  generalize x ^ a = X
  generalize (1 - x) ^ B = Y
  field_simp

/-! ## In pairs -/

/-- `s + k`. -/
def shP (s : Pair) (K : Binary64) : Pair := ((t2s s.1 K).1, (t2s s.1 K).2 + s.2)

/-- One step, `K` the double `j`, `K1` the double `j - 1`. -/
def s8S (b : Bool) (sab : Pair) (a : Binary64) (x : Pair) (K K1 : Binary64) (z : Pair × Pair) : Pair × Pair :=
  let t := t2s a K
  (pAd2 (pMul b (pMul b (shP sab K1) x) z.1) (pMul b t z.2), pMul b z.2 t)

/-- The steps from `j = 7` down. -/
def s8L (b : Bool) (sab : Pair) (a : Binary64) (x : Pair) (z : Pair × Pair) : ℕ → Pair × Pair
  | 0 => z
  | i + 1 => s8S b sab a x (dK (7 - i)) (dK (6 - i)) (s8L b sab a x z i)

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

theorem shP_spec {s : Pair} {K : Binary64} {S k : ℝ} (hs : Dw 0 s S) (ns : Nm s) (S0 : 1 / 2 ^ 800 ≤ S) (S1 : S ≤ 2 ^ 10) (fK : Fin64 K) (vK : val K = k)
    (k0 : 0 ≤ k) (k1 : k ≤ 60) : Dw 8 (shP s K) (S + k) := by
  have S' : 0 < S := lt_of_lt_of_le (by positivity) S0
  have o : (2 : ℝ) ^ 20 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have o2 : (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 * (1 / 2 ^ 800) := by norm_num
  have ea : val s.1 + val s.2 = S := by
    have := hs.err; rw [zero_div, zero_mul] at this
    linarith only [abs_nonpos_iff.1 this]
  have n1 : |val s.2| ≤ |val s.1| / 2 ^ 53 := ns
  have n1' := abs_le.1 n1
  have h0 : 0 < val s.1 := by
    by_contra c
    rw [abs_of_nonpos (not_lt.1 c)] at n1'
    linarith only [n1'.2, c, ea, S', not_lt.1 c]
  rw [abs_of_pos h0] at n1 n1'
  have h1 : val s.1 ≤ (1 + 1 / 2 ^ 50) * S := by linarith only [n1'.1, ea, h0]
  have h2 : S ≤ (1 + 1 / 2 ^ 50) * val s.1 := by linarith only [n1'.2, ea, h0]
  obtain ⟨⟨f1, f2, -, e1⟩, n2⟩ := Dw.two (a := s.1) (b := K) hs.fh fK (by rw [abs_of_pos h0]; linarith only [h1, S1, o]) (by
    rw [vK, abs_of_nonneg k0]; linarith only [k1, o])
  rw [zero_div, zero_mul] at e1
  have e1 := abs_nonpos_iff.1 e1
  rw [vK] at e1
  have n2 : |val (t2s s.1 K).2| ≤ |val (t2s s.1 K).1| / 2 ^ 53 := n2
  have n2' := abs_le.1 n2
  have g0 : 0 < val (t2s s.1 K).1 := by
    by_contra c
    rw [abs_of_nonpos (not_lt.1 c)] at n2'
    linarith only [n2'.2, e1, h0, k0, not_lt.1 c]
  rw [abs_of_pos g0] at n2 n2'
  have g1 : val (t2s s.1 K).1 ≤ 2 * (S + k) := by linarith only [n2'.1, e1, h1, k0, g0, S']
  have g2 : S + k ≤ 101 / 100 * val (t2s s.1 K).1 := by linarith only [n2'.2, e1, h2, h1, k0, g0, S']
  have s2 := T n2 n1
  obtain ⟨f3, -, e2⟩ := op_add f2 hs.fl (s2.trans (by linarith only [g1, h1, S1, k1, o2, S']))
  have e2' : |val ((t2s s.1 K).2 + s.2) - (val (t2s s.1 K).2 + val s.2)| ≤ 5 / 2 ^ 106 * (S + k) := by linarith only [e2, s2, tn, S0, g1, h1, k0, S']
  have l3 : |val ((t2s s.1 K).2 + s.2)| ≤ 4 / 2 ^ 53 * (S + k) := by
    have := T e2' s2
    rw [sub_add_cancel] at this
    linarith only [this, g1, h1, k0, S']
  refine ⟨f1, f3, ?_, ?_⟩
  · change |val ((t2s s.1 K).2 + s.2)| ≤ |val (t2s s.1 K).1| / 2 ^ 50
    rw [abs_of_pos g0]
    linarith only [l3, g2, g0]
  · change |val (t2s s.1 K).1 + val ((t2s s.1 K).2 + s.2) - _| ≤ _
    rw [show val (t2s s.1 K).1 + val ((t2s s.1 K).2 + s.2) - (S + k) = val ((t2s s.1 K).2 + s.2) - (val (t2s s.1 K).2 + val s.2) by linarith only [e1, ea],
      abs_of_pos (by linarith only [S', k0] : 0 < S + k)]
    linarith only [e2', S', k0]

private theorem rgP {z : ℝ} (h0 : 1 / 2 ^ 890 ≤ z) (h1 : z ≤ 2 ^ 890) : Rg z := by
  have : 0 < z := lt_of_lt_of_le (by positivity) h0
  exact ⟨by rwa [abs_of_pos this], by rwa [abs_of_pos this]⟩

private theorem relA {U V X Y e f : ℝ} (e0 : 0 ≤ e) (h1 : |U - X| ≤ e * |X|) (h2 : |V - Y| ≤ f * |Y|) : |U * V - X * Y| ≤ (e + f + e * f) * |X * Y| := by
  rw [show U * V - X * Y = (U - X) * (V - Y) + ((U - X) * Y + X * (V - Y)) by ring, abs_mul]
  have a := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have b := mul_le_mul_of_nonneg_right h1 (abs_nonneg Y)
  have c := mul_le_mul_of_nonneg_left h2 (abs_nonneg X)
  have := T (abs_mul (U - X) (V - Y) ▸ a) (T (abs_mul (U - X) Y ▸ b) (abs_mul X (V - Y) ▸ c))
  linarith only [this]

/-- A product whose factor may be tiny: an error against `1`. -/
theorem mulT (b : Bool) {p q : Pair} {k j X Y M N : ℝ} (hp : Dw k p X) (hq : Dw j q Y) (k0 : 0 ≤ k) (j0 : 0 ≤ j) (hk : k ≤ 2 ^ 20) (hj : j ≤ 2 ^ 20)
    (X1 : |X| ≤ M) (Y1 : |Y| ≤ N) (hM : M ≤ 2 ^ 100) (hN : N ≤ 2 ^ 100) :
    Da ((k + j + 3) / 2 ^ 100 * |X * Y| + 1 / 2 ^ 760) (pMul b p q) (X * Y) := by
  have rg : ∀ {Z V k N : ℝ}, |Z| ≤ N → k ≤ 2 ^ 20 → |V - Z| ≤ k / 2 ^ 100 * |Z| → |V| ≤ 2 * N := by
    intro Z V k N z1 k1 h
    have m := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ 2 ^ 100)) (abs_nonneg Z)
    have := T h (le_refl |Z|)
    rw [sub_add_cancel] at this
    linarith only [this, m, z1, abs_nonneg Z]
  have u := rg X1 hk hp.err
  have v := rg Y1 hj hq.err
  have r := relA (by positivity) hp.err hq.err
  have hp := hp.self
  have hq := hq.self
  generalize val p.1 + val p.2 = U at *
  generalize val q.1 + val q.2 = V at *
  have M0 := (abs_nonneg _).trans X1
  have N0 := (abs_nonneg _).trans Y1
  have uv : |U * V| ≤ 2 * M * (2 * N) := by rw [abs_mul]; exact mul_le_mul u v (abs_nonneg _) (by linarith only [M0])
  have b1 : (2 : ℝ) * 2 ^ 100 * (2 * 2 ^ 100) ≤ 2 ^ 890 := by norm_num
  have uv2 : 2 * M * (2 * N) ≤ 2 * 2 ^ 100 * (2 * 2 ^ 100) := mul_le_mul (by linarith only [hM]) (by linarith only [hN]) (by linarith only [N0]) (by positivity)
  have b3 : (2 : ℝ) ^ 101 = 2 * 2 ^ 100 := by norm_num
  have w := pMul_wide b hp hq (M := 2 ^ 101) (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by rw [b3]; linarith only [u, hM])
    (by rw [b3]; linarith only [v, hN]) ((uv.trans uv2).trans b1)
  refine (Da.to w r).mono ?_
  have kj : k * j ≤ 2 ^ 20 * 2 ^ 20 := mul_le_mul hk hj j0 (by positivity)
  have K1 : k / 2 ^ 100 + j / 2 ^ 100 + k / 2 ^ 100 * (j / 2 ^ 100) ≤ (k + j + 1 / 2) / 2 ^ 100 := by
    rw [show k / 2 ^ 100 * (j / 2 ^ 100) = k * j / 2 ^ 100 / 2 ^ 100 by field_simp]
    linarith only [kj]
  have XY := abs_nonneg (X * Y)
  have t := T r (le_refl |X * Y|)
  rw [sub_add_cancel] at t
  have m1 := mul_le_mul_of_nonneg_right K1 XY
  have m2 := mul_le_mul_of_nonneg_right (by linarith only [K1, hk, hj] : k / 2 ^ 100 + j / 2 ^ 100 + k / 2 ^ 100 * (j / 2 ^ 100) ≤ 1 / 8) XY
  have n : (2 : ℝ) ^ 101 / 2 ^ 870 ≤ 1 / 2 ^ 760 := by norm_num
  linarith only [t, m1, m2, n, XY]

/-- **A step.** -/
theorem s8S_spec (b : Bool) {sab x : Pair} {a K K1 : Binary64} {z : Pair × Pair} {t u X P Q κ : ℝ} (ht : Dw 0 (t2s a K) t) (hu : Dw 8 (shP sab K1) u)
    (hx : Dw (2 ^ 10) x X) (hp : Dw κ z.1 P) (hq : Dw κ z.2 Q) (t0 : 1 ≤ t) (t1 : t ≤ 15) (u0 : 0 < u) (u1 : u ≤ 22) (X0 : 0 ≤ X) (X1 : X ≤ 1)
    (κ0 : 0 ≤ κ) (κ1 : κ ≤ 2 ^ 19) (P0 : 1 ≤ P) (P1 : P ≤ 2 ^ 60) (Q0 : 1 ≤ Q) (Q1 : Q ≤ 2 ^ 60) :
    Dw (κ + 2 ^ 12) (s8S b sab a x K K1 z).1 (u * X * P + t * Q) ∧ Dw (κ + 2 ^ 12) (s8S b sab a x K K1 z).2 (Q * t) := by
  have b2 : (2 : ℝ) ^ 70 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b3 : (2 : ℝ) ^ 70 ≤ 2 ^ 898 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b4 : (2 : ℝ) ^ 898 * 2 = 2 ^ 899 := by norm_num
  have b1 : (1 : ℝ) / 2 ^ 890 ≤ 1 := by norm_num
  have k40 : κ ≤ 2 ^ 40 := κ1.trans (by norm_num)
  have tQ := one_le_mul_of_one_le_of_one_le t0 Q0
  have tQ1 : t * Q ≤ 15 * 2 ^ 60 := mul_le_mul t1 Q1 (by linarith only [Q0]) (by norm_num)
  have rt : Rg t := rgP (b1.trans t0) (t1.trans (le_trans (by norm_num) b2))
  have rQ : Rg Q := rgP (b1.trans Q0) (Q1.trans (le_trans (by norm_num) b2))
  obtain ⟨m3, -⟩ := Dw.mul b ht hq (by norm_num) k40 rt rQ (rgP (b1.trans tQ) (tQ1.trans (le_trans (by norm_num) b2)))
  obtain ⟨m4, -⟩ := Dw.mul b hq ht k40 (by norm_num) rQ rt (by rw [mul_comm]; exact rgP (b1.trans tQ) (tQ1.trans (le_trans (by norm_num) b2)))
  refine ⟨?_, m4.mono (by linarith only [(by norm_num : (2 : ℝ) ≤ 2 ^ 12)])⟩
  have uX : 0 ≤ u * X := mul_nonneg u0.le X0
  have uX1 : u * X ≤ 22 * 1 := mul_le_mul u1 X1 X0 (by norm_num)
  have m1 := mulT b hu hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (M := 2 ^ 5) (N := 2) (by rw [abs_of_pos u0]; linarith only [u1])
    (by rw [abs_of_nonneg X0]; linarith only [X1]) (by norm_num) (by norm_num)
  rw [abs_of_nonneg uX] at m1
  have r := m1.err
  have m1 := m1.self
  generalize val (pMul b (shP sab K1) x).1 + val (pMul b (shP sab K1) x).2 = U at *
  have U1 : |U| ≤ 2 ^ 5 := by
    have := T r (abs_of_nonneg uX).le
    rw [sub_add_cancel] at this
    linarith only [this, uX1, (by norm_num : (1 : ℝ) / 2 ^ 760 ≤ 1 / 2 ^ 20)]
  have p0 : 0 < P := by linarith only [P0]
  have m2 := mulT b m1 hp le_rfl κ0 (by norm_num) (κ1.trans (by norm_num)) (M := 2 ^ 5) (N := 2 ^ 60) U1 (by rw [abs_of_pos p0]; exact P1) (by norm_num) (by norm_num)
  have e1 : |U * P - u * X * P| ≤ ((8 + 2 ^ 10 + 3) / 2 ^ 100 * (u * X) + 1 / 2 ^ 760) * P := by
    rw [← sub_mul, abs_mul, abs_of_pos p0]; exact mul_le_mul_of_nonneg_right r p0.le
  have uXP := mul_nonneg uX p0.le
  have uXP1 : u * X * P ≤ 22 * 1 * 2 ^ 60 := mul_le_mul uX1 P1 p0.le (by norm_num)
  have tp : 1 / 2 ^ 760 * P ≤ 1 / 2 ^ 700 := (mul_le_mul_of_nonneg_left P1 (by positivity)).trans (by norm_num)
  have UP := T e1 (abs_of_nonneg uXP).le
  rw [sub_add_cancel] at UP
  have m5 : Da ((κ + 2 ^ 10 + 20) / 2 ^ 100 * (u * X * P) + 1 / 2 ^ 690) (pMul b (pMul b (shP sab K1) x) z.1) (u * X * P) := by
    refine (Da.to m2 e1).mono ?_
    have c0 : (0 + κ + 3) / 2 ^ 100 ≤ 1 / 2 ^ 80 := by
      rw [div_le_iff₀ (by positivity), show (1 : ℝ) / 2 ^ 80 * 2 ^ 100 = 2 ^ 20 by norm_num]; linarith only [κ1, (by norm_num : (2 : ℝ) ^ 19 + 3 ≤ 2 ^ 20)]
    have c1 : 0 ≤ (0 + κ + 3) / 2 ^ 100 := by positivity
    have c2 := mul_le_mul_of_nonneg_left UP c1
    have c3 := mul_le_mul_of_nonneg_right c0 (by positivity : 0 ≤ (8 + 2 ^ 10 + 3) / 2 ^ 100 * (u * X * P) + 1 / 2 ^ 700)
    have c4 := mul_le_mul_of_nonneg_left tp c1
    have n1 : (1 : ℝ) / 2 ^ 700 * 3 + 1 / 2 ^ 760 ≤ 1 / 2 ^ 690 := by norm_num
    have n2 : (0 : ℝ) < 1 / 2 ^ 700 := by positivity
    linarith only [c2, c3, c4, tp, n1, n2, uXP]
  have n0 : (1 : ℝ) / 2 ^ 690 ≤ 1 / 2 ^ 120 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have c5 : (κ + 2 ^ 10 + 20) / 2 ^ 100 ≤ 1 / 2 ^ 80 := by
    rw [div_le_iff₀ (by positivity), show (1 : ℝ) / 2 ^ 80 * 2 ^ 100 = 2 ^ 20 by norm_num]; linarith only [κ1, (by norm_num : (2 : ℝ) ^ 19 + 2 ^ 10 + 20 ≤ 2 ^ 20)]
  have c6 := mul_le_mul_of_nonneg_right c5 uXP
  have c7 : (0 + κ + 2) / 2 ^ 100 ≤ 1 / 2 ^ 80 := le_trans (div_le_div_of_nonneg_right (by linarith only [(by norm_num : (2 : ℝ) ≤ 2 ^ 10)]) (by positivity)) c5
  have c8 := mul_le_mul_of_nonneg_right c7 (by linarith only [tQ] : 0 ≤ t * Q)
  have tq : |t * Q| = t * Q := abs_of_pos (by linarith only [tQ])
  have m3' : Da ((0 + κ + 2) / 2 ^ 100 * (t * Q)) (pMul b (t2s a K) z.2) (t * Q) := Da.mono m3 (by rw [tq])
  obtain ⟨m6, -⟩ := Da.add m5 m3' (by rw [abs_of_nonneg uXP]; linarith only [c6, uXP1, b3, b4, n0, (by norm_num : (22 : ℝ) * 2 ^ 60 * 2 + 1 ≤ 2 ^ 70)])
    (by rw [tq]; linarith only [c8, tQ1, b3, b4, (by norm_num : (22 : ℝ) * 2 ^ 60 * 2 + 1 ≤ 2 ^ 70)])
  refine Da.mono m6 ?_
  rw [abs_of_nonneg uXP, tq, abs_of_pos (by linarith only [uXP, tQ] : 0 < u * X * P + t * Q)]
  have d1 : (κ + 2 ^ 12) / 2 ^ 100 = (κ + 2 ^ 10 + 20) / 2 ^ 100 + 3052 / 2 ^ 100 := by ring
  have d2 : (0 + κ + 2) / 2 ^ 100 = (κ + 2 ^ 10 + 20) / 2 ^ 100 - 1042 / 2 ^ 100 := by ring
  rw [d1]
  rw [d2] at c8 ⊢
  linarith only [c6, c8, n0, uXP, tQ]

/-- **The steps.** -/
theorem s8L_spec (b : Bool) {sab xp : Pair} {a Bd : Binary64} {X : ℝ} {z : Pair × Pair} (fa : Fin64 a) (a0 : 0 < val a) (a8 : val a ≤ 8) (B0 : 0 < val Bd)
    (B8 : val Bd ≤ 8)
    (hs : Dw 0 sab (val a + val Bd)) (ns : Nm sab) (s0 : 1 / 2 ^ 800 ≤ val a + val Bd) (hx : Dw (2 ^ 10) xp X) (X0 : 0 < X) (X1 : X < 1) (h1 : Dw 0 z.1 1)
      (h2 : Dw 0 z.2 1) :
    ∀ i : ℕ, i ≤ 7 → Dw (i * 2 ^ 12) (s8L b sab a xp z i).1 (s8R (val a) (val Bd) X i).1 ∧ Dw (i * 2 ^ 12) (s8L b sab a xp z i).2 (s8R (val a) (val Bd) X i).2 ∧
      (s8R (val a) (val Bd) X i).1 ≤ 2 ^ (6 * i) ∧ (s8R (val a) (val Bd) X i).2 ≤ 2 ^ (6 * i) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by rw [s8L, s8R, Nat.cast_zero, zero_mul]; exact h1, by rw [s8L, s8R, Nat.cast_zero, zero_mul]; exact h2, by rw [s8R]; norm_num, by rw [s8R]; norm_num⟩
  | succ i ih =>
    intro hi
    obtain ⟨p, q, p1, q1⟩ := ih (by omega)
    obtain ⟨p0, q0⟩ := s8R_pos (x := X) a0 B0 X0 i (by omega)
    have i0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have i1 : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
    obtain ⟨fK, vK⟩ := dK_ok (k := 7 - i) (by omega)
    obtain ⟨fL, vL⟩ := dK_ok (k := 6 - i) (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at vK vL
    have o : (2 : ℝ) ^ 20 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have t := (Dw.two (a := a) (b := dK (7 - i)) fa fK (by rw [abs_of_pos a0]; linarith only [a8, o]) (by
      rw [vK, abs_of_pos (by linarith only [i1])]; linarith only [i0, o])).1
    have u := shP_spec hs ns s0 (by linarith only [a8, B8]) fL vL (by linarith only [i1]) (by linarith only [i0])
    rw [vK] at t
    have l : (2 : ℝ) ^ (6 * i) ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨r1, r2⟩ := s8S_spec b t u hx p q (by linarith only [a0, i1]) (by linarith only [a8, i0]) (by linarith only [a0, B0, i1]) (by
      linarith only [a8, B8, i0]) X0.le X1.le
      (by positivity) (by linarith only [i1, (by norm_num : (6 : ℝ) * 2 ^ 12 ≤ 2 ^ 19)]) p0 (p1.trans l) q0 (q1.trans l)
    refine ⟨r1.mono (by push_cast; linarith only), r2.mono (by push_cast; linarith only), ?_, ?_⟩
    · rw [s8R, show 6 * (i + 1) = 6 * i + 6 by ring, pow_add]
      dsimp only
      have uX : (val a + val Bd + (6 - i)) * X ≤ 22 * 1 := mul_le_mul (by linarith only [a8, B8, i0]) X1.le X0.le (by norm_num)
      have c1 := mul_le_mul uX p1 (by linarith only [p0]) (by norm_num)
      have c2 := mul_le_mul (by linarith only [a8, i0] : val a + (7 - i) ≤ 15) q1 (by linarith only [q0]) (by norm_num)
      linarith only [c1, c2, (by positivity : (0 : ℝ) < 2 ^ (6 * i))]
    · rw [s8R, show 6 * (i + 1) = 6 * i + 6 by ring, pow_add]
      dsimp only
      have c2 := mul_le_mul q1 (by linarith only [a8, i0] : val a + (7 - i) ≤ 15) (by linarith only [a0, i1]) (by positivity)
      linarith only [c2, (by positivity : (0 : ℝ) < 2 ^ (6 * i))]

/-- `Π (s + k)`, `k = 7 … 7 - i`. -/
def s8P (b : Bool) (sab : Pair) : ℕ → Pair
  | 0 => shP sab (dK 7)
  | i + 1 => pMul b (s8P b sab i) (shP sab (dK (6 - i)))

noncomputable def s8Q (c : ℝ) : ℕ → ℝ
  | 0 => c + 7
  | i + 1 => s8Q c i * (c + (6 - i))

theorem s8P_spec (b : Bool) {s : Pair} {S : ℝ} (hs : Dw 0 s S) (ns : Nm s) (S0 : 1 / 2 ^ 800 ≤ S) (S1 : S ≤ 16) :
    ∀ i : ℕ, i ≤ 6 → Dw (8 + i * 10) (s8P b s i) (s8Q S i) ∧ 1 ≤ s8Q S i ∧ s8Q S i ≤ 2 ^ (5 * (i + 1)) := by
  have S' : 0 < S := lt_of_lt_of_le (by positivity) S0
  have S2 : S ≤ 2 ^ 10 := by linarith only [S1]
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨f, v⟩ := dK_ok (k := 7) (by norm_num)
    refine ⟨by rw [Nat.cast_zero, zero_mul, add_zero]; exact shP_spec hs ns S0 S2 f v (by norm_num) (by norm_num), by
      rw [s8Q]; linarith only [S'], by rw [s8Q]; norm_num; linarith only [S1]⟩
  | succ i ih =>
    intro hi
    obtain ⟨h, q0, q1⟩ := ih (by omega)
    have i0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have i1 : (i : ℝ) ≤ 5 := by exact_mod_cast (by omega : i ≤ 5)
    obtain ⟨f, v⟩ := dK_ok (k := 6 - i) (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at v
    have u := shP_spec hs ns S0 S2 f v (by linarith only [i1]) (by linarith only [i0])
    have b1 : (1 : ℝ) / 2 ^ 890 ≤ 1 := by norm_num
    have b2 : (2 : ℝ) ^ (5 * (i + 1)) ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
    have b3 : (2 : ℝ) ^ 70 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have t0 : 1 ≤ S + (6 - i) := by linarith only [S', i1]
    have t1 : S + (6 - i) ≤ 2 ^ 5 := by linarith only [S1, i0]
    have p0 := one_le_mul_of_one_le_of_one_le q0 t0
    have p1 := mul_le_mul q1 t1 (by linarith only [t0]) (by positivity)
    obtain ⟨m, -⟩ := Dw.mul b h u (by linarith only [i1, (by norm_num : (8 : ℝ) + 5 * 10 ≤ 2 ^ 40)]) (by norm_num) (rgP (b1.trans q0) (by linarith only [q1, b2, b3]))
      (rgP (b1.trans t0) (by linarith only [t1, b3])) (rgP (b1.trans p0) (by linarith only [p1, b2, b3]))
    exact ⟨m.mono (by push_cast; linarith only), p0, by rw [show 5 * (i + 1 + 1) = 5 * (i + 1) + 5 by ring, pow_add]; exact p1⟩

/-- The eight terms over the front factor. -/
def s8F (b : Bool) (sab : Pair) (a B : Binary64) (x : Pair) : Pair :=
  pMul b (pDivN b (s8L b sab a x ((dK 1, d64 0), (dK 1, d64 0)) 7).1 (s8P b sab 6)) (pDivN b (B, d64 0) sab)

/-- What it is. -/
noncomputable def s8V (a B x : ℝ) : ℝ :=
  (s8R a B x 7).1 / ((a + B + 7) * (a + B + 6) * (a + B + 5) * (a + B + 4) * (a + B + 3) * (a + B + 2) * (a + B + 1)) * (B / (a + B))

theorem s8F_spec (b : Bool) {xp : Pair} {a B : Binary64} {X : ℝ} (fa : Fin64 a) (a0 : 0 < val a) (a8 : val a ≤ 8) (fB : Fin64 B) (B0 : 1 / 2 ^ 780 ≤ val B)
    (B8 : val B ≤ 8)
    (hx : Dw (2 ^ 10) xp X) (X0 : 0 < X) (X1 : X < 1) :
    Dw (2 ^ 16) (s8F b (t2s a B) a B xp) (s8V (val a) (val B) X) ∧ val B / 2 ^ 40 ≤ s8V (val a) (val B) X ∧ s8V (val a) (val B) X ≤ 2 ^ 42 := by
  have bp : 0 < val B := lt_of_lt_of_le (by positivity) B0
  have o : (2 : ℝ) ^ 20 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hs, ns⟩ := Dw.two (a := a) (b := B) fa fB (by rw [abs_of_pos a0]; linarith only [a8, o]) (by rw [abs_of_pos bp]; linarith only [B8, o])
  have s0 : 1 / 2 ^ 800 ≤ val a + val B := by linarith only [a0, B0, (by norm_num : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 780)]
  have s1 : val a + val B ≤ 16 := by linarith only [a8, B8]
  obtain ⟨z1, z2⟩ := d64_zero
  obtain ⟨f1, v1⟩ := dK_ok (k := 1) (by norm_num)
  have o1 : Dw 0 (dK 1, d64 0) 1 := by have := (Dw.single f1 z1 z2).1; rwa [v1, Nat.cast_one] at this
  obtain ⟨p, -, p1, -⟩ := s8L_spec b (z := ((dK 1, d64 0), (dK 1, d64 0))) fa a0 a8 bp B8 hs ns s0 hx X0 X1 o1 o1 7 le_rfl
  have p0 := (s8R_pos (x := X) a0 bp X0 7 le_rfl).1
  obtain ⟨q, q0, q1⟩ := s8P_spec b hs ns s0 s1 6 le_rfl
  have hB := (Dw.single fB z1 z2).1
  have eQ : s8Q (val a + val B) 6 = (val a + val B + 7) * (val a + val B + 6) * (val a + val B + 5) * (val a + val B + 4) * (val a + val B + 3) * (val a + val B + 2) *
      (val a + val B + 1) := by simp only [s8Q]; push_cast; ring
  rw [s8V, ← eQ]
  generalize s8Q (val a + val B) 6 = Q at *
  generalize (s8R (val a) (val B) X 7).1 = P at *
  have Q' : 0 < Q := by linarith only [q0]
  have P' : 0 < P := by linarith only [p0]
  have S' : 0 < val a + val B := by linarith only [a0, bp]
  have q1 : Q ≤ 2 ^ 35 := q1
  have p1 : P ≤ 2 ^ 42 := p1
  have b1 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 40 := by norm_num
  have b2 : (2 : ℝ) ^ 60 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b3 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 780 * (1 / 2 ^ 40) := by norm_num
  have b4 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 800 := by norm_num
  have r0 : 1 / 2 ^ 35 ≤ P / Q := by rw [div_le_div_iff₀ (by positivity) Q']; linarith only [q1, p0]
  have r1 : P / Q ≤ 2 ^ 42 := by rw [div_le_iff₀ Q']; linarith only [mul_le_mul_of_nonneg_left q0 (by positivity : (0 : ℝ) ≤ 2 ^ 42), p1]
  have t0 : val B / 2 ^ 4 ≤ val B / (val a + val B) := div_le_div_of_nonneg_left bp.le S' (by linarith only [s1])
  have t1 : val B / (val a + val B) ≤ 1 := (div_le_one S').2 (by linarith only [a0])
  have t' : 0 < val B / (val a + val B) := by positivity
  have R' : 0 < P / Q := by positivity
  have u0 : val B / 2 ^ 40 ≤ P / Q * (val B / (val a + val B)) := by
    have := mul_le_mul r0 t0 (by positivity) R'.le
    linarith only [this, bp]
  have u1 : P / Q * (val B / (val a + val B)) ≤ 2 ^ 42 := by
    have := mul_le_mul r1 t1 t'.le (by positivity)
    linarith only [this]
  have rS : Rg (val a + val B) := rgP (b4.trans s0) (by linarith only [s1, b2])
  have rr : Rg (P / Q) := rgP (by linarith only [r0, b1]) (by linarith only [r1, b2])
  have rt : Rg (val B / (val a + val B)) := rgP (by linarith only [t0, B0, b3]) (by linarith only [t1, b2])
  obtain ⟨d1, -⟩ := Dw.div b p q (by norm_num) (by norm_num) (by positivity) (by positivity) (rgP (by linarith only [p0, b1]) (by linarith only [p1, b2]))
    (rgP (by linarith only [q0, b1]) (by linarith only [q1, b2])) rr
  obtain ⟨d2, -⟩ := Dw.div b hB hs (by norm_num) (by norm_num) le_rfl le_rfl (rgP (by linarith only [B0, b3]) (by linarith only [B8, b2])) rS rt
  obtain ⟨m, -⟩ := Dw.mul b d1 d2 (by norm_num) (by norm_num) rr rt (rgP (by linarith only [u0, B0, b3]) (by linarith only [u1, b2]))
  exact ⟨m.mono (by norm_num), u0, u1⟩

end Mathri.Special.BetaincReg.F64
