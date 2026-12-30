/-
The tails `T_k` of the fraction for two parameters of at least 8 (`f2T`, `f2T_eq`): their sizes, the factors `α_(k+1)/(T_k·T_(k+1))` (`f2k_le`), and the
products of the first ones (`f2w4`, `f2w5`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2Q
import Mathri.Special.BetaincReg.F64.Frac2W
import Mathri.Special.BetaincReg.F64.Frac2V
import Mathri.Special.BetaincReg.F64.FracBack
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.BetaincReg

/-- `T_(26-i)`. -/
noncomputable def f2T (a b x : ℝ) : ℕ → ℝ
  | 0 => bt a b x (26 : ℕ)
  | i + 1 => bt a b x (25 - i : ℕ) + al a b x (26 - i : ℕ) / f2T a b x i

variable {a b x w : ℝ}

theorem f2bt_pos (h : F2In a b x w) (n : ℕ) : 0 < bt a b x n := by
  have L0 := h.L0
  have a8 := h.a8
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  exact (mul_pos (div_pos (by linarith) (by linarith)) (by linarith)).trans_le (f2bt_ge h (M := 2 * n + 1) (by linarith))

/-- The sizes. -/
theorem f2T_ge (h : F2In a b x w) : ∀ i ≤ 26, 3 / 4 * bt a b x (26 - i : ℕ) ≤ f2T a b x i ∧ ((27 : ℝ) - i ≤ b → bt a b x (26 - i : ℕ) ≤ f2T a b x i)
  | 0, _ => by have := f2bt_pos h 26; rw [f2T, Nat.sub_zero]; exact ⟨mul_le_of_le_one_left this.le (by norm_num), fun _ => le_rfl⟩
  | i + 1, hi => by
    obtain ⟨t, -⟩ := f2T_ge h i (by omega)
    have B0 := f2bt_pos h (26 - i)
    have B1 := f2bt_pos h (25 - i)
    have t0 : 0 < f2T a b x i := by linarith
    have e : 26 - (i + 1) = 25 - i := by omega
    have e1 : 26 - i - 1 = 25 - i := by omega
    have c : ((26 - i : ℕ) : ℝ) = 26 - i := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [e, f2T]
    rcases le_or_gt ((26 - i : ℕ) : ℝ) b with hb | hb
    · have a0 := div_nonneg (f2r_le h (n := 26 - i) (by omega) (by omega) hb).1 t0.le
      exact ⟨by linarith, fun _ => by linarith⟩
    · obtain ⟨-, a1⟩ := f2r_neg h (n := 26 - i) (by omega) hb
      rw [e1] at a1
      refine ⟨?_, fun h' => absurd hb (not_lt.2 (by rw [c]; push_cast at h'; linarith))⟩
      have : -(1 / 4 * bt a b x (25 - i : ℕ)) ≤ al a b x (26 - i : ℕ) / f2T a b x i := by
        rw [le_div_iff₀ t0]
        have := mul_le_mul_of_nonneg_left t B1.le
        have := mul_pos B1 B0
        linarith
      linarith

theorem f2T_pos (h : F2In a b x w) {i : ℕ} (hi : i ≤ 26) : 0 < f2T a b x i := by
  have := (f2T_ge h i hi).1; have := f2bt_pos h (26 - i); linarith

/-- `T_k·T_(k+1)`. -/
theorem f2T_mul (h : F2In a b x w) {i : ℕ} (hi : i < 26) :
    f2T a b x (i + 1) * f2T a b x i = bt a b x (25 - i : ℕ) * f2T a b x i + al a b x (26 - i : ℕ) := by
  have := (f2T_pos h (i := i) (by omega)).ne'
  rw [f2T]; field_simp

/-- **The factors.** `ρ` bounds the ratio. -/
private theorem kap (h : F2In a b x w) {i : ℕ} (hi : i < 26) {ρ κ : ℝ} (hb : ((26 - i : ℕ) : ℝ) ≤ b) (hκ : ρ * (1 - κ) ≤ κ) (k1 : κ ≤ 1)
    (h1 : al a b x (26 - i : ℕ) ≤ ρ * (bt a b x (25 - i : ℕ) * f2T a b x i)) :
    |al a b x (26 - i : ℕ)| ≤ κ * (f2T a b x (i + 1) * f2T a b x i) := by
  have a0 := (f2r_le h (n := 26 - i) (by omega) (by omega) hb).1
  rw [abs_of_nonneg a0, f2T_mul h hi]
  have p := mul_pos (f2bt_pos h (25 - i)) (f2T_pos h (i := i) (by omega))
  have s1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - κ by linarith)
  have s2 := mul_le_mul_of_nonneg_right hκ p.le
  linarith

theorem f2k_le (h : F2In a b x w) {i : ℕ} (hi : i ≤ 20) :
    |al a b x (26 - i : ℕ)| ≤ (if i ≤ 18 then 9 / 17 else if i = 19 then 35 / 74 else 12 / 23) * (f2T a b x (i + 1) * f2T a b x i) := by
  have b8 := h.b8
  have B0 := f2bt_pos h (26 - i)
  have B1 := f2bt_pos h (25 - i)
  have t0 := f2T_pos h (i := i) (by omega)
  have T := f2T_ge h i (by omega)
  have e1 : 26 - i - 1 = 25 - i := by omega
  have c : ((26 - i : ℕ) : ℝ) = 26 - i := by rw [Nat.cast_sub (by omega)]; norm_num
  rcases le_or_gt ((26 - i : ℕ) : ℝ) b with hb | hb
  · have g := (f2r_le h (n := 26 - i) (by omega) (by omega) hb).2
    rw [e1] at g
    by_cases i18 : i ≤ 18
    · rw [ite_eq_left i18]
      refine kap h (by omega) hb (ρ := 9 / 8) (by norm_num) (by norm_num) ?_
      rcases lt_or_ge b 32 with c32 | c32
      · have g' := f2r_b8 h c32 (n := 26 - i) (by omega) hb
        rw [e1] at g'
        have := mul_le_mul_of_nonneg_left T.1 B1.le
        linarith
      · have T' := T.2 (by have : (0 : ℝ) ≤ i := i.cast_nonneg
                           linarith)
        have := mul_le_mul_of_nonneg_left T' B1.le
        rw [f2R, ite_eq_right (by omega)] at g
        linarith
    · have i19 : (19 : ℝ) ≤ i := by exact_mod_cast (show 19 ≤ i by omega)
      have T' := mul_le_mul_of_nonneg_left (T.2 (by linarith)) B1.le
      rw [ite_eq_right i18]
      by_cases i9 : i = 19
      · subst i9
        rw [ite_eq_left rfl]
        refine kap h (by omega) hb (ρ := 35 / 39) (by norm_num) (by norm_num) (g.trans ?_)
        rw [show f2R (26 - 19) = 35 / 39 by unfold f2R; norm_num]
        exact mul_le_mul_of_nonneg_left T' (by norm_num)
      · have i20 : i = 20 := by omega
        subst i20
        rw [ite_eq_right (by norm_num)]
        refine kap h (by omega) hb (ρ := 12 / 11) (by norm_num) (by norm_num) (g.trans ?_)
        rw [show f2R (26 - 20) = 12 / 11 by unfold f2R; norm_num]
        exact mul_le_mul_of_nonneg_left T' (by norm_num)
  · obtain ⟨a0, a1⟩ := f2r_neg h (n := 26 - i) (by omega) hb
    rw [e1] at a1
    have k : (35 : ℝ) / 74 ≤ if i ≤ 18 then 9 / 17 else if i = 19 then 35 / 74 else 12 / 23 := by split_ifs <;> norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_right k (mul_pos (f2T_pos h (by omega)) t0).le)
    rw [abs_of_nonpos a0, f2T_mul h (by omega)]
    have := mul_le_mul_of_nonneg_left T.1 B1.le
    have := mul_pos B1 B0
    linarith

/-- The convergent. -/
theorem f2T_eq (h : F2In a b x w) : qn a b x 27 = f2T a b x 26 * pn a b x 27 := by
  refine frac_back (n := 25) (S := fun k => f2T a b x (26 - k)) (by rw [Nat.sub_self, f2T]) (fun k hk => ?_) fun k _ hk => (f2T_pos h (by omega)).ne'
  obtain ⟨i, hi⟩ : ∃ i, 25 - k = i := ⟨_, rfl⟩
  have e1 : 26 - k = i + 1 := by omega
  have e2 : 26 - (k + 1) = i := by omega
  have e3 : 25 - i = k := by omega
  have e4 : 26 - i = k + 1 := by omega
  rw [e1, e2, f2T, e3, e4]

/-- The second table of ratios, for `x ≤ 1/2`. -/
theorem f2r_h (h : F2In a b x w) (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 5) :
    al a b x n ≤ 132 * n / ((5 * n - 3) * (5 * n + 2)) * (bt a b x (n - 1 : ℕ) * bt a b x n) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn'
  have en : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have L0 := h.L0
  obtain ⟨a8, b8, x0, x1, -, -, -⟩ := id h
  have q0 : 0 < (5 * (n : ℝ) - 3) * (5 * n + 2) := mul_pos (by linarith) (by linarith)
  have d1 : 0 < a + 2 * n - 1 := by linarith
  rcases lt_or_ge a 32 with ha | ha
  · unfold f2L at L0
    have x2 : x ≤ 1 / 2 := by
      by_contra c
      have := mul_lt_mul_of_pos_left (not_le.1 c) (show 0 < a + b by linarith)
      linarith
    refine (f2al_le h hn (by linarith) (div_nonneg (by linarith) q0.le) (by linarith) (by rw [en]; linarith) (f2bt_ge' h x2 (n := n - 1) (by rw [en]; linarith))
      (f2bt_ge' h x2 (n := n) (by linarith)) ?_).2
    have p : (b - n) * x * ((a + 2 * n) / (a + 2 * n - 1)) ≤ 33 := by
      have e1 : (b - n) * x ≤ a := by have := mul_nonneg (show (0 : ℝ) ≤ n by linarith) x0.le; have := mul_nonneg (show 0 ≤ a by linarith) x0.le; linarith
      have e2 : a * ((a + 2 * n) / (a + 2 * n - 1)) ≤ 33 := by rw [mul_div_assoc', div_le_iff₀ d1]; nlinarith
      exact (mul_le_mul_of_nonneg_right e1 (div_nonneg (by linarith) d1.le)).trans e2
    refine (mul_le_mul_of_nonneg_left p (by linarith)).trans (le_of_eq ?_)
    rw [en, div_mul_eq_mul_div, eq_div_iff q0.ne']; ring
  · have p0 : 0 < b * x := mul_pos (by linarith) x0
    refine (f2al_le h hn (by linarith) (div_nonneg (by linarith) q0.le) (by linarith) (by linarith) (f2bt_ge h (M := 2 * n - 1 + f2L a b x) (by rw [en]; linarith))
      (f2bt_ge h le_rfl) ?_).2
    have p : (b - n) * x * ((a + 2 * n) / (a + 2 * n - 1)) ≤ 34 / 33 * (b * x) := by
      have e2 : (a + 2 * n) / (a + 2 * n - 1) ≤ 34 / 33 := by rw [div_le_iff₀ d1]; linarith
      have e1 : (b - n) * x ≤ b * x := mul_le_mul_of_nonneg_right (by linarith) x0.le
      exact (mul_le_mul e1 e2 (div_nonneg (by linarith) d1.le) p0.le).trans (by linarith)
    refine (mul_le_mul_of_nonneg_left p (by linarith)).trans ?_
    have R1 : 10 / 9 ≤ 132 * n / ((5 * (n : ℝ) - 3) * (5 * n + 2)) := by
      rw [le_div_iff₀ q0]; nlinarith
    have R0 : 0 ≤ 132 * n / ((5 * (n : ℝ) - 3) * (5 * n + 2)) := by linarith
    have far := h.far ha (ha.trans hab)
    generalize 132 * (n : ℝ) / ((5 * n - 3) * (5 * n + 2)) = R at *
    generalize f2L a b x = L at *
    generalize b * x = P at *
    rw [show (2 * (n : ℝ) - 1 + L) * (2 * n + 1 + L) = (4 * n ^ 2 - 1) + 4 * n * L + L ^ 2 by ring]
    have nn : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ n1
    have t0 : 0 ≤ R * (4 * n ^ 2 - 1) := mul_nonneg R0 (by linarith)
    have t1 : 0 ≤ R * (4 * n * L) := mul_nonneg R0 (mul_nonneg (by linarith) L0)
    have t2 : 0 ≤ R * L ^ 2 := mul_nonneg R0 (sq_nonneg L)
    have nP : 0 ≤ n * P := mul_nonneg (by linarith) p0.le
    rcases far with f | f
    · have s := mul_le_mul_of_nonneg_left f (mul_nonneg R0 (show (0 : ℝ) ≤ 4 * n by linarith))
      have s2 := mul_le_mul_of_nonneg_right R1 nP
      linarith
    · have s := mul_le_mul_of_nonneg_left f R0
      have s2 := mul_le_mul_of_nonneg_right R1 p0.le
      have s3 := mul_le_mul_of_nonneg_right n5 p0.le
      linarith

/-- From ratios to `α` and `β`. -/
private theorem norm4 {b0 b1 b2 b3 b4 a1 a2 a3 a4 T0 T1 T2 T3 T4 C : ℝ} (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3) (h4 : 0 < b4) (t4 : 0 < T4)
    (e3 : T3 * T4 = b3 * T4 + a4) (e2 : T2 * T3 = b2 * T3 + a3) (e1 : T1 * T2 = b1 * T2 + a2) (e0 : T0 * T1 = b0 * T1 + a1)
    (H : a1 / (b0 * b1) * (a2 / (b1 * b2) * (a3 / (b2 * b3)) * (a4 / (b3 * b4)) * (T4 / b4)) ≤
      C * ((T4 / b4 + a4 / (b3 * b4) + a3 / (b2 * b3) * (T4 / b4) + a2 / (b1 * b2) * (T4 / b4 + a4 / (b3 * b4))) *
        (T4 / b4 + a4 / (b3 * b4) + a3 / (b2 * b3) * (T4 / b4) + a2 / (b1 * b2) * (T4 / b4 + a4 / (b3 * b4)) +
          a1 / (b0 * b1) * (T4 / b4 + a4 / (b3 * b4) + a3 / (b2 * b3) * (T4 / b4))))) :
    a1 * a2 * a3 * a4 ≤ C * ((T0 * T1) * (T1 * T2) * (T2 * T3) * (T3 * T4)) := by
  have m3 : T4 / b4 + a4 / (b3 * b4) = T3 * T4 / (b3 * b4) := by rw [e3]; field_simp
  have m2 : T3 * T4 / (b3 * b4) + a3 / (b2 * b3) * (T4 / b4) = T2 * T3 * T4 / (b2 * b3 * b4) := by rw [e2]; field_simp
  have m1 : T2 * T3 * T4 / (b2 * b3 * b4) + a2 / (b1 * b2) * (T3 * T4 / (b3 * b4)) = T1 * T2 * T3 * T4 / (b1 * b2 * b3 * b4) := by rw [e1]; field_simp
  have m0 : T1 * T2 * T3 * T4 / (b1 * b2 * b3 * b4) + a1 / (b0 * b1) * (T2 * T3 * T4 / (b2 * b3 * b4)) = T0 * T1 * T2 * T3 * T4 / (b0 * b1 * b2 * b3 * b4) :=
      by rw [e0]; field_simp
  rw [m3, m2, m1, m0] at H
  have k : 0 < b0 * (b1 * b2 * b3 * b4) ^ 2 / T4 := by positivity
  have H' := mul_le_mul_of_nonneg_left H k.le
  refine le_trans (le_of_eq ?_) (H'.trans (le_of_eq ?_)) <;> field_simp

private theorem norm5 {b0 b1 b2 b3 b4 b5 a1 a2 a3 a4 a5 T0 T1 T2 T3 T4 T5 C : ℝ} (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3) (h4 : 0 < b4) (h5 : 0 < b5)
    (t5 : 0 < T5) (e4 : T4 * T5 = b4 * T5 + a5) (e3 : T3 * T4 = b3 * T4 + a4) (e2 : T2 * T3 = b2 * T3 + a3) (e1 : T1 * T2 = b1 * T2 + a2) (e0 : T0 * T1 = b0 * T1 + a1)
    (H : a1 / (b0 * b1) * (a2 / (b1 * b2) * (a3 / (b2 * b3)) * (a4 / (b3 * b4)) * (a5 / (b4 * b5)) * (T5 / b5)) ≤
      C * ((T5 / b5 + a5 / (b4 * b5) + a4 / (b3 * b4) * (T5 / b5) + a3 / (b2 * b3) * (T5 / b5 + a5 / (b4 * b5)) +
          a2 / (b1 * b2) * (T5 / b5 + a5 / (b4 * b5) + a4 / (b3 * b4) * (T5 / b5))) *
        (T5 / b5 + a5 / (b4 * b5) + a4 / (b3 * b4) * (T5 / b5) + a3 / (b2 * b3) * (T5 / b5 + a5 / (b4 * b5)) +
          a2 / (b1 * b2) * (T5 / b5 + a5 / (b4 * b5) + a4 / (b3 * b4) * (T5 / b5)) +
          a1 / (b0 * b1) * (T5 / b5 + a5 / (b4 * b5) + a4 / (b3 * b4) * (T5 / b5) + a3 / (b2 * b3) * (T5 / b5 + a5 / (b4 * b5)))))) :
    a1 * a2 * a3 * a4 * a5 ≤ C * ((T0 * T1) * (T1 * T2) * (T2 * T3) * (T3 * T4) * (T4 * T5)) := by
  have m4 : T5 / b5 + a5 / (b4 * b5) = T4 * T5 / (b4 * b5) := by rw [e4]; field_simp
  have m3 : T4 * T5 / (b4 * b5) + a4 / (b3 * b4) * (T5 / b5) = T3 * T4 * T5 / (b3 * b4 * b5) := by rw [e3]; field_simp
  have m2 : T3 * T4 * T5 / (b3 * b4 * b5) + a3 / (b2 * b3) * (T4 * T5 / (b4 * b5)) = T2 * T3 * T4 * T5 / (b2 * b3 * b4 * b5) := by rw [e2]; field_simp
  have m1 : T2 * T3 * T4 * T5 / (b2 * b3 * b4 * b5) + a2 / (b1 * b2) * (T3 * T4 * T5 / (b3 * b4 * b5)) = T1 * T2 * T3 * T4 * T5 / (b1 * b2 * b3 * b4 * b5) := by
    rw [e1]; field_simp
  have m0 : T1 * T2 * T3 * T4 * T5 / (b1 * b2 * b3 * b4 * b5) + a1 / (b0 * b1) * (T2 * T3 * T4 * T5 / (b2 * b3 * b4 * b5)) =
      T0 * T1 * T2 * T3 * T4 * T5 / (b0 * b1 * b2 * b3 * b4 * b5) := by rw [e0]; field_simp
  rw [m4, m3, m2, m1, m0] at H
  have k : 0 < b0 * (b1 * b2 * b3 * b4 * b5) ^ 2 / T5 := by positivity
  have H' := mul_le_mul_of_nonneg_left H k.le
  refine le_trans (le_of_eq ?_) (H'.trans (le_of_eq ?_)) <;> field_simp

/-- What the first factors need. -/
private theorem firsts (h : F2In a b x w) : (∀ n : ℕ, 1 ≤ n → n ≤ 5 → 0 < al a b x n) ∧ (∀ n : ℕ, 1 ≤ n → n ≤ 5 →
    al a b x n / (bt a b x (n - 1 : ℕ) * bt a b x n) ≤ f2R n) ∧
    (a ≤ b → ∀ n : ℕ, 1 ≤ n → n ≤ 5 → al a b x n / (bt a b x (n - 1 : ℕ) * bt a b x n) ≤ 132 * n / ((5 * n - 3) * (5 * n + 2))) := by
  have a8 := h.a8
  have b8 := h.b8
  have x0 := h.x0
  refine ⟨fun n h1 h5 => ?_, fun n h1 h5 => ?_, fun hab n h1 h5 => ?_⟩
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have n5 : (n : ℝ) ≤ 5 := by exact_mod_cast h5
    unfold al
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)) (pow_pos x0 2)) (pow_pos (by linarith) 2)
  · have n5 : (n : ℝ) ≤ 5 := by exact_mod_cast h5
    rw [div_le_iff₀ (mul_pos (f2bt_pos h _) (f2bt_pos h _))]
    exact (f2r_le h h1 (by omega) (by linarith)).2
  · rw [div_le_iff₀ (mul_pos (f2bt_pos h _) (f2bt_pos h _))]
    exact f2r_h h hab h1 h5

/-- **The first four factors.** -/
theorem f2w4 (h : F2In a b x w) {C : ℝ} (hC : C = 158 / 1000 ∨ (a ≤ b ∧ C = 129 / 1000)) :
    al a b x (1 : ℕ) * al a b x (2 : ℕ) * al a b x (3 : ℕ) * al a b x (4 : ℕ) ≤
      C * ((f2T a b x 26 * f2T a b x 25) * (f2T a b x 25 * f2T a b x 24) * (f2T a b x 24 * f2T a b x 23) * (f2T a b x 23 * f2T a b x 22)) := by
  obtain ⟨p, r, r'⟩ := firsts h
  have B := f2bt_pos h
  have T4 := (f2T_ge h 22 (by norm_num)).2 (by have := h.b8; push_cast; linarith)
  have b8 := h.b8
  refine norm4 (B 0) (B 1) (B 2) (B 3) (B 4) (f2T_pos h (by norm_num)) (f2T_mul h (i := 22) (by norm_num)) (f2T_mul h (i := 23) (by norm_num)) (f2T_mul h (i := 24)
      (by norm_num))
    (f2T_mul h (i := 25) (by norm_num)) ?_
  have q := fun n (h1 : 1 ≤ n) (h5 : n ≤ 5) => div_pos (p n h1 h5) (mul_pos (B (n - 1)) (B n))
  have t : 1 ≤ f2T a b x 22 / bt a b x (4 : ℕ) := (one_le_div (B 4)).2 T4
  rcases hC with rfl | ⟨hab, rfl⟩
  · exact prod4 (q 1 (by norm_num) (by norm_num)).le (q 2 (by norm_num) (by norm_num)) (q 3 (by norm_num) (by norm_num)) (q 4 (by norm_num) (by norm_num))
      ((r 1 (by norm_num) (by norm_num)).trans (by unfold f2R; norm_num)) ((r 2 (by norm_num) (by norm_num)).trans (by unfold f2R; norm_num))
      ((r 3 (by norm_num) (by norm_num)).trans (by unfold f2R; norm_num)) ((r 4 (by norm_num) (by norm_num)).trans (by unfold f2R; norm_num)) t
  · have r := r' hab
    exact prod4' (q 1 (by norm_num) (by norm_num)).le (q 2 (by norm_num) (by norm_num)) (q 3 (by norm_num) (by norm_num)) (q 4 (by norm_num) (by norm_num))
      ((r 1 (by norm_num) (by norm_num)).trans (by norm_num)) ((r 2 (by norm_num) (by norm_num)).trans (by norm_num))
      ((r 3 (by norm_num) (by norm_num)).trans (by norm_num)) ((r 4 (by norm_num) (by norm_num)).trans (by norm_num)) t

/-- **The first five factors.** -/
theorem f2w5 (h : F2In a b x w) {C : ℝ} (hC : C = 725 / 10000 ∨ (a ≤ b ∧ C = 535 / 10000)) :
    al a b x (1 : ℕ) * al a b x (2 : ℕ) * al a b x (3 : ℕ) * al a b x (4 : ℕ) * al a b x (5 : ℕ) ≤
      C * ((f2T a b x 26 * f2T a b x 25) * (f2T a b x 25 * f2T a b x 24) * (f2T a b x 24 * f2T a b x 23) * (f2T a b x 23 * f2T a b x 22) *
        (f2T a b x 22 * f2T a b x 21)) := by
  obtain ⟨p, r, r'⟩ := firsts h
  have B := f2bt_pos h
  have T5 := (f2T_ge h 21 (by norm_num)).2 (by have := h.b8; push_cast; linarith)
  refine norm5 (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (f2T_pos h (by norm_num)) (f2T_mul h (i := 21) (by norm_num)) (f2T_mul h (i := 22) (by norm_num))
    (f2T_mul h (i := 23) (by norm_num)) (f2T_mul h (i := 24) (by norm_num)) (f2T_mul h (i := 25) (by norm_num)) ?_
  have q := fun n (h1 : 1 ≤ n) (h5 : n ≤ 5) => div_pos (p n h1 h5) (mul_pos (B (n - 1)) (B n))
  have t : 1 ≤ f2T a b x 21 / bt a b x (5 : ℕ) := (one_le_div (B 5)).2 T5
  rcases hC with rfl | ⟨hab, rfl⟩
  · exact prod5 (q 1 (by norm_num) (by norm_num)).le (q 2 (by norm_num) (by norm_num)) (q 3 (by norm_num) (by norm_num)) (q 4 (by norm_num) (by norm_num))
      (q 5 (by norm_num) (by norm_num)) ((r 1 (by norm_num) (by norm_num)).trans (by unfold f2R; norm_num))
          ((r 2 (by norm_num) (by norm_num)).trans (by unfold f2R; norm_num))
      ((r 3 (by norm_num) (by norm_num)).trans (by unfold f2R; norm_num)) ((r 4 (by norm_num) (by norm_num)).trans (by unfold f2R; norm_num))
      ((r 5 (by norm_num) (by norm_num)).trans (by unfold f2R; norm_num)) t
  · have r := r' hab
    exact prod5' (q 1 (by norm_num) (by norm_num)).le (q 2 (by norm_num) (by norm_num)) (q 3 (by norm_num) (by norm_num)) (q 4 (by norm_num) (by norm_num))
      (q 5 (by norm_num) (by norm_num)) ((r 1 (by norm_num) (by norm_num)).trans (by norm_num)) ((r 2 (by norm_num) (by norm_num)).trans (by norm_num))
      ((r 3 (by norm_num) (by norm_num)).trans (by norm_num)) ((r 4 (by norm_num) (by norm_num)).trans (by norm_num))
          ((r 5 (by norm_num) (by norm_num)).trans (by norm_num)) t

end Mathri.Special.BetaincReg.F64
