/-
The 20 steps of fraction 1 in doubles (`fr1D`): `p/q` within `70·2^-53` of `T_2` (`fr1D_ok`), and the sizes that `R ≥ 34/5` gives (`f1w_le`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac1S
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Four steps, from `k = j` down. -/
def fr1Q (j a al V : Binary64) (s : Pair) : Pair :=
  fr1S (j - dK 3) a al V (fr1S (j - dK 2) a al V (fr1S (j - dK 1) a al V (fr1S j a al V s)))

/-- The steps `k = 21, …, 2`. -/
def fr1D (a al V : Binary64) : Pair :=
  fr1Q (dK 5) a al V (fr1Q (dK 9) a al V (fr1Q (dK 13) a al V (fr1Q (dK 17) a al V (fr1Q (dK 21) a al V (dK 1, dK 0)))))

variable {A B V x : ℝ} {a al W : Binary64}

/-- The step numbers. -/
private theorem ks {j i : ℕ} (hj : j ≤ 21) (hi : i ≤ j) : Fin64 (dK j - dK i) ∧ val (dK j - dK i) = (j - i : ℕ) := by
  obtain ⟨f1, v1⟩ := dK_ok (k := j) (by omega)
  obtain ⟨f2, v2⟩ := dK_ok (k := i) (by omega)
  have e : (j : ℝ) - i = (j - i : ℕ) := by push_cast [Nat.cast_sub hi]; ring
  have b : |((j - i : ℕ) : ℝ)| ≤ 2 ^ 64 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have : ((j - i : ℕ) : ℝ) ≤ 21 := by exact_mod_cast (show j - i ≤ 21 by omega)
    linarith [show (21 : ℝ) ≤ 2 ^ 64 by norm_num]
  obtain ⟨f, v⟩ := sub_ok f1 f2 (by rw [v1, v2, e]; exact b)
  refine ⟨f, ?_⟩
  rw [v, v1, v2, e]
  have g := onGrid_int ((j - i : ℕ) : ℤ) (by rw [abs_of_nonneg (by positivity)]; have : j - i ≤ 21 := by omega
                                             exact lt_of_le_of_lt (by exact_mod_cast this) (by norm_num : (21 : ℤ) < 2 ^ 53))
  rw [Int.cast_natCast] at g
  exact roundAt_of_onGrid g

/-- Four steps. -/
private theorem four (h : F1In A B V a al W) (w7 : ∀ k : ℕ, 2 ≤ k → k ≤ 21 → f1w A B V k ≤ 7) {i j : ℕ} (hij : j + i = 20) (hj : 5 ≤ j) {s : Pair}
    (hs : F1St A B V i s) : F1St A B V (i + 4) (fr1Q (dK j) a al W s) := by
  have st : ∀ m < 4, ∀ {t : Pair} {k : Binary64}, Fin64 k → val k = (j - m : ℕ) → F1St A B V (i + m) t → F1St A B V (i + m + 1) (fr1S k a al W t) :=
    fun m hm {t k} f v ht => by
      have e : 20 - (i + m) = j - m := by omega
      exact fr1S_spec h (by omega) f (by rw [v, e]) (by rw [e]; exact w7 _ (by omega) (by omega)) ht
  obtain ⟨f0, v0⟩ := dK_ok (k := j) (by omega)
  have k1 := ks (j := j) (i := 1) (by omega) (by omega)
  have k2 := ks (j := j) (i := 2) (by omega) (by omega)
  have k3 := ks (j := j) (i := 3) (by omega) (by omega)
  exact st 3 (by norm_num) k3.1 k3.2 (st 2 (by norm_num) k2.1 k2.2 (st 1 (by norm_num) k1.1 k1.2 (st 0 (by norm_num) f0 (by rw [v0, Nat.sub_zero]) hs)))

/-- The first four. -/
private theorem four0 (h : F1In A B V a al W) (w7 : ∀ k : ℕ, 2 ≤ k → k ≤ 21 → f1w A B V k ≤ 7) : F1St A B V 3 (fr1Q (dK 21) a al W (dK 1, dK 0)) := by
  have st : ∀ m < 3, ∀ {t : Pair} {k : Binary64}, Fin64 k → val k = (20 - m : ℕ) → F1St A B V m t → F1St A B V (m + 1) (fr1S k a al W t) :=
    fun m hm {t k} f v ht => fr1S_spec h (by omega) f v (w7 _ (by omega) (by omega)) ht
  obtain ⟨f0, v0⟩ := dK_ok (k := 21) (by norm_num)
  have k1 := ks (j := 21) (i := 1) (by omega) (by omega)
  have k2 := ks (j := 21) (i := 2) (by omega) (by omega)
  have k3 := ks (j := 21) (i := 3) (by omega) (by omega)
  exact st 2 (by norm_num) k3.1 k3.2 (st 1 (by norm_num) k2.1 k2.2 (st 0 (by norm_num) k1.1 k1.2 (fr1S_start h f0 (by rw [v0]; norm_num) (w7 21 (by norm_num) le_rfl))))

/-- **The steps in doubles.** -/
theorem fr1D_ok (h : F1In A B V a al W) (w7 : ∀ k : ℕ, 2 ≤ k → k ≤ 21 → f1w A B V k ≤ 7) : F1St A B V 19 (fr1D a al W) :=
  four h w7 (j := 5) (i := 15) (by norm_num) (by norm_num) (four h w7 (j := 9) (i := 11) (by norm_num) (by norm_num)
    (four h w7 (j := 13) (i := 7) (by norm_num) (by norm_num) (four h w7 (j := 17) (i := 3) (by norm_num) (by norm_num) (four0 h w7))))

/-- The sizes. -/
theorem f1w_le (hA : 8 ≤ A) (hB : 0 < B) (hB1 : B ≤ 1) (h0 : 0 < x) (h1 : x < 1) (hR : 34 / 5 * (1 + x) ≤ 2 * lm A B * (1 - x)) :
    0 < x / ((1 - x) * A) ∧ x / ((1 - x) * A) ≤ 5 / 34 ∧ ∀ k : ℕ, 2 ≤ k → k ≤ 21 → f1w A B (x / ((1 - x) * A)) k ≤ 7 := by
  have A0 : 0 < A := by linarith
  have y0 : 0 < 1 - x := by linarith
  have yA : 0 < (1 - x) * A := mul_pos y0 A0
  have hR' : 17 / 5 * (1 + x) ≤ (1 - x) * A := by
    unfold lm at hR
    have := mul_nonneg y0.le (show 0 ≤ (1 - B) / 2 by linarith)
    linarith
  have V1 : x / ((1 - x) * A) ≤ 5 / 34 := by rw [div_le_iff₀ yA]; linarith
  refine ⟨div_pos h0 yA, V1, fun k h2 h21 => ?_⟩
  have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have k21 : (k : ℝ) ≤ 21 := by exact_mod_cast h21
  have V0 : 0 ≤ x / ((1 - x) * A) := (div_pos h0 yA).le
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast h2
  have a1 : (k - 1 + B) / A ≤ 21 / A := div_le_div_of_nonneg_right (by linarith) A0.le
  have a2 : k * (1 + (k - 1 + B) / A) ≤ 21 * (1 + 21 / A) := mul_le_mul k21 (by linarith) (by have := div_nonneg (show 0 ≤ (k : ℝ) - 1 + B by linarith) A0.le; linarith)
      (by norm_num)
  refine (mul_le_mul_of_nonneg_right a2 V0).trans ?_
  -- `V ≤ (10A - 34)/(68A)`
  have hx : x * (20 * A - 10) ≤ (10 * A - 34) * (1 + x) := by
    unfold lm at hR
    have := mul_nonneg y0.le (show 0 ≤ 1 - B by linarith)
    nlinarith only [hR, this, h0]
  have V2 : x / ((1 - x) * A) ≤ 5 / 17 * ((10 * A - 34) / (20 * A - 10)) := by
    have p : 0 < 20 * A - 10 := by linarith
    rw [div_le_iff₀ yA]
    have m := mul_le_mul_of_nonneg_left hR' (show 0 ≤ 5 / 17 * ((10 * A - 34) / (20 * A - 10)) from mul_nonneg (by norm_num) (div_nonneg (by linarith) p.le))
    refine le_trans ?_ m
    rw [show 5 / 17 * ((10 * A - 34) / (20 * A - 10)) * (17 / 5 * (1 + x)) = (10 * A - 34) * (1 + x) / (20 * A - 10) by field_simp, le_div_iff₀ p]
    exact hx
  refine (mul_le_mul_of_nonneg_left V2 (by positivity)).trans ?_
  have p : 0 < 20 * A - 10 := by linarith
  rw [show 21 * (1 + 21 / A) * (5 / 17 * ((10 * A - 34) / (20 * A - 10))) = 105 * (A + 21) * (10 * A - 34) / (17 * (A * (20 * A - 10))) by field_simp; ring,
    div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (show 0 ≤ A - 8 by linarith) (show 0 ≤ A - 8 by linarith), hA]

end Mathri.Special.BetaincReg.F64
