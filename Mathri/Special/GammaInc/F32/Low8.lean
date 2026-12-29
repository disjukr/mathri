/-
`a < 8`, but for `Q` with `a < 1` and `x < 4`: the series (`serP_ok`) and the continued fraction (`cfQ_ok`), each with the errors
of `D` and of its evaluation.
-/
module

public import Mathri.Special.GammaInc.F32.Shift
import Mathri.Special.GammaInc.F32.FracCert
import Mathri.Special.GammaInc.Low
import Mathri.Special.GammaInc.Top

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Finset

theorem ris_ge_one {a : ℝ} (ha : 0 < a) : ∀ n, 1 ≤ ris a n
  | 0 => le_rfl
  | n + 1 => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact one_le_mul_of_one_le_of_one_le (ris_ge_one ha n) (by linarith only [ha, n0])

/-- The terms for `x ≤ B(a + 1)`. -/
theorem term_le {a x B : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ B * (a + 1)) (hB : 0 ≤ B) : ∀ n, x ^ n / ris a n ≤ B ^ n
  | 0 => by simp [ris]
  | n + 1 => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have r0 := ris_pos ha n
    have e : x ^ (n + 1) / ris a (n + 1) = x ^ n / ris a n * (x / (a + n + 1)) := by
      rw [ris, pow_succ]; field_simp
    rw [e, pow_succ]
    refine mul_le_mul (term_le ha hx h hB n) ?_ (by positivity) (by positivity)
    rw [div_le_iff₀ (by linarith only [ha, n0])]
    have := mul_nonneg hB n0
    linarith only [h, this]

theorem serT_le {a x B : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ B * (a + 1)) (hB : 1 ≤ B) (N : ℕ) : serT a x N ≤ (N + 1) * B ^ N := by
  unfold serT
  refine (sum_le_card_nsmul _ _ (B ^ N) fun k hk => ?_).trans (by simp)
  have : k ≤ N := by have := mem_range.1 hk; omega
  exact (term_le ha hx h (by linarith only [hB]) k).trans (pow_le_pow_right₀ hB this)

private theorem pow_ris {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∀ n, a ^ n * ris b n ≤ b ^ n * ris a n
  | 0 => le_rfl
  | n + 1 => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h := pow_ris ha hab n
    have b0 := ha.trans_le hab
    have r := ris_pos b0 n
    have r' := ris_pos ha n
    have k : a * (b + n + 1) ≤ b * (a + n + 1) := by
      have := mul_le_mul_of_nonneg_right hab (by linarith only [n0] : 0 ≤ (n : ℝ) + 1); linarith only [this]
    have := mul_le_mul h k (by positivity) (by positivity)
    simp only [ris, pow_succ]
    calc _ = a ^ n * ris b n * (a * (b + n + 1)) := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- The rest of the series after `x^28`. -/
theorem ser28 {a x : ℝ} (h0 : 0 < a) (h8 : a ≤ 8) (hx : 0 < x) (h : x ≤ 4 ∨ x ≤ a) :
    x ^ (28 + 1) / (ris a 28 * (a + 28 + 1 - x)) ≤ 1 / 2 ^ 40 := by
  have r8 : (9 : ℝ) * 10 ^ 36 ≤ ris 8 28 := by norm_num [ris]
  have r0 := ris_pos h0 28
  rcases le_or_gt x 4 with g | g
  · have r1 : (3 : ℝ) * 10 ^ 29 ≤ ris a 28 := by
      have h1 : ∀ n, (n.factorial : ℝ) ≤ ris a n := fun n => by
        induction n with
        | zero => simp [ris]
        | succ n ih =>
          rw [Nat.factorial_succ, ris]; push_cast
          have : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
          have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          rw [mul_comm]
          exact mul_le_mul ih (by linarith only [h0]) (by linarith only [n0]) (this.trans ih)
      have := h1 28
      norm_num [Nat.factorial] at this ⊢; linarith only [this]
    have p := pow_le_pow_left₀ hx.le g 29
    rw [div_le_iff₀ (mul_pos r0 (by linarith only [h0, g]))]
    have := mul_le_mul r1 (by linarith only [h0, g] : (25 : ℝ) ≤ a + 28 + 1 - x) (by norm_num) r0.le
    norm_num at this p ⊢; linarith only [this, p]
  · have hxa : x ≤ a := by rcases h with h | h; · linarith only [g, h]
                           · exact h
    have p := pow_ris h0 h8 28
    have q := pow_le_pow_left₀ hx.le hxa 28
    rw [div_le_iff₀ (mul_pos r0 (by linarith only [hxa]))]
    have s : x ^ 28 * (9 * 10 ^ 36) ≤ 8 ^ 28 * ris a 28 :=
      (mul_le_mul q r8 (by norm_num) (by positivity)).trans p
    have t := mul_le_mul s (hxa.trans h8) hx.le (by positivity)
    have w := mul_le_mul_of_nonneg_left (by linarith only [hxa] : (29 : ℝ) ≤ a + 28 + 1 - x) r0.le
    rw [pow_succ]
    generalize ris a 28 = R at *
    have z : x ^ 28 * (9 * 10 ^ 36) * x = 9 * 10 ^ 36 * (x ^ 28 * x) := by ring
    rw [z] at t
    generalize x ^ 28 * x = Z at *
    norm_num at t w ⊢
    linarith only [t, w, r0]

theorem fA_le {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (hM : x ≤ 2000) : ∀ n, n ≤ 12 → fA a x (n + 1) ≤ 2 ^ (11 * n)
  | 0, _ => by rw [zero_add, fA_one, mul_zero, pow_zero]
  | n + 1, hn => by
    obtain ⟨g0, g1, g2⟩ := fA_grw ha hx n
    have ih := fA_le ha hx hM n (by omega)
    have n1 : (n : ℝ) + 1 ≤ 12 := by exact_mod_cast hn
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have k1 := mul_le_mul_of_nonneg_left g2 ha.le
    have k2 := mul_nonneg (mul_nonneg (by linarith only [n0] : 0 ≤ (n : ℝ) + 1) (by linarith only [n0] : 0 ≤ (n : ℝ) + 1)) g0
    have k3 := mul_le_mul_of_nonneg_right (by linarith only [hM, n1] : x + 2 * (n + 1) + 1 ≤ 2 ^ 11) (by linarith only [g1] : 0 ≤ fA a x (n + 1))
    rw [fA_two, show 11 * (n + 1) = 11 + 11 * n by ring, pow_add]
    have k4 := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2 ^ 11)
    linarith only [k1, k2, k3, k4]

namespace F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `D ≤ 1` for `x ≥ a`, as the least term of `P ≤ 1`. -/
theorem dens_le_one {a x : ℝ} (h0 : 0 < a) (x0 : 0 < x) (_ : a ≤ x) : x * dens a x / a ≤ 1 :=
  (xdens_le_P h0 x0).trans (igamma_le_one h0 x0.le)

/-- **The series.** -/
theorem serP_ok {A X D : Binary64} (fA : Fin64 A) (fX : Fin64 X) (h0 : 0 < val A) (h8 : val A < 8)
    (hx : 1 / 2 ^ 150 ≤ val X) (h : val X ≤ 4 ∨ val X ≤ val A) (hD : Rt (3 / 2 ^ 38) 0 D (val X * dens (val A) (val X) / val A)) :
    Rt (1 / 2 ^ 36) 2 (D * serH A X) (igamma (val A) (val X)) := by
  have x0 : 0 < val X := lt_of_lt_of_le (by positivity) hx
  have x8 : val X ≤ 8 := by rcases h with h | h <;> linarith only [h, h8]
  have hS := nr_rt (serH_near fA fX h0 hx (by linarith only [h8, x8]))
    (by linarith only [one_le_serT h0 x0.le 28]) 1
  obtain ⟨n1, n2⟩ := ser_near h0 x0 28 (by push_cast; rcases h with h | h <;> linarith only [h, h0])
  have n3 := ser28 h0 h8.le x0 h
  have d0 := hD.2.1
  have t1 := one_le_serT h0 x0.le 28
  have P1 := igamma_le_one h0 x0.le
  have P0 := igamma_nonneg h0 x0.le
  set d := val X * dens (val A) (val X) / val A
  set T := serT (val A) (val X) 28
  have d1 : d ≤ 1 := by have := mul_le_mul_of_nonneg_left t1 d0; linarith only [this, n1, P1]
  have T1 : T ≤ 2 ^ 190 := by
    refine (serT_le h0 x0.le (B := 8) (by linarith only [x8, h0]) (by norm_num) 28).trans (by norm_num)
  have M := (hD.mono le_rfl (Nat.zero_le 1)).mul hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d1.trans (by norm_num)) T1 (by norm_num)
  push_cast at n2
  have n4 := mul_le_mul_of_nonneg_right n3 P0
  have := M.near (d := 1 / 2 ^ 40) (y := igamma (val A) (val X)) (by norm_num) (by norm_num) P0 (by norm_num) (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [n1])]
    exact n2.trans n4)
  exact this.mono (by norm_num) le_rfl

/-- **The fraction.** -/
theorem cfQ_ok {A X D : Binary64} (nA : Fin64 A) (fX : Fin64 X) (h0 : 0 < val A) (h8 : val A < 8)
    (hx4 : 4 ≤ val X) (hxa : val A ≤ val X) (hx : val X ≤ 400) (hD : Rt (3 / 2 ^ 38) 0 D (val X * dens (val A) (val X) / val A)) :
    Rt (367 / 10 ^ 11) 3 (D * A * cfF 10 A X) (igammac (val A) (val X)) := by
  have x0 : 0 < val X := by linarith only [hx4]
  have F := cfF_near nA fX h0 hxa (by linarith only [h8, hx])
  have g1 := (fA_grw h0 hxa 11).2.1
  have g2 := (fB_grw h0 hxa 11).2.1
  have hF := nr_rt F (by positivity) 2
  have hA := nr_rt (Nr.exact nA h0.le 0) h0.le 1
  have Q0 := (igammac_pos h0 x0.le).le
  have Q1 := igammac_le_one h0 x0.le
  have n1 := (frac_near h0 hxa 12).trans (mul_le_mul_of_nonneg_right (frac12 h0 h8.le hx4 hxa) Q0)
  have d0 := hD.2.1
  set d := val X * dens (val A) (val X) / val A with hd
  set R := fA (val A) (val X) 12 / fB (val A) (val X) 12
  have e : val X * dens (val A) (val X) * R = d * val A * R := by rw [hd]; field_simp
  have hd1 := dens_le_one h0 x0 hxa
  have M := ((hD.mono le_rfl (Nat.zero_le 1)).mul hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hd1.trans (by norm_num)) (h8.le.trans (by norm_num))
    (by norm_num))
  have a1 := fA_le h0 hxa (by linarith only [hx]) 11 (by norm_num)
  have R1 : R ≤ 2 ^ 121 := (div_le_self (by linarith only [g1]) g2).trans a1
  have da : d * val A ≤ 2 ^ 190 := (mul_le_mul hd1 h8.le h0.le (by norm_num)).trans (by norm_num)
  have N := M.mul hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) da (R1.trans (by norm_num)) le_rfl
  rw [e] at n1
  exact (N.near (d := 23 / 10 ^ 10) (by norm_num) (by norm_num) Q0 (by norm_num) n1).mono (by norm_num) le_rfl

end F32

end Mathri.Special.GammaInc
