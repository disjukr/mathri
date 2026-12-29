/-
The relative error of Temme's form `G = erfcx(s)/2 ∓ U/√a` from the errors of its two terms (`U = -S > 0`).

For `P`, `x ≤ a`, both terms are positive, so the relative error of the sum is at most the larger one of the terms (`mix_add`). For `Q`, `x ≥ a`, the
second is subtracted, and a lower bound of `√a·G` (`g_le`, from the continued fraction of `Mathri.Special.GammaInc.GLow`) bounds both terms by `G`
(`mix_sub`).
-/
module

public import Mathri.Special.GammaInc.ErTab
public import Mathri.Special.GammaInc.GStar
import Mathri.Special.GammaInc.GLow
import Mathri.Special.GammaInc.Ser
import Mathri.Real.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem lnG_low {a : ℝ} (ha : 1 ≤ a) : 9 / 10 ≤ Real.exp (-lnG a) := by
  have a0 : 0 < a := by linarith only [ha]
  have h := (abs_le.1 (abs_stirE_le a0)).2
  have hD : stirD ≤ 1 / 60 := by
    unfold stirD
    rw [div_le_iff₀ (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 8
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num
  have p : ∀ n : ℕ, 1 ≤ a ^ n := fun n => one_le_pow₀ ha
  have h2 : stirD / (7 * a ^ 7) ≤ 1 / 400 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hD, p 7]
  have h3 : 1 / (12 * a) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith only [ha])
  have h4 : 1 / (1260 * a ^ 5) ≤ 1 / 1260 := one_div_le_one_div_of_le (by norm_num) (by linarith only [p 5])
  have h5 : 0 ≤ 1 / (1680 * a ^ 7) := by positivity
  have h6 : 0 ≤ 1 / (360 * a ^ 3) := by positivity
  have e : lnG a = stirCorr a + stirE a := by unfold lnG stirE; ring
  have u : lnG a ≤ 1 / 10 := by rw [e]; unfold stirCorr; linarith only [h, h2, h3, h4, h5, h6]
  have := Real.add_one_le_exp (-lnG a)
  linarith only [this, u]

/-- `e^E·Q`. -/
noncomputable def gQ (a l : ℝ) : ℝ := Real.exp (a * phi l) * igammac a (a * l)

private theorem gQ_low {a l : ℝ} (ha : 1 ≤ a) (hl : 1 ≤ l) :
    √a ≤ 291 / 100 * (gQ a l * cfD a (a * l - a)) ∧ (2 ≤ a → √a ≤ 2788 / 1000 * (gQ a l * cfD a (a * l - a))) := by
  have a0 : 0 < a := by linarith only [ha]
  have l0 : 0 < l := by linarith only [hl]
  have x1 : a ≤ a * l := le_mul_of_one_le_right a0.le hl
  obtain ⟨h1, h2⟩ := q_low ha x1
  have r0 := Real.sqrt_pos.2 a0
  have pi0 := Real.pi_pos
  have r2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have b2 : √(2 * Real.pi) ≤ 25067 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [Real.pi_lt_d4]⟩
  have X : 0 < Real.exp (a * phi l) := Real.exp_pos _
  have e : Real.exp (a * phi l) * (a * l * dens a (a * l)) = √a * (Real.exp (-lnG a) / √(2 * Real.pi)) := by
    rw [dens_eq a0 l0, ee, Real.exp_neg, Real.sqrt_mul (by positivity)]
    have sq := Real.mul_self_sqrt a0.le
    field_simp
    linear_combination -sq
  have γ : 3590 / 10000 ≤ Real.exp (-lnG a) / √(2 * Real.pi) := by
    rw [le_div_iff₀ r2]; have := lnG_low ha; linarith only [this, b2]
  have k := mul_le_mul_of_nonneg_left γ r0.le
  rw [← e] at k
  have key : ∀ {c : ℝ}, c * (a * l * dens a (a * l)) ≤ igammac a (a * l) * cfD a (a * l - a) →
      c * (Real.exp (a * phi l) * (a * l * dens a (a * l))) ≤ gQ a l * cfD a (a * l - a) := fun {c} h => by
    have := mul_le_mul_of_nonneg_left h X.le; unfold gQ; linarith only [this]
  refine ⟨?_, fun h => ?_⟩
  · have := key h1; linarith only [this, k, r0]
  · have := key (c := 1) (by rw [one_mul]; exact h2 h); linarith only [this, k, r0]

/-- **`1/√a` against `G`**, `x ≥ a`. -/
theorem g_le {a l : ℝ} (ha : 1 ≤ a) (hl : 1 ≤ l) :
    1 / √a ≤ 291 / 100 * l * gQ a l ∧ (16 ≤ a → 1 / √a ≤ 2788 / 1000 * (l - 3 / 5) * gQ a l ∧ (l ≤ 4 → 1 / √a ≤ 86 / 10 * gQ a l)) := by
  have a0 : 0 < a := by linarith only [ha]
  obtain ⟨h1, h2⟩ := gQ_low ha hl
  have d0 : 0 ≤ a * l - a := by have := le_mul_of_one_le_right a0.le hl; linarith only [this]
  have g0 : 0 < gQ a l := mul_pos (Real.exp_pos _) (igammac_pos a0 (by positivity))
  have r : 1 / √a = √a / a := by rw [div_eq_div_iff (Real.sqrt_pos.2 a0).ne' a0.ne', one_mul, Real.mul_self_sqrt a0.le]
  rw [r]
  have c1 : cfD a (a * l - a) ≤ a * l - a + 1 + (a - 1) / 3 := by
    have := div_le_div_of_nonneg_left (by linarith only [ha] : 0 ≤ a - 1) (by norm_num : (0 : ℝ) < 3) (by linarith only [d0] : 3 ≤ a * l - a + 3)
    unfold cfD; linarith only [this]
  refine ⟨?_, fun h => ⟨?_, fun h4 => ?_⟩⟩
  · rw [div_le_iff₀ a0]
    have := mul_le_mul_of_nonneg_left (show cfD a (a * l - a) ≤ l * a by linarith only [c1, ha]) g0.le; linarith only [this, h1]
  · rw [div_le_iff₀ a0]
    have := mul_le_mul_of_nonneg_left (show cfD a (a * l - a) ≤ (l - 3 / 5) * a by linarith only [c1, h]) g0.le
    linarith only [this, h2 (by linarith only [h])]
  · rw [div_le_iff₀ a0]
    have d1 : a * l - a ≤ 3 * a := by have := mul_le_mul_of_nonneg_left h4 a0.le; linarith only [this]
    generalize a * l - a = d at *
    have c2 : cfD a d ≤ 3 * a + 4 / 3 := by
      have m : 0 ≤ (d + 3) * (3 * a - d) := mul_nonneg (by linarith only [d0]) (by linarith only [d1])
      have : (a - 1) / (d + 3) ≤ 3 * a + 1 / 3 - d := by
        rw [div_le_iff₀ (by linarith only [d0])]
        have := mul_nonneg d0 (by linarith only [d1] : 0 ≤ 3 * a - d); linarith only [this, d1, a0]
      unfold cfD; linarith only [this]
    have := mul_le_mul_of_nonneg_left (show cfD a d ≤ 37 / 12 * a by linarith only [c2, h]) g0.le
    linarith only [this, h2 (by linarith only [h]), mul_pos g0 a0]

/-- `g_le` from `a = 4` on, up to `x = 4a`. -/
theorem g_le4 {a l : ℝ} (ha : 4 ≤ a) (hl : 1 ≤ l) (h4 : l ≤ 4) : 1 / √a ≤ 93 / 10 * gQ a l := by
  have a0 : 0 < a := by linarith only [ha]
  have h2 := (gQ_low (by linarith only [ha]) hl).2 (by linarith only [ha])
  have d0 : 0 ≤ a * l - a := by have := le_mul_of_one_le_right a0.le hl; linarith only [this]
  have g0 : 0 < gQ a l := mul_pos (Real.exp_pos _) (igammac_pos a0 (by positivity))
  have d1 : a * l - a ≤ 3 * a := by have := mul_le_mul_of_nonneg_left h4 a0.le; linarith only [this]
  rw [show 1 / √a = √a / a by rw [div_eq_div_iff (Real.sqrt_pos.2 a0).ne' a0.ne', one_mul, Real.mul_self_sqrt a0.le], div_le_iff₀ a0]
  generalize a * l - a = d at *
  have c2 : cfD a d ≤ 10 / 3 * a := by
    have : (a - 1) / (d + 3) ≤ 3 * a + 1 / 3 - d := by
      rw [div_le_iff₀ (by linarith only [d0])]
      have := mul_nonneg d0 (by linarith only [d1] : 0 ≤ 3 * a - d); linarith only [this, d1, a0]
    unfold cfD; linarith only [this, ha]
  have := mul_le_mul_of_nonneg_left c2 g0.le
  linarith only [this, h2, mul_pos g0 a0]

/-- `√a·e^W·P ≥ e^(-ln G)/√(2π) ≥ 0.359`, `x ≤ a`. -/
theorem gP_low {a l : ℝ} (ha : 1 ≤ a) (l0 : 0 < l) (hl : l ≤ 1) : 1 / √a ≤ 2786 / 1000 * (Real.exp (a * phi l) * igamma a (a * l)) := by
  have a0 : 0 < a := by linarith only [ha]
  have r0 := Real.sqrt_pos.2 a0
  have pi0 := Real.pi_pos
  have r2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have b2 : √(2 * Real.pi) ≤ 25067 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [Real.pi_lt_d4]⟩
  have X : 0 < Real.exp (a * phi l) := Real.exp_pos _
  have xa : a * l ≤ a := mul_le_of_le_one_right a0.le hl
  have h := (ser_near a0 (mul_pos a0 l0) 0 (by push_cast; linarith only [xa])).1
  have h1 := one_le_serT a0 (mul_pos a0 l0).le 0
  have e : √a * (Real.exp (a * phi l) * (a * l * dens a (a * l) / a)) = Real.exp (-lnG a) / √(2 * Real.pi) := by
    rw [dens_eq a0 l0, ee, Real.exp_neg, Real.sqrt_mul (by positivity)]
    have sq := Real.mul_self_sqrt a0.le
    field_simp
  have γ : 359 / 1000 ≤ Real.exp (-lnG a) / √(2 * Real.pi) := by
    rw [le_div_iff₀ r2]; have := lnG_low ha; linarith only [this, b2]
  rw [← e] at γ
  have p : 0 ≤ a * l * dens a (a * l) / a := by have := dens_pos a0 (mul_pos a0 l0); positivity
  have k := γ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right p h1).trans h) X.le) r0.le)
  rw [div_le_iff₀ r0]; linarith only [k]

/-- The errors of the terms `m` of `q·v` and `w` of `U·g` against the sum. -/
theorem mix_add {q v U g m w eq eS K c : ℝ} (v0 : 0 ≤ v) (Ug : 0 ≤ U * g) (K0 : 0 ≤ K) (e0 : 0 ≤ eS) (h1 : |m - q * v| ≤ eq * v) (h2 : |w - U * g| ≤ eS * g)
    (k1 : eq ≤ K * q) (hg : g ≤ c * (q * v + U * g)) : |m - q * v| + |w - U * g| ≤ (K + eS * c) * (q * v + U * g) := by
  have a1 := mul_le_mul_of_nonneg_right k1 v0
  have a2 := mul_le_mul_of_nonneg_left hg e0
  have a3 := mul_nonneg K0 Ug
  linarith only [h1, h2, a1, a2, a3]

/-- The same against the difference. -/
theorem mix_sub {q v U g m w eq eS K M c : ℝ} (v0 : 0 ≤ v) (g0 : 0 ≤ g) (K0 : 0 ≤ K) (e0 : 0 ≤ eS) (h1 : |m - q * v| ≤ eq * v) (h2 : |w - U * g| ≤ eS * g)
    (k1 : eq ≤ K * q) (k2 : U ≤ M) (M0 : 0 ≤ M) (hg : g ≤ c * (q * v - U * g)) :
    |m - q * v| + |w - U * g| ≤ (K * (1 + M * c) + eS * c) * (q * v - U * g) := by
  have a1 := mul_le_mul_of_nonneg_right k1 v0
  have a3 := mul_le_mul_of_nonneg_left hg e0
  have a4 := mul_le_mul_of_nonneg_left hg M0
  have a5 := mul_le_mul_of_nonneg_right k2 g0
  have a6 := mul_le_mul_of_nonneg_left (show q * v ≤ (q * v - U * g) + M * (c * (q * v - U * g)) by linarith only [a4, a5]) K0
  linarith only [h1, h2, a1, a3, a6]

/-- Every row of `erfcx` is within `1.06·2^-53` of its smallest value, the first six within `0.93·2^-53`, the first three within
`0.8·2^-53`. -/
theorem er_rel {n : ℕ} {r : List Binary64} {s : ℝ} (s0 : 0 ≤ s) (h : ErOK r (ecB.getD (n % 8) (0, 0, 0, 0)) s) :
    ∃ e, |val (r.getD 2 (SL.word 0)) + val (r.getD 0 (SL.word 0)) - erfcx s * (3 + s) / 2| ≤ e ∧ e ≤ 106 / 100 / 2 ^ 53 * (erfcx s * (3 + s) / 2) ∧
      (1 ≤ n → n ≤ 6 → e ≤ 93 / 100 / 2 ^ 53 * (erfcx s * (3 + s) / 2)) ∧ (1 ≤ n → n ≤ 3 → e ≤ 80 / 100 / 2 ^ 53 * (erfcx s * (3 + s) / 2)) := by
  have key : ∀ m < 8, (ecB.getD m (0, 0, 0, 0)).2.2.2 * (100 * 2 ^ 53 + 106) + 106 * (ecB.getD m (0, 0, 0, 0)).2.2.1 ≤ 106 * (ecB.getD m (0, 0, 0, 0)).2.1 := by decide +kernel
  have key' : ∀ m < 4, 1 ≤ m → (ecB.getD m (0, 0, 0, 0)).2.2.2 * (100 * 2 ^ 53 + 80) + 80 * (ecB.getD m (0, 0, 0, 0)).2.2.1 ≤ 80 * (ecB.getD m (0, 0, 0, 0)).2.1 := by decide +kernel
  have key6 : ∀ m < 7, 1 ≤ m → (ecB.getD m (0, 0, 0, 0)).2.2.2 * (100 * 2 ^ 53 + 93) + 93 * (ecB.getD m (0, 0, 0, 0)).2.2.1 ≤ 93 * (ecB.getD m (0, 0, 0, 0)).2.1 := by decide +kernel
  have k := key (n % 8) (Nat.mod_lt _ (by norm_num))
  have k2 : 1 ≤ n → n ≤ 3 → _ := fun h1 h3 => key' (n % 8) (by omega) (by omega)
  have k6 : 1 ≤ n → n ≤ 6 → _ := fun h1 h3 => key6 (n % 8) (by omega) (by omega)
  generalize ecB.getD (n % 8) (0, 0, 0, 0) = B at *
  obtain ⟨-, -, -, h2, h3, h4⟩ := h
  have q0 : 0 ≤ erfcx s * (3 + s) / 2 := by have := (erfcx_pos s).le; positivity
  generalize erfcx s * (3 + s) / 2 = q at *
  generalize val (r.getD 2 (SL.word 0)) = hi at *
  generalize val (r.getD 0 (SL.word 0)) = lo at *
  have low : (B.2.1 : ℝ) / 2 ^ 256 - B.2.2.1 / 2 ^ 256 - B.2.2.2 / 2 ^ 256 ≤ q := by
    have t : |hi| ≤ |hi + lo - q| + |lo| + |q| := by
      have := abs_add_le (hi + lo - q - lo) q; have t2 := abs_sub (hi + lo - q) lo
      rw [show hi + lo - q - lo + q = hi by ring] at this; linarith only [this, t2]
    rw [abs_of_nonneg q0] at t; linarith only [t, h2, h3, h4]
  have go : ∀ C : ℕ, B.2.2.2 * (100 * 2 ^ 53 + C) + C * B.2.2.1 ≤ C * B.2.1 → (B.2.2.2 : ℝ) / 2 ^ 256 ≤ C / 100 / 2 ^ 53 * q := fun C k => by
    have k' : (B.2.2.2 : ℝ) * (100 * 2 ^ 53 + C) + C * B.2.2.1 ≤ C * B.2.1 := by exact_mod_cast k
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
    rw [← sub_div, ← sub_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [k']
  exact ⟨_, h4, by simpa using go 106 k, fun h1 h3 => by simpa using go 93 (k6 h1 h3), fun h1 h3 => by simpa using go 80 (k2 h1 h3)⟩

/-- The low word of a row is small. -/
theorem er_lo {n : ℕ} {r : List Binary64} {s : ℝ} (s0 : 0 ≤ s) (h : ErOK r (ecB.getD (n % 8) (0, 0, 0, 0)) s) :
    29 / 100 ≤ erfcx s * (3 + s) / 2 ∧ |val (r.getD 0 (SL.word 0))| ≤ 1 / 2 ^ 49 * (29 / 100) := by
  have key : ∀ m < 8, (ecB.getD m (0, 0, 0, 0)).2.2.1 * 2 ^ 49 * 100 ≤ 29 * 2 ^ 256 ∧
      291 * 2 ^ 256 ≤ 1000 * (ecB.getD m (0, 0, 0, 0)).2.1 ∧ (ecB.getD m (0, 0, 0, 0)).2.2.2 * 2 ^ 50 * 100 ≤ 29 * 2 ^ 256 := by decide +kernel
  have k := key (n % 8) (Nat.mod_lt _ (by norm_num))
  generalize ecB.getD (n % 8) (0, 0, 0, 0) = B at *
  obtain ⟨-, -, -, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3⟩ := k
  have k1' : (B.2.2.1 : ℝ) * 2 ^ 49 * 100 ≤ 29 * 2 ^ 256 := by exact_mod_cast k1
  have k2' : (291 : ℝ) * 2 ^ 256 ≤ 1000 * B.2.1 := by exact_mod_cast k2
  have k3' : (B.2.2.2 : ℝ) * 2 ^ 50 * 100 ≤ 29 * 2 ^ 256 := by exact_mod_cast k3
  have b1 : (B.2.2.1 : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 49 * (29 / 100) := by rw [div_le_iff₀ (by positivity)]; linarith only [k1']
  have b2 : (291 : ℝ) / 1000 ≤ B.2.1 / 2 ^ 256 := by rw [le_div_iff₀ (by positivity)]; linarith only [k2']
  have b3 : (B.2.2.2 : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 50 * (29 / 100) := by rw [div_le_iff₀ (by positivity)]; linarith only [k3']
  have q0 : 0 ≤ erfcx s * (3 + s) / 2 := by have := (erfcx_pos s).le; positivity
  generalize erfcx s * (3 + s) / 2 = q at *
  generalize val (r.getD 2 (SL.word 0)) = hi at *
  generalize val (r.getD 0 (SL.word 0)) = lo at *
  refine ⟨?_, h3.trans b1⟩
  have t : |hi| ≤ |hi + lo - q| + |lo| + |q| := by
    have := abs_add_le (hi + lo - q - lo) q; have t2 := abs_sub (hi + lo - q) lo
    rw [show hi + lo - q - lo + q = hi by ring] at this; linarith only [this, t2]
  rw [abs_of_nonneg q0] at t
  have n : (1 : ℝ) / 2 ^ 49 * (29 / 100) + 1 / 2 ^ 50 * (29 / 100) ≤ 1 / 1000 := by norm_num
  linarith only [t, h2, h3, h4, b1, b2, b3, n]

end Mathri.Special.GammaInc
