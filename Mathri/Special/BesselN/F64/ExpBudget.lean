/-
The sum of the errors of the program below the transition against the promise, in real numbers. `comb`: the total of the terms, relative to the value;
`budJ`, `budY`: it is below `0.99·κ·r` units, `κ·r` a lower bound of `|x·f'/f|`, for every order from 16 on.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

/-- `A` the sum of the program, `a` its amplitude, `V` the value over the power of two: the errors of the amplitude (3.58 units), of the last sum (a quarter), of the series
(`e + 5r/16`), of the exponent (`z`) and of the formula (`δ`). -/
theorem comb {A a V s G T d Ev P er e r z δ κ : ℝ} (hs : |s| = 1) (G0 : 0 < G) (T0 : 0 < T) (hd : |d| ≤ 58 / 10000) (r0 : 0 < r) (e0 : 0 ≤ e)
    (z0 : 0 ≤ z) (z1 : z ≤ 2 ^ 25) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 3) (ha : |a - s * G| ≤ 358 / 100 / 2 ^ 53 * G) (hA : |A - a * T * (Real.exp d * (1 + Ev))| ≤ 1 / 4 / 2 ^ 53 * (|a| * T))
    (hP : |P - 1| ≤ 1 / 32) (hE : |1 + Ev - P| ≤ (e + 5 / 16 * r) / 2 ^ 53) (her : |er| ≤ z / 2 ^ 53)
    (hV : |V - s * (G * T * Real.exp d * Real.exp er * P)| ≤ δ / 2 ^ 53 * (G * T * Real.exp d * Real.exp er * P))
    (H : 3841 / 1000 + 10324 / 10000 * e + 3227 / 10000 * r + 10001 / 10000 * z + 10001 / 10000 * δ ≤ 9899 / 10000 * (κ * r)) : |A - V| ≤ 99 / 100 * (1 / 2 ^ 53 * (κ * r * |V|)) := by
  have hP' := abs_le.1 hP
  have P0 : 31 / 32 ≤ P := by linarith only [hP'.1]
  have hd' := abs_le.1 hd
  have D0 := Real.exp_pos d
  have D1 : 994 / 1000 ≤ Real.exp d := by linarith only [Real.add_one_le_exp d, hd'.1]
  obtain ⟨D, hD⟩ : ∃ D, D = Real.exp d := ⟨_, rfl⟩
  rw [← hD] at hA hV D0 D1
  -- the factor `Q` of the exponent
  have er1 : |er| ≤ 1 := her.trans (by linarith only [z1])
  have hQ : |Real.exp er - 1| ≤ 10001 / 10000 * z / 2 ^ 53 := by
    have h := Real.abs_exp_sub_one_sub_id_le er1
    have a := abs_add_le (Real.exp er - 1 - er) er
    rw [sub_add_cancel] at a
    have b : er ^ 2 ≤ |er| * (1 / 10000) := by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left (her.trans (by linarith only [z1])) (abs_nonneg _)
    linarith only [h, a, b, her]
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = Real.exp er := ⟨_, rfl⟩
  rw [← hQe] at hQ hV
  have hQ' := abs_le.1 hQ
  obtain ⟨M, hM⟩ : ∃ M, M = G * T * D := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have hV : |V - s * (M * Q * P)| ≤ δ / 2 ^ 53 * (M * Q * P) := by rw [hM]; exact hV
  have P1 : P ≤ 33 / 32 := by linarith only [hP'.2]
  -- the amplitude and the last sum
  have TD : 0 < T * D := mul_pos T0 D0
  have h1 : |a * T * (D * (1 + Ev)) - s * (M * P)| ≤ M * ((358 / 100 * P + 10001 / 10000 * (e + 5 / 16 * r)) / 2 ^ 53) := by
    have k1 : |(a - s * G) * (1 + Ev)| ≤ 358 / 100 / 2 ^ 53 * G * (P + (e + 5 / 16 * r) / 2 ^ 53) := by
      rw [abs_mul]
      refine mul_le_mul ha ?_ (abs_nonneg _) (by positivity)
      have := abs_add_le (1 + Ev - P) P
      rw [sub_add_cancel, abs_of_pos (by linarith only [P0] : 0 < P)] at this
      linarith only [this, hE]
    have k2 : |s * G * (1 + Ev - P)| ≤ G * ((e + 5 / 16 * r) / 2 ^ 53) := by rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos G0]; exact mul_le_mul_of_nonneg_left hE G0.le
    have k3 := abs_add_le ((a - s * G) * (1 + Ev)) (s * G * (1 + Ev - P))
    rw [show a * T * (D * (1 + Ev)) - s * (M * P) = (T * D) * ((a - s * G) * (1 + Ev) + s * G * (1 + Ev - P)) by rw [hM]; ring, abs_mul, abs_of_pos TD,
      show M = (T * D) * G by rw [hM]; ring, mul_assoc (T * D)]
    refine mul_le_mul_of_nonneg_left (k3.trans ((add_le_add k1 k2).trans ?_)) TD.le
    have := mul_nonneg G0.le (by positivity : 0 ≤ e + 5 / 16 * r)
    linarith only [this]
  have h2 : |A - a * T * (D * (1 + Ev))| ≤ M * (2516 / 10000 / 2 ^ 53) := by
    refine hA.trans ?_
    have a1 : |a| ≤ G * (1 + 1 / 2 ^ 50) := by
      have := abs_add_le (a - s * G) (s * G)
      rw [sub_add_cancel, abs_mul, hs, one_mul, abs_of_pos G0] at this
      linarith only [this, ha, G0]
    have a2 := mul_le_mul_of_nonneg_right a1 T0.le
    have a3 := mul_le_mul_of_nonneg_left D1 (mul_pos G0 T0).le
    rw [hM]; linarith only [a2, a3, mul_pos G0 T0]
  -- the exponent and the formula
  have MP : 0 < M * P := mul_pos M0 (by linarith only [P0])
  obtain ⟨m, hm⟩ : ∃ m, m = M * P := ⟨_, rfl⟩
  rw [← hm] at MP
  have hV : |V - s * (m * Q)| ≤ δ / 2 ^ 53 * (m * Q) := by rw [hm, show M * P * Q = M * Q * P by ring]; exact hV
  have Q1 : |Q - 1| ≤ 1 / 2 ^ 27 := hQ.trans (by linarith only [z1])
  have Q1' := abs_le.1 Q1
  have h3 : |s * (m * Q) - s * m| ≤ m * (10001 / 10000 * z / 2 ^ 53) := by
    rw [← mul_sub, abs_mul, hs, one_mul, show m * Q - m = m * (Q - 1) by ring, abs_mul, abs_of_pos MP]; exact mul_le_mul_of_nonneg_left hQ MP.le
  have mQ : m * Q ≤ m * (1 + 1 / 2 ^ 27) := mul_le_mul_of_nonneg_left (by linarith only [Q1'.2]) MP.le
  have h4 : |V - s * (m * Q)| ≤ m * (10001 / 10000 * δ / 2 ^ 53) := by
    refine hV.trans ((mul_le_mul_of_nonneg_left mQ (by positivity)).trans ?_)
    have := mul_nonneg MP.le δ0
    linarith only [this]
  have mM : ∀ {c : ℝ}, 0 ≤ c → M * c ≤ m * (32 / 31 * c) := fun {c} hc => by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P0 M0.le) hc
    rw [hm]; linarith only [this]
  have h1' : M * ((358 / 100 * P + 10001 / 10000 * (e + 5 / 16 * r)) / 2 ^ 53) ≤ m * (358 / 100 / 2 ^ 53 + 32 / 31 * (10001 / 10000 * (e + 5 / 16 * r) / 2 ^ 53)) := by
    have := mM (c := 10001 / 10000 * (e + 5 / 16 * r) / 2 ^ 53) (by positivity)
    rw [mul_add m, show m * (358 / 100 / 2 ^ 53) = M * (358 / 100 * P / 2 ^ 53) by rw [hm]; ring]; linarith only [this]
  have S := abs_add_le (A - a * T * (D * (1 + Ev))) (a * T * (D * (1 + Ev)) - s * (M * P))
  have S2 := abs_add_le (A - a * T * (D * (1 + Ev)) + (a * T * (D * (1 + Ev)) - s * (M * P))) (-(s * (m * Q) - s * m) + -(V - s * (m * Q)))
  have S3 := abs_add_le (-(s * (m * Q) - s * m)) (-(V - s * (m * Q)))
  rw [abs_neg, abs_neg] at S3
  rw [← hm, show A - a * T * (D * (1 + Ev)) + (a * T * (D * (1 + Ev)) - s * m) + (-(s * (m * Q) - s * m) + -(V - s * (m * Q))) = A - V by ring] at S2
  rw [← hm] at S h1
  have tot : |A - V| ≤ m * ((3841 / 1000 + 10324 / 10000 * e + 3227 / 10000 * r + 10001 / 10000 * z + 10001 / 10000 * δ) / 2 ^ 53) := by
    have := mul_nonneg MP.le e0; have := mul_nonneg MP.le r0.le
    linarith only [S, S2, S3, h1, h1', h2, h3, h4, mM (c := 2516 / 10000 / 2 ^ 53) (by norm_num), MP, mul_nonneg MP.le e0, mul_nonneg MP.le r0.le]
  -- the value from below
  have low : m * (1 - 1 / 2 ^ 26) ≤ |V| := by
    have a := abs_sub_abs_le_abs_sub (s * (m * Q)) V
    rw [abs_sub_comm, abs_mul s, hs, one_mul, abs_of_pos (mul_pos MP (by linarith only [Q1'.1]))] at a
    have b := mul_le_mul_of_nonneg_left (by linarith only [Q1'.1] : 1 - 1 / 2 ^ 27 ≤ Q) MP.le
    have c := mul_le_mul_of_nonneg_left δ1 MP.le
    linarith only [a, b, c, h4, MP]
  have kr : 0 ≤ κ * r := by linarith only [H, e0, r0, z0, δ0]
  have f1 := mul_le_mul_of_nonneg_left H MP.le
  have f2 := mul_le_mul_of_nonneg_left low kr
  have f3 := mul_nonneg MP.le kr
  linarith only [tot, f1, f2, f3]

/-- The exponent's error in terms of `η` and `r`. -/
noncomputable def zE (η r : ℝ) : ℝ := 404 / 100000 * (η + r) + 31 / 1000

theorem budJ {r η : ℝ} (r0 : 69 / 5 ≤ r) (h : η ≤ 760) :
    3841 / 1000 + 10324 / 10000 * (28 / 100) + 3227 / 10000 * r + 10001 / 10000 * zE η r + 10001 / 10000 * (1 / 32) ≤ 9899 / 10000 * (1 * r) := by
  rw [zE]; linarith only [r0, h]

theorem budY {r η e : ℝ} (r0 : 69 / 5 ≤ r) (h : η ≤ 725) (h' : r ≤ 159 / 10 → η ≤ 290) (he : e ≤ 46 / 100 ∨ 229 / 10 ≤ r ∧ e ≤ 4) :
    3841 / 1000 + 10324 / 10000 * e + 3227 / 10000 * r + 10001 / 10000 * zE η r + 10001 / 10000 * (201 / 100) ≤ 9899 / 10000 * (93 / 100 * r) := by
  rw [zE]
  rcases he with he | ⟨h1, he⟩
  · rcases le_total r (159 / 10) with c | c
    · linarith only [r0, h' c, he]
    · linarith only [c, h, he]
  · linarith only [h1, h, he]

/-- `r ≥ 13.8` from the region and `n ≥ 16`. -/
theorem r_ge {n r : ℝ} (hn : 16 ≤ n) (r0 : 0 < r) (h : n ^ 6 * 510 < (r ^ 2) ^ 3 * (5 * r ^ 2 + n ^ 2)) : 69 / 5 ≤ r := by
  by_contra c
  have c := not_le.1 c
  have a : r ^ 2 ≤ 19044 / 100 := (pow_le_pow_left₀ r0.le c.le 2).trans (by norm_num)
  have N : 256 ≤ n ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 2)
  have b := pow_le_pow_left₀ (by positivity) a 3
  have d := mul_le_mul b (by linarith only [a] : 5 * r ^ 2 + n ^ 2 ≤ 9522 / 10 + n ^ 2) (by positivity) (by norm_num)
  rw [show n ^ 6 = n ^ 2 * (n ^ 2 * n ^ 2) by ring] at h
  have e := mul_le_mul N N (by norm_num) (by positivity)
  have f := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ n ^ 2)
  norm_num at d f
  linarith only [h, d, f, N]

end Mathri.Special.BesselN.F64
