/-
The rows of `Mathri.Special.BesselJV.RowCmp0`, … as one statement (`rows_at`), for `0 ≤ a ≤ 6`, `k ≤ 2a ≤ k + 1`; the bounds they give for `t^{±a}·J_a` and
`t^a·Y_a` (`RowAt.sizes`).
-/
module

public import Mathri.Special.BesselJV.SmallCmp
public import Mathri.Special.BesselJV.F32.Cells
import Mathri.Special.BesselJV.Refl
import Mathri.Special.BesselJV.RowCmp0
import Mathri.Special.BesselJV.RowCmp1
import Mathri.Special.BesselJV.RowCmp2
import Mathri.Special.BesselJV.RowCmp3
import Mathri.Special.BesselJV.RowCmp4
import Mathri.Special.BesselJV.RowCmp5
import Mathri.Special.BesselJV.RowCmp6
import Mathri.Special.BesselJV.RowCmp7
import Mathri.Special.BesselJV.RowCmp8
import Mathri.Special.BesselJV.RowCmp9
import Mathri.Special.BesselJV.RowCmp10
import Mathri.Special.BesselJV.RowCmp11

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN

theorem rows_at {k : ℕ} (hk : k < 12) {a x : ℝ} (k0 : 0 ≤ 2 * a - k) (k1 : 2 * a - k ≤ 1) (hx : 0 < x) (y0 : k = 0 → 137 / 5040 ≤ x ^ 2 / 4)
    (y1 : x ^ 2 / 4 ≤ ((k + 1) ^ 2 + 136) / 16) :
    RowAt ((k + 1) / 2) k (if k < 6 then 0 else 1) (if k < 6 then 43 else 70) (F32.nG (if k < 6 then 0 else 1)) (F32.nH k) ((if k < 6 then 6 else 1) / 2 ^ 44)
      ((F32.hB k : ℝ) / 2 ^ 44) (19 / 20 / 2 ^ 25) (a - ((k + 1) / 2 : ℕ)) x := by
  have p : 0 ≤ x ^ 2 / 4 := by positivity
  have ev : ∀ {m k : ℕ} {gi gd : ℕ} {NG NH : List (List ℤ)} {bG bH ε bG' bH' ε' : ℝ} {μ μ' : ℝ}, RowAt m k gi gd NG NH bG bH ε μ x → bG = bG' → bH = bH' → ε = ε' → μ = μ' →
      RowAt m k gi gd NG NH bG' bH' ε' μ' x := by rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h rfl rfl rfl rfl; exact h
  interval_cases k
  · exact ev (RowCmp0.out (s := 2 * a) (by push_cast at k0; linarith only [k0]) (by push_cast at k1; linarith only [k1]) hx (y0 rfl) (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp1.out (s := 2 - 2 * a) (by push_cast at k1; linarith only [k1]) (by push_cast at k0; linarith only [k0]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp2.out (s := 2 * a - 2) (by push_cast at k0; linarith only [k0]) (by push_cast at k1; linarith only [k1]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp3.out (s := 4 - 2 * a) (by push_cast at k1; linarith only [k1]) (by push_cast at k0; linarith only [k0]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp4.out (s := 2 * a - 4) (by push_cast at k0; linarith only [k0]) (by push_cast at k1; linarith only [k1]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp5.out (s := 6 - 2 * a) (by push_cast at k1; linarith only [k1]) (by push_cast at k0; linarith only [k0]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp6.out (s := 2 * a - 6) (by push_cast at k0; linarith only [k0]) (by push_cast at k1; linarith only [k1]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp7.out (s := 8 - 2 * a) (by push_cast at k1; linarith only [k1]) (by push_cast at k0; linarith only [k0]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp8.out (s := 2 * a - 8) (by push_cast at k0; linarith only [k0]) (by push_cast at k1; linarith only [k1]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp9.out (s := 10 - 2 * a) (by push_cast at k1; linarith only [k1]) (by push_cast at k0; linarith only [k0]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp10.out (s := 2 * a - 10) (by push_cast at k0; linarith only [k0]) (by push_cast at k1; linarith only [k1]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)
  · exact ev (RowCmp11.out (s := 12 - 2 * a) (by push_cast at k1; linarith only [k1]) (by push_cast at k0; linarith only [k0]) hx p (by push_cast at y1; linarith only [y1]))
      (by norm_num) (by norm_num [F32.hB]) (by norm_num) (by push_cast; ring)

theorem hB_ge : ∀ k < 12, 1 ≤ F32.hB k := by decide

/-- What `RowAt` says, for the order `a`, with bounds of all its numbers. -/
theorem rows_out {k : ℕ} (hk : k < 12) {a x : ℝ} (k0 : 0 ≤ 2 * a - k) (k1 : 2 * a - k ≤ 1) (hx : 0 < x) (y0 : k = 0 → 137 / 5040 ≤ x ^ 2 / 4)
    (y1 : x ^ 2 / 4 ≤ ((k + 1) ^ 2 + 136) / 16) {i : ℕ} (hi : i = if k < 6 then 0 else 1) :
    ∃ mJ mY Q dG dH bJ bY : ℝ, 0 < mJ ∧ mJ ≤ 2 ^ 20 ∧ 0 < mY ∧ mY ≤ 2 ^ 20 ∧ 1 / 16 ≤ Q ∧ Q ≤ 2 ^ 50 ∧ 0 ≤ dG ∧ dG + (if k < 6 then 6 else 1) / 2 ^ 44 ≤ 1 ∧
      0 ≤ dH ∧ dH + (F32.hB k : ℝ) / 2 ^ 44 ≤ 1 ∧ bJ ≤ 2 * mJ ∧
      |jD a x| ≤ (x / 2) ^ a * mJ ∧ |(x / 2) ^ (-a) * jV a x| ≤ bJ ∧ (x / 2) ^ a * |yD a x| ≤ mY ∧ |(x / 2) ^ a * yV a x| ≤ bY ∧ bY ≤ 2 * mY ∧
      |((x / 2) ^ a) ^ 2 * (cC (a - ((k + 1) / 2 : ℕ)) * lam (a - ((k + 1) / 2 : ℕ)) (x / 2))| ≤ 31831 / 100000 * Q ∧
      ((x / 2) ^ a) ^ 2 * |lam (a - ((k + 1) / 2 : ℕ)) (x / 2)| ≤ Q ∧
      |ev2 (2 / 3 * a - (2 * i + 1)) (8 / (if k < 6 then 43 else 70) * (x ^ 2 / 4) - 1) (F32.nG i) / 2 ^ 120 - (x / 2) ^ (-a) * jV a x| ≤ dG ∧
      |ev2 (4 * a - (2 * k + 1)) (32 / ((k + 1) ^ 2 + 136) * (x ^ 2 / 4) - 1) (F32.nH k) / 2 ^ 120 +
        ((x / 2) ^ a) ^ 2 * (cC (a - ((k + 1) / 2 : ℕ)) * lam (a - ((k + 1) / 2 : ℕ)) (x / 2)) * ((x / 2) ^ (-a) * jV a x) - (x / 2) ^ a * yV a x| ≤ dH ∧
      15708 / 10000 * (mJ * (dH + F32.hB k / 2 ^ 44 + 31831 / 100000 * Q * (dG + (if k < 6 then 6 else 1) / 2 ^ 44) + 3 / 2 * Q * bJ / 2 ^ 33) +
        mY * (dG + (if k < 6 then 6 else 1) / 2 ^ 44) + 7 * (mJ * mY) / 2 ^ 35) ≤ 19 / 20 / 2 ^ 25 ∧
      15708 / 10000 * ((mJ + bJ) * (dH + F32.hB k / 2 ^ 44 + 31831 / 100000 * Q * (dG + (if k < 6 then 6 else 1) / 2 ^ 44) + 3 / 2 * Q * bJ / 2 ^ 33) +
        (mY + bY) * (dG + (if k < 6 then 6 else 1) / 2 ^ 44) + 21 * (mJ * mY) / 2 ^ 35) ≤ 2 * (19 / 20 / 2 ^ 25) := by
  obtain ⟨mJ, mY, Q, dG, dH, bJ, bY, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h10', h11, h12, h13, h14, h15, h16⟩ := (rows_at hk k0 k1 hx y0 y1).out
  have t0 := half_pos hx
  have T0 := Real.rpow_pos_of_pos t0 a
  have Ti : (x / 2) ^ (-a) = 1 / (x / 2) ^ a := by rw [Real.rpow_neg t0.le, one_div]
  have ea : (((k + 1) / 2 : ℕ) : ℝ) + (a - ((k + 1) / 2 : ℕ)) = a := by ring
  rw [jdh, ea] at h6
  rw [jh, ea] at h7 h13 h14
  rw [ydh, ea] at h9
  rw [yh, ea] at h10 h14
  rw [qh, ea, ← sq] at h11 h14
  rw [ea] at h12
  rw [← hi, show (((if k < 6 then 43 else 70 : ℕ)) : ℝ) = if k < 6 then 43 else 70 by split_ifs <;> norm_num] at h13
  have a0 : 0 ≤ a := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith only [this, k0]
  have w := wr_jv a0 hx
  -- `m_J·m_Y`
  have w' : 2 / Real.pi ≤ 4 * (mJ * mY) := by
    have e : (x / 2) ^ (-a) * jV a x * ((x / 2) ^ a * yD a x) - (x / 2) ^ a * yV a x * ((x / 2) ^ (-a) * jD a x) = 2 / Real.pi := by
      rw [Ti, ← w]; field_simp
    have p1 := mul_le_mul (h7.trans h8) h9 (abs_nonneg _) (by linarith only [h1])
    have p2 := mul_le_mul (h10.trans h10') h6 (abs_nonneg _) (by linarith only [h2])
    rw [← abs_mul] at p1 p2
    have := (le_abs_self _).trans (abs_sub ((x / 2) ^ (-a) * jV a x * ((x / 2) ^ a * yD a x)) ((x / 2) ^ a * yV a x * ((x / 2) ^ (-a) * jD a x)))
    rw [e] at this; linarith only [this, p1, p2]
  have pr : 1 / 8 ≤ mJ * mY := by
    have : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [Real.pi_lt_four]
    linarith only [this, w']
  have mp : 0 < mJ := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at pr; norm_num at pr
  have mp' : 0 < mY := by
    rcases h2.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at pr; norm_num at pr
  have bJ0 := (abs_nonneg _).trans h7
  have Qp : 0 < Q := lt_of_lt_of_le (by norm_num) h3
  have hb : (1 : ℝ) ≤ F32.hB k := by exact_mod_cast hB_ge k hk
  have gb : (1 : ℝ) ≤ (if k < 6 then 6 else 1) := by split_ifs <;> norm_num
  set g := dG + (if k < 6 then (6 : ℝ) else 1) / 2 ^ 44 with hg
  set h := dH + (F32.hB k : ℝ) / 2 ^ 44 with hh
  have g0 : 1 / 2 ^ 44 ≤ g := by have := div_le_div_of_nonneg_right gb (by positivity : (0 : ℝ) ≤ 2 ^ 44); linarith only [this, h4, hg]
  have h0 : 1 / 2 ^ 44 ≤ h := by have := div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2 ^ 44); linarith only [this, h5, hh]
  have gp : 0 < g := lt_of_lt_of_le (by positivity) g0
  have hp : 0 < h := lt_of_lt_of_le (by positivity) h0
  have n1 : 0 ≤ mJ * h := by positivity
  have n2 : 0 ≤ mJ * (Q * g) := by positivity
  have n3 : 0 ≤ mJ * (Q * bJ) := by positivity
  have n4 : 0 ≤ mY * g := by positivity
  have n5 : 0 ≤ mJ * mY := by positivity
  have s1 : mJ * h ≤ 2 / 10 ^ 8 := by norm_num at h15; linarith only [h15, n1, n2, n3, n4, n5]
  have s2 : mJ * (Q * g) ≤ 6 / 10 ^ 8 := by norm_num at h15; linarith only [h15, n1, n2, n3, n4, n5]
  have s3 : mY * g ≤ 2 / 10 ^ 8 := by norm_num at h15; linarith only [h15, n1, n2, n3, n4, n5]
  have mj : mJ ≤ 2 ^ 20 := by have := mul_le_mul_of_nonneg_left h0 mp.le; norm_num at this ⊢; linarith only [this, s1]
  have my : mY ≤ 2 ^ 20 := by have := mul_le_mul_of_nonneg_left g0 mp'.le; norm_num at this ⊢; linarith only [this, s3]
  have mj' : 1 / 2 ^ 23 ≤ mJ := by have := mul_le_mul_of_nonneg_left my mp.le; norm_num at this ⊢; linarith only [this, pr]
  have my' : 1 / 2 ^ 23 ≤ mY := by have := mul_le_mul_of_nonneg_right mj mp'.le; norm_num at this ⊢; linarith only [this, pr]
  refine ⟨mJ, mY, Q, dG, dH, bJ, bY, mp, mj, mp', my, h3, ?_, h4, ?_, h5, ?_, h8, ?_, h7, ?_, h10, h10', h11, ?_, h13, h14, h15, h16⟩
  · have a := mul_le_mul mj' (mul_le_mul_of_nonneg_left g0 Qp.le) (by positivity) mp.le
    norm_num at a ⊢; linarith only [a, s2]
  · have := mul_le_mul_of_nonneg_right my' gp.le; norm_num at this; linarith only [this, s3, hg]
  · have := mul_le_mul_of_nonneg_right mj' hp.le; norm_num at this; linarith only [this, s1, hh]
  · rw [Ti, abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div, div_le_iff₀ T0, mul_comm] at h6; exact h6
  · rw [abs_mul, abs_of_pos T0] at h9; exact h9
  · rw [← sq, abs_mul, abs_of_pos (by positivity)] at h12; exact h12

end Mathri.Special.BesselJV
