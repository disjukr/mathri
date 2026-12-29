/-
The rounding error of `x^n` in the rows of `J_n` and `Y_n` (`pwF_ok`).
-/
module

public import Mathri.Special.BesselN.F32.Rows
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `a` is near `A ≥ 0`: `k` units of `2^-53` relatively, and `2^-m`. -/
structure Pw (a : Binary64) (A : ℝ) (k : ℝ) (m : ℕ) : Prop where
  fin : Fin64 a
  nn : 0 ≤ A
  err : |val a - A| ≤ k / 2 ^ 53 * A + 1 / 2 ^ m

theorem Pw.exact {a : Binary64} (fa : Fin64 a) (h : 0 ≤ val a) {k : ℝ} (hk : 0 ≤ k) (m : ℕ) : Pw a (val a) k m :=
  ⟨fa, h, by rw [sub_self, abs_zero]; positivity⟩

theorem Pw.mono {a : Binary64} {A k k' : ℝ} {m m' : ℕ} (h : Pw a A k m) (hk : k ≤ k') (hm : m' ≤ m) : Pw a A k' m' := by
  refine ⟨h.fin, h.nn, h.err.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk (by positivity)) h.nn
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)

private theorem mul_real {a b A B ea eb d : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hA : A ≤ 2 ^ 52) (hB : B ≤ 2 ^ 52) (ea0 : 0 ≤ ea) (eb0 : 0 ≤ eb)
    (ea1 : ea ≤ 1 / 2 ^ 48) (eb1 : eb ≤ 1 / 2 ^ 48) (d0 : 0 ≤ d) (d1 : d ≤ 1)
    (ha : |a - A| ≤ ea * A + d) (hb : |b - B| ≤ eb * B + d) :
    |a * b - A * B| ≤ (ea + eb + 1 / 2 ^ 96) * (A * B) + 2 ^ 55 * d := by
  have h1 : |b| ≤ B + (eb * B + d) := by have := abs_le_of_sub hb; rwa [abs_of_nonneg B0] at this
  have h2 := mul_le_mul ha h1 (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hb A0
  have t := abs_add_le ((a - A) * b) (A * (b - B))
  rw [abs_mul, abs_mul, abs_of_nonneg A0, show (a - A) * b + A * (b - B) = a * b - A * B by ring] at t
  have p := mul_nonneg A0 B0
  have k1 : ea * eb ≤ 1 / 2 ^ 96 := (mul_le_mul ea1 eb1 eb0 (by positivity)).trans (by norm_num)
  have k2 := mul_le_mul_of_nonneg_right k1 p
  have k3 : A * d ≤ 2 ^ 52 * d := mul_le_mul_of_nonneg_right hA d0
  have k4 : B * d ≤ 2 ^ 52 * d := mul_le_mul_of_nonneg_right hB d0
  have k5 : eb * (B * d) ≤ 1 * (B * d) := mul_le_mul_of_nonneg_right (eb1.trans (by norm_num)) (by positivity)
  have k6 : ea * (A * d) ≤ 1 * (A * d) := mul_le_mul_of_nonneg_right (ea1.trans (by norm_num)) (by positivity)
  have k7 : d * d ≤ 1 * d := mul_le_mul_of_nonneg_right d1 d0
  calc _ ≤ (ea * A + d) * (B + (eb * B + d)) + A * (eb * B + d) := by linarith only [t, h2, h3]
    _ = (ea + eb) * (A * B) + ea * eb * (A * B) + B * d + eb * (B * d) + ea * (A * d) + d * d + A * d := by ring
    _ ≤ _ := by linarith only [k2, k3, k4, k5, k6, k7, d0]

/-- A product. -/
theorem Pw.mul {a b : Binary64} {A B ka kb : ℝ} {m : ℕ} (ha : Pw a A ka m) (hb : Pw b B kb m) (hA : A ≤ 2 ^ 52) (hB : B ≤ 2 ^ 52)
    (ka0 : 0 ≤ ka) (kb0 : 0 ≤ kb) (ka1 : ka ≤ 16) (kb1 : kb ≤ 16) (m0 : 60 ≤ m) (m1 : m ≤ 1000) :
    Pw (a * b) (A * B) (ka + kb + 2) (m - 60) := by
  have e1 : ∀ {k : ℝ}, k ≤ 16 → k / 2 ^ 53 ≤ 1 / 2 ^ 48 := fun {k} h => by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [h]
  have d1 : (1 : ℝ) / 2 ^ m ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h := mul_real ha.nn hb.nn hA hB (by positivity) (by positivity) (e1 ka1) (e1 kb1) (by positivity) d1 ha.err hb.err
  have p := mul_nonneg ha.nn hb.nn
  have p1 : A * B ≤ 2 ^ 104 := (mul_le_mul hA hB hb.nn (by positivity)).trans (by norm_num)
  have a1 := abs_le_of_sub h
  rw [abs_of_nonneg p] at a1
  have k1 : (ka / 2 ^ 53 + kb / 2 ^ 53 + 1 / 2 ^ 96) * (A * B) ≤ 1 / 2 ^ 46 * (A * B) :=
    mul_le_mul_of_nonneg_right (by have := e1 ka1; have := e1 kb1; norm_num at *; linarith) p
  have a2 : |val a * val b| ≤ 2 ^ 105 := by
    norm_num at a1 k1 p1 d1 ⊢; linarith only [a1, k1, p1, d1]
  have f := mul_fin ha.fin hb.fin (a2.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have r := roundAt_err (val a * val b)
  rw [← mul_val f, u_val] at r
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  refine ⟨f, p, ?_⟩
  have t := abs_sub_le (val (a * b)) (val a * val b) (A * B)
  have dm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ m := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) m1)
  have ds : (1 : ℝ) / 2 ^ (m - 60) = 2 ^ 60 * (1 / 2 ^ m) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le m0
    rw [Nat.add_sub_cancel_left, pow_add]; field_simp
  rw [ds]
  have d0 : (0 : ℝ) < 1 / 2 ^ m := by positivity
  generalize (1 : ℝ) / 2 ^ m = d at *
  generalize A * B = C at *
  rw [show (ka / 2 ^ 53 + kb / 2 ^ 53 + 1 / 2 ^ 96) * C = (ka + kb) / 2 ^ 53 * C + 1 / 2 ^ 96 * C by ring] at h a1 k1
  rw [show (ka + kb + 2) / 2 ^ 53 * C = (ka + kb) / 2 ^ 53 * C + 2 / 2 ^ 53 * C by ring]
  generalize (ka + kb) / 2 ^ 53 * C = E at *
  generalize (1 : ℝ) / 2 ^ 1000 = z at *
  generalize η = e0 at *
  norm_num at t r h a1 k1 ⊢
  linarith only [t, r, h, a1, k1, dm, hη, d0, p]

theorem one_spec : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem sel_ok (m : BitVec 32) {a : Binary64} {A k : ℝ} {j : ℕ} (h : Pw a A k j) (k0 : 0 ≤ k) :
    Pw (selF m a) (if m = 0#32 then 1 else A) k j := by
  unfold selF
  split_ifs
  · have := Pw.exact one_spec.1 (by rw [one_spec.2]; norm_num) k0 j
    rwa [one_spec.2] at this
  · exact h

private theorem sel_le (m : BitVec 32) {A B : ℝ} (h : A ≤ B) (h1 : 1 ≤ B) : (if m = 0#32 then 1 else A) ≤ B := by
  split_ifs; exacts [h1, h]

private theorem pow_bits (X : ℝ) {n : BitVec 32} (hn : n.toNat < 16) : X ^ n.toNat =
    (if n &&& 1#32 = 0#32 then 1 else X) * (if n &&& 2#32 = 0#32 then 1 else X ^ 2) *
      ((if n &&& 4#32 = 0#32 then 1 else X ^ (2 + 2)) * (if n &&& 8#32 = 0#32 then 1 else X ^ (2 + 2 + (2 + 2)))) := by
  obtain ⟨j, hj, rfl⟩ : ∃ j < 16, n = BitVec.ofNat 32 j := ⟨n.toNat, hn, by simp⟩
  interval_cases j <;> simp (decide := true) only [ite_true, ite_false, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] <;> ring

theorem pwF_ok {n : BitVec 32} (hn : n.toNat < 16) {x y : Binary64} (fx : Fin64 x) (x0 : 0 ≤ val x) (x1 : val x ≤ 20)
    (fy : Fin64 y) (vy : val y = val x ^ 2) : Pw (pwF n x y) (val x ^ n.toNat) 14 690 := by
  have b : ∀ j, val x ^ j ≤ 20 ^ j := fun j => pow_le_pow_left₀ x0 x1 j
  have py : Pw y (val x ^ 2) 0 1000 := by have := Pw.exact fy (by rw [vy]; positivity) le_rfl 1000; rwa [vy] at this
  have b2 := b 2; have b4 := b 4; have b8 := b 8
  have p2 := py.mul py (b2.trans (by norm_num)) (b2.trans (by norm_num)) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
  rw [← pow_add] at p2
  have p4 := p2.mul p2 (b4.trans (by norm_num)) (b4.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [← pow_add] at p4
  have q1 := (sel_ok (n &&& 1#32) (Pw.exact fx x0 le_rfl 1000) le_rfl).mul (sel_ok (n &&& 2#32) py le_rfl)
    (sel_le _ (x1.trans (by norm_num)) (by norm_num)) (sel_le _ (b2.trans (by norm_num)) (by norm_num)) le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) le_rfl
  have q2 := (sel_ok (n &&& 4#32) (p2.mono (k' := 2) (by norm_num) (by norm_num : 880 ≤ _)) (by norm_num)).mul
    (sel_ok (n &&& 8#32) (p4.mono (k' := 6) (by norm_num) (by norm_num : 880 ≤ _)) (by norm_num))
    (sel_le _ (b4.trans (by norm_num)) (by norm_num)) (sel_le _ (b8.trans (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m1 : ∀ {A B C D : ℝ}, 0 ≤ A → 0 ≤ B → A ≤ C → B ≤ D → C * D ≤ 2 ^ 52 → A * B ≤ 2 ^ 52 := fun a0 b0 h1 h2 h =>
    (mul_le_mul h1 h2 b0 (a0.trans h1)).trans h
  have nn : ∀ (m : BitVec 32) {A : ℝ}, 0 ≤ A → 0 ≤ (if m = 0#32 then 1 else A) := fun m A h => by split_ifs; exacts [zero_le_one, h]
  have q := (q1.mono (k' := 2) (by norm_num) (by norm_num : 820 ≤ _)).mul (q2.mono (k' := 10) (by norm_num) (by norm_num : 820 ≤ _))
    (m1 (nn _ x0) (nn _ (by positivity)) (sel_le _ x1 (by norm_num)) (sel_le _ b2 (by norm_num)) (by norm_num))
    (m1 (nn _ (by positivity)) (nn _ (by positivity)) (sel_le _ b4 (by norm_num)) (sel_le _ b8 (by norm_num)) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q := q.mono (k' := 14) (by norm_num) (by norm_num : 690 ≤ _)
  rw [pow_bits (val x) hn]; exact q

end Mathri.Special.BesselN.F32
