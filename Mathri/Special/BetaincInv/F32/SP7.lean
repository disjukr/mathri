/-
`r6F` for `b < 8`: `Π_{1≤i≤7} (1 + a/(b+i)) - 1`, all its terms positive (`r6_near`); with the factor for `i = 0` the product is `rhoP a b 8`.
-/
module

public import Mathri.Special.BetaincInv.F32.SFn
public import Mathri.Special.BetaincReg.SmallLow
import Mathri.Special.BetaincReg.F32.Loop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- `Π_{1≤i≤7} (1 + a/(b+i)) - 1`. -/
noncomputable def rho7 (a b : ℝ) : ℝ :=
  (1 + a / (b + 1)) * (1 + a / (b + 2)) * (1 + a / (b + 3)) * (1 + a / (b + 4)) * (1 + a / (b + 5)) * (1 + a / (b + 6)) * (1 + a / (b + 7)) - 1

theorem rhoP8 (a b : ℝ) : rhoP a b 8 = (1 + a / b) * (1 + rho7 a b) := by
  simp only [rhoP, rho7]; push_cast; rw [add_zero]; ring

private theorem fac {a b P c i : ℝ} (ha : 0 ≤ a) (a2 : a ≤ 2) (hb : 0 ≤ b) (hi : 0 < i) (c0 : 0 ≤ c) (P1 : 1 ≤ P) (P2 : P ≤ 1 + c * a) :
    1 ≤ P * (1 + a / (b + i)) ∧ P * (1 + a / (b + i)) ≤ 1 + (c + (1 + 2 * c) / i) * a := by
  have d0 : 0 ≤ a / (b + i) := by positivity
  have d1 : a / (b + i) ≤ a / i := div_le_div_of_nonneg_left ha hi (by linarith only [hb])
  refine ⟨one_le_mul_of_one_le_of_one_le P1 (by linarith only [d0]), ?_⟩
  refine (mul_le_mul P2 (by linarith only [d1] : 1 + a / (b + i) ≤ 1 + a / i) (by linarith only [d0]) (by positivity)).trans ?_
  have e : (1 + c * a) * (1 + a / i) = 1 + (c + (1 + c * a) / i) * a := by ring
  rw [e]
  have : (1 + c * a) / i ≤ (1 + 2 * c) / i := div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left a2 c0]) hi.le
  linarith only [mul_le_mul_of_nonneg_right this ha]

theorem rho7_bd {a b : ℝ} (ha : 0 ≤ a) (a2 : a ≤ 2) (hb : 0 ≤ b) : 0 ≤ rho7 a b ∧ rho7 a b ≤ 35 / 2 * a := by
  have h0 := fac (P := 1) (c := 0) (i := 1) ha a2 hb (by norm_num) le_rfl le_rfl (by linarith only [])
  have h1 := fac (i := 2) ha a2 hb (by norm_num) (by norm_num) h0.1 h0.2
  have h2 := fac (i := 3) ha a2 hb (by norm_num) (by norm_num) h1.1 h1.2
  have h3 := fac (i := 4) ha a2 hb (by norm_num) (by norm_num) h2.1 h2.2
  have h4 := fac (i := 5) ha a2 hb (by norm_num) (by norm_num) h3.1 h3.2
  have h5 := fac (i := 6) ha a2 hb (by norm_num) (by norm_num) h4.1 h4.2
  have h6 := fac (i := 7) ha a2 hb (by norm_num) (by norm_num) h5.1 h5.2
  rw [one_mul] at h6
  unfold rho7
  norm_num at h6 ⊢
  exact ⟨h6.1, by linarith only [h6.2]⟩

private theorem md {z : ℝ} (h1 : 1 ≤ z) (h2 : z ≤ 2 ^ 60) : Mid z := mid_ge h1 (h2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-- A sum and a product of terms at least 1. -/
private theorem ad {n i j : ℕ} {X Y : Binary64} {x y : ℝ} (hX : Nr n X x) (hY : Nr n Y y) (x0 : 0 ≤ x) (y1 : 1 ≤ y) (x2 : x ≤ 2 ^ i) (y2 : y ≤ 2 ^ j)
    (h : i + j ≤ 50) (hn : n ≤ 50) : Nr (n + 1) (X + Y) (x + y) := by
  have a1 : (2 : ℝ) ^ i ≤ 2 ^ 50 := pow_le_pow_right₀ (by norm_num) (by omega)
  have a2 : (2 : ℝ) ^ j ≤ 2 ^ 50 := pow_le_pow_right₀ (by norm_num) (by omega)
  exact Nr.add hX hY (md (by linarith only [x0, y1]) (by norm_num at a1 a2 ⊢; linarith only [a1, a2, x2, y2])) (by omega)

private theorem mu {n m i j : ℕ} {X Y : Binary64} {x y : ℝ} (hX : Nr n X x) (hY : Nr m Y y) (x1 : 1 ≤ x) (y1 : 1 ≤ y) (x2 : x ≤ 2 ^ i) (y2 : y ≤ 2 ^ j)
    (h : i + j ≤ 60) (hn : n + m ≤ 100) : Nr (n + m + 1) (X * Y) (x * y) ∧ 1 ≤ x * y ∧ x * y ≤ 2 ^ (i + j) := by
  have k1 := one_le_mul_of_one_le_of_one_le x1 y1
  have k2 : x * y ≤ 2 ^ (i + j) := by rw [pow_add]; exact mul_le_mul x2 y2 (by linarith only [y1]) (by positivity)
  exact ⟨hX.mul hY (md k1 (k2.trans (pow_le_pow_right₀ (by norm_num) h))) (by omega), k1, k2⟩

private theorem alg {a b1 b2 b3 b4 b5 b6 b7 : ℝ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3) (h4 : 1 ≤ b4) (h5 : 1 ≤ b5) (h6 : 1 ≤ b6) (h7 : 1 ≤ b7) :
    a * ((b2 * b3 + (a + (b2 + b3)) * (a + b1)) * (b4 * b5 * (b6 * b7) + a * ((a + (b4 + b5)) * (b6 * b7 + a * (a + (b6 + b7))) + b4 * b5 * (a + (b6 + b7)))) +
      b1 * (b2 * b3) * ((a + (b4 + b5)) * (b6 * b7 + a * (a + (b6 + b7))) + b4 * b5 * (a + (b6 + b7)))) / (b1 * (b2 * b3) * (b4 * b5 * (b6 * b7))) =
      (1 + a / b1) * (1 + a / b2) * (1 + a / b3) * (1 + a / b4) * (1 + a / b5) * (1 + a / b6) * (1 + a / b7) - 1 := by
  have e : ∀ {y : ℝ}, 1 ≤ y → 1 + a / y = (a + y) / y := fun {y} h => by rw [add_div, div_self (by linarith only [h])]; ring
  have p2 : (0 : ℝ) < b1 * (b2 * b3) * (b4 * b5 * (b6 * b7)) := by positivity
  rw [e h1, e h2, e h3, e h4, e h5, e h6, e h7, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    show b1 * b2 * b3 * b4 * b5 * b6 * b7 = b1 * (b2 * b3) * (b4 * b5 * (b6 * b7)) by ring, div_eq_iff p2.ne', sub_mul, div_mul_cancel₀ _ p2.ne']
  have t1 : (a + b1) * (a + b2) * (a + b3) = b1 * (b2 * b3) + a * (b2 * b3 + (a + (b2 + b3)) * (a + b1)) := by ring
  have t2 : (a + b4) * (a + b5) * ((a + b6) * (a + b7)) = b4 * b5 * (b6 * b7) + a * ((a + (b4 + b5)) * (b6 * b7 + a * (a + (b6 + b7))) + b4 * b5 * (a + (b6 + b7))) := by ring
  rw [show (a + b1) * (a + b2) * (a + b3) * (a + b4) * (a + b5) * (a + b6) * (a + b7) =
    ((a + b1) * (a + b2) * (a + b3)) * ((a + b4) * (a + b5) * ((a + b6) * (a + b7))) by ring, t1, t2]
  ring

/-- `p` and `s`. -/
private theorem p7_near {A B : Binary64} {a b : ℝ} (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (a0 : 1 / 2 ^ 149 ≤ a) (a2 : a ≤ 2) (b0 : 0 < b) (b8 : b ≤ 8) :
    ∃ p s : ℝ, Nr 13 (p7F A B).1 p ∧ Nr 21 (p7F A B).2 s ∧ (1 ≤ p ∧ p ≤ 2 ^ 30) ∧ (1 ≤ s ∧ s ≤ 2 ^ 40) ∧ a * s / p = rho7 a b := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have nA : Nr 0 A a := by have := Nr.exact hA.1 (by rw [hA.2]; exact ap.le) 0; rwa [hA.2] at this
  have nB : Nr 0 B b := by have := Nr.exact hB.1 (by rw [hB.2]; exact b0.le) 0; rwa [hB.2] at this
  have a4 : a ≤ 2 ^ 1 := by norm_num; exact a2
  have bi : ∀ i : ℕ, 1 ≤ i → i ≤ 7 → Nr 1 (B + cN i) (b + i) ∧ 1 ≤ b + i ∧ b + i ≤ 2 ^ 4 := fun i h1 h7 => by
    have k1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have k7 : (i : ℝ) ≤ 7 := by exact_mod_cast h7
    exact ⟨ad (i := 3) (j := 3) nB (cN_nr (by omega) 0) b0.le k1 (by norm_num; exact b8) (k7.trans (by norm_num)) (by norm_num) (by norm_num),
      by linarith only [k1, b0], by norm_num; linarith only [k7, b8]⟩
  -- the products and sums with `a` in front
  have am : ∀ {n j : ℕ} {Y : Binary64} {y : ℝ}, Nr n Y y → 1 ≤ y → y ≤ 2 ^ j → j ≤ 40 → n ≤ 40 → Nr (n + 1) (A * Y) (a * y) ∧ 0 ≤ a * y ∧ a * y ≤ 2 ^ (1 + j) :=
    fun {n j Y y} hY y1 y2 h hn => by
      have u : a * y ≤ 2 ^ (1 + j) := by rw [pow_add]; exact mul_le_mul a4 y2 (by linarith only [y1]) (by positivity)
      refine ⟨(nA.mul hY (mid_of (n := 149) (by norm_num) (a0.trans (le_mul_of_one_le_right ap.le y1))
        (u.trans (pow_le_pow_right₀ (by norm_num) (by omega)))) (by omega)).mono (by omega) le_rfl, mul_nonneg ap.le (by linarith only [y1]), u⟩
  have aa : ∀ {n j : ℕ} {Y : Binary64} {y : ℝ}, Nr n Y y → 1 ≤ y → y ≤ 2 ^ j → 1 ≤ j → j ≤ 40 → n ≤ 40 → Nr (n + 1) (A + Y) (a + y) ∧ 1 ≤ a + y ∧ a + y ≤ 2 ^ (j + 1) :=
    fun {n j Y y} hY y1 y2 h1 h hn => by
      refine ⟨ad (i := 1) (nA.mono (by omega) le_rfl) hY ap.le y1 a4 y2 (by omega) (by omega), by linarith only [y1, ap], ?_⟩
      have := a4.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1)
      rw [pow_succ]; linarith only [this, y2]
  have pr : ∀ {X Y : Binary64} {x y : ℝ}, Nr 1 X x → Nr 1 Y y → 1 ≤ x → 1 ≤ y → x ≤ 2 ^ 4 → y ≤ 2 ^ 4 →
      Nr 3 (A + (X + Y)) (a + (x + y)) ∧ 1 ≤ a + (x + y) ∧ a + (x + y) ≤ 2 ^ 6 := fun hX hY x1 y1 x2 y2 =>
    aa (j := 5) (ad hX hY (by linarith only [x1]) y1 x2 y2 (by norm_num) (by norm_num)) (by linarith only [x1, y1])
      (by norm_num at x2 y2 ⊢; linarith only [x2, y2]) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e1, l1, u1⟩ := bi 1 (by norm_num) (by norm_num)
  obtain ⟨e2, l2, u2⟩ := bi 2 (by norm_num) (by norm_num)
  obtain ⟨e3, l3, u3⟩ := bi 3 (by norm_num) (by norm_num)
  obtain ⟨e4, l4, u4⟩ := bi 4 (by norm_num) (by norm_num)
  obtain ⟨e5, l5, u5⟩ := bi 5 (by norm_num) (by norm_num)
  obtain ⟨e6, l6, u6⟩ := bi 6 (by norm_num) (by norm_num)
  obtain ⟨e7, l7, u7⟩ := bi 7 (by norm_num) (by norm_num)
  clear bi
  have R := alg (a := a) l1 l2 l3 l4 l5 l6 l7
  rw [show (1 + a / (b + (1 : ℕ))) * (1 + a / (b + (2 : ℕ))) * (1 + a / (b + (3 : ℕ))) * (1 + a / (b + (4 : ℕ))) * (1 + a / (b + (5 : ℕ))) * (1 + a / (b + (6 : ℕ))) *
    (1 + a / (b + (7 : ℕ))) - 1 = rho7 a b by unfold rho7; push_cast; rfl] at R
  have up : ∀ {x y : ℝ} {i j k : ℕ}, x ≤ 2 ^ i → y ≤ 2 ^ j → i < k → j < k → x + y ≤ 2 ^ k := fun {x y i j k} h1 h2 h3 h4 => by
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have a1 := h1.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : i ≤ l))
    have a2 := h2.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j ≤ l))
    rw [pow_succ]; linarith only [a1, a2]
  obtain ⟨P23, lp23, up23⟩ := mu e2 e3 l2 l3 u2 u3 (by norm_num) (by norm_num)
  obtain ⟨P45, lp45, up45⟩ := mu e4 e5 l4 l5 u4 u5 (by norm_num) (by norm_num)
  obtain ⟨P67, lp67, up67⟩ := mu e6 e7 l6 l7 u6 u7 (by norm_num) (by norm_num)
  obtain ⟨S23, ls23, us23⟩ := pr e2 e3 l2 l3 u2 u3
  obtain ⟨S45, ls45, us45⟩ := pr e4 e5 l4 l5 u4 u5
  obtain ⟨S67, ls67, us67⟩ := pr e6 e7 l6 l7 u6 u7
  obtain ⟨AB, lab, uab⟩ := aa e1 l1 u1 (by norm_num) (by norm_num) (by norm_num)
  -- three factors
  obtain ⟨PA, lpa, upa⟩ := mu e1 P23 l1 lp23 u1 up23 (by norm_num) (by norm_num)
  obtain ⟨Q1, lq1, uq1⟩ := mu S23 AB ls23 lab us23 uab (by norm_num) (by norm_num)
  have SA := ad (P23.mono (m := 6) (by norm_num) le_rfl) Q1 (by linarith only [lp23]) lq1 up23 uq1 (by norm_num) (by norm_num)
  have usa := up (k := 12) up23 uq1 (by norm_num) (by norm_num)
  -- four factors
  obtain ⟨PB, lpb, upb⟩ := mu P45 P67 lp45 lp67 up45 up67 (by norm_num) (by norm_num)
  obtain ⟨T1, lt1, ut1⟩ := am S67 ls67 us67 (by norm_num) (by norm_num)
  have T2 : Nr 5 ((B + cN 6) * (B + cN 7) + A * (A + (B + cN 6 + (B + cN 7)))) ((b + (6 : ℕ)) * (b + (7 : ℕ)) + a * (a + (b + (6 : ℕ) + (b + (7 : ℕ))))) :=
    Nr.add (P67.mono (m := 4) (by norm_num) le_rfl) T1 (md (by linarith only [lp67, lt1])
      ((up (k := 9) up67 ut1 (by norm_num) (by norm_num)).trans (by norm_num))) (by norm_num)
  obtain ⟨Q2, lq2, uq2⟩ := mu S45 T2 ls45 (by linarith only [lp67, lt1]) us45 (up (k := 9) up67 ut1 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  obtain ⟨Q3, lq3, uq3⟩ := mu P45 S67 lp45 ls67 up45 us67 (by norm_num) (by norm_num)
  have SB := ad Q2 (Q3.mono (m := 9) (by norm_num) le_rfl) (by linarith only [lq2]) lq3 uq2 uq3 (by norm_num) (by norm_num)
  have lsb := add_le_add lq2 (zero_le_one.trans lq3)
  rw [add_zero] at lsb
  have usb := up (k := 16) uq2 uq3 (by norm_num) (by norm_num)
  obtain ⟨T3, lt3, ut3⟩ := am SB lsb usb (by norm_num) (by norm_num)
  have T4 := Nr.add (PB.mono (m := 11) (by norm_num) le_rfl) T3 (md (by linarith only [lpb, lt3])
      ((up (k := 18) upb ut3 (by norm_num) (by norm_num)).trans (by norm_num))) (by norm_num)
  obtain ⟨Q4, lq4, uq4⟩ := mu SA T4 (by linarith only [lp23, lq1]) (by linarith only [lpb, lt3]) usa (up (k := 18) upb ut3 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  obtain ⟨Q5, lq5, uq5⟩ := mu PA SB lpa lsb upa usb (by norm_num) (by norm_num)
  have S := Nr.add Q4 (Q5.mono (m := 20) (by norm_num) le_rfl) (md (by linarith only [lq4, lq5])
    ((up (k := 31) uq4 uq5 (by norm_num) (by norm_num)).trans (by norm_num))) (by norm_num)
  obtain ⟨P, lp, upp⟩ := mu PA PB lpa lpb upa upb (by norm_num) (by norm_num)
  exact ⟨_, _, P, S, ⟨lp, upp.trans (by norm_num)⟩, ⟨by linarith only [lq4, lq5], (up (k := 31) uq4 uq5 (by norm_num) (by norm_num)).trans (by norm_num)⟩, R⟩

/-- **`r6`.** -/
theorem r6_near {A B : Binary64} {a b : ℝ} (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (a0 : 1 / 2 ^ 149 ≤ a) (a2 : a ≤ 2) (b0 : 0 < b) (b8 : b < 8) :
    Nr 36 (r6F A B) (rho7 a b) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have nA : Nr 0 A a := by have := Nr.exact hA.1 (by rw [hA.2]; exact ap.le) 0; rwa [hA.2] at this
  obtain ⟨f8, v8⟩ := cN_spec (n := 8) (by norm_num)
  have c := lt_iff hB.1 f8
  rw [hB.2, v8] at c; push_cast at c
  obtain ⟨p, s, P, S, ⟨p1, p2⟩, ⟨s1, s2⟩, e⟩ := p7_near hA hB a0 a2 b0 b8.le
  have pp : 0 < p := by linarith only [p1]
  have u1 : a * s ≤ 2 ^ 41 := (mul_le_mul a2 s2 (by linarith only [s1]) (by norm_num)).trans (by norm_num)
  have l1 := a0.trans (le_mul_of_one_le_right ap.le s1)
  have M := nA.mul S (mid_of (n := 149) (by norm_num) l1 (u1.trans (by norm_num))) (by norm_num)
  have D := M.div P pp (mid_of (n := 200) (by norm_num) (by
    rw [le_div_iff₀ pp]; refine le_trans ?_ l1; norm_num at p2 ⊢; linarith only [p2]) ((div_le_self (by positivity) p1).trans (u1.trans (by norm_num)))) (by norm_num)
  rw [e] at D
  rw [r6F, ite_eq_left (c.2 b8)]
  exact D

end Mathri.Special.BetaincInv.F32
