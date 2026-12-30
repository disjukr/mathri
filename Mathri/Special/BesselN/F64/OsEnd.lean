/-
The end of the oscillating region: the errors of the parts against `J_n` and `Y_n` (`os_end`), in units of the amplitude, and the index of the table (`osIx_ok`).
-/
module

public import Mathri.Special.BesselN.F64.OsVal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathri.Special.BesselN.F64.OsBud
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open FloatLib.Floats

/-- **The index.** -/
theorem osIx_ok {l : Binary64} {H : BitVec 32 × Binary64 × Binary64} {off : BitVec 32} {n : ℕ} {far : Prop} [Decidable far] {K : ℤ}
    (h : (H.1.toNat + ExecFloat.Binary.toNatBits (osK l H.2.1) : ℤ) % 256 = K % 256) :
    ((osIx l H off (BitVec.ofNat 32 n) far).toNat : ℤ) % 256 = (K + off.toNat - if far then 64 * (n : ℤ) else 0) % 256 := by
  unfold osIx
  generalize ExecFloat.Binary.toNatBits (osK l H.2.1) = k at h
  generalize H.1 = a at h
  have md : ∀ x : ℕ, x % 2 ^ 32 % 256 = x % 256 := fun x => Nat.mod_mod_of_dvd _ (by norm_num)
  have md' : ∀ x : ℕ, x % 2 ^ 64 % 256 = x % 256 := fun x => Nat.mod_mod_of_dvd _ (by norm_num)
  have ad : ∀ x y : BitVec 32, (x + y).toNat % 256 = (x.toNat % 256 + y.toNat % 256) % 256 := fun x y => by rw [BitVec.toNat_add, md, Nat.add_mod]
  have ek : ((BitVec.ofNat 64 k).setWidth 32).toNat % 256 = k % 256 := by rw [BitVec.toNat_setWidth, md, BitVec.toNat_ofNat, md']
  have en : ((0#32 - BitVec.ofNat 32 n) <<< 6).toNat % 256 = (0#32 - BitVec.ofNat 32 n).toNat % 4 * 64 := by
    rw [BitVec.toNat_shiftLeft, md, Nat.shiftLeft_eq]; omega
  have en' : ((0#32 - BitVec.ofNat 32 n).toNat + n) % 4 = 0 := by
    have q : ((0#32 - BitVec.ofNat 32 n) + BitVec.ofNat 32 n).toNat = 0 := by rw [BitVec.sub_add_cancel]; rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at q
    have q4 : ∀ x : ℕ, x % 2 ^ 32 % 4 = x % 4 := fun x => Nat.mod_mod_of_dvd _ (by norm_num)
    have := congrArg (· % 4) q
    simp only [q4] at this
    rw [Nat.add_mod, q4, ← Nat.add_mod] at this
    simpa using this
  have z : ∀ x y : BitVec 32, ((x + y).toNat : ℤ) % 256 = (x.toNat + y.toNat) % 256 := fun x y => by have := ad x y; omega
  generalize ((0#32 - BitVec.ofNat 32 n) <<< 6) = N at en
  generalize (0#32 - BitVec.ofNat 32 n).toNat = M at en en'
  generalize (BitVec.ofNat 64 k).setWidth 32 = k' at ek
  have a1 := z (k' + a + off) (if far then N else 0#32)
  have a2 := z (k' + a) off
  have a3 := z k' a
  generalize (k' + a + off + if far then N else 0#32).toNat = r1 at a1 ⊢
  generalize (k' + a + off).toNat = r2 at a1 a2
  generalize (k' + a).toNat = r3 at a2 a3
  split_ifs at a1 ⊢ with c
  · omega
  · have : (0#32).toNat = 0 := rfl
    rw [this] at a1
    omega

private theorem m2 {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

variable {P Q P₁ Q₁ : ℝ}

/-- The two forms. -/
private theorem wm {c s : ℝ} (hcs : s ^ 2 + c ^ 2 = 1) (hP : |P - 1| ≤ 90 / 10 ^ 5) (hQ : |Q| ≤ 1125 / 10 ^ 5) :
    998 / 1000 ≤ (P * c - Q * s) ^ 2 + (P * s + Q * c) ^ 2 ∧ |P * c - Q * s| ≤ 1001 / 1000 ∧ |s| ≤ 1001 / 1000 * |P * s + Q * c| + 113 / 10000 := by
  have e : (P * c - Q * s) ^ 2 + (P * s + Q * c) ^ 2 = P ^ 2 + Q ^ 2 := by linear_combination (P ^ 2 + Q ^ 2) * hcs
  obtain ⟨p1, p2⟩ := abs_le.1 hP
  have p3 := mul_nonneg (by linarith only [p1] : 0 ≤ P - 9991 / 10000) (by linarith only [p1] : 0 ≤ P + 9991 / 10000)
  have p4 := mul_nonneg (by linarith only [p2] : 0 ≤ 10009 / 10000 - P) (by linarith only [p1] : 0 ≤ P + 10009 / 10000)
  have q1 := pow_le_pow_left₀ (abs_nonneg Q) hQ 2
  rw [sq_abs] at q1
  refine ⟨by rw [e]; linarith only [p3, sq_nonneg Q], ?_, ?_⟩
  · refine abs_le_of_sq_le_sq ?_ (by norm_num)
    linarith only [e, p4, q1, sq_nonneg (P * s + Q * c)]
  · have c1 : |c| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith only [hcs, sq_nonneg s]
    have a := (abs_sub (P * s + Q * c) (Q * c)).trans (add_le_add le_rfl (m2 hQ c1))
    rw [add_sub_cancel_right, abs_mul, abs_of_pos (by linarith only [p1] : 0 < P)] at a
    have b := mul_le_mul_of_nonneg_right (by linarith only [p1] : 9991 / 10000 ≤ P) (abs_nonneg s)
    linarith only [a, b, abs_nonneg (P * s + Q * c)]

/-- The error of the phase. -/
private theorem turn {d w m p : ℝ} (hw : |w| ≤ 1001 / 1000) (hd : |d| ≤ p / 2 ^ 53) :
    |w * Real.cos d - m * Real.sin d - w| ≤ (p * |m| + 1001 / 1000 * (p ^ 2 / 2 ^ 54)) / 2 ^ 53 := by
  have a := (Real.abs_sin_le_abs (x := d)).trans hd
  have q := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at q
  have b : |Real.cos d - 1| ≤ (p / 2 ^ 53) ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := d)
    rw [abs_le]; constructor <;> linarith only [this, q, Real.cos_le_one d, sq_nonneg d]
  rw [show w * Real.cos d - m * Real.sin d - w = w * (Real.cos d - 1) - m * Real.sin d by ring]
  refine (abs_sub _ _).trans ((add_le_add (m2 hw b) (m2 le_rfl a)).trans (le_of_eq (by ring)))

private theorem core {θ d z w' D ph qh eP p r X : ℝ} (hP : |P - 1| ≤ 90 / 10 ^ 5) (hQ : |Q| ≤ 1125 / 10 ^ 5) (hd : |d| ≤ p / 2 ^ 53) (p0 : 0 ≤ p) (p9 : p ≤ 162 / 10000 * 2 ^ 32 + 1 / 100)
    (e1 : |1 + ph - P| ≤ eP / 2 ^ 53) (e2 : |qh - Q| ≤ 364 / 100 / 2 ^ 53)
    (hz : |z - ((1 + ph) * Real.cos (θ + d) - qh * Real.sin (θ + d))| ≤ 487 / 10000 / 2 ^ 53 + 1 / 2 ^ 80) (hw : |P * Real.cos θ - Q * Real.sin θ - w'| ≤ 1 / 2 ^ 64)
    (r0 : 228 / 10 ≤ r) (X0 : 0 ≤ X) (D0 : 0 ≤ D) (hD : r * |P * Real.sin θ + Q * Real.cos θ| - X * (|w'| / 2 + 30 / 1000) ≤ D) (p1 : p ≤ 22 / 1000 * r) (p2 : p * X ≤ 36 / 1000 * r)
    (c : eP ≤ 162 / 1000 ∧ r ≤ 2 ^ 26 ∧ p ≤ 22 / 1000 * r + 1 / 100 ∧ X ≤ 68 / 1000 * r ∨ eP ≤ 4 / 100 ∧ p ≤ 162 / 10000 * 2 ^ 32 + 1 / 100 ∧ X ≤ r / 1000) :
    |z - w'| ≤ 95 / 100 * max ((|w'| + D) / 2) D / 2 ^ 53 := by
  obtain ⟨a1, a2, a3⟩ := wm (Real.sin_sq_add_cos_sq θ) hP hQ
  have s1 : |Real.sin (θ + d)| ≤ |Real.sin θ| + p / 2 ^ 53 := by
    have := (abs_sub_abs_le_abs_sub _ _).trans (Real.abs_sin_sub_sin_le (θ + d) θ)
    rw [add_sub_cancel_left] at this; linarith only [this, hd]
  have t := turn (m := P * Real.sin θ + Q * Real.cos θ) a2 hd
  have k1 := m2 e1 (Real.abs_cos_le_one (θ + d))
  have k2 := m2 e2 s1
  have pp : p ^ 2 / 2 ^ 54 ≤ 27 / 100 := by
    have := pow_le_pow_left₀ p0 p9 2
    rw [div_le_iff₀ (by positivity)]; exact this.trans (by norm_num)
  obtain ⟨e₀, q1, q2⟩ := os_sum (eQ := 364 / 100) (eR := 5 / 100) a3 p0 le_rfl le_rfl c
  have E : |z - w'| ≤ (e₀ + 37 / 10 * |P * Real.sin θ + Q * Real.cos θ| + p * |P * Real.sin θ + Q * Real.cos θ|) / 2 ^ 53 := by
    have g : z - w' = (z - ((1 + ph) * Real.cos (θ + d) - qh * Real.sin (θ + d))) + ((1 + ph - P) * Real.cos (θ + d) - (qh - Q) * Real.sin (θ + d)) +
        ((P * Real.cos θ - Q * Real.sin θ) * Real.cos d - (P * Real.sin θ + Q * Real.cos θ) * Real.sin d - (P * Real.cos θ - Q * Real.sin θ)) + (P * Real.cos θ - Q * Real.sin θ - w') := by
      rw [Real.cos_add, Real.sin_add]; ring
    rw [g]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hz ((abs_sub _ _).trans (add_le_add k1 k2)))) t)) hw).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    generalize |P * Real.sin θ + Q * Real.cos θ| = m at *
    generalize |Real.sin θ| = s at *
    generalize p * m = pm at *
    generalize p ^ 2 / 2 ^ 54 = p2' at *
    norm_num at p9 q1 pp ⊢
    linarith only [p9, q1, pp]
  have v1 : |w'| ≤ 1002 / 1000 := by
    have := abs_sub (P * Real.cos θ - Q * Real.sin θ) (P * Real.cos θ - Q * Real.sin θ - w')
    rw [sub_sub_cancel] at this; exact this.trans ((add_le_add a2 hw).trans (by norm_num))
  have v2 : 997 / 1000 ≤ w' ^ 2 + (P * Real.sin θ + Q * Real.cos θ) ^ 2 := by
    have : |(P * Real.cos θ - Q * Real.sin θ - w') * (P * Real.cos θ - Q * Real.sin θ + w')| ≤ 1 / 2 ^ 64 * (1001 / 1000 + 1002 / 1000) := m2 hw ((abs_add_le _ _).trans (add_le_add a2 v1))
    have := (abs_le.1 this).2
    norm_num at this
    linarith only [this, a1]
  have B := os_bud v2 v1 r0 X0 D0 hD p0 p1 p2 (E := |z - w'| * 2 ^ 53) (by rwa [le_div_iff₀ (by positivity)] at E) q2
  rwa [le_div_iff₀ (by positivity)]

/-- **The errors together**, in units of the amplitude: `w'` the function, `D'` its derivative times `x`, `z` the result before the last rounding. -/
theorem os_end {θ d z w' D' ph qh eP p r X : ℝ} (hP : |P - 1| ≤ 90 / 10 ^ 5) (hQ : |Q| ≤ 1125 / 10 ^ 5) (hP₁ : |P₁| ≤ 465 / 10 ^ 5) (hQ₁ : |Q₁| ≤ 2355 / 10 ^ 5)
    (hd : |d| ≤ p / 2 ^ 53) (p0 : 0 ≤ p) (p9 : p ≤ 162 / 10000 * 2 ^ 32 + 1 / 100)
    (e1 : |1 + ph - P| ≤ eP / 2 ^ 53) (e2 : |qh - Q| ≤ 364 / 100 / 2 ^ 53)
    (hz : |z - ((1 + ph) * Real.cos (θ + d) - qh * Real.sin (θ + d))| ≤ 487 / 10000 / 2 ^ 53 + 1 / 2 ^ 80) (hw : |P * Real.cos θ - Q * Real.sin θ - w'| ≤ 1 / 2 ^ 64)
    (hD : |-X * ((P / 2 + P₁) * Real.cos θ - (Q / 2 + Q₁) * Real.sin θ) - r * (P * Real.sin θ + Q * Real.cos θ) - D'| ≤ r / 2 ^ 64)
    (r0 : 228 / 10 ≤ r) (X1 : 1 ≤ X) (p1 : p ≤ 22 / 1000 * r) (p2 : p * X ≤ 36 / 1000 * r) (big : 2 ^ 54 ≤ r → X ≤ 2)
    (c : eP ≤ 162 / 1000 ∧ r ≤ 2 ^ 26 ∧ X ≤ 68 / 1000 * r ∨ eP ≤ 4 / 100 ∧ X ≤ r / 1000) :
    |z - w'| ≤ 95 / 100 * max ((|w'| + |D'|) / 2) |D'| / 2 ^ 53 := by
  set m := P * Real.sin θ + Q * Real.cos θ with hm
  set w := P * Real.cos θ - Q * Real.sin θ with hw0
  have X0 : 0 ≤ X := by linarith only [X1]
  have r0' : 0 ≤ r := by linarith only [r0]
  have n1 : |P₁ * Real.cos θ - Q₁ * Real.sin θ| ≤ 282 / 10000 :=
    (abs_sub _ _).trans ((add_le_add (m2 hP₁ (Real.abs_cos_le_one θ)) (m2 hQ₁ (Real.abs_sin_le_one θ))).trans (by norm_num))
  have n2 : |w| ≤ |w'| + 1 / 2 ^ 64 := by have := abs_sub_abs_le_abs_sub w w'; linarith only [this, hw]
  have L : r * |m| - X * (|w'| / 2 + 283 / 10000) - r / 2 ^ 64 ≤ |D'| := by
    have a : |X * (w / 2 + (P₁ * Real.cos θ - Q₁ * Real.sin θ))| ≤ X * (|w'| / 2 + 283 / 10000) := by
      rw [abs_mul, abs_of_nonneg X0]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) X0
      rw [abs_div, abs_two]; norm_num at n2 ⊢; linarith only [n1, n2]
    have b : r * m = -(-X * ((P / 2 + P₁) * Real.cos θ - (Q / 2 + Q₁) * Real.sin θ) - r * m - D') - X * (w / 2 + (P₁ * Real.cos θ - Q₁ * Real.sin θ)) - D' := by
      rw [hw0]; ring
    have k : r * |m| ≤ r / 2 ^ 64 + X * (|w'| / 2 + 283 / 10000) + |D'| := by
      rw [← abs_of_nonneg r0', ← abs_mul, abs_of_nonneg r0', b]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ a)) le_rfl)
      rw [abs_neg]; exact hD
    linarith only [k]
  rcases le_or_gt r (2 ^ 54) with h | h
  · refine core hP hQ hd p0 p9 e1 e2 hz hw r0 X0 (abs_nonneg _) ?_ p1 p2 (c.imp (fun h => ⟨h.1, h.2.1, by linarith only [p1], h.2.2⟩) fun h => ⟨h.1, p9, h.2⟩)
    norm_num at h L ⊢
    linarith only [L, h, X1]
  · have X2 := big h.le
    have eP4 : eP ≤ 4 / 100 := by
      rcases c with h' | h'
      · exact absurd (h.trans_le h'.2.1) (by norm_num)
      · exact h'.1
    refine core (r := 2 ^ 40) hP hQ hd p0 p9 e1 e2 hz hw (by norm_num) X0 (abs_nonneg _) ?_ (p9.trans (by norm_num)) ((mul_le_mul p9 X2 X0 (by norm_num)).trans (by norm_num))
      (.inr ⟨eP4, p9, X2.trans (by norm_num)⟩)
    have m0 := abs_nonneg m
    rcases le_or_gt |m| (1 / 2 ^ 60) with k | k
    · have w0 := mul_nonneg X0 (abs_nonneg w')
      have := abs_nonneg D'
      norm_num at k ⊢
      linarith only [k, w0, this, X1]
    · have a := mul_le_mul_of_nonneg_left k.le r0'
      have b := mul_le_mul_of_nonneg_right h.le m0
      norm_num at a b L ⊢
      linarith only [a, b, L, X0, m0]

end Mathri.Special.BesselN.F64
