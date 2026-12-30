/-
The 27th convergent of the fraction for two parameters of at least 8, up to the mean and outside the region of `S`: within `2^-53` of `I_x(a, b)`
relatively (`fr2_trunc`).
-/
module

public import Mathri.Special.BetaincReg.Near
import Mathri.Special.BetaincReg.F64.FrSign
import Mathri.Special.BetaincReg.F64.FrBox2
import Mathri.Special.BetaincReg.F64.Cert.Fr2A
import Mathri.Special.BetaincReg.F64.Cert.Fr2B
import Mathri.Special.BetaincReg.F64.Cert.Fr2E
import Mathri.Special.BetaincReg.F64.Cert.Fr2M
import Mathri.Special.BetaincReg.F64.Cert.Fr2W
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Set FloatLib.Numerics Mathri.Special.BetaincReg PE

variable {a b x w : ℝ}

/-- The tail up to `x`. -/
private def Tl (a b x : ℝ) : Prop := ∀ t, 0 < t → t ≤ x → 0 < qn a b t 27 ∧ |cn a b t 27| ≤ 1 / 2 ^ 53 * qn a b t 27 ^ 2

private theorem mean (ha : 0 < a) (hb : 0 < b) (hm : (a + b) * x ≤ a) : 0 < a / (a + b) ∧ a / (a + b) < 1 ∧ (a + b) * (a / (a + b)) ≤ a ∧ x ≤ a / (a + b) := by
  have s : 0 < a + b := by linarith
  exact ⟨div_pos ha s, by rw [div_lt_one s]; linarith, by rw [mul_div_cancel₀ _ s.ne'], by rw [le_div_iff₀ s]; linarith⟩

private theorem tA (ha : 8 ≤ a) (ha' : a < 32) (hb : 27 ≤ b) (hm : (a + b) * x ≤ a) : Tl a b x := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  obtain ⟨m0, m1, m2, m3⟩ := mean a0 b0 hm
  obtain ⟨u, hu⟩ : ∃ u, u = (a - 8) / (32 - a) := ⟨_, rfl⟩
  have h32 : 0 < 32 - a := by linarith
  have u0 : 0 ≤ u := by rw [hu]; exact div_nonneg (by linarith) h32.le
  have eu : 8 + 32 * u = a * (1 + u) := by rw [hu]; field_simp; ring
  have v0 : 0 ≤ b - 8 := by linarith
  have s : 0 < a + b := by linarith
  obtain ⟨q0, hq⟩ := fr_sign (n := 26) a0 b0 m0 m1 m2 (by push_cast; linarith)
  have Kp : 0 < fr2A.K.r u (b - 8) := by simp only [fr2A, bu, frMn, o1, lin, PE.r]; push_cast; linarith
  have eA : fr2A.A.r u (b - 8) = a * fr2A.K.r u (b - 8) := by simp only [fr2A, bu, frMn, o1, lin, PE.r]; push_cast; linear_combination eu
  have eB : fr2A.B.r u (b - 8) = b * fr2A.K.r u (b - 8) := by simp only [fr2A, bu, frMn, o1, lin, PE.r]; push_cast; ring
  have eZ : fr2A.Z.r u (b - 8) = (a + b) * fr2A.K.r u (b - 8) := by rw [add_mul, ← eA, ← eB]; simp only [fr2A, bu, frMn, PE.r]
  have eX : fr2A.X.r u (b - 8) = a / (a + b) * fr2A.Z.r u (b - 8) := by rw [eZ, ← mul_assoc, div_mul_cancel₀ _ s.ne', ← eA]; rfl
  exact fun t t0 tx => fr_edge (by norm_num) kFr2A u0 v0 a0 Kp (by rw [eZ]; exact mul_pos s Kp) m0 q0 hq eA eB eX t0 (tx.trans m3)

private theorem tB (ha : 8 ≤ a) (hb : 8 ≤ b) (hb' : b < 32) (hm : (a + b) * x ≤ a) : Tl a b x := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  obtain ⟨m0, m1, m2, m3⟩ := mean a0 b0 hm
  have u0 : 0 ≤ a - 8 := by linarith
  have s : 0 < a + b := by linarith
  have mono : 0 < qn a b (a / (a + b)) 27 ∧ ∀ s : ℝ, 0 ≤ s → qn a b (a / (a + b)) 27 ≤ (1 + s) ^ 27 * qn a b (a / (a + b) / (1 + s)) 27 := by
    rcases lt_or_ge b 27 with h | h
    · obtain ⟨v, hv⟩ : ∃ v, v = (b - 8) / (27 - b) := ⟨_, rfl⟩
      have h32 : 0 < 27 - b := by linarith
      have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith) h32.le
      have ev : 8 + 27 * v = b * (1 + v) := by rw [hv]; field_simp; ring
      have Kp : 0 < fr2C.K.r (a - 8) v := by simp only [fr2C, ub, frMn, o1, lin, PE.r]; push_cast; linarith
      have eA : fr2C.A.r (a - 8) v = a * fr2C.K.r (a - 8) v := by simp only [fr2C, ub, frMn, o1, lin, PE.r]; push_cast; ring
      have eB : fr2C.B.r (a - 8) v = b * fr2C.K.r (a - 8) v := by simp only [fr2C, ub, frMn, o1, lin, PE.r]; push_cast; linear_combination ev
      have eZ : fr2C.Z.r (a - 8) v = (a + b) * fr2C.K.r (a - 8) v := by rw [add_mul, ← eA, ← eB]; simp only [fr2C, ub, frMn, PE.r]
      have eX : fr2C.X.r (a - 8) v = a / (a + b) * fr2C.Z.r (a - 8) v := by rw [eZ, ← mul_assoc, div_mul_cancel₀ _ s.ne', ← eA]; rfl
      exact fr_mono (by norm_num) kFr2M u0 v0 a0 Kp (by rw [eZ]; exact mul_pos s Kp) eA eB eX
    · exact fr_sign (n := 26) a0 b0 m0 m1 m2 (by push_cast; linarith)
  obtain ⟨v, hv⟩ : ∃ v, v = (b - 8) / (32 - b) := ⟨_, rfl⟩
  have h32 : 0 < 32 - b := by linarith
  have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith) h32.le
  have ev : 8 + 32 * v = b * (1 + v) := by rw [hv]; field_simp; ring
  have Kp : 0 < fr2B.K.r (a - 8) v := by simp only [fr2B, ub, frMn, o1, lin, PE.r]; push_cast; linarith
  have eA : fr2B.A.r (a - 8) v = a * fr2B.K.r (a - 8) v := by simp only [fr2B, ub, frMn, o1, lin, PE.r]; push_cast; ring
  have eB : fr2B.B.r (a - 8) v = b * fr2B.K.r (a - 8) v := by simp only [fr2B, ub, frMn, o1, lin, PE.r]; push_cast; linear_combination ev
  have eZ : fr2B.Z.r (a - 8) v = (a + b) * fr2B.K.r (a - 8) v := by rw [add_mul, ← eA, ← eB]; simp only [fr2B, ub, frMn, PE.r]
  have eX : fr2B.X.r (a - 8) v = a / (a + b) * fr2B.Z.r (a - 8) v := by rw [eZ, ← mul_assoc, div_mul_cancel₀ _ s.ne', ← eA]; rfl
  exact fun t t0 tx => fr_edge (by norm_num) kFr2B u0 v0 a0 Kp (by rw [eZ]; exact mul_pos s Kp) m0 mono.1 mono.2 eA eB eX t0 (tx.trans m3)

/-- An edge `x0/(1-x0) = (1+w)·a/((1-w)·b)`, `w = -p/q`. -/
private theorem edge (ha : 0 < a) (hb : 0 < b) {p q : ℝ} (p0 : 0 ≤ p) (pq : p < q) (hw : b * x - a * (1 - x) = w * (b * x + a * (1 - x))) (x0 : 0 < x) (x1 : x < 1)
    (h : w ≤ -(p / q)) : 0 < (q - p) * a + (q + p) * b ∧ 0 < (q - p) * a / ((q - p) * a + (q + p) * b) ∧ (q - p) * a / ((q - p) * a + (q + p) * b) < 1 ∧
      (a + b) * ((q - p) * a / ((q - p) * a + (q + p) * b)) ≤ a ∧ x ≤ (q - p) * a / ((q - p) * a + (q + p) * b) := by
  have q0 : 0 < q := by linarith
  have h1 : 0 < (q - p) * a := mul_pos (by linarith) ha
  have h2 : 0 < (q + p) * b := mul_pos (by linarith) hb
  have s : 0 < (q - p) * a + (q + p) * b := by linarith
  refine ⟨s, div_pos h1 s, by rw [div_lt_one s]; linarith, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ s]
    have := mul_nonneg p0 (mul_pos ha hb).le
    linarith
  · rw [le_div_iff₀ s]
    have t : 0 < b * x + a * (1 - x) := add_pos (mul_pos hb x0) (mul_pos ha (by linarith))
    have m := mul_le_mul_of_nonneg_right h t.le
    rw [← hw] at m
    have m2 := mul_le_mul_of_nonneg_left m q0.le
    rw [show q * (-(p / q) * (b * x + a * (1 - x))) = -p * (b * x + a * (1 - x)) by field_simp] at m2
    linarith

private theorem tW (ha : 32 ≤ a) (hb : 32 ≤ b) (x0 : 0 < x) (x1 : x < 1) (hw : b * x - a * (1 - x) = w * (b * x + a * (1 - x))) (h : w ≤ -(37 / 250)) : Tl a b x := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  obtain ⟨s, m0, m1, m2, m3⟩ := edge a0 b0 (by norm_num) (by norm_num) hw x0 x1 h
  obtain ⟨q0, hq⟩ := fr_sign (n := 26) a0 b0 m0 m1 m2 (by push_cast; linarith)
  have u0 : 0 ≤ a - 32 := by linarith
  have v0 : 0 ≤ b - 32 := by linarith
  have Kp : 0 < fr2W.K.r (a - 32) (b - 32) := by simp only [fr2W, uu, frW2, lin, PE.r]; norm_num
  have eA : fr2W.A.r (a - 32) (b - 32) = a * fr2W.K.r (a - 32) (b - 32) := by simp only [fr2W, uu, frW2, lin, PE.r]; push_cast; ring
  have eB : fr2W.B.r (a - 32) (b - 32) = b * fr2W.K.r (a - 32) (b - 32) := by simp only [fr2W, uu, frW2, lin, PE.r]; push_cast; ring
  have eZ : fr2W.Z.r (a - 32) (b - 32) = (250 - 37) * a + (250 + 37) * b := by simp only [fr2W, uu, frW2, lin, PE.r]; push_cast; ring
  have eX : fr2W.X.r (a - 32) (b - 32) = (250 - 37) * a / ((250 - 37) * a + (250 + 37) * b) * fr2W.Z.r (a - 32) (b - 32) := by
    rw [eZ, div_mul_cancel₀ _ s.ne']; simp only [fr2W, uu, frW2, lin, PE.r]; push_cast; ring
  exact fun t t0 tx => fr_edge (by norm_num) kFr2W u0 v0 a0 Kp (by rw [eZ]; exact s) m0 q0 hq eA eB eX t0 (tx.trans m3)

private theorem tE (ha : 32 ≤ a) (hb : 32 ≤ b) (x0 : 0 < x) (x1 : x < 1) (hw : b * x - a * (1 - x) = w * (b * x + a * (1 - x))) (w0 : w ≤ 0) (h : -(37 / 250) < w)
    (hc : 69 / 5 * (1 / a + 1 / b) ≤ 2 * w ^ 2) : Tl a b x := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have c0 : 0 < 1 / a + 1 / b := by positivity
  -- the edge
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (69 / 10 * (1 / a + 1 / b)) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 (by positivity)
  have r2 : r ^ 2 = 69 / 10 * (1 / a + 1 / b) := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have rw' : r ≤ -w := abs_le_of_sq_le_sq' (by rw [r2, neg_sq]; linarith) (by linarith) |>.2
  have r1 : 0 < 3 - 20 * r := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 20 * r / (3 - 20 * r) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have eu : 3 * u = 20 * r * (1 + u) := by rw [hu]; field_simp; ring
  obtain ⟨v, hv⟩ : ∃ v, v = a / b := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have ev : a = v * b := by rw [hv]; field_simp
  have er : r = 3 * u / (20 + 20 * u) := by rw [eq_div_iff (by positivity)]; linarith
  obtain ⟨s, m0, m1, m2, m3⟩ := edge (p := 3 * u) (q := 20 + 20 * u) a0 b0 (by positivity) (by linarith) hw x0 x1 (by rw [← er]; linarith)
  obtain ⟨q0, hq⟩ := fr_sign (n := 26) a0 b0 m0 m1 m2 (by push_cast; linarith)
  have Kp : 0 < frE2.K.r u v := by simp only [frE2, o1, lin, PE.r]; push_cast; positivity
  have key : 69 * ((1 + v) * ((20 + 20 * u) * (20 + 20 * u))) = b * (90 * (u * u * v)) := by
    have e1 : r ^ 2 * (v * b) = 69 / 10 * (1 + v) := by rw [r2, ev]; field_simp
    rw [er, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)] at e1
    linear_combination -10 * e1
  have eB : frE2.B.r u v = b * frE2.K.r u v := by simp only [frE2, o1, lin, PE.r]; push_cast; linear_combination key
  have eA : frE2.A.r u v = a * frE2.K.r u v := by
    have : frE2.A.r u v = frE2.B.r u v * v := by simp only [frE2, o1, lin, PE.r]
    rw [this, eB, ev]; ring
  have Zp : 0 < frE2.Z.r u v := by simp only [frE2, o1, lin, PE.r]; push_cast; positivity
  have eX : frE2.X.r u v = (20 + 20 * u - 3 * u) * a / ((20 + 20 * u - 3 * u) * a + (20 + 20 * u + 3 * u) * b) * frE2.Z.r u v := by
    rw [div_mul_eq_mul_div, eq_div_iff s.ne', ev]
    simp only [frE2, o1, lin, PE.r]; push_cast; ring
  exact fun t t0 tx => fr_edge (by norm_num) kFr2E u0.le v0.le a0 Kp Zp m0 q0 hq eA eB eX t0 (tx.trans m3)

/-- **The truncation.** `w` is `(b·x - a·(1-x))/(b·x + a·(1-x))`. -/
theorem fr2_trunc (ha : 8 ≤ a) (hb : 8 ≤ b) (h0 : 0 < x) (h1 : x < 1) (hw : b * x - a * (1 - x) = w * (b * x + a * (1 - x))) (w0 : w ≤ 0)
    (h : a < 32 ∨ b < 32 ∨ w ≤ -(37 / 250) ∨ 69 / 5 * (1 / a + 1 / b) ≤ 2 * w ^ 2) :
    0 < qn a b x 27 ∧ |betainc a b x - dn a b x * (pn a b x 27 / qn a b x 27)| ≤ 1 / 2 ^ 53 * betainc a b x := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have hm : (a + b) * x ≤ a := by
    have t : 0 < b * x + a * (1 - x) := add_pos (mul_pos b0 h0) (mul_pos a0 (by linarith))
    have := mul_nonneg (neg_nonneg.2 w0) t.le
    linarith
  have key : Tl a b x := by
    rcases lt_or_ge b 32 with b32 | b32
    · exact tB ha hb b32 hm
    rcases lt_or_ge a 32 with a32 | a32
    · exact tA ha a32 (by linarith) hm
    rcases le_or_gt w (-(37 / 250)) with hw' | hw'
    · exact tW a32 b32 h0 h1 hw hw'
    · exact tE a32 b32 h0 h1 hw w0 hw' (by rcases h with h | h | h | h <;> first | exact h | (exfalso; linarith))
  refine ⟨(key x h0 le_rfl).1, frac_near a0 b0 h0 h1 27 (fun t ht => ?_) fun t ht => (key t ht.1 ht.2.le).2⟩
  rcases ht.1.eq_or_lt with e | e
  · rw [← e]; exact (qn_at0 a0 b 27).ne'
  · exact (key t e ht.2).1.ne'

end Mathri.Special.BetaincReg.F64
