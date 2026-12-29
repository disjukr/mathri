/-
The check of a row is sound: `rowOK` gives `RowAt` at every `y ≤ Y`, and `RowZ` close to 0 (`row_spec`).
-/
module

public import Mathri.Special.BesselN.F32.RowsCell
import Mathri.Special.BesselN.F32.RowsNum
import Mathri.Special.BesselN.F32.RowsRnd

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselK Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **A row.** -/
theorem row_spec {n : ℕ} {R : RowC} {gw hw : List ℕ} (h : rowOK n R gw hw = true) :
    ((∀ c ∈ fls gw, Fin64 c) ∧ absF (fls gw) ≤ 2 ^ 100) ∧ ((∀ c ∈ fls hw, Fin64 c) ∧ 1 ≤ absF (fls hw) ∧ absF (fls hw) ≤ 2 ^ 100) ∧
    (R.Y : ℝ) ^ n ≤ 2 ^ 200 ∧ 0 < R.Y ∧
    ∀ y : ℝ, 0 ≤ y → y ≤ R.Y → (y ≤ 1 / 2 ^ 20 → RowZ n (fls hw) (2 * (y / R.Y) - 1) y) ∧
      ∃ Mg M α β ρ Z, RowAt n (fls gw) (fls hw) (2 * (y / R.Y) - 1) y Mg M α β ρ Z := by
  have hE : add (smul n (serA R.P R.Y n R.N)) (0 :: smul (-R.Y) (serA R.P R.Y (n + 1) R.N)) = serE R.P R.Y n R.N := rfl
  simp only [rowOK, forceNs_eq, force_eq, forceN_eq, withPk_eq, hE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hG, hH⟩, hP⟩, n1⟩, Y0⟩, lG⟩, lH1⟩, lH0⟩, hYn⟩, t1⟩, t2⟩, ⟨⟨⟨⟨⟨⟨⟨hcs, v0⟩, v1⟩, hK⟩, k1⟩, k2⟩, hB⟩, k3⟩, k4⟩ := h
  obtain ⟨fG, eG, aG⟩ := wordsOK_spec hG
  obtain ⟨fH, eH, aH⟩ := wordsOK_spec hH
  set iG := gw.map (wz R.P)
  set iH := hw.map (wz R.P)
  have U0 : (0 : ℝ) < 2 ^ R.P := by positivity
  have small : ∀ {l : ℕ} {x : ℝ}, 2 ^ R.P * x = l → l ≤ 2 ^ (R.P + 100) → x ≤ 2 ^ 100 := fun {l x} e h => by
    refine le_of_mul_le_mul_left ?_ U0
    rw [e, ← pow_add]; exact_mod_cast h
  refine ⟨⟨fG, small aG lG⟩, ⟨fH, ?_, small aH lH1⟩, by exact_mod_cast hYn, Y0, fun y y0 yY => ?_⟩
  · refine le_of_mul_le_mul_left ?_ U0
    rw [aH, mul_one]; exact_mod_cast lH0
  have Y0' : (0 : ℝ) < R.Y := by exact_mod_cast Y0
  obtain ⟨w, w0, w1, rfl⟩ : ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ w * R.Y = y :=
    ⟨y / R.Y, by positivity, (div_le_one Y0').2 yY, div_mul_cancel₀ _ Y0'.ne'⟩
  rw [mul_div_cancel_right₀ _ Y0'.ne']
  have g1 := g_near n1 t1 w0 w1
  have g2 := e_near n1 t1 t2 w0 w1
  have g3 := h_near n1 t1 w0 w1
  have s0 : (0 : ℝ) < 2 ^ R.s := by positivity
  set t := 2 * w - 1 with ht
  have ht1 : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [ht, w0, w1]
  have x2 := rnd hP hH 8 ht1
  have hl := ev_le_l1 iH ht1
  have W0 : (0 : ℝ) < 2 ^ R.P * 2 ^ 64 := by positivity
  have hv2 := fun {b : ℕ} => piH_near (b := b) hl (eH t) g3
  constructor
  · intro ys
    have w2 : w ≤ 1 / 2 ^ 20 := le_trans (le_mul_of_one_le_right w0 (by exact_mod_cast Y0)) ys
    have k1' : (2 : ℝ) ^ R.s ≤ 2 * R.v0 * 2 ^ 20 := by exact_mod_cast k1
    have i1 : ((R.v0 : ℝ) - R.v0) / 2 ^ R.s ≤ w := by rw [sub_self, zero_div]; exact w0
    have i2 : w ≤ ((R.v0 : ℝ) + R.v0) / 2 ^ R.s := by
      rw [le_div_iff₀ s0]
      have := mul_le_mul w2 k1' s0.le (by positivity)
      refine this.trans (le_of_eq (by ring))
    exact zero_near g3 (supK_spec v0 v1 hK i1 i2) (hv2 (supK_spec v0 v1 hB i1 i2)) x2 k2 k3 k4
  -- the cell
  obtain ⟨lo, c, hc, c1, c2⟩ := cells_spec w1 _ 0 hcs (by push_cast; positivity) (.inr (by positivity))
  simp only [cellOK, forceN_eq, forceZ_eq, Bool.and_eq_true] at hc
  simp only [decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨v0, v1⟩, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩ := hc
  have i1 : (((lo + c.v : ℕ) : ℝ) - c.v) / 2 ^ R.s ≤ w := by
    rw [div_le_iff₀ s0]; push_cast; linarith only [c1]
  have i2 : w ≤ (((lo + c.v : ℕ) : ℝ) + c.v) / 2 ^ R.s := by
    rw [le_div_iff₀ s0]; push_cast; linarith only [c2]
  have r1 := supK_spec v0 v1 q1 i1 i2
  have r2 := supK_spec v0 v1 q2 i1 i2
  have r3 := supK_spec v0 v1 q3 i1 i2
  have r4 := hv2 (supK_spec v0 v1 q4 i1 i2)
  clear q1 q2 q3 q4 hcs hK hB hv2 k1 k2 k3 k4
  rw [Int.cast_zero, sub_zero, ev_add, ev_smul, comp_t, ← ht, ← eG] at r3
  obtain ⟨n1', n2'⟩ := num_spec q5
  have x1 := rnd hP hG 4 ht1
  have hhi : (y : ℝ) → (2 ^ R.s * w ≤ ((lo + c.v + c.v : ℕ) : ℝ)) := fun _ => by push_cast; linarith only [c2]
  replace hhi := hhi 0
  generalize c.cg * 2 ^ R.S1 = cg at *
  generalize c.ce * 2 ^ R.S1 = ce at *
  generalize c.rg * 2 ^ R.S1 = rg at *
  generalize c.re * 2 ^ R.S1 = re at *
  generalize c.a * 2 ^ R.Sa = a at *
  generalize c.b * 2 ^ R.Sb = b at *
  generalize lo + c.v + c.v = hi at *
  generalize 4 * l1 iG / 2 ^ 48 + 6 * dl iG / 2 ^ 53 + 3 = rG at *
  generalize 8 * l1 iH / 2 ^ 48 + 6 * dl iH / 2 ^ 53 + 3 = rH at *
  generalize errK R.P R.Y n R.N = eK at *
  generalize ev (serA R.P R.Y n R.N) w = A at *
  generalize ev (serE R.P R.Y n R.N) w = Ep at *
  generalize l1 iH = lH at *
  generalize R.P = P at *
  dsimp only at n1' n2'
  -- `g`, `e`
  have u1 : |2 ^ P * gR n (w * R.Y) - cg| ≤ rg + ((R.N + 1 : ℕ) : ℝ) := by
    have := abs_sub_le (2 ^ P * gR n (w * R.Y)) A cg
    push_cast at r1 ⊢
    linarith only [this, g1, r1]
  have u2 : |2 ^ P * eR n (w * R.Y) - ce| ≤ re + (((n + R.Y) * (R.N + 1) : ℕ) : ℝ) := by
    have := abs_sub_le (2 ^ P * eR n (w * R.Y)) Ep ce
    push_cast at r2 ⊢
    linarith only [this, g2, r2]
  obtain ⟨u3, u4⟩ := near_abs u1
  obtain ⟨u5, u6⟩ := near_abs u2
  have ca : ∀ z : ℤ, |(z : ℝ)| = z.natAbs := fun z => by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [ca, abs_mul, abs_of_pos U0] at u3 u4 u5 u6
  set dA : ℝ := ((R.N + 1 : ℕ) : ℝ) with hdA
  set dE : ℝ := (((n + R.Y) * (R.N + 1) : ℕ) : ℝ)
  -- the errors
  have v1 : |pvF (fls gw) t - gR n (w * R.Y)| ≤ (a + dA) / 2 ^ P := by
    rw [le_div_iff₀ U0, mul_comm, ← abs_of_pos U0, ← abs_mul]
    have := abs_sub_le (2 ^ P * pvF (fls gw) t) A (2 ^ P * gR n (w * R.Y))
    rw [abs_sub_comm A] at this
    push_cast at r3 hdA
    rw [show 2 ^ P * pvF (fls gw) t + -1 * A = 2 ^ P * pvF (fls gw) t - A by ring] at r3
    rw [mul_sub, hdA]; linarith only [this, g1, r3]
  have v2 : |Real.pi * pvF (fls hw) t + hR n (w * R.Y)| ≤ (b + ((lH + eK : ℕ) : ℝ)) / (2 ^ P * 2 ^ 64) := by
    rw [le_div_iff₀ W0, mul_comm]; exact r4
  have hda : ∀ t', |t'| ≤ 1 → |t' - t| ≤ 6 / 2 ^ 53 →
      |pvF (fls gw) t' - gR n (w * R.Y)| + 4 / 2 ^ 48 * absF (fls gw) + 1 / 2 ^ 900 ≤ (a + dA + rG) / 2 ^ P := fun t' h1 h2 => by
    have := abs_sub_le (pvF (fls gw) t') (pvF (fls gw) t) (gR n (w * R.Y))
    have x := x1 t' h1 h2
    push_cast at x
    rw [add_div (_ + _)]; linarith only [this, x, v1]
  set mg : ℝ := (cg.natAbs : ℝ) + (rg + dA) with hmg
  set m : ℝ := max mg ((ce.natAbs : ℝ) + (re + dE)) with hm
  have dv : ∀ {x z : ℝ}, 2 ^ P * x ≤ z → x ≤ z / 2 ^ P := fun {x z} h => by rw [le_div_iff₀ U0, mul_comm]; exact h
  refine ⟨mg / 2 ^ P, m / 2 ^ P, (a + dA + rG) / 2 ^ P, (b + ((lH + eK : ℕ) : ℝ)) / (2 ^ P * 2 ^ 64), rH / 2 ^ P,
    max ((hi / 2 ^ R.s : ℝ) ^ n * ((R.Y ^ n : ℕ) : ℝ)) 1,
    ⟨dv u3, div_le_div_of_nonneg_right (le_max_left _ _) U0.le, dv (u5.trans (le_max_right _ _)), hda, v2, fun t' h1 h2 => ?_,
      le_max_right _ _, ?_, ?_, ?_⟩⟩
  · have := x2 t' h1 h2; push_cast at this ⊢; exact this
  · refine le_trans ?_ (le_max_left _ _)
    rw [mul_pow, Nat.cast_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w0 ?_ n) (by positivity)
    rw [le_div_iff₀ s0, mul_comm]; exact hhi
  · refine le_of_mul_le_mul_left ?_ U0
    calc _ = 2 ^ 27 * (a + dA + rG + (mg + (a + dA + rG)) / 2 ^ 46) := by field_simp
      _ ≤ _ := n1'
      _ ≤ _ := by rw [mul_add]; exact add_le_add u4 u6
  · refine le_of_mul_le_mul_left ?_ (mul_pos U0 U0)
    rw [mul_one]
    refine le_trans (le_of_eq ?_) n2'
    field_simp

end Mathri.Special.BesselN.F32
