/-
The integral of the first kind after the halvings of the binary64 `ellint_3`: `F = 2ⁱ·sin φ/√A·(1 + G)` with `3A = x + y + z`
(`F_rest`, `fEnd_ok`).
-/
module

public import Mathri.Special.Ellint3.F64.Step
public import Mathri.Special.Ellint3.F64.Ser
import Mathri.Special.Ellint3.F64.EndS
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real Mathri.Real.EllSer

set_option exponentiation.threshold 2000

variable {N m σ : ℝ}

/-- `F` after `i` halvings. -/
theorem F_rest (h : StZ m σ 1) (s0 : 0 < σ) (i : ℕ) (hz : 59 * σ ≤ zs m σ i) {W : ℝ} (hW : W = 3 * zs m σ i - (1 + m) * σ) :
    ∃ G, incF m (Real.arcsin √σ) = √σ * 2 ^ i / √(W * (1 / 3)) * (1 + G) ∧ 174 * σ ≤ W ∧
      |G - (itM [(1 - m + m ^ 2) / 3 * (3 * (σ / W)) ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) / 27 * (3 * (σ / W)) ^ 3] 0 serG - 1)| ≤ 1 / 2 ^ 58 ∧
      |G| ≤ 3 / 2 ^ 18 := by
  have z := zs_st h i
  have m1 := h.m1
  have m0 := h.m0
  have W1 : 174 * σ ≤ W := by
    have : (1 + m) * σ ≤ 2 * σ := mul_le_mul_of_nonneg_right (by linarith only [m1]) s0.le
    rw [hW]; linarith only [this, hz, s0]
  have W0 : 0 < W := by linarith only [W1, s0]
  have T1 : 3 * (σ / W) ≤ 1 / 58 := by
    rw [← mul_div_assoc, div_le_div_iff₀ W0 (by norm_num)]; linarith only [W1]
  have T : 3 * (σ / W) = σ / (zs m σ i - (1 + m) / 3 * σ) := by
    rw [show W = 3 * (zs m σ i - (1 + m) / 3 * σ) by rw [hW]; ring] at W0 ⊢
    have : 0 < zs m σ i - (1 + m) / 3 * σ := by linarith only [W0]
    field_simp
  have c1 := incF_chain h i
  rw [F_end z (by linarith only [hz, s0]) T] at c1
  have L := serG_le m0 m1 (by positivity) T1
  have k : √(3 * (σ / W)) = √σ / √(W * (1 / 3)) := by rw [← Real.sqrt_div s0.le]; congr 1; field_simp
  have e := serG_err L
  have g := serG_sz L
  generalize (∫ w in (0 : ℝ)..1, w ^ 0 * _) = J at c1 e
  have a := abs_le.1 e
  have b := abs_le.1 g
  refine ⟨J - 1, ?_, W1, ?_, ?_⟩
  · rw [c1, k]; ring
  · rw [show ∀ y : ℝ, J - 1 - (y - 1) = J - y from fun y => by ring]; exact e.trans (by norm_num)
  · rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2]

/-- `1/3`. -/
def pTd : Pair := (d64 0x3fd5555555555555, d64 0x3c75555555555555)

theorem pTd_wp : Wp 1 (9 / 8) 60 pTd (1 / 3) := by
  have h1 := of_decodes (w := 0x3fd5555555555555) (q := 6004799503160661 / 2 ^ 54) (by decide +kernel)
  have h2 := of_decodes (w := 0x3c75555555555555) (q := 6004799503160661 / 2 ^ 108) (by decide +kernel)
  have a : |(1 / 3 : ℝ)| = 1 / 3 := abs_of_pos (by norm_num)
  refine ⟨h1.1, h2.1, .inr (by rw [a]; norm_num), by rw [a]; norm_num, ?_, ?_⟩
  · change |val (d64 0x3c75555555555555)| ≤ _
    rw [h2.2, a]; push_cast; rw [abs_of_pos (by norm_num)]; norm_num
  · change |val (d64 0x3fd5555555555555) + val (d64 0x3c75555555555555) - 1 / 3| ≤ _
    rw [h1.2, h2.2, a]; push_cast; rw [abs_of_neg (by norm_num)]; norm_num

/-- `F` from the sum `A3 = x + y + z`. -/
def fEnd (b : Bool) (sn s2 m A3 : Pair) (w : Binary64) : Pair :=
  let f := ge b (s2.1 / A3.1) m.1
  let F := pNrm (pDiv b (pSc sn w) (pSqrt b (pMul b A3 pTd)))
  pF2 F.1 (pFm b F.1 f F.2)

variable {κ k2 l : ℝ} {i nN : ℕ} {s2 mp sn A3 : Pair} {h : HV} {w : Binary64}

/-- The sum `x + y + z`. -/
def hA (h : HV) : Pair := pNrm (rAdd (rAdd h.x h.y) h.z)

theorem hA_ok (o : HOk κ l N m σ (zs m σ i) h) (st : StZ m σ 1) (hi : i ≤ 10) (hk : κ ≤ 2 ^ 45) (l0 : 0 ≤ l) (hl : l ≤ 2 ^ 8 - 6) {W : ℝ}
    (hW : W = 3 * zs m σ i - (1 + m) * σ) :
    Wp (κ + 2 ^ 8) (9 / 8) 132 (hA h) W ∧ 1 ≤ W ∧ W ≤ 2 ^ 22 := by
  have z := zs_st st i
  obtain ⟨z1, z2⟩ := zs_ge st i
  have x0 := sub_nonneg.2 z.x
  have y0 := z.y.le
  have a := o.hx.radd o.hy (mul_nonneg x0 y0) (hk.trans (by norm_num)) (by linarith only [hl]) l0 (by norm_num)
  have c := a.radd (o.hz.mono (by linarith only [] : κ ≤ κ + 2 ^ 7) (by linarith only [] : l ≤ l + 2) (by norm_num)) (mul_nonneg (add_nonneg x0 y0) z.z0.le)
    (by norm_num at hk ⊢; linarith only [hk]) (by linarith only [hl]) (by linarith only [l0]) (by norm_num)
  have e : zs m σ i - σ + (zs m σ i - m * σ) + zs m σ i = W := by rw [hW]; ring
  rw [e] at c
  refine ⟨(c.nrm (by norm_num at hk ⊢; linarith only [hk]) (by linarith only [hl]) (by norm_num)).mono (by linarith only []) le_rfl (by norm_num), ?_, ?_⟩
  · rw [← e]; linarith only [x0, y0, z1]
  · have q : (4 : ℝ) ^ i ≤ 2 ^ 20 := (pow_le_pow_right₀ (by norm_num) hi).trans (by norm_num)
    have := mul_nonneg (by linarith only [st.m0] : 0 ≤ 1 + m) st.s0
    rw [hW]; linarith only [this, z2, q]

/-- A quotient `σ/W ≤ 1/174`. -/
theorem hQ_ok {W : ℝ} (hs2 : Wp k2 (9 / 8) nN s2 σ) (hk2 : k2 ≤ 2 ^ 46) (s0 : 0 < σ) (W0 : 1 ≤ W) (hA : Wp κ (9 / 8) 132 A3 W) (hk : κ ≤ 2 ^ 46)
    (hT : σ / W ≤ 1 / 174) : Fin64 (s2.1 / A3.1) ∧ |val (s2.1 / A3.1) - σ / W| ≤ 5 / 2 ^ 53 * (σ / W) + 1 / 2 ^ 1000 := by
  have W0' : 0 < W := by linarith only [W0]
  obtain ⟨x, x2, h2, h1, ex, -⟩ := hs2.parts s0.ne'
  obtain ⟨y, y2, h2', h1', ey, -⟩ := hA.parts W0'.ne'
  have k' : ∀ {k : ℝ}, k ≤ 2 ^ 46 → k / 2 ^ 100 ≤ (1 / 2) / 2 ^ 53 := fun h => (div_le_div_of_nonneg_right h (by positivity)).trans (by norm_num)
  have hx : |x| ≤ (13 / 8) / 2 ^ 53 := by
    have := abs_sub (x + x2) x2
    rw [add_sub_cancel_right] at this
    linarith only [this, h1, h2, k' hk2]
  have hy : |y| ≤ (13 / 8) / 2 ^ 53 := by
    have := abs_sub (y + y2) y2
    rw [add_sub_cancel_right] at this
    linarith only [this, h1', h2', k' hk]
  have lb : (13 / 8 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 44 := by norm_num
  have x' := abs_le.1 hx
  have y' := abs_le.1 (hy.trans lb)
  have q : 0 < 1 + y := by linarith only [y'.1]
  have T0 : 0 < σ / W := by positivity
  have v : val s2.1 / val A3.1 = σ / W * ((1 + x) / (1 + y)) := by rw [ex, ey]; field_simp
  have t : |(1 + x) / (1 + y) - 1| ≤ (7 / 2) / 2 ^ 53 := by
    rw [show (1 + x) / (1 + y) - 1 = (x - y) / (1 + y) by field_simp; ring, abs_div, abs_of_pos q, div_le_iff₀ q]
    have a := abs_sub x y
    linarith only [a, hx, hy, y'.1]
  have t' := abs_le.1 (t.trans (by norm_num : _ ≤ (1 : ℝ) / 16))
  have b0 : val A3.1 ≠ 0 := by rw [ey]; positivity
  have p0 : 0 < σ / W * ((1 + x) / (1 + y)) := mul_pos T0 (by linarith only [t'.1])
  have p1 := mul_le_mul_of_nonneg_left (by linarith only [t'.2] : (1 + x) / (1 + y) ≤ 17 / 16) T0.le
  obtain ⟨f, e⟩ := op_quo hs2.fh hA.fh b0 (by rw [v, abs_of_pos p0]; linarith only [p1, hT, (by norm_num : (1 : ℝ) ≤ 2 ^ 1000)])
  refine ⟨f, ?_⟩
  rw [v, abs_of_pos p0] at e
  have := abs_add_le (val (s2.1 / A3.1) - σ / W * ((1 + x) / (1 + y))) (σ / W * ((1 + x) / (1 + y) - 1))
  rw [show val (s2.1 / A3.1) - σ / W * ((1 + x) / (1 + y)) + σ / W * ((1 + x) / (1 + y) - 1) = val (s2.1 / A3.1) - σ / W by ring, abs_mul (σ / W), abs_of_pos T0] at this
  have r := mul_le_mul_of_nonneg_left t T0.le
  linarith only [this, r, e, p1, T0]

/-- **`F`.** -/
theorem fEnd_ok (b : Bool) (st : StZ m σ 1) (s0 : 0 < σ) (hz : 59 * σ ≤ zs m σ i) {W : ℝ} (hW : W = 3 * zs m σ i - (1 + m) * σ) (W0 : 1 ≤ W) (W2 : W ≤ 2 ^ 22)
    (hA : Wp κ (9 / 8) 132 A3 W) (k0 : 0 ≤ κ) (hk : κ ≤ 2 ^ 45) (hi : i ≤ 10)
    (hs2 : Wp k2 (9 / 8) nN s2 σ) (hk2 : k2 ≤ 2 ^ 46) (hm : Wp k2 (9 / 8) nN mp m) {ks : ℝ} (hs : Wp ks (5 / 4) 70 sn √σ) (ks0 : 0 ≤ ks) (hks : ks ≤ 2 ^ 44)
    (fw : Fin64 w) (hw : val w = 2 ^ i) :
    Wp (ks + κ / 2 + 17 / 16 * 2 ^ 42 + 2 ^ 39) (9 / 8) 91 (fEnd b sn s2 mp A3 w) (incF m (Real.arcsin √σ)) := by
  have W0' : 0 < W := by linarith only [W0]
  obtain ⟨G, eF, W1, eG, hG⟩ := F_rest st s0 i hz hW
  have m0 := st.m0
  have em : |val mp.1 - m| ≤ 1 / 2 ^ 52 := by
    have a := hm.head_err
    rw [abs_of_nonneg m0] at a
    have k2' : k2 / 2 ^ 100 ≤ (1 / 2) / 2 ^ 53 := (div_le_div_of_nonneg_right hk2 (by positivity)).trans (by norm_num)
    refine a.trans ((mul_le_mul (by linarith only [k2'] : _ ≤ 2 / (2 : ℝ) ^ 53) st.m1 m0 (by positivity)).trans (by norm_num))
  have T1 : σ / W ≤ 1 / 174 := by rw [div_le_div_iff₀ W0' (by norm_num)]; linarith only [W1]
  obtain ⟨ft, et⟩ := hQ_ok hs2 hk2 s0 W0 hA (hk.trans (by norm_num)) T1
  have et := et.trans (by linarith only [T1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90)] : _ ≤ (1 : ℝ) / 2 ^ 57)
  obtain ⟨fg, eg⟩ := ge_spec b ft hm.fh (by positivity) T1 et em m0 st.m1
  have ef : |val (ge b (s2.1 / A3.1) mp.1) - G| ≤ 17 / 16 / 2 ^ 58 := by
    have a := abs_le.1 eg; have d := abs_le.1 eG
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, d.1, d.2]
  have R := Real.sqrt_pos.2 s0
  have a := hA.mul b pTd_wp hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h => absurd h (by
    rintro (h | h)
    · exact W0'.ne' h
    · norm_num at h))
  have A0 : 0 < W * (1 / 3) := by positivity
  have r := a.sqrt b A0 (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by norm_num)
  have hs' := hs.sc fw hw (hks.trans (by norm_num)) (by norm_num) (by omega)
  have R0 := Real.sqrt_pos.2 A0
  have q := (hs'.mono (n' := 80) le_rfl le_rfl (by omega)).div b r (hks.trans (by norm_num)) (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) R0.ne'
  have r1 : √(W * (1 / 3)) ≤ 2 ^ 11 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith only [W2, W0, (by norm_num : ((2 : ℝ) ^ 11) ^ 2 = 2 ^ 22)]⟩
  have r2 : 1 / 2 ≤ √(W * (1 / 3)) := Real.le_sqrt_of_sq_le (by linarith only [W0])
  obtain ⟨-, v1, v2⟩ := hs.nz R.ne'
  rw [abs_of_pos R] at v1 v2
  have p1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have p2 : (2 : ℝ) ^ i ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) hi
  have Q0 : 0 < √σ * 2 ^ i / √(W * (1 / 3)) := by positivity
  have q' := (q.size (n' := 90) (.inr (by
      rw [abs_of_pos Q0, le_div_iff₀ R0]
      have := mul_le_mul v1 p1 zero_le_one R.le
      linarith only [this, r1])) (by
      rw [abs_of_pos Q0, div_le_iff₀ R0]
      have := mul_le_mul v2 p2 (by positivity) (by positivity)
      linarith only [this, r2])).nrm (by norm_num at hk hks ⊢; linarith only [hk, hks]) (by norm_num) (by norm_num)
  have F := mul1_ok b q' (by norm_num at hk hks ⊢; linarith only [hk, hks]) (by norm_num) le_rfl Q0 fg ef (by norm_num) hG (by positivity)
  rw [eF]
  exact F.mono (by norm_num; linarith only []) le_rfl le_rfl

end Mathri.Special.Ellint3.F64
