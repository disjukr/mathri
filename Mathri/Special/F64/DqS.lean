/-
Signed pairs of doubles by absolute errors: `Ps E B p X` says that the pair `p` is within `E` of `X`, `|X| ≤ B`, with the
low part below `5/4·2^-53·B`. A difference of two positive pairs (`Ps.sub`), its product with a positive pair (`Ps.mul`) and
its quotient by one (`Ps.div`).
-/
module

public import Mathri.Special.F64.DqSQuo
public import Mathri.Special.F64.DqDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k E B : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

/-- **The quotient by a positive pair.** Its low part is a few ulps of the high part. -/
theorem Ps.div (b : Bool) (hp : Ps E B p X) (hq : Prn k m q Y) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 40) (hE : E ≤ 1 / 2 ^ 52 * B) (E0 : 0 ≤ E)
    (Bl : 1 / 2 ^ 180 ≤ B) (B1 : B ≤ 32) (hm : m ≤ 180) (hBY : B / Y ≤ 32) :
    Fin64 (pDiv b p q).1 ∧ Fin64 (pDiv b p q).2 ∧ |val (pDiv b p q).1| ≤ (1 + 1 / 2 ^ 40) * (B / Y) ∧
      |val (pDiv b p q).2| ≤ 6 / 2 ^ 53 * (B / Y) ∧
      |val (pDiv b p q).1 + val (pDiv b p q).2 - X / Y| ≤ E / Y * (1 + 1 / 2 ^ 50) + (k + 80) / 2 ^ 100 * (B / Y) := by
  have Y0 := hq.pos
  have B0 : 0 < B := lt_of_lt_of_le (by positivity) Bl
  have Z0 : 0 < B / Y := div_pos B0 Y0
  have hx := hp.head (by linarith only [hE, B0])
  obtain ⟨y0, y1, y2⟩ := hq.head_bounds (hk.trans (by norm_num))
  obtain ⟨fo, vo⟩ := dq_one_ok
  have y3 : val q.1 ≤ 64 := by linarith only [y1, hq.hi, Y0]
  have y4 : (1 : ℝ) / 2 ^ 181 ≤ val q.1 := by
    have : (1 : ℝ) / 2 ^ 180 ≤ Y := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)) hq.lo
    linarith only [this, y2, (by norm_num : (1 : ℝ) / 2 ^ 181 = 1 / 2 ^ 180 / 2)]
  have hv0 : 0 < 1 / val q.1 := by positivity
  have hv1 : 1 / val q.1 ≤ 2 ^ 181 := by
    rw [div_le_iff₀ y0]; linarith only [y4, (by norm_num : (2 : ℝ) ^ 181 * (1 / 2 ^ 181) = 1)]
  have hv2 : 1 / 64 ≤ 1 / val q.1 := one_div_le_one_div_of_le y0 y3
  have Yy : Y ≤ (1 + 1 / 2 ^ 46) * val q.1 := by linarith only [y2, Y0, y0]
  have tB : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * B := by linarith only [Bl, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * (1 / 2 ^ 180))]
  have tZ : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (B / Y) := by
    have : B / 32 ≤ B / Y := div_le_div_of_nonneg_left B0.le Y0 hq.hi
    linarith only [tB, this, B0]
  -- a quotient by `y` against `B/Y`
  have V : ∀ {t c : ℝ}, |t| ≤ c * B → 0 ≤ c → |t / val q.1| ≤ (1 + 1 / 2 ^ 46) * c * (B / Y) := by
    intro t c ht c0
    rw [abs_div, abs_of_pos y0, div_le_iff₀ y0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ Y0]
    have := mul_le_mul ht Yy Y0.le (by positivity)
    linarith only [this]
  have hz := V hx (by norm_num)
  have xyz : val p.1 / val q.1 = val p.1 * (1 / val q.1) := by ring
  -- the reciprocal
  obtain ⟨fi, ei⟩ := op_quo fo hq.fh y0.ne' (by
    rw [vo, abs_of_pos hv0]; linarith only [hv1, (by norm_num : (2 : ℝ) ^ 181 ≤ 2 ^ 1000)])
  rw [vo, abs_of_pos hv0] at ei
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / val q.1) := by
    linarith only [hv2, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 64))]
  replace ei : |val (d64 0x3ff0000000000000 / q.1) - 1 / val q.1| ≤ 17 / 16 / 2 ^ 53 * (1 / val q.1) := by linarith only [ei, ti, hv0]
  set i := d64 0x3ff0000000000000 / q.1 with hi
  have xi : |val p.1 * val i - val p.1 / val q.1| ≤ 17 / 16 / 2 ^ 53 * |val p.1 / val q.1| := by
    rw [xyz, ← mul_sub, abs_mul, abs_mul, abs_of_pos hv0]
    refine (mul_le_mul_of_nonneg_left ei (abs_nonneg _)).trans (le_of_eq (by ring))
  have xi1 : |val p.1 * val i| ≤ (1 + 1 / 2 ^ 40) * (B / Y) := by
    have := abs_sub_abs_le_abs_sub (val p.1 * val i) (val p.1 / val q.1)
    linarith only [this, xi, hz, Z0]
  obtain ⟨fQ, -, eQ⟩ := op_mul hp.fh fi (by linarith only [xi1, hBY, Z0, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)])
  have hQ : |val (p.1 * i) - val p.1 / val q.1| ≤ 10 / 4 / 2 ^ 53 * (B / Y) := by
    have := abs_add_le (val (p.1 * i) - val p.1 * val i) (val p.1 * val i - val p.1 / val q.1)
    rw [sub_add_sub_cancel] at this
    linarith only [this, eQ, xi, xi1, hz, tZ, Z0]
  set Q := p.1 * i with hQd
  have Q1 : |val Q| ≤ (1 + 1 / 2 ^ 39) * (B / Y) := by
    have := abs_sub_abs_le_abs_sub (val Q) (val p.1 / val q.1)
    linarith only [this, hQ, hz, Z0]
  -- the residual: its size, then its error
  have BY : B / Y * val q.1 ≤ (1 + 1 / 2 ^ 47) * B := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Y0]
    have := mul_le_mul_of_nonneg_left y1 B0.le
    linarith only [this]
  have eR : |val p.1 - val Q * val q.1| ≤ 3 / 2 ^ 53 * B := by
    have e : val p.1 - val Q * val q.1 = -(val Q - val p.1 / val q.1) * val q.1 := by field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_pos y0]
    have := mul_le_mul_of_nonneg_right hQ y0.le
    linarith only [this, BY, B0]
  have hQq : |val Q * val q.1| ≤ 9 / 8 * B := by
    rw [abs_mul, abs_of_pos y0]
    have := mul_le_mul_of_nonneg_right Q1 y0.le
    linarith only [this, BY, B0]
  have big : (64 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have t299 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 110 * B := by linarith only [Bl, (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 110 * (1 / 2 ^ 180))]
  obtain ⟨fR, hR⟩ : Fin64 (pRes b Q q.1 p.1) ∧ |val (pRes b Q q.1 p.1) - (val p.1 - val Q * val q.1)| ≤ 2 / 2 ^ 102 * B := by
    have a := abs_le.1 eR
    cases b
    · obtain ⟨f1, f2, e1, e2⟩ := mulE_near false fQ hq.fh (by linarith only [Q1, hBY, Z0, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)])
        (by rw [abs_of_pos y0]; linarith only [y3, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)]) (by linarith only [hQq, B1, (by norm_num : (64 : ℝ) ≤ 2 ^ 11)])
      have a1 := abs_le.1 e1
      have a2 := abs_le.1 e2
      have d1 : |val p.1 - val (Q * q.1)| ≤ 5 / 2 ^ 53 * B := by
        rw [abs_le]; constructor <;> linarith only [a.1, a.2, a1.1, a1.2, hQq, tB, B0]
      obtain ⟨f3, -, e3⟩ := op_sub hp.fh f1 (by linarith only [d1, B1, B0, big])
      have a3 := abs_le.1 e3
      have d := abs_le.1 d1
      have d2 : |val (p.1 - Q * q.1) - val (mulE false Q q.1 (Q * q.1))| ≤ 8 / 2 ^ 53 * B := by
        rw [abs_le]
        constructor <;> linarith only [d.1, d.2, d1, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hQq, tB, t299, B0]
      obtain ⟨f4, -, e4⟩ := op_sub f3 f2 (by linarith only [d2, B1, B0, big])
      have a4 := abs_le.1 e4
      refine ⟨f4, ?_⟩
      change |val (p.1 - Q * q.1 - mulE false Q q.1 (Q * q.1)) - _| ≤ _
      rw [abs_le]
      constructor <;> linarith only [d1, d2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, hQq, tB, t299, B0]
    · have r : val (-Q) * val q.1 + val p.1 = val p.1 - val Q * val q.1 := by rw [val_neg fQ]; ring
      obtain ⟨f, e⟩ := op_fma (neg_fin fQ) hq.fh hp.fh (by rw [r]; linarith only [eR, B1, B0, big])
      rw [r] at e
      exact ⟨f, by change |val (ExecFloat.Binary.fma (-Q) q.1 p.1) - _| ≤ _; linarith only [e, eR, tB, B0]⟩
  have hQy : |val (-Q) * val q.2| ≤ 9 / 8 / 2 ^ 49 * B := by
    rw [val_neg fQ, neg_mul, abs_neg, abs_mul]
    refine (mul_le_mul Q1 hq.nm' (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 39) * (B / Y) * (1 / 2 ^ 50 * Y) = (1 + 1 / 2 ^ 39) * (1 / 2 ^ 50) * B by field_simp]
    exact mul_le_mul_of_nonneg_right (by norm_num) B0.le
  obtain ⟨fW, hW⟩ := pFm_spec b (neg_fin fQ) hq.fl hp.fl hQy (by linarith only [hp.ln', B0]) (by linarith only [B1, B0, (by norm_num : (64 : ℝ) ≤ 2 ^ 100)])
  rw [val_neg fQ] at hW hQy
  have r1 := abs_le.1 hR
  have r2 := abs_le.1 hW
  have r3 := abs_le.1 eR
  have r4 := abs_le.1 hQy
  have r5 := abs_le.1 hp.ln'
  have sb : |val (pRes b Q q.1 p.1) + val (pFm b (-Q) q.2 p.2)| ≤ 40 / 2 ^ 53 * B := by
    rw [abs_le]
    constructor <;> linarith only [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, tB, B0]
  obtain ⟨fs, -, es⟩ := op_add fR fW (by linarith only [sb, B1, B0, big])
  have r6 := abs_le.1 es
  have hs : |val (pRes b Q q.1 p.1 + pFm b (-Q) q.2 p.2) - (val p.1 - val Q * val q.1 + (-val Q * val q.2 + val p.2))| ≤ 40 / 2 ^ 102 * B := by
    rw [abs_le]
    constructor <;> linarith only [r1.1, r1.2, r2.1, r2.2, r6.1, r6.2, sb, tB, B0]
  set S := pRes b Q q.1 p.1 + pFm b (-Q) q.2 p.2 with hS
  have si : |val S * val i - val S / val q.1| ≤ 17 / 16 / 2 ^ 53 * |val S / val q.1| := by
    rw [show val S * val i - val S / val q.1 = val S * (val i - 1 / val q.1) by ring, abs_mul]
    refine (mul_le_mul_of_nonneg_left ei (abs_nonneg _)).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos y0]; ring
  have Sb : |val S / val q.1| ≤ B / Y := by
    refine (V (c := 1 / 2) ?_ (by norm_num)).trans (by linarith only [Z0])
    have := abs_sub_abs_le_abs_sub (val S) (val (pRes b Q q.1 p.1) + val (pFm b (-Q) q.2 p.2))
    linarith only [this, es, sb, tB, B0]
  have si1 : |val S * val i| ≤ (1 + 1 / 2 ^ 50) * |val S / val q.1| := by
    have := abs_sub_abs_le_abs_sub (val S * val i) (val S / val q.1)
    linarith only [this, si, abs_nonneg (val S / val q.1)]
  obtain ⟨fL, -, eL⟩ := op_mul fs fi (by linarith only [si1, Sb, hBY, abs_nonneg (val S / val q.1), big])
  have hL : |val (S * i) - val S / val q.1| ≤ 5 / 2 / 2 ^ 53 * |val S / val q.1| + 1 / 2 ^ 110 * (B / Y) := by
    have := abs_add_le (val (S * i) - val S * val i) (val S * val i - val S / val q.1)
    rw [sub_add_sub_cancel] at this
    linarith only [this, eL, si, si1, tZ, Z0, abs_nonneg (val S / val q.1)]
  obtain ⟨g1, g2, g3⟩ := sdiv_real B0 Y0 y0 hp.hB hp.ln hq.nm hp.err hq.err E0 (by positivity) hE (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) hQ hs hL
  exact ⟨fQ, fL, g1, g2, by rw [show (k + 80) / 2 ^ 100 = k / 2 ^ 100 + 80 / 2 ^ 100 by ring]; exact g3⟩

end Mathri.Special.F64
