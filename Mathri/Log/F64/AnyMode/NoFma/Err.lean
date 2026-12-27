/-
The error of the programs of every rounding mode without FMA of the binary64 `log`, `log2` and `log10`
(`Mathri.Log.lnaCRFn`), on real numbers: `Mathri.Log.lf_quintM`, `lf_sumM` and `lf_widthM` with each
fused operation rounded twice.
-/
module

public import Mathri.Log.F64.AnyMode.CrErr

@[expose] public section

namespace Mathri.Log

set_option exponentiation.threshold 2000

/-- `x·y + z` in two roundings. -/
abbrev RndM2 (r x z : ℝ) : Prop := ∃ m, RndM m x ∧ RndM r (m + z)

theorem RndM2.abs_le {r x z X Z : ℝ} (h : RndM2 r x z) (hx : |x| ≤ X) (hz : |z| ≤ Z) (_hX : X ≤ 1)
    (_hZ : Z ≤ 2) : |r - (x + z)| ≤ (2001 / 1000 * X + 1001 / 1000 * Z) / 2 ^ 52 + 1 / 2 ^ 197 ∧
      |r| ≤ 1001 / 1000 * (X + Z) + 1 / 2 ^ 196 := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨d1, b1⟩ := h1.abs_le hx
  have X0 := (abs_nonneg _).trans hx
  have Z0 := (abs_nonneg _).trans hz
  have hmz : |m + z| ≤ X + X / 2 ^ 52 + 1 / 2 ^ 199 + Z := by
    have := abs_add_le m z; linarith only [this, b1, hz]
  obtain ⟨d2, b2⟩ := h2.abs_le hmz
  have d : |r - (x + z)| ≤ (2001 / 1000 * X + 1001 / 1000 * Z) / 2 ^ 52 + 1 / 2 ^ 197 := by
    have := abs_add_le (r - (m + z)) (m - x)
    rw [show r - (m + z) + (m - x) = r - (x + z) by ring] at this
    linarith only [this, d1, d2, X0, Z0]
  refine ⟨d, ?_⟩
  have h3 := abs_sub_abs_le_abs_sub r (x + z)
  have h4 := abs_add_le x z
  linarith only [h3, h4, d, hx, hz, X0, Z0]

/-- **The quintic** by Estrin's scheme without FMA, in any mode. -/
theorem lna_quint {B v v2 p0 p1 p2 p3 p4 p5 t1 t2 t3 t4 q : ℝ} (hB0 : 1 / 5 ≤ B)
    (hB1 : B ≤ 3 / 4) (hv : |v| ≤ 3 / 512) (h0 : |p0| ≤ B) (h1 : |p1| ≤ B) (h2 : |p2| ≤ B)
    (h3 : |p3| ≤ B) (h4 : |p4| ≤ B) (h5 : |p5| ≤ B) (hvv : RndM v2 (v * v))
    (ht1 : RndM2 t1 (v * p5) p4) (ht2 : RndM2 t2 (v * p3) p2) (ht4 : RndM2 t4 (v * p1) p0)
    (ht3 : RndM2 t3 (v2 * t1) t2) (hq : RndM2 q (v2 * t3) t4) :
    |q - quintR p0 p1 p2 p3 p4 p5 v| ≤ 45 / 10 * B / 2 ^ 53 ∧ |q| ≤ 102 / 100 * B ∧
      |v2| ≤ 1 / 2 ^ 14 := by
  have hW : |v * v| ≤ 9 / 262144 := by
    rw [abs_mul]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨e2, b2⟩ := hvv.abs_le hW
  have b2' : |v2| ≤ 1 / 2 ^ 14 := b2.trans (by norm_num)
  have vp : ∀ p : ℝ, |p| ≤ B → |v * p| ≤ 3 / 512 * B := fun p hp => by
    rw [abs_mul]; exact mul_le_mul hv hp (abs_nonneg _) (by norm_num)
  have small : 3 / 512 * B ≤ 1 := by linarith only [hB1]
  have hB2 : B ≤ 2 := by linarith only [hB1]
  obtain ⟨e1, b1⟩ := ht1.abs_le (vp _ h5) h4 small hB2
  obtain ⟨e3, b3⟩ := ht2.abs_le (vp _ h3) h2 small hB2
  obtain ⟨e4, b4⟩ := ht4.abs_le (vp _ h1) h0 small hB2
  have b1' : |t1| ≤ 101 / 100 * B := by linarith only [b1, hB0]
  have b3' : |t2| ≤ 101 / 100 * B := by linarith only [b3, hB0]
  have vt : ∀ t T : ℝ, |t| ≤ T → 0 ≤ T → |v2 * t| ≤ 1 / 2 ^ 14 * T := fun t T ht _ => by
    rw [abs_mul]; exact mul_le_mul b2' ht (abs_nonneg _) (by norm_num)
  have T0 : 0 ≤ 101 / 100 * B := by linarith only [hB0]
  obtain ⟨e5, b5⟩ := ht3.abs_le (vt _ _ b1' T0) b3' (by linarith only [hB1]) (by linarith only [hB1])
  have b5' : |t3| ≤ 102 / 100 * B := by linarith only [b5, hB0]
  have T1 : 0 ≤ 102 / 100 * B := by linarith only [hB0]
  have b4' : |t4| ≤ 101 / 100 * B := by linarith only [b4, hB0]
  obtain ⟨e6, b6⟩ := hq.abs_le (vt _ _ b5' T1) b4' (by linarith only [hB1]) (by linarith only [hB1])
  refine ⟨?_, by linarith only [b6, hB0], b2'⟩
  -- the propagation: each difference is damped by `v` or `v²`
  have c1 : |v2 * t1 - v * v * (v * p5 + p4)| ≤ 1 / 2 ^ 63 * B := by
    have e : v2 * t1 - v * v * (v * p5 + p4) = (v2 - v * v) * t1 + v * v * (t1 - (v * p5 + p4)) := by
      ring
    rw [e]
    have h := abs_add_le ((v2 - v * v) * t1) (v * v * (t1 - (v * p5 + p4)))
    rw [abs_mul, abs_mul (v * v)] at h
    have m1 := mul_le_mul e2 b1' (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul hW e1 (abs_nonneg _) (by norm_num)
    linarith only [h, m1, m2, hB0]
  have d1 : |t3 - (v * v * (v * p5 + p4) + (v * p3 + p2))| ≤ 3 / 2 ^ 52 * B := by
    have e : t3 - (v * v * (v * p5 + p4) + (v * p3 + p2)) = (t3 - (v2 * t1 + t2)) +
        (v2 * t1 - v * v * (v * p5 + p4)) + (t2 - (v * p3 + p2)) := by ring
    rw [e]
    have h := abs_add_le ((t3 - (v2 * t1 + t2)) + (v2 * t1 - v * v * (v * p5 + p4)))
      (t2 - (v * p3 + p2))
    have h' := abs_add_le (t3 - (v2 * t1 + t2)) (v2 * t1 - v * v * (v * p5 + p4))
    linarith only [h, h', e5, c1, e3, hB0]
  have c2 : |v2 * t3 - v * v * (v * v * (v * p5 + p4) + (v * p3 + p2))| ≤ 1 / 2 ^ 63 * B := by
    have e : v2 * t3 - v * v * (v * v * (v * p5 + p4) + (v * p3 + p2)) = (v2 - v * v) * t3 +
        v * v * (t3 - (v * v * (v * p5 + p4) + (v * p3 + p2))) := by ring
    rw [e]
    have h := abs_add_le ((v2 - v * v) * t3) (v * v * (t3 - (v * v * (v * p5 + p4) + (v * p3 + p2))))
    rw [abs_mul, abs_mul (v * v)] at h
    have m1 := mul_le_mul e2 b5' (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul hW d1 (abs_nonneg _) (by norm_num)
    linarith only [h, m1, m2, hB0]
  have e : q - quintR p0 p1 p2 p3 p4 p5 v = (q - (v2 * t3 + t4)) +
      (v2 * t3 - v * v * (v * v * (v * p5 + p4) + (v * p3 + p2))) + (t4 - (v * p1 + p0)) := by
    unfold quintR; ring
  rw [e]
  have h := abs_add_le ((q - (v2 * t3 + t4)) +
    (v2 * t3 - v * v * (v * v * (v * p5 + p4) + (v * p3 + p2)))) (t4 - (v * p1 + p0))
  have h' := abs_add_le (q - (v2 * t3 + t4))
    (v2 * t3 - v * v * (v * v * (v * p5 + p4) + (v * p3 + p2)))
  linarith only [h, h', e6, c2, e4, hB0]

/-- **The sum** without FMA, in any mode. -/
theorem lna_sum {B φ W v2 q Q G M h e1 a l0 l Y st : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 3 / 4)
    (hW0 : 0 ≤ W) (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M)
    (hv2 : RndM v2 W) (hqQ : |q - Q| ≤ 45 / 10 * B / 2 ^ 53) (hq : |q| ≤ 102 / 100 * B)
    (hG : |W * Q - G| ≤ φ / 2 ^ 53 * W) (hh : RndM h st) (he1 : RndM e1 (st - h))
    (ha : |a| ≤ M / 2 ^ 20) (hY : |st + a + G - Y| ≤ 6 * M / 2 ^ 70)
    (hl0 : RndM l0 (e1 + a)) (hl : RndM2 l (v2 * q) l0) :
    |h + l - Y| ≤ (11 * B + φ) / 2 ^ 53 * W + (7 / 2 ^ 70) * M ∧
      |l| ≤ 104 / 100 * B * W + M / 2 ^ 19 := by
  have hh' : |st - h| ≤ M / 2 ^ 52 + 1 / 2 ^ 199 := by
    rw [abs_sub_comm, hM]; exact hh
  obtain ⟨d1, b1⟩ := he1.abs_le hh'
  have be1 : |e1| ≤ M / 2 ^ 51 := by linarith only [b1, hM0]
  have be : |e1 + a| ≤ M / 2 ^ 20 + M / 2 ^ 51 := by
    have := abs_add_le e1 a
    linarith only [this, be1, ha]
  obtain ⟨d0, b0⟩ := hl0.abs_le be
  have b0' : |l0| ≤ 1001 / 1000 * M / 2 ^ 20 := by linarith only [b0, hM0]
  have dv : |v2 - W| ≤ W / 2 ^ 52 + 1 / 2 ^ 199 := by
    have := hv2; rwa [RndM, abs_of_nonneg hW0] at this
  have c0 : |v2 * q - W * Q| ≤ (W / 2 ^ 52 + 1 / 2 ^ 199) * (102 / 100 * B) +
      W * (45 / 10 * B / 2 ^ 53) := by
    have e : v2 * q - W * Q = (v2 - W) * q + W * (q - Q) := by ring
    rw [e]
    have h1 := abs_add_le ((v2 - W) * q) (W * (q - Q))
    rw [abs_mul, abs_mul, abs_of_nonneg hW0] at h1
    have m1 := mul_le_mul dv hq (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left hqQ hW0
    linarith only [h1, m1, m2]
  have c1 : |v2 * q| ≤ (W + W / 2 ^ 52 + 1 / 2 ^ 199) * (102 / 100 * B) := by
    rw [abs_mul]
    have := abs_sub_abs_le_abs_sub v2 W
    rw [abs_of_nonneg hW0] at this
    exact mul_le_mul (by linarith only [this, dv]) hq (abs_nonneg _) (by positivity)
  have hBW : 0 ≤ B * W := mul_nonneg hB0 hW0
  obtain ⟨m, hm1, hm2⟩ := hl
  have c1' : |v2 * q| ≤ 1021 / 1000 * (B * W) + B / 2 ^ 198 := by
    linarith only [c1, hBW, hB0]
  obtain ⟨dm, bm⟩ := hm1.abs_le c1'
  have c2 : |m + l0| ≤ 1022 / 1000 * (B * W) + 1001 / 1000 * M / 2 ^ 20 + B / 2 ^ 197 + 1 / 2 ^ 199 := by
    have := abs_add_le m l0
    linarith only [this, bm, b0', hBW, hB0]
  obtain ⟨dl, bl⟩ := hm2.abs_le c2
  refine ⟨?_, by linarith only [bl, hBW, hB1, hM0]⟩
  have e : h + l - Y = (l - (m + l0)) + (m - v2 * q) + (v2 * q - W * Q) + (W * Q - G) +
      (l0 - (e1 + a)) + (e1 - (st - h)) + (st + a + G - Y) := by ring
  rw [e]
  have a0 := abs_add_le ((l - (m + l0)) + (m - v2 * q) + (v2 * q - W * Q) + (W * Q - G) +
    (l0 - (e1 + a)) + (e1 - (st - h))) (st + a + G - Y)
  have a1 := abs_add_le ((l - (m + l0)) + (m - v2 * q) + (v2 * q - W * Q) + (W * Q - G) +
    (l0 - (e1 + a))) (e1 - (st - h))
  have a2 := abs_add_le ((l - (m + l0)) + (m - v2 * q) + (v2 * q - W * Q) + (W * Q - G))
    (l0 - (e1 + a))
  have a3 := abs_add_le ((l - (m + l0)) + (m - v2 * q) + (v2 * q - W * Q)) (W * Q - G)
  have a4 := abs_add_le ((l - (m + l0)) + (m - v2 * q)) (v2 * q - W * Q)
  have a5 := abs_add_le (l - (m + l0)) (m - v2 * q)
  linarith only [a0, a1, a2, a3, a4, a5, dl, dm, c0, hG, d0, d1, hY, hBW, hB0, hB1, hM0]

/-- **The width of the test**: `v2·4cE` and `|h|·2^-67`. -/
theorem lna_width {B φ cE W v2 M h l m1 m2 e st δ : ℝ} (hB0 : 0 ≤ B) (hφ : 0 ≤ φ)
    (hc : 52 / 10 * B + φ + 1 / 100 ≤ 99 / 100 * cE) (hc1 : cE ≤ 16) (hW0 : 0 ≤ W)
    (hW1 : W ≤ 1 / 2 ^ 14) (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M) (hM1 : M ≤ 2 ^ 11)
    (hv2 : RndM v2 W) (hh : RndM h st) (hm1 : RndM m1 (v2 * (4 * cE / 2 ^ 53)))
    (hm2 : RndM m2 (|h| * (1 / 2 ^ 67))) (he : RndM e (m1 + m2))
    (hδ : δ ≤ (11 * B + φ) / 2 ^ 53 * W + (7 / 2 ^ 70) * M)
    (hl : |l| ≤ 104 / 100 * B * W + M / 2 ^ 19) :
    0 ≤ e ∧ e ≤ 1 ∧ δ + (|l| + e) / 2 ^ 52 + 1 / 2 ^ 199 ≤ e := by
  have hcE : 0 ≤ cE := by linarith only [hc, hB0, hφ]
  have hcW : 0 ≤ cE * W := mul_nonneg hcE hW0
  have hcW1 : cE * W ≤ 16 / 2 ^ 14 := by
    have := mul_le_mul hc1 hW1 hW0 (by norm_num); linarith only [this]
  have g1 : |h| ≤ M + M / 2 ^ 52 + 1 / 2 ^ 199 := (hh.abs_le hM.ge).2
  have g2 : M - M / 2 ^ 52 - 1 / 2 ^ 199 ≤ |h| := by
    have := abs_sub_abs_le_abs_sub st h
    rw [abs_sub_comm, ← hM] at this
    have h2 : |h - st| ≤ M / 2 ^ 52 + 1 / 2 ^ 199 := by rw [hM]; exact hh
    linarith only [this, h2]
  have w0 := abs_nonneg h
  rw [RndM, abs_of_nonneg (mul_nonneg w0 (by norm_num) : 0 ≤ |h| * (1 / 2 ^ 67))] at hm2
  have dv : |v2 - W| ≤ W / 2 ^ 52 + 1 / 2 ^ 199 := by
    have := hv2; rwa [RndM, abs_of_nonneg hW0] at this
  obtain ⟨v1, v2'⟩ := abs_le.1 dv
  obtain ⟨w1, w2⟩ := abs_le.1 hm2
  have hcc : 0 ≤ 4 * cE / 2 ^ 53 := by positivity
  have p1 := mul_le_mul_of_nonneg_right (show W - (W / 2 ^ 52 + 1 / 2 ^ 199) ≤ v2 by
    linarith only [v1]) hcc
  have p2 := mul_le_mul_of_nonneg_right (show v2 ≤ W + (W / 2 ^ 52 + 1 / 2 ^ 199) by
    linarith only [v2']) hcc
  have q1 : cE * W / 2 ^ 51 * (1 - 1 / 2 ^ 52) - 1 / 2 ^ 190 ≤ v2 * (4 * cE / 2 ^ 53) := by
    linarith only [p1, hc1]
  have q2 : v2 * (4 * cE / 2 ^ 53) ≤ cE * W / 2 ^ 51 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 190 := by
    linarith only [p2, hc1]
  have r1 : M / 2 ^ 67 * (1 - 1 / 2 ^ 49) ≤ m2 := by linarith only [w1, g2, hM0]
  have r2 : m2 ≤ M / 2 ^ 67 * (1 + 1 / 2 ^ 49) := by linarith only [w2, g1, hM0]
  have a0 : |v2 * (4 * cE / 2 ^ 53)| ≤ cE * W / 2 ^ 51 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 190 :=
    abs_le.2 ⟨by linarith only [q1, hcW], q2⟩
  obtain ⟨dm1, -⟩ := hm1.abs_le a0
  obtain ⟨x1, x2⟩ := abs_le.1 dm1
  have s1 : cE * W / 2 ^ 51 * (1 - 1 / 2 ^ 49) - 1 / 2 ^ 188 ≤ m1 := by
    linarith only [x1, q1, hcW]
  have s2 : m1 ≤ cE * W / 2 ^ 51 * (1 + 1 / 2 ^ 49) + 1 / 2 ^ 188 := by
    linarith only [x2, q2, hcW]
  have z0 : 0 ≤ m1 + m2 := by linarith only [s1, r1, hcW, hM0]
  rw [RndM, abs_of_nonneg z0] at he
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have t1 : cE * W / 2 ^ 51 * (1 - 1 / 2 ^ 47) + M / 2 ^ 67 * (1 - 1 / 2 ^ 47) - 1 / 2 ^ 186 ≤ e := by
    linarith only [e1, s1, s2, r1, r2, hcW, hM0]
  have t2 : e ≤ cE * W / 2 ^ 50 + M / 2 ^ 66 := by
    linarith only [e2, s2, r2, hcW, hM0]
  have hc' := mul_le_mul_of_nonneg_right hc hW0
  have hBW : 0 ≤ B * W := mul_nonneg hB0 hW0
  have hφW : 0 ≤ φ * W := mul_nonneg hφ hW0
  refine ⟨by linarith only [t1, hcW, hM0], by linarith only [t2, hcW1, hM1], ?_⟩
  linarith only [hδ, hl, t1, t2, hc', hM0, hcW, hBW, hW0, hφW]

end Mathri.Log
