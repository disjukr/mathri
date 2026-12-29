/-
From the pair of a row to `jincpi`: `(2/π)/a` as a pair (`divP`), the two words of the row put in order (`t2s`), and their product
rounded once (`outJ`). The row has an error of `1/(17·2^50)`; all the rest is below `2^-80`, so the result is within one ulp.
-/
module

public import Mathri.Special.Jincpi.F64.FarA
public import Mathri.Special.Jincpi.F64.Row
public import Mathri.Special.Jincpi.Spec
public import Mathri.F64.TwoSum
import Mathri.Special.Jincpi.Real
import Mathri.Special.F64.Dq
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open FloatLib.Floats
open Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 Mathri.Special.BesselJ Mathri.Special.BesselJ.F64

set_option exponentiation.threshold 2000

/-- `2/π` as a pair. -/
def tH : Binary64 := ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883
def tL : Binary64 := ExecFloat.Binary.ofNatBits 0xbc86b01ec5417056

/-- The product of two pairs whose second words are tiny, rounded once. -/
def prodJ (b : Bool) (A W : Binary64 × Binary64) : Binary64 := A.1 * W.1 + (mulE b A.1 W.1 (A.1 * W.1) + ma b A.1 W.2 (A.2 * W.1))

/-- `jincpi a` from the pair `W` of `J_1(πa)`. -/
def outJ (b : Bool) (a : Binary64) (W : Binary64 × Binary64) : Binary64 :=
  prodJ b (divP b a (d64 0x3ff0000000000000 / a) tH tL) (t2s W.1 W.2)

theorem tH_ok : Fin64 tH ∧ Fin64 tL ∧ |val tH + val tL - 2 / Real.pi| ≤ 1 / 2 ^ 92 ∧ |val tL| ≤ 1 / 2 ^ 54 ∧ 1 / 2 ≤ val tH ∧ val tH ≤ 1 := by
  obtain ⟨f0, v0⟩ := of_decodes (w := 0x3fe45f306dc9c883) (q := (0x145f306dc9c883 / 2 ^ 53 : ℚ)) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbc86b01ec5417056) (q := (-0x16b01ec5417056 / 2 ^ 107 : ℚ)) (by decide +kernel)
  obtain ⟨p0, p1⟩ := Mathri.Real.pi_mem96
  have hπ := Real.pi_pos
  unfold tH tL
  rw [v0, v1]
  refine ⟨f0, f1, ?_, by norm_num, by norm_num, by norm_num⟩
  rw [abs_le]
  constructor
  · have h : 2 / Real.pi ≤ 0x145f306dc9c883 / 2 ^ 53 - 0x16b01ec5417056 / 2 ^ 107 + 1 / 2 ^ 92 := by
      rw [div_le_iff₀ hπ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left p0 (by norm_num))
      norm_num
    push_cast; linarith only [h]
  · have h : 0x145f306dc9c883 / 2 ^ 53 - 0x16b01ec5417056 / 2 ^ 107 - 1 / 2 ^ 92 ≤ 2 / Real.pi := by
      rw [le_div_iff₀ hπ]
      refine le_trans (mul_le_mul_of_nonneg_left p1 (by norm_num)) ?_
      norm_num
    push_cast; linarith only [h]

/-- The errors of `divP` times `B`: `Q = qB`, `M = mB`, `r = yB`. -/
private theorem quo_real {c l V r Q e s M : ℝ} (hV : 1 / 2 ≤ V) (h : |c + l - V| ≤ 1 / 2 ^ 92) (hl : |l| ≤ 1 / 2 ^ 53 * V)
    (hr : |r - 1| ≤ 1 / 2 ^ 52) (hQ : |Q - c * r| ≤ 1 / 2 ^ 53 * |c * r| + 1 / 2 ^ 200) (he : |e - (c - Q)| ≤ c / 2 ^ 96)
    (hs : |s - (e + l)| ≤ 1 / 2 ^ 53 * |e + l| + 1 / 2 ^ 200) (hM : |M - s * r| ≤ 1 / 2 ^ 53 * |s * r| + 1 / 2 ^ 200) :
    |Q + M - V| ≤ 1 / 2 ^ 88 * V ∧ |M| ≤ 1 / 2 ^ 50 * V := by
  have V0 : 0 < V := by linarith only [hV]
  have a1 := abs_le.1 h
  have a2 := abs_le.1 hl
  have c0 : 0 ≤ c := by linarith only [a1.1, a2.2, hV]
  have c1 : c ≤ 1025 / 1024 * V := by linarith only [a1.2, a2.1, hV]
  have cr : |c * (r - 1)| ≤ 1025 / 1024 * V * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_of_nonneg c0]; exact mul_le_mul c1 hr (abs_nonneg _) (by positivity)
  have crb : |c * r| ≤ 1026 / 1024 * V := by
    have := abs_add_le (c * (r - 1)) c
    rw [show c * (r - 1) + c = c * r by ring, abs_of_nonneg c0] at this
    linarith only [this, cr, c1, V0]
  have Qc : |Q - c| ≤ 7 / 4 / 2 ^ 52 * V := by
    have := abs_add_le (Q - c * r) (c * (r - 1))
    rw [show Q - c * r + c * (r - 1) = Q - c by ring] at this
    linarith only [this, hQ, cr, crb, hV]
  have eb : |e| ≤ 2 / 2 ^ 52 * V := by
    have := abs_le_of_sub he
    rw [abs_sub_comm c Q] at this
    linarith only [this, Qc, c1, V0]
  have elb : |e + l| ≤ 5 / 2 / 2 ^ 52 * V := (abs_add_le _ _).trans (by linarith only [eb, hl])
  have sb : |s| ≤ 3 / 2 ^ 52 * V := by
    have := abs_le_of_sub hs
    linarith only [this, elb, hV]
  have rb : |r| ≤ 1 + 1 / 2 ^ 52 := by
    have := abs_add_le (r - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith only [this, hr]
  have sr : |s * r| ≤ 7 / 2 / 2 ^ 52 * V := by
    rw [abs_mul]; exact (mul_le_mul sb rb (abs_nonneg _) (by positivity)).trans (by linarith only [V0])
  constructor
  · -- `Q + (c - Q + l)·r - (c + l) = (1 - r)(Q - c - l)`
    have i1 : |(1 - r) * (Q - c - l)| ≤ 1 / 2 ^ 52 * (5 / 2 / 2 ^ 52 * V) := by
      rw [abs_mul, abs_sub_comm 1 r]
      refine mul_le_mul hr ((abs_sub _ _).trans ?_) (abs_nonneg _) (by norm_num)
      linarith only [Qc, hl, V0]
    have i2 : |(s - (e + l)) * r| ≤ (1 / 2 ^ 53 * (5 / 2 / 2 ^ 52 * V) + 1 / 2 ^ 200) * (1 + 1 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul (hs.trans (by linarith only [elb])) rb (abs_nonneg _) (by positivity)
    have i3 : |(e - (c - Q)) * r| ≤ 2 / 2 ^ 96 * V * (1 + 1 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul (he.trans (by linarith only [c1, V0])) rb (abs_nonneg _) (by positivity)
    have t1 := abs_add_le (c + l - V) ((1 - r) * (Q - c - l))
    have t2 := abs_add_le (c + l - V + (1 - r) * (Q - c - l)) ((e - (c - Q)) * r)
    have t3 := abs_add_le (c + l - V + (1 - r) * (Q - c - l) + (e - (c - Q)) * r) ((s - (e + l)) * r)
    have t4 := abs_add_le (c + l - V + (1 - r) * (Q - c - l) + (e - (c - Q)) * r + (s - (e + l)) * r) (M - s * r)
    rw [show c + l - V + (1 - r) * (Q - c - l) + (e - (c - Q)) * r + (s - (e + l)) * r + (M - s * r) = Q + M - V by ring] at t4
    linarith only [t1, t2, t3, t4, h, i1, i2, i3, hM, sr, hV]
  · have := abs_le_of_sub hM
    linarith only [this, sr, hV]

/-- **`(2/π)/a` as a pair**, for the arguments of the rows. -/
theorem quo_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 28 ≤ val a) (h1 : val a ≤ 16) :
    Pr (divP b a (d64 0x3ff0000000000000 / a) tH tL).1 (divP b a (d64 0x3ff0000000000000 / a) tH tL).2 (2 / Real.pi / val a) (1 / 2 ^ 88) (1 / 2 ^ 50) := by
  obtain ⟨fc, fl, hs, hl, c0, c1⟩ := tH_ok
  obtain ⟨f1, v1⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [show d64 0x3ff0000000000000 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 from rfl, v]; norm_num⟩
  have B0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have iB : 1 / 16 ≤ 1 / val a := one_div_le_one_div_of_le B0 h1
  have iB' : 1 / val a ≤ 2 ^ 28 := by rw [div_le_iff₀ B0]; rw [div_le_iff₀ (by positivity)] at h0; linarith only [h0]
  obtain ⟨fy, vy⟩ := div_ok f1 fa B0.ne' (by rw [v1, abs_of_pos (by positivity)]; exact iB'.trans (by norm_num))
  rw [v1] at vy
  have hy := rn_err (1 / val a)
  rw [← vy, abs_of_pos (by positivity : 0 < 1 / val a)] at hy
  have hy : |val (d64 0x3ff0000000000000 / a) - 1 / val a| ≤ 1 / 2 ^ 52 * (1 / val a) := by linarith only [hy, iB]
  generalize d64 0x3ff0000000000000 / a = y at *
  have V1 : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [Real.pi_le_four]
  generalize 2 / Real.pi = V at *
  have zz : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 204 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 40 ≤ 1000)
  have hl' : |val tL| ≤ 1 / 2 ^ 53 * V := hl.trans (by linarith only [V1])
  -- `y = r/a`
  obtain ⟨r, hr⟩ : ∃ r, r = val y * val a := ⟨_, rfl⟩
  have r1 : |r - 1| ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_right hy B0.le
    rw [mul_assoc, one_div_mul_cancel B0.ne', mul_one] at this
    calc |r - 1| = |val y - 1 / val a| * val a := by rw [hr, ← abs_of_pos B0, ← abs_mul, abs_of_pos B0, sub_mul, one_div_mul_cancel B0.ne']
      _ ≤ _ := this
  have yb := abs_le.1 hy
  have y1 : val y ≤ 2 ^ 29 := by linarith only [yb.2, iB']
  have y2 : 1 / 32 ≤ val y := by linarith only [yb.1, iB]
  have y0 : 0 < val y := by linarith only [y2]
  have C0 : 0 < val tH := by linarith only [c0]
  have cy : |val tH * val y| ≤ 2 ^ 29 := by
    rw [abs_of_pos (mul_pos C0 y0)]
    exact (mul_le_mul c1 y1 y0.le (by norm_num)).trans (by norm_num)
  have cy0 : 1 / 64 ≤ val tH * val y := le_trans (by norm_num) (mul_le_mul c0 y2 (by norm_num) C0.le)
  obtain ⟨fq, -, eq⟩ := op_mul fc fy (cy.trans (by linarith only [big]))
  -- everything times `a`
  have up : ∀ {x z : ℝ}, |x - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 → |x * val a - z * val a| ≤ 1 / 2 ^ 53 * |z * val a| + 1 / 2 ^ 200 := by
    intro x z h
    have := mul_le_mul_of_nonneg_right h B0.le
    rw [← sub_mul, abs_mul, abs_mul, abs_of_pos B0]
    have k := mul_le_mul zz h1 B0.le (by positivity)
    linarith only [this, k]
  have hQ := up eq
  rw [show val tH * val y * val a = val tH * r by rw [hr]; ring] at hQ
  have q0 := abs_le.1 eq
  rw [abs_of_nonneg (by linarith only [cy0])] at q0
  have qa : 1 / 128 ≤ val (tH * y) := by linarith only [q0.1, cy0, zz]
  have qb : val (tH * y) ≤ 2 ^ 30 := by
    rw [abs_of_nonneg (by linarith only [cy0])] at cy
    linarith only [q0.2, cy, zz]
  have qs : |val tH - val (tH * y) * val a| ≤ val tH / 2 ^ 47 := by
    have t := abs_sub_le (val tH) (val tH * r) (val (tH * y) * val a)
    rw [abs_sub_comm (val tH * r), show val tH - val tH * r = -(val tH * (r - 1)) by ring, abs_neg, abs_mul, abs_of_pos C0] at t
    have k := mul_le_mul_of_nonneg_left r1 C0.le
    have g : |val tH * r| ≤ 2 * val tH := by
      rw [abs_mul, abs_of_pos C0, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ C0.le
      have := abs_add_le (r - 1) 1
      rw [sub_add_cancel, abs_one] at this
      linarith only [this, r1]
    linarith only [t, hQ, k, g, c0]
  obtain ⟨fe, ee⟩ := rsE_spec b fq fa fc (by rw [abs_of_nonneg (by linarith only [qa])]; exact le_trans (by norm_num) qa)
    (by rw [abs_of_nonneg (by linarith only [qa])]; exact qb.trans (by norm_num)) (by rw [abs_of_pos B0]; exact le_trans (by norm_num) h0)
    (by rw [abs_of_pos B0]; exact h1.trans (by norm_num)) (le_trans (by norm_num) c0) (c1.trans (by norm_num)) qs
  have eb : |val (rsE b (tH * y) a tH)| ≤ 1 := by
    have := abs_le_of_sub ee
    linarith only [this, qs, c1, c0]
  have lb : |val tL| ≤ 1 := hl.trans (by norm_num)
  obtain ⟨fs, -, es⟩ := op_add fe fl ((abs_add_le _ _).trans (by linarith only [eb, lb, big]))
  have sb' : |val (rsE b (tH * y) a tH + tL)| ≤ 4 := by
    have t := abs_le_of_sub es
    have d := abs_add_le (val (rsE b (tH * y) a tH)) (val tL)
    linarith only [t, d, eb, lb, zz]
  obtain ⟨fm, -, em⟩ := op_mul fs fy (by
    rw [abs_mul, abs_of_pos y0]; exact (mul_le_mul sb' y1 y0.le (by norm_num)).trans (by linarith only [big]))
  have hM := up em
  rw [show val (rsE b (tH * y) a tH + tL) * val y * val a = val (rsE b (tH * y) a tH + tL) * r by rw [hr]; ring] at hM
  obtain ⟨g1, g2⟩ := quo_real V1 hs hl' r1 hQ ee (es.trans (by linarith only [zz])) hM
  have iv : V / val a * val a = V := div_mul_cancel₀ _ B0.ne'
  refine ⟨fq, fm, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ B0
    rw [← abs_of_pos B0, ← abs_mul, abs_of_pos B0, sub_mul, add_mul, mul_assoc, iv]; exact g1
  · refine le_of_mul_le_mul_right ?_ B0
    rw [← abs_of_pos B0, ← abs_mul, abs_of_pos B0, mul_assoc, iv]; exact g2

/-- The errors of `prodJ`, `X = V·|W|`. -/
private theorem prod_real {V W q m s k r e m2 m3 m4 δ X : ℝ} (V0 : 0 < V) (hX : X = V * |W|) (hX0 : 1 / 2 ^ 210 ≤ X)
    (h1 : |q + m - V| ≤ 1 / 2 ^ 88 * V) (h2 : |m| ≤ 1 / 2 ^ 50 * V) (h3 : |s + k - W| ≤ δ * |W|) (h4 : |k| ≤ 1 / 2 ^ 51 * |W|)
    (hδ : δ ≤ 1 / 2 ^ 50)
    (g1 : |e - (q * s - r)| ≤ 1 / 2 ^ 105 * |q * s| + 1 / 2 ^ 300) (g3 : |m2 - m * s| ≤ 1 / 2 ^ 53 * |m * s| + 1 / 2 ^ 1000)
    (g4 : |m3 - (q * k + m2)| ≤ |q * k + m2| / 2 ^ 53 + |q * k| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + 1 / 2 ^ 998)
    (g5 : |m4 - (e + m3)| ≤ 1 / 2 ^ 53 * |e + m3| + 1 / 2 ^ 1000) (g6 : |r - q * s| ≤ 1 / 2 ^ 53 * |q * s| + 1 / 2 ^ 1000) :
    |r + m4 - V * W| ≤ (δ + 1 / 2 ^ 80) * X ∧ |r| ≤ 2 * X ∧ |m4| ≤ X := by
  have w0 := abs_nonneg W
  have t0 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 300 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t2 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 90 * X := le_trans (by norm_num) (mul_le_mul_of_nonneg_left hX0 (by positivity))
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) hX0
  have p1 : |q| ≤ 65 / 64 * V := by
    have a := abs_add_le (q + m - V) (V - m)
    have b := abs_sub V m
    rw [show q + m - V + (V - m) = q by ring] at a
    rw [abs_of_pos V0] at b
    linarith only [a, b, h1, h2, V0]
  have p3 : |s| ≤ 65 / 64 * |W| := by
    have a := abs_add_le (s + k - W) (W - k)
    have b := abs_sub W k
    rw [show s + k - W + (W - k) = s by ring] at a
    have := mul_le_mul_of_nonneg_right hδ w0
    linarith only [a, b, h3, h4, this, w0]
  have q' : ∀ {a b A B : ℝ}, |a| ≤ A * V → |b| ≤ B * |W| → 0 ≤ A → |a * b| ≤ A * B * X := by
    intro a b A B ha hb hA
    rw [abs_mul, hX]
    exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have qs := q' p1 p3 (by norm_num)
  have ms := q' h2 p3 (by norm_num)
  have qk := q' p1 h4 (by norm_num)
  have mk := q' h2 h4 (by norm_num)
  have b2 := abs_le_of_sub g3
  have c1 := abs_add_le (q * k) m2
  have b3 := abs_le_of_sub g4
  have b1 : |e| ≤ 1 / 2 ^ 51 * X := by
    have a := abs_le_of_sub g1
    rw [abs_sub_comm (q * s) r] at a
    linarith only [a, g6, qs, t1, t2, X0]
  have c2 := abs_add_le e m3
  have b3' : |m3| ≤ 1 / 2 ^ 48 * X := by linarith only [b3, c1, b2, ms, qk, t0, t1, t2, X0]
  have b4 := abs_le_of_sub g5
  refine ⟨?_, ?_, ?_⟩
  · -- the exact product and the errors in turn
    have e1 : |(q + m) * (s + k) - V * W| ≤ (δ + 1 / 2 ^ 87) * X := by
      have a : |(q + m - V) * (s + k)| ≤ 1 / 2 ^ 88 * (65 / 64 + 1 / 2 ^ 51) * X := q' h1 ((abs_add_le _ _).trans (by linarith only [p3, h4])) (by norm_num)
      have b : |V * (s + k - W)| ≤ δ * X := by
        rw [abs_mul, abs_of_pos V0, hX]; exact (mul_le_mul_of_nonneg_left h3 V0.le).trans (le_of_eq (by ring))
      have c := abs_add_le ((q + m - V) * (s + k)) (V * (s + k - W))
      rw [show (q + m - V) * (s + k) + V * (s + k - W) = (q + m) * (s + k) - V * W by ring] at c
      linarith only [a, b, c, X0]
    have s1 := abs_add_le ((q + m) * (s + k) - V * W) (-(m * k))
    rw [abs_neg] at s1
    have s2 := abs_add_le ((q + m) * (s + k) - V * W + -(m * k)) (e - (q * s - r))
    have s3 := abs_add_le ((q + m) * (s + k) - V * W + -(m * k) + (e - (q * s - r))) (m2 - m * s)
    have s4 := abs_add_le ((q + m) * (s + k) - V * W + -(m * k) + (e - (q * s - r)) + (m2 - m * s)) (m3 - (q * k + m2))
    have s5 := abs_add_le ((q + m) * (s + k) - V * W + -(m * k) + (e - (q * s - r)) + (m2 - m * s) + (m3 - (q * k + m2))) (m4 - (e + m3))
    rw [show (q + m) * (s + k) - V * W + -(m * k) + (e - (q * s - r)) + (m2 - m * s) + (m3 - (q * k + m2)) + (m4 - (e + m3)) = r + m4 - V * W by ring] at s5
    linarith only [s1, s2, s3, s4, s5, e1, mk, g1, g3, g4, g5, qs, ms, qk, c1, b2, c2, b1, b3', t0, t1, t2, X0]
  · have a := abs_le_of_sub g6
    linarith only [a, qs, t1, t2, X0]
  · linarith only [b4, c2, b1, b3', t1, t2, X0]

/-- **The value of a row.** -/
theorem outJ_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 28 ≤ val a) (h1 : val a < 255 / 16) {W : Binary64 × Binary64}
    (f1 : Fin64 W.1) (f2 : Fin64 W.2) (hb : |jp (val a)| ≤ 2 ^ 10) (hw : |val W.1 + val W.2 - jp (val a)| ≤ 1 / xJ * |jp (val a)|)
    (hl : 1 / 2 ^ 200 ≤ |jp (val a)|) (hs : |val W.1| ≤ 2 ^ 40) : Fin64 (outJ b a W) ∧ |val (outJ b a W) - jincpiR (val a)| ≤ ulp (jincpiR (val a)) := by
  obtain ⟨fq, fm, e1, e2⟩ := quo_spec b fa h0 (h1.le.trans (by norm_num))
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have π0 := Real.pi_pos
  have eG : jincpiR (val a) = 2 / Real.pi / val a * jp (val a) := by
    rw [jincpiR_abs a0.ne', abs_of_pos a0, jp]; field_simp
  have V0 : 0 < 2 / Real.pi / val a := by positivity
  have V1 : 1 / 32 ≤ 2 / Real.pi / val a := by
    rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := mul_le_mul Real.pi_lt_d2.le h1.le a0.le (by norm_num)
    linarith only [this]
  have V2 : 2 / Real.pi / val a ≤ 2 ^ 28 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul Real.pi_gt_three.le h0 (by positivity) π0.le
    linarith only [this]
  have G2 : 2 / Real.pi / val a * |jp (val a)| ≤ 2 := by
    rw [← abs_of_pos V0, ← abs_mul, ← eG, jincpiR_abs a0.ne', abs_of_pos a0]; exact jinc_le (by positivity)
  rw [eG]
  unfold outJ
  generalize divP b a (d64 0x3ff0000000000000 / a) tH tL = A at *
  generalize 2 / Real.pi / val a = V at *
  generalize jp (val a) = F at *
  clear eG h0 h1 a0 fa
  have w0 := abs_nonneg F
  have hxJ : (1 : ℝ) / xJ ≤ 1 / 16 / 2 ^ 50 - 1 / 2 ^ 80 := by unfold xJ; push_cast; norm_num
  have hxJ' : (1 : ℝ) / xJ ≤ 1 / 2 ^ 50 := hxJ.trans (by norm_num)
  have x0 : (0 : ℝ) ≤ 1 / xJ := by positivity
  have z0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have z1 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 100 * |F| := le_trans (by norm_num) (mul_le_mul_of_nonneg_left hl (by positivity))
  have b20 : (2 : ℝ) ^ 20 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b21 : (2 : ℝ) ^ 40 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b22 : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hw' := hw.trans (mul_le_mul_of_nonneg_right hxJ' w0)
  have hs2 : |val W.2| ≤ 2 ^ 42 := by
    have p := abs_add_le (val W.1 + val W.2 - F) (F - val W.1)
    have q := abs_sub F (val W.1)
    rw [show val W.1 + val W.2 - F + (F - val W.1) = val W.2 by ring] at p
    linarith only [p, q, hw', hb, hs]
  obtain ⟨g1, g2, t1, t2⟩ := t2s_spec f1 f2 (hs.trans b21) (hs2.trans ((pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 42 ≤ 2 ^ 900)))
  have hS := abs_le_of_sub hw'
  have e4 : |val (t2s W.1 W.2).2| ≤ 1 / 2 ^ 51 * |F| := by
    have r := rerr (val W.1 + val W.2)
    rw [← t1, ← t2, show val (t2s W.1 W.2).1 - (val (t2s W.1 W.2).1 + val (t2s W.1 W.2).2) = -val (t2s W.1 W.2).2 by ring, abs_neg, t2] at r
    linarith only [r, hS, z0, z1]
  rw [← t2] at hw
  generalize t2s W.1 W.2 = S at *
  have e3 : |val S.1| ≤ 2 * |F| := by
    have p := abs_add_le (val S.1 + val S.2 - F) (F - val S.2)
    have q := abs_sub F (val S.2)
    rw [show val S.1 + val S.2 - F + (F - val S.2) = val S.1 by ring] at p
    have := mul_le_mul_of_nonneg_right hxJ' w0
    linarith only [p, q, hw, this, e4, w0]
  have q1 : |val A.1| ≤ 2 * V := by
    have p := abs_add_le (val A.1 + val A.2 - V) (V - val A.2)
    have q := abs_sub V (val A.2)
    rw [show val A.1 + val A.2 - V + (V - val A.2) = val A.1 by ring] at p
    rw [abs_of_pos V0] at q
    linarith only [p, q, e1, e2, V0]
  have mm : ∀ {x y α β : ℝ}, |x| ≤ α * V → |y| ≤ β * |F| → 0 ≤ α → 0 ≤ β → |x * y| ≤ α * β * 2 := by
    intro x y α β hx hy hα hβ
    rw [abs_mul]
    refine (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans ?_
    rw [show α * V * (β * |F|) = α * β * (V * |F|) by ring]
    exact mul_le_mul_of_nonneg_left G2 (by positivity)
  have m1 := mm q1 e3 (by norm_num) (by norm_num)
  have m2 := mm q1 e4 (by norm_num) (by norm_num)
  have m3 := mm e2 e3 (by norm_num) (by norm_num)
  obtain ⟨p1, p2, p3, p4⟩ := mulE_near b fq g1 (by linarith only [q1, V2]) (by linarith only [e3, hb]) (m1.trans (by norm_num))
  obtain ⟨n1, -, n3⟩ := op_mul fm g1 (m3.trans (by linarith only [b22]))
  have n4 := abs_le_of_sub n3
  have z2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := (one_div_pow_le_one_div_pow_of_le (by norm_num) (Nat.zero_le _)).trans (by norm_num : (1 : ℝ) / 2 ^ 0 ≤ 1)
  obtain ⟨l1, l3⟩ := ma_wide b fq g2 n1 (m2.trans (by linarith only [b20])) (by linarith only [n4, m3, z2, b20])
  have z3 : (1 : ℝ) / 2 ^ 998 ≤ 1 := (one_div_pow_le_one_div_pow_of_le (by norm_num) (Nat.zero_le _)).trans (by norm_num : (1 : ℝ) / 2 ^ 0 ≤ 1)
  have l4 := abs_le_of_sub l3
  have l5 := abs_add_le (val A.1 * val S.2) (val (A.2 * S.1))
  have p5 := abs_le_of_sub p4
  rw [abs_sub_comm (val A.1 * val S.1)] at p5
  have z4 : (1 : ℝ) / 2 ^ 300 ≤ 1 := (one_div_pow_le_one_div_pow_of_le (by norm_num) (Nat.zero_le _)).trans (by norm_num : (1 : ℝ) / 2 ^ 0 ≤ 1)
  obtain ⟨o1, -, o3⟩ := op_add p2 l1 ((abs_add_le _ _).trans (by linarith only [p5, p3, m1, l4, l5, n4, m3, m2, z2, z3, z4, b22]))
  have X0 : (1 : ℝ) / 2 ^ 210 ≤ V * |F| := le_trans (by norm_num) (mul_le_mul V1 hl (by positivity) V0.le)
  obtain ⟨r1, r2, r3⟩ := prod_real V0 rfl X0 e1 e2 hw e4 hxJ' p4 n3 l3 o3 p3
  obtain ⟨u1, u2, -⟩ := op_add p1 o1 ((abs_add_le _ _).trans (by linarith only [r2, r3, G2, b22]))
  unfold prodJ
  rw [u2]
  refine ⟨u1, faithful (r1.trans ?_)⟩
  have v1 := ulp_ge (V * F)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_mul, abs_of_pos V0] at v1
  have v2 := mul_le_mul_of_nonneg_right (show 1 / (xJ : ℝ) + 1 / 2 ^ 80 ≤ 1 / 2 ^ 54 by linarith only [hxJ]) (by positivity : 0 ≤ V * |F|)
  linarith only [v1, v2]

end Mathri.Special.Jincpi.F64
