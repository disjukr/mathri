/-
`rfF`, the values for the order `v = ±a` from those for `a`: `cos(πb)` and `sin(πb)` within `4·10^-11` of themselves (`sc_ok`), and the rounded result
(`rf_ok`), from `PartOK`.
-/
module

public import Mathri.Special.BesselJV.F32.Part
public import Mathri.Special.BesselJV.F32.Prog
public import Mathri.Promise.Cond
import Mathri.Special.BesselJV.F32.Rnd
import Mathri.Special.BesselJV.F32.SmallCt
import Mathri.Special.BesselV.F32.Sn
import Mathri.Special.BesselV.F32.Bd
import Mathri.Special.BesselV.F32.EmSpec
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.Special.BesselK.F32.Small
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.F64 Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem hh : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem zz : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- A multiple of `2^-149` is 0 or not small. -/
theorem mul_low {z : ℝ} {G : ℕ} {m : ℤ} (h : z = m / 2 ^ G) : z = 0 ∨ 1 / 2 ^ G ≤ |z| := by
  rcases eq_or_ne m 0 with rfl | hm
  · left; rw [h]; simp
  · right
    rw [h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ G)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm

variable {r : Binary64}

private theorem s1_ok (fma : Bool) (fr : Fin64 r) (r1 : |val r| ≤ 1 / 2) (r0 : val r = 0 ∨ 1 / 2 ^ 200 ≤ |val r|) :
    Fin64 (s1F fma r) ∧ |val (s1F fma r) - Real.sin (Real.pi * val r)| ≤ 35 / 10 ^ 12 * |Real.sin (Real.pi * val r)| ∧ 2 * |val r| ≤ |Real.sin (Real.pi * val r)| := by
  rcases r0 with h | h
  · have z : val (r * r) = 0 := by
      rw [mul_val (mul_fin fr fr (by rw [h]; simp)), h, mul_zero]; exact roundAt_of_onGrid onGrid_zero
    have P : Fin64 (poF fma 3 OscData.siW (r * r)) := (po_ok fma cs_l1.1.1 cs_l1.1.2 si_fin (by decide) (mul_fin fr fr (by rw [h]; simp)) (t := 0) le_rfl (by norm_num)
      (by rw [z]; norm_num)).1
    have f : Fin64 (s1F fma r) := mul_fin fr P (by rw [h]; simp)
    have v : val (s1F fma r) = 0 := by rw [s1F, mul_val f, h, zero_mul]; exact roundAt_of_onGrid onGrid_zero
    refine ⟨f, ?_, ?_⟩ <;> rw [h] <;> simp [v]
  · obtain ⟨-, h1, h2⟩ := cs_ok fma fr r1 h
    exact ⟨h1.1, h1.2, h2⟩

private theorem c1_ok (fma : Bool) (fr : Fin64 r) (r1 : |val r| ≤ 1 / 2) {m : ℤ} (r0 : val r = m / 2 ^ 149) :
    Fin64 (c1F fma r) ∧ |val (c1F fma r) - Real.cos (Real.pi * val r)| ≤ 37 / 10 ^ 12 * |Real.cos (Real.pi * val r)| ∧
      2 * (1 / 2 - |val r|) ≤ |Real.cos (Real.pi * val r)| := by
  obtain ⟨fh, vh⟩ := hh
  obtain ⟨fz, vz⟩ := zz
  set t := if r < f64w 0 then f64w 0x3fe0000000000000 + r else f64w 0x3fe0000000000000 - r with ht
  have T : Fin64 t ∧ val t = Model.roundAt fmt (1 / 2 - |val r|) := by
    obtain ⟨r2, r3⟩ := abs_le.1 r1
    rw [ht]; split_ifs with c
    · rw [lt_iff fr fz, vz] at c
      obtain ⟨f, v⟩ := add_ok fh fr (by rw [vh, abs_le]; constructor <;> norm_num <;> linarith only [r2, r3])
      exact ⟨f, by rw [v, vh, abs_of_neg c, sub_neg_eq_add]⟩
    · rw [lt_iff fr fz, vz] at c
      obtain ⟨f, v⟩ := sub_ok fh fr (by rw [vh, abs_le]; constructor <;> norm_num <;> linarith only [r2, r3])
      exact ⟨f, by rw [v, vh, abs_of_nonneg (not_lt.1 c)]⟩
  obtain ⟨ft, vt⟩ := T
  have z0 : 0 ≤ 1 / 2 - |val r| := by linarith only [r1]
  have z1 : 1 / 2 - |val r| ≤ 1 / 2 := by linarith only [abs_nonneg (val r)]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 1 / 2 - |val r| = n / 2 ^ 149 := by
    rcases abs_choice (val r) with c | c <;> rw [c, r0]
    · exact ⟨2 ^ 148 - m, by push_cast; norm_num; ring⟩
    · exact ⟨2 ^ 148 + m, by push_cast; norm_num; ring⟩
  have lo := mul_low hn
  have e := rl_rn (lo.imp_right fun h => (i2_le (by norm_num)).trans h)
  rw [← vt] at e
  have c : Real.cos (Real.pi * val r) = Real.sin (Real.pi * (1 / 2 - |val r|)) := by
    rw [mul_sub, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two_sub, ← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos, Real.cos_abs]
  set z := 1 / 2 - |val r| with hz
  have t0 : 0 ≤ val t := by rw [vt]; exact rn_ge onGrid_zero z0
  have t1 : val t ≤ 1 / 2 := by rw [vt]; exact rn_le ⟨1, -1, by norm_num, by norm_num, by norm_num⟩ z1
  have t2 : val t = 0 ∨ 1 / 2 ^ 200 ≤ |val t| := by
    rcases lo with h | h
    · left; rw [vt, h]; exact roundAt_of_onGrid onGrid_zero
    · right; exact le_trans (by norm_num) ((div_le_div_of_nonneg_right h zero_le_two).trans (Rl.size e (by norm_num)).1)
  obtain ⟨f, e1, -⟩ := s1_ok fma ft (by rw [abs_of_nonneg t0]; exact t1) t2
  have j := Real.mul_abs_le_abs_sin (x := Real.pi * z) (by rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg z0]; linarith only [mul_le_mul_of_nonneg_left z1 Real.pi_pos.le])
  rw [abs_mul, abs_of_pos Real.pi_pos, show 2 / Real.pi * (Real.pi * |z|) = 2 * |z| by have := Real.pi_pos.ne'; field_simp, abs_of_nonneg z0] at j
  rw [c]
  have d : |Real.sin (Real.pi * val t) - Real.sin (Real.pi * z)| ≤ 1 / 10 ^ 12 * |Real.sin (Real.pi * z)| := by
    have L := Real.abs_sin_sub_sin_le (Real.pi * val t) (Real.pi * z)
    rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at L
    have := mul_le_mul Real.pi_lt_four.le e (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg z0] at this
    norm_num at this; linarith only [L, this, j, z0]
  refine ⟨f, ?_, j⟩
  have a := abs_sub_le (val (c1F fma r)) (Real.sin (Real.pi * val t)) (Real.sin (Real.pi * z))
  have b := abs_sub_abs_le_abs_sub (Real.sin (Real.pi * val t)) (Real.sin (Real.pi * z))
  change |val (c1F fma r) - _| ≤ _ at e1
  linarith only [a, b, d, e1, abs_nonneg (Real.sin (Real.pi * z))]

private theorem cos_half (a : ℝ) (k : ℤ) : Real.cos (Real.pi * a) = (if k % 2 = 0 then 1 else -1) * Real.cos (Real.pi * (a - k)) := by
  have := sin_half (a + 1 / 2) k
  rwa [show Real.pi * (a + 1 / 2) = Real.pi * a + Real.pi / 2 by ring, show Real.pi * (a + 1 / 2 - k) = Real.pi * (a - k) + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.sin_add_pi_div_two] at this

private theorem sg_abs {σ x y : ℝ} (h : σ = 1 ∨ σ = -1) : |σ * x - σ * y| = |x - y| ∧ |σ * y| = |y| := by
  rcases h with rfl | rfl
  · simp
  · constructor
    · rw [← mul_sub, abs_mul, abs_neg, abs_one, one_mul]
    · rw [abs_mul, abs_neg, abs_one, one_mul]

/-- **`cos(πb)` and `sin(πb)`**, `b` a multiple of `2^-G`. -/
theorem sc_ok (fma : Bool) {b : Binary64} (fb : Fin64 b) (b1 : |val b| ≤ 2 ^ 40) {G : ℕ} (hG : 1 ≤ G) (hG' : G ≤ 149) {m : ℤ} (hb : val b = m / 2 ^ G) :
    let C := flF (mgF b) (c1F fma (frF b)); let S := flF (mgF b) (s1F fma (frF b))
    (Fin64 C ∧ |val C - Real.cos (Real.pi * val b)| ≤ 37 / 10 ^ 12 * |Real.cos (Real.pi * val b)|) ∧
      (Fin64 S ∧ |val S - Real.sin (Real.pi * val b)| ≤ 35 / 10 ^ 12 * |Real.sin (Real.pi * val b)|) ∧
      (Real.cos (Real.pi * val b) = 0 ∨ 1 / 2 ^ G ≤ |Real.cos (Real.pi * val b)|) ∧ (Real.sin (Real.pi * val b) = 0 ∨ 1 / 2 ^ G ≤ |Real.sin (Real.pi * val b)|) ∧
      (fcF b = false → val S = 0 ∧ Real.sin (Real.pi * val b) = 0) := by
  intro C S
  obtain ⟨k, k1, fr, vr, p, z⟩ := near_ok fb b1
  have g : val (frF b) = ((m - k * 2 ^ G : ℤ) : ℝ) / 2 ^ G := by rw [vr, hb]; push_cast; field_simp
  have g' : val (frF b) = ((m - k * 2 ^ G) * 2 ^ (149 - G) : ℤ) / 2 ^ 149 := by
    rw [g, show (2 : ℝ) ^ 149 = 2 ^ G * 2 ^ (149 - G) by rw [← pow_add]; congr 1; omega]; push_cast; field_simp
  rw [← vr] at k1
  obtain ⟨c1, c2, c3⟩ := c1_ok fma fr k1 g'
  obtain ⟨s1, s2, s3⟩ := s1_ok fma fr k1 ((mul_low g').imp_right fun h => (i2_le (by norm_num)).trans h)
  obtain ⟨C1, C2⟩ := fl_ok (mgF b) c1
  obtain ⟨S1, S2⟩ := fl_ok (mgF b) s1
  have q : (ExecFloat.Binary.toNatBits (mgF b) % 2 = 0) ↔ k % 2 = 0 := by omega
  simp only [q] at C2 S2
  have σ : (if k % 2 = 0 then (1 : ℝ) else -1) = 1 ∨ (if k % 2 = 0 then (1 : ℝ) else -1) = -1 := by split_ifs <;> simp
  rw [cos_half _ k, sin_half _ k, ← vr]
  change val C = _ at C2
  change val S = _ at S2
  rw [C2, S2]
  generalize (if k % 2 = 0 then (1 : ℝ) else -1) = s at *
  have G0 : (0 : ℝ) < 1 / 2 ^ G := by positivity
  refine ⟨⟨C1, by rw [(sg_abs σ).1, (sg_abs (x := 0) σ).2]; exact c2⟩, ⟨S1, by rw [(sg_abs σ).1, (sg_abs (x := 0) σ).2]; exact s2⟩, ?_, ?_, fun h => ?_⟩
  · rw [(sg_abs (x := 0) σ).2]
    obtain ⟨n, hn⟩ : ∃ n : ℤ, 1 / 2 - |val (frF b)| = n / 2 ^ G := by
      obtain ⟨i, rfl⟩ : ∃ i, G = i + 1 := ⟨G - 1, by omega⟩
      rcases abs_choice (val (frF b)) with c | c <;> rw [c, g]
      · exact ⟨2 ^ i - (m - k * 2 ^ (i + 1)), by push_cast; field_simp; ring⟩
      · exact ⟨2 ^ i + (m - k * 2 ^ (i + 1)), by push_cast; field_simp; ring⟩
    rcases mul_low hn with h | h
    · left
      have : |val (frF b)| = 1 / 2 := by linarith only [h]
      have : Real.cos (Real.pi * val (frF b)) = 0 := by
        rw [← Real.cos_abs, abs_mul, this, abs_of_pos Real.pi_pos, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      rw [this, mul_zero]
    · right
      rw [abs_of_nonneg (by linarith only [k1])] at h
      linarith only [h, c3, G0]
  · rw [(sg_abs (x := 0) σ).2]
    rcases mul_low g with h | h
    · left; rw [h, mul_zero, Real.sin_zero, mul_zero]
    · right; linarith only [h, s3, G0]
  · have : bt (frF b) <<< 1 = 0#64 := by
      by_contra c; rw [fcF, ite_eq_right c] at h; exact Bool.noConfusion h
    have r0 : val (frF b) = 0 := by rw [vr, z.1 this, sub_self]
    rw [r0, mul_zero, Real.sin_zero, sub_zero, abs_zero, mul_zero] at s2
    rw [r0, mul_zero, Real.sin_zero, abs_nonpos_iff.1 s2]; simp


private theorem scale {P p U : ℝ} (h : |P - p| ≤ 37 / 10 ^ 12 * |p|) : |P * U - p * U| ≤ 37 / 10 ^ 12 * |p * U| := by
  rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h (abs_nonneg U)

/-- The sum of two products. -/
private theorem core (fma : Bool) {P Q R U V : Binary64} (fP : Fin64 P) (fQ : Fin64 Q) (fU : Fin64 U) (fV : Fin64 V) {p q σ : ℝ} (p1 : |p| ≤ 1) (q1 : |q| ≤ 1)
    (hP : |val P - p| ≤ 37 / 10 ^ 12 * |p|) (hQ : |val Q - q| ≤ 37 / 10 ^ 12 * |q|) (hU : |val U| ≤ 2 ^ 700) (hV : |val V| ≤ 2 ^ 700)
    (hR : R = Q * V ∧ σ = 1 ∨ R = -(Q * V) ∧ σ = -1) :
    Fin64 (maM .nearest fma P U R) ∧
      |val (maM .nearest fma P U R) - (p * val U + σ * (q * val V))| ≤ 4 / 10 ^ 11 * (|p * val U| + |q * val V|) + 1 / 2 ^ 197 := by
  have a1 := scale (U := val U) hP
  have a2 := scale (U := val V) hQ
  have b1 : |p * val U| ≤ 2 ^ 700 := by rw [abs_mul]; exact (mul_le_mul p1 hU (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have b2 : |q * val V| ≤ 2 ^ 700 := by rw [abs_mul]; exact (mul_le_mul q1 hV (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have big : (8 : ℝ) * 2 ^ 700 ≤ 2 ^ 900 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]; exact p2_le (by norm_num)
  have one : (1 : ℝ) ≤ 2 ^ 700 := one_le_pow₀ (by norm_num)
  have c1 := abs_sub_abs_le_abs_sub (val P * val U) (p * val U)
  have c2 := abs_sub_abs_le_abs_sub (val Q * val V) (q * val V)
  have z1 := abs_nonneg (p * val U)
  have z2 := abs_nonneg (q * val V)
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 201 := i2_le (by norm_num)
  have t2 : (1 : ℝ) / 2 ^ 198 = 2 * (1 / 2 ^ 199) ∧ (1 : ℝ) / 2 ^ 197 = 4 * (1 / 2 ^ 199) ∧ (1 : ℝ) / 2 ^ 201 = 1 / 4 * (1 / 2 ^ 199) ∧ (1 : ℝ) / 2 ^ 199 ≤ 1 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨t2, t3, t4, t5⟩ := t2
  have t0 : (0 : ℝ) < 1 / 2 ^ 199 := by positivity
  obtain ⟨fm, em⟩ := mulA fQ fV (by linarith only [c2, a2, b2, big, one])
  have R' : Fin64 R ∧ |val R - σ * (val Q * val V)| ≤ 1 / 2 ^ 53 * |val Q * val V| + 1 / 2 ^ 1000 ∧ |σ * (val Q * val V) - σ * (q * val V)| = |val Q * val V - q * val V| ∧
      |σ * (q * val V)| = |q * val V| := by
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [one_mul, and_true] using ⟨fm, em⟩
    · refine ⟨neg_fin fm, ?_, sg_abs (.inr rfl)⟩
      rw [val_neg fm, show -val (Q * V) - -1 * (val Q * val V) = -(val (Q * V) - val Q * val V) by ring, abs_neg]; exact em
  obtain ⟨fR, eR, e1, e2⟩ := R'
  have c3 := abs_sub_le (val R) (σ * (val Q * val V)) (σ * (q * val V))
  have c4 := abs_sub_abs_le_abs_sub (val R) (σ * (q * val V))
  rw [e1] at c3
  rw [e2] at c4
  generalize (1 : ℝ) / 2 ^ 1000 = τ at *
  rw [t4] at t1
  rw [t3]
  generalize (1 : ℝ) / 2 ^ 199 = ε at *
  have d3 : |val R - σ * (q * val V)| ≤ 38 / 10 ^ 12 * |q * val V| + 1 / 4 * ε := by norm_num [-abs_mul] at eR ⊢; linarith only [c3, eR, a2, c2, t1, z2]
  obtain ⟨f, e⟩ := Mathri.Special.BesselK.F32.ma_ok fma fP fU fR (M := 2 * |p * val U| + 2 * |q * val V| + ε) (by linarith only [c1, a1, c4, d3, z1, z2, t0])
    (by linarith only [b1, b2, big, t5, one])
  refine ⟨f, ?_⟩
  have g := abs_add_three (val (maM .nearest fma P U R) - (val P * val U + val R)) (val P * val U - p * val U) (val R - σ * (q * val V))
  rw [show val (maM .nearest fma P U R) - (val P * val U + val R) + (val P * val U - p * val U) + (val R - σ * (q * val V)) =
    val (maM .nearest fma P U R) - (p * val U + σ * (q * val V)) by ring] at g
  rw [t2] at e
  norm_num [-abs_mul] at e ⊢; linarith only [g, e, a1, d3, z1, z2, t0]

/-- The factors for the order: `b = a` for `v = -a`, `b = 0` for `v = a`. -/
theorem cs_of {a b : ℝ} (hb : b = 0 ∨ b = a) (y : Bool) :
    Cs a (if y then Real.sin (Real.pi * b) else Real.cos (Real.pi * b)) (if y then -Real.cos (Real.pi * b) else Real.sin (Real.pi * b)) := by
  rcases hb with rfl | rfl <;> cases y <;> simp [Cs]

variable {a x : ℝ} {b J Y J' Y' : Binary64}

/-- **`rfF`.** The operand that is not asked for is 0 for an integer. -/
theorem rf_ok (fma y : Bool) (fb : Fin64 b) (hb : val b = 0 ∨ val b = a) (b0 : 0 ≤ a) (b1 : a ≤ 2 ^ 24) (hg : ∃ m : ℤ, val b = m / 2 ^ 149)
    (hg1 : 1 ≤ a → ∃ m : ℤ, val b = m / 2 ^ 23) (h : PartOK a x J Y)
    (hJ : J' = J ∨ y = true ∧ fcF b = false ∧ Fin64 J' ∧ val J' = 0) (hY : Y' = Y ∨ y = false ∧ fcF b = false ∧ Fin64 Y' ∧ val Y' = 0) {c s : ℝ}
    (hc : c = if y then Real.sin (Real.pi * val b) else Real.cos (Real.pi * val b)) (hs : s = if y then -Real.cos (Real.pi * val b) else Real.sin (Real.pi * val b)) :
    Fin64 (rfF fma y b J' Y') ∧ F32.CondClose (rndF (rfF fma y b J' Y')) (c * jV a x - s * yV a x) |c * jD a x - s * yD a x| 0 := by
  have hCs : Cs a c s := by rw [hc, hs]; exact cs_of hb y
  have b40 : |val b| ≤ 2 ^ 40 := by
    have e : (0 : ℝ) ≤ 2 ^ 40 := by positivity
    rcases hb with h | h <;> rw [h]
    · rw [abs_zero]; exact e
    · rw [abs_of_nonneg b0]; exact b1.trans (by norm_num)
  obtain ⟨m, hm⟩ := hg
  obtain ⟨⟨C1, C2⟩, ⟨S1, S2⟩, -, -, I⟩ := sc_ok fma fb b40 (by norm_num) le_rfl hm
  obtain ⟨⟨fJ, bJ⟩, ⟨fY, bY⟩, h⟩ := h
  have big : (0 : ℝ) ≤ 2 ^ 700 := by positivity
  have hJ1 : Fin64 J' ∧ |val J'| ≤ 2 ^ 700 := by
    rcases hJ with rfl | ⟨-, -, f, v⟩
    exacts [⟨fJ, bJ⟩, ⟨f, by rw [v, abs_zero]; exact big⟩]
  have hY1 : Fin64 Y' ∧ |val Y'| ≤ 2 ^ 700 := by
    rcases hY with rfl | ⟨-, -, f, v⟩
    exacts [⟨fY, bY⟩, ⟨f, by rw [v, abs_zero]; exact big⟩]
  -- the computed value against the operands
  have K : Fin64 (rfF fma y b J' Y') ∧ |val (rfF fma y b J' Y') - (c * val J - s * val Y)| ≤ 4 / 10 ^ 11 * (|c * val J| + |s * val Y|) + 1 / 2 ^ 197 := by
    cases y with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hc hs
      have hJ : J' = J := hJ.elim id fun h => absurd h.1 (by decide)
      obtain ⟨f, e⟩ := core fma C1 S1 hJ1.1 hY1.1 (σ := -1) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) C2 (S2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
        hJ1.2 hY1.2 (.inr ⟨rfl, rfl⟩)
      have r : Real.sin (Real.pi * val b) * val Y' = Real.sin (Real.pi * val b) * val Y := by
        rcases hY with rfl | ⟨-, i, -⟩
        · rfl
        · rw [(I i).2, zero_mul, zero_mul]
      rw [r, hJ, ← hc, ← hs, neg_one_mul, ← sub_eq_add_neg] at e
      subst hJ
      exact ⟨f, e⟩
    | true =>
      simp only [ite_true] at hc hs
      have hY : Y' = Y := hY.elim id fun h => absurd h.1 (by decide)
      obtain ⟨f, e⟩ := core fma C1 S1 hY1.1 hJ1.1 (σ := 1) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) C2 (S2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
        hY1.2 hJ1.2 (.inl ⟨rfl, rfl⟩)
      have r : Real.sin (Real.pi * val b) * val J' = Real.sin (Real.pi * val b) * val J := by
        rcases hJ with rfl | ⟨-, i, -⟩
        · rfl
        · rw [(I i).2, zero_mul, zero_mul]
      have s' : Real.cos (Real.pi * val b) = -s := by rw [hs, neg_neg]
      rw [r, hY, s', ← hc, one_mul, neg_mul, abs_neg, add_comm |s * val Y|, neg_add_eq_sub] at e
      subst hY
      exact ⟨f, e⟩
  obtain ⟨f, e⟩ := K
  refine ⟨f, ?_⟩
  have c1 : |c| ≤ 1 := by rw [hc]; split_ifs; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
  have s1 : |s| ≤ 1 := by rw [hs]; split_ifs; exacts [by rw [abs_neg]; exact Real.abs_cos_le_one _, Real.abs_sin_le_one _]
  set W := val (rfF fma y b J' Y') with hW
  rcases h with h | ⟨a1, j1, j2, y1, y2⟩
  · -- near
    have h := h c s hCs
    have V0 := aL_1 (c * jV a x - s * yV a x) (c * jD a x - s * yD a x)
    have t := abs_sub_le W (c * val J - s * val Y) (c * jV a x - s * yV a x)
    rw [show c * val J - s * val Y - (c * jV a x - s * yV a x) = c * (val J - jV a x) - s * (val Y - yV a x) by ring] at t
    have p1 := abs_nonneg (c * val J)
    have p2 := abs_nonneg (s * val Y)
    have g : |W - (c * jV a x - s * yV a x)| ≤ 985 / 1000 / 2 ^ 25 * CV a x c s + 1 / 2 ^ 197 := by linarith only [t, e, h, p1, p2]
    rw [CV] at g
    have p3 := abs_nonneg (c * jD a x - s * yD a x)
    rcases le_total (1 / 2 ^ 160) (aL (c * jV a x - s * yV a x) (c * jD a x - s * yD a x)) with q | q
    · refine rnd_al f p3 ?_
      rw [show aL (c * jV a x - s * yV a x) |c * jD a x - s * yD a x| = aL (c * jV a x - s * yV a x) (c * jD a x - s * yD a x) by rw [aL, abs_abs, aL]]
      norm_num [-abs_mul, -one_div] at g q ⊢; linarith only [g, q]
    · have v : |c * jV a x - s * yV a x| ≤ 1 / 2 ^ 160 := by linarith only [V0, q, p3]
      have w := abs_sub_abs_le_abs_sub W (c * jV a x - s * yV a x)
      exact cond_small f p3 (by norm_num [-abs_mul, -one_div] at g q v ⊢; linarith only [g, q, v, w]) (v.trans (i2_le (by norm_num)))
  · -- far below the turning point
    obtain ⟨n, hn⟩ := hg1 a1
    obtain ⟨-, -, c0, s0, -⟩ := sc_ok fma fb b40 (by norm_num) (by norm_num) hn
    have s0 : s = 0 ∨ 1 / 2 ^ 23 ≤ |s| := by
      rw [hs]; split_ifs
      · rw [neg_eq_zero, abs_neg]; exact c0
      · exact s0
    have p3 := abs_nonneg (c * jD a x - s * yD a x)
    have cj : ∀ {t : ℝ}, |t| ≤ 1 / 2 ^ 210 → |c * t| ≤ 1 / 2 ^ 210 := fun h => by
      rw [abs_mul]; exact (mul_le_mul c1 h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have j1 := cj j1
    have j2 := cj j2
    rcases s0 with s0 | s0
    · rw [s0, zero_mul, sub_zero, abs_zero, add_zero] at e
      rw [s0, zero_mul, zero_mul, sub_zero]
      have w := abs_sub_abs_le_abs_sub W (c * val J)
      have i : (1 : ℝ) / 2 ^ 210 ≤ 1 / 2 ^ 197 := i2_le (by norm_num)
      have i' : (1 : ℝ) / 2 ^ 155 = 2 ^ 42 * (1 / 2 ^ 197) := by norm_num
      have i0 : (0 : ℝ) < 1 / 2 ^ 197 := by positivity
      refine cond_small f (abs_nonneg _) ?_ ?_ <;> rw [i']
      · norm_num [-abs_mul, -one_div] at e ⊢; linarith only [w, e, j1, i, i0]
      · norm_num [-abs_mul, -one_div]; linarith only [j2, i, i0]
    · have ps : ∀ {t : ℝ}, 2 ^ 170 ≤ -t → |s| * -t = |s * t| ∧ 2 ^ 147 ≤ |s * t| := fun {t} h => by
        have t0 : 0 ≤ -t := le_trans (by positivity) h
        have : |s| * -t = |s * t| := by rw [abs_mul, ← abs_neg t, abs_of_nonneg t0]
        refine ⟨this, ?_⟩
        rw [← this]
        exact le_trans (by norm_num) (mul_le_mul s0 h (by positivity) (abs_nonneg _))
      obtain ⟨-, q1⟩ := ps y1
      obtain ⟨-, q2⟩ := ps y2
      have i : (1 : ℝ) / 2 ^ 210 ≤ 1 := by norm_num
      have i' : (1 : ℝ) / 2 ^ 197 ≤ 1 := by norm_num
      have y1' : val Y < 0 := by have : (0 : ℝ) < 2 ^ 170 := by positivity
                                 linarith only [this, y1]
      have y2' : yV a x < 0 := by have : (0 : ℝ) < 2 ^ 170 := by positivity
                                  linarith only [this, y2]
      obtain ⟨w1, w2⟩ := abs_le.1 e
      obtain ⟨w3, w4⟩ := abs_le.1 j1
      obtain ⟨w5, w6⟩ := abs_le.1 j2
      have n1 : (2 : ℝ) ^ 147 = 2 ^ 17 * 2 ^ 130 := by norm_num
      have n0 : (1 : ℝ) ≤ 2 ^ 130 := by norm_num
      refine cond_big f p3 ?_
      generalize (2 : ℝ) ^ 147 = B at *
      generalize (2 : ℝ) ^ 130 = B' at *
      rcases lt_or_gt_of_ne (show s ≠ 0 by rintro rfl; rw [abs_zero] at s0; norm_num at s0) with n | n
      · right
        rw [abs_of_pos (mul_pos_of_neg_of_neg n y1')] at q1 w1 w2
        rw [abs_of_pos (mul_pos_of_neg_of_neg n y2')] at q2
        constructor <;> linarith only [w1, w2, w3, w4, w5, w6, q1, q2, i, i', j1, n1, n0]
      · left
        rw [abs_of_neg (mul_neg_of_pos_of_neg n y1')] at q1 w1 w2
        rw [abs_of_neg (mul_neg_of_pos_of_neg n y2')] at q2
        constructor <;> linarith only [w1, w2, w3, w4, w5, w6, q1, q2, i, i', j1, n1, n0]

end Mathri.Special.BesselJV.F32
