/-
The error of the kernel of `Mathri.Asinh.NF.Kernel`, in pieces: its polynomial (`k_poly`), the sum
(`k_sum`), the width of the test (`k_width`) and the bounds its users need, on reals (`k_tail`).
-/
module

public import Mathri.Asinh.F64.AnyMode.NoFma.Fn
public import Mathri.Log.F64.CR.NoFma.Data
public import Mathri.Log.F64.CR.FastEnd
public import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.F64.Split
import Mathri.Log.F64.AnyMode.NoFma.Sizes
public import Mathri.Log.F64.AnyMode.NoFma.Err
import Mathri.Log.F64.AnyMode.CrKer
import Mathri.Log.F64.CR.FastData
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Asinh.NF

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Log2 Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The constants of the kernel. -/
abbrev KP : LFWords := Mathri.Log.F64.CR.FastData.P

/-- The sum with a larger low part than the logarithm's. -/
theorem k_sum {B φ W v2 q Q G M h e1 a l0 l Y st : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 3 / 4)
    (hW0 : 0 ≤ W) (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M)
    (hv2 : RndM v2 W) (hqQ : |q - Q| ≤ 45 / 10 * B / 2 ^ 53) (hq : |q| ≤ 102 / 100 * B)
    (hG : |W * Q - G| ≤ φ / 2 ^ 53 * W) (hh : RndM h st) (he1 : RndM e1 (st - h))
    (ha : |a| ≤ M / 2 ^ 15) (hY : st + a + G = Y)
    (hl0 : RndM l0 (e1 + a)) (hl : RndM2 l (v2 * q) l0) :
    |h + l - Y| ≤ (11 * B + φ) / 2 ^ 53 * W + 30 / 2 ^ 70 * M ∧
      |l| ≤ 104 / 100 * B * W + M / 2 ^ 14 := by
  have hh' : |st - h| ≤ M / 2 ^ 52 + 1 / 2 ^ 199 := by
    rw [abs_sub_comm, hM]; exact hh
  obtain ⟨d1, b1⟩ := he1.abs_le hh'
  have be1 : |e1| ≤ M / 2 ^ 51 := by linarith only [b1, hM0]
  have be : |e1 + a| ≤ M / 2 ^ 15 + M / 2 ^ 51 := by
    have := abs_add_le e1 a
    linarith only [this, be1, ha]
  obtain ⟨d0, b0⟩ := hl0.abs_le be
  have b0' : |l0| ≤ M / 2 ^ 15 + M / 2 ^ 40 := by linarith only [b0, be, hM0]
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
  have c2 : |m + l0| ≤ 1022 / 1000 * (B * W) + M / 2 ^ 15 + M / 2 ^ 40 + B / 2 ^ 197 +
      1 / 2 ^ 199 := by
    have := abs_add_le m l0
    linarith only [this, bm, b0', hBW, hB0]
  obtain ⟨dl, bl⟩ := hm2.abs_le c2
  refine ⟨?_, by linarith only [bl, hBW, hB1, hM0]⟩
  have e : h + l - Y = (l - (m + l0)) + (m - v2 * q) + (v2 * q - W * Q) + (W * Q - G) +
      (l0 - (e1 + a)) + (e1 - (st - h)) := by rw [← hY]; ring
  rw [e]
  have a1 := abs_add_le ((l - (m + l0)) + (m - v2 * q) + (v2 * q - W * Q) + (W * Q - G) +
    (l0 - (e1 + a))) (e1 - (st - h))
  have a2 := abs_add_le ((l - (m + l0)) + (m - v2 * q) + (v2 * q - W * Q) + (W * Q - G))
    (l0 - (e1 + a))
  have a3 := abs_add_le ((l - (m + l0)) + (m - v2 * q) + (v2 * q - W * Q)) (W * Q - G)
  have a4 := abs_add_le ((l - (m + l0)) + (m - v2 * q)) (v2 * q - W * Q)
  have a5 := abs_add_le (l - (m + l0)) (m - v2 * q)
  linarith only [a1, a2, a3, a4, a5, dl, dm, c0, hG, d0, d1, hBW, hB0, hB1, hM0]

/-- One step `x·y + z` of the polynomial. -/
theorem k_step (m : Mode) {x y z : Binary64} {X Z : ℝ} (fx : Fin64 x) (fy : Fin64 y)
    (fz : Fin64 z) (hx : |val x| ≤ 1) (hy : |val y| ≤ X) (hz : |val z| ≤ Z) (hX : X ≤ 8)
    (hZ : Z ≤ 8) :
    Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.mul x y m) z m) ∧
      RndM2 (val (ExecFloat.Binary.add (ExecFloat.Binary.mul x y m) z m)) (val x * val y) (val z) := by
  have X0 := (abs_nonneg _).trans hy
  have p : |val x * val y| ≤ X := by
    rw [abs_mul]
    have := mul_le_mul hx hy (abs_nonneg _) zero_le_one; linarith only [this]
  obtain ⟨g, r⟩ := lcr_mul m fx fy (p.trans (hX.trans (by norm_num)))
  have bm := (r.abs_le p).2
  obtain ⟨g2, r2⟩ := lcr_add m g fz (by
    have := abs_add_le (val (ExecFloat.Binary.mul x y m)) (val z)
    linarith only [this, bm, hz, hX, hZ])
  exact ⟨g2, _, r, r2⟩

/-- The polynomial `Q` of the logarithm on `v`. -/
theorem k_poly {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly KP (lfG 1) 0 B φ cE p0 p1 p2 p3 p4 p5) (m : Mode) {v : Binary64} (fv : Fin64 v)
    (hv' : |val v| ≤ 3 / 512) :
    let v2 := ExecFloat.Binary.mul v v m
    let Q := lnaQ m KP v v2
    Fin64 v2 ∧ Fin64 Q ∧ |val Q - quintR p0 p1 p2 p3 p4 p5 (val v)| ≤ 45 / 10 * B / 2 ^ 53 ∧
      |val Q| ≤ 102 / 100 * B ∧ |val v2| ≤ 1 / 2 ^ 13 ∧ RndM (val v2) (val v * val v) := by
  intro v2' Q'
  unfold Q' v2' lnaQ
  clear Q' v2'
  have hd' := hP.dec
  simp only [Bool.and_eq_true] at hd'
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := hd'
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace b0 := cast b0; replace b1 := cast b1
  replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  push_cast at hB0 hB1 b0 b1 b2 b3 b4 b5
  have hB00 : (0 : ℝ) ≤ B := le_trans (by norm_num) hB0
  have b34 : ∀ {x : ℝ}, |x| ≤ B → |x| ≤ 1 := fun h => by linarith only [h, hB1]
  have bp : ∀ {x : Binary64} {q : ℚ}, val x = q → |(q : ℝ)| ≤ B → |val x| ≤ 1 :=
    fun h1 h2 => by rw [h1]; exact b34 h2
  have hv1 : |val v| ≤ 1 := hv'.trans (by norm_num)
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lcr_mul m fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  set v2 := ExecFloat.Binary.mul v v m with hv2d
  have hv2 : |val v2| ≤ 1 / 2 ^ 13 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  have hv2' : |val v2| ≤ 1 := hv2.trans (by norm_num)
  obtain ⟨g1, r1⟩ := k_step m (X := 1) (Z := 1) fv f5 f4 hv1 (bp w5 b5) (bp w4 b4) (by norm_num)
    (by norm_num)
  obtain ⟨g2, r2⟩ := k_step m (X := 1) (Z := 1) fv f3 f2 hv1 (bp w3 b3) (bp w2 b2) (by norm_num)
    (by norm_num)
  obtain ⟨g4, r4⟩ := k_step m (X := 1) (Z := 1) fv f1 f0 hv1 (bp w1 b1) (bp w0 b0) (by norm_num)
    (by norm_num)
  rw [w5, w4] at r1; rw [w3, w2] at r2; rw [w1, w0] at r4
  set t1 := ExecFloat.Binary.add (ExecFloat.Binary.mul v (d64 KP.p5) m) (d64 KP.p4) m with ht1d
  set t2 := ExecFloat.Binary.add (ExecFloat.Binary.mul v (d64 KP.p3) m) (d64 KP.p2) m with ht2d
  set t4 := ExecFloat.Binary.add (ExecFloat.Binary.mul v (d64 KP.p1) m) (d64 KP.p0) m with ht4d
  have small : ∀ {x : Binary64} {p q : ℝ}, RndM2 (val x) (val v * p) q → |p| ≤ B →
      |q| ≤ B → |val x| ≤ 2 := by
    intro x p q r hp hq
    have h1 : |val v * p| ≤ 3 / 4 := by
      rw [abs_mul]
      have := mul_le_mul hv1 hp (abs_nonneg _) zero_le_one
      linarith only [this, hB1]
    have := (r.abs_le h1 (hq.trans hB1) (by norm_num)
      (by norm_num)).2
    linarith only [this]
  have bt1 := small r1 b5 b4
  have bt2 := small r2 b3 b2
  have bt4 := small r4 b1 b0
  obtain ⟨g3, r3⟩ := k_step m (X := 2) (Z := 2) fv2 g1 g2 hv2' bt1 bt2 (by norm_num) (by norm_num)
  set t3 := ExecFloat.Binary.add (ExecFloat.Binary.mul v2 t1 m) t2 m with ht3d
  have bt3 : |val t3| ≤ 8 := by
    have h1 : |val v2 * val t1| ≤ 1 := by
      rw [abs_mul]
      have := mul_le_mul hv2 bt1 (abs_nonneg _) (by positivity); linarith only [this]
    have := (r3.abs_le h1 bt2 le_rfl le_rfl).2
    linarith only [this]
  obtain ⟨g5, r5⟩ := k_step m (X := 8) (Z := 2) fv2 g3 g4 hv2' bt3 bt4 (by norm_num) (by norm_num)
  change Fin64 v2 ∧ Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.mul v2 t3 m) t4 m) ∧
    |val (ExecFloat.Binary.add (ExecFloat.Binary.mul v2 t3 m) t4 m) -
      quintR p0 p1 p2 p3 p4 p5 (val v)| ≤ 45 / 10 * B / 2 ^ 53 ∧
    |val (ExecFloat.Binary.add (ExecFloat.Binary.mul v2 t3 m) t4 m)| ≤ 102 / 100 * B ∧
    |val v2| ≤ 1 / 2 ^ 13 ∧ RndM (val v2) (val v * val v)
  set Q := ExecFloat.Binary.add (ExecFloat.Binary.mul v2 t3 m) t4 m with hQd
  obtain ⟨hqQ, hqb, -⟩ := lna_quint hB0 hB1 hv' b0 b1 b2
    b3 b4 b5 rv2 r1 r2 r4 r3 r5
  exact ⟨fv2, g5, hqQ, hqb, hv2, rv2⟩

/-- **The width** `w = v²·cV + |h|·cH`, `M = |s + t|`, `W = v²`. -/
theorem k_width (m : Mode) {v2 h : Binary64} {W M : ℝ} (fv2 : Fin64 v2) (fh : Fin64 h)
    (hv2' : |val v2| ≤ 1) (dv : |val v2 - W| ≤ W / 2 ^ 52 + 1 / 2 ^ 199) (hW0 : 0 ≤ W)
    (hW1 : W ≤ 1 / 2 ^ 14) (g1 : |val h| ≤ M + M / 2 ^ 52 + 1 / 2 ^ 199)
    (g2 : M - M / 2 ^ 52 - 1 / 2 ^ 199 ≤ |val h|) (hM0 : 1 / 2 ^ 60 ≤ M) (hst1 : M ≤ 1101)
    (bh : |val h| ≤ 1102) :
    let w := ExecFloat.Binary.add (ExecFloat.Binary.mul v2 (d64 (wV KP)) m)
      (ExecFloat.Binary.mul (lfAbs h) (d64 wH) m) m
    Fin64 w ∧ 31 / 2 ^ 53 * W + 99 / 100 * M / 2 ^ 63 ≤ val w ∧
      val w ≤ 35 / 2 ^ 53 * W + M / 2 ^ 60 := by
  intro w'
  unfold w'
  clear w'
  have M0 : 0 ≤ M := le_trans (by positivity) hM0
  obtain ⟨fab, vab⟩ := lfAbs_spec fh
  obtain ⟨fV, wVv⟩ := of_decodes (w := wV KP) (q := 33 / 9007199254740992) (by decide +kernel)
  obtain ⟨fH, wHv⟩ := of_decodes (w := wH) (q := 1 / 4611686018427387904) (by decide +kernel)
  push_cast at wVv wHv
  rw [show (33 : ℝ) / 9007199254740992 = 33 / 2 ^ 53 by norm_num] at wVv
  rw [show (1 : ℝ) / 4611686018427387904 = 1 / 2 ^ 62 by norm_num] at wHv
  obtain ⟨fm1, rm1⟩ := lcr_mul m fv2 fV (by
    rw [wVv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 33 / 2 ^ 53)]
    exact le_trans (mul_le_mul_of_nonneg_right hv2' (by norm_num)) (by norm_num))
  obtain ⟨fm2, rm2⟩ := lcr_mul m fab fH (by
    rw [vab, wHv, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 62)]
    exact le_trans (mul_le_mul_of_nonneg_right bh (by norm_num)) (by norm_num))
  rw [wVv] at rm1
  rw [vab, wHv] at rm2
  set m1 := ExecFloat.Binary.mul v2 (d64 (wV KP)) m with hm1d
  set m2 := ExecFloat.Binary.mul (lfAbs h) (d64 wH) m with hm2d
  obtain ⟨v1', v2''⟩ := abs_le.1 dv
  have p1 := mul_le_mul_of_nonneg_right (show W - (W / 2 ^ 52 + 1 / 2 ^ 199) ≤
    val v2 by linarith only [v1']) (by norm_num : (0 : ℝ) ≤ 33 / 2 ^ 53)
  have p2 := mul_le_mul_of_nonneg_right (show val v2 ≤
    W + (W / 2 ^ 52 + 1 / 2 ^ 199) by linarith only [v2''])
    (by norm_num : (0 : ℝ) ≤ 33 / 2 ^ 53)
  have b1m : |val v2 * (33 / 2 ^ 53)| ≤ 33 / 2 ^ 53 * (W) * (1001 / 1000) + 1 / 2 ^ 190 := by
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [p1, hW0, hW1]
    · linarith only [p2, hW0, hW1]
  have e1m := rm1
  unfold RndM at e1m
  have q1 : 32 / 2 ^ 53 * (W) - 1 / 2 ^ 180 ≤ val m1 := by
    have h1 := abs_le.1 e1m
    linarith only [h1.1, b1m, p1, hW0]
  have q2 : val m1 ≤ 34 / 2 ^ 53 * (W) + 1 / 2 ^ 180 := by
    have h1 := abs_le.1 e1m
    linarith only [h1.2, b1m, p2, hW0]
  have e2m := rm2
  unfold RndM at e2m
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg (val h)) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 62))] at e2m
  have r1 : M / 2 ^ 63 ≤ val m2 := by
    have h1 := abs_le.1 e2m
    linarith only [h1.1, g2, hM0]
  have r2 : val m2 ≤ M / 2 ^ 61 := by
    have h1 := abs_le.1 e2m
    linarith only [h1.2, g1, hM0]
  have m10 : -(1 / 2 ^ 180) ≤ val m1 := by linarith only [q1, hW0]
  obtain ⟨fw, rw'⟩ := lcr_add m fm1 fm2 (by
    have h1 : |val m1| ≤ 1 := abs_le.2 ⟨le_trans (by norm_num) m10, by linarith only [q2, hW1]⟩
    have h2 : |val m2| ≤ 1 := by
      rw [abs_of_nonneg (le_trans (by positivity) r1)]; linarith only [r2, hst1]
    exact (abs_add_le _ _).trans (le_trans (add_le_add h1 h2) (by norm_num)))
  change Fin64 (ExecFloat.Binary.add m1 m2 m) ∧ _ ∧ _
  set w := ExecFloat.Binary.add m1 m2 m with hwd
  have s0 : |val m1 + val m2| ≤ 34 / 2 ^ 53 * (W) + M / 2 ^ 61 + 1 / 2 ^ 180 :=
    abs_le.2 ⟨by linarith only [q1, r1, hW0, M0], by linarith only [q2, r2]⟩
  have e3 := rw'
  unfold RndM at e3
  have wlo : 31 / 2 ^ 53 * (W) + 99 / 100 * M / 2 ^ 63 ≤ val w := by
    have h1 := abs_le.1 e3
    linarith only [h1.1, s0, q1, r1, hW0, hM0]
  have whi : val w ≤ 35 / 2 ^ 53 * (W) + M / 2 ^ 60 := by
    have h1 := abs_le.1 e3
    linarith only [h1.2, s0, q2, r2, hW0, hM0]
  exact ⟨fw, wlo, whi⟩

/-- The bounds of `NK` and `NKS`, on reals: `M = |s + t|`, `W = v²`. -/
theorem k_tail {B W M h l w T : ℝ} (_ : 0 ≤ B) (hB : B ≤ 500001 / 1000000) (hW0 : 0 ≤ W)
    (hW1 : W ≤ 1 / 2 ^ 14) (hM0 : 1 / 2 ^ 60 ≤ M) (hM1 : M ≤ 1101) (hW2 : W ≤ M / 21)
    (hδ : |h + l - T| ≤ 7 / 2 ^ 53 * W + 70 / 2 ^ 70 * M)
    (c2 : |l| ≤ 104 / 100 * B * W + M / 2 ^ 14)
    (wlo : 31 / 2 ^ 53 * W + 99 / 100 * M / 2 ^ 63 ≤ w) (whi : w ≤ 35 / 2 ^ 53 * W + M / 2 ^ 60)
    (g2 : M - M / 2 ^ 52 - 1 / 2 ^ 199 ≤ |h|) (bh : |h| ≤ 1102)
    (hTM : 94 / 100 * M ≤ |T| ∧ |T| ≤ 106 / 100 * M) :
    w ≤ 1 ∧ |h + l - T| + (|l| + w) / 2 ^ 52 + 1 / 2 ^ 197 ≤ w ∧ w ≤ |h| / 2 ^ 41 ∧
      |l| ≤ |h| / 4 ∧ |h| ≤ 2 ^ 11 ∧ |l| ≤ 1 ∧ (2 : ℝ) ^ (-900 : ℤ) ≤ |T| ∧ |T| ≤ 2 ^ 11 ∧
      |h + l - T| + 1 / 2 ^ 900 ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T| ∧ |l| ≤ |h| / 8 ∧
      |h + l - T| + (2 * |l| + 8 * w) / 2 ^ 52 + 1 / 2 ^ 196 ≤ w ∧
      |h + l - T| + |l| / 2 ^ 52 + 1 / 2 ^ 400 ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T| ∧
      (2 : ℝ) ^ (-70 : ℤ) ≤ |T| := by
  have h1 := mul_le_mul_of_nonneg_right hB hW0
  have bl : |l| ≤ 53 / 100 * W + M / 2 ^ 14 := by
    have h2 := mul_le_mul_of_nonneg_right (show 104 / 100 * B ≤ 53 / 100 by linarith only [hB]) hW0
    linarith only [c2, h2]
  have h2 := mul_le_mul_of_nonneg_left hTM.1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
  have q900 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have q400 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hf : |h + l - T| + 1 / 2 ^ 900 ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T| := by
    linarith only [h2, q900, hδ, hW2, hM0]
  have hT70 : (2 : ℝ) ^ (-70 : ℤ) ≤ |T| := by
    have h3 : (2 : ℝ) ^ (-70 : ℤ) ≤ 94 / 100 * (1 / 2 ^ 60) := by norm_num
    exact h3.trans ((mul_le_mul_of_nonneg_left hM0 (by norm_num)).trans hTM.1)
  have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |T| :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hT70
  refine ⟨by linarith only [whi, hW1, hM1], by linarith only [hδ, wlo, whi, bl, hW0, hW2, hM0],
    by linarith only [whi, hW2, g2, hM0], by linarith only [bl, hW2, g2, hM0],
    by linarith only [bh], by linarith only [bl, hW1, hM1], h900, by linarith only [hTM.2, hM1], hf,
    by linarith only [bl, hW2, g2, hM0], by linarith only [hδ, wlo, whi, bl, hW0, hW2, hM0],
    by linarith only [h2, q400, hδ, hW2, bl, hM0], hT70⟩

end Mathri.Asinh.NF
