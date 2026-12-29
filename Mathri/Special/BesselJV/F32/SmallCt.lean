/-
`ctF`, `cot(πμ)·(e^(-2μ·l) - 1)`, against `-C(μ)·Λ(μ, t)`, `t = x/2` (`ct_ok`).
-/
module

public import Mathri.Special.BesselJV.F32.SmallE1
public import Mathri.Special.BesselJV.SmallLog
import Mathri.Special.BesselV.F32.EmSpec
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.Special.BesselN.F32.OscPoly
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.Poly Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 Mathri.Special.BesselV

set_option exponentiation.threshold 2000

/-! ## The sine and the cosine -/

theorem cs_l1 : (wordsOK 120 OscData.siW (OscData.siW.map (wz 120)) = true ∧ dl (OscData.siW.map (wz 120)) ≤ 2 ^ 130) ∧
    (wordsOK 120 OscData.coW (OscData.coW.map (wz 120)) = true ∧ dl (OscData.coW.map (wz 120)) ≤ 2 ^ 130) := by decide +kernel

/-- A polynomial in the rounded square. -/
theorem po_ok (fma : Bool) {W : List ℕ} (hW : wordsOK 120 W (W.map (wz 120)) = true) (hd : dl (W.map (wz 120)) ≤ 2 ^ 130)
    (hf : (∀ c ∈ fls W, Fin64 c) ∧ RiemannZeta.absF (fls W) ≤ 2 ^ 10) (hl : (fls W).length ≤ 2 ^ 3) {z : Binary64} (fz : Fin64 z) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 4)
    (hz : |val z - t| ≤ 1 / 2 ^ 54) : Fin64 (poF fma 3 W z) ∧ |val (poF fma 3 W z) - pvF (fls W) t| ≤ 12 / 10 ^ 12 := by
  have z1 : |val z| ≤ 1 := by
    rw [abs_le] at hz ⊢; norm_num at hz ⊢; constructor <;> linarith only [hz.1, hz.2, t0, t1]
  obtain ⟨f, e⟩ := est5 fma fz z1 (k := 3) (by norm_num) hf.1 hl (hf.2.trans (by norm_num))
  obtain ⟨-, w, -⟩ := wordsOK_spec hW
  have d := (dl_spec (W.map (wz 120)) z1 (abs_le.2 ⟨by linarith only [t0], by linarith only [t1]⟩ : |t| ≤ 1)).trans
    (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))
  rw [← w, ← w, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at d
  have h2 : ((dl (W.map (wz 120)) : ℕ) : ℝ) ≤ 2 ^ 130 := by exact_mod_cast hd
  have n9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 100 := i2_le (by norm_num)
  have e := e.trans (add_le_add_right n9 _)
  generalize ((dl (W.map (wz 120)) : ℕ) : ℝ) = D at *
  have a := mul_le_mul_of_nonneg_left hf.2 (by positivity : (0 : ℝ) ≤ ((3 : ℕ) : ℝ) / 2 ^ 48)
  refine ⟨f, ?_⟩
  have t := abs_sub_le (val (est .nearest fma (pw5 z) 3 (fls W))) (pvF (fls W) (val z)) (pvF (fls W) t)
  change |val (est .nearest fma (pw5 z) 3 (fls W)) - _| ≤ _
  push_cast at a e
  norm_num at d h2 a e t ⊢; linarith only [d, h2, a, e, t]

/-- `cos(πm)`, `sin(πm)` and `2·|m| ≤ |sin(πm)|`. -/
theorem cs_ok (fma : Bool) {m : Binary64} (fm : Fin64 m) (m1 : |val m| ≤ 1 / 2) (m0 : 1 / 2 ^ 200 ≤ |val m|) :
    (Fin64 (poF fma 3 OscData.coW (m * m)) ∧ |val (poF fma 3 OscData.coW (m * m)) - Real.cos (Real.pi * val m)| ≤ 243 / 10 ^ 12) ∧
      (Fin64 (m * poF fma 3 OscData.siW (m * m)) ∧
        |val (m * poF fma 3 OscData.siW (m * m)) - Real.sin (Real.pi * val m)| ≤ 35 / 10 ^ 12 * |Real.sin (Real.pi * val m)|) ∧
      2 * |val m| ≤ |Real.sin (Real.pi * val m)| := by
  have pp := Real.pi_pos
  have q1 : val m ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) m1 2).trans (by norm_num)
  have i10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  have m2 : |val m * val m| ≤ 1 / 4 := by rw [← sq, abs_of_nonneg (sq_nonneg _)]; exact q1
  obtain ⟨f1, e1⟩ := mulA fm fm (m2.trans (le_trans (by norm_num) (p2_le (by norm_num : 0 ≤ 900))))
  have e1 : |val (m * m) - val m ^ 2| ≤ 1 / 2 ^ 54 := by rw [sq]; norm_num [-abs_mul] at e1 m2 i10 ⊢; linarith only [e1, m2, i10]
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := cs_l1
  obtain ⟨f2, e2⟩ := po_ok fma a1 a2 si_fin (by decide) f1 (sq_nonneg _) q1 e1
  obtain ⟨f3, e3⟩ := po_ok fma b1 b2 co_fin (by decide) f1 (sq_nonneg _) q1 e1
  have ni := si_near m1
  have j := Real.mul_abs_le_abs_sin (x := Real.pi * val m) (by rw [abs_mul, abs_of_pos pp]; linarith only [mul_le_mul_of_nonneg_left m1 pp.le])
  rw [abs_mul, abs_of_pos pp, show 2 / Real.pi * (Real.pi * |val m|) = 2 * |val m| by field_simp] at j
  have s1 := Real.abs_sin_le_one (Real.pi * val m)
  have n := mul_le_mul_of_nonneg_left e2 (abs_nonneg (val m))
  rw [← abs_mul] at n
  have t := abs_add_le (val m * (val (poF fma 3 OscData.siW (m * m)) - pvF (fls OscData.siW) (val m ^ 2))) (val m * pvF (fls OscData.siW) (val m ^ 2) - Real.sin (Real.pi * val m))
  rw [show val m * (val (poF fma 3 OscData.siW (m * m)) - pvF (fls OscData.siW) (val m ^ 2)) + (val m * pvF (fls OscData.siW) (val m ^ 2) - Real.sin (Real.pi * val m)) =
    val m * val (poF fma 3 OscData.siW (m * m)) - Real.sin (Real.pi * val m) by ring] at t
  have g1 : |val m * val (poF fma 3 OscData.siW (m * m)) - Real.sin (Real.pi * val m)| ≤ 34 / 10 ^ 12 * |Real.sin (Real.pi * val m)| := by
    linarith only [t, n, ni, j, abs_nonneg (val m)]
  have g2 := abs_sub_abs_le_abs_sub (val m * val (poF fma 3 OscData.siW (m * m))) (Real.sin (Real.pi * val m))
  obtain ⟨f4, e4⟩ := mulA fm f2 (le_trans (by linarith only [g1, g2, s1]) (p2_le (by norm_num : 1 ≤ 900)))
  have i11 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 200) := by rw [div_mul_div_comm, one_mul, ← pow_add]; exact i2_le (by norm_num)
  refine ⟨⟨f3, ?_⟩, ⟨f4, ?_⟩, j⟩
  · have := abs_sub_le (val (poF fma 3 OscData.coW (m * m))) (pvF (fls OscData.coW) (val m ^ 2)) (Real.cos (Real.pi * val m))
    linarith only [this, e3, co_near m1]
  · have := abs_sub_le (val (m * poF fma 3 OscData.siW (m * m))) (val m * val (poF fma 3 OscData.siW (m * m))) (Real.sin (Real.pi * val m))
    linarith only [this, e4, g1, g2, i11, m0, j]

/-! ## The exponential -/

/-- `(1 + |Z|)·|e^Z - 1| ≥ |Z|·e^Z`. -/
private theorem z_exp {Z : ℝ} (hZ : |Z| ≤ 105) : |Z| * Real.exp Z ≤ 106 * |Real.exp Z - 1| := by
  have p := Real.exp_pos Z
  rcases le_total 0 Z with h | h
  · have a := Real.add_one_le_exp Z
    rw [abs_of_nonneg h] at hZ ⊢
    rw [abs_of_nonneg (by linarith only [a, h])]
    have := mul_le_mul_of_nonneg_right hZ (by linarith only [a, h] : 0 ≤ Real.exp Z - 1)
    linarith only [a, this]
  · have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-Z)) p.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at a
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith only [Real.exp_le_one_iff.2 h])]
    linarith only [a, Real.exp_le_one_iff.2 h]

/-- `e^(-2m·l) - 1` as computed. -/
private theorem ex_ok (fma : Bool) {m l : Binary64} (fm : Fin64 m) (fl : Fin64 l) (m1 : |val m| ≤ 1 / 2) {L : ℝ} (L0 : |L| ≤ 104)
    (hl : |val l - L| ≤ (23 / 20 + 1001 / 1000 * |L|) / 2 ^ 53) :
    ∃ κ : ℝ, Fin64 (e1F fma (-((m + m) * l))) ∧ 0 ≤ κ ∧ (κ = 0 ∨ |L| ≤ 1 / 16) ∧ κ ≤ 2 * |val m| * (13 / 10 / 2 ^ 53) ∧
      |val (e1F fma (-((m + m) * l))) - (Real.exp (-(2 * val m * L)) - 1)| ≤ 1 / 2 ^ 36 * |Real.exp (-(2 * val m * L)) - 1| + κ + 1 / 2 ^ 790 := by
  obtain ⟨f1, v1⟩ : Fin64 (m + m) ∧ val (m + m) = 2 * val m := by
    obtain ⟨f, v⟩ := add_ok fm fm (by rw [← two_mul, abs_mul, abs_two]; exact le_trans (by linarith only [m1]) (by norm_num : (1 : ℝ) ≤ 2 ^ 64))
    exact ⟨f, by rw [v, ← two_mul, roundAt_of_onGrid (onGrid_two_mul (onGrid_val fm))]⟩
  have l1 : |val l| ≤ 1002 / 1000 * |L| + 2 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (val l) L
    norm_num at hl ⊢; linarith only [this, hl, abs_nonneg L]
  have M0 : 0 ≤ 2 * |val m| := by positivity
  have M1 : 2 * |val m| ≤ 1 := by linarith only [m1]
  have p1 : |2 * val m * val l| ≤ 2 * |val m| * (1002 / 1000 * |L| + 2 / 2 ^ 53) := by
    rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left l1 M0
  have p2 : 2 * |val m| * (1002 / 1000 * |L| + 2 / 2 ^ 53) ≤ 105 := by
    refine (mul_le_mul_of_nonneg_right M1 (by positivity)).trans ?_
    norm_num; linarith only [L0]
  obtain ⟨f2, e2⟩ := mulA f1 fl (by rw [v1]; exact (p1.trans p2).trans (le_trans (by norm_num) (p2_le (by norm_num : 7 ≤ 900))))
  rw [v1] at e2
  have fz := neg_fin f2
  have dz : |val (-((m + m) * l)) - -(2 * val m * L)| ≤ 2 * |val m| * ((116 / 100 + 201 / 100 * |L|) / 2 ^ 53) + 1 / 2 ^ 1000 := by
    rw [val_neg f2, show -val ((m + m) * l) - -(2 * val m * L) = -(val ((m + m) * l) - 2 * val m * L) by ring, abs_neg]
    have t := abs_sub_le (val ((m + m) * l)) (2 * val m * val l) (2 * val m * L)
    have a : |2 * val m * val l - 2 * val m * L| ≤ 2 * |val m| * ((23 / 20 + 1001 / 1000 * |L|) / 2 ^ 53) := by
      rw [← mul_sub, abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hl M0
    have b := mul_le_mul_of_nonneg_left p1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have n1 := mul_nonneg M0 (abs_nonneg L)
    norm_num [-abs_mul] at a b e2 ⊢; linarith only [t, a, b, e2, n1, M0]
  have i10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  have Z1 : |-(2 * val m * L)| ≤ 104 := by
    rw [abs_neg, abs_mul, abs_mul, abs_two]; exact (mul_le_mul M1 L0 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have Za : |-(2 * val m * L)| = 2 * |val m| * |L| := by rw [abs_neg, abs_mul, abs_mul, abs_two]
  have dz1 : |val (-((m + m) * l)) - -(2 * val m * L)| ≤ 1 / 2 ^ 44 := by
    refine dz.trans ?_
    have := mul_le_mul_of_nonneg_right M1 (by positivity : 0 ≤ (116 / 100 + 201 / 100 * |L|) / 2 ^ 53)
    norm_num at this i10 ⊢; linarith only [this, i10, L0]
  obtain ⟨g, eg⟩ := e1_ok fma fz (by
    have := abs_sub_abs_le_abs_sub (val (-((m + m) * l))) (-(2 * val m * L))
    linarith only [this, dz1, Z1, (by norm_num : (1 : ℝ) / 2 ^ 44 ≤ 1)])
  generalize val (-((m + m) * l)) = z at *
  generalize e1F fma (-((m + m) * l)) = e at *
  have zx := z_exp (Z1.trans (by norm_num))
  rw [Za] at zx
  have EE : |Real.exp z - Real.exp (-(2 * val m * L))| ≤ 101 / 100 * |z - -(2 * val m * L)| * Real.exp (-(2 * val m * L)) := by
    have p := Real.exp_pos (-(2 * val m * L))
    rw [show Real.exp z - Real.exp (-(2 * val m * L)) = (Real.exp (z - -(2 * val m * L)) - 1) * Real.exp (-(2 * val m * L)) by
      rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul], abs_mul, abs_of_pos p]
    refine mul_le_mul_of_nonneg_right ?_ p.le
    have h := Real.abs_exp_sub_one_sub_id_le (dz1.trans (by norm_num))
    have q := mul_le_mul_of_nonneg_right dz1 (abs_nonneg (z - -(2 * val m * L)))
    rw [← sq, sq_abs] at q
    have := abs_sub_abs_le_abs_sub (Real.exp (z - -(2 * val m * L)) - 1) (z - -(2 * val m * L))
    have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 44 ≤ 1 / 100) (abs_nonneg (z - -(2 * val m * L)))
    linarith only [h, q, this, n]
  have E9 : Real.exp (-(2 * val m * L)) ≤ 2 ^ 160 := by
    have l := Real.log_two_gt_d9
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 160), Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [l, (abs_le.1 Z1).2]
  have p := Real.exp_pos (-(2 * val m * L))
  have EL : |L| ≤ 1 / 16 → Real.exp (-(2 * val m * L)) ≤ 11 / 10 := fun h => by
    have : -(2 * val m * L) ≤ 1 / 16 := (le_abs_self _).trans (by rw [Za]; linarith only [mul_le_mul M1 h (abs_nonneg _) zero_le_one])
    refine (Real.exp_le_exp.2 this).trans ?_
    have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / 16) (by rw [abs_of_pos (by norm_num)]; norm_num))).2
    norm_num at h ⊢; linarith only [h]
  generalize Real.exp (-(2 * val m * L)) = X at *
  have j1 : 1 / 2 ^ 1000 * X ≤ 1 / 2 ^ 800 := by
    refine (mul_le_mul_of_nonneg_left E9 (by positivity)).trans ?_
    rw [show (2 : ℝ) ^ 1000 = 2 ^ 840 * 2 ^ 160 by rw [← pow_add], one_div_mul_eq_div, div_mul_cancel_right₀ (by positivity), ← one_div]; exact i2_le (by norm_num)
  have j2 : (1 : ℝ) / 2 ^ 790 = 1024 * (1 / 2 ^ 800) := by rw [show (2 : ℝ) ^ 800 = 2 ^ 790 * 1024 by rw [pow_add _ 790 10]; norm_num]; field_simp
  have dzX := mul_le_mul_of_nonneg_right dz p.le
  have t1 := abs_sub_le (val e) (Real.exp z - 1) (X - 1)
  rw [show Real.exp z - 1 - (X - 1) = Real.exp z - X by ring] at t1
  have t2 := abs_sub_le (Real.exp z - 1) (X - 1) 0
  rw [sub_zero, sub_zero, show Real.exp z - 1 - (X - 1) = Real.exp z - X by ring] at t2
  have e80 : 0 ≤ (1 : ℝ) / 2 ^ 800 := by positivity
  have x0 := abs_nonneg (X - 1)
  rw [j2]
  generalize (1 : ℝ) / 2 ^ 800 = e8 at *
  generalize (1 : ℝ) / 2 ^ 1000 = e10 at *
  have mx : 0 ≤ 2 * |val m| * X := by positivity
  rcases le_total |L| (1 / 16) with h | h
  · refine ⟨2 * |val m| * (13 / 10 / 2 ^ 53), g, by positivity, .inr h, le_rfl, ?_⟩
    have := mul_le_mul_of_nonneg_left (EL h) M0
    norm_num at eg dzX EE ⊢
    linarith only [t1, t2, eg, dzX, EE, zx, this, j1, e80, x0, M0, mx]
  · refine ⟨0, g, le_rfl, .inl rfl, by positivity, ?_⟩
    have := mul_le_mul_of_nonneg_left h mx
    norm_num at eg dzX EE ⊢
    linarith only [t1, t2, eg, dzX, EE, zx, this, j1, e80, x0, M0, mx]

/-! ## The quotient -/

private theorem ct_raw (fma : Bool) {m l : Binary64} (fm : Fin64 m) (fl : Fin64 l) (m1 : |val m| ≤ 1 / 2) (m0 : 1 / 2 ^ 200 ≤ |val m|) {L : ℝ} (L0 : |L| ≤ 104)
    (hl : |val l - L| ≤ (23 / 20 + 1001 / 1000 * |L|) / 2 ^ 53) :
    ∃ κ : ℝ, Fin64 (ctF fma m l) ∧ 0 ≤ κ ∧ (κ = 0 ∨ |L| ≤ 1 / 16) ∧ κ ≤ 131 / 100 / 2 ^ 53 ∧
      |val (ctF fma m l) - Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * L)) - 1) / Real.sin (Real.pi * val m)| ≤
        1475 / 10 ^ 13 * (|Real.exp (-(2 * val m * L)) - 1| / |val m|) + κ + 1 / 2 ^ 500 ∧
      (1 / 16 < |L| → |val (ctF fma m l) - Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * L)) - 1) / Real.sin (Real.pi * val m)| ≤
        295 / 10 ^ 12 * (|Real.exp (-(2 * val m * L)) - 1| / |Real.sin (Real.pi * val m)|) + 1 / 2 ^ 500) := by
  obtain ⟨⟨fc, ec⟩, ⟨fs, es⟩, hs⟩ := cs_ok fma fm m1 m0
  obtain ⟨κ, fe, k0, k1, k2, ee⟩ := ex_ok fma fm fl m1 L0 hl
  have c1 := Real.abs_cos_le_one (Real.pi * val m)
  have s1 := Real.abs_sin_le_one (Real.pi * val m)
  have Z1 : -(2 * val m * L) ≤ 104 := (le_abs_self _).trans (by
    rw [abs_neg, abs_mul, abs_mul, abs_two]; exact (mul_le_mul (by linarith only [m1] : 2 * |val m| ≤ 1) L0 (abs_nonneg _) zero_le_one).trans (by norm_num))
  have D9 : |Real.exp (-(2 * val m * L)) - 1| ≤ 2 ^ 160 := by
    have l := Real.log_two_gt_d9
    have : Real.exp (-(2 * val m * L)) ≤ 2 ^ 160 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 160), Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [l, Z1]
    have p := Real.exp_pos (-(2 * val m * L))
    have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 160)
    rw [abs_le]; constructor <;> linarith only [this, ‹Real.exp (-(2 * val m * L)) ≤ 2 ^ 160›, p]
  unfold ctF
  generalize Real.exp (-(2 * val m * L)) - 1 = Z at *
  generalize Real.cos (Real.pi * val m) = c at *
  generalize Real.sin (Real.pi * val m) = s at *
  generalize poF fma 3 OscData.coW (m * m) = C at *
  generalize m * poF fma 3 OscData.siW (m * m) = S at *
  generalize e1F fma (-((m + m) * l)) = E at *
  have mp : 0 < |val m| := lt_of_lt_of_le (by positivity) m0
  have sp : 0 < |s| := lt_of_lt_of_le (by linarith only [mp]) hs
  have D0 := abs_nonneg Z
  have i79 : (1 : ℝ) / 2 ^ 790 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  have i10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 790 := i2_le (by norm_num)
  have e79 : 0 ≤ (1 : ℝ) / 2 ^ 790 := by positivity
  have C1 : |val C| ≤ 1001 / 1000 := by linarith only [abs_sub_abs_le_abs_sub (val C) c, ec, c1]
  have k3 : κ ≤ 1 / 1000 := k2.trans (by
    have := mul_le_mul_of_nonneg_right (by linarith only [m1] : 2 * |val m| ≤ 1) (by positivity : (0 : ℝ) ≤ 13 / 10 / 2 ^ 53)
    exact this.trans (by norm_num))
  have E1 : |val E| ≤ 1001 / 1000 * |Z| + κ + 1 / 2 ^ 790 := by
    have := abs_sub_abs_le_abs_sub (val E) Z
    generalize (1 : ℝ) / 2 ^ 790 = w at *
    norm_num at ee ⊢; linarith only [this, ee, D0]
  have CE : |val C * val E| ≤ 1001 / 1000 * (1001 / 1000 * |Z| + κ + 1 / 2 ^ 790) := by
    rw [abs_mul]; exact mul_le_mul C1 E1 (abs_nonneg _) (by norm_num)
  have P9 : (2 : ℝ) ^ 162 = 4 * 2 ^ 160 := by rw [pow_add _ 160 2]; ring
  have P0 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 160)
  have i60 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
  have CE' : |val C * val E| ≤ 2 ^ 162 := by linarith only [CE, D9, k3, i79, i60, P9, P0]
  obtain ⟨fN, eN⟩ := mulA fc fe (CE'.trans (p2_le (by norm_num)))
  generalize C * E = N at *
  -- the numerator
  have nu : |val N - c * Z| ≤ 2578 / 10 ^ 13 * |Z| + 1002 / 1000 * κ + 4 * (1 / 2 ^ 790) := by
    have a : |val C * (val E - Z)| ≤ 1001 / 1000 * (1 / 2 ^ 36 * |Z| + κ + 1 / 2 ^ 790) := by
      rw [abs_mul]; exact mul_le_mul C1 ee (abs_nonneg _) (by norm_num)
    have b : |(val C - c) * Z| ≤ 243 / 10 ^ 12 * |Z| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ec D0
    have t := abs_add_three (val N - val C * val E) (val C * (val E - Z)) ((val C - c) * Z)
    rw [show val N - val C * val E + val C * (val E - Z) + (val C - c) * Z = val N - c * Z by ring] at t
    generalize (1 : ℝ) / 2 ^ 790 = w at *
    generalize (1 : ℝ) / 2 ^ 1000 = w' at *
    norm_num [-abs_mul] at a b eN CE ⊢
    linarith only [t, a, b, eN, CE, i10, D0, k0, e79]
  -- the denominator
  have S0 : (1 - 35 / 10 ^ 12) * |s| ≤ |val S| := by
    have := abs_sub_abs_le_abs_sub s (val S)
    rw [abs_sub_comm] at this; linarith only [this, es]
  have Sp : 0 < |val S| := lt_of_lt_of_le (by positivity) S0
  have S0' : val S ≠ 0 := abs_pos.1 Sp
  have s0' : s ≠ 0 := abs_pos.1 sp
  have qu : |val N / val S - c * Z / s| ≤ (29285 / 10 ^ 14 * |Z| + 1003 / 1000 * κ + 5 * (1 / 2 ^ 790)) / |s| := by
    have e : val N / val S - c * Z / s = ((val N - c * Z) + c * Z * ((s - val S) / s)) / val S := by field_simp; ring
    have r : |(s - val S) / s| ≤ 35 / 10 ^ 12 := by rw [abs_div, div_le_iff₀ sp, abs_sub_comm]; exact es
    have cz : |c * Z * ((s - val S) / s)| ≤ |Z| * (35 / 10 ^ 12) := by
      rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_of_le_one_left D0 c1) r (abs_nonneg _) D0
    rw [e, abs_div, div_le_div_iff₀ Sp sp]
    have a := (abs_add_le (val N - c * Z) (c * Z * ((s - val S) / s))).trans (add_le_add nu cz)
    refine (mul_le_mul_of_nonneg_right a sp.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left S0 (by positivity))
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ sp.le
    generalize (1 : ℝ) / 2 ^ 790 = w at *
    linarith only [D0, k0, e79]
  have cz : |c * Z / s| ≤ |Z| / |s| := by rw [abs_div, abs_mul]; exact div_le_div_of_nonneg_right (mul_le_of_le_one_left D0 c1) sp.le
  have q1 : |val N / val S| ≤ (1001 / 1000 * |Z| + 1003 / 1000 * κ + 5 * (1 / 2 ^ 790)) / |s| := by
    have := abs_sub_abs_le_abs_sub (val N / val S) (c * Z / s)
    refine (by linarith only [this, qu, cz] : |val N / val S| ≤ (29285 / 10 ^ 14 * |Z| + 1003 / 1000 * κ + 5 * (1 / 2 ^ 790)) / |s| + |Z| / |s|).trans ?_
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ sp.le
    generalize (1 : ℝ) / 2 ^ 790 = w at *
    linarith only [D0]
  have is : 1 / |s| ≤ 1 / (2 * |val m|) := one_div_le_one_div_of_le (by linarith only [mp]) hs
  have im : 1 / (2 * |val m|) ≤ 2 ^ 199 := by
    rw [div_le_iff₀ (by linarith only [mp])]
    have := mul_le_mul_of_nonneg_left m0 (by positivity : (0 : ℝ) ≤ 2 ^ 200)
    rw [mul_one_div_cancel (by positivity)] at this
    rw [show (2 : ℝ) ^ 200 = 2 ^ 199 * 2 by rw [pow_succ]] at this; linarith only [this]
  have q2 : |val N / val S| ≤ 2 ^ 900 := by
    refine q1.trans ?_
    rw [div_eq_mul_one_div]
    refine (mul_le_mul (by linarith only [D9, k3, i79, i60, P0] : _ ≤ 2 * (2 : ℝ) ^ 160) (is.trans im) (by positivity) (by positivity)).trans ?_
    rw [← pow_succ', ← pow_add]; exact p2_le (by norm_num)
  obtain ⟨fQ, eQ⟩ := divA fN fs S0' q2
  generalize val (N / S) = R at *
  have t := abs_sub_le R (val N / val S) (c * Z / s)
  have f : |R - c * Z / s| ≤ (295 / 10 ^ 12 * |Z| + 1004 / 1000 * κ + 6 * (1 / 2 ^ 790)) / |s| + 1 / 2 ^ 1000 := by
    have u := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    rw [← mul_div_assoc] at u
    refine (by linarith only [t, u, eQ, qu] : |R - c * Z / s| ≤ (1 / 2 ^ 53 * (1001 / 1000 * |Z| + 1003 / 1000 * κ + 5 * (1 / 2 ^ 790))) / |s| +
      (29285 / 10 ^ 14 * |Z| + 1003 / 1000 * κ + 5 * (1 / 2 ^ 790)) / |s| + 1 / 2 ^ 1000).trans ?_
    rw [← add_div]; refine add_le_add_left (div_le_div_of_nonneg_right ?_ sp.le) _
    generalize (1 : ℝ) / 2 ^ 790 = w at *
    norm_num; linarith only [D0, k0, e79]
  have h := mul_le_mul_of_nonneg_left im (by positivity : (0 : ℝ) ≤ 6 * (1 / 2 ^ 790))
  have j : 6 * (1 / 2 ^ 790) * (2 : ℝ) ^ 199 ≤ 1 / 2 ^ 501 := by
    rw [show (2 : ℝ) ^ 790 = 2 ^ 199 * (2 ^ 90 * 2 ^ 501) by rw [← pow_add, ← pow_add]]
    have : (6 : ℝ) / 2 ^ 90 ≤ 1 := by norm_num
    rw [show 6 * (1 / (2 ^ 199 * (2 ^ 90 * 2 ^ 501))) * (2 : ℝ) ^ 199 = 6 / 2 ^ 90 * (1 / 2 ^ 501) by field_simp]
    exact mul_le_of_le_one_left (by positivity) this
  have j2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 501 := i2_le (by norm_num)
  have j3 : (1 : ℝ) / 2 ^ 500 = 1 / 2 ^ 501 + 1 / 2 ^ 501 := by rw [show (2 : ℝ) ^ 501 = 2 ^ 500 * 2 by rw [pow_succ]]; field_simp; norm_num
  refine ⟨1004 / 1000 * κ / (2 * |val m|), fQ, by positivity, ?_, ?_, ?_, ?_⟩
  · rcases k1 with h | h
    · left; rw [h]; simp
    · exact .inr h
  · rw [div_le_iff₀ (by linarith only [mp])]
    norm_num at k2 ⊢; linarith only [k2, mp]
  · refine f.trans ?_
    have g := mul_le_mul_of_nonneg_left is (by positivity : 0 ≤ 295 / 10 ^ 12 * |Z| + 1004 / 1000 * κ + 6 * (1 / 2 ^ 790))
    rw [← div_eq_mul_one_div] at g
    have e : (295 / 10 ^ 12 * |Z| + 1004 / 1000 * κ + 6 * (1 / 2 ^ 790)) * (1 / (2 * |val m|)) =
        1475 / 10 ^ 13 * (|Z| / |val m|) + 1004 / 1000 * κ / (2 * |val m|) + 6 * (1 / 2 ^ 790) * (1 / (2 * |val m|)) := by field_simp; ring
    rw [e] at g
    linarith only [g, h, j, j2, j3]
  · intro hL
    have κ0 : κ = 0 := k1.resolve_right (not_le.2 hL)
    have f := f.trans (le_of_eq (by rw [κ0]; ring) : _ ≤ 295 / 10 ^ 12 * (|Z| / |s|) + 6 * (1 / 2 ^ 790) / |s| + 1 / 2 ^ 1000)
    have g := mul_le_mul_of_nonneg_left (is.trans im) (by positivity : 0 ≤ 6 * (1 / (2 : ℝ) ^ 790))
    rw [← div_eq_mul_one_div] at g
    linarith only [f, g, j, j2, j3]

/-- At `μ = 0`. -/
private theorem ct_zero {L : ℝ} (hL : |L| ≤ 104) {m : ℝ} (hm : m = 1 / 2 ^ 200) :
    |Real.cos (Real.pi * m) * (Real.exp (-(2 * m * L)) - 1) / Real.sin (Real.pi * m) + 1 / Real.pi * (2 * L)| ≤ 1 / 2 ^ 150 ∧
      |Real.exp (-(2 * m * L)) - 1| / |m| ≤ |2 * L| + 1 / 2 ^ 150 := by
  have m0 : 0 < m := by rw [hm]; positivity
  have m1 : m ≤ 1 / 2 ^ 30 * (1 / 2 ^ 160) := by rw [hm, div_mul_div_comm, one_mul, ← pow_add]; exact i2_le (by norm_num)
  have m2 : m ≤ 1 / 2 ^ 30 := by rw [hm]; exact i2_le (by norm_num)
  have pp := Real.pi_pos
  have p4 := Real.pi_lt_four
  have p3 := Real.pi_gt_three
  set z := -(2 * m * L) with hz
  have z1 : |z| ≤ 208 * m := by rw [hz, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * m)]; linarith only [mul_le_mul_of_nonneg_left hL m0.le]
  have e1 := Real.abs_exp_sub_one_sub_id_le (z1.trans (by norm_num at m2; linarith only [m2]))
  have z2 : z ^ 2 ≤ 43264 * m * m := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) z1 2).trans (le_of_eq (by ring))
  have E : ∃ ε : ℝ, Real.exp z - 1 = m * (-(2 * L) + ε) ∧ |ε| ≤ 43264 * m := by
    refine ⟨(Real.exp z - 1 - z) / m, by field_simp; rw [hz]; ring, ?_⟩
    rw [abs_div, abs_of_pos m0, div_le_iff₀ m0]; exact e1.trans z2
  obtain ⟨ε, hε, bε⟩ := E
  -- the quotient `πm·cos/sin`
  have pm : 0 < Real.pi * m := by positivity
  have pm1 : Real.pi * m ≤ 4 * m := mul_le_mul_of_nonneg_right p4.le m0.le
  have pm2 : Real.pi * m ≤ 1 / 1000 := pm1.trans (by norm_num at m2; linarith only [m2])
  have s1 : Real.pi * m - (Real.pi * m) ^ 3 / 4 < Real.sin (Real.pi * m) := by
    linarith only [Real.sin_gt_sub_cube pm, (by positivity : 0 < (Real.pi * m) ^ 3)]
  have s2 := Real.sin_lt pm
  have c1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * m)
  have c2 := Real.cos_le_one (Real.pi * m)
  have sq1 : (Real.pi * m) ^ 2 ≤ 16 * m := by
    rw [sq]; have := mul_le_mul pm1 (pm2.trans (by norm_num : (1 : ℝ) / 1000 ≤ 1)) pm.le (by positivity); linarith only [this, m0]
  have sc : (Real.pi * m) ^ 3 / 4 ≤ (Real.pi * m) * (4 * m) := by rw [pow_succ]; linarith only [mul_le_mul_of_nonneg_right sq1 pm.le]
  have sp : 0 < Real.sin (Real.pi * m) := by
    have := mul_le_mul_of_nonneg_left (by norm_num at m2; linarith only [m2] : 4 * m ≤ 1 / 2) pm.le; linarith only [s1, sc, this, pm]
  have hr : ∃ δ : ℝ, Real.cos (Real.pi * m) * m / Real.sin (Real.pi * m) = 1 / Real.pi * (1 + δ) ∧ |δ| ≤ 20 * m := by
    refine ⟨Real.cos (Real.pi * m) * (Real.pi * m) / Real.sin (Real.pi * m) - 1, by field_simp; ring, ?_⟩
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ sp]
      have a := mul_le_mul_of_nonneg_right c1 pm.le
      have b := mul_le_mul_of_nonneg_right (by linarith only [sq1] : 1 - 8 * m ≤ 1 - (Real.pi * m) ^ 2 / 2) pm.le
      have c := mul_le_mul_of_nonneg_left s2.le (by norm_num at m2; linarith only [m2] : 0 ≤ -(20 * m) + 1)
      have d : (-(20 * m) + 1) * (Real.pi * m) ≤ (1 - 8 * m) * (Real.pi * m) := mul_le_mul_of_nonneg_right (by linarith only [m0]) pm.le
      linarith only [a, b, c, d]
    · rw [sub_le_iff_le_add, div_le_iff₀ sp]
      have a := mul_le_mul_of_nonneg_right c2 pm.le
      have b := mul_le_mul_of_nonneg_left (by linarith only [s1, sc] : Real.pi * m * (1 - 4 * m) ≤ Real.sin (Real.pi * m)) (by positivity : 0 ≤ 20 * m + 1)
      have c := mul_le_mul_of_nonneg_left (show 1 ≤ (20 * m + 1) * (1 - 4 * m) by
        have := mul_le_mul_of_nonneg_left (by norm_num at m2; linarith only [m2] : 80 * m ≤ 16) m0.le
        linarith only [this]) pm.le
      linarith only [a, b, c]
  obtain ⟨δ, hδ, bδ⟩ := hr
  have ip : 1 / Real.pi ≤ 1 := by rw [div_le_one pp]; linarith only [p3]
  have m3 : 10 ^ 6 * m ≤ 1 / 2 ^ 150 := by
    refine (mul_le_mul_of_nonneg_left m1 (by norm_num)).trans ?_
    rw [← mul_assoc]; exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (i2_le (by norm_num))
  have L2 : |-(2 * L)| ≤ 208 := by rw [abs_neg, abs_mul, abs_two]; linarith only [hL]
  constructor
  · rw [hε, show Real.cos (Real.pi * m) * (m * (-(2 * L) + ε)) / Real.sin (Real.pi * m) + 1 / Real.pi * (2 * L) =
      Real.cos (Real.pi * m) * m / Real.sin (Real.pi * m) * (-(2 * L) + ε) + 1 / Real.pi * (2 * L) by ring, hδ,
      show 1 / Real.pi * (1 + δ) * (-(2 * L) + ε) + 1 / Real.pi * (2 * L) = 1 / Real.pi * (ε + δ * -(2 * L) + δ * ε) by ring, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ip).trans ?_
    have t := abs_add_three ε (δ * -(2 * L)) (δ * ε)
    rw [abs_mul, abs_mul δ] at t
    have a := mul_le_mul bδ L2 (abs_nonneg _) (by positivity)
    have b := mul_le_mul (bδ.trans (by norm_num at m2; linarith only [m2] : 20 * m ≤ 1)) bε (abs_nonneg _) zero_le_one
    linarith only [t, a, b, bε, m3, m0]
  · rw [hε, abs_mul, mul_div_cancel_left₀ _ (abs_pos.2 m0.ne').ne']
    have := abs_add_le (-(2 * L)) ε
    rw [abs_neg] at this
    linarith only [this, bε, m3, m0]

/-- **`ctF`.** -/
theorem ct_ok (fma : Bool) {m l : Binary64} (fm : Fin64 m) (fl : Fin64 l) (m1 : |val m| ≤ 1 / 2) (m0 : 1 / 2 ^ 200 ≤ |val m|) {t μ : ℝ} (t0 : 0 < t)
    (hμ : val m = μ ∨ μ = 0 ∧ val m = 1 / 2 ^ 200) (L0 : |Real.log t| ≤ 104) (hl : |val l - Real.log t| ≤ (23 / 20 + 1001 / 1000 * |Real.log t|) / 2 ^ 53) :
    ∃ κ : ℝ, Fin64 (ctF fma m l) ∧ 0 ≤ κ ∧ (κ = 0 ∨ |Real.log t| ≤ 1 / 16) ∧ κ ≤ 131 / 100 / 2 ^ 53 ∧
      |val (ctF fma m l) + cC μ * lam μ t| ≤ 1475 / 10 ^ 13 * |lam μ t| + κ + 1 / 2 ^ 149 := by
  obtain ⟨κ, f, k0, k1, k2, e, -⟩ := ct_raw fma fm fl m1 m0 L0 hl
  refine ⟨κ, f, k0, k1, k2, ?_⟩
  have i5 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 150 := i2_le (by norm_num)
  have i4 : (1 : ℝ) / 2 ^ 149 = 1 / 2 ^ 150 + 1 / 2 ^ 150 := by rw [show (2 : ℝ) ^ 150 = 2 ^ 149 * 2 by rw [pow_succ]]; field_simp; norm_num
  have i6 : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
  rcases hμ with h | ⟨h, h'⟩
  · have z : μ ≠ 0 := by rw [← h]; exact abs_pos.1 (lt_of_lt_of_le (by positivity) m0)
    have z' : -μ ≠ 0 := neg_ne_zero.2 z
    have hl : lam μ t = -((Real.exp (-(2 * val m * Real.log t)) - 1) / μ) := by
      rw [lam, phi, ite_eq_right z', Real.rpow_def_of_pos t0, h, show Real.log t * (2 * -μ) = -(2 * μ * Real.log t) by ring]; field_simp; ring
    have hc : cC μ * lam μ t = -(Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * Real.log t)) - 1) / Real.sin (Real.pi * val m)) := by
      rw [hl, cC, ite_eq_right z, h]; field_simp
    rw [hc, ← sub_eq_add_neg, hl, abs_neg, abs_div, ← h]
    linarith only [e, i5, i4, i6]
  · obtain ⟨a, b⟩ := ct_zero L0 h'
    have hl : lam μ t = 2 * Real.log t := by rw [lam, phi, h, neg_zero, ite_eq_left rfl]; ring
    have hc : cC μ = 1 / Real.pi := by rw [cC, ite_eq_left h]
    rw [hl, hc]
    have t := abs_add_le (val (ctF fma m l) - Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * Real.log t)) - 1) / Real.sin (Real.pi * val m))
      (Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * Real.log t)) - 1) / Real.sin (Real.pi * val m) + 1 / Real.pi * (2 * Real.log t))
    rw [show ∀ p q r : ℝ, p - q + (q + r) = p + r by intros; ring] at t
    have i7 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 * (1 / 2 ^ 150) := by rw [div_mul_div_comm, one_mul, ← pow_succ']; exact i2_le (by norm_num)
    linarith only [t, e, a, b, i7, i4, i6]

/-- **`ctF`** for `0 ≤ a ≤ 1/2`, `t < 1/2`, relative to the greater of 1 and the number itself with `t^(2a)`. -/
theorem ct_low (fma : Bool) {m l : Binary64} (fm : Fin64 m) (fl : Fin64 l) (m1 : |val m| ≤ 1 / 2) (m0 : 1 / 2 ^ 200 ≤ |val m|) {t a : ℝ} (t0 : 0 < t)
    (a0 : 0 ≤ a) (t1 : Real.log t ≤ -1 / 2)
    (hμ : val m = a ∨ a = 0 ∧ val m = 1 / 2 ^ 200) (L0 : |Real.log t| ≤ 104) (hl : |val l - Real.log t| ≤ (23 / 20 + 1001 / 1000 * |Real.log t|) / 2 ^ 53)
    {M : ℝ} (M1 : 1 ≤ M) (hM : |(t ^ a) ^ 2 * (cC a * lam a t)| ≤ M) :
    |(t ^ a) ^ 2 * val (ctF fma m l) + (t ^ a) ^ 2 * (cC a * lam a t)| ≤ 418 / 10 ^ 12 * M := by
  obtain ⟨-, -, -, -, -, -, e⟩ := ct_raw fma fm fl m1 m0 L0 hl
  have e := e (by rw [abs_of_nonpos (by linarith only [t1])]; linarith only [t1])
  have T0 := Real.rpow_pos_of_pos t0 a
  have T1 : (t ^ a) ^ 2 ≤ 1 := pow_le_one₀ T0.le (by
    rw [Real.rpow_def_of_pos t0, Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [t1]) a0)
  have T2 : 0 < (t ^ a) ^ 2 := by positivity
  have i5 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  have i4 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  have mp : 0 < val m := by
    rcases hμ with h | ⟨-, h⟩
    · rw [h] at m0 ⊢; exact a0.lt_of_ne fun h => by rw [← h, abs_zero] at m0; exact absurd m0 (not_le.2 (by positivity))
    · rw [h]; positivity
  rw [abs_of_pos mp] at m1
  have pp := Real.pi_pos
  have pm : 0 < Real.pi * val m := by positivity
  have pm2 : Real.pi * val m ≤ Real.pi / 2 := by linarith only [mul_le_mul_of_nonneg_left m1 pp.le]
  have s0 : 0 < Real.sin (Real.pi * val m) := Real.sin_pos_of_pos_of_lt_pi pm (by linarith only [pm2, pp])
  have q2 : 1 / √2 ≤ 1 := by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 (by norm_num)
  have r2 : (0 : ℝ) < √2 := by positivity
  have r3 : √2 / 2 * √2 = 1 := by rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  have r4 : √2 ≤ 14143 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  -- the exact number
  have ex : |Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * Real.log t)) - 1) / Real.sin (Real.pi * val m) + cC a * lam a t| ≤ 1 / 2 ^ 150 := by
    rcases hμ with h | ⟨h, h'⟩
    · have z : a ≠ 0 := by rw [← h]; exact mp.ne'
      have hl : lam a t = -((Real.exp (-(2 * val m * Real.log t)) - 1) / a) := by
        rw [lam, phi, ite_eq_right (neg_ne_zero.2 z), Real.rpow_def_of_pos t0, h, show Real.log t * (2 * -a) = -(2 * a * Real.log t) by ring]; field_simp; ring
      have hc : cC a * lam a t = -(Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * Real.log t)) - 1) / Real.sin (Real.pi * val m)) := by
        rw [hl, cC, ite_eq_right z, h]; field_simp
      rw [hc, add_neg_cancel, abs_zero]; positivity
    · obtain ⟨b, -⟩ := ct_zero L0 h'
      rw [show lam a t = 2 * Real.log t by rw [lam, phi, h, neg_zero, ite_eq_left rfl]; ring, show cC a = 1 / Real.pi by rw [cC, ite_eq_left h]]; exact b
  -- `|Z|/|s|` with the power
  have key : (t ^ a) ^ 2 * (|Real.exp (-(2 * val m * Real.log t)) - 1| / |Real.sin (Real.pi * val m)|) ≤ 14143 / 10000 * M + 2 * (1 / 2 ^ 150) := by
    rw [abs_of_pos s0]
    rcases le_total (val m) (1 / 4) with h | h
    · have c4 : √2 / 2 ≤ Real.cos (Real.pi * val m) := by
        rw [← Real.cos_pi_div_four]; exact Real.cos_le_cos_of_nonneg_of_le_pi pm.le (by linarith only [pp]) (by linarith only [mul_le_mul_of_nonneg_left h pp.le])
      set Z := |Real.exp (-(2 * val m * Real.log t)) - 1| with hZ
      have Z0 : 0 ≤ Z := abs_nonneg _
      have u : √2 / 2 * (Z / Real.sin (Real.pi * val m)) ≤ |cC a * lam a t| + 1 / 2 ^ 150 := by
        have v := abs_sub_abs_le_abs_sub (Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * Real.log t)) - 1) / Real.sin (Real.pi * val m)) (-(cC a * lam a t))
        rw [sub_neg_eq_add, abs_neg, abs_div, abs_mul, abs_of_pos s0, abs_of_pos (lt_of_lt_of_le (by positivity) c4), ← hZ] at v
        have := mul_le_mul_of_nonneg_right c4 (div_nonneg Z0 s0.le)
        rw [mul_div_assoc] at v; linarith only [v, ex, this]
      have w : Z / Real.sin (Real.pi * val m) ≤ √2 * (|cC a * lam a t| + 1 / 2 ^ 150) := by
        have := mul_le_mul_of_nonneg_left u r2.le
        rw [← mul_assoc, mul_comm √2 (√2 / 2), r3, one_mul] at this; exact this
      refine (mul_le_mul_of_nonneg_left w T2.le).trans ?_
      rw [abs_mul, abs_of_pos T2] at hM
      have n1 := mul_le_mul_of_nonneg_left hM r2.le
      have n2 := mul_le_mul_of_nonneg_right r4 (by linarith only [M1] : 0 ≤ M)
      have n3 := mul_le_mul (mul_le_mul_of_nonneg_right T1 r2.le) (le_refl ((1 : ℝ) / 2 ^ 150)) (by positivity) (by positivity)
      have n4 := mul_le_mul_of_nonneg_right r4 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 150)
      have n5 : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
      generalize (1 : ℝ) / 2 ^ 150 = w at *
      linarith only [n1, n2, n3, n4, n5]
    · have s4 : √2 / 2 ≤ Real.sin (Real.pi * val m) := by
        rw [← Real.sin_pi_div_four]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pp]) pm2 (by linarith only [mul_le_mul_of_nonneg_left h pp.le])
      have ma : val m = a := hμ.resolve_right fun h' => by rw [h'.2] at h; norm_num at h
      have Zt : (t ^ a) ^ 2 * |Real.exp (-(2 * val m * Real.log t)) - 1| ≤ 1 := by
        have p : (t ^ a) ^ 2 * Real.exp (-(2 * val m * Real.log t)) = 1 := by
          rw [ma, Real.rpow_def_of_pos t0, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; rw [Real.exp_eq_one_iff]; ring
        rw [abs_of_nonneg (by
          rw [sub_nonneg]; refine Real.one_le_exp ?_
          linarith only [mul_nonneg mp.le (by linarith only [t1] : 0 ≤ -Real.log t)]), mul_sub, p]
        linarith only [T2]
      rw [← mul_div_assoc, div_le_iff₀ s0]
      have n1 := mul_le_mul_of_nonneg_left s4 (by positivity : 0 ≤ √2)
      rw [mul_comm √2, r3] at n1
      have n2 := mul_le_mul_of_nonneg_right r4 s0.le
      have n3 := mul_le_mul_of_nonneg_right M1 s0.le
      have n5 : 0 ≤ (1 : ℝ) / 2 ^ 150 * Real.sin (Real.pi * val m) := by positivity
      linarith only [Zt, n1, n2, n3, n5]
  rw [← mul_add, abs_mul, abs_of_pos T2]
  have t' := abs_add_le (val (ctF fma m l) - Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * Real.log t)) - 1) / Real.sin (Real.pi * val m))
    (Real.cos (Real.pi * val m) * (Real.exp (-(2 * val m * Real.log t)) - 1) / Real.sin (Real.pi * val m) + cC a * lam a t)
  rw [show ∀ p q r : ℝ, p - q + (q + r) = p + r by intros; ring] at t'
  have u := mul_le_mul_of_nonneg_left (t'.trans (add_le_add e ex)) T2.le
  have v := mul_le_mul_of_nonneg_right T1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 500 + 1 / 2 ^ 150)
  refine u.trans ?_
  have i6 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 10 ^ 14 := by norm_num
  generalize (1 : ℝ) / 2 ^ 500 = A at *
  generalize (1 : ℝ) / 2 ^ 150 = B at *
  linarith only [i5, i4, i6, key, v, M1]

end Mathri.Special.BesselJV.F32
