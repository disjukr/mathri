/-
`e^v = s·e^r`: the parts `exS`, `exR` and `exQ` (`exS_ok`, `exQ_ok`), and `exV` (`exV_ok`), for `|v| ≤ 600`.
-/
module

public import Mathri.Special.BesselV.F32.Elem
import Mathri.Special.BesselV.F32.Rnd
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.Tgamma.F64.Red
import Mathri.Tgamma.F64.MidRed
import Mathri.Log2.Table
import Mathri.Real.Log2
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselN.F32
open Mathri.Tgamma (wMagic)

set_option exponentiation.threshold 2000
set_option maxRecDepth 4000

/-! ## The powers -/

private def etOK (j : ℕ) : Bool :=
  let w := (Data.ET.getD j 0).toNat
  let t := Mathri.Log2.wordAbsQ w
  decide (1023 * 2 ^ 52 ≤ w) && decide (w < 1024 * 2 ^ 52) && decide (|t ^ 32 - 2 ^ j| ≤ 2 ^ j / 2 ^ 47)

private theorem etab : ((List.range 32).all etOK && decide (Data.ET.length = 32) && decide (Data.ET.getD 0 0 = 0x3ff0000000000000#64)) = true := by decide +kernel

private theorem root {y ε : ℝ} (y0 : 0 < y) (h : |y ^ 32 - 1| ≤ ε) : |y - 1| ≤ ε := by
  refine le_trans ?_ h
  have e : y ^ 32 - 1 = (y - 1) * ∑ i ∈ Finset.range 32, y ^ i := (mul_geom_sum y 32).symm
  rw [e, abs_mul]
  refine le_mul_of_one_le_right (abs_nonneg _) ((le_abs_self _).trans' ?_)
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ i ∈ Finset.range 31, y ^ (i + 1) := Finset.sum_nonneg fun i _ => by positivity
  simp only [pow_zero]; linarith only [this]

private theorem et_ok {j : ℕ} (hj : j < 32) : 1023 * 2 ^ 52 ≤ (Data.ET.getD j 0).toNat ∧ (Data.ET.getD j 0).toNat < 1024 * 2 ^ 52 ∧
    |wordAbs (Data.ET.getD j 0).toNat - Real.exp (j * (Real.log 2 / 32))| ≤ 1 / 2 ^ 47 * Real.exp (j * (Real.log 2 / 32)) := by
  have h := etab
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  have h := h.1.1 j (List.mem_range.2 hj)
  simp only [etOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  have h3' : |(Mathri.Log2.wordAbsQ (Data.ET.getD j 0).toNat : ℝ) ^ 32 - 2 ^ j| ≤ 2 ^ j / 2 ^ 47  := by
    have := (Rat.cast_le (K := ℝ)).2 h3
    push_cast at this; exact this
  rw [← Mathri.Log2.wordAbs_eq] at h3'
  have t0 : 0 < wordAbs (Data.ET.getD j 0).toNat := lt_of_lt_of_le (by positivity) (wordAbs_bounds _).1
  generalize wordAbs (Data.ET.getD j 0).toNat = t at *
  set E := Real.exp (j * (Real.log 2 / 32)) with hE
  have E0 : 0 < E := Real.exp_pos _
  have E32 : E ^ 32 = 2 ^ j := by
    rw [hE, ← Real.exp_nat_mul, show ((32 : ℕ) : ℝ) * (j * (Real.log 2 / 32)) = j * Real.log 2 by push_cast; ring, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  have p : |(t / E) ^ 32 - 1| ≤ 1 / 2 ^ 47 := by
    have two : (0 : ℝ) < 2 ^ j := by positivity
    rw [div_pow, E32, div_sub_one two.ne', abs_div, abs_of_pos two, div_le_iff₀ two]
    linarith only [h3']
  have q := root (div_pos t0 E0) p
  rw [div_sub_one E0.ne', abs_div, abs_of_pos E0, div_le_iff₀ E0] at q
  exact q

private theorem shift {t a : ℕ} {q : ℤ} (h : (a : ℤ) = t + q * 2 ^ 52) (h1 : 1023 * 2 ^ 52 ≤ t) (h2 : -1000 ≤ q) (h3 : q ≤ 1000)
    (h4 : t < 1024 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) ∧ val (ExecFloat.Binary.ofNatBits a : Binary64) = wordAbs t * 2 ^ q := by
  have lt : a < 2 ^ 63 := by omega
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits a : Binary64) = a :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) := (fin_iff_word64 _).2 (by rw [hw]; omega)
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [hw]; omega), hw, ite_eq_left lt, one_mul, Nat.mod_eq_of_lt lt]
  unfold wordAbs
  have e1 : a % 2 ^ 52 = t % 2 ^ 52 := by omega
  have e2 : ((a / 2 ^ 52 : ℕ) : ℤ) = (t / 2 ^ 52 : ℕ) + q := by omega
  rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

private theorem c1 : Fin64 (f64w 0x40471547652b82fe) ∧ val (f64w 0x40471547652b82fe) = 3248660424278399 / 2 ^ 46 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x40471547652b82fe) (q := 3248660424278399 / 2 ^ 46) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; push_cast; ring⟩
private theorem c2 : Fin64 (f64w 0x3f962e42fefa0000) ∧ val (f64w 0x3f962e42fefa0000) = 47632711549 / 2 ^ 41 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3f962e42fefa0000) (q := 47632711549 / 2 ^ 41) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; push_cast; ring⟩
private theorem c3 : Fin64 (f64w 0x3d2cf79abc9e3b3a) ∧ val (f64w 0x3d2cf79abc9e3b3a) = 4076771654704541 / 2 ^ 96 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3d2cf79abc9e3b3a) (q := 4076771654704541 / 2 ^ 96) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; push_cast; ring⟩

private theorem ln2 : 47632711549 / 2 ^ 41 + 4076771654704541 / 2 ^ 96 - 1 / 2 ^ 90 ≤ Real.log 2 / 32 ∧
    Real.log 2 / 32 ≤ 47632711549 / 2 ^ 41 + 4076771654704541 / 2 ^ 96 + 1 / 2 ^ 90 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  norm_num at l1 l2 ⊢
  constructor <;> linarith only [l1, l2]

private theorem exp_split {M q : ℤ} {j : ℕ} (h : M = 32 * q + j) :
    Real.exp (M * (Real.log 2 / 32)) = Real.exp (j * (Real.log 2 / 32)) * 2 ^ q := by
  rw [show (2 : ℝ) ^ q = Real.exp (q * Real.log 2) by rw [← Real.log_zpow, Real.exp_log (by positivity)], ← Real.exp_add]
  congr 1
  rw [h]; push_cast; ring

/-- The word of `2^(M/32)`. -/
private theorem word_ok {B : ℕ} {M : ℤ} (hB : ((B : ℕ) : ℤ) % 4503599627370496 = M + 2251799813685248) (hB2 : B < 2 ^ 64) (M0 : -27703 ≤ M) (M1 : M ≤ 27703) :
    let s : Binary64 := ExecFloat.Binary.ofNatBits (Data.ET.getD (((BitVec.ofNat 64 B).setWidth 32 &&& 31#32).toNat % Data.ET.length) 0 +
      ((BitVec.ofNat 64 B >>> 5) <<< 52)).toNat
    Fin64 s ∧ |val s - Real.exp (M * (Real.log 2 / 32))| ≤ 1 / 2 ^ 47 * Real.exp (M * (Real.log 2 / 32)) ∧ (M = 0 → val s = 1) := by
  intro s
  have hl := etab
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨j, hj, hq⟩ : ∃ j : ℕ, j < 32 ∧ (j : ℤ) = M % 32 := ⟨(M % 32).toNat, by omega, by omega⟩
  have ei : ((BitVec.ofNat 64 B).setWidth 32 &&& 31#32).toNat % Data.ET.length = j := by
    rw [hl.1.2, BitVec.toNat_and, show (31#32).toNat = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  obtain ⟨t1, t2, t3⟩ := et_ok hj
  have e2 : ((BitVec.ofNat 64 B >>> 5) <<< 52).toNat = B / 32 % 4096 * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hB2]
    omega
  have ew : ((Data.ET.getD j 0 + ((BitVec.ofNat 64 B >>> 5) <<< 52)).toNat : ℤ) = (Data.ET.getD j 0).toNat + (M / 32) * 2 ^ 52 := by
    rw [BitVec.toNat_add, e2]
    generalize (Data.ET.getD j 0).toNat = t at *
    clear hl ei e2 t3
    have : ((B / 32 % 4096 : ℕ) : ℤ) = (M / 32) % 4096 := by omega
    generalize B / 32 % 4096 = b at *
    omega
  obtain ⟨f, v⟩ := shift ew t1 (by omega) (by omega) t2
  have es : s = ExecFloat.Binary.ofNatBits (Data.ET.getD j 0 + ((BitVec.ofNat 64 B >>> 5) <<< 52)).toNat := by
    change (ExecFloat.Binary.ofNatBits _ : Binary64) = _
    rw [ei]
  rw [es]
  refine ⟨f, ?_, fun h0 => ?_⟩
  · have e := exp_split (M := M) (q := M / 32) (j := j) (by omega)
    have two : (0 : ℝ) < 2 ^ (M / 32) := by positivity
    rw [v, e, ← sub_mul, abs_mul, abs_of_pos two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right t3 two.le
  · have j0 : j = 0 := by omega
    rw [v, j0, hl.2, h0]
    norm_num [wordAbs]

/-- **The parts of `e^v`.** -/
theorem exS_ok {v : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 600) : Fin64 (exS v) ∧ Fin64 (exR v) ∧ |val (exR v)| ≤ 11 / 1000 ∧ 0 < val (exS v) ∧
    |val (exS v) * Real.exp (val (exR v)) - Real.exp (val v)| ≤ 1 / 2 ^ 46 * Real.exp (val v) ∧
    (val (exS v) = 1 ∧ val (exR v) = val v ∨ 1 / 100 ≤ |val v|) := by
  obtain ⟨f1, v1⟩ := c1
  obtain ⟨f2, v2⟩ := c2
  obtain ⟨f3, v3⟩ := c3
  have b1 : |val v * val (f64w 0x40471547652b82fe)| ≤ 27701 := by
    rw [abs_mul, v1, abs_of_pos (by positivity : (0 : ℝ) < 3248660424278399 / 2 ^ 46)]
    exact (mul_le_mul_of_nonneg_right hv (by positivity)).trans (by norm_num)
  obtain ⟨g1, w1⟩ := mul_ok fv f1 (b1.trans (by norm_num))
  have e1 := rn_err (val v * val (f64w 0x40471547652b82fe))
  rw [← w1, v1] at e1
  rw [v1] at b1
  generalize hA : v * f64w 0x40471547652b82fe = A at *
  have eA : |val A - val v * (3248660424278399 / 2 ^ 46)| ≤ 1 / 10 ^ 10 := by linarith only [e1, b1]
  have A1 : |val A| ≤ 27702 := by have := abs_sub_abs_le_abs_sub (val A) (val v * (3248660424278399 / 2 ^ 46)); linarith only [this, eA, b1]
  obtain ⟨M, m1, g2, w2, g3, w3⟩ := Mathri.Tgamma.tg_rint g1 (A1.trans (by norm_num))
  obtain ⟨a1, a2⟩ := abs_le.1 A1
  obtain ⟨m2, m3⟩ := abs_le.1 m1
  have M1 : M ≤ 27703 := by
    have : (M : ℝ) < 27704 := by linarith only [m2, a2]
    have : M < 27704 := by exact_mod_cast this
    omega
  have M0 : -27703 ≤ M := by
    have : (-27704 : ℝ) < M := by linarith only [m3, a1]
    have : -27704 < M := by exact_mod_cast this
    omega
  have hm : exM v = A + f64w wMagic := by rw [exM, mgF, hA]
  have bits := toNatBits_int (A + f64w wMagic) g2 (M + 6755399441055744) (by rw [w2]; push_cast; ring) (by omega) (by omega)
  have hr : exR v = v - (A + f64w wMagic - f64w wMagic) * f64w 0x3f962e42fefa0000 - (A + f64w wMagic - f64w wMagic) * f64w 0x3d2cf79abc9e3b3a := by
    simp only [exR]; rw [hm]
  obtain ⟨g4, w4, w5⟩ := word_ok (B := ExecFloat.Binary.toNatBits (A + f64w wMagic)) (M := M) (by rw [bits]; ring) (toNatBits_lt64 _) M0 M1
  have hs : exS v = ExecFloat.Binary.ofNatBits (Data.ET.getD (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (A + f64w wMagic))).setWidth 32 &&& 31#32).toNat % Data.ET.length) 0 +
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (A + f64w wMagic)) >>> 5) <<< 52)).toNat := by simp only [exS]; rw [hm]
  rw [← hs] at g4 w4 w5
  rw [hr]
  clear hr hs
  generalize exS v = s at *
  generalize A + f64w wMagic - f64w wMagic = K at *
  have mb : |(M : ℝ)| ≤ 27703 := abs_le.2 ⟨by exact_mod_cast M0, by exact_mod_cast M1⟩
  have b2 : |val K * val (f64w 0x3f962e42fefa0000)| ≤ 2 ^ 64 := by
    rw [w3, v2, abs_mul]; exact (mul_le_mul mb (by norm_num [abs_le] : |(47632711549 : ℝ) / 2 ^ 41| ≤ 1) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g5, w6⟩ := mul_ok g3 f2 b2
  have two : (2 : ℝ) ^ (-41 : ℤ) = 1 / 2 ^ 41 := by norm_num
  have w6' : val (K * f64w 0x3f962e42fefa0000) = M * (47632711549 / 2 ^ 41) := by
    rw [w6, w3, v2, show (M : ℝ) * (47632711549 / 2 ^ 41) = ((M * 47632711549 : ℤ) : ℝ) * 2 ^ (-41 : ℤ) by rw [two]; push_cast; ring]
    refine roundAt_of_onGrid (onGrid_of_int _ _ ?_ (by norm_num))
    rw [abs_mul, show |(47632711549 : ℤ)| = 47632711549 by norm_num]
    have : |M| ≤ 27703 := abs_le.2 ⟨M0, M1⟩
    omega
  have b3 : |(M : ℝ) * (4076771654704541 / 2 ^ 96)| ≤ 1 / 10 ^ 8 := by
    rw [abs_mul]; exact (mul_le_mul mb (by norm_num [abs_le] : |(4076771654704541 : ℝ) / 2 ^ 96| ≤ 1 / 10 ^ 13) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g6, w7⟩ := mul_ok g3 f3 (by rw [w3, v3]; exact b3.trans (by norm_num))
  have e7 := rn_err (val K * val (f64w 0x3d2cf79abc9e3b3a))
  rw [← w7, w3, v3] at e7
  generalize K * f64w 0x3d2cf79abc9e3b3a = P2 at *
  generalize K * f64w 0x3f962e42fefa0000 = P1 at *
  -- the first difference
  obtain ⟨u1, u2⟩ := abs_le.1 eA
  have mb' := abs_le.1 mb
  have d1 : |val v - val P1| ≤ 10831 / 1000000 := by
    rw [w6']; norm_num at u1 u2 ⊢
    exact abs_le.2 ⟨by linarith only [u1, u2, m2, m3, mb'.1, mb'.2], by linarith only [u1, u2, m2, m3, mb'.1, mb'.2]⟩
  obtain ⟨g7, w8⟩ := sub_ok fv g5 (d1.trans (by norm_num))
  have e8 := rn_err (val v - val P1)
  rw [← w8] at e8
  generalize v - P1 = D at *
  have x1 : |val P2| ≤ 2 / 10 ^ 8 := by
    have := abs_sub_abs_le_abs_sub (val P2) (M * (4076771654704541 / 2 ^ 96)); linarith only [this, e7, b3]
  have x2 : |val D| ≤ 10832 / 1000000 := by
    have := abs_sub_abs_le_abs_sub (val D) (val v - val P1); linarith only [this, e8, d1]
  have x3 : |val D - val P2| ≤ 10833 / 1000000 := (abs_sub _ _).trans (by linarith only [x1, x2])
  obtain ⟨g8, w9⟩ := sub_ok g7 g6 (x3.trans (by norm_num))
  have e9 := rn_err (val D - val P2)
  rw [← w9] at e9
  have x4 : |val (D - P2)| ≤ 11 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val (D - P2)) (val D - val P2); linarith only [this, e9, x3]
  -- `r` against `v - M·log(2)/32`
  obtain ⟨l1, l2⟩ := ln2
  have kc : |(M : ℝ) * (Real.log 2 / 32 - (47632711549 / 2 ^ 41 + 4076771654704541 / 2 ^ 96))| ≤ 1 / 2 ^ 70 := by
    rw [abs_mul]
    refine (mul_le_mul mb (abs_le.2 ⟨by linarith only [l1], by linarith only [l2]⟩ : _ ≤ (1 : ℝ) / 2 ^ 90) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have dl : |M * (Real.log 2 / 32) + val (D - P2) - val v| ≤ 1 / 2 ^ 57 := by
    have y1 := abs_le.1 (e9.trans (by linarith only [x3] : _ ≤ (1 : ℝ) / 2 ^ 59))
    have y2 := abs_le.1 (e8.trans (by linarith only [d1] : _ ≤ (1 : ℝ) / 2 ^ 59))
    have y3 := abs_le.1 (e7.trans (by linarith only [b3] : _ ≤ (1 : ℝ) / 2 ^ 70))
    have y4 := abs_le.1 kc
    rw [w6'] at y2
    exact abs_le.2 ⟨by linarith only [y1.1, y2.1, y3.2, y4.1], by linarith only [y1.2, y2.2, y3.1, y4.2]⟩
  refine ⟨g4, g8, x4, ?_, ?_, ?_⟩
  · have := (abs_le.1 w4).1
    have e0 := Real.exp_pos (M * (Real.log 2 / 32))
    linarith only [this, e0]
  · set δ := M * (Real.log 2 / 32) + val (D - P2) - val v with hδ
    have E : Real.exp (M * (Real.log 2 / 32)) * Real.exp (val (D - P2)) = Real.exp (val v) * Real.exp δ := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hδ]; ring
    have eδ : |Real.exp δ - 1| ≤ 1 / 2 ^ 56 := by
      refine (Real.abs_exp_sub_one_le (dl.trans (by norm_num))).trans ?_
      linarith only [dl]
    have V0 := Real.exp_pos (val v)
    have r0 := Real.exp_pos (val (D - P2))
    have a1 : |(val s - Real.exp (M * (Real.log 2 / 32))) * Real.exp (val (D - P2))| ≤ 1 / 2 ^ 47 * (Real.exp (val v) * Real.exp δ) := by
      rw [abs_mul, abs_of_pos r0, ← E, ← mul_assoc]; exact mul_le_mul_of_nonneg_right w4 r0.le
    have a2 : |Real.exp (val v) * (Real.exp δ - 1)| ≤ Real.exp (val v) * (1 / 2 ^ 56) := by
      rw [abs_mul, abs_of_pos V0]; exact mul_le_mul_of_nonneg_left eδ V0.le
    have a3 : Real.exp (val v) * Real.exp δ ≤ Real.exp (val v) * (1 + 1 / 2 ^ 56) := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 eδ).2]) V0.le
    rw [show val s * Real.exp (val (D - P2)) - Real.exp (val v) = (val s - Real.exp (M * (Real.log 2 / 32))) * Real.exp (val (D - P2)) +
      Real.exp (val v) * (Real.exp δ - 1) by rw [sub_mul, E]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [a1, a2, a3, V0]
  · rcases eq_or_ne M 0 with rfl | h0
    · left
      refine ⟨w5 rfl, ?_⟩
      have p1 : val P1 = 0 := by rw [w6']; push_cast; ring
      have p2 : val P2 = 0 := by rw [w7, w3]; push_cast; rw [zero_mul]; exact roundAt_of_onGrid ⟨0, 0, by simp, by norm_num, by norm_num⟩
      rw [w9, p2, sub_zero, w8, p1, sub_zero, roundAt_of_onGrid (onGrid_val fv)]
      exact roundAt_of_onGrid (onGrid_val fv)
    · right
      rcases lt_or_gt_of_ne h0 with h | h
      · have : (M : ℝ) ≤ -1 := by exact_mod_cast (by omega : M ≤ -1)
        refine le_trans ?_ (neg_le_abs _)
        norm_num at u1 u2 ⊢; linarith only [this, m2, m3, u1, u2]
      · have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        refine le_trans ?_ (le_abs_self _)
        norm_num at u1 u2 ⊢; linarith only [this, m2, m3, u1, u2]

/-! ## `(e^r - 1)/r` -/

private theorem exW_ok : wordsOK 120 exW (exW.map (wz 120)) = true := by decide +kernel

private theorem exp5 {r : ℝ} (hr : |r| ≤ 11 / 1000) : |Real.exp r - (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120)| ≤ 1 / 2 ^ 41 * |r| := by
  have h := Real.exp_bound (hr.trans (by norm_num)) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  have p : |r| ^ 6 ≤ (11 / 1000) ^ 5 * |r| := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) hr 5) (abs_nonneg r)
  have a0 := abs_nonneg r
  rw [show Real.exp r - (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120) = Real.exp r - (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120) from rfl]
  refine h.trans ?_
  norm_num at p ⊢; linarith only [p, a0]

private theorem coefs {r y : ℝ} (hr : |r| ≤ 11 / 1000) (h : 2 ^ 120 * y = ev (exW.map (wz 120)) r) :
    |y - (1 + r / 2 + r ^ 2 / 6 + r ^ 3 / 24 + r ^ 4 / 120)| ≤ 1 / 2 ^ 50 := by
  rw [show exW.map (wz 120) = [1329227995784915872903807060280344576, 664613997892457936451903530140172288, 221537999297485966519471794240356352, 55384499824371491629867948560089088, 11076899964874298787142191554756608] by decide +kernel] at h
  simp only [ev] at h
  have p : ∀ n : ℕ, 1 ≤ n → |r ^ n| ≤ 1 := fun n hn => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg r) (hr.trans (by norm_num))
  have e : y = (2 ^ 120 * y) / 2 ^ 120 := by field_simp
  rw [e, h]
  push_cast
  have p2 := abs_le.1 (p 2 (by norm_num)); have p3 := abs_le.1 (p 3 (by norm_num)); have p4 := abs_le.1 (p 4 (by norm_num))
  rw [abs_le]
  constructor <;> ring_nf <;> linarith only [p2.1, p2.2, p3.1, p3.2, p4.1, p4.2]

theorem exQ_ok (fma : Bool) {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 11 / 1000) :
    Fin64 (exQ fma r) ∧ |val (exQ fma r)| ≤ 11 / 10 ∧ |val r * val (exQ fma r) - (Real.exp (val r) - 1)| ≤ 1 / 2 ^ 40 * |val r| := by
  obtain ⟨hc, hv, ha⟩ := wordsOK_spec exW_ok
  have l1e : l1 (exW.map (wz 120)) ≤ 2 * 2 ^ 120 := by decide +kernel
  have A : absF (fls exW) ≤ 2 := by
    have : (l1 (exW.map (wz 120)) : ℝ) ≤ 2 * 2 ^ 120 := by exact_mod_cast l1e
    rw [← ha] at this
    norm_num at this ⊢; linarith only [this]
  obtain ⟨f, e⟩ := est5 fma fr (hr.trans (by norm_num)) (k := 3) (by norm_num) hc (by simp [fls, exW]) (A.trans (by norm_num))
  have e' : |val (exQ fma r) - pvF (fls exW) (val r)| ≤ 1 / 2 ^ 45 := by
    refine e.trans ?_
    have t : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 := by
      rw [one_div, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at t ⊢; linarith only [t, A]
  have c := coefs hr (hv (val r))
  have t := exp5 hr
  have k : |val (exQ fma r) - (1 + val r / 2 + val r ^ 2 / 6 + val r ^ 3 / 24 + val r ^ 4 / 120)| ≤ 1 / 2 ^ 44 := by
    refine (abs_sub_le _ (pvF (fls exW) (val r)) _).trans ?_
    linarith only [c, e']
  have a0 := abs_nonneg (val r)
  refine ⟨f, ?_, ?_⟩
  · have p : ∀ n : ℕ, 1 ≤ n → |val r ^ n| ≤ 11 / 1000 := fun n hn => by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hr n).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num))
    have p1 := abs_le.1 hr
    have p2 := abs_le.1 (p 2 (by norm_num)); have p3 := abs_le.1 (p 3 (by norm_num)); have p4 := abs_le.1 (p 4 (by norm_num))
    obtain ⟨k1, k2⟩ := abs_le.1 k
    exact abs_le.2 ⟨by linarith only [k1, p1.1, p2.1, p3.1, p4.1], by linarith only [k2, p1.2, p2.2, p3.2, p4.2]⟩
  · have m : |val r * (val (exQ fma r) - (1 + val r / 2 + val r ^ 2 / 6 + val r ^ 3 / 24 + val r ^ 4 / 120))| ≤ |val r| * (1 / 2 ^ 44) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left k a0
    rw [show val r * val (exQ fma r) - (Real.exp (val r) - 1) = val r * (val (exQ fma r) - (1 + val r / 2 + val r ^ 2 / 6 + val r ^ 3 / 24 + val r ^ 4 / 120)) -
      (Real.exp (val r) - (1 + val r + val r ^ 2 / 2 + val r ^ 3 / 6 + val r ^ 4 / 24 + val r ^ 5 / 120)) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [m, t, a0]

/-- **`e^v`.** -/
theorem exV_ok (fma : Bool) {v : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 600) :
    Fin64 (exV fma v) ∧ |val (exV fma v) - Real.exp (val v)| ≤ 1 / 2 ^ 44 * Real.exp (val v) := by
  obtain ⟨fs, fr, r1, s0, hs, -⟩ := exS_ok fv hv
  obtain ⟨fq, q1, hq⟩ := exQ_ok fma fr r1
  unfold exV
  simp only []
  have V0 := Real.exp_pos (val v)
  have V2 : Real.exp (val v) ≤ 2 ^ 870 := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 870), Real.log_pow]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans (hv.trans ?_))
    have := Real.log_two_gt_d9
    push_cast; linarith only [this]
  have V1 : 1 / 2 ^ 870 ≤ Real.exp (val v) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / 2 ^ 870), Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
    refine Real.exp_le_exp.2 (le_trans ?_ (neg_le_of_abs_le hv))
    have := Real.log_two_gt_d9
    push_cast; linarith only [this]
  generalize Real.exp (val v) = V at *
  generalize exS v = s at *
  generalize exQ fma (exR v) = q at *
  generalize exR v = r at *
  obtain ⟨r2, r3⟩ := abs_le.1 r1
  have e1 : 98 / 100 ≤ Real.exp (val r) := by have := Real.add_one_le_exp (val r); linarith only [this, r2]
  have sV : val s ≤ 103 / 100 * V := by
    have := mul_le_mul_of_nonneg_left e1 s0.le
    linarith only [(abs_le.1 hs).2, this, V0]
  have srb : |val s * val r| ≤ 12 / 1000 * V := by
    rw [abs_mul, abs_of_pos s0]
    refine (mul_le_mul sV r1 (abs_nonneg _) (by positivity)).trans ?_
    linarith only [V0]
  have big : (2 : ℝ) ^ 870 ≤ 2 ^ (1023 : ℤ) := by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have f1 := mul_fin fs fr (by linarith only [srb, V2, V0, big])
  have e2 := roundAt_err (val s * val r)
  rw [← mul_val f1] at e2
  have eta := eta_le V1
  rw [u_eq] at e2
  have e2' : |val (s * r) - val s * val r| ≤ 1 / 2 ^ 58 * V := by linarith only [e2, srb, eta, V0]
  have b1 : |val (s * r)| ≤ 13 / 1000 * V := by
    have := abs_sub_abs_le_abs_sub (val (s * r)) (val s * val r); linarith only [this, e2', srb, V0]
  have b2 : |val (s * r) * val q| ≤ 15 / 1000 * V := by
    rw [abs_mul]; refine (mul_le_mul b1 q1 (abs_nonneg _) (by positivity)).trans ?_; linarith only [V0]
  have b3 : |val (s * r) * val q| + |val s| ≤ 105 / 100 * V := by rw [abs_of_pos s0]; linarith only [b2, sV, V0]
  obtain ⟨f2, e3⟩ := mar_ok fma f1 fq fs b3 (by linarith only [V1, V0]) (by
    have : (2 : ℝ) ^ 900 = 2 ^ 30 * 2 ^ 870 := by rw [← pow_add]
    linarith only [V2, this, V0])
  refine ⟨f2, ?_⟩
  have a1 : |(val (s * r) - val s * val r) * val q| ≤ 1 / 2 ^ 58 * V * (11 / 10) := by
    rw [abs_mul]; exact mul_le_mul e2' q1 (abs_nonneg _) (by positivity)
  have a2 : |val s * (val r * val q - (Real.exp (val r) - 1))| ≤ 103 / 100 * V * (1 / 2 ^ 40 * (11 / 1000)) := by
    rw [abs_mul, abs_of_pos s0]
    exact mul_le_mul sV (hq.trans (mul_le_mul_of_nonneg_left r1 (by positivity))) (abs_nonneg _) (by positivity)
  generalize val (maM .nearest fma (s * r) q s) = Y at *
  rw [show Y - V = (Y - (val (s * r) * val q + val s)) + (val (s * r) - val s * val r) * val q + val s * (val r * val q - (Real.exp (val r) - 1)) +
    (val s * Real.exp (val r) - V) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  linarith only [a1, a2, e3, hs, V0]

end Mathri.Special.BesselV.F32
