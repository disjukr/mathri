/-
The two polynomials of the orders `a < 6`: `smG` and `smH` against `G` and `H` of their cells (`smG_ok`, `smH_ok`).
-/
module

public import Mathri.Special.BesselJV.F32.FnRest
public import Mathri.Special.BesselJV.F32.Cells
import Mathri.Special.BesselJV.F32.Num
import Mathri.Special.BesselJV.F32.Rug
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

/-! ## The constants -/

private def wv (w : ℕ) : ℚ := ((w % 2 ^ 52 + 2 ^ 52 : ℕ) : ℚ) / 2 ^ (1075 - w / 2 ^ 52)

/-- What the words of `SC` stand for. -/
def sK (j : ℕ) : ℚ := if j < 12 then 32 / ((j + 1) ^ 2 + 136) else if j = 12 then 8 / 43 else if j = 13 then 8 / 70 else if j = 14 then 3 / 2 else 9 / 2

private theorem sc_l : ∀ j < 16, decodes (SC.getD j 0).toNat (wv (SC.getD j 0).toNat) = true ∧ |wv (SC.getD j 0).toNat - sK j| ≤ 2 / 3 / 2 ^ 53 * sK j ∧
    (14 ≤ j → wv (SC.getD j 0).toNat = sK j) := by decide +kernel

private theorem sc_ok {j : ℕ} (hj : j < 16) {r : BitVec 32} {o : ℕ} (h : r.toNat + o = j) :
    Fin64 (rwF SC r o) ∧ |val (rwF SC r o) - sK j| ≤ 2 / 3 / 2 ^ 53 * (sK j : ℝ) ∧ (14 ≤ j → val (rwF SC r o) = sK j) := by
  obtain ⟨h1, h2, h3⟩ := sc_l j hj
  have e : rwF SC r o = f64w (SC.getD j 0).toNat := by
    rw [rwF, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 32), h, Nat.mod_eq_of_lt (by omega : j < 2 ^ 32),
      show SC.length = 16 from rfl, Nat.mod_eq_of_lt hj, f64w]
  obtain ⟨f, v⟩ := wq_ok h1
  rw [e, v]
  refine ⟨f, ?_, fun h => by rw [h3 h]⟩
  have := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at this; exact this

/-- `y·k - 1` for a constant of `SC`. -/
private theorem u_ok (fma : Bool) {y : Binary64} (fy : Fin64 y) (y0 : 0 ≤ val y) {j : ℕ} (hj : j < 16) {r : BitVec 32} {o : ℕ} (h : r.toNat + o = j)
    (k0 : (0 : ℝ) < sK j) (y1 : val y * sK j ≤ 2 - 1 / 10 ^ 6) :
    Fin64 (maM .nearest fma y (rwF SC r o) (f64w 0xbff0000000000000)) ∧ |val (maM .nearest fma y (rwF SC r o) (f64w 0xbff0000000000000))| ≤ 1 ∧
      |val (maM .nearest fma y (rwF SC r o) (f64w 0xbff0000000000000)) - (sK j * val y - 1)| ≤ 44 / 10 / 2 ^ 53 := by
  obtain ⟨fk, ek, -⟩ := sc_ok hj h
  have m := mul_le_mul_of_nonneg_left ek y0
  rw [← abs_of_nonneg y0, ← abs_mul, abs_of_nonneg y0, mul_sub] at m
  have b0 := mul_nonneg y0 k0.le
  obtain ⟨m1, m2⟩ := abs_le.1 m
  have p0 : 0 ≤ val y * val (rwF SC r o) := by norm_num at m1; linarith only [m1, b0]
  have p1 : val y * val (rwF SC r o) ≤ 2 := by norm_num at m2; linarith only [m2, y1]
  obtain ⟨f, l, e⟩ := one_ok fma fy fk p0 p1
  refine ⟨f, l, ?_⟩
  have t := abs_sub_le (val (maM .nearest fma y (rwF SC r o) (f64w 0xbff0000000000000))) (val y * val (rwF SC r o) - 1) (sK j * val y - 1)
  rw [show val y * val (rwF SC r o) - 1 - (sK j * val y - 1) = val y * val (rwF SC r o) - val y * sK j by ring] at t
  norm_num [-abs_mul] at m e ⊢
  linarith only [t, m, e, p1, y1]

variable {a y : Binary64}

private theorem hBL : ∀ k < 12, 1 ≤ hB k ∧ hB k ≤ 2 ^ 20 ∧ hL k ≤ 4 * hB k := by decide

/-! ## `H` -/

theorem smH_ok (fma : Bool) {k : ℕ} (hk : k < 12) (hw : ixW (ktF a) = BitVec.ofNat 32 k) (ff : Fin64 (frF (ktF a))) (f1 : |val (frF (ktF a))| ≤ 1 / 2)
    (fe : |val (frF (ktF a)) - (1 * (2 * val a - k) - 1 / 2 - 0)| ≤ 1 / 2 ^ 52) (fy : Fin64 y) (y0 : 0 ≤ val y)
    (y1 : val y ≤ ((k + 1) ^ 2 + 13599964 / 100000) / 16) : Fin64 (smH fma a y) ∧
      |val (smH fma a y) - ev2 (4 * val a - (2 * k + 1)) (32 / ((k + 1) ^ 2 + 136) * val y - 1) (nH k) / 2 ^ 120| ≤ (hB k : ℝ) / 2 ^ 44 := by
  obtain ⟨ft, t1, et⟩ := dbl_ok ff f1
  have sk : (sK k : ℝ) = 32 / ((k + 1) ^ 2 + 136) := by rw [sK, ite_eq_left hk]; push_cast; rfl
  have kR : (k : ℝ) + 1 ≤ 12 := by exact_mod_cast hk
  have k2 : ((k : ℝ) + 1) ^ 2 ≤ 144 := by have := pow_le_pow_left₀ (by positivity) kR 2; linarith only [this]
  have hrk : (rkW a).toNat = k := by rw [rkW, hw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨fu, u1, eu⟩ := u_ok fma fy y0 (j := k) (by omega) (r := rkW a) (o := 0) (by rw [hrk, add_zero]) (by rw [sk]; positivity) (by
    rw [sk, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith only [y1, k2])
  rw [sk] at eu
  obtain ⟨c1, c2⟩ := hOK hk
  have r1 : (rkW a <<< 7).toNat = 0 + 128 * k := by rw [rkW, hw]; interval_cases k <;> rfl
  have r2 : ((rkW a <<< 3) + 1792#32).toNat = 1792 + 8 * k := by rw [rkW, hw]; interval_cases k <;> rfl
  have b1 := hBL k hk
  obtain ⟨f, e⟩ := cxF_at fma (kt := 4) (by norm_num) (by norm_num) (by decide) c1 b1.1 b1.2.1 c2 r1 r2 ft t1 fu u1 (a' := 4 * val a - (2 * k + 1))
    (d := 6 / 2 ^ 53) (by
      rw [abs_le] at et fe ⊢; norm_num at et fe ⊢; constructor <;> linarith only [et.1, et.2, fe.1, fe.2]) (eu.trans (by norm_num)) (by norm_num)
  refine ⟨f, e.trans ?_⟩
  have h1 : (1 : ℝ) ≤ hB k := by exact_mod_cast b1.1
  have h2 : (hL k : ℝ) ≤ 4 * hB k := by exact_mod_cast b1.2.2
  norm_num; linarith only [h1, h2]

/-! ## `G` -/

theorem smG_ok (fma : Bool) (fa : Fin64 a) (a0 : 0 ≤ val a) (a6 : val a < 6) {k : ℕ} (hk : k < 12) (hw : ixW (ktF a) = BitVec.ofNat 32 k) (k0 : 0 ≤ 2 * val a - k)
    (k1 : 2 * val a - k ≤ 1) (fy : Fin64 y) (y0 : 0 ≤ val y) (y1 : val y ≤ ((k + 1) ^ 2 + 13599964 / 100000) / 16) {i : ℕ} (hi : i = if k < 6 then 0 else 1) :
    Fin64 (smG fma a y) ∧ |val (smG fma a y) - ev2 (2 / 3 * val a - (2 * i + 1)) (8 / (if k < 6 then 43 else 70) * val y - 1) (nG i) / 2 ^ 120| ≤
      (if k < 6 then 6 else 1) / 2 ^ 44 := by
  have i2 : i < 2 := by rw [hi]; split_ifs <;> norm_num
  have hrk : (giW a).toNat = i := by rw [giW, rkW, hw, hi]; interval_cases k <;> rfl
  obtain ⟨fc, -, ec⟩ := sc_ok (j := 14 + i) (by omega) (r := giW a) (o := 14) (by rw [hrk, add_comm])
  have ec := ec (by omega)
  have sc : (sK (14 + i) : ℝ) = 3 / 2 + 3 * i := by interval_cases i <;> norm_num [sK]
  rw [sc] at ec
  -- `t`
  have r3 : |val a - (3 / 2 + 3 * i)| ≤ 3 / 2 := by
    rw [hi, abs_le]
    split_ifs with h
    · have : (k : ℝ) + 1 ≤ 6 := by exact_mod_cast h
      constructor <;> push_cast <;> linarith only [this, a0, k1]
    · have : (6 : ℝ) ≤ k := by exact_mod_cast not_lt.1 h
      constructor <;> push_cast <;> linarith only [this, a6, k0]
  obtain ⟨g1, v1⟩ := sub_ok fa fc (by rw [ec]; exact r3.trans (by norm_num))
  rw [ec] at v1
  have g32 : OnGrid (3 / 2) := ⟨3, -1, by norm_num, by norm_num, by norm_num⟩
  have g32' : OnGrid (-(3 / 2)) := ⟨-3, -1, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨r4, r5⟩ := abs_le.1 r3
  have d1 : |val (a - rwF SC (giW a) 14)| ≤ 3 / 2 := by rw [v1, abs_le]; exact ⟨rn_ge g32' r4, rn_le g32 r5⟩
  have e1 := rn_err (val a - (3 / 2 + 3 * i))
  rw [← v1] at e1
  obtain ⟨f23, v23⟩ := wq_ok (w := 0x3fe5555555555555) (q := 0x15555555555555 / 2 ^ 53) (by decide +kernel)
  have d2 : |val (a - rwF SC (giW a) 14) * val (f64w 0x3fe5555555555555)| ≤ 1 := by
    rw [abs_mul, v23]; refine (mul_le_mul_of_nonneg_right d1 (abs_nonneg _)).trans ?_
    rw [abs_of_pos (by norm_num)]; norm_num
  obtain ⟨ft, vt⟩ := mul_ok g1 f23 (d2.trans (by norm_num))
  have t1 : |val ((a - rwF SC (giW a) 14) * f64w 0x3fe5555555555555)| ≤ 1 := by
    rw [vt, abs_le]; obtain ⟨p, q⟩ := abs_le.1 d2
    exact ⟨rn_ge (by simpa using onGrid_int (-1) (by norm_num)) p, rn_le onGrid_one q⟩
  have et : |val ((a - rwF SC (giW a) 14) * f64w 0x3fe5555555555555) - (2 / 3 * val a - (2 * i + 1))| ≤ 44 / 10 / 2 ^ 53 := by
    have e2 := rn_err (val (a - rwF SC (giW a) 14) * val (f64w 0x3fe5555555555555))
    rw [← vt] at e2
    generalize val ((a - rwF SC (giW a) 14) * f64w 0x3fe5555555555555) = T at *
    rw [v23] at e2 d2
    generalize val (a - rwF SC (giW a) 14) = D at *
    have e2 := e2.trans (add_le_add_left (div_le_div_of_nonneg_right d2 (by positivity)) _)
    have e1 := e1.trans (add_le_add_left (div_le_div_of_nonneg_right r3 (by positivity)) _)
    rw [abs_le] at e1 e2 d1 ⊢
    norm_num at e1 e2 ⊢
    constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, d1.1, d1.2]
  -- `u`
  have kR : (k : ℝ) + 1 ≤ (if k < 6 then 6 else 12) := by
    split_ifs with h
    · exact_mod_cast h
    · exact_mod_cast hk
  have k2 := pow_le_pow_left₀ (by positivity) kR 2
  have sk : (sK (12 + i) : ℝ) = 8 / (if k < 6 then 43 else 70) := by rw [hi]; split_ifs <;> norm_num [sK]
  obtain ⟨fu, u1, eu⟩ := u_ok fma fy y0 (j := 12 + i) (by omega) (r := giW a) (o := 12) (by rw [hrk, add_comm]) (by rw [sk]; split_ifs <;> norm_num) (by
    rw [sk]; split_ifs at k2 ⊢ <;> linarith only [y1, k2])
  rw [sk] at eu
  obtain ⟨c1, c2⟩ := gOK i2
  have r1 : ((giW a <<< 7) + 1536#32).toNat = 1536 + 128 * i := by rw [giW, rkW, hw, hi]; interval_cases k <;> rfl
  have r2 : ((giW a <<< 3) + 1888#32).toNat = 1888 + 8 * i := by rw [giW, rkW, hw, hi]; interval_cases k <;> rfl
  obtain ⟨f, e⟩ := cxF_at fma (kt := 4) (by norm_num) (by norm_num) (by decide) c1 (by norm_num) (by norm_num) c2 r1 r2 ft t1 fu u1 et eu (by norm_num)
  refine ⟨f, e.trans ?_⟩
  split_ifs <;> norm_num

end Mathri.Special.BesselJV.F32
