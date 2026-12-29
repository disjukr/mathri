/-
The binary64 `Y₀` below 1/2, with FMA (`b`) or without: with `M = gK - log x = S + R`, `h = x/2`, `z = h²` and the
polynomial `P` of `Mathri.Special.BesselJ.F64.NearPol`,

    -(π/2)·Y₀(x) = S - z·(S + 1) + (R + z·(z·P - R)),

a sum of two doubles and a small rest, times `-2/π` (`y0_near_spec`).
-/
module

public import Mathri.Special.BesselJ.F64.NearPol
public import Mathri.Special.BesselJ.F64.NearPi
public import Mathri.Special.BesselK.F64.Near
import Mathri.Special.BesselJ.F64.NearR0
import Mathri.Special.BesselK.F64.NearErr
import Mathri.Special.BesselK.F64.NearOps
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 FloatLib.Floats
open Mathri.Special.BesselK (gK)
open Mathri.Special.BesselK.F64 (sm)

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- `Y₀`. -/
def y0N (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  let P := lgP b W x
  let h := x * d64 0x3fe0000000000000
  let z := h * h
  let c := P.1 + d64 0x3ff0000000000000
  let q := -(z * c)
  let T := P.1 + q
  pi2 b T ((q - (T - P.1)) + (ma b z (ma b z (polJ b 0 (P.1 + P.2) z) (-P.2)) P.2 - mulE b z c (z * c)))

/-! ## The program -/

/-- A product and its error, but for `2^-300`. -/
private theorem mulE_abs (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ 64) (hy : |val y| ≤ 2 ^ 64)
    (hxy : |val x * val y| ≤ 2 ^ 11) :
    Fin64 (mulE b x y (x * y)) ∧ |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 300 := by
  have z64 : (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) := by norm_num
  cases b
  · obtain ⟨-, f, e⟩ := dkP_near fx fy (z64 ▸ hx) (z64 ▸ hy) (hxy.trans (by norm_num))
    exact ⟨f, e⟩
  · show Fin64 (ExecFloat.Binary.fma x y (-(x * y))) ∧ |val (ExecFloat.Binary.fma x y (-(x * y))) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 300
    obtain ⟨fp, vp⟩ := mul_ok fx fy (hxy.trans (by norm_num))
    have ep := rn_err (val x * val y)
    have ep' := roundAt_err (val x * val y)
    rw [← vp] at ep ep'
    have h0 := abs_nonneg (val x * val y)
    have e1 : val x * val y + val (-(x * y)) = -(val (x * y) - val x * val y) := by rw [val_neg fp]; ring
    have e3 : val x * val y - val (x * y) = val x * val y + val (-(x * y)) := by rw [val_neg fp]; ring
    have f : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin fp) (by
      rw [e1, abs_neg]
      have : (2 : ℝ) ^ 12 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [ep, hxy, this, h0])
    refine ⟨f, ?_⟩
    rw [e3]
    by_cases hs : |val x * val y| ≤ 1 / 2 ^ 350
    · have e2 := roundAt_err (val x * val y + val (-(x * y)))
      rw [← fma_val f, u_val] at e2
      rw [u_val] at ep'
      have hη : η ≤ 1 / 2 ^ 350 := by norm_num [η]
      have b1 : |val x * val y + val (-(x * y))| ≤ 1 / 2 ^ 349 := by
        rw [e1, abs_neg]; norm_num at hs hη ep' ⊢; linarith only [hs, hη, ep']
      refine e2.trans ?_
      norm_num at hη b1 ⊢; linarith only [hη, b1]
    · rw [not_le] at hs
      have low : ∀ {a c : ℝ}, |c| ≤ 2 ^ 64 → 1 / 2 ^ 350 < |a * c| → (2 : ℝ) ^ (-420 : ℤ) ≤ |a| := fun {a c} hc h => by
        rw [abs_mul] at h
        have := mul_le_mul_of_nonneg_left hc (abs_nonneg a)
        have h2 : (1 : ℝ) / 2 ^ 350 < |a| * 2 ^ 64 := lt_of_lt_of_le h this
        have h3 : (2 : ℝ) ^ (-420 : ℤ) * 2 ^ 64 ≤ 1 / 2 ^ 350 := by norm_num
        exact (lt_of_mul_lt_mul_right (h3.trans_lt h2) (by positivity)).le
      have g := onGrid_neg (mul_err_onGrid (onGrid_val fx) (onGrid_val fy) (low hy hs) (low hx (by rwa [mul_comm])) (by norm_num))
      rw [neg_sub, ← vp, e3] at g
      rw [fma_exact f g, sub_self, abs_zero]; positivity

theorem half_ok : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 0x3fe0000000000000) = _ from v]; norm_num⟩

private theorem one_ok : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 0x3ff0000000000000) = _ from v]; norm_num⟩

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- **`Y₀` below 1/2.** -/
theorem y0_near_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1000 : ℤ) ≤ val x)
    (h1 : val x ≤ 1 / 2) : Fin64 (y0N b W x) ∧ |val (y0N b W x) - yR 0 (val x)| ≤ ulp (yR 0 (val x)) := by
  have x0 : 0 < val x := (two_zpow_pos _).trans_le h0
  obtain ⟨g0, g1, -⟩ := BesselK.F64.gK_near
  obtain ⟨M, hM⟩ : ∃ M, M = gK - Real.log (val x) := ⟨_, rfl⟩
  obtain ⟨fS, fR, eSR, bR, fm, em, M0, M1⟩ := lgP_spec b hI fx ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h0) h1 hM
  obtain ⟨-, xM⟩ := m_half x0 h1 g0 g1
  have hser := y0_ser x0 h1
  obtain ⟨-, -, fz, -, ez⟩ := sq_quarter fx h0 h1
  rw [← hM] at xM hser
  have Z1 : val x ^ 2 / 4 ≤ 1 / 16 := by have := pow_le_pow_left₀ x0.le h1 2; norm_num at this ⊢; linarith only [this]
  have Z0 : 0 ≤ val x ^ 2 / 4 := by positivity
  have ZM : val x ^ 2 / 4 * M ≤ 507 / 10000 := by
    have a := mul_le_mul_of_nonneg_left xM x0.le
    have c := mul_nonneg (by linarith only [h1] : 0 ≤ 1 / 2 - val x) (by linarith only [h1] : 0 ≤ 405 / 1000 - 19 / 100 * val x)
    linarith only [a, c]
  obtain ⟨fP, eP, bA, bB⟩ := polJ_spec b (n := 0) (by norm_num) fz Z0 Z1 ez fm (by linarith only [M0]) (by linarith only [M1]) em
  simp only [sJA, sJB, eJ, aJ, bJ'] at eP bA bB
  rw [abs_of_nonneg (by linarith only [M0] : 0 ≤ M)] at hser
  unfold y0N
  dsimp only
  generalize lgP b W x = Q at *
  generalize x * d64 0x3fe0000000000000 * (x * d64 0x3fe0000000000000) = z at *
  generalize polJ b 0 (Q.1 + Q.2) z = P at *
  obtain ⟨P0, hP0⟩ : ∃ P0, P0 = M * sm ja0 6 (val x ^ 2 / 4) + sm jb0 6 (val x ^ 2 / 4) := ⟨_, rfl⟩
  rw [← hP0] at eP hser
  have bP0 : |P0| ≤ M * (26 / 100) + 40 / 100 := by
    rw [hP0]
    refine (abs_add_le _ _).trans (add_le_add ?_ (bB.trans (by norm_num)))
    rw [abs_mul, abs_of_nonneg (by linarith only [M0] : 0 ≤ M)]
    exact mul_le_mul_of_nonneg_left (bA.trans (by norm_num)) (by linarith only [M0])
  clear hP0 bA bB hM em fm xM
  generalize val x ^ 2 / 4 = Z at *
  have big : (2000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have big9 : (2000 : ℝ) ≤ 2 ^ 900 := by norm_num
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have ti8 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have ti3 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have bS : 78 / 100 ≤ val Q.1 ∧ val Q.1 ≤ 712 := by
    have a := abs_le.1 eSR; have c := abs_le.1 bR
    norm_num at a c ⊢; constructor <;> linarith only [a.1, a.2, c.1, c.2, M0, M1]
  have az : |val z| ≤ 63 / 1000 := (abs_le_of_sub ez).trans (by rw [abs_of_nonneg Z0]; norm_num; linarith only [Z1])
  obtain ⟨fc, -, ec⟩ := op_add fS one_ok.1 (by rw [one_ok.2, abs_of_nonneg (by linarith only [bS.1])]; linarith only [bS.2, big])
  rw [one_ok.2] at ec
  generalize Q.1 + d64 0x3ff0000000000000 = c at *
  have zc : |val z * val c| ≤ 12 / 100 := by
    have zM : |val z| * M ≤ 508 / 10000 + M / 2 ^ 58 := by
      have := mul_le_mul_of_nonneg_right (abs_le_of_sub ez) (by linarith only [M0] : 0 ≤ M)
      rw [abs_of_nonneg Z0] at this; linarith only [this, ZM]
    have ac : |val c| ≤ (M + 1) * (1 + 1 / 2 ^ 8) := by
      have a := abs_le_of_sub ec; have d := abs_le.1 eSR; have e := abs_le.1 bR
      rw [abs_of_nonneg (by linarith only [bS.1] : 0 ≤ val Q.1 + 1)] at a
      generalize (1 : ℝ) / 2 ^ 1000 = η at *
      norm_num at a d e ti ⊢; linarith only [a, d.1, d.2, e.1, e.2, ti, M0, M1]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ac (abs_nonneg _)).trans ?_
    rw [show |val z| * ((M + 1) * (1 + 1 / 2 ^ 8)) = (|val z| * M + |val z|) * (1 + 1 / 2 ^ 8) by ring]
    norm_num at zM az ⊢; linarith only [zM, az, M1]
  have c64 : |val c| ≤ 2 ^ 64 := by
    have a := abs_le_of_sub ec
    rw [abs_of_nonneg (by linarith only [bS.1] : 0 ≤ val Q.1 + 1)] at a
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at a ti ⊢; linarith only [a, ti, bS.2]
  obtain ⟨fe, ee⟩ := mulE_abs b fz fc (az.trans (by norm_num)) c64 (zc.trans (by norm_num))
  obtain ⟨fq, -, eq⟩ := op_mul fz fc (zc.trans (by linarith only [big]))
  generalize mulE b z c (z * c) = e at *
  generalize z * c = q at *
  have bq := abs_le_of_sub eq
  have bq' : |val q| ≤ 13 / 100 := by
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num [-abs_mul] at bq zc ti ⊢; linarith only [bq, zc, ti]
  have nq : val (-q) = -val q := val_neg fq
  have aS : |val Q.1| = val Q.1 := abs_of_nonneg (by linarith only [bS.1])
  obtain ⟨fT, vT, ft, vt⟩ := Mathri.Pow.F64.Dd.f2sum fS (neg_fin fq) (by rw [nq, abs_neg, aS]; linarith only [bq', bS.1])
    (by rw [aS]; exact le_trans (ti.trans (by norm_num)) (bS.1.trans' (by norm_num : (1 : ℝ) / 2 ≤ 78 / 100))) (by rw [aS]; norm_num; linarith only [bS.2])
  have et := rerr (val Q.1 + val (-q))
  rw [← vT, abs_sub_comm, ← vt] at et
  rw [nq] at et vt
  generalize Q.1 + -q = T at *
  generalize -q - (T - Q.1) = t at *
  have bR' : |val Q.2| ≤ 1 := bR.trans (by norm_num; linarith only [M1])
  have bP : |val P| ≤ 200 := (abs_le_of_sub eP).trans (by norm_num; linarith only [bP0, M1])
  have zP : |val z * val P| ≤ 63 / 1000 * 200 := by rw [abs_mul]; exact mul_le_mul az bP (abs_nonneg _) (by norm_num)
  obtain ⟨fw, ew⟩ := ma_wide b fz fP (neg_fin fR) (zP.trans (by linarith only [big9])) (by rw [val_neg fR, abs_neg]; linarith only [bR', big9])
  rw [val_neg fR] at ew
  generalize ma b z P (-Q.2) = w at *
  have bw : |val w| ≤ 100 := by
    have a := abs_le_of_sub ew
    have d := abs_add_le (val z * val P) (-val Q.2)
    rw [abs_neg] at d
    generalize (1 : ℝ) / 2 ^ 998 = η at *
    norm_num [-abs_mul] at a zP ti8 ⊢; linarith only [a, d, zP, ti8, bR']
  have zw : |val z * val w| ≤ 63 / 1000 * 100 := by rw [abs_mul]; exact mul_le_mul az bw (abs_nonneg _) (by norm_num)
  obtain ⟨fv, ev⟩ := ma_wide b fz fw fR (zw.trans (by linarith only [big9])) (by linarith only [bR', big9])
  generalize ma b z w Q.2 = v at *
  have bv : |val v| ≤ 100 := by
    have a := abs_le_of_sub ev
    have d := abs_add_le (val z * val w) (val Q.2)
    generalize (1 : ℝ) / 2 ^ 998 = η at *
    norm_num [-abs_mul] at a zw ti8 ⊢; linarith only [a, d, zw, ti8, bR']
  have be : |val e| ≤ 1 := by
    have a := abs_le_of_sub ee
    rw [abs_sub_comm] at eq
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    generalize (1 : ℝ) / 2 ^ 300 = η' at *
    norm_num [-abs_mul] at a eq zc ti ti3 ⊢; linarith only [a, eq, zc, ti, ti3]
  have d1 := abs_sub (val v) (val e)
  obtain ⟨fu, -, eu⟩ := op_sub fv fe (d1.trans (by linarith only [bv, be, big]))
  generalize v - e = u at *
  have bt : |val t| ≤ 1 := by
    have d := abs_sub (val Q.1) (val q)
    rw [← sub_eq_add_neg] at et
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at et ti ⊢; linarith only [et, d, aS, bS.2, bq', ti]
  have bu : |val u| ≤ 200 := by
    have a := abs_le_of_sub eu
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at a ti ⊢; linarith only [a, d1, bv, be, ti]
  obtain ⟨fl, -, el⟩ := op_add ft fu ((abs_add_le _ _).trans (by linarith only [bt, bu, big]))
  generalize t + u = l at *
  rw [← sub_eq_add_neg] at et vt
  obtain ⟨r1, r2, r3, r4⟩ := real0 (η := 1 / 2 ^ 200) M0 M1 Z0 Z1 ZM le_rfl eSR bR ez bP0 (eP.trans (le_of_eq (by norm_num))) (ec.trans (add_le_add_right ti _))
    (ee.trans ti3) (eq.trans (add_le_add_right ti _)) (ew.trans (add_le_add_right ti8 _)) (ev.trans (add_le_add_right ti8 _)) (eu.trans (add_le_add_right ti _))
    (show val T + val t = val Q.1 - val q by linarith only [vt]) (et.trans (add_le_add_right ti _)) (el.trans (add_le_add_right ti _)) hser
  exact pi2_spec b fT fl rfl r3 (r4.trans (le_trans (by linarith only [M1, big9]) (show (1000 : ℝ) ≤ 2 ^ 460 by norm_num))) r1 r2 (by norm_num) (by norm_num)

end Mathri.Special.BesselJ.F64
