/-
The binary64 `Y₁` below 1/2, with FMA (`b`) or without: with `M = gK - log x = S + R`, `h = x/2`, `z = h²` and the
polynomial `P` of `Mathri.Special.BesselJ.F64.NearPol`,

    -(π/2)·Y₁(x) = 1/x + h·(S + 1/2) + h·(z·P + R),

a sum of two doubles and a small rest, times `-2/π` (`y1_near_spec`).
-/
module

public import Mathri.Special.BesselJ.F64.NearPol
public import Mathri.Special.BesselJ.F64.NearPi
public import Mathri.Special.BesselK.F64.Near
import Mathri.Special.BesselJ.F64.NearR1
import Mathri.Special.BesselK.F64.NearErr
import Mathri.Special.BesselK.F64.NearOps
import Mathri.Special.BesselK.F64.Rcp
import Mathri.Special.BesselJ.F64.NearY0
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.TwoSum
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselK (gK)
open Mathri.Special.BesselK.F64 (sm)

set_option exponentiation.threshold 2000

/-- `Y₁`. -/
def y1N (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  let P := lgP b W x
  let h := x * d64 0x3fe0000000000000
  let z := h * h
  let y := BesselK.F64.rcp b x
  let g := h * (P.1 + d64 0x3fe0000000000000)
  let T := y.1 + g
  pi2 b T ((g - (T - y.1)) + ma b h (ma b z (polJ b 1 (P.1 + P.2) z) P.2) y.2)

/-- **Fast2Sum**: `b - (RN(a + b) - a)` is the error of the sum, for `|b| ≤ |a|`. -/
private theorem f2wide {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val b| ≤ |val a|)
    (ha : 1 / 2 ^ 1000 ≤ |val a|) (hA : |val a| ≤ 2 ^ 500) :
    Fin64 (a + b) ∧ val (a + b) = Model.roundAt fmt (val a + val b) ∧ Fin64 (b - ((a + b) - a)) ∧
      val (b - ((a + b) - a)) = val a + val b - val (a + b) := by
  have hbig : (2 : ℝ) ^ 500 * 16 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hs := abs_add_le (val a) (val b)
  have fs := add_fin fa fb (by linarith only [hs, h, hA, hbig])
  have vs := add_val fs
  have err := weaken_η (roundAt_err (val a + val b))
  rw [← vs] at err
  have bs := abs_le_of_sub err
  have g1 : OnGrid (val (a + b) - val a) := by
    have := onGrid_neg (f2s_first_onGrid .nearest (onGrid_val fa) (onGrid_val fb) h (by
      rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by
        rw [zpow_neg, one_div]; norm_cast]
      exact ha))
    rw [neg_sub] at this
    rw [vs]; exact this
  have hd := abs_sub (val (a + b)) (val a)
  have fd := sub_fin fs fa (by linarith only [hd, bs, hs, h, hA, hbig])
  have vd := sub_exact fd g1
  have g2 : OnGrid (val b - val ((a + b) - a)) := by
    rw [vd, vs, show val b - (Model.roundAt fmt (val a + val b) - val a) =
      val a + val b - Model.roundAt fmt (val a + val b) by ring]
    exact add_err_onGrid (onGrid_val fa) (onGrid_val fb)
  have fe := sub_fin fb fd (by
    rw [vd]
    have := abs_sub (val b) (val (a + b) - val a)
    linarith only [this, hd, bs, hs, h, hA, hbig])
  exact ⟨fs, vs, fe, by rw [sub_exact fe g2, vd]; ring⟩

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- **`Y₁` below 1/2.** -/
theorem y1_near_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 449 ≤ val x)
    (h1 : val x ≤ 1 / 2) : Fin64 (y1N b W x) ∧ |val (y1N b W x) - yR 1 (val x)| ≤ ulp (yR 1 (val x)) := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have e449 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 449 := by
    rw [show (1 : ℝ) / 2 ^ 449 = 2 ^ (-449 : ℤ) by rw [zpow_neg, one_div]; norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g0, g1, -⟩ := BesselK.F64.gK_near
  obtain ⟨M, hM⟩ : ∃ M, M = gK - Real.log (val x) := ⟨_, rfl⟩
  obtain ⟨fS, fR, eSR, bR, fm, em, M0, M1⟩ := lgP_spec b hI fx ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (e449.trans h0)) h1 hM
  obtain ⟨-, xM⟩ := m_half x0 h1 g0 g1
  have hser := y1_ser x0 h1
  obtain ⟨fh, vh, fz, -, ez⟩ := sq_quarter fx (e449.trans h0) h1
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / val x := ⟨_, rfl⟩
  obtain ⟨fy, fr, -, -, hr, hy⟩ := BesselK.F64.rcp_spec b fx h0 (h1.trans (by norm_num)) hX
  have Xb : X ≤ 2 ^ 449 := by
    rw [hX, div_le_iff₀ x0]; rw [div_le_iff₀ (by positivity)] at h0; linarith only [h0]
  have X1 : 4 - 8 * (val x / 2) ≤ X := by
    rw [hX, le_div_iff₀ x0]
    have := mul_self_nonneg (2 * val x - 1); linarith only [this]
  rw [← hM, ← hX] at hser
  rw [← hM] at xM
  have Z1 : val x ^ 2 / 4 ≤ 1 / 16 := by have := pow_le_pow_left₀ x0.le h1 2; norm_num at this ⊢; linarith only [this]
  have Z0 : 0 ≤ val x ^ 2 / 4 := by positivity
  have ZM : val x ^ 2 / 4 * M ≤ 507 / 10000 := by
    have a := mul_le_mul_of_nonneg_left xM x0.le
    have c := mul_nonneg (by linarith only [h1] : 0 ≤ 1 / 2 - val x) (by linarith only [h1] : 0 ≤ 405 / 1000 - 19 / 100 * val x)
    linarith only [a, c]
  obtain ⟨fP, eP, bA, bB⟩ := polJ_spec b (n := 1) le_rfl fz Z0 Z1 ez fm (by linarith only [M0]) (by linarith only [M1]) em
  simp only [sJA, sJB, eJ, aJ, bJ'] at eP bA bB
  rw [abs_of_nonneg (by linarith only [M0] : 0 ≤ M)] at hser
  unfold y1N
  dsimp only
  generalize lgP b W x = Q at *
  generalize x * d64 0x3fe0000000000000 = h at *
  generalize h * h = z at *
  generalize BesselK.F64.rcp b x = y at *
  generalize polJ b 1 (Q.1 + Q.2) z = P at *
  obtain ⟨P0, hP0⟩ : ∃ P0, P0 = M * sm ja1 7 (val x ^ 2 / 4) + sm jb1 7 (val x ^ 2 / 4) := ⟨_, rfl⟩
  rw [← hP0] at eP hser
  have bP0 : |P0| ≤ M * (55 / 100) + 70 / 100 := by
    rw [hP0]
    refine (abs_add_le _ _).trans (add_le_add ?_ (bB.trans (by norm_num)))
    rw [abs_mul, abs_of_nonneg (by linarith only [M0] : 0 ≤ M)]
    exact mul_le_mul_of_nonneg_left (bA.trans (by norm_num)) (by linarith only [M0])
  clear hP0 bA bB em fm hM hX
  generalize val x ^ 2 / 4 = Z at *
  have hM' : val x / 2 * M ≤ 1 / 4 - 19 / 100 * (val x / 2) := by linarith only [xM]
  have hh0 : 0 < val x / 2 := by linarith only [x0]
  have hh1 : val x / 2 ≤ 1 / 4 := by linarith only [h1]
  rw [← vh] at hser hM' hh0 hh1 X1
  clear vh xM
  have big : (2000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have big9 : (2000 : ℝ) ≤ 2 ^ 900 := by norm_num
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have ti8 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have bS : 78 / 100 ≤ val Q.1 ∧ val Q.1 ≤ 712 := by
    have a := abs_le.1 eSR; have c := abs_le.1 bR
    norm_num at a c ⊢; constructor <;> linarith only [a.1, a.2, c.1, c.2, M0, M1]
  have az : |val z| ≤ 63 / 1000 := (abs_le_of_sub ez).trans (by rw [abs_of_nonneg Z0]; norm_num; linarith only [Z1])
  have ah : |val h| ≤ 1 / 4 := by rw [abs_of_pos hh0]; exact hh1
  have X2 : 2 ≤ X := by linarith only [X1, hh1]
  obtain ⟨fc, -, ec⟩ := op_add fS half_ok.1 (by rw [half_ok.2, abs_of_nonneg (by linarith only [bS.1])]; linarith only [bS.2, big])
  rw [half_ok.2] at ec
  generalize Q.1 + d64 0x3fe0000000000000 = c at *
  have ac : |val c| ≤ (M + 1 / 2) * (1 + 1 / 2 ^ 8) := by
    have a := abs_le_of_sub ec; have d := abs_le.1 eSR; have e := abs_le.1 bR
    rw [abs_of_nonneg (by linarith only [bS.1] : 0 ≤ val Q.1 + 1 / 2)] at a
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at a d e ti ⊢; linarith only [a, d.1, d.2, e.1, e.2, ti, M0, M1]
  have hc : |val h * val c| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hh0]
    refine (mul_le_mul_of_nonneg_left ac hh0.le).trans ?_
    norm_num; linarith only [hM', hh1, hh0]
  obtain ⟨fg, -, eg⟩ := op_mul fh fc (hc.trans (by linarith only [big]))
  generalize h * c = g at *
  have bg : |val g| ≤ 1 := by
    have := abs_le_of_sub eg
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num [-abs_mul] at this ti ⊢; linarith only [this, hc, ti]
  have by1 : 1 ≤ val y.1 ∧ val y.1 ≤ 2 * X := by
    have a := abs_le.1 hy; have b := abs_le.1 hr
    norm_num at a b ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, X2]
  have ay : |val y.1| = val y.1 := abs_of_nonneg (by linarith only [by1.1])
  have b5 : (2 : ℝ) ^ 449 * 4 ≤ 2 ^ 500 := by norm_num
  have b9 : (2 : ℝ) ^ 449 * 4 ≤ 2 ^ 900 := by norm_num
  have b10 : (2 : ℝ) ^ 449 * 4 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨fT, vT, ft, vt⟩ := f2wide fy fg (by rw [ay]; linarith only [bg, by1.1])
    (by rw [ay]; exact (ti.trans (by norm_num)).trans by1.1) (by rw [ay]; linarith only [by1.2, Xb, b5])
  have et := rerr (val y.1 + val g)
  rw [← vT, abs_sub_comm, ← vt] at et
  generalize y.1 + g = T at *
  generalize g - (T - y.1) = t at *
  have bR' : |val Q.2| ≤ 1 := bR.trans (by norm_num; linarith only [M1])
  have br : |val y.2| ≤ X := hr.trans (div_le_self (by linarith only [X2]) (one_le_pow₀ (by norm_num)))
  have bP : |val P| ≤ 500 := (abs_le_of_sub eP).trans (by norm_num; linarith only [bP0, M1])
  have zP : |val z * val P| ≤ 63 / 1000 * 500 := by rw [abs_mul]; exact mul_le_mul az bP (abs_nonneg _) (by norm_num)
  obtain ⟨fw, ew⟩ := ma_wide b fz fP fR (zP.trans (by linarith only [big9])) (by linarith only [bR', big9])
  generalize ma b z P Q.2 = w at *
  have bw : |val w| ≤ 100 := by
    have a := abs_le_of_sub ew
    have d := abs_add_le (val z * val P) (val Q.2)
    generalize (1 : ℝ) / 2 ^ 998 = η at *
    norm_num [-abs_mul] at a zP ti8 ⊢; linarith only [a, d, zP, ti8, bR']
  have zw : |val h * val w| ≤ 1 / 4 * 100 := by rw [abs_mul]; exact mul_le_mul ah bw (abs_nonneg _) (by norm_num)
  obtain ⟨fv, ev⟩ := ma_wide b fh fw fr (zw.trans (by linarith only [big9])) (by linarith only [br, b9, Xb, X2])
  generalize ma b h w y.2 = v at *
  have bv : |val v| ≤ 100 + 2 * X := by
    have a := abs_le_of_sub ev
    have d := abs_add_le (val h * val w) (val y.2)
    generalize (1 : ℝ) / 2 ^ 998 = η at *
    norm_num [-abs_mul] at a zw ti8 ⊢; linarith only [a, d, zw, ti8, br, X2]
  have bt : |val t| ≤ X := by
    have d := abs_add_le (val y.1) (val g)
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at et ti ⊢; linarith only [et, d, ay, by1.2, bg, ti, X2]
  obtain ⟨fl, -, el⟩ := op_add ft fv ((abs_add_le _ _).trans (by
    generalize (2 : ℝ) ^ 449 = B at *; generalize (2 : ℝ) ^ 1000 = B' at *; generalize (2 : ℝ) ^ 900 = B'' at *; linarith only [bt, bv, big, b10, Xb]))
  generalize t + v = l at *
  obtain ⟨r1, r2, r3, r4⟩ := real1 (η := 1 / 2 ^ 200) M0 M1 Z0 Z1 ZM hh0 hh1 hM' X1 le_rfl eSR bR ez bP0 (eP.trans (le_of_eq (by norm_num)))
    (ec.trans (add_le_add_right ti _)) (eg.trans (add_le_add_right ti _)) hr hy (ew.trans (add_le_add_right ti8 _)) (ev.trans (add_le_add_right ti8 _))
    (show val T + val t = val y.1 + val g by linarith only [vt]) (et.trans (add_le_add_right ti _)) (el.trans (add_le_add_right ti _)) hser
  exact pi2_spec b fT fl rfl r3 (r4.trans (show X + 1 ≤ 2 ^ 460 by
    have : (2 : ℝ) ^ 449 * 4 ≤ 2 ^ 460 := by norm_num
    linarith only [this, Xb, X2])) r1 r2 (by norm_num) (by norm_num)

end Mathri.Special.BesselJ.F64
