/-
The binary64 `Y₁` below `2^-449` (`y1_tiny_spec`), `-(2/π)/x` by a quotient and its residual, scaled by `2^600`.
-/
module

public import Mathri.Special.BesselJ.F64.NearPi
public import Mathri.Special.BesselK.F64.Near
public import Mathri.F64.Result
public import Mathri.Special.BesselJ.Real
import Mathri.Special.BesselJ.F64.NearSer
import Mathri.Special.BesselK.F64.NearErr
import Mathri.Special.BesselK.F64.NearOps
import Mathri.Special.BesselK.F64.Low
import Mathri.Special.BesselI.F64.Root
import Mathri.Special.F64.ExpTimes
import Mathri.Pow.F64.CR.DdMul
import Mathri.Hypot.F64.CR.Clamp
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselK (gK)
open Mathri.Special.BesselK.F64 (sm)

set_option exponentiation.threshold 2000

/-- `Y₁` for tiny `x`. -/
def y1T (b : Bool) (x : Binary64) : Binary64 :=
  let X := x * d64 0x6570000000000000
  let y := d64 0x3fe45f306dc9c883 / X
  let r := (rsE b X y (d64 0x3fe45f306dc9c883) + d64 0xbc86b01ec5417056) / X;
  -((y + r) * d64 0x6570000000000000)

private theorem k600 : Fin64 (d64 0x6570000000000000) ∧ val (d64 0x6570000000000000) = 2 ^ (600 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x6570000000000000) (q := 2 ^ 600) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 0x6570000000000000) = _ from v]; push_cast; norm_cast⟩

/-- Negation keeps `Close64` (for a positive target). -/
private theorem close64_negz {z : Binary64} {F : ℝ} (hF : 0 < F) (h : Close64 z F 0) :
    Close64 (-z) (-F) 0 := by
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨neg_fin hf, ?_⟩
    rw [val_neg hf, ulp_neg, show -val z - -F = -(val z - F) by ring, abs_neg]
    exact hb
  · refine Or.inr ⟨?_, by rw [abs_neg, ulp_neg]; exact hb⟩
    rw [hi]
    unfold infOf64
    rw [ite_eq_right (not_lt.2 hF.le), ite_eq_left (by linarith only [hF])]
    decide +kernel

/-- `-(2/π)/x`, within `2^-100` of `Y₁`. -/
private theorem y1_inv {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2 ^ 449) : |-(yR 1 x) - 2 / Real.pi / x| ≤ 1 / 2 ^ 100 * (2 / Real.pi / x) := by
  have h2 : x ≤ 1 / 2 := h1.trans (one_div_le_one_div_of_le (by norm_num) (by norm_num))
  have ks := y1_ser h0 h2
  obtain ⟨g0, g1, -⟩ := BesselK.F64.gK_near
  obtain ⟨m0, m1⟩ := m_half h0 h2 g0 g1
  have s0 : 0 ≤ x ^ 2 / 4 := by positivity
  have s1 : x ^ 2 / 4 ≤ 1 / 16 := by have := pow_le_pow_left₀ h0.le h2 2; norm_num at this ⊢; linarith only [this]
  rw [abs_of_nonneg (by linarith only [m0] : 0 ≤ gK - Real.log x)] at ks
  generalize gK - Real.log x = M at *
  have pa : |sm ja1 7 (x ^ 2 / 4)| ≤ 1 := by
    exact (BesselK.F64.sm_abs ja1 7 (r := 1 / 16) (c := 1) s0 (s1.trans (by norm_num)) (by decide +kernel)).trans (by norm_num)
  have pb : |sm jb1 7 (x ^ 2 / 4)| ≤ 1 := by
    exact (BesselK.F64.sm_abs jb1 7 (r := 1 / 16) (c := 1) s0 (s1.trans (by norm_num)) (by decide +kernel)).trans (by norm_num)
  have pc : |M * sm ja1 7 (x ^ 2 / 4) + sm jb1 7 (x ^ 2 / 4)| ≤ M + 1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ pb)
    rw [abs_mul, abs_of_nonneg (by linarith only [m0] : 0 ≤ M)]
    exact mul_le_of_le_one_right (by linarith only [m0]) pa
  generalize M * sm ja1 7 (x ^ 2 / 4) + sm jb1 7 (x ^ 2 / 4) = P at *
  have pd : |x ^ 2 / 4 * P| ≤ M + 1 := by
    rw [abs_mul, abs_of_nonneg s0]
    refine (mul_le_mul s1 pc (abs_nonneg _) (by norm_num)).trans ?_
    linarith only [m0]
  generalize x ^ 2 / 4 * P = P' at *
  have pe : |x / 2 * (M + 1 / 2 + P')| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [h0] : 0 ≤ x / 2)]
    have a : |M + 1 / 2 + P'| ≤ 2 * M + 3 / 2 := by have := abs_le.1 pd; rw [abs_le]; constructor <;> linarith only [this.1, this.2, m0]
    refine (mul_le_mul_of_nonneg_left a (by linarith only [h0])).trans ?_
    linarith only [m1, h2, h0]
  have pf : x / 2 * (M / 2 ^ 61 + 1 / 2 ^ 60) ≤ 1 := by norm_num; linarith only [m1, h2, h0]
  have key : |-(Real.pi / 2 * yR 1 x) - 1 / x| ≤ 2 := by
    have a := abs_le.1 ks; have b := abs_le.1 pe
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, pf]
  have X0 : 2 ^ 449 ≤ 1 / x := by
    rw [le_div_iff₀ h0]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 449)
    rwa [mul_one_div_cancel (by positivity)] at this
  have big : (2 : ℝ) ^ 101 ≤ 2 ^ 449 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have π0 := Real.pi_pos
  have k0 : 0 < 2 / Real.pi := by positivity
  rw [show -(yR 1 x) - 2 / Real.pi / x = 2 / Real.pi * (-(Real.pi / 2 * yR 1 x) - 1 / x) by field_simp, abs_mul, abs_of_pos k0,
    show 1 / 2 ^ 100 * (2 / Real.pi / x) = 2 / Real.pi * (1 / 2 ^ 100 * (1 / x)) by ring]
  refine mul_le_mul_of_nonneg_left (key.trans ?_) k0.le
  generalize (2 : ℝ) ^ 449 = B at *
  generalize 1 / x = X at *
  norm_num at big ⊢; linarith only [big, X0]

/-- **`Y₁`.** -/
theorem y1_tiny_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 1 / 2 ^ 449) : Close64 (y1T b x) (yR 1 (val x)) 0 := by
  have hinv := y1_inv h0 h1
  have m := BesselK.F64.val_min fx h0
  have e449 : (1 : ℝ) / 2 ^ 449 = 2 ^ (-449 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
  rw [e449] at h1
  have ex : (2 : ℝ) ^ (-449 : ℤ) * 2 ^ (600 : ℤ) = 2 ^ (151 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have em : (2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (600 : ℤ) = 2 ^ (-474 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have q6 := two_zpow_pos 600
  have hX1 := (mul_le_mul_of_nonneg_right h1 q6.le).trans_eq ex
  have hX0 := em.symm.le.trans (mul_le_mul_of_nonneg_right m q6.le)
  obtain ⟨fX, vX⟩ := Mathri.Hypot.F64.scale_up fx h0.le k600.1 k600.2 (by norm_num) (hX1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [← vX] at hX0 hX1
  have X0 : 0 < val (x * d64 0x6570000000000000) := (two_zpow_pos _).trans_le hX0
  have eσ : 2 / Real.pi / val x = 2 / Real.pi / val (x * d64 0x6570000000000000) * 2 ^ (600 : ℤ) := by rw [vX]; field_simp
  obtain ⟨fh', fg', k, a0, a1, gg⟩ := kT
  obtain ⟨fh, vh⟩ := of_decodes (w := 0x3fe45f306dc9c883) (q := (0x145f306dc9c883 / 2 ^ 53 : ℚ)) (by decide +kernel)
  obtain ⟨fg, vg⟩ := of_decodes (w := 0xbc86b01ec5417056) (q := (-0x16b01ec5417056 / 2 ^ 107 : ℚ)) (by decide +kernel)
  have vh : val (d64 0x3fe45f306dc9c883) = ((0x145f306dc9c883 / 2 ^ 53 : ℚ) : ℝ) := vh
  have vg : val (d64 0xbc86b01ec5417056) = ((-0x16b01ec5417056 / 2 ^ 107 : ℚ) : ℝ) := vg
  have vh' : val (d64 wTH) = -val (d64 0x3fe45f306dc9c883) := by
    rw [vh, show val (d64 wTH) = _ from (of_decodes (w := wTH) (q := (-0x145f306dc9c883 / 2 ^ 53 : ℚ)) (by decide +kernel)).2]; push_cast; ring
  have vg' : val (d64 wTL) = -val (d64 0xbc86b01ec5417056) := by
    rw [vg, show val (d64 wTL) = _ from (of_decodes (w := wTL) (q := (0x16b01ec5417056 / 2 ^ 107 : ℚ)) (by decide +kernel)).2]; push_cast; ring
  have T0 : 63 / 100 ≤ val (d64 0x3fe45f306dc9c883) ∧ val (d64 0x3fe45f306dc9c883) ≤ 64 / 100 := by rw [vh]; push_cast; constructor <;> norm_num
  rw [vh', vg'] at k
  rw [vg', abs_neg] at gg
  clear vh vg vh' vg' a0 a1
  unfold y1T
  dsimp only
  generalize x * d64 0x6570000000000000 = X at *
  change Fin64 (d64 0x3fe45f306dc9c883) at fh
  change Fin64 (d64 0xbc86b01ec5417056) at fg
  generalize d64 0x3fe45f306dc9c883 = T at *
  generalize d64 0xbc86b01ec5417056 = g at *
  have zl : ∀ {a b : ℤ}, a ≤ b → (2 : ℝ) ^ a ≤ 2 ^ b := fun h => zpow_le_zpow_right₀ (by norm_num) h
  have iX1 : 1 / val X ≤ 2 ^ (474 : ℤ) := by
    refine (one_div_le_one_div_of_le (two_zpow_pos _) hX0).trans (le_of_eq ?_)
    rw [one_div, ← zpow_neg]; norm_num
  have iX0 : 2 ^ (-151 : ℤ) ≤ 1 / val X := by
    refine le_trans (le_of_eq ?_) (one_div_le_one_div_of_le X0 hX1)
    rw [one_div, ← zpow_neg]
  have iX : 0 < 1 / val X := by positivity
  have XX : val X * (1 / val X) = 1 := mul_one_div_cancel X0.ne'
  have tX : val X * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 200 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (mul_le_mul_of_nonneg_right hX1 (by positivity)).trans ?_
    rw [show (2 : ℝ) ^ (151 : ℤ) = 2 ^ 151 by norm_cast, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have dv : ∀ {c : Binary64}, Fin64 c → |val c| ≤ 1 → Fin64 (c / X) ∧ |val X * val (c / X) - val c| ≤ 1 / 2 ^ 53 * |val c| + 1 / 2 ^ 200 ∧
      val (c / X) = Model.roundAt fmt (val c / val X) := fun {c} fc hc => by
    have b : |val c / val X| ≤ 2 ^ (474 : ℤ) := by
      rw [abs_div, abs_of_pos X0, div_eq_mul_one_div]
      exact (mul_le_mul hc iX1 iX.le (by norm_num)).trans (le_of_eq (one_mul _))
    have f := div_fin fc fX X0.ne' (b.trans (zl (by norm_num)))
    have v := div_val fX f
    refine ⟨f, ?_, v⟩
    have r := rerr (val c / val X)
    rw [← v] at r
    have := mul_le_mul_of_nonneg_left r X0.le
    rw [← abs_of_pos X0, ← abs_mul, abs_of_pos X0, mul_sub, mul_div_cancel₀ _ X0.ne', abs_div, abs_of_pos X0,
      show val X * (1 / 2 ^ 53 * (|val c| / val X) + 1 / 2 ^ 1000) = 1 / 2 ^ 53 * |val c| * (val X * (1 / val X)) + val X * (1 / 2 ^ 1000) by ring, XX, mul_one] at this
    exact this.trans (by linarith only [tX])
  have aT : |val T| = val T := abs_of_nonneg (by linarith only [T0.1])
  obtain ⟨fy, ey, vy⟩ := dv fh (by rw [aT]; linarith only [T0.2])
  rw [aT] at ey
  generalize T / X = y at *
  have ay : 1 / val X * (1 / 2) ≤ |val y| ∧ |val y| ≤ 1 / val X := by
    have a := abs_le.1 ey
    have e : val y = 1 / val X * (val X * val y) := by rw [← mul_assoc, mul_comm (1 / val X), XX, one_mul]
    have w0 : 1 / 2 ≤ val X * val y ∧ val X * val y ≤ 1 := by norm_num at a ⊢; constructor <;> linarith only [a.1, a.2, T0.1, T0.2]
    rw [abs_of_nonneg (by rw [e]; exact mul_nonneg iX.le (by linarith only [w0.1]))]
    have h1 := mul_le_mul_of_nonneg_left w0.1 iX.le
    have h2 := mul_le_mul_of_nonneg_left w0.2 iX.le
    rw [← e] at h1 h2
    exact ⟨h1, by linarith only [h2]⟩
  obtain ⟨fd, ed⟩ := rsE_spec b fX fy fh (by rw [abs_of_pos X0]; exact (zl (by norm_num)).trans hX0) (by rw [abs_of_pos X0]; exact hX1.trans (zl (by norm_num)))
    (le_trans (by
      have := mul_le_mul_of_nonneg_right iX0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine le_trans ?_ this
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; exact zl (by norm_num)) ay.1)
    (ay.2.trans (iX1.trans (zl (by norm_num)))) (le_trans (one_div_le_one_div_of_le (by norm_num) (show (2 : ℝ) ≤ 2 ^ 500 from le_self_pow₀ (by norm_num) (by norm_num))) (by linarith only [T0.1]))
    (by exact (show val T ≤ 1 by linarith only [T0.2]).trans (one_le_pow₀ (by norm_num))) (by rw [abs_sub_comm]; refine ey.trans ?_; norm_num; linarith only [T0.1])
  generalize rsE b X y T = d at *
  have ad : |val d| ≤ 1 / 2 ^ 52 := by
    have a := abs_le_of_sub ed
    rw [abs_sub_comm] at ey
    norm_num at a ey ⊢; linarith only [a, ey, T0.2]
  have big : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have dg := abs_add_le (val d) (val g)
  obtain ⟨fs, -, es⟩ := op_add fd fg (dg.trans (le_trans (by norm_num at ad gg ⊢; linarith only [ad, gg]) big))
  generalize d + g = s at *
  have es' : |val s - (val d + val g)| ≤ 1 / 2 ^ 100 := by
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at es ad gg ti ⊢; linarith only [es, dg, ad, gg, ti]
  have as : |val s| ≤ 1 / 2 ^ 51 := by
    have := abs_le_of_sub es'
    norm_num at this ad gg ⊢; linarith only [this, dg, ad, gg]
  obtain ⟨fr, er, vr⟩ := dv fs (as.trans (by norm_num))
  generalize s / X = r at *
  -- the sum, times `X`
  have W0 : |val X * (val y + val r) - 2 / Real.pi| ≤ 1 / 2 ^ 85 := by
    rw [show val X * (val y + val r) - 2 / Real.pi = (val X * val r - val s) + (val s - (val d + val g)) + (val d - (val T - val X * val y)) -
      (-val T + -val g + 2 / Real.pi) by ring]
    have a1 := abs_le.1 er; have a2 := abs_le.1 es'; have a3 := abs_le.1 ed; have a4 := abs_le.1 k
    rw [abs_le]; norm_num at a1 a2 a3 a4 as ⊢
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, as, T0.2]
  have K0 : 62 / 100 ≤ 2 / Real.pi ∧ 2 / Real.pi ≤ 65 / 100 := by
    have a := abs_le.1 k; have b := abs_le.1 gg
    norm_num at a b ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, T0.1, T0.2]
  generalize 2 / Real.pi = K at *
  have z0 : |val y + val r - K / val X| ≤ 1 / 2 ^ 84 * (K / val X) := by
    have := mul_le_mul_of_nonneg_left W0 iX.le
    rw [← abs_of_pos iX, ← abs_mul, abs_of_pos iX, mul_sub, ← mul_assoc, mul_comm (1 / val X) (val X), XX, one_mul, one_div_mul_eq_div] at this
    refine this.trans ?_
    rw [show 1 / 2 ^ 84 * (K / val X) = 1 / val X * (K / 2 ^ 84) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num; linarith only [K0.1]) iX.le
  have S0 : 2 ^ (-153 : ℤ) ≤ K / val X := by
    rw [div_eq_mul_one_div]
    refine le_trans (le_of_eq ?_) (mul_le_mul (show 1 / 4 ≤ K by linarith only [K0.1]) iX0 (two_zpow_pos _).le (by linarith only [K0.1]))
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  have S1 : K / val X ≤ 2 ^ (474 : ℤ) := by
    rw [div_eq_mul_one_div]; exact (mul_le_mul (show K ≤ 1 by linarith only [K0.2]) iX1 iX.le (by norm_num)).trans (le_of_eq (one_mul _))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = -(yR 1 (val x)) / 2 ^ (600 : ℤ) := ⟨_, rfl⟩
  have eY : -(yR 1 (val x)) = σ * 2 ^ (600 : ℤ) := by rw [hσ, div_mul_cancel₀ _ q6.ne']
  rw [eY, eσ, ← sub_mul, abs_mul, abs_of_pos q6, ← mul_assoc] at hinv
  have hinv := le_of_mul_le_mul_right hinv q6
  generalize K / val X = N at *
  have N0 : 0 < N := (two_zpow_pos _).trans_le S0
  have c1 := abs_le.1 hinv; have c2 := abs_le.1 z0
  have σ0 : N / 2 ≤ σ := by norm_num at c1 ⊢; linarith only [c1.1, N0]
  have zz : |val y + val r| ≤ 2 ^ (1000 : ℤ) := by
    refine le_trans ?_ (zl (by norm_num : (475 : ℤ) ≤ 1000))
    rw [show (475 : ℤ) = 474 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one, abs_le]
    norm_num at c2 ⊢; constructor <;> linarith only [c2.1, c2.2, S1, N0]
  have fz := add_fin fy fr (zz.trans (zl (by norm_num)))
  have bk := back_spec (k := 600) (σ := σ) fz k600.1 k600.2 (add_val fz) (le_trans (by
      refine le_trans (zl (by norm_num : (-900 : ℤ) ≤ -154)) (le_of_eq ?_)
      rw [show (-154 : ℤ) = -153 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num) ((div_le_div_of_nonneg_right S0 (by norm_num : (0 : ℝ) ≤ 2)).trans σ0))
    (by rw [abs_le]; norm_num at c1 c2 ⊢; constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, σ0, N0])
  have σ1 : 0 < σ := by linarith only [σ0, N0]
  have := close64_negz (mul_pos σ1 q6) bk
  rwa [← eY, neg_neg] at this

end Mathri.Special.BesselJ.F64
