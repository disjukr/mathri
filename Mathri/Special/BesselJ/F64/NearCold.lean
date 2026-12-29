/-
The binary64 `Y₀` below `2^-1000` (`y0_tiny_spec`): with `X = 2^54·x`,

    -(π/2)·Y₀(x) = (gK + 54·log 2) - log X = S + R.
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

/-- `Y₀` for tiny `x`. -/
def y0T (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  let L := lnPair b W (x * d64 0x4350000000000000)
  let S := -L.1 + d64 0x4042c5df5f2d4af1
  pi2 b S ((d64 0x4042c5df5f2d4af1 - (S - -L.1)) - L.2)

private theorem k54 : Fin64 (d64 0x4350000000000000) ∧ val (d64 0x4350000000000000) = 2 ^ (54 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4350000000000000) (q := 2 ^ 54) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 0x4350000000000000) = _ from v]; norm_num⟩

/-- `gK + 54·log 2`. -/
private theorem kG54 : Fin64 (d64 0x4042c5df5f2d4af1) ∧ |val (d64 0x4042c5df5f2d4af1) - (gK + 54 * Real.log 2)| ≤ 1 / 2 ^ 47 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4042c5df5f2d4af1) (q := 5284112745974513 / 2 ^ 47) (by decide +kernel)
  have v : val (d64 0x4042c5df5f2d4af1) = 5284112745974513 / 2 ^ 47 := by rw [show val (d64 0x4042c5df5f2d4af1) = _ from v]; push_cast; ring
  refine ⟨f, ?_⟩
  obtain ⟨-, -, g, -, -, gl, -, -⟩ := BesselK.F64.gK_near
  obtain ⟨-, v1⟩ := of_decodes (w := BesselK.F64.wGH) (q := 4176873045757785 / 2 ^ 55) (by decide +kernel)
  have v1 : val (d64 BesselK.F64.wGH) = 4176873045757785 / 2 ^ 55 := by rw [show val (d64 BesselK.F64.wGH) = _ from v1]; push_cast; ring
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_256
  have e : (Mathri.Real.ln2N256 : ℝ) = 80260960185991308862233904206310070533990667611589946606122867505419956976171 := by
    unfold Mathri.Real.ln2N256; norm_num
  rw [e] at l1 l2
  rw [v1] at g
  have g1 := abs_le.1 g; have g2 := abs_le.1 gl
  rw [v, abs_le]
  norm_num at g1 g2 l1 l2 ⊢
  constructor <;> linarith only [g1.1, g1.2, g2.1, g2.2, l1, l2]

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

private theorem close0 {v : Binary64} {r : ℝ} (h : Fin64 v ∧ |val v - r| ≤ ulp r) : Close64 v r 0 := .inl ⟨h.1, by rw [zpow_zero, one_mul]; exact h.2⟩

/-- **`Y₀`.** -/
theorem y0_tiny_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x)
    (h1 : val x ≤ 2 ^ (-1000 : ℤ)) : Close64 (y0T b W x) (yR 0 (val x)) 0 := by
  have g0 := Mathri.Real.log2_gt
  have g1 := Mathri.Real.log2_lt
  have m := BesselK.F64.val_min fx h0
  have ex : (2 : ℝ) ^ (-1000 : ℤ) * 2 ^ (54 : ℤ) = 2 ^ (-946 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have em : (2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (54 : ℤ) = 2 ^ (-1020 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have q54 := two_zpow_pos 54
  have hX1 := (mul_le_mul_of_nonneg_right h1 q54.le).trans_eq ex
  have hX0 := em.symm.le.trans (mul_le_mul_of_nonneg_right m q54.le)
  obtain ⟨fX, vX⟩ := Mathri.Hypot.F64.scale_up fx h0.le k54.1 k54.2 (by norm_num) (hX1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have eL : Real.log (val (x * d64 0x4350000000000000)) = Real.log (val x) + 54 * Real.log 2 := by
    rw [vX, Real.log_mul h0.ne' q54.ne', Real.log_zpow]; push_cast; ring
  have L0 := Real.log_le_log (two_zpow_pos _) m
  have L1 := Real.log_le_log h0 h1
  rw [Real.log_zpow] at L0 L1
  push_cast at L0 L1
  have lneg : Real.log (val (x * d64 0x4350000000000000)) ≤ -600 := by rw [eL]; linarith only [L1, g0, g1]
  have lpos : -720 ≤ Real.log (val (x * d64 0x4350000000000000)) := by rw [eL]; linarith only [L0, g0, g1]
  have aL : |Real.log (val (x * d64 0x4350000000000000))| = -Real.log (val (x * d64 0x4350000000000000)) := abs_of_neg (by linarith only [lneg])
  obtain ⟨f1, f2, e, d⟩ := BesselK.F64.lnPair_near b hI fX (by rw [vX]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hX0)
    (by rw [aL]; norm_num; linarith only [lneg])
  rw [aL] at e d
  -- the series
  obtain ⟨gk0, gk1, -⟩ := BesselK.F64.gK_near
  have x100 : val x ≤ 1 / 2 ^ 100 := h1.trans (by
    rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have ks := y0_ser h0 (x100.trans (by norm_num))
  obtain ⟨M, hM⟩ : ∃ M, M = gK - Real.log (val x) := ⟨_, rfl⟩
  have M0 : 600 ≤ M ∧ M ≤ 800 := by constructor <;> linarith only [hM, L0, L1, g0, g1, gk0, gk1]
  have s1 : val x ^ 2 / 4 ≤ 1 / 2 ^ 202 := by
    have := pow_le_pow_left₀ h0.le x100 2
    norm_num at this ⊢; linarith only [this]
  have s0 : 0 ≤ val x ^ 2 / 4 := by positivity
  rw [← hM, abs_of_nonneg (by linarith only [M0.1] : 0 ≤ M)] at ks
  have ks' : |-(Real.pi / 2 * yR 0 (val x)) - M| ≤ 1 / 2 ^ 48 := by
    have pa : |sm ja0 6 (val x ^ 2 / 4)| ≤ 1 := by
      exact (BesselK.F64.sm_abs ja0 6 (r := 1 / 16) (c := 1) s0 (s1.trans (by norm_num)) (by decide +kernel)).trans (by norm_num)
    have pb : |sm jb0 6 (val x ^ 2 / 4)| ≤ 1 := by
      exact (BesselK.F64.sm_abs jb0 6 (r := 1 / 16) (c := 1) s0 (s1.trans (by norm_num)) (by decide +kernel)).trans (by norm_num)
    have pc : |M * sm ja0 6 (val x ^ 2 / 4) + sm jb0 6 (val x ^ 2 / 4)| ≤ 801 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by linarith only [M0.1] : 0 ≤ M)]
      have := mul_le_mul M0.2 pa (abs_nonneg _) (by norm_num); linarith only [this, pb]
    generalize M * sm ja0 6 (val x ^ 2 / 4) + sm jb0 6 (val x ^ 2 / 4) = P at *
    generalize -(Real.pi / 2 * yR 0 (val x)) = V at *
    generalize val x ^ 2 / 4 = z at *
    have t1 : |z * (M + 1)| ≤ 1 / 2 ^ 202 * 801 := by
      rw [abs_mul, abs_of_nonneg s0, abs_of_nonneg (by linarith only [M0.1])]; exact mul_le_mul s1 (by linarith only [M0.2]) (by linarith only [M0.1]) (by norm_num)
    have t2 : |z ^ 2 * P| ≤ (1 / 2 ^ 202) ^ 2 * 801 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ z ^ 2)]; exact mul_le_mul (pow_le_pow_left₀ s0 s1 2) pc (abs_nonneg _) (by positivity)
    have a := abs_le.1 ks; have b := abs_le.1 t1; have c := abs_le.1 t2
    rw [abs_le]; norm_num at a b c ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, M0.2]
  obtain ⟨fc, vc⟩ := kG54
  have M2 : M = gK + 54 * Real.log 2 - Real.log (val (x * d64 0x4350000000000000)) := by rw [eL, hM]; ring
  have G0 : 37 ≤ gK + 54 * Real.log 2 ∧ gK + 54 * Real.log 2 ≤ 39 := by constructor <;> linarith only [g0, g1, gk0, gk1]
  unfold y0T
  dsimp only
  generalize lnPair b W (x * d64 0x4350000000000000) = L at *
  generalize Real.log (val (x * d64 0x4350000000000000)) = ℓ at *
  generalize gK + 54 * Real.log 2 = G at *
  generalize d64 0x4042c5df5f2d4af1 = g at *
  clear L0 L1 hX0 hX1 ks eL aL m ex em x100 h1 vX fX hM g0 g1 gk0 gk1
  have a1 := abs_le.1 e; have a2 := abs_le.1 d; have a3 := abs_le.1 vc; have a4 := abs_le.1 ks'
  have nv : val (-L.1) = -val L.1 := val_neg f1
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have big : (2000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have bL : -val L.1 ≤ 750 ∧ 500 ≤ -val L.1 := by norm_num at a1 a2 ⊢; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, lneg, lpos]
  have bg : |val g| ≤ 40 := by rw [abs_le]; norm_num at a3 ⊢; constructor <;> linarith only [a3.1, a3.2, G0.1, G0.2]
  have aL : |val (-L.1)| = -val L.1 := by rw [nv]; exact abs_of_nonneg (by linarith only [bL.2])
  obtain ⟨fS, vS, fE, sE⟩ := Mathri.Pow.F64.Dd.f2sum (neg_fin f1) fc (by rw [aL]; linarith only [bg, bL.2]) (by rw [aL]; exact (ti.trans (by norm_num)).trans (show (1 : ℝ) ≤ _ by linarith only [bL.2]))
    (by rw [aL]; norm_num; linarith only [bL.1])
  have eS := rerr (val (-L.1) + val g)
  rw [← vS, abs_sub_comm, ← sE] at eS
  rw [nv] at sE eS
  generalize -L.1 + g = S at *
  generalize g - (S - -L.1) = E at *
  have bE : |val E| ≤ 1 / 2 ^ 40 := by
    have := abs_add_le (-val L.1) (val g)
    rw [abs_of_nonneg (by linarith only [bL.2] : 0 ≤ -val L.1)] at this
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at eS ti ⊢; linarith only [eS, this, ti, bL.1, bg]
  have d1 := abs_sub (val E) (val L.2)
  obtain ⟨fR, -, eR⟩ := op_sub fE f2 (d1.trans (by norm_num at bE d ⊢; linarith only [bE, d, big, lpos]))
  generalize E - L.2 = R at *
  have eR' : |val R - (val E - val L.2)| ≤ 1 / 2 ^ 53 := by
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at eR bE d ti ⊢; linarith only [eR, d1, bE, d, ti, lpos]
  have V0 : 599 ≤ -(Real.pi / 2 * yR 0 (val x)) ∧ -(Real.pi / 2 * yR 0 (val x)) ≤ 801 := by norm_num at a4 ⊢; constructor <;> linarith only [a4.1, a4.2, M0.1, M0.2]
  refine close0 (pi2_spec b fS fR rfl (by linarith only [V0.1]) (V0.2.trans (le_trans (by norm_num) (show (1000 : ℝ) ≤ 2 ^ 460 by norm_num))) (δ := 58 / 2 ^ 60) (lam := 1 / 128) ?_ ?_ (by norm_num) (by norm_num))
  · have a5 := abs_le.1 eR'
    rw [abs_le]; norm_num at a1 a3 a4 a5 ⊢
    constructor <;> linarith only [a1.1, a1.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, sE, M2, V0.1, lpos]
  · have := abs_le_of_sub eR'
    norm_num at this d1 bE d ⊢; linarith only [this, d1, bE, d, lpos, V0.1]

end Mathri.Special.BesselJ.F64
