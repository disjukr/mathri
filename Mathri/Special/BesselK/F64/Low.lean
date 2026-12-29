/-
`K_n(x)` below the main paths (`lowK`): subnormal `x` for `K₀` and `K₁`, `x < 2^-449` for `K₂`, with the results beyond the
finite numbers; and above them, `K_n(x) ≤ 2^-1074` from 745 on (`kR_tiny`).
-/
module

public import Mathri.Special.BesselK.F64.NearMain
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Tight
import Mathri.F64.TwoSum
import Mathri.F64.Word
import Mathri.Hypot.F64.CR.Clamp
import Mathri.Special.BesselK.Const
import Mathri.Real.Log2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Log2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Beta.F64
  Mathri.Special.BesselI.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (wOne ofW wInf)
open Mathri.Special.BesselIn.F64 (kO k0 k64)

set_option exponentiation.threshold 2000

private theorem k54 : Fin64 (d64 w54) ∧ val (d64 w54) = 2 ^ (54 : ℤ) := k64 _ (q := 2 ^ 54) (by decide +kernel) (by push_cast; norm_num)
private theorem k400 : Fin64 (d64 w400) ∧ val (d64 w400) = 2 ^ (400 : ℤ) := k64 _ (q := 2 ^ 400) (by decide +kernel) (by push_cast; norm_cast)
private theorem k800 : Fin64 (d64 w800) ∧ val (d64 w800) = 2 ^ (800 : ℤ) := k64 _ (q := 2 ^ 800) (by decide +kernel) (by push_cast; norm_cast)

/-- `gK + 54·log 2`. -/
private theorem kG54 : Fin64 (d64 wG54) ∧ |val (d64 wG54) - (gK + 54 * Real.log 2)| ≤ 1 / 2 ^ 47 := by
  obtain ⟨f, v⟩ := of_decodes (w := wG54) (q := 5284112745974513 / 2 ^ 47) (by decide +kernel)
  have v : val (d64 wG54) = 5284112745974513 / 2 ^ 47 := by rw [show val (d64 wG54) = _ from v]; push_cast; ring
  refine ⟨f, ?_⟩
  obtain ⟨-, -, g, -, -, gl, -, -⟩ := gK_near
  obtain ⟨-, v1⟩ := of_decodes (w := wGH) (q := 4176873045757785 / 2 ^ 55) (by decide +kernel)
  have v1 : val (d64 wGH) = 4176873045757785 / 2 ^ 55 := by rw [show val (d64 wGH) = _ from v1]; push_cast; ring
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_256
  have e : (Mathri.Real.ln2N256 : ℝ) = 80260960185991308862233904206310070533990667611589946606122867505419956976171 := by
    unfold Mathri.Real.ln2N256; norm_num
  rw [e] at l1 l2
  rw [v1] at g
  have g1 := abs_le.1 g; have g2 := abs_le.1 gl
  rw [v, abs_le]
  norm_num at g1 g2 l1 l2 ⊢
  constructor <;> linarith only [g1.1, g1.2, g2.1, g2.2, l1, l2]

/-- The least positive number. -/
theorem val_min {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) : (2 : ℝ) ^ (-1074 : ℤ) ≤ val x := by
  obtain ⟨m, e, h, -, he⟩ := onGrid_val fx
  have p := two_zpow_pos e
  rw [h] at h0 ⊢
  have m0 : 0 < m := by exact_mod_cast (pos_iff_pos_of_mul_pos h0).2 p
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left p.le m1)

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- **`K₀` at subnormal `x`.** -/
theorem low0 (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x)
    (h1 : val x ≤ 2 ^ (-1022 : ℤ)) {r : ℝ} (hr : |r - kR 0 (val x)| ≤ 1 / 2 ^ 60) :
    Close64 (d64 wG54 - (lnPair b W (x * d64 w54)).2 - (lnPair b W (x * d64 w54)).1) r 0 := by
  have g0 := Mathri.Real.log2_gt
  have g1 := Mathri.Real.log2_lt
  have m := val_min fx h0
  have ex : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ (54 : ℤ) = 2 ^ (-968 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have em : (2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (54 : ℤ) = 2 ^ (-1020 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have q54 := two_zpow_pos 54
  have hX1 := (mul_le_mul_of_nonneg_right h1 q54.le).trans_eq ex
  have hX0 := em.symm.le.trans (mul_le_mul_of_nonneg_right m q54.le)
  obtain ⟨fX, vX⟩ := Mathri.Hypot.F64.scale_up fx h0.le k54.1 k54.2 (by norm_num) (hX1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have eL : Real.log (val (x * d64 w54)) = Real.log (val x) + 54 * Real.log 2 := by
    rw [vX, Real.log_mul h0.ne' q54.ne', Real.log_zpow]; push_cast; ring
  have L0 := Real.log_le_log (two_zpow_pos _) m
  have L1 := Real.log_le_log h0 h1
  rw [Real.log_zpow] at L0 L1
  push_cast at L0 L1
  have lneg : Real.log (val (x * d64 w54)) ≤ -600 := by rw [eL]; linarith only [L1, g0, g1]
  have lpos : -720 ≤ Real.log (val (x * d64 w54)) := by rw [eL]; linarith only [L0, g0, g1]
  have aL : |Real.log (val (x * d64 w54))| = -Real.log (val (x * d64 w54)) := abs_of_neg (by linarith only [lneg])
  obtain ⟨f1, f2, e, d⟩ := lnPair_near b hI fX (by rw [vX]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hX0)
    (by rw [aL]; norm_num; linarith only [lneg])
  rw [aL] at e d
  -- the series
  obtain ⟨gk0, gk1, -⟩ := gK_near
  have x100 : val x ≤ 1 / 2 ^ 100 := h1.trans (by
    rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have s1 : val x ^ 2 ≤ 1 / 2 ^ 200 := (pow_le_pow_left₀ h0.le x100 2).trans (by norm_num)
  have ks := k0_ser (N := 1) h0 one_pos (by norm_num at s1 ⊢; linarith only [s1])
  rw [show sm a0 1 (val x ^ 2) = 1 by simp [sm, a0, icQ], show sm b0 1 (val x ^ 2) = 0 by simp [sm, b0, hQ]] at ks
  obtain ⟨t0, t1⟩ := tl_le (N := 1) (t := 1 / 2 ^ 100) (sq_nonneg (val x)) s1 (by norm_num [Nat.factorial])
  have mb : |Real.log (val x) - gK| ≤ 800 := by rw [abs_le]; constructor <;> linarith only [L0, L1, g0, g1, gk0, gk1]
  have ks' : |kR 0 (val x) - (gK - Real.log (val x))| ≤ 1 / 2 ^ 80 := by
    rw [show gK - Real.log (val x) = -(Real.log (val x) - gK) * 1 + 0 by ring]
    refine ks.trans ((mul_le_mul (add_le_add_left mb _) (mul_le_mul_of_nonneg_left t1 (by norm_num)) (by positivity) (by positivity)).trans ?_)
    norm_num
  rw [show gK - Real.log (val x) = gK + 54 * Real.log 2 - Real.log (val (x * d64 w54)) by rw [eL]; ring] at ks'
  obtain ⟨fc, vc⟩ := kG54
  have c0 : |val (d64 wG54)| ≤ 40 := by
    have := abs_le.1 vc
    rw [abs_le]; norm_num at this ⊢; constructor <;> linarith only [this.1, this.2, g0, g1, gk0, gk1]
  have G0 : 37 ≤ gK + 54 * Real.log 2 := by linarith only [g0, gk0]
  set H := (lnPair b W (x * d64 w54)).1
  set l := (lnPair b W (x * d64 w54)).2
  generalize Real.log (val (x * d64 w54)) = Λ at *
  generalize gK + 54 * Real.log 2 = G at *
  generalize kR 0 (val x) = V at *
  clear_value H l
  clear L0 L1 hX0 hX1 ks t0 t1 mb eL aL m ex em s1 x100 h1 vX fX
  have big : (10000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have u1 := abs_sub (val (d64 wG54)) (val l)
  obtain ⟨f3, -, e3⟩ := op_sub fc f2 (u1.trans (by norm_num at d ⊢; linarith only [c0, d, big, lpos]))
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  have a1 := abs_le.1 e; have a2 := abs_le.1 vc; have a3 := abs_le.1 ks'; have a4 := abs_le.1 hr
  have a5 : |val (d64 wG54 - l) - (val (d64 wG54) - val l)| ≤ 1 / 2 ^ 47 := by norm_num at e3 d t3 ⊢; linarith only [e3, u1, c0, d, lpos, t3]
  have a6 := abs_le.1 a5
  have key : |val (d64 wG54 - l) - val H - r| ≤ 1 / 2 ^ 45 := by
    rw [abs_le]; norm_num at a1 a2 a3 a4 a6 ⊢
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a6.1, a6.2, lpos]
  have r0 : 600 ≤ r := by norm_num at a3 a4 ⊢; linarith only [a3.1, a4.1, G0, lneg]
  have r1 : r ≤ 900 := by have := abs_le.1 c0; norm_num at a2 a3 a4 ⊢; linarith only [a2.1, a3.2, a4.2, this.2, lpos]
  have key' := abs_le_of_sub key
  rw [abs_of_nonneg (by linarith only [r0] : 0 ≤ r)] at key'
  obtain ⟨f, v, -⟩ := op_sub f3 f1 (key'.trans (by norm_num; linarith only [r1, big]))
  refine close_of ⟨f, ?_⟩
  rw [v]
  refine rn_one (key.trans ?_)
  have u := ulp_ge r
  rw [abs_of_nonneg (by linarith only [r0] : 0 ≤ r)] at u
  norm_num at u ⊢; linarith only [u, r0]

/-- `K₀` is at most `2^11` at every positive binary64. -/
theorem k0_low_le {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 2 ^ (-1022 : ℤ)) : kR 0 (val x) ≤ 2 ^ 11 := by
  have g1 := Mathri.Real.log2_lt
  have L0 := Real.log_le_log (two_zpow_pos _) (val_min fx h0)
  have L1 := Real.log_le_log h0 h1
  rw [Real.log_zpow] at L0 L1
  push_cast at L0 L1
  have g0 := Mathri.Real.log2_gt
  obtain ⟨gk0, gk1, -⟩ := gK_near
  have s1 : val x ^ 2 ≤ 1 := by
    have : val x ≤ 1 := h1.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    exact pow_le_one₀ h0.le this
  have ks := k0_ser (N := 1) h0 one_pos (by push_cast; linarith only [s1])
  rw [show sm a0 1 (val x ^ 2) = 1 by simp [sm, a0, icQ], show sm b0 1 (val x ^ 2) = 0 by simp [sm, b0, hQ]] at ks
  obtain ⟨t0, t1⟩ := tl_le (N := 1) (t := 1 / 4) (sq_nonneg (val x)) s1 (by norm_num [Nat.factorial])
  have mb : |Real.log (val x) - gK| ≤ 800 := by rw [abs_le]; constructor <;> linarith only [L0, L1, g0, g1, gk0, gk1]
  have ks' := ks.trans (mul_le_mul (add_le_add_left mb _) (mul_le_mul_of_nonneg_left t1 (by norm_num)) (by positivity) (by positivity))
  have := (abs_le.1 ks').2
  have m2 := (abs_le.1 mb).1
  push_cast at this
  linarith only [this, m2]

/-- **`1/x` at subnormal `x`.** -/
theorem low1 {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 2 ^ (-1022 : ℤ)) {r : ℝ} (hr : |1 / val x - r| ≤ 1) :
    Close64 (d64 wOne / (x * d64 w54) * d64 w54) r 0 := by
  have m := val_min fx h0
  have ex : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ (54 : ℤ) = 2 ^ (-968 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have em : (2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (54 : ℤ) = 2 ^ (-1020 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have q54 := two_zpow_pos 54
  have hX1 := (mul_le_mul_of_nonneg_right h1 q54.le).trans_eq ex
  have hX0 := em.symm.le.trans (mul_le_mul_of_nonneg_right m q54.le)
  obtain ⟨fX, vX⟩ := Mathri.Hypot.F64.scale_up fx h0.le k54.1 k54.2 (by norm_num) (hX1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [← vX] at hX0 hX1
  have X0 : 0 < val (x * d64 w54) := (two_zpow_pos _).trans_le hX0
  have i1 : 1 / val (x * d64 w54) ≤ 2 ^ (1023 : ℤ) := by
    refine (one_div_le_one_div_of_le (two_zpow_pos _) hX0).trans ?_
    rw [one_div, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have i0 : 2 ^ (968 : ℤ) ≤ 1 / val (x * d64 w54) := by
    refine le_trans (le_of_eq ?_) (one_div_le_one_div_of_le X0 hX1)
    rw [one_div, ← zpow_neg]; norm_num
  have f := div_fin kO.1 fX X0.ne' (by rw [kO.2, abs_of_pos (by positivity)]; exact i1)
  have v := div_val fX f
  rw [kO.2] at v
  have eX : 1 / val (x * d64 w54) = 1 / val x / 2 ^ (54 : ℤ) := by rw [vX, div_div]
  have big : (2 : ℝ) ^ 100 ≤ 2 ^ (968 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have d : |1 / val (x * d64 w54) - r / 2 ^ (54 : ℤ)| ≤ 1 := by
    rw [eX, ← sub_div, abs_div, abs_of_pos q54, div_le_one q54]
    exact hr.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  have d2 := (abs_le.1 d).2
  have σ0 : 2 ^ 99 ≤ r / 2 ^ (54 : ℤ) := by
    generalize r / 2 ^ (54 : ℤ) = σ at *
    generalize 1 / val (x * d64 w54) = Y at *
    generalize (2 : ℝ) ^ (968 : ℤ) = B at *
    norm_num at big ⊢; linarith only [big, d2, i0]
  have := back_spec (k := 54) f k54.1 k54.2 v
    ((zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans (le_trans (by norm_num) σ0))
    (d.trans (by norm_num at σ0 ⊢; linarith only [σ0]))
  rwa [div_mul_cancel₀ _ q54.ne'] at this

/-- `K₂(x)` against `2/x²`. -/
theorem k2_inv {x : ℝ} (h0 : 0 < x) : 2 / x ^ 2 - 2 / x ≤ kR 2 x ∧ kR 2 x ≤ 2 / x ^ 2 + 1 / x := by
  obtain ⟨a, b⟩ := k1_inv h0
  have c := kR_zero_le_one h0
  have d := kR_zero_nonneg x
  rw [kR_two h0]
  have i : 0 ≤ 2 / x := by positivity
  have e1 : 2 * kR 1 x / x = 2 / x * kR 1 x := by ring
  have e2 : 2 / x ^ 2 = 2 / x * (1 / x) := by rw [pow_two]; field_simp
  rw [e1, e2]
  have p := mul_le_mul_of_nonneg_left a i
  have q := mul_le_mul_of_nonneg_left b i
  constructor
  · linarith only [p, d]
  · linarith only [q, b, c]

/-- **`K₂` below `2^-449`**, not below `2^-512`. -/
theorem low2 (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-512 : ℤ) ≤ val x) (h1 : val x ≤ 2 ^ (-449 : ℤ)) :
    Close64 (((sq2 b (x * d64 w400)).1 + (sq2 b (x * d64 w400)).2) * d64 w800) (kR 2 (val x)) 0 := by
  have x0 : 0 < val x := (two_zpow_pos _).trans_le h0
  have q4 := two_zpow_pos 400
  have ex : (2 : ℝ) ^ (-449 : ℤ) * 2 ^ (400 : ℤ) = 1 / 2 ^ 49 := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have em : (2 : ℝ) ^ (-512 : ℤ) * 2 ^ (400 : ℤ) = 1 / 2 ^ 112 := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have hX1 := (mul_le_mul_of_nonneg_right h1 q4.le).trans_eq ex
  have hX0 := em.symm.le.trans (mul_le_mul_of_nonneg_right h0 q4.le)
  obtain ⟨fX, vX⟩ := Mathri.Hypot.F64.scale_up fx x0.le k400.1 k400.2 (by norm_num) (hX1.trans (by norm_num))
  rw [← vX] at hX0 hX1
  have X0 : 0 < val (x * d64 w400) := lt_of_lt_of_le (by positivity) hX0
  obtain ⟨T, hT⟩ : ∃ T, T = 2 / val (x * d64 w400) ^ 2 := ⟨_, rfl⟩
  obtain ⟨f1, f2, -, -, e⟩ := sq2_spec b fX ((one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans hX0) (hX1.trans (by norm_num)) hT
  have T1 : T ≤ 2 ^ 225 := by
    rw [hT, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hX0 2
    norm_num at this ⊢; linarith only [this]
  have T0 : 2 ^ 99 ≤ T := by
    rw [hT, le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ X0.le hX1 2
    norm_num at this ⊢; linarith only [this]
  have eT : T * 2 ^ (800 : ℤ) = 2 / val x ^ 2 := by
    rw [hT, vX, mul_pow, show (2 : ℝ) ^ (800 : ℤ) = (2 ^ (400 : ℤ)) ^ 2 by rw [← zpow_natCast, ← zpow_mul]; norm_num]
    field_simp
  have xs : val x ≤ 1 / 2 ^ 60 := h1.trans (by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨k1, k2⟩ := k2_inv x0
  have hx2 : 1 / val x = 2 / val x ^ 2 * (val x / 2) := by field_simp
  have hx2' : 1 / val x ≤ 2 / val x ^ 2 * (1 / 2 ^ 61) := by
    rw [hx2]; exact mul_le_mul_of_nonneg_left (by norm_num at xs ⊢; linarith only [xs]) (by positivity)
  rw [show 2 / val x = 2 * (1 / val x) by ring] at k1
  rw [← eT] at k1 k2 hx2'
  have q8 := two_zpow_pos 800
  have hσ : |T - kR 2 (val x) / 2 ^ (800 : ℤ)| ≤ T / 2 ^ 60 := by
    have : T - kR 2 (val x) / 2 ^ (800 : ℤ) = (T * 2 ^ (800 : ℤ) - kR 2 (val x)) / 2 ^ (800 : ℤ) := by field_simp
    rw [this, abs_div, abs_of_pos q8, div_le_iff₀ q8, abs_le]
    generalize 1 / val x = X at *
    generalize kR 2 (val x) = V at *
    have P := mul_pos (lt_of_lt_of_le (by positivity) T0 : 0 < T) q8
    rw [show T / 2 ^ 60 * 2 ^ (800 : ℤ) = T * 2 ^ (800 : ℤ) / 2 ^ 60 by ring]
    generalize T * 2 ^ (800 : ℤ) = B at *
    norm_num at hx2' ⊢
    constructor <;> linarith only [k1, k2, hx2', P]
  have e' := abs_le_of_sub e
  rw [abs_of_nonneg (le_trans (by positivity) T0)] at e'
  have f := add_fin f1 f2 (e'.trans (le_trans (by norm_num at T1 ⊢; linarith only [T1]) (show (2 : ℝ) ^ 230 ≤ 2 ^ (1023 : ℤ) by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  have a1 := abs_le.1 hσ
  have a2 := abs_le.1 e
  have := back_spec (k := 800) (σ := kR 2 (val x) / 2 ^ (800 : ℤ)) f k800.1 k800.2 (add_val f)
    ((zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans (by
      generalize kR 2 (val x) / 2 ^ (800 : ℤ) = σ at *
      norm_num at a1 T0 ⊢; linarith only [a1.2, T0]))
    (by
      generalize kR 2 (val x) / 2 ^ (800 : ℤ) = σ at *
      rw [abs_le]; norm_num at a1 a2 T0 ⊢
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, T0])
  rwa [div_mul_cancel₀ _ q8.ne'] at this

/-- `K₂` below `2^-512` is beyond the finite numbers. -/
theorem k2_big {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 2 ^ (-512 : ℤ)) : 2 ^ 1024 ≤ kR 2 x := by
  have x1 : x ≤ 1 / 2 := h1.trans (by
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have i : 2 ^ 512 ≤ 1 / x := by
    rw [le_div_iff₀ h0]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 512)
    rwa [zpow_neg, show (2 : ℝ) ^ (512 : ℤ) = 2 ^ 512 by norm_cast, mul_inv_cancel₀ (by positivity)] at this
  have a := (k2_inv h0).1
  have e : 2 / x ^ 2 - 2 / x = 1 / x * (1 / x) * (2 - 2 * x) := by field_simp
  rw [e] at a
  refine le_trans ?_ a
  have j := mul_le_mul i i (by positivity) (by positivity)
  rw [← pow_add] at j
  have k : 1 / x * (1 / x) * 1 ≤ 1 / x * (1 / x) * (2 - 2 * x) := mul_le_mul_of_nonneg_left (by linarith only [x1]) (by positivity)
  rw [mul_one] at k
  exact j.trans k

/-- **`K_n(x)` from 745 on.** -/
theorem kR_tiny {n : ℕ} (hn : n ≤ 2) {x : ℝ} (hx : 745 ≤ x) : 0 ≤ kR n x ∧ kR n x ≤ 2 ^ (-1074 : ℤ) := by
  have x0 : 0 < x := by linarith only [hx]
  have i0 : 1 / x ≤ 1 / 745 := one_div_le_one_div_of_le (by norm_num) hx
  have h1 := (k1e_inv x0).2
  have l1 := lapK_nonneg x0 1
  have e1 := lapK_one x0 0
  have L : lapK n 0 x ≤ 102 / 100 := by
    interval_cases n
    · rw [zero_add] at e1; linarith only [h1, i0, l1, e1]
    · linarith only [h1, i0]
    · have e2 := kR_two x0
      rw [kR_eq_lap, kR_eq_lap, kR_eq_lap, show Real.exp (-x) * lapK 0 0 x + 2 * (Real.exp (-x) * lapK 1 0 x) / x =
        Real.exp (-x) * (lapK 0 0 x + 2 * lapK 1 0 x * (1 / x)) by ring] at e2
      rw [mul_left_cancel₀ (Real.exp_pos _).ne' e2]
      have j0 : 0 ≤ 1 / x := by positivity
      have p := mul_le_mul (by linarith only [h1, i0] : 2 * lapK 1 0 x ≤ 3) i0 j0 (by norm_num)
      rw [zero_add] at e1; linarith only [p, h1, i0, l1, e1]
  have P := lapK_pos hn x0
  rw [kR_eq_lap]
  refine ⟨mul_nonneg (Real.exp_pos _).le P.le, ?_⟩
  have g1 := Mathri.Real.log2_lt
  have b : Real.exp (-x) ≤ 2 ^ (-1074 : ℤ) * (2 / 3) := by
    have : (2 : ℝ) ^ (-1074 : ℤ) = Real.exp (-1074 * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), ← Real.rpow_intCast]; norm_num
    rw [this]
    have e3 : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith only [this]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [g1, hx])
  have q := two_zpow_pos (-1074)
  generalize (2 : ℝ) ^ (-1074 : ℤ) = B at *
  calc _ ≤ B * (2 / 3) * (102 / 100) := mul_le_mul b L P.le (by linarith only [q])
    _ ≤ _ := by linarith only [q]

end Mathri.Special.BesselK.F64
