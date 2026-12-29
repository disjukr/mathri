/-
**The binary64 `logcosh` is faithful** (`lcF_spec`), with no axiom, around any kernel of `exp` that keeps
its promise (`Mathri.Sinh.ChKerGood`) and any kernel of `log x + c` (`Mathri.Log1p.LnAddOK`).

* below `1/2`: `Mathri.Special.Logcosh.F64.Err`;
* `1/2 ≤ a < 22`: `K(s, l/s)` with `s + l` within `2^-59` of `cosh a` relatively, before its last rounding
  within `2^-54·log(cosh a)`, as `log(cosh a) ≥ 0.119` (`mid_spec`);
* from `22` on: `a - log 2`, as `log(1 + e^(-2a))` and the error of `log 2` are below `2^-53` (`big_spec`).
-/
module

public import Mathri.Special.Logcosh.F64.Err
public import Mathri.Special.Logcosh.F64.Spec
public import Mathri.Log1p.F64.P0.Kernel
public import Mathri.Sinh.F64.Spec
import Mathri.Special.Sech.F64.Pair
import Mathri.Special.Sech.F64.Spec
import Mathri.Special.F64.NearU
import Mathri.Log.F64.Spec
import Mathri.Log1p.F64.P0.Spec
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.Ovf
import Mathri.Real.HypTiny
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Logcosh.F64

open Mathri.F64 Mathri.Sinh Mathri.Exp2 Mathri.Special.Sech Mathri.Log1p FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log (wLnH)

set_option exponentiation.threshold 2000

private theorem lc_half : 119 / 1000 ≤ logcosh (1 / 2) := by
  have h := (lc_near (a := 1 / 2) (by norm_num) le_rfl).2.2.2
  exact le_trans (by norm_num) h

private theorem lc_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : logcosh a ≤ logcosh b := by
  unfold logcosh
  refine Real.log_le_log (Real.cosh_pos a) (Real.cosh_le_cosh.2 ?_)
  rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans h)]

/-- `1/2 ≤ a < 22`. -/
theorem mid_spec {ker : Ker64} (hK : ChKerGood ker) {K : Binary64 → Binary64 → Binary64} (hL : LnAddOK K)
    {A : Binary64} (fa : Fin64 A) (h0 : 1 / 2 ≤ val A) (h1 : val A < 22) :
    Fin64 (midF ker K A) ∧ |val (midF ker K A) - logcosh (val A)| ≤ ulp (logcosh (val A)) := by
  set a := val A with ha
  have a0 : 0 ≤ a := le_trans (by norm_num) h0
  have l2 := chLog2_gt
  have l0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have kp := hK _ fa (by rw [← ha]; nlinarith only [a0, l0]) (by rw [← ha]; nlinarith only [h1, l2])
  have kn := hK _ (neg_fin fa) (by rw [val_neg fa, ← ha]; nlinarith only [h1, l2])
    (by rw [val_neg fa, ← ha]; nlinarith only [a0, l0])
  rw [val_neg fa, neg_div, ← ha] at kn
  rw [← ha] at kp
  have pc := chPairK_spec kp kn (div_nonneg a0 l0.le)
    (by rw [div_le_iff₀ l0]; linarith only [h1, l2])
  rw [show (2 : ℝ) ^ (a / Real.log 2) / 2 + (2 : ℝ) ^ (-(a / Real.log 2)) / 2 = Real.cosh a by
    rw [cosh_two, abs_of_nonneg a0]] at pc
  unfold midF
  have c1 : 112 / 100 ≤ Real.cosh a := by
    have h := Real.cosh_le_cosh.2 (show |(1 / 2 : ℝ)| ≤ |a| by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg a0]; exact h0)
    refine le_trans ?_ h
    have q := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have r := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have t := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at t
    have s : (60 : ℝ) / 100 ≤ Real.exp (-(1 / 2)) := by
      have u := Real.exp_bound' (x := 1 / 2) (n := 4) (by norm_num) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at u
      rw [Real.exp_neg]
      rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      exact le_trans u (by norm_num)
    rw [Real.cosh_eq]; linarith only [t, s]
  have c2 : Real.cosh a ≤ 2 ^ 40 := by
    have h2 : Real.exp a ≤ 2 ^ 40 := by
      refine (Real.exp_le_exp.2 (h1.le.trans (show (22 : ℝ) ≤ 26 by norm_num))).trans ?_
      rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 26).trans (by norm_num)
    have h3 : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.2 (by linarith only [a0])
    rw [Real.cosh_eq]; linarith only [h2, h3]
  generalize hp : chPairK ker A = p at *
  obtain ⟨s, l⟩ := p
  obtain ⟨fs, fl, hsum, hs⟩ := pc
  simp only at fs fl hsum hs
  obtain ⟨b1, b2⟩ := abs_le.1 hs
  obtain ⟨d1, d2⟩ := abs_le.1 hsum
  have s0 : 0 < val s := by linarith only [b1, c1]
  obtain ⟨fS, fL, hS, hLS⟩ := f2sF_spec fs fl
    (by rw [abs_of_pos s0]; norm_num; linarith only [b2, c2])
    (by rw [abs_of_pos s0, abs_le]; constructor <;> linarith only [b1, b2, d1, d2, c1])
  generalize f2sF (s, l) = P at *
  obtain ⟨S, L⟩ := P
  simp only at fS fL hS hLS ⊢
  rw [← hS] at hsum
  obtain ⟨d1, d2⟩ := abs_le.1 hsum
  set C := Real.cosh a with hC
  have C0 : 0 < C := by linarith only [c1]
  have Sab : |val L| ≤ |val S| / 2 ^ 52 := hLS
  have S0 : 111 / 100 ≤ val S := by
    have k := abs_le.1 Sab
    rcases le_or_gt 0 (val S) with h | h
    · rw [abs_of_nonneg h] at k; linarith only [k.1, k.2, d1, c1]
    · rw [abs_of_neg h] at k; linarith only [k.1, k.2, d1, c1, h]
  have S0' : 0 < val S := by linarith only [S0]
  rw [abs_of_pos S0'] at Sab
  have Sb : val S ≤ C * (1 + 1 / 2 ^ 50) := by
    have k := abs_le.1 Sab
    linarith only [k.1, d2, C0, S0']
  -- the quotient
  have z1 : |val L / val S| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos S0', div_le_iff₀ S0']
    exact Sab.trans_eq (by ring)
  obtain ⟨fc, ec, -⟩ := F64.rn_div (A := 1) fL fS
    (by
      refine le_trans Sab ?_
      have : val S ≤ 2 ^ 41 := by
        refine Sb.trans ?_
        have := mul_le_mul_of_nonneg_right c2 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 50 by positivity)
        exact this.trans (by norm_num)
      linarith only [this])
    (by linarith only [S0]) (by norm_num)
  replace ec := weaken_η ec
  set c := val (L / S) with hc
  set z := val L / val S with hz
  have ec' : |c - z| ≤ 1 / 2 ^ 104 := by
    refine ec.trans ?_
    have : (1 : ℝ) / 9007199254740992 * |z| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 52) := by
      rw [show (9007199254740992 : ℝ) = 2 ^ 53 by norm_num]
      exact mul_le_mul_of_nonneg_left z1 (by positivity)
    exact le_trans (add_le_add this le_rfl) (by norm_num)
  have cb : |c| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub c z
    exact le_trans (by linarith only [this, ec', z1]) (show (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 104 ≤ 1 / 2 ^ 51 by
      norm_num)
  -- `log S`
  have lS : 9 / 100 ≤ Real.log (val S) := by
    have := Real.one_sub_inv_le_log_of_pos S0'
    have i : (val S)⁻¹ ≤ (111 / 100)⁻¹ := inv_anti₀ (by norm_num) S0
    exact le_trans (by norm_num) (le_trans (sub_le_sub_left i 1) this)
  obtain ⟨fy, v, hv, ev⟩ := hL S (L / S) fS
    (le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by linarith only [S0]))
    (by rw [abs_of_nonneg (by linarith only [lS])]; exact le_trans (by norm_num) lS) fc
    (cb.trans (by norm_num))
  refine ⟨fy, ?_⟩
  rw [hv]
  refine Mathri.Log1p.rn_faith ?_
  have lch : logcosh a = Real.log C := rfl
  have low : 119 / 1000 ≤ logcosh a := lc_half.trans (lc_mono (by norm_num) h0)
  rw [abs_of_nonneg (le_trans (by norm_num) low)]
  set T := val S + val L with hT
  have T0 : 0 < T := by linarith only [d1, c1]
  have eT : T = val S * (1 + z) := by rw [hT, hz]; field_simp
  have z0 : 0 < 1 + z := by
    have := (abs_le.1 z1).1
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 52) (by linarith only [this])
  have lT : Real.log T = Real.log (val S) + Real.log (1 + z) := by
    rw [eT, Real.log_mul S0'.ne' z0.ne']
  -- `log(1 + z) ≈ z`
  have lz : |Real.log (1 + z) - z| ≤ 1 / 2 ^ 103 := by
    have u := Real.log_le_sub_one_of_pos z0
    have w := Real.one_sub_inv_le_log_of_pos z0
    have e : 1 - (1 + z)⁻¹ = z - z ^ 2 / (1 + z) := by field_simp; ring
    have q : z ^ 2 / (1 + z) ≤ 1 / 2 ^ 103 := by
      rw [div_le_iff₀ z0]
      have h2 : z ^ 2 ≤ (1 / 2 ^ 52) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z1 2
      have h3 := (abs_le.1 z1).1
      refine h2.trans ?_
      have : (1 : ℝ) / 2 ≤ 1 + z := le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 52) (by linarith only [h3])
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left this (by positivity))
    rw [abs_le]; constructor
    · linarith only [w, e, q]
    · have : (0 : ℝ) ≤ 1 / 2 ^ 103 := by positivity
      linarith only [u, this]
  -- `log T ≈ log C`
  have lC : |Real.log T - Real.log C| ≤ 1001 / 1000 / 2 ^ 59 := by
    have u := Real.log_le_sub_one_of_pos (div_pos T0 C0)
    have w := Real.one_sub_inv_le_log_of_pos (div_pos T0 C0)
    rw [Real.log_div T0.ne' C0.ne'] at u w
    have q : |T - C| ≤ C / 2 ^ 59 := hsum.trans_eq (by ring)
    obtain ⟨q1, q2⟩ := abs_le.1 q
    have r1 : T / C - 1 ≤ 1 / 2 ^ 59 := by
      rw [sub_le_iff_le_add, div_le_iff₀ C0]; linarith only [q2]
    have r2 : -(1001 / 1000 / 2 ^ 59) ≤ 1 - (T / C)⁻¹ := by
      rw [inv_div]
      have : C / T ≤ 1 + 1001 / 1000 / 2 ^ 59 := by
        rw [div_le_iff₀ T0]; norm_num at q1 ⊢; linarith only [q1, C0]
      linarith only [this]
    rw [abs_le]; constructor
    · linarith only [w, r2]
    · exact (u.trans r1).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have x1 := abs_le.1 lz
  have x2 := abs_le.1 lC
  have x3 := abs_le.1 ec'
  have x4 := abs_le.1 cb
  have lSb : Real.log (val S) ≤ logcosh a + 1 / 2 ^ 50 := by
    rw [lch]
    linarith only [x1.1, x1.2, x2.2, x3.1, x3.2, x4.1, x4.2, lT]
  rw [abs_of_nonneg (le_trans (by norm_num) lS)] at ev
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have x5 := abs_le.1 ev
  rw [lch] at low lSb ⊢
  rw [abs_le]
  constructor <;>
    linarith only [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x5.1, x5.2, cb, lT, lSb, low, h1000]

/-- From `22` on. -/
theorem big_spec {A : Binary64} (fa : Fin64 A) (h0 : 22 ≤ val A) :
    Fin64 (bigF A) ∧ |val (bigF A) - logcosh (val A)| ≤ ulp (logcosh (val A)) := by
  set a := val A with ha
  obtain ⟨fH, -, hHL, hLL, hH1, hH2⟩ := Mathri.Log.lnw64_spec
  have hLH : |val (d64 wLnH) - Real.log 2| ≤ 1 / 2 ^ 54 := by
    have := abs_sub (val (d64 wLnH) + val (d64 Mathri.Log.wLnL) - Real.log 2) (val (d64 Mathri.Log.wLnL))
    rw [show val (d64 wLnH) + val (d64 Mathri.Log.wLnL) - Real.log 2 - val (d64 Mathri.Log.wLnL) =
      val (d64 wLnH) - Real.log 2 by ring] at this
    linarith only [this, hHL, hLL]
  unfold bigF
  set H := val (d64 wLnH) with hH
  have hd : |a - H| ≤ (Model.posMaxFinite fmt).toReal := by
    refine le_trans ?_ (abs_val_le_max fa)
    rw [← ha, abs_of_nonneg (by linarith only [h0, hH2]), abs_of_nonneg (by linarith only [h0])]
    linarith only [hH1]
  have fy : Fin64 (A - d64 wLnH) := by
    unfold Fin64 ExecFloat.Binary.isFinite
    rw [ExecFloat.Binary.toModel_hSub]
    exact Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite _ _ fmt_ieee fa fH hd
  refine ⟨fy, ?_⟩
  rw [sub_val fy, ← ha, ← hH]
  refine Mathri.Log1p.rn_faith ?_
  have e : logcosh a = a - Real.log 2 + Real.log (1 + Real.exp (-a) * Real.exp (-a)) := by
    unfold logcosh
    have p := Real.exp_pos (-a)
    have m : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have c : Real.cosh a = Real.exp a * (1 + Real.exp (-a) * Real.exp (-a)) / 2 := by
      rw [Real.cosh_eq]; linear_combination -(Real.exp (-a) / 2) * m
    rw [c, Real.log_div (mul_pos (Real.exp_pos a) (by positivity)).ne' (by norm_num),
      Real.log_mul (Real.exp_pos a).ne' (by positivity), Real.log_exp]
    ring
  have t : Real.exp (-a) ≤ 1 / 2 ^ 31 := by
    refine (Real.exp_le_exp.2 (neg_le_neg h0)).trans ?_
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 22)
  have t0 := Real.exp_pos (-a)
  have tt : Real.exp (-a) * Real.exp (-a) ≤ 1 / 2 ^ 62 :=
    (mul_le_mul t t t0.le (by positivity)).trans (by norm_num)
  have l1 : 0 ≤ Real.log (1 + Real.exp (-a) * Real.exp (-a)) :=
    Real.log_nonneg (by linarith only [mul_pos t0 t0])
  have l2 : Real.log (1 + Real.exp (-a) * Real.exp (-a)) ≤ 1 / 2 ^ 62 := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    linarith only [tt]
  have low : 21 ≤ logcosh a := by
    have := Real.log_two_lt_d9
    linarith only [e, l1, h0, this]
  rw [abs_of_nonneg (le_trans (by norm_num) low)]
  have x := abs_le.1 hLH
  have c : (1 : ℝ) / 2 ^ 54 + 1 / 2 ^ 62 ≤ 21 / 2 ^ 54 := by norm_num
  have low' : (21 : ℝ) / 2 ^ 54 ≤ logcosh a / 2 ^ 54 := div_le_div_of_nonneg_right low (by positivity)
  rw [abs_le]; constructor <;> linarith only [x.1, x.2, e, l1, l2, c, low']

/-- `logcosh` is even. -/
private theorem logcosh_abs (v : ℝ) : logcosh |v| = logcosh v := by
  unfold logcosh; rw [Real.cosh_abs]

private theorem abs_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.abs x) = true := by
  unfold ExecFloat.Binary.isNaN at hx ⊢
  rw [ExecFloat.Binary.toModel_abs, Model.isNaN_abs]
  exact hx

private theorem wa (c : ℕ) {q : ℝ} (h : wordAbs c = q) {x : Binary64} (hx : Fin64 x)
    (hc : 2 ^ 52 ≤ c) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < c → |val x| < q) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < c → q ≤ |val x|) := by
  subst h
  exact ⟨(word_cmp hx hc).1, fun h => word_ge hx hc h⟩

/-- **The binary64 `logcosh` is faithful.** -/
theorem lcF_spec {ker : Ker64} (hK : ChKerGood ker) {K : Binary64 → Binary64 → Binary64} (hL : LnAddOK K) :
    Spec64 (lcF ker K) 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [zpow_zero, one_mul]
    have fa := abs_fin hx
    have va := val_abs hx
    have hfl := sp64_fin_lt hx
    rw [← logcosh_abs (val x), ← va]
    have v0 : 0 ≤ val (ExecFloat.Binary.abs x) := by rw [va]; exact abs_nonneg _
    have w1 := wa wHalfL (q := 1 / 2) (by unfold wordAbs wHalfL; norm_num) hx (by decide)
    have w2 := wa wTinyL (q := 1 / 2 ^ 26) (by unfold wordAbs wTinyL; norm_num) hx (by decide)
    have w3 := wa wBigL (q := 22) (by unfold wordAbs wBigL; norm_num) hx (by decide)
    rw [← va] at w1 w2 w3
    unfold lcF
    simp only [Mathri.F64.absW_eq]
    rw [sp64_absW]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wHalfL
    · rw [ite_eq_left h1]
      by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyL
      · rw [ite_eq_left h2]; exact tinyF_spec fa v0 (w2.1 h2)
      · rw [ite_eq_right h2]; exact smallF_spec fa (w2.2 h2) (w1.1 h1)
    · rw [ite_eq_right h1]
      by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBigL
      · rw [ite_eq_left h3]; exact mid_spec hK hL fa (w1.2 h1) (w3.1 h3)
      · rw [ite_eq_right h3, ite_eq_left (by omega)]; exact big_spec fa (w3.2 h3)
  · unfold lcF
    have h := sp64_nan_word hx
    simp only [Mathri.F64.absW_eq]
    rw [sp64_absW]
    rw [ite_eq_right (by unfold wHalfL; omega), ite_eq_right (by unfold wBigL; omega), ite_eq_right (by omega)]
    exact abs_nan hx
  · have w : ExecFloat.Binary.toNatBits inf64 % 2 ^ 63 = 0x7ff0000000000000 := by decide +kernel
    unfold lcF
    simp only [Mathri.F64.absW_eq]
    rw [sp64_absW, w, ite_eq_right (by unfold wHalfL; omega), ite_eq_right (by unfold wBigL; omega),
      ite_eq_right (by omega)]
    decide +kernel
  · have w : ExecFloat.Binary.toNatBits ninf64 % 2 ^ 63 = 0x7ff0000000000000 := by decide +kernel
    unfold lcF
    simp only [Mathri.F64.absW_eq]
    rw [sp64_absW, w, ite_eq_right (by unfold wHalfL; omega), ite_eq_right (by unfold wBigL; omega),
      ite_eq_right (by omega)]
    decide +kernel
  · have w : ExecFloat.Binary.toNatBits zero64 % 2 ^ 63 = 0 := by decide +kernel
    unfold lcF
    simp only [Mathri.F64.absW_eq]
    rw [sp64_absW, w, ite_eq_left (by unfold wHalfL; omega), ite_eq_left (by unfold wTinyL; omega)]
    decide +kernel
  · have w : ExecFloat.Binary.toNatBits (d64 0x8000000000000000) % 2 ^ 63 = 0 := by decide +kernel
    unfold lcF
    simp only [Mathri.F64.absW_eq]
    rw [sp64_absW, w, ite_eq_left (by unfold wHalfL; omega), ite_eq_left (by unfold wTinyL; omega)]
    decide +kernel

end Mathri.Special.Logcosh.F64
