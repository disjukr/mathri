/-
`c·e^(dh + dl)` as a double-double, `c` a power of two and `|dl| ≤ 2^-42`, from any kernel of the binary64 `exp`
(`Mathri.Sinh.ChKerGood`), in round-to-nearest:

    th + fl ~= e^dh / 2^ie                 the kernel
    h + l = th + fl                        exactly (Fast2Sum)
    result = (h·p, (l + h·dl)·p)           p = c·2^ie

within `2^-61` relatively, the first product exact (`exPair_spec`).
-/
module

public import Mathri.Sinh.F64.Spec
public import Mathri.Special.Sech.F64.Fn
import Mathri.Special.Sech.F64.Quot
import Mathri.Expm1.F64.Poly
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Sinh Mathri.Special.Sech FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The pair. -/
def exPair (K : Ker64) (c dh dl : Binary64) : Binary64 × Binary64 :=
  let r := K dh
  let p := scaleF c r.2.2
  let h := f2sF (r.1, r.2.1)
  (h.1 * p, (h.2 + h.1 * dl) * p)

/-- `exPair` on `[dl, dh, …]`, `c` the word of a power of two. -/
def exPairIR (K : Ker64IR) (c : Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["th", "fl", "sb"]) (.let_ "" (v# 1) K)
  -- [sb, fl, th, dl, dh, …], [p, sb, fl, th, dl, dh, …]
  (.note (.rem "e^(dh + dl) = (h + (l + h*dl))*p, h + l = th + fl exactly and p a power of two.")
  <| .let_ "p" (scaleIR (.f64 c) (v# 0))
  -- [h, p, sb, fl, th, dl, dh, …], [l, h, p, …]
  (.let_ "h" (.add64 (v# 3) (v# 2))
  (.let_ "l" (.sub64 (v# 3) (.sub64 (v# 0) (v# 4)))
    (.tcons (.mul64 (v# 1) (v# 2)) (.tcons (.mul64 (.add64 (v# 0) (.mul64 (v# 1) (v# 6))) (v# 2)) .tnil)))))

theorem exPairIR_eval {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (c : Nat) (pool : Nat → Binary32)
    {Γ : List Ty} (dh dl : Binary64) (ρ : Env Γ) :
    (exPairIR KI c).evalP pool (.cons dl (.cons dh ρ)) =
      ((exPair K (d64 c) dh dl).1, (exPair K (d64 c) dh dl).2, ()) := by
  unfold Ker64IR.Eval at hK
  simp only [exPairIR, exPair, f2sF, scaleF, scaleIR, Exp.evalP, hK, Env.pushT, List.reverseAux, Env.get]

private theorem pair_real {T th fl h l dl m q : ℝ} (hT0 : 1 / 2 ≤ T) (hT1 : T ≤ 2)
    (he : |th + fl - T| ≤ 44 / 2 ^ 69 * T) (hs : h + l = th + fl) (hl : |l| ≤ |h| / 2 ^ 52)
    (hd : |dl| ≤ 1 / 2 ^ 42) (hm : |m - h * dl| ≤ 1 / 2 ^ 53 * |h * dl| + 1 / 2 ^ 1000)
    (hq : |q - (l + m)| ≤ 1 / 2 ^ 53 * |l + m| + 1 / 2 ^ 1000) :
    |h + q - T * Real.exp dl| ≤ T / 2 ^ 62 ∧ |q| ≤ T / 2 ^ 41 ∧ 1 / 4 ≤ h ∧ h ≤ 4 := by
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have hh0 : 0 < h := by
    rcases le_or_gt h 0 with c | c
    · rw [abs_of_nonpos c] at hl; have := (abs_le.1 hl).2; linarith only [this, e1, hs, hT0, c]
    · exact c
  rw [abs_of_pos hh0] at hl
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have h1 : h ≤ T * (1 + 1 / 2 ^ 50) := by linarith only [l1, e2, hs, hT0, hh0]
  have h2 : T * (1 - 1 / 2 ^ 50) ≤ h := by linarith only [l2, e1, hs, hT0, hh0]
  have hd2 : |h * dl| ≤ T * (1 + 1 / 2 ^ 50) * (1 / 2 ^ 42) := by
    rw [abs_mul, abs_of_pos hh0]; exact mul_le_mul h1 hd (abs_nonneg _) (by linarith only [h1, hh0])
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  obtain ⟨d1, d2⟩ := abs_le.1 hd2
  have hlm : |l + m| ≤ T * (1 / 2 ^ 42 + 1 / 2 ^ 49) := by
    rw [abs_le]; constructor <;> linarith only [l1, l2, m1, m2, d1, d2, hd2, h1, t, hT0]
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨n1, n2⟩ := abs_le.1 hlm
  have hdl : |(h - T) * dl| ≤ T * (1 / 2 ^ 50) * (1 / 2 ^ 42) := by
    rw [abs_mul]
    refine mul_le_mul ?_ hd (abs_nonneg _) (by linarith only [hT0])
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hx : |T * (Real.exp dl - 1 - dl)| ≤ T * (1 / 2 ^ 84) := by
    rw [abs_mul, abs_of_pos (by linarith only [hT0] : 0 < T)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hT0])
    refine (Real.abs_exp_sub_one_sub_id_le (hd.trans (by norm_num))).trans ?_
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans (by norm_num)
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨y1, y2⟩ := abs_le.1 hdl
  refine ⟨?_, ?_, by linarith only [h2, hT0], by linarith only [h1, hT1]⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [q1, q2, n1, n2, m1, m2, d1, d2, hd2, x1, x2, y1, y2, e1, e2, hs, hlm, hT0, t]

/-- **The pair** for `c = 2^n`: within `2^-61` relatively, the low part below `2^-40`. -/
theorem exPair_spec {K : Ker64} (hK : ChKerGood K) {c dh dl : Binary64} {n : ℕ} (fc : Fin64 c)
    (vc : val c = 2 ^ n) (hn : n ≤ 400) (fh : Fin64 dh) (fl : Fin64 dl) (h0 : -1075 * Real.log 2 < val dh)
    (h1 : -1000 * Real.log 2 ≤ val dh + n * Real.log 2) (h2 : val dh ≤ 1) (hl : |val dl| ≤ 1 / 2 ^ 42) :
    Fin64 (exPair K c dh dl).1 ∧ Fin64 (exPair K c dh dl).2 ∧
      |val (exPair K c dh dl).1 + val (exPair K c dh dl).2 - Real.exp (val dh + val dl) * 2 ^ n| ≤
        Real.exp (val dh + val dl) * 2 ^ n / 2 ^ 61 ∧
      |val (exPair K c dh dl).2| ≤ Real.exp (val dh + val dl) * 2 ^ n / 2 ^ 40 := by
  have l0 := Mathri.Real.log2_pos
  have l1 := Mathri.Real.log2_gt
  obtain ⟨ie, i1, i2, hsb, fth, ffl, he, hf⟩ := hK dh fh h0 (by linarith only [h2, l1])
  obtain ⟨T0, T1, hT⟩ := e64T i1 i2
  rw [← Mathri.Real.exp_eq_two_rpow] at hT
  have X2 : val dh / Real.log 2 ≤ 2 := by rw [div_le_iff₀ l0]; linarith only [h2, l1]
  have X1 : -1000 ≤ val dh / Real.log 2 + n := by
    rw [← sub_le_iff_le_add, le_div_iff₀ l0]; linarith only [h1]
  have j1 : -1002 < ie + n := by
    have : (-1002 : ℝ) < ie + n := by linarith only [i1, X1]
    exact_mod_cast this
  have j2 : ie < 3 := by
    have : (ie : ℝ) < 3 := by linarith only [i2, X2]
    exact_mod_cast this
  have hnz : (n : ℤ) ≤ 400 := by exact_mod_cast hn
  have pz : (2 : ℝ) ^ n * 2 ^ ie = 2 ^ (ie + n) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), add_comm]
  obtain ⟨fp, vp⟩ := scale_word fc ie (by
      rw [vc]; exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans (one_le_pow₀ (by norm_num)))
    (by rw [vc, pz]; exact zpow_le_zpow_right₀ (by norm_num) (by omega))
    (by rw [vc, pz]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega))
  rw [vc, pz] at vp
  unfold exPair
  dsimp only
  have hpd : scaleF c (K dh).2.2 = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) +
      BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by unfold scaleF; rw [hsb]
  rw [← hpd] at fp vp
  set p := scaleF c (K dh).2.2
  set th := (K dh).1
  set f := (K dh).2.1
  set T := (2 : ℝ) ^ (val dh / Real.log 2 - ie)
  obtain ⟨e1, e2⟩ := abs_le.1 he
  obtain ⟨g1, g2⟩ := abs_le.1 hf
  have t0 : 0 < val th := by linarith only [e1, g2, T0]
  obtain ⟨f1, f2, s1, s2⟩ := f2sF_spec fth ffl (by rw [abs_of_pos t0]; linarith only [e2, g1, T1])
    (by rw [abs_of_pos t0]; linarith only [hf, e1, g2, T0])
  set h := (f2sF (th, f)).1
  set l := (f2sF (th, f)).2
  have T2 : T ≤ 2 := by linarith only [T1]
  have hb : |val h| ≤ 8 ∧ |val l| ≤ 1 := by
    have a := abs_add_le (val h + val l) (-val l)
    rw [add_neg_cancel_right, s1, abs_neg] at a
    have b : |val th + val f| ≤ 3 := by rw [abs_le]; constructor <;> linarith only [e1, e2, T0, T1]
    constructor <;> linarith only [a, b, s2, abs_nonneg (val h)]
  have big : (100 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 10 ≤ 1000 by norm_num))
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [big]
  have hhd : |val h * val dl| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul hb.1 hl (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fm, -, em⟩ := op_mul f1 fl (hhd.trans (by linarith only [big]))
  have hmb : |val (h * dl)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (h * dl)) (val h * val dl); linarith only [this, em, hhd, t1000]
  obtain ⟨fq, -, eq⟩ := op_add f2 fm (by
    have := abs_add_le (val l) (val (h * dl)); linarith only [this, hmb, hb.2, big])
  obtain ⟨r1, r2, r3, r4⟩ := pair_real T0 T2 he s1 s2 hl em eq
  set q := l + h * dl
  have P0 : (0 : ℝ) < 2 ^ (ie + n) := two_zpow_pos _
  have Pe : Real.exp (val dh + val dl) * 2 ^ n = T * Real.exp (val dl) * 2 ^ (ie + n) := by
    rw [Real.exp_add, hT, ← pz]; ring
  have Pl : (2 : ℝ) ^ (-1001 : ℤ) ≤ 2 ^ (ie + n) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have Pu : (2 : ℝ) ^ (ie + n) ≤ 2 ^ (410 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have P1 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1001 : ℤ) * (1 / 2 ^ 21) := by
    rw [show (1 : ℝ) / 2 ^ 21 = 2 ^ (-21 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  have P2 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ (410 : ℤ) * 2 ^ (590 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have P3 : (4 : ℝ) ≤ 2 ^ (590 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have P4 : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ha : |val h * 2 ^ (ie + n)| = val h * 2 ^ (ie + n) := abs_of_pos (mul_pos (by linarith only [r3]) P0)
  have hub : val h * 2 ^ (ie + n) ≤ 2 ^ (1000 : ℤ) := by
    rw [P2, mul_comm]
    exact mul_le_mul Pu (r4.trans P3) (by linarith only [r3]) (two_zpow_pos _).le
  obtain ⟨u1, u2⟩ := Mathri.Expm1.mul_pow2 f1 fp vp (by
      rw [abs_of_pos (by linarith only [r3])]
      refine le_trans ?_ r3; rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    (by rw [ha, P1, mul_comm (val h)]
        exact mul_le_mul Pl (le_trans (by norm_num) r3) (by norm_num) P0.le)
    (by rw [ha]; exact hub.trans P4)
  have hqb : |val q * val p| ≤ 2 ^ 1000 := by
    rw [abs_mul, vp, abs_of_pos P0]
    have := mul_le_mul_of_nonneg_right (r2.trans (show T / 2 ^ 41 ≤ 4 by linarith only [T2])) P0.le
    refine this.trans ?_
    rw [← zpow_natCast (2 : ℝ) 1000, Nat.cast_ofNat, P2, mul_comm]
    exact mul_le_mul Pu P3 (by norm_num) (two_zpow_pos _).le
  obtain ⟨v1, v2, -⟩ := op_mul fq fp hqb
  have v3 := round_err (val q * val p)
  rw [← v2, vp] at v3
  have hx := Real.add_one_le_exp (val dl)
  have hx' : 1 - 1 / 2 ^ 42 ≤ Real.exp (val dl) := by linarith only [hx, (abs_le.1 hl).1]
  have eta : η ≤ 2 ^ (ie + n) / 2 ^ 74 := by
    rw [le_div_iff₀ (by positivity), show η = 2 ^ (-1075 : ℤ) from rfl,
      ← zpow_natCast (2 : ℝ) 74, ← zpow_add₀ (by norm_num)]
    exact le_trans (le_of_eq (by norm_num)) Pl
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  rw [hu] at v3
  rw [Pe, u2]
  set P := (2 : ℝ) ^ (ie + n)
  set W := T * Real.exp (val dl)
  have hW : T * (1 - 1 / 2 ^ 42) ≤ W := mul_le_mul_of_nonneg_left hx' (by linarith only [T0])
  have hqP : |val q * P| ≤ T / 2 ^ 41 * P := by
    rw [abs_mul, abs_of_pos P0]; exact mul_le_mul_of_nonneg_right r2 P0.le
  have rP : |(val h + val q - W) * P| ≤ T / 2 ^ 62 * P := by
    rw [abs_mul, abs_of_pos P0]; exact mul_le_mul_of_nonneg_right r1 P0.le
  have WP := mul_le_mul_of_nonneg_right hW P0.le
  have TP := mul_le_mul_of_nonneg_right T0 P0.le
  obtain ⟨a1, a2⟩ := abs_le.1 v3
  obtain ⟨b1, b2⟩ := abs_le.1 hqP
  obtain ⟨c1, c2⟩ := abs_le.1 rP
  refine ⟨u1, v1, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [a1, a2, b1, b2, c1, c2, hqP, WP, TP, eta, P0]

end Mathri.Special.F64
