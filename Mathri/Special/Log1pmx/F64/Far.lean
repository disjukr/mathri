/-
The kernel of `log1pmx` for `1/16 ≤ |x| ≤ 2^64`, `x > -1`, in round-to-nearest, with FMA (`b`) or without:

    X + T = 1 + x                                 exactly (2Sum)
    rh + d ≈ log X                                within 2^-61·|log X| (`Mathri.Special.F64.lnPair`)
    s + e = rh - x                                exactly (2Sum)
    result = s + (e + (d + T/X))

`|log(1 + x)| ≤ 40·|log(1 + x) - x|` there (`far_ratio`), so the last sum rounds a value within `2^-54`
relatively of the result (`far_spec`).
-/
module

public import Mathri.Special.F64.LnPair
public import Mathri.Special.Log1pmx.Spec
public import Mathri.F64.TwoSum
import Mathri.Special.Log1pmx.Real
import Mathri.Log1p.Real
import Mathri.Log1p.F64.CR.FastArg
import Mathri.Asinh.F64.Kernel
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Log1pmx.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Special.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel. -/
def farF (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  let X := t2s (d64 wOne64) x
  let r := lnPair b W X.1
  let s := t2s r.1 (-x)
  s.1 + (s.2 + (r.2 + X.2 / X.1))

/-- The kernel in the context `[a, w, x]`. -/
def farIR (b : Bool) (W : L64Words) : Exp [.u64, .u64, .f64] .f64 :=
  -- [X, a, w, x]
  .note (.rem "|x| >= 1/16: 1 + x = X + T exactly, log(1 + x) ~= rh + (d + T/X), and rh - x = s + e exactly.")
  <| .let_ "X" (.add64 (.f64 wOne64) (v# 2))
  -- [d, rh, X, a, w, x]
  (.unpack (names := ["rh", "d"]) (lnPairIR b W)
  -- [t, d, rh, X, a, w, x], [T, t, d, rh, X, a, w, x]
  (.let_ "t" (.sub64 (v# 2) (.f64 wOne64))
  (.let_ "T" (.add64 (.sub64 (.f64 wOne64) (.sub64 (v# 3) (v# 0))) (.sub64 (v# 6) (v# 0)))
  -- [s, T, t, d, rh, X, a, w, x], [r, s, T, t, d, rh, X, a, w, x]
  (.let_ "s" (.add64 (v# 3) (.neg64 (v# 7)))
  (.let_ "r" (.sub64 (v# 0) (v# 4))
  -- [e, r, s, T, t, d, rh, X, a, w, x]
  (.let_ "e" (.add64 (.sub64 (v# 5) (.sub64 (v# 1) (v# 0))) (.sub64 (.neg64 (v# 9)) (v# 0)))
    (.add64 (v# 2) (.add64 (v# 0) (.add64 (v# 5) (.div64 (v# 3) (v# 7)))))))))))

attribute [local irreducible] lnPair lnPairIR in
theorem farIR_eval (b : Bool) (W : L64Words) (pool : Nat → Binary32) (a w : BitVec 64) (x : Binary64) :
    (farIR b W).evalP pool (.cons a (.cons w (.cons x .nil))) = farF b W x := by
  simp only [farIR, farF, t2s, Exp.evalP, lnPairIR_eval, Env.pushT, List.reverseAux, Env.get]

/-- The sum of the errors, on real numbers. -/
private theorem far_real {ℓ L v x rh d c ε e m f : ℝ} (hv : v = L - x) (hr : |L| ≤ 40 * |v|)
    (hℓ : 1 / 40 ≤ |ℓ|) (hL : |L - ℓ - ε| ≤ 1 / 2 ^ 100) (hε : |ε| ≤ 1 / 2 ^ 52)
    (hc : |c - ε| ≤ |ε| / 2 ^ 53 + 1 / 2 ^ 200) (hp : |rh + d - ℓ| ≤ |ℓ| / 2 ^ 61) (hd : |d| ≤ |ℓ| / 2 ^ 11)
    (he : |e| ≤ |rh - x| / 2 ^ 52 + 1 / 2 ^ 200) (hm : |m - (d + c)| ≤ |d + c| / 2 ^ 53 + 1 / 2 ^ 200)
    (hf : |f - (e + m)| ≤ |e + m| / 2 ^ 53 + 1 / 2 ^ 200) :
    |rh - x - e + f - v| ≤ |v| / 2 ^ 54 := by
  obtain ⟨L1, L2⟩ := abs_le.1 hL
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨ε1, ε2⟩ := abs_le.1 hε
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  obtain ⟨f1, f2⟩ := abs_le.1 hf
  -- sizes
  have hdc : |d + c| ≤ |ℓ| / 2 ^ 11 + 1 / 2 ^ 51 := by
    rw [abs_le]; constructor <;> linarith only [d1, d2, c1, c2, ε1, ε2, hε]
  have hma : |m| ≤ |ℓ| / 2 ^ 10 + 1 / 2 ^ 50 := by
    rw [abs_le]; constructor <;> linarith only [abs_le.1 hdc |>.1, abs_le.1 hdc |>.2, hdc, m1, m2, abs_nonneg ℓ]
  have hrx : |rh - x| ≤ |v| + |ℓ| / 2 ^ 10 + 1 / 2 ^ 50 := by
    have : rh - x = v + ((rh + d - ℓ) - d - (L - ℓ - ε) - ε) := by rw [hv]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [add_assoc]
    refine add_le_add_right ?_ _
    rw [abs_le]; constructor <;> linarith only [p1, p2, d1, d2, L1, L2, ε1, ε2, abs_nonneg ℓ]
  have hem := abs_add_le e m
  have hℓL : |ℓ| ≤ |L| + 1 / 2 ^ 51 := by
    have := abs_add_le L (-(L - ℓ - ε) - ε)
    rw [show L + (-(L - ℓ - ε) - ε) = ℓ by ring] at this
    refine this.trans (add_le_add_right ?_ _)
    rw [abs_le]; constructor <;> linarith only [L1, L2, ε1, ε2]
  have hv0 := abs_nonneg v
  rw [show rh - x - e + f - v = (rh + d - ℓ) + (c - ε) - (L - ℓ - ε) + (m - (d + c)) + (f - (e + m)) by
    rw [hv]; ring]
  rw [abs_le]
  constructor <;>
    linarith only [p1, p2, c1, c2, L1, L2, m1, m2, f1, f2, hdc, hma, hrx, hem, he, hε, hℓL, hr, hv0, hℓ]

/-- **From `1/16` on**: faithful. -/
theorem far_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x) (h1 : -1 < val x)
    (h2 : 1 / 16 ≤ |val x|) (h3 : |val x| ≤ 2 ^ 64) :
    Fin64 (farF b W x) ∧ |val (farF b W x) - log1pmxR (val x)| ≤ ulp (log1pmxR (val x)) := by
  obtain ⟨o1, o2⟩ := wOne64_spec
  have big : (2 : ℝ) ^ 64 * 2 ^ 64 ≤ 2 ^ 900 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fX, fT, vX, vT⟩ := t2s_spec o1 fx (by rw [o2, abs_one]; linarith only [big])
    (h3.trans (by linarith only [big]))
  rw [o2] at vX vT
  have lo := Mathri.Log1p.lp_ge_m1 fx h1
  have hp : 0 < 1 + val x := by linarith only [h1]
  have hX : 1 / 2 ^ 53 ≤ val (t2s (d64 wOne64) x).1 := by
    rw [vX]; exact rn_ge (onGrid_pow 53 (by norm_num)) (by linarith only [lo])
  have eX := rn_err (1 + val x)
  rw [← vX, abs_of_pos hp] at eX
  unfold farF
  dsimp only
  set X := (t2s (d64 wOne64) x).1
  set T := (t2s (d64 wOne64) x).2
  have hX0 : 0 < val X := lt_of_lt_of_le (by norm_num) hX
  have hT : |val T| ≤ val X / 2 ^ 52 := by
    rw [show val T = -(val X - (1 + val x)) by linarith only [vT], abs_neg]
    have := (abs_le.1 eX).1
    linarith only [eX, this, hX]
  have hε : |val T / val X| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0]; linarith only [hT]
  have eL : Real.log (1 + val x) = Real.log (val X) + Real.log (1 + val T / val X) := by
    rw [← Real.log_mul hX0.ne' (by have := (abs_le.1 hε).1; intro h; linarith only [this, h]), ← vT]
    congr 1; field_simp
  have hL := Mathri.Log1p.log1p_lin (x := val T / val X) (hε.trans (by norm_num))
  have hL' : |Real.log (1 + val x) - Real.log (val X) - val T / val X| ≤ 1 / 2 ^ 100 := by
    rw [eL, add_sub_cancel_left]
    refine hL.trans ?_
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) hε 2
    norm_num at this ⊢; linarith only [this]
  have hLg := Mathri.Log1p.log1p_abs_ge h1 (by norm_num) h2 (by norm_num)
  have hr := far_ratio h1 h2
  have hℓ : 1 / 40 ≤ |Real.log (val X)| := by
    have := abs_add_le (Real.log (val X)) (Real.log (1 + val x) - Real.log (val X) - val T / val X + val T / val X)
    rw [show Real.log (val X) + (Real.log (1 + val x) - Real.log (val X) - val T / val X + val T / val X) =
      Real.log (1 + val x) by ring] at this
    have t := abs_add_le (Real.log (1 + val x) - Real.log (val X) - val T / val X) (val T / val X)
    linarith only [this, t, hL', hε, hLg]
  obtain ⟨g1, g2, p, pd⟩ := lnPair_spec b hI fX (le_trans (by norm_num) hX) (le_trans (by norm_num) hℓ)
  have hℓ1 : |Real.log (val X)| ≤ 1074 := by
    have := Mathri.Asinh.abs_logb2_normal fX (le_trans (by norm_num) hX)
    rw [Mathri.Real.log_eq_logb2, abs_mul, abs_of_pos Mathri.Real.log2_pos]
    nlinarith only [this, Mathri.Real.log2_lt, Mathri.Real.log2_pos, abs_nonneg (Real.logb 2 (val X))]
  set rh := (lnPair b W X).1
  set d := (lnPair b W X).2
  set ℓ := Real.log (val X)
  set ε := val T / val X
  have hrh : |val rh| ≤ 3000 := by
    have := abs_add_le (val rh + val d - ℓ) (ℓ - val d)
    rw [show val rh + val d - ℓ + (ℓ - val d) = val rh by ring] at this
    have t := abs_sub ℓ (val d)
    linarith only [this, t, p, pd, hℓ1, abs_nonneg ℓ]
  have b900 : (2 : ℝ) ^ 100 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b1000 : (2 : ℝ) ^ 100 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fs, fe, vs, ve⟩ := t2s_spec g1 (neg_fin fx) (hrh.trans (le_trans (by norm_num) b900))
    (by rw [val_neg fx, abs_neg]; exact h3.trans (le_trans (by norm_num) b900))
  rw [val_neg fx, ← sub_eq_add_neg] at vs ve
  have ee := rn_err (val rh - val x)
  rw [← vs] at ee
  have fc : Fin64 (T / X) := div_fin fT fX hX0.ne' (le_2_1023 (hε.trans (by norm_num)))
  have ec := rn_err (val T / val X)
  rw [← div_val fX fc] at ec
  set s := (t2s rh (-x)).1
  set e := (t2s rh (-x)).2
  have he : |val e| ≤ |val rh - val x| / 2 ^ 52 + 1 / 2 ^ 200 := by
    rw [show val e = -(val s - (val rh - val x)) by linarith only [ve], abs_neg]
    linarith only [ee, abs_nonneg (val rh - val x)]
  have hrx : |val rh - val x| ≤ 2 ^ 65 := by
    have := abs_sub (val rh) (val x); linarith only [this, hrh, h3]
  have hc2 : |val (T / X)| ≤ 1 := by
    have := abs_le_of_sub ec; linarith only [this, hε]
  have hdb : |val d| ≤ 1 := by linarith only [pd, hℓ1]
  have hdc := abs_add_le (val d) (val (T / X))
  have fm : Fin64 (d + T / X) := add_fin g2 fc (le_2_1023 (by linarith only [hdc, hc2, hdb]))
  have em := rn_err (val d + val (T / X))
  rw [← add_val fm] at em
  have hmb := abs_le_of_sub em
  have hem := abs_add_le (val e) (val (d + T / X))
  have hem' : |val e + val (d + T / X)| ≤ 2 ^ 20 := by linarith only [hem, hmb, hdc, hc2, hdb, he, hrx]
  obtain ⟨ff, vf, -⟩ := op_add fe fm (hem'.trans (le_trans (by norm_num) b1000))
  have ef := rn_err (val e + val (d + T / X))
  rw [← vf] at ef
  have hfb := abs_le_of_sub ef
  have hsb := abs_le_of_sub ee
  have hsf := abs_add_le (val s) (val (e + (d + T / X)))
  obtain ⟨fr, vr, -⟩ := op_add fs ff (le_trans (by linarith only [hsf, hfb, hsb, hem', hrx] :
    |val s + val (e + (d + T / X))| ≤ 2 ^ 100) b1000)
  refine ⟨fr, ?_⟩
  rw [vr]
  refine faithful ?_
  have fin := far_real (v := log1pmxR (val x)) rfl hr hℓ hL' hε ec p pd he em ef
  rw [show val rh - val x - val e = val s by linarith only [ve]] at fin
  have hu := ulp_ge (log1pmxR (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  linarith only [fin, hu]

end Mathri.Special.Log1pmx.F64
