/-
The binary64 `lambertw0` near zero (docs/lambertw0.md): for `2^-60 ≤ |x| ≤ 1/16`

    W₀(x) ≈ x + l,   l = x³·(q1 + q2·x + … + q16·x^15) - x²

by Estrin's scheme, with FMA (`f`), where `l` is one operation on the exact square, or without. The check `serOK` bounds
the rounding errors relatively to `x²`, and the polynomial by the derivative of `log b + x·b`, whose zero is `W₀(x)/x`.
-/
module

public import Mathri.Special.Lambertw0.F64.Near
public import Mathri.Special.Lambertw0.F64.Ker
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Erf Mathri.Atan Mathri.Special.Erfinv FloatLib.Floats

set_option exponentiation.threshold 2000

/-- With FMA. -/
def seOps : List SL.Op := sl% [x, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16] {
  x2 := x * x;
  a0 := fma(x, q2, q1);
  a1 := fma(x, q4, q3);
  a2 := fma(x, q6, q5);
  a3 := fma(x, q8, q7);
  a4 := fma(x, q10, q9);
  a5 := fma(x, q12, q11);
  a6 := fma(x, q14, q13);
  a7 := fma(x, q16, q15);
  x4 := x2 * x2;
  x3 := x * x2;
  b0 := fma(x2, a1, a0);
  b1 := fma(x2, a3, a2);
  b2 := fma(x2, a5, a4);
  b3 := fma(x2, a7, a6);
  x8 := x4 * x4;
  d0 := fma(x4, b1, b0);
  d1 := fma(x4, b3, b2);
  q := fma(x8, d1, d0);
  t := x3 * q;
  l := fma(-x, x, t); }

/-- Without FMA. -/
def seOpsN : List SL.Op := sl% [x, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16] {
  x2 := x * x;
  m0 := x * q2;
  a0 := m0 + q1;
  m1 := x * q4;
  a1 := m1 + q3;
  m2 := x * q6;
  a2 := m2 + q5;
  m3 := x * q8;
  a3 := m3 + q7;
  m4 := x * q10;
  a4 := m4 + q9;
  m5 := x * q12;
  a5 := m5 + q11;
  m6 := x * q14;
  a6 := m6 + q13;
  m7 := x * q16;
  a7 := m7 + q15;
  x4 := x2 * x2;
  x3 := x * x2;
  n0 := x2 * a1;
  b0 := n0 + a0;
  n1 := x2 * a3;
  b1 := n1 + a2;
  n2 := x2 * a5;
  b2 := n2 + a4;
  n3 := x2 * a7;
  b3 := n3 + a6;
  x8 := x4 * x4;
  p0 := x4 * b1;
  d0 := p0 + b0;
  p1 := x4 * b3;
  d1 := p1 + b2;
  r := x8 * d1;
  q := r + d0;
  t := x3 * q;
  l := t - x2; }

/-- The inputs, the latest first. -/
def seIn (qs : List ℕ) (x : Binary64) : List Binary64 := qs.reverse.map SL.word ++ [x]

/-- `x + l`. -/
def seSum (f : Bool) (qs : List ℕ) (x : Binary64) : Binary64 :=
  x + (SL.run (if f then seOps else seOpsN) (seIn qs x)).getD 0 (SL.word 0)

/-- The polynomial of `W₀(x)/x`. -/
def sePoly (qs : List ℕ) : List ℚ := 1 :: -1 :: qs.map dq

/-- `x` in units of `ρ = |x|`, `2^-60 ≤ ρ ≤ 2^-4`. -/
def seCfg : SL.Cfg := ⟨2 ^ 252, 60⟩
def seAV : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 1074⟩

/-- The rounding errors of `l`. -/
def seOK1 (ops : List SL.Op) (qs : List ℕ) (Er : ℕ) : Bool :=
  match qs.reverse.mapM SL.cst with
  | none => false
  | some as => match SL.absRun seCfg ops (as ++ [seAV]) with
    | some (l :: _) => decide (l.p = 2 ∧ l.e ≤ Er)
    | _ => false

/-- The derivative of `log b + x·b`, times `b`. -/
def seD (b : List ℚ) : List ℚ := padd (pmul (pder b) (padd [1] (0 :: b))) (pmul b b)

/-- The check: the constants, the bound `D/2^G` of `seD`, the rounding errors `Er/2^256`. -/
def serOK (qs : List ℕ) (G D Er : ℕ) : Bool :=
  decide (qs.length = 16) && qs.all isFinW && seOK1 seOps qs Er && seOK1 seOpsN qs Er &&
    supQ G (seD (sePoly qs)) (2 ^ 36) D && decide (9 / 10 ≤ plow (sePoly qs) (1 / 16)) &&
    decide (pabs (sePoly qs) (1 / 16) ≤ 2) &&
    decide ((D : ℚ) / 2 ^ G ≤ 1 / 2 ^ 57) && decide (Er ≤ 3 * 2 ^ 203)

private theorem goods_append {ρ : ℝ} {a : SL.AV} {v : Binary64} {V : ℝ} (h : a.Good ρ v V) : ∀ {as : List SL.AV}
    {vs : List Binary64} {Vs : List ℝ}, SL.Goods ρ as vs Vs → SL.Goods ρ (as ++ [a]) (vs ++ [v]) (Vs ++ [V])
  | [], [], [], _ => ⟨h, trivial⟩
  | _ :: _, _ :: _, _ :: _, g => ⟨g.1, goods_append h g.2⟩

private theorem se_irun (f : Bool) (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 : ℕ) (x : Binary64) (X : ℝ) :
    (SL.irun (if f then seOps else seOpsN) (seIn [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16] x)
      ([w16, w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1].map wv ++ [X])).getD 0 0 =
    (let p := X * (X * X) * (X * X * (X * X) * (X * X * (X * X)) *
        (X * X * (X * X) * (X * X * (X * wv w16 + wv w15) + (X * wv w14 + wv w13)) + (X * X * (X * wv w12 + wv w11) + (X * wv w10 + wv w9))) +
        (X * X * (X * X) * (X * X * (X * wv w8 + wv w7) + (X * wv w6 + wv w5)) + (X * X * (X * wv w4 + wv w3) + (X * wv w2 + wv w1))))
      if f then -X * X + p else p - X * X) := by
  cases f <;> rfl

/-- `W₀(x)/x` solves `log b + x·b = 0`. -/
theorem ratio_spec {x : ℝ} (h : -(Real.exp 1)⁻¹ ≤ x) (h0 : x ≠ 0) :
    0 < lambertW0 x / x ∧ Real.log (lambertW0 x / x) + x * (lambertW0 x / x) = 0 := by
  obtain ⟨-, e⟩ := lambertW0_spec h
  have hq : lambertW0 x / x = Real.exp (-lambertW0 x) := by
    rw [div_eq_iff h0, Real.exp_neg]
    have := (Real.exp_pos (lambertW0 x)).ne'
    field_simp
    linarith only [e]
  refine ⟨by rw [hq]; exact Real.exp_pos _, ?_⟩
  rw [mul_div_cancel₀ _ h0]
  conv_lhs => rw [hq, Real.log_exp]
  ring

/-- **Near zero.** -/
theorem ser_spec (f : Bool) {qs : List ℕ} {G D Er : ℕ} (h : serOK qs G D Er = true) {x : Binary64} (fx : Fin64 x)
    (h0 : 1 / 2 ^ 60 ≤ |val x|) (h1 : |val x| ≤ 1 / 16) :
    Fin64 (seSum f qs x) ∧ |val (seSum f qs x) - lambertW0 (val x)| ≤ ulp (lambertW0 (val x)) := by
  simp only [serOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, hf⟩, k1⟩, k2⟩, hD⟩, hb⟩, hb2⟩, hDs⟩, hEs⟩ := h
  have ax : 0 < |val x| := lt_of_lt_of_le (by positivity) h0
  have x0 : val x ≠ 0 := abs_pos.1 ax
  -- the kernel
  have hk : seOK1 (if f then seOps else seOpsN) qs Er = true := by cases f <;> assumption
  unfold seOK1 at hk
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i as has
  split at hk
  swap
  · exact absurd hk Bool.false_ne_true
  rename_i l rest hrs
  obtain ⟨hp, hE⟩ := of_decide_eq_true hk
  have ok : seCfg.Ok |val x| := ⟨ax.le, h1.trans (by norm_num), by
    rw [SL.S_eq]; unfold seCfg; push_cast
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq (by norm_num)), .inr (by
    unfold seCfg; rwa [div_le_iff₀ (by positivity)] at h0)⟩
  have gx : seAV.Good |val x| x (val x) := by
    refine ⟨fx, ?_, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩ <;> rw [SL.S_eq] <;> simp only [seAV, pow_one] <;> push_cast
    · refine le_of_eq ?_; norm_num; ring
    · refine le_of_eq ?_; norm_num; ring
    · rw [sub_self, abs_zero, zero_mul, zero_mul]
  have g0 : SL.Goods |val x| (as ++ [seAV]) (qs.reverse.map SL.word ++ [x]) (qs.reverse.map wv ++ [val x]) :=
    goods_append gx (goods_cst has)
  have g := SL.absRun_last ok g0 hrs
  have hs : (SL.run (if f then seOps else seOpsN) (seIn qs x)).getD 0 (SL.word 0) =
    (SL.run (if f then seOps else seOpsN) (qs.reverse.map SL.word ++ [x])).getD 0 (SL.word 0) := rfl
  have hI : (SL.irun (if f then seOps else seOpsN) (qs.reverse.map SL.word ++ [x]) (qs.reverse.map wv ++ [val x])).getD 0 0 =
      val x * pv (sePoly qs) (val x) - val x := by
    match qs, hl with
    | [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16], _ =>
      have hd : ∀ w ∈ [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16], wv w = dq w := fun w hw =>
        wv_dq (List.all_eq_true.1 hf w hw)
      simp only [List.forall_mem_cons] at hd
      obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, -⟩ := hd
      refine (se_irun f w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 x (val x)).trans ?_
      rw [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16]
      simp only [sePoly, List.map_cons, List.map_nil, pv_cons, pv_nil]
      cases f <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> ring
  have k := g.2.e
  rw [hI, hp, SL.S_eq] at k
  unfold seSum
  rw [hs]
  set L := (SL.run (if f then seOps else seOpsN) (qs.reverse.map SL.word ++ [x])).getD 0 (SL.word 0)
  have fL : Fin64 L := g.1
  have hE' : (l.e : ℝ) ≤ 3 * 2 ^ 203 := by exact_mod_cast hE.trans hEs
  have kL : |val L - (val x * pv (sePoly qs) (val x) - val x)| ≤ 3 / 2 ^ 53 * |val x| ^ 2 := by
    have : |val L - (val x * pv (sePoly qs) (val x) - val x)| * 2 ^ 256 ≤ 3 * 2 ^ 203 * |val x| ^ 2 :=
      k.trans (mul_le_mul_of_nonneg_right hE' (by positivity))
    refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) (show (0 : ℝ) < 2 ^ 256 by positivity)
    ring
  -- the polynomial
  have he : -(Real.exp 1)⁻¹ ≤ val x := by
    have a := Real.exp_one_lt_d9
    have : (1 : ℝ) / 16 ≤ (Real.exp 1)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith only [a]
    linarith only [this, (abs_le.1 h1).1]
  obtain ⟨b0, b1⟩ := ratio_spec he x0
  set w := lambertW0 (val x) with hw
  have xr : |val x| ≤ ((1 / 16 : ℚ) : ℝ) := by push_cast; exact h1
  have hbr : (9 / 10 : ℝ) ≤ plow (sePoly qs) (1 / 16) := by
    have := (Rat.cast_le (K := ℝ)).2 hb; push_cast at this; exact this
  have hP : ∀ t : ℝ, |t| ≤ |val x| → 9 / 10 ≤ pv (sePoly qs) t := fun t ht => hbr.trans (plow_le (ht.trans xr) _)
  have hDs' := (Rat.cast_le (K := ℝ)).2 hDs
  push_cast at hDs'
  have hS : |Real.log (pv (sePoly qs) (val x)) + val x * pv (sePoly qs) (val x)| ≤ 10 / 9 / 2 ^ 57 * |val x| := by
    have n := near_zero (S := fun t => Real.log (pv (sePoly qs) t) + id t * pv (sePoly qs) t)
      (S' := fun t => pv (seD (sePoly qs)) t / pv (sePoly qs) t) (r := |val x|) (L := 10 / 9 / 2 ^ 57)
      (fun t ht => by
        have a : 0 < pv (sePoly qs) t := lt_of_lt_of_le (by norm_num) (hP t ht)
        have d := hasDerivAt_pv t (sePoly qs)
        refine ((d.log a.ne').add ((hasDerivAt_id t).mul d)).congr_deriv ?_
        simp only [seD, pv_padd, pv_pmul, pv_cons, pv_nil, id]
        push_cast
        field_simp
        ring)
      (fun t ht => by
        have a := hP t ht
        have a0 : 0 < pv (sePoly qs) t := lt_of_lt_of_le (by norm_num) a
        rw [abs_div, abs_of_pos a0, div_le_iff₀ a0]
        have s := supQ_spec hD (v := t) (by
          refine (ht.trans h1).trans (le_of_eq ?_); push_cast; norm_num)
        have := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 10 / 9 / 2 ^ 57 by positivity)
        linarith only [s, hDs', this]) le_rfl
    simpa only [id, pv_zero, sePoly, List.headD_cons, Rat.cast_one, Real.log_one, zero_mul, add_zero, sub_zero] using n
  have x8 : |val x| ≤ 1 / 8 := h1.trans (by norm_num)
  have bP := hP (val x) le_rfl
  have bP0 : 0 < pv (sePoly qs) (val x) := lt_of_lt_of_le (by norm_num) bP
  -- both ratios are below `2`
  have bP2 : pv (sePoly qs) (val x) ≤ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hb2; push_cast at this
    exact (le_abs_self _).trans ((abs_pv_le xr _).trans this)
  obtain ⟨w1, we⟩ := lambertW0_spec he
  rw [← hw] at w1 we
  have wl : -1 / 2 ≤ w := by
    by_contra hc
    rw [not_le] at hc
    have a := Real.exp_le_exp.2 w1
    have b := Real.exp_neg_one_gt_d9
    have c := mul_le_mul_of_nonneg_right hc.le (Real.exp_pos w).le
    linarith only [a, b, c, we, (abs_le.1 h1).1]
  have hq : w / val x = Real.exp (-w) := by
    rw [div_eq_iff x0, Real.exp_neg, ← we]
    have := (Real.exp_pos w).ne'
    field_simp
  have b2 : w / val x ≤ 2 := by
    rw [hq]
    have a := Real.exp_le_exp.2 (show -w ≤ 1 / 2 by linarith only [wl])
    have b : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have c := Real.exp_one_lt_d9
    nlinarith only [a, b, c, Real.exp_pos (1 / 2)]
  have n := near_ratio bP0 b0 bP2 b2 x8 rfl b1
  -- together
  have hu := ulp_ge w
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have ew : w = val x * (w / val x) := by field_simp
  have wb : 8 / 9 * |val x| ≤ |w| := by
    rw [ew, abs_mul, abs_of_pos b0, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ ax.le
    have := (abs_le.1 n).2
    linarith only [this, hS, bP, x8, ax]
  have e1 : |val x * pv (sePoly qs) (val x) - w| ≤ 5 / 2 ^ 57 * |val x| ^ 2 := by
    conv_lhs => rw [ew]
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left (n.trans (mul_le_mul_of_nonneg_left hS (by norm_num))) ax.le
    refine this.trans ?_
    rw [show |val x| * (4 * (10 / 9 / 2 ^ 57 * |val x|)) = 40 / 9 / 2 ^ 57 * |val x| ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have e2 : |val x + val L - w| ≤ 1 / 2 ^ 55 * |val x| := by
    rw [show val x + val L - w = (val L - (val x * pv (sePoly qs) (val x) - val x)) + (val x * pv (sePoly qs) (val x) - w) by ring]
    refine (abs_add_le _ _).trans ((add_le_add kL e1).trans ?_)
    have : |val x| ^ 2 ≤ 1 / 16 * |val x| := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h1 ax.le
    linarith only [this, ax]
  have e3 : |val x + val L| ≤ 1 := by
    have t := abs_add_le (val x + val L - w) (val x - (val x - w))
    rw [show val x + val L - w + (val x - (val x - w)) = val x + val L by ring, show val x - (val x - w) = w by ring] at t
    have : |w| ≤ 1 / 8 := by
      rw [ew, abs_mul, abs_of_pos b0]
      have := mul_le_mul h1 b2 b0.le (by norm_num)
      linarith only [this]
    linarith only [t, e2, this, h1]
  obtain ⟨fs, vs⟩ := add_ok fx fL (e3.trans (by norm_num))
  refine ⟨fs, ?_⟩
  rw [vs]
  refine faithful (e2.trans ?_)
  linarith only [hu, wb, ax]

end Mathri.Special.Lambertw0.F64
