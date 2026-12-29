/-
`Ci(a)` for `8 ≤ a ≤ 2^59` (docs/ci.md): `(F·sin a - G·cos a)/a`, `F = a·f(a)` and `G = a·g(a)` from their rows at `u = RN(1/a)`
(`Mathri.Special.Si.F64.FarRow`), all in pairs (`cfarF`), as the difference is about 0 near the zeros of `Ci`; `1/a - u` is
corrected to first order. The value that is rounded is within `2^-57/a` of `Ci(a)` (`cfar_spec`).
-/
module

public import Mathri.Special.Si.F64.FarRow
public import Mathri.Special.Ci.F64.FarErr
import Mathri.Special.Ci.F64.FarReal
import Mathri.Special.Si.F64.Lip
import Mathri.F64.TwoProd
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Ci.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64 Mathri.Special.Si.F64
  Mathri.Special.SinInt FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `57/64` and `13/4`, about `(x·g)'` and `-(x·f)'/x` at `1/x`, `x` small. -/
def wK1 : ℕ := 0x3fec800000000000
def wK2 : ℕ := 0x400a000000000000

/-- `Ci(a)`, `S + s` and `C + c` its sine and cosine. -/
def cfarF (T : List (BitVec 64)) (b : Bool) (S s C c a : Binary64) : Binary64 :=
  let u := d64 wOne / a
  let F := fgRow T b 80 u
  let G := fgRow T b 97 u
  let X := S + s
  let Y := C + c
  let N := -G.1
  let n := -G.2
  let P := F.1 * S
  let Q := N * C
  let H := t2s P Q
  let E := H.2 + (mulE b F.1 S P + mulE b N C Q)
  let e := resF b a u
  let r := (u * e) * mad b (d64 wK2) (u * X) (d64 wK1 * Y)
  let l := (E - r) + (mad b F.1 s (F.2 * X) + mad b N c (n * Y))
  lastF b H.1 u (mad b H.1 e l)

/-! ## The whole -/

/-- `Ci(x) = (F·sin x - G·cos x)/x`. -/
theorem ci_eq {x : ℝ} (hx : 0 < x) : ciR x = 1 / x * (fw (1 / x) * Real.sin x - gw (1 / x) * Real.cos x) := by
  rw [ciR_eq_aux hx]
  unfold fw gw
  rw [one_div_one_div]
  have : x ≠ 0 := hx.ne'
  field_simp

/-- What the two parts of a sine or cosine are to be. -/
def PairOK (h l : Binary64) (v : ℝ) : Prop := Fin64 h ∧ Fin64 l ∧ |val h + val l - v| ≤ 41 / 2 ^ 64 * |v| ∧ |val l| ≤ 1 / 2 ^ 10 * |v|

private theorem pair_abs {h l : Binary64} {v : ℝ} (H : PairOK h l v) (h1 : |v| ≤ 1) :
    |val h + val l - v| ≤ 41 * (1 / 2 ^ 64) ∧ |val l| ≤ 1 / 2 ^ 10 ∧ |val h| ≤ 1.001 ∧
      Fin64 (h + l) ∧ |val (h + l) - (val h + val l)| ≤ 1 / 2 ^ 53 * (1001 / 1000) ∧ |val (h + l)| ≤ 1.0001 := by
  obtain ⟨f1, f2, e, l1⟩ := H
  have e' : |val h + val l - v| ≤ 41 * (1 / 2 ^ 64) := e.trans (by linarith only [h1])
  have l' : |val l| ≤ 1 / 2 ^ 10 := l1.trans (by linarith only [h1])
  have t1 := abs_le_of_sub e'
  have t2 := abs_sub (val h + val l) (val l)
  rw [add_sub_cancel_right] at t2
  have hs : |val h + val l| ≤ 1.00001 := by norm_num at t1 ⊢; linarith only [t1, h1]
  obtain ⟨f3, r⟩ := add_r f1 f2 hs (by norm_num)
  have t3 := abs_le_of_sub r
  refine ⟨e', l', ?_, f3, r.trans (by norm_num), ?_⟩
  · norm_num at t2 hs l' ⊢; linarith only [t2, hs, l']
  · norm_num at t3 hs ⊢; linarith only [t3, hs]

/-- **What is rounded for `Ci(a)`.** -/
theorem cfar_spec (b : Bool) {T : List (BitVec 64)} (HT : FGIn T) {S s C c a : Binary64} (fa : Fin64 a) (h0 : 8 ≤ val a) (h1 : val a ≤ 2 ^ 59) (hS : PairOK S s (Real.sin (val a)))
    (hC : PairOK C c (Real.cos (val a))) :
    Fin64 (cfarF T b S s C c a) ∧ ∃ w, val (cfarF T b S s C c a) = Model.roundAt fmt w ∧ |w - ciR (val a)| ≤ 127 / 2 ^ 64 * (1 / val a) := by
  have a0 : 0 < val a := by linarith only [h0]
  obtain ⟨fu, eu, u0, u1⟩ := inv_ok fa h0 h1
  have q1 : 1 / val a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h0
  have q0 : 0 < 1 / val a := by positivity
  have q2 : 1 / 2 ^ 59 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  have u00 : 0 < val (d64 wOne / a) := lt_of_lt_of_le (by positivity) u0
  obtain ⟨f1, f2, eF, lF⟩ := fRow_spec b HT fu u0 u1
  obtain ⟨g1, g2, eG, lG⟩ := gRow_spec b HT fu u0 u1
  have LF := fw_lip u00 (u1.trans (by norm_num)) q0 (q1.trans (by norm_num))
  have LG := gw_lip u00 (u1.trans (by norm_num)) q0 (q1.trans (by norm_num))
  have bF := fw_bd u00 (u1.trans (by norm_num))
  have bG := gw_bd u00 (u1.trans (by norm_num))
  have S1 := Real.abs_sin_le_one (val a)
  have C1 := Real.abs_cos_le_one (val a)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := pair_abs hS S1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := pair_abs hC C1
  obtain ⟨fS, fs, -, -⟩ := hS
  obtain ⟨fC, fc, -, -⟩ := hC
  rw [ci_eq a0]
  have hq : 1 / val a - val (d64 wOne / a) = 1 / val a * (1 - val a * val (d64 wOne / a)) := by field_simp
  have aa : |val a| ≤ 2 ^ 59 := by rwa [abs_of_pos a0]
  unfold cfarF
  dsimp only
  generalize 1 / val a = q at *
  generalize Real.sin (val a) = S0 at *
  generalize Real.cos (val a) = C0 at *
  generalize d64 wOne / a = u at *
  generalize fgRow T b 80 u = F at *
  generalize fgRow T b 97 u = G at *
  have au : |val u| ≤ 1 / 8 := by rwa [abs_of_pos u00]
  -- the residual
  have he : |1 - val a * val u| ≤ 1 / 2 ^ 53 * (1001 / 1000) := by
    have t : |q * (1 - val a * val u)| ≤ q * (1 / 2 ^ 53 * (1001 / 1000)) := by
      rw [← hq, abs_sub_comm]; refine eu.trans ?_
      norm_num at q2 ⊢; linarith only [q2]
    rw [abs_mul, abs_of_pos q0] at t
    exact le_of_mul_le_mul_left t q0
  obtain ⟨fe, ke⟩ := res_r b fa fu aa au (he.trans (by norm_num))
  generalize resF b a u = e at *
  generalize 1 - val a * val u = e0 at *
  have be : |val e| ≤ 1 / 2 ^ 52 := by have := abs_le_of_sub ke; norm_num at this he ⊢; linarith only [this, he]
  -- the leading parts
  have fN := neg_fin g1
  have fn := neg_fin g2
  have vN := val_neg g1
  have vn := val_neg g2
  generalize -G.1 = N at *
  generalize -G.2 = n at *
  have hN : |val N + val n + gw (val u)| ≤ 1 / 2 ^ 64 := by
    rw [vN, vn, show -val G.1 + -val G.2 + gw (val u) = -(val G.1 + val G.2 - gw (val u)) by ring, abs_neg]; exact eG
  have ln : |val n| ≤ 1 / 2 ^ 14 := by rw [vn, abs_neg]; exact lG
  clear vN vn g1 g2 eG lG G
  have b1 : |val F.1| ≤ 1.008 := by
    have t1 := abs_le_of_sub eF
    have t2 := abs_sub (val F.1 + val F.2) (val F.2)
    rw [add_sub_cancel_right] at t2
    norm_num at t1 t2 lF bF ⊢; linarith only [t1, t2, lF, bF]
  have b2 : |val N| ≤ 0.1565 := by
    have t1 := abs_sub (val N + val n + gw (val u)) (gw (val u) + val n)
    rw [show val N + val n + gw (val u) - (gw (val u) + val n) = val N by ring] at t1
    have t2 := abs_add_le (gw (val u)) (val n)
    norm_num at t1 t2 ln bG hN ⊢; linarith only [t1, t2, ln, bG, hN]
  obtain ⟨p1, p2, p3, p4⟩ := mulE_r b f1 fS b1 s3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p5, p6, p7, p8⟩ := mulE_r b fN fC b2 c3 (by norm_num) (by norm_num) (by norm_num)
  have m1 := M b1 s3
  have m2 := M b2 c3
  have b3 := abs_le_of_sub p3
  have b4 := abs_le_of_sub p7
  generalize mulE b F.1 S (F.1 * S) = e1 at *
  generalize mulE b N C (N * C) = e2 at *
  generalize F.1 * S = P at *
  generalize N * C = Q at *
  have hPQ : |val P + val Q| ≤ 1.17 := by
    have := abs_add_le (val P) (val Q); norm_num at this m1 m2 b3 b4 ⊢; linarith only [this, m1, m2, b3, b4]
  obtain ⟨f3, f4, v3, v4⟩ := t2s_spec p1 p5 ((show _ ≤ (2 : ℝ) by norm_num at m1 b3 ⊢; linarith only [m1, b3]).trans
    (by norm_num)) ((show _ ≤ (2 : ℝ) by norm_num at m2 b4 ⊢; linarith only [m2, b4]).trans (by norm_num))
  have e3 := r1 hPQ
  rw [← v3] at e3
  generalize t2s P Q = H at *
  have bH : |val H.1| ≤ 1.18 := by have := abs_le_of_sub e3; norm_num at this hPQ ⊢; linarith only [this, hPQ]
  have bE : |val H.2| ≤ 1.18 / 2 ^ 53 := by
    rw [show val H.2 = -(val H.1 - (val P + val Q)) by linarith only [v4], abs_neg]; exact e3.trans (by norm_num)
  have be1 : |val e1| ≤ 1.01 / 2 ^ 53 := by
    have := abs_le_of_sub p4; rw [abs_sub_comm] at p3; norm_num at this p3 ⊢; linarith only [this, p3]
  have be2 : |val e2| ≤ 0.16 / 2 ^ 53 := by
    have := abs_le_of_sub p8; rw [abs_sub_comm] at p7; norm_num at this p7 ⊢; linarith only [this, p7]
  -- the small parts
  have t := (abs_add_le (val e1) (val e2)).trans (add_le_add be1 be2)
  obtain ⟨f5, k5⟩ := add_r p2 p6 t (by norm_num)
  have b5 := abs_le_of_sub k5
  have t' := (abs_add_le (val H.2) (val (e1 + e2))).trans (add_le_add bE (b5.trans (add_le_add t le_rfl)))
  obtain ⟨f6, k6⟩ := add_r f4 f5 t' (by norm_num)
  have b6 := (abs_le_of_sub k6).trans (add_le_add t' le_rfl)
  have kE : |val (H.2 + (e1 + e2)) - (val H.2 + val e1 + val e2)| ≤ 1 / 2 ^ 100 := by
    rw [show val (H.2 + (e1 + e2)) - (val H.2 + val e1 + val e2) =
      (val (H.2 + (e1 + e2)) - (val H.2 + val (e1 + e2))) + (val (e1 + e2) - (val e1 + val e2)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add k6 k5).trans (by norm_num))
  generalize H.2 + (e1 + e2) = E at *
  -- the correction
  obtain ⟨w1, x1⟩ := of_decodes (w := wK1) (q := 57 / 64) (by decide +kernel)
  obtain ⟨w2, x2⟩ := of_decodes (w := wK2) (q := 13 / 4) (by decide +kernel)
  replace x1 : val (d64 wK1) = 57 / 64 := x1.trans (by push_cast; rfl)
  replace x2 : val (d64 wK2) = 13 / 4 := x2.trans (by push_cast; rfl)
  replace w1 : Fin64 (d64 wK1) := w1
  replace w2 : Fin64 (d64 wK2) := w2
  have y1 : |val (d64 wK1)| ≤ 57 / 64 := by rw [x1, abs_of_pos (by norm_num)]
  have y2 : |val (d64 wK2)| ≤ 13 / 4 := by rw [x2, abs_of_pos (by norm_num)]
  generalize d64 wK1 = K1 at *
  generalize d64 wK2 = K2 at *
  generalize S + s = X at *
  generalize C + c = Y at *
  obtain ⟨f7, k7⟩ := mul_r fu s4 au s6 (by norm_num)
  obtain ⟨f8, k8⟩ := mul_r w1 c4 y1 c6 (by norm_num)
  have b7 := (abs_le_of_sub k7).trans (add_le_add (M au s6) le_rfl)
  have b8 := (abs_le_of_sub k8).trans (add_le_add (M y1 c6) le_rfl)
  obtain ⟨f9, k9⟩ := mad_r b w2 f7 f8 y2 b7 b8 (by norm_num) (by norm_num)
  obtain ⟨f10, k10⟩ := mul_r fu fe au be (by norm_num)
  have b10 := (abs_le_of_sub k10).trans (add_le_add (M au be) le_rfl)
  have k9' : |val (mad b K2 (u * X) (K1 * Y)) - (13 / 4 * (val u * val X) + 57 / 64 * val Y)| ≤ 1 / 2 ^ 49 := by
    rw [x2] at k9; rw [x1] at k8
    rw [show val (mad b K2 (u * X) (K1 * Y)) - (13 / 4 * (val u * val X) + 57 / 64 * val Y) =
      (val (mad b K2 (u * X) (K1 * Y)) - (13 / 4 * val (u * X) + val (K1 * Y))) + 13 / 4 * (val (u * X) - val u * val X) +
      (val (K1 * Y) - 57 / 64 * val Y) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k9 (M (le_of_eq (abs_of_pos (by norm_num))) k7))) k8).trans ?_)
    norm_num
  have b9 : |13 / 4 * (val u * val X) + 57 / 64 * val Y| ≤ 1.3 :=
    (abs_add_le _ _).trans ((add_le_add (M (le_of_eq (abs_of_pos (by norm_num))) (M au s6)) (M (le_of_eq (abs_of_pos (by norm_num))) c6)).trans (by norm_num))
  have b9' := (abs_le_of_sub k9').trans (add_le_add b9 le_rfl)
  generalize mad b K2 (u * X) (K1 * Y) = T at *
  obtain ⟨f11, k11⟩ := mul_r f10 f9 b10 b9' (by norm_num)
  have b11 := (abs_le_of_sub k11).trans (add_le_add (M b10 b9') le_rfl)
  have kr : |val (u * e * T) - val u * val e * (13 / 4 * (val u * val X) + 57 / 64 * val Y)| ≤ 1 / 2 ^ 90 := by
    rw [show val (u * e * T) - val u * val e * (13 / 4 * (val u * val X) + 57 / 64 * val Y) =
      (val (u * e * T) - val (u * e) * val T) + (val (u * e) - val u * val e) * val T +
      val u * val e * (val T - (13 / 4 * (val u * val X) + 57 / 64 * val Y)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k11 (M k10 b9'))) (M (M au be) k9')).trans ?_)
    norm_num
  generalize u * e * T = r at *
  -- the low parts of the products
  obtain ⟨f12, k12⟩ := mul_r f2 s4 lF s6 (by norm_num)
  obtain ⟨f13, k13⟩ := mul_r fn c4 ln c6 (by norm_num)
  have b12 := (abs_le_of_sub k12).trans (add_le_add (M lF s6) le_rfl)
  have b13 := (abs_le_of_sub k13).trans (add_le_add (M ln c6) le_rfl)
  obtain ⟨f14, k14⟩ := mad_r b f1 fs f12 b1 s2 b12 (by norm_num) (by norm_num)
  obtain ⟨f15, k15⟩ := mad_r b fN fc f13 b2 c2 b13 (by norm_num) (by norm_num)
  have k14' : |val (mad b F.1 s (F.2 * X)) - (val F.1 * val s + val F.2 * val X)| ≤ 4.5 * (1 / 2 ^ 64) := by
    rw [show val (mad b F.1 s (F.2 * X)) - (val F.1 * val s + val F.2 * val X) =
      (val (mad b F.1 s (F.2 * X)) - (val F.1 * val s + val (F.2 * X))) + (val (F.2 * X) - val F.2 * val X) by ring]
    exact (abs_add_le _ _).trans ((add_le_add k14 k12).trans (by norm_num))
  have k15' : |val (mad b N c (n * Y)) - (val N * val c + val n * val Y)| ≤ 1.2 * (1 / 2 ^ 64) := by
    rw [show val (mad b N c (n * Y)) - (val N * val c + val n * val Y) =
      (val (mad b N c (n * Y)) - (val N * val c + val (n * Y))) + (val (n * Y) - val n * val Y) by ring]
    exact (abs_add_le _ _).trans ((add_le_add k15 k13).trans (by norm_num))
  have b14 : |val (mad b F.1 s (F.2 * X))| ≤ 1.071 / 1024 := by
    refine (abs_le_of_sub k14').trans ?_
    have := (abs_add_le _ _).trans (add_le_add (M b1 s2) (M lF s6))
    norm_num at this ⊢; linarith only [this]
  have b15 : |val (mad b N c (n * Y))| ≤ 0.22 / 1024 := by
    refine (abs_le_of_sub k15').trans ?_
    have := (abs_add_le _ _).trans (add_le_add (M b2 c2) (M ln c6))
    norm_num at this ⊢; linarith only [this]
  generalize mad b F.1 s (F.2 * X) = ls at *
  generalize mad b N c (n * Y) = lc at *
  obtain ⟨f16, k16⟩ := add_r f14 f15 ((abs_add_le _ _).trans (add_le_add b14 b15)) (by norm_num)
  have b16 := (abs_le_of_sub k16).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b14 b15)) le_rfl)
  obtain ⟨f17, k17⟩ := sub_r f6 f11 ((abs_sub _ _).trans (add_le_add b6 b11)) (by norm_num)
  have b17 := (abs_le_of_sub k17).trans (add_le_add ((abs_sub _ _).trans (add_le_add b6 b11)) le_rfl)
  obtain ⟨f18, k18⟩ := add_r f17 f16 ((abs_add_le _ _).trans (add_le_add b17 b16)) (by norm_num)
  have b18 := (abs_le_of_sub k18).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b17 b16)) le_rfl)
  have kl : |val (E - r + (ls + lc)) - (val H.2 + val e1 + val e2 - val r + (val ls + val lc))| ≤ 5.6 * (1 / 2 ^ 64) := by
    rw [show val (E - r + (ls + lc)) - (val H.2 + val e1 + val e2 - val r + (val ls + val lc)) =
      ((val (E - r + (ls + lc)) - (val (E - r) + val (ls + lc))) + (val (E - r) - (val E - val r))) +
      ((val E - (val H.2 + val e1 + val e2)) + (val (ls + lc) - (val ls + val lc))) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k18 k17)) ((abs_add_le _ _).trans (add_le_add kE k16))).trans (by norm_num))
  have b18' : |val (E - r + (ls + lc))| ≤ 1.3 / 1024 := b18.trans (by norm_num)
  generalize E - r + (ls + lc) = l at *
  obtain ⟨f19, k19⟩ := mad_r b f3 fe f18 bH be b18' (by norm_num) (by norm_num)
  have b19 : |val (mad b H.1 e l)| ≤ 1.4 / 1024 := by
    refine (abs_le_of_sub k19).trans ?_
    have := (abs_add_le _ _).trans (add_le_add (M bH be) b18')
    norm_num at this ⊢; linarith only [this]
  have key := far_real (U := 1 / 2 ^ 64) rfl q0 q1 u00 u1 hq he ke (F := val F.1) (f := val F.2) (N := val N) (n := val n) (S := val S) (s := val s)
    (C := val C) (c := val c) (S0 := S0) (C0 := C0) (f0 := fw (val u)) (g0 := gw (val u)) (fq := fw q) (gq := gw q) (X := val X) (Y := val Y)
    (P1 := val P) (P2 := val Q) (e1 := val e1) (e2 := val e2) (H := val H.1) (E := val H.2) (ls := val ls) (lc := val lc) (cr := val r) (l := val l)
    (k := val (mad b H.1 e l)) eF hN lF ln s1 c1 S1 C1 bF bG LF LG s5 c5 (p4.trans (by norm_num)) (p8.trans (by norm_num)) v4 k14' k15' kr kl
    (by rw [add_comm (val l)]; exact k19.trans (by norm_num)) (bH.trans (by norm_num)) b19
  obtain ⟨f20, w, vw, kw⟩ := last_r b f3 fu f19 (bH.trans (by norm_num)) u00 u1 b19
  refine ⟨f20, w, vw, ?_⟩
  have t := abs_add_le (w - val u * (val H.1 + val (mad b H.1 e l))) (val u * (val H.1 + val (mad b H.1 e l)) - q * (fw q * S0 - gw q * C0))
  rw [sub_add_sub_cancel] at t
  have uq : val u ≤ q * (1001 / 1000) := by
    have := (abs_le.1 eu).2; norm_num at this q2 ⊢; linarith only [this, q2]
  norm_num at t key kw q2 uq ⊢; linarith only [t, key, kw, q2, uq]

end Mathri.Special.Ci.F64
