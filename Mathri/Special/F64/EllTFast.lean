/-
The sum `T` of the fast path of `E`: two terms in pairs, the second with the last `U`, known to `0.62` units only
(`fastTT`, `fastTT_near`).
-/
module

public import Mathri.Special.F64.EllAccS
import Mathri.Special.F64.Plain
import Mathri.Special.Real.EllGaussB
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `α²` and `T`: `g` the start, `U` the last. -/
def fastTT (b : Bool) (k : Binary64) (s s2 c : Pair) (g : GVars) (U : Pair) : Pair × Pair :=
  let h := gStep b s s2 g
  let W := pMul b h.a h.a
  (W, pAd2 (tTerm b s c (pSqD b k) g.U (pAd2 g.U g.V)) (tTerm b s (pSqrt b h.C2) (dSq W g.b) h.U U))

variable {ps ps2 pc : Pair} {g : GVars} {k : Binary64} {s c b₀ N V : ℝ}

/-- The first term. -/
theorem fastT0 (b : Bool) (G : GPr 68 ps ps2 g s 1 b₀ N V c) (hc : Pr 0 62 pc c) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (hb : b₀ ^ 2 = 1 - val k ^ 2) (N1 : 9 / 10 ≤ N) :
    let t := tTerm b ps pc (pSqD b k) g.U (pAd2 g.U g.V)
    Fin64 t.1 ∧ Fin64 t.2 ∧ |val t.2| ≤ 12 / 2 ^ 53 * s ∧ |val t.1 + val t.2 - (1 ^ 2 - b₀ ^ 2) * s * c / (N * (N + V))| ≤ 1 / 2 ^ 88 * s := by
  intro t
  have z := G.z.toGSt
  have s0 := G.hs.pos
  have c0 := hc.pos
  have N0 := z.U0
  have V0 := z.V0
  have V9 : V ≤ 9 / 8 := z.VU.trans G.z.U1
  have hY := (G.hU.ad2 G.hV (by norm_num) (by norm_num) (by linarith only [G.z.U1, V9])).toPr
  have s2 := G.z.s2
  have Q1 : s * c / (N * (N + V)) ≤ 112 / 100 * s := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left z.CU s0.le
    have h2 := mul_le_mul_of_nonneg_left N1 (mul_nonneg s0.le N0.le)
    have : 0 ≤ s * N * V := by positivity
    linarith only [h1, h2, this, mul_pos s0 N0]
  have := pSqD_near b fk k0 k1
  obtain ⟨o1, o2, o3, o4⟩ := tTerm_near b (K := 70) (G.hs.mono (by norm_num) le_rfl) (hc.mono (by norm_num) (by norm_num)) this (G.hU.mono (by norm_num) (by norm_num))
    (hY.mono (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by positivity) (by norm_num) ((mul_le_mul s2 (z.CU.trans G.z.U1) c0.le (by norm_num)).trans (by norm_num))
    ((mul_le_mul G.z.U1 (show N + V ≤ 9 / 4 by linarith only [G.z.U1, V9]) (by positivity) (by norm_num)).trans (by norm_num)) (Q1.trans (by linarith only [s2]))
  refine ⟨o1, o2, o3.trans (by linarith only [Q1, s0]), ?_⟩
  rw [hb, show (1 ^ 2 - (1 - val k ^ 2)) * s * c / (N * (N + V)) = s * c * val k ^ 2 / (N * (N + V)) by ring]
  refine o4.trans ?_
  have := mul_le_mul_of_nonneg_left Q1 (show (0 : ℝ) ≤ 102 / 100 * (1 / 2 ^ 100) + (6 * 70 + 400) / 2 ^ 100 by norm_num)
  linarith only [this, s0]

/-- The second term, `U'` for the last `U`. -/
theorem fastT1 (b : Bool) (G : GPr 68 ps ps2 g s 1 b₀ N V c) {pU : Pair} {X U' : ℝ} (hX : Prn 0 30 pU X) (eX : |X - U'| ≤ 6131 / 10000 / 2 ^ 53 * U')
    (b1 : 53673 / 100000 ≤ b₀) (aU : 7502 / 10000 ≤ U') (UU : U' ≤ 9 / 8) :
    let h := gStep b ps ps2 g
    let t := tTerm b ps (pSqrt b h.C2) (dSq (pMul b h.a h.a) g.b) h.U pU
    Fin64 t.1 ∧ Fin64 t.2 ∧ |val t.2| ≤ 12 / 2 ^ 53 * s ∧
      |val t.1 + val t.2 - (((1 + b₀) / 2) ^ 2 - b₀) * s * gC s 1 b₀ N V c / ((N + V) / 2 * U')| ≤ 4395 / 100000 / 2 ^ 53 * s := by
  intro h t
  have H := G.next b (by norm_num)
  have z := H.z.toGSt
  norm_num only at H
  have s0 := G.hs.pos
  have s9 := G.z.s2
  have b9 : b₀ ≤ 1 := G.z.ab
  have hC := H.hC.sqrt b (n := 62) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.sqrt_sq z.C0] at hC
  have C0 := hC.pos
  have m := H.ha.mul b H.ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    have : (1 + b₀) / 2 * ((1 + b₀) / 2) ≤ 1 * 1 := mul_le_mul (by linarith only [b9]) (by linarith only [b9]) (by linarith only [b1]) (by norm_num)
    linarith only [this])
  rw [← sq] at m
  have hD := dSq_near (K := 1860) (m.toPr.mono (by norm_num) le_rfl) (G.hb.mono (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (pow_le_one₀ (by linarith only [b1]) (by linarith only [b9])) b9
  have CU := z.CU
  have U0 := z.U0
  have U9 := H.z.U1
  have eX' := abs_le.1 eX
  have X1 : X ≤ 5 / 4 := by linarith only [eX'.2, UU]
  have X0 : 75019 / 100000 ≤ X := by linarith only [eX'.1, aU]
  have Xp : 0 < X := by linarith only [X0]
  have Up : 0 < U' := by linarith only [aU]
  have Q0 : 0 < s * gC s 1 b₀ N V c / ((N + V) / 2 * X) := by positivity
  have Q1 : s * gC s 1 b₀ N V c / ((N + V) / 2 * X) ≤ 1333 / 1000 * s := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left CU s0.le
    have h2 := mul_le_mul_of_nonneg_left X0 (mul_nonneg s0.le U0.le)
    linarith only [h1, h2, mul_pos s0 U0]
  obtain ⟨o1, o2, o3, o4⟩ := tTerm_near b (K := 914) H.hs (hC.mono (by norm_num) (by norm_num)) hD (H.hU.mono le_rfl (by norm_num))
    (hX.toPr.mono (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((mul_le_mul s9 (CU.trans U9) C0.le (by norm_num)).trans (by norm_num))
    ((mul_le_mul U9 X1 Xp.le (by norm_num)).trans (by norm_num)) (Q1.trans (by linarith only [s9]))
  refine ⟨o1, o2, o3.trans (by linarith only [Q1, s0]), ?_⟩
  have D0 : 0 ≤ ((1 + b₀) / 2) ^ 2 - b₀ := by linarith only [sq_nonneg ((1 - b₀) / 2)]
  have D1 : ((1 + b₀) / 2) ^ 2 - b₀ ≤ 5366 / 100000 := by
    have := pow_le_pow_left₀ (show 0 ≤ (1 - b₀) / 2 by linarith only [b9]) (show (1 - b₀) / 2 ≤ 231635 / 1000000 by linarith only [b1]) 2
    linarith only [this]
  have ex : s * gC s 1 b₀ N V c * (((1 + b₀) / 2) ^ 2 - b₀) / ((N + V) / 2 * X) - (((1 + b₀) / 2) ^ 2 - b₀) * s * gC s 1 b₀ N V c / ((N + V) / 2 * U') =
      (((1 + b₀) / 2) ^ 2 - b₀) * (s * gC s 1 b₀ N V c / ((N + V) / 2 * X)) * ((U' - X) / U') := by
    field_simp
  have dX : |(U' - X) / U'| ≤ 6131 / 10000 / 2 ^ 53 := by
    rw [abs_div, abs_of_pos Up, div_le_iff₀ Up, abs_sub_comm]; exact eX
  have hd : |s * gC s 1 b₀ N V c * (((1 + b₀) / 2) ^ 2 - b₀) / ((N + V) / 2 * X) - (((1 + b₀) / 2) ^ 2 - b₀) * s * gC s 1 b₀ N V c / ((N + V) / 2 * U')| ≤ 4387 / 100000 / 2 ^ 53 * s := by
    rw [ex, abs_mul, abs_of_nonneg (mul_nonneg D0 Q0.le)]
    have := mul_le_mul (mul_le_mul D1 Q1 Q0.le (by norm_num)) dX (abs_nonneg _) (by positivity)
    linarith only [this, s0]
  have t4 := mul_le_mul_of_nonneg_left Q1 (show (0 : ℝ) ≤ 102 / 100 * ((2 * 1860 + 80) / 2 ^ 100) + (6 * 914 + 400) / 2 ^ 100 by norm_num)
  have o4 := abs_le.1 (o4.trans t4)
  have hd := abs_le.1 hd
  rw [abs_le]
  constructor <;> linarith only [o4.1, o4.2, hd.1, hd.2, s0]

/-- **`T` and `α²`.** -/
theorem fastTT_near (b : Bool) (G : GPr 68 ps ps2 g s 1 b₀ N V c) (hc : Pr 0 62 pc c) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (hb : b₀ ^ 2 = 1 - val k ^ 2) (N1 : 9 / 10 ≤ N) {pU : Pair} {X : ℝ}
    (hX : Prn 0 30 pU X) (eX : |X - ((N + V) / 2 + gV s 1 b₀ N V c) / 2| ≤ 6131 / 10000 / 2 ^ 53 * (((N + V) / 2 + gV s 1 b₀ N V c) / 2)) (b1 : 53673 / 100000 ≤ b₀)
    (aU : 7502 / 10000 ≤ ((N + V) / 2 + gV s 1 b₀ N V c) / 2) (UU : ((N + V) / 2 + gV s 1 b₀ N V c) / 2 ≤ 9 / 8)
    (NN : (1 - 1 / 2 ^ 40) * 1 ≤ N) (UN : (1 - 1 / 2 ^ 40) * ((1 + b₀) / 2) ≤ (N + V) / 2) :
    Prn 1860 56 (fastTT b k ps ps2 pc g pU).1 (((1 + b₀) / 2) ^ 2) ∧
      (Fin64 (fastTT b k ps ps2 pc g pU).2.1 ∧ Fin64 (fastTT b k ps ps2 pc g pU).2.2) ∧ |val (fastTT b k ps ps2 pc g pU).2.2| ≤ 5 / 2 ^ 53 * s ∧
      |val (fastTT b k ps ps2 pc g pU).2.1 + val (fastTT b k ps ps2 pc g pU).2.2 -
        (0 + 2 ^ 0 * ((1 ^ 2 - b₀ ^ 2) * s * c / (N * (N + V))) + 2 ^ 1 * ((((1 + b₀) / 2) ^ 2 - √(1 * b₀) ^ 2) * s * gC s 1 b₀ N V c / ((N + V) / 2 * ((N + V) / 2 + gV s 1 b₀ N V c))))| ≤
        44 / 1000 / 2 ^ 53 * s ∧
      0 ≤ 0 + 2 ^ 0 * ((1 ^ 2 - b₀ ^ 2) * s * c / (N * (N + V))) + 2 ^ 1 * ((((1 + b₀) / 2) ^ 2 - √(1 * b₀) ^ 2) * s * gC s 1 b₀ N V c / ((N + V) / 2 * ((N + V) / 2 + gV s 1 b₀ N V c))) ∧
      0 + 2 ^ 0 * ((1 ^ 2 - b₀ ^ 2) * s * c / (N * (N + V))) + 2 ^ 1 * ((((1 + b₀) / 2) ^ 2 - √(1 * b₀) ^ 2) * s * gC s 1 b₀ N V c / ((N + V) / 2 * ((N + V) / 2 + gV s 1 b₀ N V c))) ≤ 45 / 100 * s := by
  have z := G.z.toGSt
  have zn := z.next
  have s0 := G.hs.pos
  have s9 := G.z.s2
  have sl := G.z.s1
  have b9 : b₀ ≤ 1 := z.ab
  have b0 := z.b0
  obtain ⟨p1, p2, p3, p4⟩ := fastT0 b G hc fk k0 k1 hb N1
  obtain ⟨q1, q2, q3, q4⟩ := fastT1 b G hX eX b1 aU UU
  have H := G.next b (by norm_num)
  norm_num only at H
  have m := H.ha.mul b H.ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    have : (1 + b₀) / 2 * ((1 + b₀) / 2) ≤ 1 * 1 := mul_le_mul (by linarith only [b9]) (by linarith only [b9]) (by linarith only [b1]) (by norm_num)
    linarith only [this])
  rw [← sq] at m
  have t0 := z.term_le (ρ := 53673 / 100000) NN (by rw [mul_one]; exact b1) (by norm_num)
  have rr := ratio_next (ρ := 53673 / 100000) (σ := 95347 / 100000) one_pos z.ab (by rw [mul_one]; exact b1) (by norm_num) (by norm_num) (by norm_num)
  have t1 := zn.term_le UN rr (by norm_num)
  have sr : √(1 * b₀) ^ 2 = b₀ := by rw [Real.sq_sqrt (by linarith only [b0]), one_mul]
  rw [sr] at t1 ⊢
  have ex : (((1 + b₀) / 2) ^ 2 - b₀) * s * gC s 1 b₀ N V c / ((N + V) / 2 * (((N + V) / 2 + gV s 1 b₀ N V c) / 2)) =
      2 ^ 1 * ((((1 + b₀) / 2) ^ 2 - b₀) * s * gC s 1 b₀ N V c / ((N + V) / 2 * ((N + V) / 2 + gV s 1 b₀ N V c))) := by
    have := zn.U0.ne'; have : (N + V) / 2 + gV s 1 b₀ N V c ≠ 0 := by have := zn.U0; have := zn.V0; positivity
    field_simp
  rw [ex] at q4
  generalize (((1 + b₀) / 2) ^ 2 - b₀) * s * gC s 1 b₀ N V c / ((N + V) / 2 * ((N + V) / 2 + gV s 1 b₀ N V c)) = Q1 at *
  have t1' : 0 ≤ 2 ^ 1 * Q1 ∧ 2 ^ 1 * Q1 ≤ 92 / 1000 * s := by
    have := mul_le_mul_of_nonneg_right (show (1 + b₀) / 2 ≤ 1 by linarith only [b9]) s0.le
    exact ⟨mul_nonneg (by norm_num) t1.1, by linarith only [t1.2, this, s0]⟩
  rw [zero_add, pow_zero, one_mul]
  unfold fastTT
  dsimp only
  generalize (1 ^ 2 - b₀ ^ 2) * s * c / (N * (N + V)) = T0 at *
  have r := ad2_raw (l := 1) (B := s) (B' := s) p1 p2 q1 q2 (by rw [abs_of_nonneg t0.1]; linarith only [t0.2, s0]) (by rw [abs_of_nonneg t1'.1]; linarith only [t1'.2, s0])
    (p3.trans (by linarith only [s0])) (q3.trans (by linarith only [s0])) (by norm_num) p4 q4 (by linarith only [s0]) (by linarith only [s0]) (by linarith only [s9])
    (by linarith only [sl, (by norm_num : (1 : ℝ) / 2 ^ 180 ≤ 1 / 2 ^ 62)]) (by rw [abs_of_nonneg (add_nonneg t0.1 t1'.1)]; linarith only [t0.2, t1'.2, s0]) (by linarith only [s0]) (by linarith only [s0]) (by linarith only [s0])
    (by linarith only [s0])
  exact ⟨m.mono' (by norm_num), ⟨r.fh, r.fl⟩, r.ln.trans (by linarith only [s0]), r.err.trans (by linarith only [s0]), add_nonneg t0.1 t1'.1, by linarith only [t0.2, t1'.2, s0]⟩

end Mathri.Special.F64
