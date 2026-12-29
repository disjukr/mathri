/-
The tangent of the shift of the angle in a pair (`fastT_near`), for `Mathri.Special.F64.EllFast`.
-/
module

public import Mathri.Special.F64.DqS
public import Mathri.Special.F64.Plain
public import Mathri.Special.F64.EllPoly
public import Mathri.Special.Real.EllGaussAng
import Mathri.F64.Exact
import Mathri.Real.Atan
import Mathri.Real.ArcTiny
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real _root_.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `t = s(ac - C)/(U + cC + as²)`. -/
def fastT (b : Bool) (s s2 c a U C : Pair) : Pair :=
  pDiv b (pMul b s (pAd2 (pMul b a c) (pNeg C))) (pAd2 U (pAd2 (pMul b c C) (pMul b a s2)))

/-- `2·arctan(h + l)`. -/
def atPair (b : Bool) (t : Pair) : Pair :=
  let z := t.1 * t.1
  let l := t.2 + t.2
  pF2 (t.1 + t.1) (pFm b (t.1 * z) (atF b z) (pFm b (-z) l l))

variable {s c a U C K : ℝ}

theorem fastT_near (b : Bool) {ps ps2 pc pa pU pC : Pair} (hK0 : 0 ≤ K) (hK : K ≤ 2 ^ 30) (hs : Pr K 62 ps s) (hs2 : Pr K 124 ps2 (s ^ 2)) (hc : Pr K 62 pc c)
    (ha : Pr K 28 pa a) (hU : Pr K 30 pU U) (hC : Pr K 63 pC C) (a0 : 7 / 10 ≤ a) (a1 : a ≤ 1) (c1 : c ≤ 1001 / 1000) (s1 : s ≤ 9 / 8) (U1 : U ≤ 2)
    (h1 : |a * c - C| ≤ 65 / 100 * a) (D1 : 2 * (1 - 1 / 2 ^ 30) * a ≤ U + c * C + a * s ^ 2) :
    Fin64 (fastT b ps ps2 pc pa pU pC).1 ∧ Fin64 (fastT b ps ps2 pc pa pU pC).2 ∧ |val (fastT b ps ps2 pc pa pU pC).1| ≤ 326 / 1000 * s ∧
      |val (fastT b ps ps2 pc pa pU pC).2| ≤ 2 / 2 ^ 53 * s ∧
      |val (fastT b ps ps2 pc pa pU pC).1 + val (fastT b ps ps2 pc pa pU pC).2 - s * (a * c - C) / (U + c * C + a * s ^ 2)| ≤ 1 / 2 ^ 66 * s := by
  have s0 := hs.pos; have c0 := hc.pos; have a0' := ha.pos; have U0 := hU.pos; have C0 := hC.pos
  have b30 : (2 : ℝ) ^ 30 * 100 + 1000 ≤ 2 ^ 40 := by norm_num
  have ac0 : 0 < a * c := mul_pos a0' c0
  have ac1 : a * c ≤ 1001 / 1000 * a := by have := mul_le_mul_of_nonneg_left c1 a0'.le; linarith only [this]
  have h1' := abs_le.1 h1
  have C1 : C ≤ 1651 / 1000 * a := by linarith only [h1'.1, ac1]
  have m := ha.mul b hc hK0 hK0 (by linarith only [hK, b30]) (by linarith only [hK, b30]) (by norm_num) (by linarith only [ac1, a1])
  -- the difference
  have d := Ps.subD (B := 1651 / 1000 * a) (D := 65 / 100 * a) h1 (by linarith only [a0']) (by linarith only [a0'])
    (m.toPr.mono (k' := 2 * K + 32) (by linarith only []) le_rfl) (hC.mono (k' := 2 * K + 32) (by linarith only [hK0]) le_rfl) (by linarith only [hK0])
    (by linarith only [hK, b30, hK0]) (by linarith only [ac1, a0']) C1 (by linarith only [a1])
    (by linarith only [a0, (by norm_num : (1 : ℝ) / 2 ^ 180 ≤ 1)])
  have kk : (2 * (2 * K + 32) + 80) / 2 ^ 100 ≤ 1 / 2 ^ 67 := by
    rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]
  have k0 : 0 ≤ (2 * (2 * K + 32) + 80) / 2 ^ 100 := by positivity
  have E1 : (2 * (2 * K + 32) + 80) / 2 ^ 100 * (1651 / 1000 * a) ≤ 1 / 2 ^ 67 * (1651 / 1000 * a) := mul_le_mul_of_nonneg_right kk (by positivity)
  have d' : Ps (1 / 2 ^ 67 * (1651 / 1000 * a)) (65 / 100 * a) (pAd2 (pMul b pa pc) (pNeg pC)) (a * c - C) := ⟨d.fh, d.fl, d.hB, d.ln, d.err.trans E1⟩
  have sa0 : 0 < s * a := mul_pos s0 a0'
  have sa1 : s * a ≤ 9 / 8 := (mul_le_mul s1 a1 a0'.le (by norm_num)).trans (by norm_num)
  have sl : 1 / 2 ^ 63 ≤ s * a := by
    have := mul_le_mul hs.lo a0 (by norm_num) s0.le; linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 63 ≤ 1 / 2 ^ 62 * (7 / 10))]
  have N := Ps.mul b hs d' hK0 (by linarith only [hK, b30]) (by linarith only [a0']) (by positivity)
    (by linarith only [sl, (by norm_num : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 63 / 4)]) (by linarith only [sa1]) (by linarith only [a1])
  have k3 : (K + 128) / 2 ^ 100 ≤ 1 / 2 ^ 69 := by rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]
  have N' : Ps (1 / 2 ^ 66 * (s * a)) (s * (65 / 100 * a)) (pMul b ps (pAd2 (pMul b pa pc) (pNeg pC))) (s * (a * c - C)) := by
    refine ⟨N.fh, N.fl, N.hB, N.ln, N.err.trans ?_⟩
    have := mul_le_mul_of_nonneg_right k3 (show 0 ≤ s * (65 / 100 * a) by positivity)
    linarith only [this, sa0]
  -- the denominator
  have cC1 : c * C ≤ 17 / 10 := (mul_le_mul c1 (C1.trans (by linarith only [a1] : _ ≤ (1651 / 1000 : ℝ))) C0.le (by norm_num)).trans (by norm_num)
  have s29 : s ^ 2 ≤ 81 / 64 := (pow_le_pow_left₀ s0.le s1 2).trans (by norm_num)
  have as1 : a * s ^ 2 ≤ 81 / 64 := (mul_le_mul a1 s29 (sq_nonneg s) (by norm_num)).trans (by norm_num)
  have p1 := hc.mul b hC hK0 hK0 (by linarith only [hK, b30]) (by linarith only [hK, b30]) (by norm_num) (by linarith only [cC1])
  have p2 := ha.mul b hs2 hK0 hK0 (by linarith only [hK, b30]) (by linarith only [hK, b30]) (by norm_num) (by linarith only [as1])
  have q1 := p1.toPr.ad2 p2.toPr (by linarith only [hK, b30, hK0]) (by norm_num) (by linarith only [cC1, as1])
  have q2 := (hU.mono (k' := K + K + 32 + 2) (by linarith only [hK0]) le_rfl).ad2 q1.toPr (by linarith only [hK, b30, hK0]) (by norm_num)
    (by linarith only [cC1, as1, U1])
  rw [← add_assoc] at q2
  set Y := U + c * C + a * s ^ 2 with hY
  have Y0 : 0 < Y := q2.pos
  have BY : s * (65 / 100 * a) / Y ≤ 3255 / 10000 * s := by
    rw [div_le_iff₀ Y0]
    have := mul_le_mul_of_nonneg_left D1 s0.le
    linarith only [this, sa0]
  obtain ⟨g1, g2, g3, g4, g5⟩ := N'.div b q2 (by linarith only [hK0]) (by linarith only [hK, b30, hK0]) (by linarith only [sa0]) (by positivity)
    (by linarith only [sl, (by norm_num : (1 : ℝ) / 2 ^ 180 ≤ 1 / 2 ^ 63 / 4)]) (by linarith only [sa1]) (by norm_num) (by linarith only [BY, s1])
  have BY0 : 0 ≤ s * (65 / 100 * a) / Y := by positivity
  refine ⟨g1, g2, g3.trans (by linarith only [BY, s0]), g4.trans (by linarith only [BY, s0]), g5.trans ?_⟩
  have e1 : 1 / 2 ^ 66 * (s * a) / Y ≤ 1 / 2 ^ 66 * (51 / 100 * s) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ Y0]
    have := mul_le_mul_of_nonneg_left D1 s0.le
    linarith only [this, sa0]
  have k4 : (K + K + 32 + 2 + 2 + 80) / 2 ^ 100 ≤ 1 / 2 ^ 68 := by rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]
  have e2 := mul_le_mul k4 BY BY0 (by positivity)
  linarith only [e1, e2, s0]

end Mathri.Special.F64
