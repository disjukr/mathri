/-
The sum `T` of the elliptic integral of the second kind, in pairs: a term `s·C·D/(U·Y)` (`tTerm`, `tTerm_near`), `D = a² - b²`,
which may be 0, with an absolute error (`dSq`, `dSq_near`), and the sum of two pairs with absolute errors (`ad2_raw`).
-/
module

public import Mathri.Special.F64.DqS
public import Mathri.Special.F64.EllStep
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {K B E E1 E2 X Y : ℝ} {p q : Pair}

/-- `a² - b²` of the means: `α² - ab`. -/
def dSq (α2 ab : Pair) : Pair := pAd2 α2 (pNeg ab)

/-- `s·C·D/(U·Y)`. -/
def tTerm (b : Bool) (s C D U Y : Pair) : Pair := pDiv b (pMul b (pMul b s C) D) (pMul b U Y)

/-- **The sum of two pairs with absolute errors.** `B` bounds the terms, `B'` the sum. -/
theorem ad2_raw {l B' : ℝ} (f1 : Fin64 p.1) (f2 : Fin64 p.2) (g1 : Fin64 q.1) (g2 : Fin64 q.2) (hX : |X| ≤ B) (hY : |Y| ≤ B) (lp : |val p.2| ≤ l / 2 ^ 48 * B)
    (lq : |val q.2| ≤ l / 2 ^ 48 * B) (l5 : l ≤ 5) (ep : |val p.1 + val p.2 - X| ≤ E1) (eq : |val q.1 + val q.2 - Y| ≤ E2) (h1 : E1 ≤ 1 / 2 ^ 52 * B) (h2 : E2 ≤ 1 / 2 ^ 52 * B)
    (B1 : B ≤ 32) (Bl : 1 / 2 ^ 180 ≤ B) (hB' : |X + Y| ≤ B') (hb : (2 * l + 1) * B ≤ 8 * B') (hb' : B ≤ 4 * B') (hb2 : B' ≤ 2 * B) (hE : E1 + E2 + 1 / 2 ^ 93 * B ≤ 1 / 2 ^ 50 * B') :
    Ps (E1 + E2 + 1 / 2 ^ 92 * B) B' (pAd2 p q) (X + Y) := by
  have B0 : 0 < B := lt_of_lt_of_le (by positivity) Bl
  have l0 : 0 ≤ l * B := by have := (abs_nonneg _).trans lp; linarith only [this]
  have lB : l * B ≤ 5 * B := mul_le_mul_of_nonneg_right l5 B0.le
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * B := by linarith only [Bl, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 180))]
  have big : (1024 : ℝ) ≤ 2 ^ 900 := by norm_num
  have big' : (1024 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have hX := abs_le.1 hX; have hY := abs_le.1 hY; have lp := abs_le.1 lp; have lq := abs_le.1 lq; have ep := abs_le.1 ep; have eq := abs_le.1 eq
  obtain ⟨u1, u2, u3, u4⟩ := t2s_spec f1 g1 (by rw [abs_le]; constructor <;> linarith only [hX.1, hX.2, lp.1, lp.2, ep.1, ep.2, h1, B1, B0, big, lB])
    (by rw [abs_le]; constructor <;> linarith only [hY.1, hY.2, lq.1, lq.2, eq.1, eq.2, h2, B1, B0, big, lB])
  have r := rerr (val p.1 + val q.1)
  rw [← u3] at r
  have s1 : |val p.1 + val q.1| ≤ 21 / 10 * B := by
    rw [abs_le]; constructor <;> linarith only [hX.1, hX.2, lp.1, lp.2, ep.1, ep.2, h1, hY.1, hY.2, lq.1, lq.2, eq.1, eq.2, h2, B0, lB]
  have r := abs_le.1 r
  have l2 : |val (t2s p.1 q.1).2| ≤ 22 / 10 / 2 ^ 53 * B := by rw [abs_le]; constructor <;> linarith only [r.1, r.2, u4, s1, tiny, B0]
  have s2 : |val p.2 + val q.2| ≤ 2 / 2 ^ 48 * (l * B) := by rw [abs_le]; constructor <;> linarith only [lp.1, lp.2, lq.1, lq.2]
  obtain ⟨v1, -, v2⟩ := op_add f2 g2 (s2.trans (by linarith only [B1, B0, big', lB]))
  have v2 := abs_le.1 v2
  have l2a := abs_le.1 l2
  have s2a := abs_le.1 s2
  have s3 : |val (t2s p.1 q.1).2 + val (p.2 + q.2)| ≤ 2 / 2 ^ 48 * (l * B) + 1 / 2 ^ 49 * B := by
    rw [abs_le]; constructor <;> linarith only [v2.1, v2.2, l2a.1, l2a.2, s2a.1, s2a.2, s2, tiny, B0, lB]
  obtain ⟨w1, -, w2⟩ := op_add u2 v1 (s3.trans (by linarith only [B1, B0, big', lB]))
  have w2 := abs_le.1 w2
  have s3a := abs_le.1 s3
  have o := ps_f2 (B := B') (E := E1 + E2 + 1 / 2 ^ 93 * B) (X := X + Y) u1 w1 hB' (by linarith only [B1, hb2])
    (by linarith only [Bl, hb']) (by rw [abs_le]; constructor <;> linarith only [w2.1, w2.2, s3a.1, s3a.2, s3, tiny, B0, lB, hb]) hE
    (by rw [abs_le]; constructor <;> linarith only [w2.1, w2.2, s3, v2.1, v2.2, s2, u4, ep.1, ep.2, eq.1, eq.2, tiny, B0, lB])
  exact ⟨o.fh, o.fl, o.hB, o.ln, o.err.trans (by linarith only [hb2])⟩

/-- `α² - ab`. -/
theorem dSq_near {α β2 : ℝ} {pα pab : Pair} (hα : Pr K 56 pα (α ^ 2)) (hab : Pr K 60 pab β2) (K0 : 0 ≤ K) (hK : K ≤ 2 ^ 40) (h1 : α ^ 2 ≤ 1) (h2 : β2 ≤ 1) :
    Ps ((2 * K + 80) / 2 ^ 100) 1 (dSq pα pab) (α ^ 2 - β2) := by
  have := Ps.sub (B := 1) hα hab K0 hK h1 h2 (by norm_num) (by norm_num)
  rwa [mul_one] at this

/-- **A term.** -/
theorem tTerm_near (b : Bool) {ps pC pD pU pY : Pair} {s C D U Y : ℝ} (hs : Pr K 62 ps s) (hC : Pr K 63 pC C) (hD : Ps E 1 pD D) (hU : Pr K 40 pU U) (hY : Pr K 40 pY Y)
    (K0 : 0 ≤ K) (hK : K ≤ 2 ^ 38) (E0 : 0 ≤ E) (hE : E ≤ 1 / 2 ^ 53) (sC : s * C ≤ 32) (UY : U * Y ≤ 32) (h : s * C / (U * Y) ≤ 32) :
    Fin64 (tTerm b ps pC pD pU pY).1 ∧ Fin64 (tTerm b ps pC pD pU pY).2 ∧ |val (tTerm b ps pC pD pU pY).2| ≤ 6 / 2 ^ 53 * (s * C / (U * Y)) ∧
      |val (tTerm b ps pC pD pU pY).1 + val (tTerm b ps pC pD pU pY).2 - s * C * D / (U * Y)| ≤ (102 / 100 * E + (6 * K + 400) / 2 ^ 100) * (s * C / (U * Y)) := by
  have k3 : (2 : ℝ) ^ 38 * 2 + 32 ≤ 2 ^ 40 := by norm_num
  have m1 := hs.mul b hC K0 K0 (by linarith only [hK, k3]) (by linarith only [hK, k3]) (by norm_num) sC
  have m2 := hU.mul b hY K0 K0 (by linarith only [hK, k3]) (by linarith only [hK, k3]) (by norm_num) UY
  have Z0 := m1.pos
  have Y0 := m2.pos
  have lz : (1 : ℝ) / 2 ^ 180 ≤ s * C := le_trans (by norm_num) m1.lo
  have n1 := Ps.mul b m1.toPr hD (by linarith only [K0]) (by linarith only [hK, k3]) (by linarith only [hE]) E0 (by linarith only [lz, (by norm_num : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 180)])
    (by linarith only [sC]) (by norm_num)
  rw [mul_one] at n1
  have b1 : (K + K + 32 + 128) / 2 ^ 100 ≤ 1 / 2 ^ 54 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hK, (by norm_num : (2 : ℝ) ^ 38 * 2 + 160 ≤ 1 / 2 ^ 54 * 2 ^ 100)]
  have b2 := mul_le_mul_of_nonneg_right b1 Z0.le
  have b3 := mul_le_mul_of_nonneg_left hE Z0.le
  have b4 := mul_nonneg Z0.le E0
  have b5 : 0 ≤ (K + K + 32 + 128) / 2 ^ 100 * (s * C) := by positivity
  obtain ⟨o1, o2, -, o4, o5⟩ := Ps.div b n1 m2 (by linarith only [K0]) (by linarith only [hK, k3]) (by linarith only [b2, b3, b4]) (by linarith only [b4, b5]) lz sC (by norm_num) h
  refine ⟨o1, o2, o4, o5.trans ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = s * C / (U * Y) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; exact div_pos Z0 Y0
  rw [← hQ, show (s * C * E * (1 + 1 / 2 ^ 50) + (K + K + 32 + 128) / 2 ^ 100 * (s * C)) / (U * Y) = (E * (1 + 1 / 2 ^ 50) + (K + K + 32 + 128) / 2 ^ 100) * Q by rw [hQ]; ring]
  have c1 := mul_nonneg E0 Q0.le
  have c2 := mul_nonneg K0 Q0.le
  linarith only [c1, c2, Q0]

end Mathri.Special.F64
