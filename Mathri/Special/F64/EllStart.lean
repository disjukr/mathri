/-
The start of Gauss's transformation in pairs (`gStart`, `start_ok`) from a computed sine and cosine (`SCOK`). The run is at
their own angle `scA`, which is within `2.01·ε` relatively of the reduced argument (`SCOK.near`).
-/
module

public import Mathri.Special.F64.EllInit
public import Mathri.Special.Real.EllGaussRun
public import Mathri.Special.Real.EllGaussAng
import Mathri.Special.F64.DqHead
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The value of a pair. -/
noncomputable def pv2 (p : Pair) : ℝ := val p.1 + val p.2

/-- A sine and a cosine of `r` in pairs, within `41·2^-64`. -/
structure SCOK (ps pc : Pair) (r : ℝ) : Prop where
  r0 : 0 < r
  r1 : r ≤ Real.pi / 2
  c0 : 0 < Real.cos r
  hs : Prn 0 62 ps (pv2 ps)
  hc : Prn 0 62 pc (pv2 pc)
  es : |pv2 ps - Real.sin r| ≤ 41 / 2 ^ 64 * Real.sin r
  ec : |pv2 pc - Real.cos r| ≤ 41 / 2 ^ 64 * Real.cos r

/-- The norm. -/
noncomputable def scN (ps pc : Pair) : ℝ := √(pv2 ps ^ 2 + pv2 pc ^ 2)

/-- The angle. -/
noncomputable def scA (ps pc : Pair) : ℝ := gAng (pv2 ps) 1 (scN ps pc)

/-- `s²` and the values at the start. -/
def gStart (b : Bool) (k : Binary64) (s c : Pair) : Pair × GVars :=
  let s2 := pMul b s s
  let c2 := pMul b c c
  let q := pOneSub b k
  (s2, { a := (d64 0x3ff0000000000000, d64 0)
         b := pSqrt b q
         U := pNorm s2 c2
         V := pSqrt b (pAd2 c2 (pMul b q s2))
         C2 := c2 })

variable {ps pc : Pair} {r : ℝ} {k : Binary64}

theorem SCOK.sin0 (h : SCOK ps pc r) : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi h.r0 (by linarith only [h.r1, Real.pi_pos])

theorem SCOK.norm (h : SCOK ps pc r) : 0 < scN ps pc ∧ scN ps pc ^ 2 = pv2 ps ^ 2 + pv2 pc ^ 2 ∧ |scN ps pc - 1| ≤ 1 / 2 ^ 58 ∧
    |pv2 ps ^ 2 + pv2 pc ^ 2 - 1| ≤ 1 / 2 ^ 56 := by
  have s0 := h.sin0
  have c0 := h.c0
  have p1 := h.hs.pos
  have p2 := h.hc.pos
  have N0 : 0 < pv2 ps ^ 2 + pv2 pc ^ 2 := by positivity
  have R0 := Real.sqrt_pos.2 N0
  have RR := Real.sq_sqrt N0.le
  have e1 := abs_le.1 h.es
  have e2 := abs_le.1 h.ec
  have i := Real.sin_sq_add_cos_sq r
  have lo : (1 - 41 / 2 ^ 64) ^ 2 ≤ pv2 ps ^ 2 + pv2 pc ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num) s0.le) (show (1 - 41 / 2 ^ 64) * Real.sin r ≤ pv2 ps by linarith only [e1.1]) 2
    have h2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) c0.le) (show (1 - 41 / 2 ^ 64) * Real.cos r ≤ pv2 pc by linarith only [e2.1]) 2
    refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
    linear_combination -(1 - 41 / 2 ^ 64) ^ 2 * i
  have hi : pv2 ps ^ 2 + pv2 pc ^ 2 ≤ (1 + 41 / 2 ^ 64) ^ 2 := by
    have h1 := pow_le_pow_left₀ p1.le (show pv2 ps ≤ (1 + 41 / 2 ^ 64) * Real.sin r by linarith only [e1.2]) 2
    have h2 := pow_le_pow_left₀ p2.le (show pv2 pc ≤ (1 + 41 / 2 ^ 64) * Real.cos r by linarith only [e2.2]) 2
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    linear_combination (1 + 41 / 2 ^ 64) ^ 2 * i
  have l1 : 1 - 41 / 2 ^ 64 ≤ scN ps pc := Real.le_sqrt_of_sq_le lo
  have l2 : scN ps pc ≤ 1 + 41 / 2 ^ 64 := (Real.sqrt_le_left (by norm_num)).2 hi
  refine ⟨R0, RR, ?_, ?_⟩
  · rw [abs_le]; constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2]
  · rw [abs_le]; constructor <;> norm_num at lo hi ⊢ <;> linarith only [lo, hi]

/-- The angle of the run is near `r`. -/
theorem SCOK.near (h : SCOK ps pc r) : |scA ps pc - r| ≤ (2 + 1 / 2 ^ 20) * (41 / 2 ^ 64) * (Real.sin r * Real.cos r) :=
  ang_near h.r0 h.r1 h.c0 h.es h.ec (by norm_num) (by norm_num)

theorem SCOK.size (h : SCOK ps pc r) : pv2 ps ≤ 1 + 1 / 2 ^ 50 ∧ pv2 pc ≤ 1 + 1 / 2 ^ 50 := by
  have e1 := abs_le.1 h.es
  have e2 := abs_le.1 h.ec
  have a := Real.sin_le_one r
  have b := Real.cos_le_one r
  constructor
  · have := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 41 / 2 ^ 64 by norm_num); norm_num at e1 this ⊢; linarith only [e1.2, a, this]
  · have := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 41 / 2 ^ 64 by norm_num); norm_num at e2 this ⊢; linarith only [e2.2, b, this]

/-- **The start.** -/
theorem start_ok (b : Bool) (h : SCOK ps pc r) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1) :
    GPr 68 ps (gStart b k ps pc).1 (gStart b k ps pc).2 (pv2 ps) 1 √(1 - val k ^ 2) (scN ps pc) √(pv2 pc ^ 2 + (1 - val k ^ 2) * pv2 ps ^ 2) (pv2 pc) ∧
      Prn 32 124 (gStart b k ps pc).1 (pv2 ps ^ 2) ∧ |val (gStart b k ps pc).2.b.1 - √(1 - val k ^ 2)| ≤ 18 / 10 / 2 ^ 53 * √(1 - val k ^ 2) := by
  obtain ⟨N0, N2, N1, N3⟩ := h.norm
  obtain ⟨S1, C1⟩ := h.size
  have hs := h.hs
  have hc := h.hc
  have p1 := hs.pos
  have p2 := hc.pos
  have q := oneSub_pr b fk k0 k1
  have q0 := q.pos
  have qq := Real.sq_sqrt q0.le
  have q1 : 1 - val k ^ 2 ≤ 1 := by linarith only [sq_nonneg (val k)]
  have S2 : pv2 ps ^ 2 ≤ 2 := (pow_le_pow_left₀ p1.le S1 2).trans (by norm_num)
  have C2 : pv2 pc ^ 2 ≤ 2 := (pow_le_pow_left₀ p2.le C1 2).trans (by norm_num)
  have m1 := hs.toPr.mul b hs.toPr le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by rw [← sq]; linarith only [S2])
  have m2 := hc.toPr.mul b hc.toPr le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by rw [← sq]; linarith only [C2])
  rw [← sq] at m1 m2
  have m1 : Prn 32 124 (pMul b ps ps) (pv2 ps ^ 2) := m1.mono' (by norm_num)
  have m2 : Prn 32 124 (pMul b pc pc) (pv2 pc ^ 2) := m2.mono' (by norm_num)
  have qs : (1 - val k ^ 2) * pv2 ps ^ 2 ≤ 2 := (mul_le_mul q1 S2 (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have m3 := q.toPr.mul b m1.toPr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [qs])
  have bl : 1 / 2 ^ 27 ≤ √(1 - val k ^ 2) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) q.lo)
  have hb := Pr.sqrt b (n := 27) (q.toPr.mono (n' := 2 * 27) le_rfl (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have b1 : √(1 - val k ^ 2) ≤ 1 := Real.sqrt_le_one.2 q1
  have Vr := (m2.toPr.mono (k' := 66) (by norm_num) le_rfl).ad2 (m3.toPr.mono (k' := 66) (by norm_num) le_rfl) (by norm_num) (by norm_num) (by linarith only [C2, qs])
  have hV := Pr.sqrt b (n := 62) Vr.toPr (by norm_num) (by norm_num) (by norm_num)
  have V0 : 0 < pv2 pc ^ 2 + (1 - val k ^ 2) * pv2 ps ^ 2 := Vr.pos
  have Vl : 1 / 2 ^ 28 ≤ √(pv2 pc ^ 2 + (1 - val k ^ 2) * pv2 ps ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have i1 := mul_le_mul_of_nonneg_right q1 (sq_nonneg (pv2 pc))
    have i2 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ pv2 ps ^ 2 + pv2 pc ^ 2 by linarith only [(abs_le.1 N3).1, (by norm_num : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2)]) q0.le
    linarith only [i1, i2, q.lo, (by norm_num : ((1 : ℝ) / 2 ^ 28) ^ 2 ≤ 1 / 2 ^ 53 * (1 / 2))]
  have z : GSz (pv2 ps) 1 √(1 - val k ^ 2) (scN ps pc) √(pv2 pc ^ 2 + (1 - val k ^ 2) * pv2 ps ^ 2) (pv2 pc) :=
    { s0 := p1.le, b0 := lt_of_lt_of_le (by positivity) bl, ab := b1, U0 := N0, V0 := Real.sqrt_pos.2 V0, C0 := p2.le, hU := by rw [N2]; ring
      hV := by rw [Real.sq_sqrt V0.le, qq]; ring
      a1 := le_rfl, U1 := by linarith only [(abs_le.1 N1).2, (by norm_num : (1 : ℝ) / 2 ^ 58 ≤ 1 / 8)], s1 := hs.lo
      s2 := S1.trans (by norm_num), b1 := le_trans (by norm_num) bl, V1 := Vl, C1 := hc.lo }
  have fz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (show decodes 0 0 = true by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨fo, vo⟩ := dq_one_ok
  refine ⟨⟨z, by norm_num, hs.toPr.mono (by norm_num) le_rfl, m1.toPr.mono (by norm_num) le_rfl, ?_, (hb.mono (by norm_num) (by norm_num)),
    (norm_pr m1.toPr m2.toPr (by norm_num) (by norm_num) N3).mono (by norm_num) (by norm_num), (hV.mono (k' := 68) (by norm_num) le_rfl).low Vl,
    m2.toPr.mono (by norm_num) le_rfl⟩, m1, q.sqrt_head b (by norm_num) (by norm_num)⟩
  refine ⟨fo, fz.1, by norm_num, by norm_num, ?_, ?_⟩ <;> simp only [gStart, vo, fz.2, abs_zero, add_zero, sub_self] <;> positivity

/-- The first state is that of the integrals at the angle `scA`. -/
theorem start_run {b₀ V : ℝ} (z : GSt (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) :
    GRun b₀ (scA ps pc) 0 (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc) ((1 + b₀ ^ 2) / 2) 0 := GRun.start z

/-- The start is `Mathri.Real.GMid` for `b ≥ 5/11`. -/
theorem start_mid (h : SCOK ps pc r) {b₀ V : ℝ} (z : GSt (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) (hb : 5 / 11 ≤ b₀) :
    GMid (pv2 ps) (pv2 pc) 1 b₀ (scN ps pc) V (pv2 pc) :=
  { z with a1 := le_rfl, hb := by linarith only [hb], c0 := h.hc.pos.le, cC := le_rfl
           n0 := by linarith only [(abs_le.1 h.norm.2.2.2).1, (by norm_num : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 50)], s1 := h.size.1, s0' := h.hs.pos }

end Mathri.Special.F64
