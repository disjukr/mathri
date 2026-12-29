/-
The program of the pole's term for `1 < ν` (`telL`), and its `|w|` (`wP_ok`): within a multiple of `u(cos²φ + |w|)`, never below `cos²φ/2^60`.
-/
module

public import Mathri.Special.Ellint3.F64.WAbs
public import Mathri.Special.Ellint3.F64.Tel
public import Mathri.Special.Ellint3.F64.Lg
public import Mathri.Special.Ellint3.F64.PoleReal
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

/-- `|w|`. -/
def wP (b : Bool) (n1 s2 c2 : Pair) : Pair := wAbs (c2.1 * d64 0x3c30000000000000) (rAdd c2 (pMul b n1 s2))

/-- `T` for `1 < ν`. -/
def telL (b : Bool) (W : L64Words) (n1 P2 s2 c2 V2 sn cn : Pair) : Pair :=
  let g := qG b (pNeg n1) P2
  let v := pMul b (wP b n1 s2 c2) (pAd2 c2 (pMul b P2 s2))
  pNrm (pDiv b (lgP b W (qD b V2 cn) (pMul b g sn) v) g)

variable {ν m σ : ℝ} {n1 s2 c2 : Pair}

theorem wP_ok (b : Bool) (h : Geo ν m σ) (hx : 1 / 2 ^ 124 ≤ 1 - σ) (hn : Wp 0 2 252 n1 (1 - ν)) (hs : Wp (2 * εa + 2 ^ 15) (9 / 8) 124 s2 σ)
    (hc : Wp (2 * εa + 2 ^ 15) (9 / 8) 124 c2 (1 - σ)) :
    ∃ v, Wp 0 (9 / 8) 302 (wP b n1 s2 c2) v ∧ abs (v - |1 - ν * σ|) ≤ (879 / 10000 * (1 - σ) + 401 / 10000 * |1 - ν * σ|) / 2 ^ 53 ∧
      78 / 10000 * (1 - σ) / 2 ^ 53 ≤ v := by
  have C0 : 0 < 1 - σ := lt_of_lt_of_le (by positivity) hx
  have C1 : 1 - σ ≤ 1 := by linarith only [h.s0]
  have n0 : 1 - ν ≠ 0 := by linarith only [h.v1] |> fun (q : 1 - ν < 0) => q.ne
  have hy := hn.mul b hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun q => (q.elim n0 h.s0.ne').elim)
  obtain ⟨f1, f2, e, b1, b2⟩ := wp_sum (hc.mono le_rfl le_rfl (by norm_num : 124 ≤ 252 + 124)) hy (by norm_num) (by norm_num) (by norm_num) C0.ne'
  rw [show 1 - σ + (1 - ν) * σ = 1 - ν * σ by ring] at e
  have y0 : |(1 - ν) * σ| = (ν - 1) * σ := by rw [abs_mul, abs_of_pos h.s0, abs_of_neg (by linarith only [h.v1])]; ring
  rw [abs_of_pos C0, y0] at e b1 b2
  have k : (ν - 1) * σ ≤ (1 - σ) + |1 - ν * σ| := by linarith only [neg_abs_le (1 - ν * σ)]
  have k0 : 0 ≤ (ν - 1) * σ := by rw [← y0]; exact abs_nonneg _
  have B : (ν - 1) * σ ≤ 2 ^ 252 := by
    have := hn.hi
    rw [abs_of_neg (by linarith only [h.v1])] at this
    have := mul_le_mul this h.s1.le h.s0.le (by positivity)
    linarith only [this]
  -- the lower bound
  obtain ⟨g1, g2⟩ : Fin64 (d64 0x3c30000000000000) ∧ val (d64 0x3c30000000000000) = 1 / 2 ^ 60 := by
    have := of_decodes (w := 0x3c30000000000000) (q := 1 / 2 ^ 60) (by decide +kernel); push_cast at this; exact this
  have hh := abs_le.1 (hc.head' (by norm_num) (by norm_num))
  rw [abs_of_pos C0] at hh
  obtain ⟨p1, -, p2⟩ := op_mul hc.fh g1 (by
    rw [g2, abs_le]; constructor <;> linarith only [hh.1, hh.2, C0, C1, (by norm_num : (2 : ℝ) ≤ 2 ^ 1000)])
  have p2 := abs_le.1 p2
  have hp : 0 < val c2.1 := by linarith only [hh.1, C0]
  rw [g2, abs_of_pos (by positivity)] at p2
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 - σ) := by linarith only [hx, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 124))]
  have F1 : val (c2.1 * d64 0x3c30000000000000) ≤ 78126 / 10000000 * (1 - σ) / 2 ^ 53 := by linarith only [p2.2, hh.2, t, C0]
  have F0 : 781249 / 100000000 * (1 - σ) / 2 ^ 53 ≤ val (c2.1 * d64 0x3c30000000000000) := by linarith only [p2.1, hh.1, t, C0]
  unfold wP
  have N3 : (3 : ℝ) * (1 + 2 ^ 252) ≤ 2 ^ 300 := by norm_num
  obtain ⟨v, hv, hd⟩ := wAbs_ok f1 f2 (b1.trans (by linarith only [B, C1, N3])) (b2.trans (by linarith only [B, C1, N3, k0, C0])) p1
    (by linarith only [F0, hx, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 781249 / 100000000 * (1 / 2 ^ 124) / 2 ^ 53)]) (by linarith only [F1, C1])
  refine ⟨v, hv, ?_, ?_⟩
  · have e' : abs (|val (rAdd c2 (pMul b n1 s2)).1 + val (rAdd c2 (pMul b n1 s2)).2| - |1 - ν * σ|) ≤ (400401 / 10000000 * (2 * (1 - σ) + |1 - ν * σ|)) / 2 ^ 53 := by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans (e.trans ?_)
      norm_num
      linarith only [k, k0, C0]
    have W0 := abs_nonneg (1 - ν * σ)
    generalize |1 - ν * σ| = w at *
    generalize |val (rAdd c2 (pMul b n1 s2)).1 + val (rAdd c2 (pMul b n1 s2)).2| = V at *
    have q := abs_le.1 e'
    rw [abs_le]
    rcases hd with ⟨rfl, d⟩ | ⟨rfl, d⟩
    · constructor <;> linarith only [q.1, q.2, d, F0, F1, W0, C0]
    · constructor <;> linarith only [q.1, q.2, W0, C0]
  · rcases hd with ⟨rfl, d⟩ | ⟨-, d⟩ <;> linarith only [d, F0, C0]

end Mathri.Special.Ellint3.F64
