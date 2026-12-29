/-
The reduced argument itself, `x - nπ` in `[-π/2, π/2]`, in a pair (`redZ`, `redZ_ok`): `jπ/128` and the rest of the reduction of
`ci`, `j` from its table index and the sign of `cos x`.
-/
module

public import Mathri.Special.F64.EllArg
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.CR.Fast
import Mathri.Sin.F64.NoFma.FnCW
import Mathri.Sin.F64.Core
import Mathri.Cos.F64.Lower
import Mathri.Cos.F64.Fn
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Real.PiBounds
import Mathri.Special.F64.Plain
import Mathri.Special.F64.EllFast
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Sin Mathri.NoFma Mathri.Special.Ci.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `j + 64`, `j` the nearest multiple of `π/128`, of the index and the sign bit of the cosine. -/
def zIdx (i : BitVec 32) (c : BitVec 64) : BitVec 32 := (i + 64#32 - (c >>> 56).setWidth 32) &&& 255#32

/-- `j`. -/
def zJ (v : BitVec 32) : Binary64 := ExecFloat.Binary.ofNatBits (0x4330000000000000#64 ||| v.setWidth 64).toNat - d64 0x4330000000000040

/-- `x - nπ` from the reduction and the sign of the cosine. -/
def zRed (r : BitVec 32 × Binary64 × Binary64) (c : BitVec 64) : Pair :=
  let J := zJ (zIdx r.1 c)
  let u := t2s (J * d64 0x3f9921fb54442d00) r.2.1
  pF2 u.1 (u.2 + (J * d64 0x3c98469898cc5170 + r.2.2))

/-- `x - nπ`. -/
def redZ (b : Bool) (x : Binary64) : Pair :=
  let r := redF b x
  zRed r (sgB (kp (r.1 + 64#32) r.2.1 r.2.2).1)

theorem zJ_ok {v : BitVec 32} (h : v.toNat < 256) : Fin64 (zJ v) ∧ val (zJ v) = v.toNat - 64 := by
  have T : ∀ n : Fin 256, decodes (0x4330000000000000 + n.val) (2 ^ 52 + n.val) = true := by decide +kernel
  have o := of_decodes (T ⟨v.toNat, h⟩)
  have o2 := of_decodes (show decodes 0x4330000000000040 (2 ^ 52 + 64) = true by decide +kernel)
  have w : (0x4330000000000000#64 ||| v.setWidth 64).toNat = 0x4330000000000000 + v.toNat := by
    rw [BitVec.toNat_or, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), show (0x4330000000000000#64).toNat = 2 ^ 52 * 0x433 from rfl,
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  unfold zJ
  rw [w]
  dsimp only at o
  have vv : val (ExecFloat.Binary.ofNatBits (0x4330000000000000 + v.toNat) : Binary64) = 2 ^ 52 + v.toNat := by rw [o.2]; push_cast; ring
  have v2 : val (d64 0x4330000000000040) = 2 ^ 52 + 64 := by have := o2.2; push_cast at this; exact this
  have e : val (ExecFloat.Binary.ofNatBits (0x4330000000000000 + v.toNat) : Binary64) - val (d64 0x4330000000000040) = (v.toNat : ℝ) - 64 := by rw [vv, v2]; ring
  have n1 : (v.toNat : ℝ) ≤ 255 := by exact_mod_cast (by omega : v.toNat ≤ 255)
  have n0 : (0 : ℝ) ≤ v.toNat := Nat.cast_nonneg _
  obtain ⟨f, vf, -⟩ := op_sub o.1 o2.1 (by
    change |val _ - val (d64 0x4330000000000040)| ≤ _
    rw [e, abs_le]; constructor <;> linarith only [n0, n1, (by norm_num : (1000 : ℝ) ≤ 2 ^ 1000)])
  refine ⟨f, ?_⟩
  change val _ = Model.roundAt fmt (val _ - val (d64 0x4330000000000040)) at vf
  rw [vf, e]
  refine roundAt_of_onGrid ⟨(v.toNat : ℤ) - 64, 0, by push_cast; ring, ?_, by norm_num⟩
  rw [abs_lt]; constructor <;> omega

/-- The nearest multiple of `π` is unique. -/
theorem near_unique {X r0 r σ : ℝ} {n : ℕ} {m : ℤ} (h : X = n * Real.pi + σ * r) (hσ : σ = 1 ∨ σ = -1) (r0' : 0 < r) (r1 : r ≤ Real.pi / 2)
    (h2 : X = m * Real.pi + r0) (h3 : |r0| < Real.pi / 2) : r0 = σ * r := by
  have pp := Real.pi_pos
  have a := abs_lt.1 h3
  have e : ((m : ℝ) - n) * Real.pi = σ * r - r0 := by linear_combination h - h2
  have z : m - n = 0 := by
    have u : |((m - n : ℤ) : ℝ) * Real.pi| < 1 * Real.pi := by
      push_cast; rw [e, abs_lt]
      rcases hσ with q | q <;> rw [q] <;> constructor <;> linarith only [a.1, a.2, r0', r1]
    rw [abs_mul, abs_of_pos pp] at u
    have := lt_of_mul_lt_mul_right u pp.le
    rw [← Int.cast_abs] at this
    have : |m - n| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  have : (m : ℝ) - n = 0 := by exact_mod_cast z
  rw [this, zero_mul] at e; linarith only [e]

/-- The remainder by the index: `x - (jπ/128 + ρ)` is a multiple of `π`, and `|jπ/128 + ρ| < π/2`. -/
theorem zIdx_ok {X : ℝ} {K : ℤ} {i : BitVec 32} (hi : (i.toNat : ℤ) % 256 = K % 256) (hρ : |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (c0 : Real.cos X ≠ 0) :
    let v := zIdx i (if 0 < Real.cos X then 0#64 else 0x8000000000000000#64)
    v.toNat < 256 ∧ ∃ m : ℤ, X = m * Real.pi + ((v.toNat - 64 : ℝ) * Real.pi / 128 + (X - K * Real.pi / 128)) ∧
      |(v.toNat - 64 : ℝ) * Real.pi / 128 + (X - K * Real.pi / 128)| < Real.pi / 2 := by
  intro v
  have pp := Real.pi_pos
  obtain ⟨c, hc, hv, hcos⟩ : ∃ c : ℤ, v.toNat < 256 ∧ (v.toNat : ℤ) % 256 = (K + 64 - 128 * c) % 256 ∧ (c = 0 ∧ 0 < Real.cos X ∨ c = 1 ∧ Real.cos X < 0) := by
    have lt := i.isLt
    rcases lt_or_gt_of_ne c0 with q | q
    · refine ⟨1, ?_, ?_, .inr ⟨rfl, q⟩⟩ <;> simp only [v, zIdx, ite_eq_right (not_lt.2 q.le)] <;>
        rw [show ((0x8000000000000000#64 >>> 56).setWidth 32 : BitVec 32) = 128#32 by decide, BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          BitVec.toNat_sub, BitVec.toNat_add] <;> simp only [BitVec.toNat_ofNat] <;> omega
    · refine ⟨0, ?_, ?_, .inl ⟨rfl, q⟩⟩ <;> simp only [v, zIdx, ite_eq_left q] <;>
        rw [show ((0#64 >>> 56).setWidth 32 : BitVec 32) = 0#32 by decide, BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          BitVec.toNat_sub, BitVec.toNat_add] <;> simp only [BitVec.toNat_ofNat] <;> omega
  refine ⟨hc, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (K + 64 - 128 * c) - v.toNat = 256 * m := ⟨((K + 64 - 128 * c) - v.toNat) / 256, by omega⟩
  have hm' : (K : ℝ) + 64 - 128 * c - v.toNat = 256 * m := by exact_mod_cast hm
  obtain ⟨R, hR⟩ : ∃ R, R = (v.toNat - 64 : ℝ) * Real.pi / 128 + (X - K * Real.pi / 128) := ⟨_, rfl⟩
  have e : X = R + (c + 2 * m : ℤ) * Real.pi := by
    rw [hR]; push_cast; linear_combination Real.pi / 128 * hm'
  refine ⟨c + 2 * m, by rw [← hR]; linarith only [e], ?_⟩
  rw [← hR]
  -- the cosine of `R` is positive
  have cR : 0 < Real.cos R := by
    have : Real.cos X = Real.cos R * (-1) ^ (c + 2 * m : ℤ) := by rw [e, Real.cos_add_int_mul_pi, mul_comm]
    rcases hcos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [this, h1, zero_add, zpow_mul, show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, mul_one] at h2; exact h2
    · rw [this, h1, zpow_add₀ (by norm_num), zpow_mul, show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, mul_one, zpow_one] at h2; linarith only [h2]
  have n0 : (0 : ℝ) ≤ v.toNat := Nat.cast_nonneg _
  have n1 : (v.toNat : ℝ) ≤ 255 := by exact_mod_cast (by omega : v.toNat ≤ 255)
  have r := abs_le.1 hρ
  have u0 := mul_nonneg n0 pp.le
  have u1 := mul_le_mul_of_nonneg_right n1 pp.le
  rw [abs_lt]
  constructor
  · by_contra q
    refine absurd cR (not_lt.2 ?_)
    rw [← Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith only [q]) (by linarith only [hR, r.1, u0, pp])
  · by_contra q
    exact absurd cR (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith only [q]) (by linarith only [hR, r.2, u1, pp])))

/-- The parts of `π/128`. -/
theorem zC_ok : Fin64 (d64 0x3f9921fb54442d00) ∧ Fin64 (d64 0x3c98469898cc5170) ∧ |val (d64 0x3f9921fb54442d00) + val (d64 0x3c98469898cc5170) - Real.pi / 128| ≤ 1 / 2 ^ 106 ∧
    val (d64 0x3f9921fb54442d00) = 27633741218861 / 2 ^ 50 ∧ |val (d64 0x3c98469898cc5170)| ≤ 1 / 2 ^ 53 := by
  have o1 := of_decodes (show decodes 0x3f9921fb54442d00 (27633741218861 / 2 ^ 50) = true by decide +kernel)
  have o2 := of_decodes (show decodes 0x3c98469898cc5170 (0x18469898cc5170 / 2 ^ 106) = true by decide +kernel)
  have v1 : val (d64 0x3f9921fb54442d00) = 27633741218861 / 2 ^ 50 := by have := o1.2; push_cast at this; exact this
  have v2 : val (d64 0x3c98469898cc5170) = 0x18469898cc5170 / 2 ^ 106 := by have := o2.2; push_cast at this; exact this
  have p1 := piLo_lt
  have p2 := lt_piHi
  unfold piLo at p1
  unfold piHi at p2
  push_cast at p1 p2
  refine ⟨o1.1, o2.1, ?_, v1, ?_⟩
  · rw [v1, v2, abs_le]; norm_num at p1 p2 ⊢; constructor <;> linarith only [p1, p2]
  · rw [v2, abs_le]; constructor <;> norm_num

/-- What the pair of the reduced argument satisfies. -/
def ZOK (p : Pair) (R : ℝ) : Prop := Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - R| ≤ 1 / 2 ^ 68 * |R| + 1 / 2 ^ 125 ∧ |val p.2| ≤ 1 / 2 ^ 51 * |R|

/-- The last Fast2Sum. -/
private theorem z_last {U L : Binary64} {e R : ℝ} (R0 : 1 / 2 ^ 61 ≤ |R|) (fU : Fin64 U) (fL : Fin64 L) (hLU : |val L| ≤ |val U|) (hU : |val U| ≤ 8) (hE : |val U + val L - R| ≤ e)
    (he : e ≤ 1 / 2 ^ 68 * |R| + 1 / 2 ^ 125) : ZOK (pF2 U L) R := by
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have big : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have big' : (100 : ℝ) ≤ 2 ^ 900 := by norm_num
  have R00 : 0 < |R| := lt_of_lt_of_le (by positivity) R0
  obtain ⟨g1, g2, g3, g4, -⟩ := f2_any fU fL (by linarith only [hU]) (by linarith only [hLU, hU])
  have g4 := g4 hLU
  refine ⟨g1, g2, by rw [g4]; exact hE.trans he, ?_⟩
  have a := abs_sub_abs_le_abs_sub (val U + val L) R
  rw [show val (pF2 U L).2 = val U + val L - val (pF2 U L).1 by linarith only [g4], abs_sub_comm]
  linarith only [g3, a, hE, he, R0, R00, t0, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 61)), (by norm_num : (1 : ℝ) / 2 ^ 125 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 61))]

/-- `j = 0`. -/
private theorem z_zero {A B r1 r2 : Binary64} {R : ℝ} (a1 : Fin64 A) (a2 : val A = 0) (b1 : Fin64 B) (b2 : val B = 0) (f1 : Fin64 r1) (f2 : Fin64 r2) (h1 : |val r1| ≤ 1 / 80)
    (h2 : |val r2| ≤ 1 / 2 ^ 51 * |val r1| + 1 / 2 ^ 76) (hr : |val r1 + val r2 - R| ≤ 1 / 2 ^ 69 * |R| + 1 / 2 ^ 126) (R0 : 1 / 2 ^ 61 ≤ |R|) :
    ZOK (pF2 (t2s A r1).1 ((t2s A r1).2 + (B + r2))) R := by
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have big : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have big' : (100 : ℝ) ≤ 2 ^ 900 := by norm_num
  have R00 : 0 < |R| := lt_of_lt_of_le (by positivity) R0
  obtain ⟨u1, u2, u3, u4⟩ := t2s_spec a1 f1 (by rw [a2, abs_zero]; positivity) (h1.trans (by linarith only [big']))
  rw [a2, zero_add] at u3 u4
  rw [roundAt_of_onGrid (onGrid_val f1)] at u3
  have u5 : val (t2s A r1).2 = 0 := by linarith only [u3, u4]
  have r2s : |val r2| ≤ 1 := h2.trans (by linarith only [h1, (by norm_num : (1 : ℝ) / 2 ^ 76 ≤ 1 / 2)])
  have g2 : OnGrid (val r2) := onGrid_val f2
  obtain ⟨w1, w2, -⟩ := op_add b1 f2 (by rw [b2, zero_add]; linarith only [r2s, big])
  rw [b2, zero_add, roundAt_of_onGrid g2] at w2
  obtain ⟨y1, y2, -⟩ := op_add u2 w1 (by rw [u5, w2, zero_add]; linarith only [r2s, big])
  rw [u5, w2, zero_add, roundAt_of_onGrid g2] at y2
  refine z_last R0 u1 y1 ?_ (by rw [u3]; linarith only [h1]) (e := 1 / 2 ^ 69 * |R| + 1 / 2 ^ 126) ?_ (by linarith only [R00])
  · rw [y2, u3]
    have a := abs_add_three (R - (val r1 + val r2)) (val r1) (val r2)
    rw [show R - (val r1 + val r2) + val r1 + val r2 = R by ring, abs_sub_comm] at a
    have x0 := abs_nonneg (val r1)
    have : 1 / 2 ^ 63 ≤ |val r1| := by linarith only [a, hr, h2, R0, x0, (by norm_num : (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 64), (by norm_num : (1 : ℝ) / 2 ^ 76 ≤ 1 / 2 ^ 64)]
    linarith only [h2, this, (by norm_num : (1 : ℝ) / 2 ^ 76 ≤ 1 / 2 * (1 / 2 ^ 63))]
  · rw [y2, u3]; exact hr

/-- `j ≠ 0`. -/
private theorem z_far {A B r1 r2 : Binary64} {j c1 c2 ρ R : ℝ} (a1 : Fin64 A) (a2 : val A = j * c1) (b1 : Fin64 B) (b2 : |val B - j * c2| ≤ 1 / 2 ^ 53 * |j * c2| + 1 / 2 ^ 1000)
    (aA : |val A| ≤ 5) (pB : |j * c2| ≤ 191 * (1 / 2 ^ 53)) (eC : |j * (c1 + c2 - Real.pi / 128)| ≤ 191 * (1 / 2 ^ 106)) (f1 : Fin64 r1) (f2 : Fin64 r2) (h1 : |val r1| ≤ 1 / 80)
    (h2 : |val r2| ≤ 1 / 2 ^ 51 * |val r1| + 1 / 2 ^ 76) (hr : |val r1 + val r2 - ρ| ≤ 1 / 2 ^ 69 * |ρ| + 1 / 2 ^ 126) (hR : R = j * Real.pi / 128 + ρ) (hρ : |ρ| ≤ 13 / 1000)
    (Rl : 11 / 1000 ≤ |R|) : ZOK (pF2 (t2s A r1).1 ((t2s A r1).2 + (B + r2))) R := by
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have big : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have big' : (100 : ℝ) ≤ 2 ^ 900 := by norm_num
  have hr' := abs_le.1 hr
  obtain ⟨u1, u2, u3, u4⟩ := t2s_spec a1 f1 (aA.trans (by linarith only [big'])) (h1.trans (by linarith only [big']))
  have eu := rerr (val A + val r1)
  rw [← u3] at eu
  have sA := (abs_add_le (val A) (val r1)).trans (add_le_add aA h1)
  have r2s : |val r2| ≤ 1 / 2 ^ 56 := h2.trans (by linarith only [h1, (by norm_num : (1 : ℝ) / 2 ^ 51 * (1 / 80) + 1 / 2 ^ 76 ≤ 1 / 2 ^ 56)])
  have pB' := abs_le.1 pB
  have b2' := abs_le.1 b2
  have r2' := abs_le.1 r2s
  have wb : |val B + val r2| ≤ 200 / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [pB'.1, pB'.2, b2'.1, b2'.2, r2'.1, r2'.2, pB, t0]
  obtain ⟨w1, -, w2⟩ := op_add b1 f2 (wb.trans (by norm_num))
  have us : |val (t2s A r1).2| ≤ 6 / 2 ^ 53 := by
    rw [show val (t2s A r1).2 = val A + val r1 - val (t2s A r1).1 by linarith only [u4], abs_sub_comm]
    linarith only [eu, sA, t0, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100 / 2 ^ 53)]
  have us' := abs_le.1 us
  have w2' := abs_le.1 w2
  have wb' := abs_le.1 wb
  have yb : |val (t2s A r1).2 + val (B + r2)| ≤ 210 / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [us'.1, us'.2, w2'.1, w2'.2, wb'.1, wb'.2, wb, t0]
  obtain ⟨y1, -, y2⟩ := op_add u2 w1 (yb.trans (by norm_num))
  have y2' := abs_le.1 y2
  have eC' := abs_le.1 eC
  have fin : |val (t2s A r1).1 + val ((t2s A r1).2 + (B + r2)) - R| ≤ 1 / 2 ^ 69 * |ρ| + 1 / 2 ^ 95 := by
    have e : val (t2s A r1).1 + val (t2s A r1).2 + (c2 * j + val r2) - R =
        j * (c1 + c2 - Real.pi / 128) + (val r1 + val r2 - ρ) := by rw [u4, a2, hR]; ring
    rw [abs_le]
    constructor <;> linarith only [e, eC'.1, eC'.2, hr'.1, hr'.2, b2'.1, b2'.2, pB, w2'.1, w2'.2, wb, y2'.1, y2'.2, yb, t0]
  have yL : |val ((t2s A r1).2 + (B + r2))| ≤ 211 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (val ((t2s A r1).2 + (B + r2))) (val (t2s A r1).2 + val (B + r2)); linarith only [this, y2, yb, t0]
  have uL : 1 / 100 ≤ |val (t2s A r1).1| := by
    have a := abs_add_three (R - (val (t2s A r1).1 + val ((t2s A r1).2 + (B + r2)))) (val (t2s A r1).1) (val ((t2s A r1).2 + (B + r2)))
    rw [show R - (val (t2s A r1).1 + val ((t2s A r1).2 + (B + r2))) + val (t2s A r1).1 + val ((t2s A r1).2 + (B + r2)) = R by ring, abs_sub_comm] at a
    linarith only [a, fin, yL, Rl, hρ, (by norm_num : (211 : ℝ) / 2 ^ 53 + 1 / 2 ^ 69 * (13 / 1000) + 1 / 2 ^ 95 ≤ 1 / 1000)]
  refine z_last (le_trans (by norm_num) Rl) u1 y1 (yL.trans (le_trans (by norm_num) uL)) ?_ fin ?_
  · have := abs_sub_abs_le_abs_sub (val (t2s A r1).1) (val A + val r1); linarith only [this, eu, sA, t0, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100)]
  · linarith only [hρ, Rl, (by norm_num : (1 : ℝ) / 2 ^ 95 ≤ 1 / 2 ^ 80 * (11 / 1000))]

/-- **The reduced argument in pairs.** -/
theorem zRed_near {j : ℤ} {J r1 r2 : Binary64} {ρ R : ℝ} (fJ : Fin64 J) (vJ : val J = j) (j1 : |j| ≤ 191) (f1 : Fin64 r1) (f2 : Fin64 r2) (h1 : |val r1| ≤ 1 / 80)
    (h2 : |val r2| ≤ 1 / 2 ^ 51 * |val r1| + 1 / 2 ^ 76) (hr : |val r1 + val r2 - ρ| ≤ 1 / 2 ^ 69 * |ρ| + 1 / 2 ^ 126) (hR : R = j * Real.pi / 128 + ρ) (hρ : |ρ| ≤ 13 / 1000)
    (R0 : 1 / 2 ^ 61 ≤ |R|) :
    ZOK (pF2 (t2s (J * d64 0x3f9921fb54442d00) r1).1 ((t2s (J * d64 0x3f9921fb54442d00) r1).2 + (J * d64 0x3c98469898cc5170 + r2))) R := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := zC_ok
  by_cases hj : j = 0
  · rw [hj, Int.cast_zero] at vJ
    rw [hj, Int.cast_zero, zero_mul, zero_div, zero_add] at hR
    have z : ∀ {y : Binary64}, Fin64 y → Fin64 (J * y) ∧ val (J * y) = 0 := fun {y} fy => by
      obtain ⟨f, v, -⟩ := op_mul fJ fy (by rw [vJ, zero_mul, abs_zero]; positivity)
      exact ⟨f, by rw [v, vJ, zero_mul, roundAt_of_onGrid onGrid_zero]⟩
    rw [← hR] at hr
    exact z_zero (z c1).1 (z c1).2 (z c2).1 (z c2).2 f1 f2 h1 h2 hr R0
  have jr : |(j : ℝ)| ≤ 191 := by rw [← Int.cast_abs]; exact_mod_cast j1
  have jr1 : 1 ≤ |(j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
  have ja := abs_le.1 jr
  have p31 := Real.pi_gt_d2
  have p32 := Real.pi_lt_d2
  have ρ' := abs_le.1 hρ
  have ap : |(j : ℝ) * Real.pi / 128| = |(j : ℝ)| * (Real.pi / 128) := by rw [mul_div_assoc, abs_mul, abs_of_pos (by linarith only [p31] : 0 < Real.pi / 128)]
  have Rl : 11 / 1000 ≤ |R| := by
    have a := abs_sub_abs_le_abs_sub ((j : ℝ) * Real.pi / 128) (-ρ)
    rw [sub_neg_eq_add, ← hR, abs_neg, ap] at a
    have := mul_le_mul_of_nonneg_right jr1 (show 0 ≤ Real.pi / 128 by linarith only [p31])
    linarith only [a, this, hρ, p31]
  have Ru : |R| ≤ 5 := by
    have a := abs_add_le ((j : ℝ) * Real.pi / 128) ρ
    rw [← hR, ap] at a
    have := mul_le_mul_of_nonneg_right jr (show 0 ≤ Real.pi / 128 by linarith only [p31])
    linarith only [a, this, hρ, p32]
  -- `J·C1` is exact
  obtain ⟨a1, a2, -⟩ := op_mul fJ c1 (by
    rw [vJ, c4, abs_mul]; exact (mul_le_mul jr (show |(27633741218861 : ℝ) / 2 ^ 50| ≤ 1 by rw [abs_le]; constructor <;> norm_num) (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have gA : OnGrid (val J * val (d64 0x3f9921fb54442d00)) := by
    refine ⟨j * 27633741218861, -50, by rw [vJ, c4]; push_cast; rw [zpow_neg]; norm_num; ring, ?_, by norm_num⟩
    rw [abs_mul]; norm_num; omega
  rw [roundAt_of_onGrid gA, vJ] at a2
  have Cs : |val (d64 0x3f9921fb54442d00)| ≤ 1 / 40 := by rw [c4, abs_le]; constructor <;> norm_num
  have aA : |val (J * d64 0x3f9921fb54442d00)| ≤ 5 := by
    rw [a2, abs_mul]; exact (mul_le_mul jr Cs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have eC : |(j : ℝ) * (val (d64 0x3f9921fb54442d00) + val (d64 0x3c98469898cc5170) - Real.pi / 128)| ≤ 191 * (1 / 2 ^ 106) := by
    rw [abs_mul]; exact mul_le_mul jr c3 (abs_nonneg _) (by norm_num)
  have pB : |(j : ℝ) * val (d64 0x3c98469898cc5170)| ≤ 191 * (1 / 2 ^ 53) := by rw [abs_mul]; exact mul_le_mul jr c5 (abs_nonneg _) (by norm_num)
  obtain ⟨b1, -, b2⟩ := op_mul fJ c2 (by rw [vJ]; exact pB.trans (by norm_num))
  rw [vJ] at b2
  exact z_far a1 a2 b1 b2 aA pB eC f1 f2 h1 h2 hr hR hρ Rl

/-- **`x - nπ` in a pair.** -/
theorem redZ_ok (b : Bool) {x : Binary64} {r σ : ℝ} {n : ℕ} (fx : Fin64 x) (h0 : 1 / 2 ^ 26 ≤ val x) (hX : val x = n * Real.pi + σ * r) (hσ : σ = 1 ∨ σ = -1) (r0 : 0 < r)
    (r1 : r ≤ Real.pi / 2) :
    Fin64 (redZ b x).1 ∧ Fin64 (redZ b x).2 ∧ |val (redZ b x).1 + val (redZ b x).2 - σ * r| ≤ 1 / 2 ^ 68 * r + 1 / 2 ^ 125 ∧ |val (redZ b x).2| ≤ 1 / 2 ^ 51 * r := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have ax : |val x| = val x := abs_of_pos xp
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := redF_ok26 b fx h0
  have hk : NfKerPOK (nfCRKP Mathri.Sin.F64.TableData.T.ws) := nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok
  have l2 := Mathri.Cos.d1_cos_lower (onGrid_val fx) (Mathri.Sin.abs_val_lt_1024 fx)
  have hC := hk (X := val x + Real.pi / 2) (r := val x - K * Real.pi / 128) (Mathri.Cos.idx_add64 k1) k2 k3 k5 k6 k7
    (by congr 1; push_cast; ring) k4 k8 (by rwa [Real.sin_add_pi_div_two])
  rw [Real.sin_add_pi_div_two] at hC
  have c3 := (abs_pair (S := kp ((redF b x).1 + 64#32) (redF b x).2.1 (redF b x).2.2) hC.1 hC.2.1 hC.2.2.1 hC.2.2.2 l2 (Real.abs_cos_le_one _)).2.2
  have cn : Real.cos (val x) ≠ 0 := fun q => by rw [q, abs_zero] at l2; exact absurd l2 (not_le.2 (by positivity))
  obtain ⟨v1, m, e1, e2⟩ := zIdx_ok k1 k4 cn
  rw [← c3] at v1 e1 e2
  obtain ⟨g1, g2⟩ := zJ_ok v1
  have E := near_unique hX hσ r0 r1 e1 e2
  have σ1 : |σ * r| = r := by rcases hσ with q | q <;> rw [q] <;> simp [abs_of_pos r0]
  have R0 : 1 / 2 ^ 61 ≤ r := by
    have l1 := Mathri.Sin.d1_sin_lower (onGrid_val fx) (by rw [ax]; exact h0) (Mathri.Sin.abs_val_lt_1024 fx)
    have e : |Real.sin (val x)| = |Real.sin (σ * r)| := by
      rw [hX, add_comm, show ((n : ℝ)) = ((n : ℤ) : ℝ) by push_cast; rfl, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [e] at l1
    exact l1.trans (Real.abs_sin_le_abs.trans (le_of_eq σ1))
  have N := zRed_near (j := ((zIdx (redF b x).1 (sgB (kp ((redF b x).1 + 64#32) (redF b x).2.1 (redF b x).2.2).1)).toNat : ℤ) - 64) (R := σ * r) g1 (by rw [g2]; push_cast; ring)
    (by rw [abs_le]; constructor <;> omega) k2 k3 k5 k6 k8 (by rw [← E]; push_cast; ring) (k4.trans (by
      have := Real.pi_lt_d2; norm_num; linarith only [this])) (by rw [σ1]; exact R0)
  unfold ZOK at N
  rw [σ1] at N
  exact N

end Mathri.Special.F64
