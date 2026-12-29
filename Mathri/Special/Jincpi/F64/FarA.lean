/-
The far path of the binary64 `jincpi`, but for its sine: `C·β·S/(a√a)`, `C = 2√2/π²`, for `a = B·4^k`. The pair of `C·β` is divided by
`B`, then by `√B` as in the other functions, and the product with the pair of `S` goes down by `2^k` in its word and by `4^k` in a
product, the only one that may round to a subnormal number.
-/
module

public import Mathri.Special.BesselJ.F64.FarX
public import Mathri.Special.BesselJ.F64.FarData
import Mathri.Special.F64.BackAbs
import Mathri.Special.F64.UlpRel
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.BesselI.F64 Mathri.Special.BesselJ.F64 Mathri.Special.RiemannZeta

set_option exponentiation.threshold 2000

/-- `(c + l)/B`: `y` is the rounded `1/B`. -/
def divP (b : Bool) (B y c l : Binary64) : Binary64 × Binary64 := (c * y, (rsE b (c * y) B c + l) * y)

/-- The errors of `divP` times `B`: `Q = qB`, `M = mB`, `r = yB`. -/
private theorem div_real {c l V r Q e s M ε : ℝ} (hV : 1 / 8 ≤ V) (_ε0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 56) (h : |c + l - V| ≤ ε * V) (hl : |l| ≤ 1 / 2 ^ 12 * V)
    (hr : |r - 1| ≤ 1 / 2 ^ 52) (hQ : |Q - c * r| ≤ 1 / 2 ^ 53 * |c * r| + 1 / 2 ^ 200) (he : |e - (c - Q)| ≤ c / 2 ^ 96)
    (hs : |s - (e + l)| ≤ 1 / 2 ^ 53 * |e + l| + 1 / 2 ^ 200) (hM : |M - s * r| ≤ 1 / 2 ^ 53 * |s * r| + 1 / 2 ^ 200) :
    |Q + M - V| ≤ (ε + 1 / 2 ^ 62) * V ∧ |M| ≤ 1 / 2 ^ 11 * V := by
  have V0 : 0 < V := by linarith only [hV]
  have h' := h.trans (mul_le_mul_of_nonneg_right e1 V0.le)
  have a1 := abs_le.1 h'
  have a2 := abs_le.1 hl
  have c0 : 0 ≤ c := by linarith only [a1.1, a2.2, V0]
  have c1 : c ≤ 1025 / 1024 * V := by linarith only [a1.2, a2.1, V0]
  have cr : |c * (r - 1)| ≤ 1025 / 1024 * V * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_of_nonneg c0]; exact mul_le_mul c1 hr (abs_nonneg _) (by positivity)
  have crb : |c * r| ≤ 1026 / 1024 * V := by
    have := abs_add_le (c * (r - 1)) c
    rw [show c * (r - 1) + c = c * r by ring, abs_of_nonneg c0] at this
    linarith only [this, cr, c1, V0]
  have Qc : |Q - c| ≤ 7 / 4 / 2 ^ 52 * V := by
    have := abs_add_le (Q - c * r) (c * (r - 1))
    rw [show Q - c * r + c * (r - 1) = Q - c by ring] at this
    linarith only [this, hQ, cr, crb, hV]
  have eb : |e| ≤ 2 / 2 ^ 52 * V := by
    have := abs_le_of_sub he
    rw [abs_sub_comm c Q] at this
    linarith only [this, Qc, c1, V0]
  have elb : |e + l| ≤ 5 / 4 / 2 ^ 12 * V := (abs_add_le _ _).trans (by linarith only [eb, hl, V0])
  have sb : |s| ≤ 3 / 2 / 2 ^ 12 * V := by
    have := abs_le_of_sub hs
    linarith only [this, elb, hV]
  have rb : |r| ≤ 1 + 1 / 2 ^ 52 := by
    have := abs_add_le (r - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith only [this, hr]
  have sr : |s * r| ≤ 7 / 4 / 2 ^ 12 * V := by
    rw [abs_mul]; exact (mul_le_mul sb rb (abs_nonneg _) (by positivity)).trans (by linarith only [V0])
  constructor
  · -- `Q + (c - Q + l)·r - (c + l) = (1 - r)(Q - c - l)`
    have i1 : |(1 - r) * (Q - c - l)| ≤ 1 / 2 ^ 52 * (5 / 4 / 2 ^ 12 * V) := by
      rw [abs_mul, abs_sub_comm 1 r]
      refine mul_le_mul hr ((abs_sub _ _).trans ?_) (abs_nonneg _) (by norm_num)
      linarith only [Qc, hl, V0]
    have i2 : |(s - (e + l)) * r| ≤ (1 / 2 ^ 53 * (5 / 4 / 2 ^ 12 * V) + 1 / 2 ^ 200) * (1 + 1 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul (hs.trans (by linarith only [elb])) rb (abs_nonneg _) (by positivity)
    have i3 : |(e - (c - Q)) * r| ≤ 2 / 2 ^ 96 * V * (1 + 1 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul (he.trans (by linarith only [c1, V0])) rb (abs_nonneg _) (by positivity)
    have t1 := abs_add_le (c + l - V) ((1 - r) * (Q - c - l))
    have t2 := abs_add_le (c + l - V + (1 - r) * (Q - c - l)) ((e - (c - Q)) * r)
    have t3 := abs_add_le (c + l - V + (1 - r) * (Q - c - l) + (e - (c - Q)) * r) ((s - (e + l)) * r)
    have t4 := abs_add_le (c + l - V + (1 - r) * (Q - c - l) + (e - (c - Q)) * r + (s - (e + l)) * r) (M - s * r)
    rw [show c + l - V + (1 - r) * (Q - c - l) + (e - (c - Q)) * r + (s - (e + l)) * r + (M - s * r) = Q + M - V by ring] at t4
    linarith only [t1, t2, t3, t4, h, i1, i2, i3, hM, sr, hV]
  · have := abs_le_of_sub hM
    linarith only [this, sr, hV]

theorem divP_spec (b : Bool) {B y c l : Binary64} {V ε ν : ℝ} (P : Pr c l V ε ν) (fB : Fin64 B) (fy : Fin64 y) (h1 : 1 ≤ val B) (h4 : val B ≤ 4)
    (hy : |val y - 1 / val B| ≤ 1 / 2 ^ 52 * (1 / val B)) (hV : 1 / 8 ≤ V) (hV' : V ≤ 2) (ε0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 56) (n1 : ν ≤ 1 / 2 ^ 12) :
    Pr (divP b B y c l).1 (divP b B y c l).2 (V / val B) (ε + 1 / 2 ^ 62) (1 / 2 ^ 11) := by
  obtain ⟨fc, fl, hs, hl⟩ := P
  have B0 : 0 < val B := by linarith only [h1]
  have V0 : 0 < V := by linarith only [hV]
  have zz : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 202 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have big : (64 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 6 ≤ 1000))
  have hl' : |val l| ≤ 1 / 2 ^ 12 * V := hl.trans (mul_le_mul_of_nonneg_right n1 V0.le)
  have lb := abs_le.1 hl'
  have sb := abs_le.1 (hs.trans (mul_le_mul_of_nonneg_right e1 V0.le))
  have c0 : 1 / 16 ≤ val c := by linarith only [lb.2, sb.1, hV]
  have c1 : val c ≤ 3 := by linarith only [lb.1, sb.2, hV']
  -- `y = r/B`
  obtain ⟨r, hr⟩ : ∃ r, r = val y * val B := ⟨_, rfl⟩
  have r1 : |r - 1| ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_right hy B0.le
    rw [mul_assoc, one_div_mul_cancel B0.ne', mul_one] at this
    calc |r - 1| = |val y - 1 / val B| * val B := by rw [hr, ← abs_of_pos B0, ← abs_mul, abs_of_pos B0, sub_mul, one_div_mul_cancel B0.ne']
      _ ≤ _ := this
  have iB : 1 / 4 ≤ 1 / val B := one_div_le_one_div_of_le B0 h4
  have iB' : 1 / val B ≤ 1 := by rw [div_le_one B0]; exact h1
  have yb := abs_le.1 hy
  have y1 : val y ≤ 2 := by linarith only [yb.2, iB']
  have y2 : 1 / 8 ≤ val y := by linarith only [yb.1, iB]
  have y0 : 0 < val y := by linarith only [y2]
  have cy : |val c * val y| ≤ 6 := by
    rw [abs_of_pos (mul_pos (by linarith only [c0]) y0)]
    exact (mul_le_mul c1 y1 y0.le (by norm_num)).trans (by norm_num)
  have cy0 : 1 / 128 ≤ val c * val y := le_trans (by norm_num) (mul_le_mul c0 y2 (by norm_num) (by linarith only [c0]))
  obtain ⟨fq, -, eq⟩ := op_mul fc fy (cy.trans (by linarith only [big]))
  -- everything times `B`
  have up : ∀ {x z : ℝ}, |x - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 → |x * val B - z * val B| ≤ 1 / 2 ^ 53 * |z * val B| + 1 / 2 ^ 200 := by
    intro x z h
    have := mul_le_mul_of_nonneg_right h B0.le
    rw [← sub_mul, abs_mul, abs_mul, abs_of_pos B0]
    have k := mul_le_mul zz h4 B0.le (by positivity)
    linarith only [this, k]
  have hQ := up eq
  rw [show val c * val y * val B = val c * r by rw [hr]; ring] at hQ
  have q0 := abs_le.1 eq
  rw [abs_of_nonneg (by linarith only [cy0])] at q0
  have qa : 1 / 256 ≤ val (c * y) := by linarith only [q0.1, cy0, zz]
  have qb : val (c * y) ≤ 8 := by
    rw [abs_of_nonneg (by linarith only [cy0])] at cy
    linarith only [q0.2, cy, zz]
  have qs : |val c - val (c * y) * val B| ≤ val c / 2 ^ 47 := by
    have a := abs_sub_le (val c) (val c * r) (val (c * y) * val B)
    rw [abs_sub_comm (val c * r), show val c - val c * r = -(val c * (r - 1)) by ring, abs_neg, abs_mul, abs_of_pos (by linarith only [c0] : 0 < val c)] at a
    have k := mul_le_mul_of_nonneg_left r1 (show 0 ≤ val c by linarith only [c0])
    have g : |val c * r| ≤ 2 * val c := by
      rw [abs_mul, abs_of_pos (by linarith only [c0] : 0 < val c), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith only [c0])
      have := abs_add_le (r - 1) 1
      rw [sub_add_cancel, abs_one] at this
      linarith only [this, r1]
    linarith only [a, hQ, k, g, c0]
  obtain ⟨fe, ee⟩ := rsE_spec b fq fB fc (by rw [abs_of_nonneg (by linarith only [qa])]; exact le_trans (by norm_num) qa)
    (by rw [abs_of_nonneg (by linarith only [qa])]; exact qb.trans (by norm_num)) (by rw [abs_of_pos B0]; exact le_trans (by norm_num) h1)
    (by rw [abs_of_pos B0]; exact h4.trans (by norm_num)) (le_trans (by norm_num) c0) (c1.trans (by norm_num)) qs
  have eb : |val (rsE b (c * y) B c)| ≤ 1 := by
    have := abs_le_of_sub ee
    linarith only [this, qs, c1, c0]
  obtain ⟨fs, -, es⟩ := op_add fe fl ((abs_add_le _ _).trans (by linarith only [eb, hl', hV', big]))
  have sb' : |val (rsE b (c * y) B c + l)| ≤ 4 := by
    have a := abs_le_of_sub es
    have d := abs_add_le (val (rsE b (c * y) B c)) (val l)
    linarith only [a, d, eb, hl', hV', zz]
  obtain ⟨fm, -, em⟩ := op_mul fs fy (by
    rw [abs_mul, abs_of_pos y0]; exact (mul_le_mul sb' y1 y0.le (by norm_num)).trans (by linarith only [big]))
  have hM := up em
  rw [show val (rsE b (c * y) B c + l) * val y * val B = val (rsE b (c * y) B c + l) * r by rw [hr]; ring] at hM
  obtain ⟨g1, g2⟩ := div_real hV ε0 e1 hs hl' r1 hQ ee (es.trans (by linarith only [zz])) hM
  have iv : V / val B * val B = V := div_mul_cancel₀ _ B0.ne'
  refine ⟨fq, fm, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ B0
    rw [← abs_of_pos B0, ← abs_mul, abs_of_pos B0, sub_mul, add_mul, mul_assoc, iv]; exact g1
  · refine le_of_mul_le_mul_right ?_ B0
    rw [← abs_of_pos B0, ← abs_mul, abs_of_pos B0, mul_assoc, iv]; exact g2

/-- `2√2/π²`. -/
noncomputable def CJ : ℝ := 2 * √2 / Real.pi ^ 2

/-- `2√2/π²` as a pair. -/
def kH : Binary64 := ExecFloat.Binary.ofNatBits 0x3fd25751e5614413
def kL : Binary64 := ExecFloat.Binary.ofNatBits 0xbc76213a285b8094

private theorem sqrt2 : 0x16a09e667f3bcc908b2fb1366ea9 / 2 ^ 108 ≤ √2 ∧ √2 ≤ 0x16a09e667f3bcc908b2fb1366eaa / 2 ^ 108 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

theorem kH_ok : Fin64 kH ∧ Fin64 kL ∧ |val kH + val kL - CJ| ≤ 1 / 2 ^ 90 ∧ |val kL| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f0, v0⟩ := of_decodes (w := 0x3fd25751e5614413) (q := (0x125751e5614413 / 2 ^ 54 : ℚ)) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbc76213a285b8094) (q := (-0x16213a285b8094 / 2 ^ 108 : ℚ)) (by decide +kernel)
  obtain ⟨p0, p1⟩ := Mathri.Real.pi_mem96
  obtain ⟨s0, s1⟩ := sqrt2
  have hπ := Real.pi_pos
  unfold kH kL CJ
  rw [v0, v1]
  have q0 := pow_le_pow_left₀ (by norm_num) p0 2
  have q1 := pow_le_pow_left₀ hπ.le p1 2
  refine ⟨f0, f1, ?_, by norm_num⟩
  rw [abs_le]
  constructor
  · have h : 2 * √2 / Real.pi ^ 2 ≤ 0x125751e5614413 / 2 ^ 54 - 0x16213a285b8094 / 2 ^ 108 + 1 / 2 ^ 90 := by
      rw [div_le_iff₀ (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left q0 (by norm_num))
      refine (mul_le_mul_of_nonneg_left s1 (by norm_num)).trans ?_
      norm_num
    push_cast; linarith only [h]
  · have h : 0x125751e5614413 / 2 ^ 54 - 0x16213a285b8094 / 2 ^ 108 - 1 / 2 ^ 90 ≤ 2 * √2 / Real.pi ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left q1 (by norm_num)) ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left s0 (by norm_num))
      norm_num
    push_cast; linarith only [h]

theorem CJ_mem : 1 / 4 ≤ CJ ∧ CJ ≤ 1 / 2 := by
  obtain ⟨-, -, h, l⟩ := kH_ok
  obtain ⟨-, v0⟩ := of_decodes (w := 0x3fd25751e5614413) (q := (0x125751e5614413 / 2 ^ 54 : ℚ)) (by decide +kernel)
  have e : val kH = ((0x125751e5614413 / 2 ^ 54 : ℚ) : ℝ) := v0
  have a := abs_le.1 h
  have b := abs_le.1 l
  rw [e] at a
  push_cast at a
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

/-- `a = B·4^k` and the pair of `8/a`. -/
theorem baseJ (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 255 / 16 ≤ val x) :
    ∃ k : ℕ, k ≤ 511 ∧ kW (wd x) = BitVec.ofNat 64 (k * 2 ^ 53) ∧ Fin64 (bF (wd x)) ∧ val (bF (wd x)) * 2 ^ (2 * k) = val x ∧
      1 ≤ val (bF (wd x)) ∧ val (bF (wd x)) < 4 ∧ Fin64 (d64 0x3ff0000000000000 / bF (wd x)) ∧
      |val (d64 0x3ff0000000000000 / bF (wd x)) - 1 / val (bF (wd x))| ≤ 1 / 2 ^ 52 * (1 / val (bF (wd x))) ∧
      Fin64 (rsE b (bF (wd x)) (d64 0x3ff0000000000000 / bF (wd x)) (d64 0x3ff0000000000000)) ∧
      |val (rsE b (bF (wd x)) (d64 0x3ff0000000000000 / bF (wd x)) (d64 0x3ff0000000000000)) - (1 - val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x)))| ≤ 1 / 2 ^ 96 ∧
      Fin64 (d64 0x3ff0000000000000 / bF (wd x) * pF 3 (kW (wd x))) ∧
      val (d64 0x3ff0000000000000 / bF (wd x) * pF 3 (kW (wd x))) = 8 / val x * (val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x))) ∧
      |val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x)) - 1| ≤ 9 / 16 / 2 ^ 52 := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨k, hk5, eK, fB, vB, B1, B4⟩ := sc_spec fx (by linarith only [hx])
  change kW (wd x) = _ at eK
  change Fin64 (bF (wd x)) at fB
  change val (bF (wd x)) * _ = _ at vB
  change 1 ≤ val (bF (wd x)) at B1
  change val (bF (wd x)) < 4 at B4
  rw [eK]
  generalize bF (wd x) = B at *
  have B0 : 0 < val B := by linarith only [B1]
  obtain ⟨fy, ey, fe, -, ee⟩ := far_y b fB B1 B4
  have ey' : |val (d64 0x3ff0000000000000 / B) - 1 / val B| ≤ 1 / 2 ^ 52 * (1 / val B) :=
    ey.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  obtain ⟨fP, vP⟩ := pF_spec (s := 3) (by norm_num) hk5
  obtain ⟨fY, vY⟩ := far_Y fy fP (by norm_num) (by norm_num) hk5 vP B1 B4 ey'
  have p2 : (0 : ℝ) < 2 ^ (2 * k) := by positivity
  have et : (2 : ℝ) ^ ((3 : ℕ) : ℤ) * 2 ^ (-(2 * k : ℕ) : ℤ) = 8 / val x * val B := by
    rw [← vB, zpow_neg, zpow_natCast, zpow_natCast]; field_simp; norm_num
  have vY' : val (d64 0x3ff0000000000000 / B * pF 3 (BitVec.ofNat 64 (k * 2 ^ 53))) = 8 / val x * (val B * val (d64 0x3ff0000000000000 / B)) := by
    rw [vY, et]; ring
  have r9 : |val B * val (d64 0x3ff0000000000000 / B) - 1| ≤ 9 / 16 / 2 ^ 52 := by
    rw [show val B * val (d64 0x3ff0000000000000 / B) - 1 = val B * (val (d64 0x3ff0000000000000 / B) - 1 / val B) by field_simp, abs_mul, abs_of_pos B0]
    refine (mul_le_mul_of_nonneg_left ey B0.le).trans (le_of_eq ?_); field_simp
  exact ⟨k, hk5, rfl, fB, vB, B1, B4, fy, ey', fe, ee, fY, vY', r9⟩

end Mathri.Special.Jincpi.F64
