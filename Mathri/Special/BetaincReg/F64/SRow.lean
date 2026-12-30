/-
The uniform form near the mean from its exponent (a pair) and the doubles `c`, `m`, `w` (`sLow`): `erfc(√E)/2 + exp(-E)·√(c/2π)·S` within
`6.94·2^-53` of `I_x(a, b)`, and within `4.4·2^-53` where that is more than 1/2 (`sLow_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.ErxF
public import Mathri.Special.BetaincReg.F64.STab
public import Mathri.Special.BetaincReg.F64.Log1m
public import Mathri.Special.BetaincReg.F64.LogExp
public import Mathri.Special.BetaincReg.F64.UniChain
import Mathri.Special.BetaincReg.F64.SReal
import Mathri.Special.BetaincReg.F64.UniOK
import Mathri.Special.Gelu.Real
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.F64.Abs
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics Mathri.Special.BetaincReg

set_option exponentiation.threshold 1100

/-- The uniform form; the exponent of two is the second result. -/
noncomputable def sLow (b : Bool) (E : Pair) (C M W G : Binary64) : Pair × BitVec 64 :=
  let Ec := if d64 0x26f0000000000000 < E.1 then E else (d64 0x26f0000000000000, d64 0)
  let ee := exG b (pSqrtN b Ec)
  let D := xp2 b (pMul b (pNeg E) iln2P)
  let f := t2s ee.1 (spF b C M W * G)
  (pMul b (D.1, D.2.1) (f.1, f.2 + ee.2), D.2.2)

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

variable {E : Pair} {U : ℝ}

/-- Square roots of near numbers. -/
private theorem sq_near {x y η κ ε : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h0 : 0 ≤ η) (k0 : 0 ≤ κ) (e0 : 0 < ε) (h : |x - y| ≤ η * y + κ * √y + ε ^ 2) :
    |√x - √y| ≤ η * √y + κ + ε := by
  have a := Real.sqrt_nonneg x
  have c := Real.sqrt_nonneg y
  have ex := Real.sq_sqrt x0
  have ey := Real.sq_sqrt y0
  generalize √x = s at *
  generalize √y = t at *
  rw [← ex, ← ey] at h
  by_contra! hh
  have p : 0 < η * t + κ + ε := by positivity
  have e : |s ^ 2 - t ^ 2| = |s - t| * (s + t) := by rw [show s ^ 2 - t ^ 2 = (s - t) * (s + t) by ring, abs_mul, abs_of_nonneg (add_nonneg a c)]
  rw [e] at h
  have q : |s - t| ≤ s + t := abs_le.2 ⟨by linarith only [a], by linarith only [c]⟩
  have m : ε < s + t := by have := mul_nonneg h0 c; linarith only [q, hh, k0, this]
  have := mul_lt_mul_of_pos_right hh (e0.trans m)
  have h2 := mul_le_mul_of_nonneg_left (show t ≤ s + t by linarith only [a]) p.le
  have h3 := mul_lt_mul_of_pos_left m e0
  have h4 := mul_nonneg (add_nonneg (mul_nonneg h0 c) k0) a
  have h5 := mul_nonneg k0 c
  nlinarith only [this, h, h2, h3, h4, h5]

/-- `erfcx(√U)/2`. -/
private theorem ee_ok (b : Bool) (hE : Da (1 / 2 ^ 66 * U + 1 / 2 ^ 100 * √U + 1 / 2 ^ 198) E U) (U0 : 0 ≤ U) (U1 : U ≤ 159 / 10) :
    Da ((1 / 7 + 1 / 1000) / 2 ^ 53) (exG b (pSqrtN b (if d64 0x26f0000000000000 < E.1 then E else (d64 0x26f0000000000000, d64 0)))) (erfcx √U / 2) ∧
      Nm (exG b (pSqrtN b (if d64 0x26f0000000000000 < E.1 then E else (d64 0x26f0000000000000, d64 0)))) := by
  obtain ⟨ft, vt⟩ := of_decodes (w := 0x26f0000000000000) (q := 1 / 2 ^ 400) (by decide +kernel)
  have vt : val (d64 0x26f0000000000000) = 1 / 2 ^ 400 := by have h : val (d64 0x26f0000000000000) = _ := vt; rw [h]; push_cast; ring
  have s0 := Real.sqrt_nonneg U
  have s1 : √U ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; exact U1.trans (by norm_num)
  have err := hE.err
  have hh := hE.sh
  -- the clamped pair
  have key : ∃ X, Dw 0 (if d64 0x26f0000000000000 < E.1 then E else (d64 0x26f0000000000000, d64 0)) X ∧ 1 / 2 ^ 401 ≤ X ∧ X ≤ 16 ∧
      |X - U| ≤ 1 / 2 ^ 66 * U + 1 / 2 ^ 100 * √U + (1 / 2 ^ 98) ^ 2 := by
    split_ifs with h
    · rw [lt_iff ft hE.fh, vt] at h
      have p1 : 0 < val E.1 := lt_trans (by positivity) h
      rw [abs_of_pos p1] at hh
      obtain ⟨h1, h2⟩ := abs_le.1 hh
      obtain ⟨e1, e2⟩ := abs_le.1 err
      refine ⟨val E.1 + val E.2, hE.self, ?_, ?_, err.trans ?_⟩
      · have : (1 : ℝ) / 2 ^ 401 = 1 / 2 ^ 400 / 2 := by norm_num
        rw [this]; linarith only [h, h1, p1]
      · norm_num at e2 ⊢; linarith only [e2, U1, s1, U0]
      · norm_num
    · rw [lt_iff ft hE.fh, vt, not_lt] at h
      have o := Dw.single ft d64_zero.1 d64_zero.2
      rw [vt] at o
      refine ⟨_, o.1, by norm_num, by norm_num, ?_⟩
      -- the value itself is tiny
      have t : |val E.1 + val E.2| ≤ 1 / 2 ^ 300 ∨ val E.1 + val E.2 ≤ 1 / 2 ^ 300 := by
        rcases le_total 0 (val E.1) with p | p
        · left
          have := T (abs_of_nonneg p).le hh
          rw [abs_of_nonneg p] at this
          refine this.trans ?_
          have q : (1 : ℝ) / 2 ^ 400 * 2 ≤ 1 / 2 ^ 300 := by norm_num
          linarith only [q, h]
        · right
          rw [abs_of_nonpos p] at hh
          have := (abs_le.1 hh).2
          have q : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
          linarith only [this, p, q]
      have t' : val E.1 + val E.2 ≤ 1 / 2 ^ 300 := t.elim (fun h => (le_abs_self _).trans h) id
      have q : (1 : ℝ) / 2 ^ 400 + 1 / 2 ^ 300 + 1 / 2 ^ 198 ≤ (1 / 2 ^ 98) ^ 2 := by norm_num
      have q1 : (0 : ℝ) < 1 / 2 ^ 400 := by positivity
      have q2 : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
      have m1 : 0 ≤ 1 / 2 ^ 66 * U := by positivity
      have m2 : 0 ≤ 1 / 2 ^ 100 * √U := by positivity
      have e1 := (abs_le.1 err).1
      rw [abs_le]
      constructor
      · linarith only [e1, t', q, q1]
      · linarith only [q, q1, q2, m1, m2, U0, (by positivity : (0 : ℝ) < 1 / 2 ^ 198)]
  obtain ⟨X, hX, X0, X1, eX⟩ := key
  generalize (if d64 0x26f0000000000000 < E.1 then E else (d64 0x26f0000000000000, d64 0)) = P at hX ⊢
  have Xp : 0 < X := lt_of_lt_of_le (by positivity) X0
  have h := (Dw.sqrt b hX (by norm_num) ⟨by rw [abs_of_pos Xp]; exact le_trans (by norm_num) X0, by rw [abs_of_pos Xp]; exact X1.trans (by norm_num)⟩ Xp).1
  generalize pSqrtN b P = s at h ⊢
  have n := sq_near Xp.le U0 (by positivity) (by positivity) (by positivity) eX
  have q0 := Real.sqrt_nonneg X
  have q1 : √X ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; exact X1.trans (by norm_num)
  have e := h.err
  rw [abs_of_nonneg q0] at e
  have d : |val s.1 + val s.2 - √U| ≤ 1 / 2 ^ 64 := by
    have := T e n
    rw [show val s.1 + val s.2 - √X + (√X - √U) = val s.1 + val s.2 - √U by ring] at this
    refine this.trans ?_
    have U' : √U ≤ 399 / 100 := by rw [Real.sqrt_le_left (by norm_num)]; exact U1.trans (by norm_num)
    norm_num; linarith only [q1, U']
  have p : 0 ≤ val s.1 + val s.2 := by
    have := (abs_le.1 e).1
    norm_num at this ⊢; linarith only [this, q0]
  have U' : √U ≤ 399 / 100 := by rw [Real.sqrt_le_left (by norm_num)]; exact U1.trans (by norm_num)
  obtain ⟨g, ng⟩ := exG_spec b h.self p (by have := (abs_le.1 d).2; norm_num at this ⊢; linarith only [this, U'])
  have l := Gelu.erfcx_lip p s0
  refine ⟨?_, ng⟩
  refine Da.mono (g.to (F := 1 / 2 ^ 64) ?_) (by norm_num)
  rw [← sub_div, abs_div, abs_two]
  norm_num at l d ⊢; linarith only [l, d]

/-- The second term. -/
private theorem y_ok {s G : Binary64} {S g : ℝ} (fs : Fin64 s) (fG : Fin64 G) (eS : |val s - S| ≤ 455 / 100 / 2 ^ 53) (aS : |val s| ≤ 366 / 1000)
    (g0 : 0 < g) (g1 : g ≤ 1 / 10) (eG : |val G - g| ≤ 357 / 100 / 2 ^ 53 * g + 1 / 2 ^ 200) :
    Fin64 (s * G) ∧ |val (s * G)| ≤ 37 / 1000 ∧ |val (s * G) - g * S| ≤ 623 / 100 / 2 ^ 53 * g + 1 / 2 ^ 199 := by
  have aG : |val G| ≤ g * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200 := by
    have := T eG (abs_of_pos g0).le
    rw [sub_add_cancel] at this
    refine this.trans ?_
    norm_num; linarith only [g0]
  have m := P aS aG
  have B : (1 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have m' : |val s * val G| ≤ 368 / 10000 := m.trans (by norm_num; linarith only [g1])
  obtain ⟨f, -, e⟩ := op_mul fs fG (by linarith only [m', B])
  have t := T (T e (P aS eG)) (P (abs_of_pos g0).le eS)
  rw [show val (s * G) - val s * val G + val s * (val G - g) + g * (val s - S) = val (s * G) - g * S by ring] at t
  have C : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  refine ⟨f, ?_, ?_⟩
  · have := T e m'
    rw [sub_add_cancel] at this
    refine this.trans ?_
    generalize |val s * val G| = q at m' ⊢
    refine le_trans (b := 1 / 2 ^ 53 * q + 1 / 2 ^ 300 + 368 / 10000) (by linarith only [C]) ?_
    norm_num; linarith only [m']
  · refine t.trans ?_
    generalize |val s * val G| = q at m ⊢
    refine le_trans (b := 1 / 2 ^ 53 * q + 1 / 2 ^ 300 + 366 / 1000 * (357 / 100 / 2 ^ 53 * g + 1 / 2 ^ 200) + g * (455 / 100 / 2 ^ 53)) (by linarith only [C]) ?_
    norm_num at m ⊢; linarith only [m, g0]

/-- The sum of the two terms. -/
private theorem f_ok {e : Pair} {y : Binary64} {Q Y ε : ℝ} (he : Da ε e Q) (ne : Nm e) (fy : Fin64 y) (aQ : |Q| ≤ 1 / 2) (aE : ε ≤ 1 / 2 ^ 50) (ay : |val y| ≤ 37 / 1000)
    (lo : 1 / 50 ≤ |val e.1 + val y|) :
    Da (ε + |val y - Y| + 1 / 2 ^ 101) ((t2s e.1 y).1, (t2s e.1 y).2 + e.2) (Q + Y) := by
  have ne' : |val e.2| ≤ |val e.1| / 2 ^ 53 := ne
  have h1 : |val e.1| ≤ 6 / 10 := by
    have := T (T he.err aQ) ((abs_neg _).trans_le ne')
    rw [show val e.1 + val e.2 - Q + Q + -val e.2 = val e.1 by ring] at this
    norm_num at this aE; linarith only [this, aE]
  have B : (1 : ℝ) ≤ 2 ^ 900 := by norm_num
  obtain ⟨d, n⟩ := Dw.two he.fh fy (by linarith only [h1, B]) (by linarith only [ay, B])
  have n' : |val (t2s e.1 y).2| ≤ |val (t2s e.1 y).1| / 2 ^ 53 := n
  have dd := d.err
  have ex : val (t2s e.1 y).1 + val (t2s e.1 y).2 = val e.1 + val y := by
    rw [zero_div, zero_mul] at dd; linarith only [abs_nonpos_iff.1 dd]
  have f1 := d.fh
  have f2 := d.fl
  show Da _ ((t2s e.1 y).1, (t2s e.1 y).2 + e.2) _
  generalize t2s e.1 y = f at *
  have s1 : |val e.1 + val y| ≤ 637 / 1000 := (T h1 ay).trans (by norm_num)
  have s2 : |val e.1 + val y| ≤ |val f.1| + |val f.1| / 2 ^ 53 := by rw [← ex]; exact T le_rfl n'
  have s3 : |val f.1| ≤ |val e.1 + val y| + |val f.1| / 2 ^ 53 := by
    have := T (le_refl |val e.1 + val y|) ((abs_neg _).trans_le n')
    rwa [show val e.1 + val y + -val f.2 = val f.1 by linarith only [ex]] at this
  have f0 := abs_nonneg (val f.1)
  have t := T n' ne'
  have t' : |val f.2 + val e.2| ≤ 1 / 2 ^ 52 := t.trans (by norm_num at s3 ⊢; linarith only [s3, s1, h1, f0])
  have B2 : (1 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have C : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  obtain ⟨g1, -, g2⟩ := op_add f2 he.fl (t'.trans (le_trans (by norm_num) B2))
  refine ⟨f1, g1, ?_, ?_⟩
  · show |val (f.2 + e.2)| ≤ |val f.1| / 2 ^ 50
    -- `y ≤ 0.037` and the sum is at least 0.02
    have q1 : |val e.1| ≤ 285 / 100 * |val e.1 + val y| := by
      have := T (le_refl |val e.1 + val y|) ((abs_neg _).trans_le ay)
      rw [show val e.1 + val y + -val y = val e.1 by ring] at this
      linarith only [this, lo]
    have q2 : |val f.2 + val e.2| ≤ 5 / 2 ^ 53 * |val f.1| := by
      refine t.trans ?_
      norm_num at s2 ⊢; linarith only [q1, s2, f0]
    have q3 := T g2 q2
    rw [sub_add_cancel] at q3
    refine q3.trans ?_
    generalize |val f.2 + val e.2| = z at q2 ⊢
    refine le_trans (b := 1 / 2 ^ 53 * z + 1 / 2 ^ 300 + 5 / 2 ^ 53 * |val f.1|) (by linarith only [C]) ?_
    norm_num at q2 s2 ⊢; linarith only [q2, s2, lo, f0]
  · show |val f.1 + val (f.2 + e.2) - (Q + Y)| ≤ _
    have := T (T he.err (le_refl |val y - Y|)) g2
    rw [show val e.1 + val e.2 - Q + (val y - Y) + (val (f.2 + e.2) - (val f.2 + val e.2)) = val f.1 + val (f.2 + e.2) - (Q + Y) by linarith only [ex]] at this
    refine this.trans ?_
    generalize |val f.2 + val e.2| = z at t' ⊢
    refine le_trans (b := ε + |val y - Y| + (1 / 2 ^ 53 * z + 1 / 2 ^ 300)) (by linarith only [C]) ?_
    norm_num at t' ⊢; linarith only [t']

/-- The exponential. -/
private theorem d_ok (b : Bool) (U0 : 0 ≤ U) (U1 : U ≤ 159 / 10) (hE : Da (1 / 2 ^ 62) E U) :
    ∃ K : ℤ, ((xp2 b (pMul b (pNeg E) iln2P)).2.2.toNat : ℤ) = K + 2048 ∧ -26 ≤ K ∧ K ≤ 1 ∧
      Dw (2 ^ 40) ((xp2 b (pMul b (pNeg E) iln2P)).1, (xp2 b (pMul b (pNeg E) iln2P)).2.1) (Real.exp (-U) / 2 ^ K) ∧ Real.exp (-U) / 2 ^ K ≤ 4 ∧
      1 / 8 ≤ Real.exp (-U) / 2 ^ K := by
  obtain ⟨hi, -⟩ := iln2P_ok
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have l0 : 0 < Real.log 2 := by linarith only [l1]
  have i1 : 1 / Real.log 2 ≤ 3 / 2 := by rw [div_le_iff₀ l0]; linarith only [l1]
  have i0 : 0 < 1 / Real.log 2 := by positivity
  have ai : |1 / Real.log 2| ≤ 3 / 2 := by rw [abs_of_pos i0]; exact i1
  have aU : |-U| ≤ 159 / 10 := by rw [abs_neg, abs_of_nonneg U0]; exact U1
  have hn := Da.neg hE
  have ei := hi.err
  have b1 := T hn.err aU
  have b2 := T ei ai
  rw [sub_add_cancel] at b1 b2
  have g := pMul_any (M := 2 ^ 5) b hn.self hi.self (by norm_num) (by norm_num) (b1.trans (by norm_num)) (b2.trans (by
    rw [abs_of_pos i0]; generalize 1 / Real.log 2 = v at i1 ⊢; norm_num; linarith only [i1]))
  have a := P b1 b2
  have c := T (T (P hn.err ai) (P aU ei)) (P hn.err ei)
  rw [show (val (pNeg E).1 + val (pNeg E).2 - -U) * (1 / Real.log 2) + -U * (val iln2P.1 + val iln2P.2 - 1 / Real.log 2) +
    (val (pNeg E).1 + val (pNeg E).2 - -U) * (val iln2P.1 + val iln2P.2 - 1 / Real.log 2) =
    (val (pNeg E).1 + val (pNeg E).2) * (val iln2P.1 + val iln2P.2) - -U * (1 / Real.log 2) by ring] at c
  have h : Da (1 / 2 ^ 61) (pMul b (pNeg E) iln2P) (-U * (1 / Real.log 2)) := by
    refine Da.mono (Da.to g c) ?_
    generalize |(val (pNeg E).1 + val (pNeg E).2) * (val iln2P.1 + val iln2P.2)| = q at a ⊢
    rw [abs_of_pos i0] at a ⊢
    generalize 1 / Real.log 2 = v at i0 i1 a ⊢
    norm_num at a ⊢; linarith only [a, i1]
  have m := mul_le_mul U1 i1 i0.le (by norm_num)
  have m0 := mul_nonneg U0 i0.le
  obtain ⟨K, k1, k2, k3, -, -, k4⟩ := xp2_spec b h (by linarith only [m]) (by linarith only [m0]) (by norm_num)
  have e2 : (2 : ℝ) ^ (-U * (1 / Real.log 2)) = Real.exp (-U) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; field_simp
  rw [e2] at k4
  refine ⟨K, k1, ?_, ?_, k4.mono (by norm_num), ?_, ?_⟩
  · have : (-26 : ℝ) ≤ K := by linarith only [k2, m]
    exact_mod_cast this
  · have : (K : ℝ) ≤ 1 := by linarith only [k3, m0]
    exact_mod_cast this
  · rw [div_le_iff₀ (by positivity), ← e2, ← Real.rpow_intCast, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [k2])
  · rw [le_div_iff₀ (by positivity), ← e2, ← Real.rpow_intCast, show (1 / 8 : ℝ) = 2 ^ (-3 : ℝ) by rw [Real.rpow_neg zero_le_two]; norm_num,
      ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [k3])

/-- The product of the two, `V = exp(-U)·R` within `2^-52` of `I`. -/
private theorem last {b : Bool} {D f : Pair} {k : ℤ} {X R I κ : ℝ} (hD : Dw (2 ^ 40) D (X / 2 ^ k)) (X1 : X / 2 ^ k ≤ 4) (hX : 1 / 8 ≤ X / 2 ^ k)
    (R0 : 1 / 50 ≤ R) (R1 : R ≤ 6 / 10) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 493 / 100) (hf : Da (κ / 2 ^ 53 * R) f R) (hI : |X * R - I| ≤ 1 / 2 ^ 52 * I) :
    Da ((κ + 201 / 100) / 2 ^ 53 * (I / 2 ^ k)) (pMul b D f) (I / 2 ^ k) := by
  have k0 : (0 : ℝ) < 2 ^ k := by positivity
  have hI' : |X / 2 ^ k * R - I / 2 ^ k| ≤ 1 / 2 ^ 52 * (I / 2 ^ k) := by
    rw [show X / 2 ^ k * R - I / 2 ^ k = (X * R - I) / 2 ^ k by ring, abs_div, abs_of_pos k0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hI k0.le
  generalize I / 2 ^ k = J at hI' ⊢
  generalize X / 2 ^ k = x at *
  have x0 : 0 < x := by linarith only [hX]
  have eD := hD.err
  rw [abs_of_pos x0] at eD
  have ax : |x| ≤ x := (abs_of_pos x0).le
  have aR : |R| ≤ R := (abs_of_pos (by linarith only [R0])).le
  have b1 := T eD ax
  have b2 := T hf.err aR
  rw [sub_add_cancel] at b1 b2
  have Rp : 0 < R := by linarith only [R0]
  have κR := mul_le_mul_of_nonneg_right κ1 Rp.le
  have b2' : |val f.1 + val f.2| ≤ 101 / 100 * R := b2.trans (by norm_num at κR ⊢; linarith only [κR, Rp])
  have b1' : |val D.1 + val D.2| ≤ 101 / 100 * x := b1.trans (by norm_num; linarith only [x0])
  have g := pMul_any (M := 2 ^ 3) b hD.self hf.self (by norm_num) (by norm_num) (b1'.trans (by linarith only [X1])) (b2'.trans (by linarith only [R1]))
  have a := P b1' b2'
  have c := T (T (P eD b2') (P ax hf.err)) hI'
  rw [show (val D.1 + val D.2 - x) * (val f.1 + val f.2) + x * (val f.1 + val f.2 - R) + (x * R - J) =
    (val D.1 + val D.2) * (val f.1 + val f.2) - J by ring] at c
  have xR : 0 < x * R := mul_pos x0 Rp
  have xR1 : 1 / 400 ≤ x * R := by have := mul_le_mul hX R0 (by norm_num) x0.le; linarith only [this]
  have J1 : x * R ≤ (1 + 1 / 2 ^ 52) * J := by linarith only [(abs_le.1 hI').2]
  have J0 : 0 < J := by by_contra! h; linarith only [J1, h, xR]
  refine Da.mono (Da.to g c) ?_
  generalize |(val D.1 + val D.2) * (val f.1 + val f.2)| = q at a ⊢
  have C : (2 : ℝ) ^ 3 / 2 ^ 870 ≤ 1 / 2 ^ 90 * (x * R) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left xR1 (by positivity))
  refine le_trans (b := 2 / 2 ^ 100 * (101 / 100 * x * (101 / 100 * R)) + 1 / 2 ^ 90 * (x * R) +
    (2 ^ 40 / 2 ^ 100 * x * (101 / 100 * R) + x * (κ / 2 ^ 53 * R) + 1 / 2 ^ 52 * J)) (by linarith only [C, a]) ?_
  have m1 := mul_le_mul_of_nonneg_left J1 (show 0 ≤ κ / 2 ^ 53 by positivity)
  have m2 := mul_le_mul_of_nonneg_right κ1 J0.le
  norm_num at J1 m1 m2 ⊢; linarith only [J1, m1, m2, J0]

/-- **The S row.** -/
theorem sLow_spec (b : Bool) {A B w : ℝ} {C M W G : Binary64} (hA : 32 ≤ A) (hB : 32 ≤ B) (w1 : -(3 / 20) < w) (w0 : w ≤ 0)
    (hc : 2 * w ^ 2 ≤ 1392 / 100 * uc A B) (hE : Da (1 / 2 ^ 66 * ue A B w + 1 / 2 ^ 100 * √(ue A B w) + 1 / 2 ^ 198) E (ue A B w))
    (fC : Fin64 C) (fM : Fin64 M) (fW : Fin64 W) (fG : Fin64 G) (eC : |val C - (32 * uc A B - 1)| ≤ 5005 / 1000 / 2 ^ 53)
    (eM : |val M - um A B| ≤ 3015 / 1000 / 2 ^ 53) (eW : |val W - 13 * w / 2| ≤ 605 / 100 / 2 ^ 53)
    (eG : |val G - √(uc A B / (2 * Real.pi))| ≤ 357 / 100 / 2 ^ 53 * √(uc A B / (2 * Real.pi)) + 1 / 2 ^ 200) :
    ∃ K : ℤ, ((sLow b E C M W G).2.toNat : ℤ) = K + 2048 ∧ -26 ≤ K ∧ K ≤ 1 ∧ betainc A B (ux A B w) ≤ 54 / 100 ∧ Real.exp (-ue A B w) / 50 ≤ betainc A B (ux A B w) ∧
      Da ((if 1 / 2 < betainc A B (ux A B w) then 44 / 10 else 694 / 100) / 2 ^ 53 * (betainc A B (ux A B w) / 2 ^ K)) (sLow b E C M W G).1
        (betainc A B (ux A B w) / 2 ^ K) := by
  have A0 : 0 < A := by linarith only [hA]
  have B0 : 0 < B := by linarith only [hB]
  have c0 := c_pos A0 B0
  have c1 : uc A B ≤ 1 / 16 := by simpa using c_mul (w := 0) hA hB (by norm_num) le_rfl
  obtain ⟨m0, m1⟩ := m_bd A0 B0
  have U0 : 0 ≤ ue A B w := by
    have := (abs_nonneg _).trans (ue_near A0 B0 (w := w) ⟨by linarith only [w1], w0⟩)
    linarith only [this]
  obtain ⟨U1, Uc⟩ := ue_16 A0 B0 w1.le w0 hc
  have near := uni_near hA hB w1.le w0
  unfold UA at near
  obtain ⟨g0, g1, lo⟩ := s_low c0 c1 rfl U0 (U1.trans (by norm_num)) Uc
  obtain ⟨mid1, mid2⟩ := s_mid (Real.sqrt_nonneg (ue A B w)) g1
  obtain ⟨fs, es, as⟩ := spF_ok b c0 c1 m0 m1 w1 w0 fC fM fW eC eM eW
  obtain ⟨he, ne⟩ := ee_ok b hE U0 U1
  have s4 : √(ue A B w) ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; exact U1.trans (by norm_num)
  have hE' : Da (1 / 2 ^ 62) E (ue A B w) := hE.mono (by norm_num; linarith only [s4, U1])
  obtain ⟨K, k1, k2, k3, hD, X4, X8⟩ := d_ok b U0 U1 hE'
  have Q1 : erfcx √(ue A B w) / 2 ≤ 1 / 2 := by
    have := Gelu.erfcx_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (Real.sqrt_nonneg (ue A B w))) (Real.sqrt_nonneg _)
    have e0 : erfcx 0 = 1 := erfcx_zero
    linarith only [this, e0]
  have ex : erfc √(ue A B w) = Real.exp (-ue A B w) * erfcx √(ue A B w) := by
    unfold erfcx; rw [Real.sq_sqrt U0, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [ex] at near
  dsimp only at near
  generalize sT sA (uc A B) w (um A B) = S at *
  obtain ⟨fy, ay, ey⟩ := y_ok fs fG es as g0 g1 eG
  have q := T es as
  have aS : |S| ≤ 3661 / 10000 := by
    have := T ((abs_sub_comm _ _).trans_le es) as
    rw [sub_add_cancel] at this
    refine this.trans (by norm_num)
  clear hE hE' eC eM eW eG q es as
  have E0 : 0 < Real.exp (-ue A B w) := Real.exp_pos _
  have E1 : Real.exp (-ue A B w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [U0])
  have res : (sLow b E C M W G).2 = (xp2 b (pMul b (pNeg E) iln2P)).2.2 ∧ (sLow b E C M W G).1 = pMul b ((xp2 b (pMul b (pNeg E) iln2P)).1,
      (xp2 b (pMul b (pNeg E) iln2P)).2.1)
      ((t2s (exG b (pSqrtN b (if d64 0x26f0000000000000 < E.1 then E else (d64 0x26f0000000000000, d64 0)))).1 (spF b C M W * G)).1,
        (t2s (exG b (pSqrtN b (if d64 0x26f0000000000000 < E.1 then E else (d64 0x26f0000000000000, d64 0)))).1 (spF b C M W * G)).2 +
          (exG b (pSqrtN b (if d64 0x26f0000000000000 < E.1 then E else (d64 0x26f0000000000000, d64 0)))).2) := ⟨rfl, rfl⟩
  rw [res.1, res.2]
  clear res
  refine ⟨K, k1, k2, k3, ?_⟩
  clear k1 k2 k3
  generalize ((xp2 b (pMul b (pNeg E) iln2P)).1, (xp2 b (pMul b (pNeg E) iln2P)).2.1) = D at *
  generalize exG b (pSqrtN b (if d64 0x26f0000000000000 < E.1 then E else (d64 0x26f0000000000000, d64 0))) = e at *
  generalize spF b C M W * G = y at *
  generalize betainc A B (ux A B w) = I at *
  generalize Real.exp (-ue A B w) = X at *
  generalize √(uc A B / (2 * Real.pi)) = g at *
  rw [show X * erfcx √(ue A B w) / 2 + X * g * S = X * (erfcx √(ue A B w) / 2 + g * S) by ring] at near
  generalize erfcx √(ue A B w) / 2 = Q at *
  obtain ⟨S1, S2⟩ := abs_le.1 aS
  have gS1 := mul_le_mul_of_nonneg_left S1 g0.le
  have gS2 := mul_le_mul_of_nonneg_left S2 g0.le
  have R0 : 1 / 50 + 1 / 200 ≤ Q + g * S := by linarith only [lo, gS1, g0]
  have R1 : Q + g * S ≤ 537 / 1000 := by linarith only [Q1, gS2, g1]
  -- the sum
  have ne' : |val e.2| ≤ |val e.1| / 2 ^ 53 := ne
  have aQ : |Q| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [lo, g0], Q1⟩
  have h1 : |val e.1| ≤ 6 / 10 := by
    have := T (T he.err aQ) ((abs_neg _).trans_le he.sh)
    rw [show val e.1 + val e.2 - Q + Q + -val e.2 = val e.1 by ring] at this
    norm_num at this; linarith only [this]
  have l1 : 1 / 50 ≤ |val e.1 + val y| := by
    have t := T (T he.err ey) ((abs_neg _).trans_le ne')
    rw [show val e.1 + val e.2 - Q + (val y - g * S) + -val e.2 = val e.1 + val y - (Q + g * S) by ring] at t
    have t' := (abs_le.1 t).1
    refine le_trans ?_ (le_abs_self _)
    norm_num at t'; linarith only [t', R0, h1, g1]
  have f := f_ok (Y := g * S) he ne fy aQ (by norm_num) ay l1
  have hk : ∀ κ : ℝ, 1 / 7 + 1 / 500 + 623 / 100 * g ≤ κ * (Q + g * S) → Da (κ / 2 ^ 53 * (Q + g * S)) ((t2s e.1 y).1, (t2s e.1 y).2 + e.2) (Q + g * S) := fun κ h => by
    refine f.mono ?_
    have h' := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    rw [show κ / 2 ^ 53 * (Q + g * S) = κ * (Q + g * S) / 2 ^ 53 by ring]
    refine le_trans ?_ h'
    norm_num at ey ⊢; linarith only [ey]
  have I1 := (abs_le.1 near).1
  have I2 := (abs_le.1 near).2
  have XR : X * (Q + g * S) ≤ Q + g * S := mul_le_of_le_one_left (by linarith only [R0]) E1
  have I54 : I ≤ 54 / 100 := by norm_num at I1; linarith only [I1, XR, R1]
  have XR0 : 0 < X * (Q + g * S) := mul_pos E0 (by linarith only [R0])
  have I0 : 0 < I := by by_contra! h; linarith only [I2, XR0, h]
  have k0 : (0 : ℝ) < 2 ^ K := by positivity
  have J0 : 0 < I / 2 ^ K := by positivity
  have I50 : X / 50 ≤ I := by
    have := mul_le_mul_of_nonneg_left R0 E0.le
    norm_num at I2 this ⊢; linarith only [I2, this, E0]
  refine ⟨I54, I50, ?_⟩
  split_ifs with h
  · have hQ : 386 / 1000 < Q := by norm_num at I1; linarith only [I1, XR, h, gS2, g1]
    have hs : √(ue A B w) ≤ 1 / 4 := by by_contra! hh; linarith only [mid2 hh.le, hQ]
    refine (last hD X4 X8 (by linarith only [R0]) (by linarith only [R1]) (by norm_num) (by norm_num) (hk (23 / 10) (by linarith only [mid1 hs, gS1, g0])) near).mono ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) J0.le
  · refine (last hD X4 X8 (by linarith only [R0]) (by linarith only [R1]) (by norm_num) (by norm_num) (hk (492 / 100) (by linarith only [lo, gS1, g0])) near).mono ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) J0.le

end Mathri.Special.BetaincReg.F64
