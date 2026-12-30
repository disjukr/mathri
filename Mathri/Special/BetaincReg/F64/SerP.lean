/-
The last eight steps of the series of the binary64 `betainc_reg`, in pairs: one step (`spS`), its error (`spS_step`, `spU_spec`), and all of them.
-/
module

public import Mathri.Special.BetaincReg.F64.SerD
public import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `A + B`, `A` a pair. -/
def spAB (a : Pair) (B : Binary64) : Pair := ((t2s a.1 B).1, (t2s a.1 B).2 + a.2)

/-- `(A + B + k)·y`. -/
def spU (b : Bool) (ab y : Pair) (K : Binary64) : Pair := pMul b ((t2s ab.1 K).1, (t2s ab.1 K).2 + ab.2) y

/-- One step on `(p, q)`: `K` the double `k`, `K1` the double `k + 1`. -/
def spS (b : Bool) (B : Binary64) (ab y : Pair) (K K1 : Binary64) (s : Pair × Pair) : Pair × Pair :=
  let q := pMul b s.2 (t2s B K1)
  (pAd2 (pMul b (spU b ab y K) s.1) q, q)

/-- The steps from `k = 7` down. -/
def spL (b : Bool) (B : Binary64) (ab y : Pair) (s : Pair × Pair) : ℕ → Pair × Pair
  | 0 => s
  | i + 1 => spS b B ab y (dK (7 - i)) (dK (8 - i)) (spL b B ab y s i)

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The step, for any pairs near `U`, `q·S'`, `q` and `T`. -/
theorem spS_step (b : Bool) {u p q t : Pair} {U Q T S' ε κ : ℝ} (hu : Dw (2 ^ 12) u U) (hp : Da (ε * (Q * S')) p (Q * S')) (hq : Dw κ q Q) (ht : Dw 0 t T)
    (Q1 : 1 ≤ Q) (Q2 : Q ≤ 2 ^ 40) (T1 : 1 ≤ T) (T2 : T ≤ 16) (U1 : 1 / 2 ^ 888 ≤ U) (U2 : U ≤ 100) (S1 : 1 ≤ S') (S2 : S' ≤ 13) (ε1 : ε ≤ 1 / 2 ^ 10)
    (κ1 : κ ≤ 2 ^ 10) :
    Da (ε * (U * (Q * S')) + 1 / 2 ^ 76 * (Q * T)) (pAd2 (pMul b u p) (pMul b q t)) (U * (Q * S') + Q * T) ∧ Dw (κ + 2) (pMul b q t) (Q * T) := by
  have b1 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 := by norm_num
  have b2 : (2 : ℝ) ^ 60 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b3 : (2 : ℝ) ^ 60 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have rg : ∀ {x : ℝ}, 1 / 2 ≤ x → x ≤ 2 ^ 60 → Rg x := fun {x} h1 h2 => by
    have : 0 < x := by linarith only [h1]
    exact ⟨by rw [abs_of_pos this]; exact b1.trans h1, by rw [abs_of_pos this]; exact h2.trans b2⟩
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) U1
  have X1 : 1 ≤ Q * S' := one_le_mul_of_one_le_of_one_le Q1 S1
  have X2 : Q * S' ≤ 2 ^ 40 * 13 := mul_le_mul Q2 S2 (by linarith only [S1]) (by norm_num)
  have QT1 : 1 ≤ Q * T := one_le_mul_of_one_le_of_one_le Q1 T1
  have QT2 : Q * T ≤ 2 ^ 40 * 16 := mul_le_mul Q2 T2 (by linarith only [T1]) (by norm_num)
  obtain ⟨m, -⟩ := Dw.mul b hq ht (κ1.trans (by norm_num)) (by norm_num) (rg (by linarith only [Q1]) (by linarith only [Q2]))
    (rg (by linarith only [T1]) (by linarith only [T2]))
    (rg (by linarith only [QT1]) (by linarith only [QT2]))
  rw [add_zero] at m
  refine ⟨?_, m⟩
  have sp := hp.self
  have ep := hp.err
  generalize val p.1 + val p.2 = V at sp ep
  have εX := mul_le_mul_of_nonneg_right ε1 (by linarith only [X1] : 0 ≤ Q * S')
  have ep' := abs_le.1 ep
  have V1 : 1 / 2 ≤ V := by linarith only [ep'.1, εX, X1]
  have V2 : V ≤ 2 ^ 45 := by linarith only [ep'.2, εX, X2]
  have V0 : 0 < V := by linarith only [V1]
  have UV0 : 0 < U * V := mul_pos U0 V0
  have UV2 : U * V ≤ 100 * 2 ^ 45 := mul_le_mul U2 V2 V0.le (by norm_num)
  have rU : Rg U := ⟨by rw [abs_of_pos U0]; exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans U1,
    by rw [abs_of_pos U0]; exact U2.trans ((by norm_num : (100 : ℝ) ≤ 2 ^ 60).trans b2)⟩
  have rUV : Rg (U * V) := ⟨by
      rw [abs_of_pos UV0]
      refine le_trans ?_ (mul_le_mul U1 V1 (by norm_num) U0.le)
      norm_num, by rw [abs_of_pos UV0]; linarith only [UV2, b2]⟩
  obtain ⟨n, -⟩ := Dw.mul b hu sp (by norm_num) (by norm_num) rU (rg V1 (by linarith only [V2])) rUV
  have n' : Da ((2 ^ 12 + 0 + 2) / 2 ^ 100 * (U * V)) (pMul b u p) (U * V) := by have := n; unfold Dw at this; rwa [abs_of_pos UV0] at this
  have m' : Da ((κ + 2) / 2 ^ 100 * (Q * T)) (pMul b q t) (Q * T) := by have := m; unfold Dw at this; rwa [abs_of_pos (by linarith only [QT1])] at this
  have κ2 : (κ + 2) / 2 ^ 100 * (Q * T) ≤ 1 / 2 ^ 88 * (Q * T) := mul_le_mul_of_nonneg_right (by norm_num at κ1 ⊢; linarith only [κ1]) (by linarith only [QT1])
  have a := (Da.add (n'.mono (F := 1 / 2 ^ 87 * (U * V)) (by norm_num; linarith only [UV0])) (m'.mono κ2) (by rw [abs_of_pos UV0]; linarith only [UV2, b3, UV0])
    (by rw [abs_of_pos (by linarith only [QT1])]; linarith only [QT1, QT2, b3])).1
  rw [abs_of_pos UV0, abs_of_pos (by linarith only [QT1] : 0 < Q * T)] at a
  have near : |U * V + Q * T - (U * (Q * S') + Q * T)| ≤ ε * (U * (Q * S')) := by
    rw [show U * V + Q * T - (U * (Q * S') + Q * T) = U * (V - Q * S') by ring, abs_mul, abs_of_pos U0]
    have := mul_le_mul_of_nonneg_left ep U0.le
    linarith only [this]
  refine (a.to near).mono ?_
  -- `U·V` against `Q·T`
  have g : U * V ≤ 1400 * (Q * T) := by
    have h1 : V ≤ 14 * Q := by
      have := mul_le_mul_of_nonneg_left S2 (by linarith only [Q1] : 0 ≤ Q)
      linarith only [ep'.2, εX, this, Q1]
    have h2 := mul_le_mul U2 h1 V0.le (by norm_num)
    have h3 := le_mul_of_one_le_right (by linarith only [Q1] : 0 ≤ Q) T1
    linarith only [h2, h3]
  linarith only [g, QT1, UV0]

variable {A B' y : ℝ}

/-- `A + B + k`, before the product. -/
theorem spW_spec {a : Pair} {B K : Binary64} {k : ℝ} (ha : Dw 0 a A) (na : Nm a) (hA : 8 ≤ A) (hA' : A ≤ 2 ^ 835) (fB : Fin64 B) (B1 : 1 ≤ val B) (B8 : val B ≤ 8)
    (fK : Fin64 K) (vK : val K = k) (k0 : 0 ≤ k) (k1 : k ≤ 60) :
    Dw 1 ((t2s (spAB a B).1 K).1, (t2s (spAB a B).1 K).2 + (spAB a B).2) (A + val B + k) := by
  have big : (2 : ℝ) ^ 836 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big' : (2 : ℝ) ^ 836 = 2 * 2 ^ 835 := by rw [pow_succ]; ring
  have big2 : (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have o : (2 : ℝ) ^ 20 ≤ 2 ^ 835 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by norm_num
  obtain ⟨X, hX⟩ : ∃ X, X = A + val B + k := ⟨_, rfl⟩
  have X9 : 9 ≤ X := by linarith only [hX, hA, B1, k0]
  have ea : val a.1 + val a.2 = A := by
    have := ha.err; rw [zero_div, zero_mul] at this
    linarith only [abs_nonpos_iff.1 this]
  have n1 : |val a.2| ≤ |val a.1| / 2 ^ 53 := na
  have h1 := Dw.head ha (by norm_num)
  rw [abs_of_pos (by linarith only [hA] : 0 < A)] at h1
  have a1 : |val a.1| ≤ (1 + 1 / 2 ^ 49) * X := by linarith only [h1.1, hX, B1, k0, hA]
  have l0 : |val a.2| ≤ 101 / 100 / 2 ^ 53 * X := by linarith only [n1, a1, X9]
  obtain ⟨⟨f1, f2, -, e1⟩, n2⟩ := Dw.two (a := a.1) (b := B) ha.fh fB (by linarith only [h1.1, hA', big, big', o]) (by
    rw [abs_of_pos (by linarith only [B1])]; linarith only [B8, big, big', o])
  rw [zero_div, zero_mul] at e1
  have e1 := abs_nonpos_iff.1 e1
  have n2 : |val (t2s a.1 B).2| ≤ |val (t2s a.1 B).1| / 2 ^ 53 := n2
  have g1 := abs_le.1 h1.2.2
  have g2 := abs_le.1 n2
  have c1 : |val (t2s a.1 B).1| ≤ (1 + 1 / 2 ^ 40) * X := by
    have := abs_sub_abs_le_abs_sub (val (t2s a.1 B).1) (-val (t2s a.1 B).2)
    rw [show val (t2s a.1 B).1 - -val (t2s a.1 B).2 = val a.1 + val B by linarith only [e1], abs_neg] at this
    have w : |val a.1 + val B| ≤ (1 + 1 / 2 ^ 45) * X := abs_le.2 ⟨by linarith only [g1.1, X9, hX, B1, k0, hA], by linarith only [g1.2, X9, hX, B1, k0, hA]⟩
    linarith only [this, w, n2, X9, abs_nonneg (val (t2s a.1 B).1)]
  have l1 : |val (t2s a.1 B).2| ≤ 101 / 100 / 2 ^ 53 * X := by linarith only [n2, c1, X9]
  obtain ⟨f3, -, e2⟩ := op_add f2 ha.fl ((T l1 l0).trans (by linarith only [hX, hA', B8, k1, X9, big, big', big2, o]))
  have s2 := T l1 l0
  have e2' : |val ((t2s a.1 B).2 + a.2) - (val (t2s a.1 B).2 + val a.2)| ≤ 1 / 2 ^ 102 * X := by linarith only [e2, s2, tn, X9]
  have l2 : |val ((t2s a.1 B).2 + a.2)| ≤ 21 / 10 / 2 ^ 53 * X := by
    have := T e2' s2
    rw [sub_add_cancel] at this
    linarith only [this, X9]
  obtain ⟨⟨f4, f5, -, e3⟩, n3⟩ := Dw.two (a := (t2s a.1 B).1) (b := K) f1 fK (by linarith only [c1, hX, hA', B8, k1, big, big', o])
    (by rw [vK, abs_of_nonneg k0]; linarith only [k1, big, big', o])
  rw [zero_div, zero_mul] at e3
  have e3 := abs_nonpos_iff.1 e3
  rw [vK] at e3
  have n3 : |val (t2s (t2s a.1 B).1 K).2| ≤ |val (t2s (t2s a.1 B).1 K).1| / 2 ^ 53 := n3
  have c2 : |val (t2s (t2s a.1 B).1 K).1| ≤ 2 * X ∧ X ≤ 101 / 100 * |val (t2s (t2s a.1 B).1 K).1| := by
    have := abs_sub_abs_le_abs_sub (val (t2s (t2s a.1 B).1 K).1) (-val (t2s (t2s a.1 B).1 K).2)
    rw [show val (t2s (t2s a.1 B).1 K).1 - -val (t2s (t2s a.1 B).1 K).2 = val (t2s a.1 B).1 + k by linarith only [e3], abs_neg] at this
    have w : |val (t2s a.1 B).1 + k| ≤ (1 + 1 / 2 ^ 38) * X := by
      have l1' := abs_le.1 l1
      exact abs_le.2 ⟨by linarith only [e1, l1'.1, l1'.2, g1.1, X9, hX, B1, k0, hA], by linarith only [e1, l1'.1, l1'.2, g1.2, X9, hX, B1, k0, hA]⟩
    refine ⟨by linarith only [this, w, n3, X9, abs_nonneg (val (t2s (t2s a.1 B).1 K).1)], ?_⟩
    have l1' := abs_le.1 l1
    have n3' := abs_le.1 n3
    have := le_abs_self (val (t2s (t2s a.1 B).1 K).1)
    linarith only [this, e3, n3'.1, n3'.2, e1, l1'.1, l1'.2, g1.1, X9, hX, B1, k0, hA, abs_nonneg (val (t2s (t2s a.1 B).1 K).1)]
  have l3 : |val (t2s (t2s a.1 B).1 K).2| ≤ 2 / 2 ^ 53 * X := by linarith only [n3, c2.1]
  have s3 := T l3 l2
  obtain ⟨f6, -, e4⟩ := op_add f5 f3 (s3.trans (by linarith only [hX, hA', B8, k1, X9, big, big', big2, o]))
  have e4' : |val ((t2s (t2s a.1 B).1 K).2 + ((t2s a.1 B).2 + a.2)) - (val (t2s (t2s a.1 B).1 K).2 + val ((t2s a.1 B).2 + a.2))| ≤ 2 / 2 ^ 102 * X := by
    linarith only [e4, s3, tn, X9]
  have err : |val (t2s (t2s a.1 B).1 K).1 + val ((t2s (t2s a.1 B).1 K).2 + ((t2s a.1 B).2 + a.2)) - X| ≤ 3 / 2 ^ 102 * X := by
    have := T e4' e2'
    rw [show val ((t2s (t2s a.1 B).1 K).2 + ((t2s a.1 B).2 + a.2)) - (val (t2s (t2s a.1 B).1 K).2 + val ((t2s a.1 B).2 + a.2)) +
      (val ((t2s a.1 B).2 + a.2) - (val (t2s a.1 B).2 + val a.2)) = val (t2s (t2s a.1 B).1 K).1 + val ((t2s (t2s a.1 B).1 K).2 + ((t2s a.1 B).2 + a.2)) - X by
        linarith only [hX, e1, e3, ea]] at this
    linarith only [this]
  have l4 : |val ((t2s (t2s a.1 B).1 K).2 + ((t2s a.1 B).2 + a.2))| ≤ 42 / 10 / 2 ^ 53 * X := by
    have := T e4' s3
    rw [sub_add_cancel] at this
    linarith only [this, X9]
  refine ⟨f4, f6, ?_, ?_⟩
  · change |val ((t2s (t2s a.1 B).1 K).2 + ((t2s a.1 B).2 + a.2))| ≤ |val (t2s (t2s a.1 B).1 K).1| / 2 ^ 50
    linarith only [l4, c2.2, X9]
  · change |val (t2s (t2s a.1 B).1 K).1 + val ((t2s (t2s a.1 B).1 K).2 + ((t2s a.1 B).2 + a.2)) - _| ≤ _
    rw [← hX, abs_of_pos (by linarith only [X9] : 0 < X)]
    linarith only [err, X9]

private theorem spT_spec {B K : Binary64} {k : ℝ} (fB : Fin64 B) (h1 : 1 ≤ val B) (h8 : val B ≤ 8) (fK : Fin64 K) (vK : val K = k) (k0 : 0 ≤ k) (k1 : k ≤ 60) :
    Dw 0 (t2s B K) (val B + k) := by
  have o : (2 : ℝ) ^ 20 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h := (Dw.two (a := B) (b := K) fB fK (by rw [abs_of_pos (by linarith only [h1] : 0 < val B)]; linarith only [h8, o])
    (by rw [vK, abs_of_nonneg k0]; linarith only [k1, o])).1
  rwa [vK] at h

private theorem spU_spec (b : Bool) {a yp : Pair} {B K : Binary64} {X : ℝ} (sw : Dw 1 ((t2s (spAB a B).1 K).1, (t2s (spAB a B).1 K).2 + (spAB a B).2) X)
    (hyp : Dw (2 ^ 10) yp y) (X9 : 9 ≤ X) (X1 : X ≤ 2 * 2 ^ 835) (hy : 1 / 2 ^ 888 ≤ y) (y1 : y ≤ 1) (U2 : X * y ≤ 100) :
    Dw (2 ^ 12) (spU b (spAB a B) yp K) (X * y) := by
  have h0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have U1 : y ≤ X * y := le_mul_of_one_le_left h0.le (by linarith only [X9])
  have U0 : 0 < X * y := by linarith only [U1, h0]
  have b1 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 888 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b2 : (1 : ℝ) / 2 ^ 888 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have b3 : (2 : ℝ) ^ 835 * 2 ^ 10 ≤ 2 ^ 890 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b4 : (1 : ℝ) ≤ 2 ^ 835 := one_le_pow₀ (by norm_num)
  obtain ⟨u, -⟩ := Dw.mul b sw hyp (by norm_num) (by norm_num) ⟨by rw [abs_of_pos (by linarith only [X9] : 0 < X)]; linarith only [X9, b1, b2],
      by rw [abs_of_pos (by linarith only [X9] : 0 < X)]; linarith only [X1, b3, b4]⟩
    ⟨by rw [abs_of_pos h0]; exact b1.trans hy, by rw [abs_of_pos h0]; linarith only [y1, b3, b4]⟩
    ⟨by rw [abs_of_pos U0]; exact b1.trans (hy.trans U1), by rw [abs_of_pos U0]; linarith only [U2, b3, b4]⟩
  exact u.mono (by norm_num)

private theorem fin_le {r T U S S' Q E c C : ℝ} (hr : r * T = U) (st : S = 1 + r * S') (S1 : 0 < S) (QT : 0 ≤ Q * T) (S0 : 0 ≤ S') (r0 : 0 ≤ r) (h : c ≤ C) :
    (E + c) / 2 ^ 53 * (U * (Q * S')) + 1 / 2 ^ 76 * (Q * T) ≤ ((1 - 1 / S) * (E + C) + 1 / 2 ^ 20) / 2 ^ 53 * (Q * T * S) := by
  have w : (1 - 1 / S) * S = r * S' := by rw [sub_mul, one_mul, one_div, inv_mul_cancel₀ S1.ne', st]; ring
  have X0 : 0 ≤ Q * T * (r * S') := mul_nonneg QT (mul_nonneg r0 S0)
  rw [show ((1 - 1 / S) * (E + C) + 1 / 2 ^ 20) / 2 ^ 53 * (Q * T * S) = (E + C) / 2 ^ 53 * (Q * T) * ((1 - 1 / S) * S) + 1 / 2 ^ 73 * (Q * T) * S by ring, w, ← hr, st]
  have m := mul_le_mul_of_nonneg_right h X0
  linarith only [m, X0, QT]

/-- **The steps in pairs**, from `(z, 0)/(1, 0)`. -/
theorem spL_spec (b : Bool) {a yp : Pair} {B : Binary64} {s : Pair × Pair} (ha : Dw 0 a A) (na : Nm a) (hA : 8 ≤ A) (hA' : A ≤ 2 ^ 835) (fB : Fin64 B)
    (h1 : 1 ≤ val B) (h8 : val B ≤ 8) (h0 : 0 < y) (y1 : y ≤ 13 / 25) (h : A * y ≤ val B * (1 + 1 / 2 ^ 40) - val B * y + y / 2) (hy : 1 / 2 ^ 888 ≤ y)
    (hyp : Dw (2 ^ 10) yp y) (hp : Da ((srE A (val B) y 52 + 101 / 100) / 2 ^ 53 * srS A (val B) y 8) s.1 (srS A (val B) y 8)) (hq : Dw 0 s.2 1) : ∀ i : ℕ, i
      ≤ 8 → ∃ Q : ℝ,
    1 ≤ Q ∧ Q ≤ 2 ^ (4 * i) ∧ Dw (2 * i) (spL b B (spAB a B) yp s i).2 Q ∧
      Da ((srE A (val B) y (52 + i) + if i = 0 then 101 / 100 else 0) / 2 ^ 53 * (Q * srS A (val B) y (8 - i))) (spL b B (spAB a B) yp s i).1
        (Q * srS A (val B) y (8 - i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨1, le_rfl, by norm_num, by rw [spL, Nat.cast_zero, mul_zero]; exact hq, ?_⟩
    rw [spL, ite_eq_left rfl, one_mul]; exact hp
  | succ i ih =>
    intro hi
    have A0 : 0 < A := by linarith only [hA]
    have B0 : 0 < val B := by linarith only [h1]
    have y1' : y < 1 := by linarith only [y1]
    have S13 := srS_le13 hA h1 h8 h0 y1 h
    obtain ⟨Q, q1, q2, q3, q4⟩ := ih (by omega)
    obtain ⟨fK, vK⟩ := dK_ok (k := 7 - i) (by omega)
    obtain ⟨fL, vL⟩ := dK_ok (k := 8 - i) (by omega)
    have i1 : 8 - (i + 1) = 7 - i := by omega
    have i2 : 8 - i = 7 - i + 1 := by omega
    have i3 : 59 - (52 + i) = 7 - i := by omega
    rw [i2] at fL vL q4
    rw [i1, spL]
    obtain ⟨e0, e1⟩ := srE_le A0 B0 h0 y1' S13 (52 + i)
    have st := srS_step A0 B0 h0 y1' (7 - i)
    have o := srS_one A0 B0 h0 y1' (7 - i)
    have o' := srS_one A0 B0 h0 y1' (7 - i + 1)
    have s13 := S13 (7 - i + 1)
    have K0 : (0 : ℝ) ≤ (7 - i : ℕ) := Nat.cast_nonneg _
    have K1 : ((7 - i : ℕ) : ℝ) ≤ 7 := by exact_mod_cast Nat.sub_le 7 i
    push_cast at vL
    have hr : srr A (val B) y (7 - i) * (val B + (((7 - i : ℕ) : ℝ) + 1)) = (A + val B + (7 - i : ℕ)) * y := by
      unfold srr; field_simp [(by linarith only [h1, K0] : val B + 1 + ((7 - i : ℕ) : ℝ) ≠ 0)]; ring
    have ee : srE A (val B) y (52 + (i + 1)) = (1 - 1 / srS A (val B) y (7 - i)) * (srE A (val B) y (52 + i) + srC (52 + i)) + 1 / 2 ^ 20 := by
      rw [show 52 + (i + 1) = 52 + i + 1 by ring, srE, i3, srA, ite_eq_right (by omega : ¬52 + i < 52)]
    have ec : (if i = 0 then (101 / 100 : ℝ) else 0) + 1 / 2 ^ 21 ≤ srC (52 + i) := by
      unfold srC; rw [ite_eq_right (by omega : ¬52 + i < 52)]; split_ifs <;> first | omega | norm_num
    have w0 : 1 / srS A (val B) y (7 - i) ≤ 1 := (div_le_one (by linarith only [o])).2 o
    have sw := spW_spec ha na hA hA' fB h1 h8 fK vK K0 (by linarith only [K1])
    have t2 := spT_spec fB h1 h8 fL vL (by linarith only [K0]) (by linarith only [K1])
    rw [i2]
    generalize ((7 - i : ℕ) : ℝ) = k at *
    have X9 : 9 ≤ A + val B + k := by linarith only [hA, h1, K0]
    have U1 : y ≤ (A + val B + k) * y := le_mul_of_one_le_left h0.le (by linarith only [X9])
    have U0 : 0 < (A + val B + k) * y := by linarith only [U1, h0]
    have U2 : (A + val B + k) * y ≤ 100 := by
      have := mul_le_mul K1 y1 h0.le (by norm_num)
      linarith only [this, h, y1, h8]
    have u' := spU_spec b sw hyp X9 (by linarith only [hA', h8, K1, (by norm_num : (15 : ℝ) ≤ 2 ^ 835)]) hy (by linarith only [y1]) U2
    have c0 : (0 : ℝ) ≤ if i = 0 then 101 / 100 else 0 := by split_ifs <;> norm_num
    have c1 : (if i = 0 then 101 / 100 else 0 : ℝ) ≤ 2 := by split_ifs <;> norm_num
    generalize (if i = 0 then 101 / 100 else 0 : ℝ) = c at *
    have i8 : (i : ℝ) ≤ 8 := by exact_mod_cast (by omega : i ≤ 8)
    obtain ⟨z1, z2⟩ := spS_step b u' q4 q3 t2 q1 (q2.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (by linarith only [h1, K0]) (by linarith only [h8, K1])
      (hy.trans U1) U2 o' s13 (by
        rw [div_le_iff₀ (by positivity)]; norm_num at e1 ⊢; linarith only [e1, c1]) (by linarith only [i8, (by norm_num : (18 : ℝ) ≤ 2 ^ 10)])
    have T0 : 1 ≤ val B + (k + 1) := by linarith only [h1, K0]
    have QT := one_le_mul_of_one_le_of_one_le q1 T0
    refine ⟨Q * (val B + (k + 1)), QT, ?_, ?_, ?_⟩
    · have := mul_le_mul q2 (by linarith only [h8, K1] : val B + (k + 1) ≤ 2 ^ 4) (by linarith only [T0]) (by positivity)
      rwa [← pow_add, show 4 * i + 4 = 4 * (i + 1) by ring] at this
    · push_cast; rw [mul_add, mul_one]; exact z2
    · rw [ite_eq_right (by omega : ¬i + 1 = 0), add_zero, ee]
      have eq1 : (A + val B + k) * y * (Q * srS A (val B) y (7 - i + 1)) + Q * (val B + (k + 1)) =
          Q * (val B + (k + 1)) * (1 + srr A (val B) y (7 - i) * srS A (val B) y (7 - i + 1)) := by rw [← hr]; ring
      rw [eq1, ← st] at z1
      exact z1.mono (fin_le hr st (by linarith only [o]) (by linarith only [QT]) (by linarith only [o']) (srr_pos A0 B0 h0 _).le (by
        linarith only [ec, (by norm_num : (0 : ℝ) < 1 / 2 ^ 21)]))

end Mathri.Special.BetaincReg.F64
