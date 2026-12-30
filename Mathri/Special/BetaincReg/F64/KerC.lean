/-
Sums with a pair that is `s·2^K`, scaled in two steps, where the scaled pair may be subnormal (`scP`, `add_sc`).
-/
module

public import Mathri.Special.BetaincReg.F64.SmallE
public import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.F64.Bits
import Mathri.Special.F64.RootScale
import Mathri.Erfc.F64.Fin
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The sum of `Da.add`, from the sizes of the four doubles. -/
private theorem addG {p q : Pair} {A C E F X Y : ℝ} (p1 : Fin64 p.1) (p2 : Fin64 p.2) (q1 : Fin64 q.1) (q2 : Fin64 q.2) (A0 : 0 ≤ A) (C0 : 0 ≤ C)
    (hX : A ≤ 2 ^ 899) (hY : C ≤ 2 ^ 899)
    (x1 : |val p.1| ≤ (1 + 1 / 2 ^ 49) * A) (y1 : |val q.1| ≤ (1 + 1 / 2 ^ 49) * C) (x2 : |val p.2| ≤ |val p.1| / 2 ^ 50) (y2 : |val q.2| ≤ (1 + 1 / 2 ^ 49) * C / 2 ^ 50)
    (pe : |val p.1 + val p.2 - X| ≤ E) (qe : |val q.1 + val q.2 - Y| ≤ F) : Da (E + F + 1 / 2 ^ 100 * (A + C)) (pAd2 p q) (X + Y) := by
  have B1 : (2 : ℝ) ^ 899 * 2 = 2 ^ 900 := by norm_num
  have B2 : (2 : ℝ) ^ 900 * 32 ≤ 2 ^ 995 := by norm_num
  have B3 : (2 : ℝ) ^ 900 * 32 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f1, f2, v, s⟩ := t2s_spec p1 q1 (by linarith only [x1, hX, A0, B1]) (by linarith only [y1, hY, C0, B1])
  have r := sum_rel (onGrid_val p1) (onGrid_val q1)
  rw [← v] at r
  rw [show val (t2s p.1 q.1).1 - (val p.1 + val q.1) = -val (t2s p.1 q.1).2 by linarith only [s], abs_neg] at r
  have s1 : |val (t2s p.1 q.1).1| ≤ (1 + 1 / 2 ^ 48) * (A + C) := by
    have h1 := T (T x1 y1) ((abs_neg _).trans_le r)
    rw [show val p.1 + val q.1 + -val (t2s p.1 q.1).2 = val (t2s p.1 q.1).1 by linarith only [s]] at h1
    linarith only [h1, abs_nonneg (val (t2s p.1 q.1).1), A0, C0]
  have m1 := T x2 y2
  obtain ⟨f3, -, -, r3⟩ := add_rel p2 q2 (by linarith only [m1, x1, y1, hX, hY, B1, B3, A0, C0])
  have m2 : |val (p.2 + q.2)| ≤ (1 + 1 / 2 ^ 48) / 2 ^ 50 * (A + C) := by
    have h1 := T r3 (le_refl |val p.2 + val q.2|)
    rw [sub_add_cancel] at h1
    linarith only [h1, m1, x1, y1, A0, C0]
  have m3 := T r m2
  obtain ⟨f4, -, -, r4⟩ := add_rel f2 f3 (by linarith only [m3, s1, hX, hY, B1, B3, A0, C0])
  have m4 : |val ((t2s p.1 q.1).2 + (p.2 + q.2))| ≤ 5 / 4 / 2 ^ 50 * (A + C) := by
    have h1 := T r4 (le_refl |val (t2s p.1 q.1).2 + val (p.2 + q.2)|)
    rw [sub_add_cancel] at h1
    linarith only [h1, m3, s1, A0, C0]
  have s3 : |val (t2s p.1 q.1).1| ≤ 2 ^ 995 := by linarith only [s1, hX, hY, B1, B2, A0, C0]
  obtain ⟨g1, g2, g3, g4⟩ := f2_any f1 f4 s3 (by linarith only [m4, hX, hY, B1, B2, A0, C0])
  refine ⟨g1, g2, ?_, ?_⟩
  · change |val (pF2 _ _).2| ≤ |val (pF2 _ _).1| / _
    linarith only [g3, abs_nonneg (val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).1)]
  · change |val (pF2 _ _).1 + val (pF2 _ _).2 - (X + Y)| ≤ _
    have h1 := T (T (T g4 r4) r3) (T pe qe)
    rw [show val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).1 + val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).2 -
      (val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2))) + (val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) +
      (val (p.2 + q.2) - (val p.2 + val q.2)) + (val p.1 + val p.2 - X + (val q.1 + val q.2 - Y)) =
      val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).1 + val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).2 - (X + Y) by
        linarith only [s]] at h1
    refine h1.trans ?_
    linarith only [m4, m3, m1, s1, x1, y1, A0, C0]
/-- A double times `2^(k - 2048)`. -/
def scD (k : BitVec 64) (v : Binary64) : Binary64 := v * smP2 ((k >>> 1) + 1024#64) * smP2 (k - (k >>> 1) + 1024#64)

/-- A pair times `2^(k - 2048)`. -/
def scP (k : BitVec 64) (p : Pair) : Pair := (scD k p.1, scD k p.2)

/-- A product with a power of two is exact down to `2^-1074`. -/
private theorem mulP {v s : Binary64} {e : ℤ} (fv : Fin64 v) (fs : Fin64 s) (vs : val s = 2 ^ e) (h : |val v| * 2 ^ e ≤ 2 ^ 900) :
    Fin64 (v * s) ∧ |val (v * s) - val v * 2 ^ e| ≤ 1 / 2 ^ 1070 := by
  have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have a : |val v * 2 ^ e| = |val v| * 2 ^ e := by rw [abs_mul, abs_of_pos p]
  have o := op_mul fv fs (by rw [vs, a]; exact h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  refine ⟨o.1, ?_⟩
  rw [o.2.1, vs]
  by_cases c : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ e|
  · by_cases z : 0 ≤ e
    · rw [roundAt_of_onGrid (Mathri.Special.RootFaithful.onGrid_scale_up (onGrid_val fv) z), sub_self, abs_zero]; positivity
    · have : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v| := by
        have k : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have := mul_le_mul_of_nonneg_left k (abs_nonneg (val v))
        rw [a] at c; linarith only [c, this]
      rw [roundAt_of_onGrid (Mathri.Erfc.onGrid_scale (onGrid_val fv) e this c), sub_self, abs_zero]; positivity
  · have r := roundAt_err (val v * 2 ^ e)
    have u' : u = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
    have e' : η ≤ 1 / 2 ^ 1074 := by unfold η; norm_num
    have q : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
    rw [q] at c
    rw [u'] at r
    have t : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1022) + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 1070 := by norm_num
    linarith only [r, e', t, not_le.1 c]

theorem scD_ok {k : BitVec 64} {K : ℤ} {v : Binary64} (hk : (k.toNat : ℤ) = K + 2048) (k0 : -1902 ≤ K) (k1 : K ≤ 64) (fv : Fin64 v) (hv : |val v| ≤ 2 ^ 64) :
    Fin64 (scD k v) ∧ |val (scD k v) - val v * 2 ^ K| ≤ 1 / 2 ^ 1000 := by
  have s1 : (k >>> 1).toNat = k.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have t1 : (((k >>> 1) + 1024#64).toNat : ℤ) = ((k.toNat / 2 : ℕ) : ℤ) - 1024 + 2048 := by
    rw [BitVec.toNat_add, s1, show (1024#64).toNat = 1024 from rfl]; omega
  have t2 : ((k - (k >>> 1) + 1024#64).toNat : ℤ) = ((k.toNat - k.toNat / 2 : ℕ) : ℤ) - 1024 + 2048 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, s1, show (1024#64).toNat = 1024 from rfl]; omega
  obtain ⟨f1, v1⟩ := smP2_ok t1 (by omega) (by omega)
  obtain ⟨f2, v2⟩ := smP2_ok t2 (by omega) (by omega)
  obtain ⟨e1, h1⟩ : ∃ e1 : ℤ, e1 = ((k.toNat / 2 : ℕ) : ℤ) - 1024 := ⟨_, rfl⟩
  obtain ⟨e2, h2⟩ : ∃ e2 : ℤ, e2 = ((k.toNat - k.toNat / 2 : ℕ) : ℤ) - 1024 := ⟨_, rfl⟩
  rw [← h1] at v1
  rw [← h2] at v2
  have es : e1 + e2 = K := by omega
  have P : ∀ {e : ℤ}, e ≤ 32 → (2 : ℝ) ^ e ≤ 2 ^ 32 := fun {e} h => by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
    exact this.trans (le_of_eq (by norm_num))
  have p1 := P (by omega : e1 ≤ 32)
  have p2 := P (by omega : e2 ≤ 32)
  have q1 : (0 : ℝ) < 2 ^ e1 := zpow_pos (by norm_num) _
  have q2 : (0 : ℝ) < 2 ^ e2 := zpow_pos (by norm_num) _
  have m1 := mul_le_mul hv p1 q1.le (by positivity)
  obtain ⟨g1, w1⟩ := mulP fv f1 v1 (m1.trans (by norm_num))
  have a1 : |val (v * smP2 ((k >>> 1) + 1024#64))| ≤ 2 ^ 97 := by
    have := T w1 (le_refl |val v * 2 ^ e1|)
    rw [sub_add_cancel, abs_mul, abs_of_pos q1] at this
    refine this.trans ((add_le_add le_rfl m1).trans (by norm_num))
  obtain ⟨g2, w2⟩ := mulP g1 f2 v2 ((mul_le_mul a1 p2 q2.le (by positivity)).trans (by norm_num))
  refine ⟨g2, ?_⟩
  have w3 : |(val (v * smP2 ((k >>> 1) + 1024#64)) - val v * 2 ^ e1) * 2 ^ e2| ≤ 1 / 2 ^ 1070 * 2 ^ 32 := by
    rw [abs_mul, abs_of_pos q2]; exact mul_le_mul w1 p2 q2.le (by positivity)
  have := T w2 w3
  rw [sub_mul, sub_add_sub_cancel, mul_assoc, ← zpow_add₀ (by norm_num), es] at this
  exact this.trans (by norm_num)

/-- **A sum with a scaled pair.** -/
theorem add_sc {p s : Pair} {k : BitVec 64} {K : ℤ} {E X S : ℝ} (hk : (k.toNat : ℤ) = K + 2048) (k0 : -1902 ≤ K) (k1 : K ≤ 64) (hp : Da E p X) (hs : Dw 0 s S)
    (hS : |S| ≤ 2 ^ 60)
    (hX : |X| + E ≤ 2 ^ 60) : Da (E + 1 / 2 ^ 100 * (|X| + E + |S * 2 ^ K|) + 1 / 2 ^ 930) (pAd2 p (scP k s)) (X + S * 2 ^ K) := by
  have h1 := (Dw.head hs (by norm_num)).1
  have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have s1 : |val s.1| ≤ 2 ^ 64 := by linarith only [h1, hS]
  have s2 : |val s.2| ≤ 2 ^ 64 := by linarith only [hs.sh, s1, abs_nonneg (val s.1)]
  obtain ⟨f1, e1⟩ := scD_ok hk k0 k1 hs.fh s1
  obtain ⟨f2, e2⟩ := scD_ok hk k0 k1 hs.fl s2
  have aS : |S * 2 ^ K| = |S| * 2 ^ K := by rw [abs_mul, abs_of_pos K0]
  have hK : (2 : ℝ) ^ K ≤ 2 ^ 64 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) k1
    exact this.trans (le_of_eq (by norm_num))
  have n0 : 0 ≤ |S * 2 ^ K| := abs_nonneg _
  have hSK : |S * 2 ^ K| ≤ 2 ^ 124 := by rw [aS]; exact (mul_le_mul hS hK K0.le (by positivity)).trans (by norm_num)
  have ex : val s.1 + val s.2 = S := by
    have := hs.err; rw [zero_div, zero_mul] at this
    linarith only [abs_nonpos_iff.1 this]
  have b1 : |val s.1 * 2 ^ K| ≤ (1 + 1 / 2 ^ 49) * |S * 2 ^ K| := by
    rw [abs_mul, abs_of_pos K0, aS]
    have := mul_le_mul_of_nonneg_right h1 K0.le
    linarith only [this]
  have b2 : |val s.2 * 2 ^ K| ≤ (1 + 1 / 2 ^ 49) * |S * 2 ^ K| / 2 ^ 50 := by
    rw [abs_mul, abs_of_pos K0]
    rw [abs_mul, abs_of_pos K0] at b1
    have := mul_le_mul_of_nonneg_right hs.sh K0.le
    linarith only [this, b1]
  have t1 := T e1 b1
  have t2 := T e2 b2
  rw [sub_add_cancel] at t1 t2
  have c1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 940 / 2 ^ 50 := by norm_num
  have c2 : (1 : ℝ) / 2 ^ 940 ≤ 1 := by norm_num
  have c3 : (2 : ℝ) ^ 125 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have c4 : (2 : ℝ) ^ 60 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have c5 : (1 : ℝ) / 2 ^ 940 = 1024 * (1 / 2 ^ 950) := by norm_num
  have c6 : (1 : ℝ) / 2 ^ 930 = 1048576 * (1 / 2 ^ 950) := by norm_num
  have c7 : (0 : ℝ) < 1 / 2 ^ 950 := by positivity
  have x1 : |val p.1| ≤ (1 + 1 / 2 ^ 49) * (|X| + E) := by
    have h1 := T (T hp.err (le_refl |X|)) ((abs_neg _).trans_le hp.sh)
    rw [show val p.1 + val p.2 - X + X + -val p.2 = val p.1 by ring] at h1
    linarith only [h1, abs_nonneg (val p.1), abs_nonneg X, hp.E0]
  refine Da.mono (addG (p := p) (q := scP k s) (X := X) (Y := S * 2 ^ K) (A := |X| + E) (C := |S * 2 ^ K| + 1 / 2 ^ 940) (E := E) (F := 1 / 2 ^ 940) hp.fh
    hp.fl f1 f2 (by linarith only [abs_nonneg X, hp.E0]) (by linarith only [n0, c5, c7])
    (hX.trans c4) (by linarith only [hSK, c2, c3]) x1 ?_ hp.sh ?_ hp.err ?_) ?_
  · exact t1.trans (by linarith only [c1, c5, c7])
  · exact t2.trans (by linarith only [c1])
  · have := T e1 e2
    rw [show val (scD k s.1) - val s.1 * 2 ^ K + (val (scD k s.2) - val s.2 * 2 ^ K) = val (scD k s.1) + val (scD k s.2) - (val s.1 + val s.2) * 2 ^ K by
      ring, ex] at this
    exact this.trans (by linarith only [c1, c5, c7])
  · linarith only [c5, c6, c7]

end Mathri.Special.BetaincReg.F64
