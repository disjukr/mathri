/-
The six rows of path L: `low_mid` for `1 ≤ a < 16` and `p` up to about 1/2, `low_one` for `a < 1` where the tail does not take over.
-/
module

public import Mathri.Special.GammaIncInv.F32.RatCert
public import Mathri.Special.GammaIncInv.F32.LowF
import Mathri.Special.GammaIncInv.LowAll
import Mathri.Special.GammaIncInv.SqCert
import Mathri.Special.GammaIncInv.LGCert
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data Mathri.Special.GammaInc
open Mathri.Erf (dq)

/-- The scalings, at the ends. -/
def endsOK (F : RatP) (T lo hi : ℚ) : Bool :=
  decide (0 ≤ F.C0) && decide (-2 ^ F.h ≤ F.C1) && decide (F.C0 * T.num + F.C1 * T.den ≤ 2 ^ F.h * T.den) && decide (F.C0 * T.num ≤ 2 * 2 ^ F.h * T.den) &&
  decide (0 ≤ F.E0) && decide (-2 ^ F.h ≤ F.E0 * lo + F.E1) && decide (F.E0 * hi + F.E1 ≤ 2 ^ F.h) && decide (F.E0 * hi ≤ 8 * 2 ^ F.h)

private theorem mk_row {r : BitVec 32} {F : RatP} {T lo hi : ℚ} {c : Cut} (h1 : rowOK F r = true) (h2 : rowB F = true) (h3 : F.sq 20000 c = true)
    (he : endsOK F T lo hi = true) (hT : 1 / 4 ≤ T) (hl : 0 ≤ lo) (hh : hi ≤ 16)
    (cov : ∀ a t p x : ℝ, 0 < a → (lo : ℝ) ≤ a → a ≤ hi → 0 < t → t ≤ T → |p - pOf a t| ≤ 1 / 2 ^ 32 * (a * pOf a t) → 0 < x → igamma a x = p →
      |x - (a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))| ≤
        57 / 2 ^ 32 * ((a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))))
    (lw : (wsOK 8 (lws r) && decide (pabs ((lws r).map dq) 1 ≤ 4)) = true)
    (lg : ∀ a : ℝ, 0 < a → (lo : ℝ) ≤ a → a ≤ hi → |pv ((lws r).map dq) (F.argv a) - lga a| ≤ 9 / 10 / 2 ^ 32) : LRow r F T lo hi := by
  simp only [endsOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := he
  have H : (0 : ℝ) < 2 ^ F.h := by positivity
  have e1' : (0 : ℝ) ≤ F.C0 := by exact_mod_cast e1
  have e2' : (-2 ^ F.h : ℝ) ≤ F.C1 := by exact_mod_cast e2
  have Td : (0 : ℝ) < T.den := by exact_mod_cast T.den_pos
  have Te : (T : ℝ) * T.den = T.num := by
    have := Rat.mul_den_eq_num T; exact_mod_cast this
  have e3' : (F.C0 * T + F.C1 : ℝ) ≤ 2 ^ F.h := by
    have k : (F.C0 * T.num + F.C1 * T.den : ℝ) ≤ 2 ^ F.h * T.den := by exact_mod_cast e3
    refine le_of_mul_le_mul_right ?_ Td; rw [← Te] at k; linarith only [k]
  have e4' : (F.C0 * T : ℝ) ≤ 2 * 2 ^ F.h := by
    have k : (F.C0 * T.num : ℝ) ≤ 2 * 2 ^ F.h * T.den := by exact_mod_cast e4
    refine le_of_mul_le_mul_right ?_ Td; rw [← Te] at k; linarith only [k]
  have e5' : (0 : ℝ) ≤ F.E0 := by exact_mod_cast e5
  have e6' : (-2 ^ F.h : ℝ) ≤ F.E0 * lo + F.E1 := by exact_mod_cast e6
  have e7' : (F.E0 * hi + F.E1 : ℝ) ≤ 2 ^ F.h := by exact_mod_cast e7
  have e8' : (F.E0 * hi : ℝ) ≤ 8 * 2 ^ F.h := by exact_mod_cast e8
  have hl' : (0 : ℝ) ≤ lo := by exact_mod_cast hl
  refine ⟨h1, h2, ⟨c, h3⟩, by have := (Rat.cast_le (K := ℝ)).2 hT; push_cast at this; exact this, hl', by exact_mod_cast hh, cov, fun t t0 t1 => ?_,
    fun a a0 a1 => ?_, lw, lg⟩
  · have k0 := mul_nonneg e1' t0
    have k1 := mul_le_mul_of_nonneg_left t1 e1'
    refine ⟨?_, ?_⟩
    · rw [RatP.argx, abs_div, abs_of_pos H, div_le_one H, abs_le]; constructor <;> linarith only [k0, k1, e2', e3']
    · rw [← mul_div_assoc, abs_div, abs_of_pos H, div_le_iff₀ H, abs_of_nonneg (by linarith only [k0])]; linarith only [k1, e4']
  · have k0 := mul_le_mul_of_nonneg_left a0 e5'
    have k1 := mul_le_mul_of_nonneg_left a1 e5'
    have k2 := mul_nonneg e5' (hl'.trans a0)
    refine ⟨?_, ?_⟩
    · rw [RatP.argv, abs_div, abs_of_pos H, div_le_one H, abs_le]; constructor <;> linarith only [k0, k1, e6', e7']
    · rw [← mul_div_assoc, abs_div, abs_of_pos H, div_le_iff₀ H, abs_of_nonneg (by linarith only [k2])]; linarith only [k1, e8']

/-- A `Cov` for `a` from `lo` to `hi`. -/
private theorem cov_of {I : AI} {F : RatP} {T : ℝ} (C : LP.Cov I F T) (h : 0 < I.ah) (hq : 0 < I.q1) {a t p x : ℝ} (a0 : 0 < a)
    (h0 : ((I.am : ℝ) - 2 * I.ah) / I.q1 ≤ a) (h1 : a ≤ ((I.am : ℝ) + 2 * I.ah) / I.q1) (t0 : 0 < t) (tT : t ≤ T)
    (hpt : |p - pOf a t| ≤ 1 / 2 ^ 32 * (a * pOf a t)) (hx : 0 < x) (hp : igamma a x = p) :
    |x - (a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))| ≤
      57 / 2 ^ 32 * ((a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))) := by
  have h' : (0 : ℝ) < I.ah := by exact_mod_cast h
  have q' : (0 : ℝ) < I.q1 := by exact_mod_cast hq
  rw [div_le_iff₀ q'] at h0
  rw [le_div_iff₀ q'] at h1
  refine (C a ((a * I.q1 - I.am) / I.ah) t p x a0 ?_ ?_ t0 tT hpt hx hp).2.2
  · rw [abs_div, abs_of_pos h', div_le_iff₀ h', abs_le]; constructor <;> linarith only [h0, h1]
  · field_simp; ring

private theorem lws_eq : lws 0#32 = lgW0 ∧ lws 64#32 = lgW1 ∧ lws 128#32 = lgW2 ∧ lws 192#32 = lgW3 ∧ lws 256#32 = lgW4 ∧ lws 320#32 = lgW5 := by
  decide +kernel

private theorem argvs (a : ℝ) : RatData.F0.argv a = 2 * a - 1 ∧ RatData.F1.argv a = 2 * a - 3 ∧ RatData.F2.argv a = a - 3 ∧
    RatData.F3.argv a = a / 2 - 3 ∧ RatData.F4.argv a = a / 2 - 5 ∧ RatData.F5.argv a = a / 2 - 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RatP.argv, RatData.F0, RatData.F1, RatData.F2, RatData.F3, RatData.F4, RatData.F5] <;> push_cast <;> ring

private theorem b35 : (1 : ℝ) / 2 ^ 35 ≤ 9 / 10 / 2 ^ 32 := by norm_num

theorem L0 : LRow 0#32 RatData.F0 ((29 / 64 : ℚ) : ℝ) ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ) :=
  mk_row row0 rb0 sq0 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (fun a t p x a0 h0 h1 t0 tT hp hx e => cov_of Low.Row0.cov (by decide) (by decide) a0
      (by simp only [Low.Data0.I]; push_cast; linarith only [a0]) (by simp only [Low.Data0.I]; push_cast at h1 ⊢; linarith only [h1]) t0
      (by push_cast at tT; exact tT) hp hx e)
    (by decide +kernel) (fun a a0 _ h1 => by rw [lws_eq.1, (argvs a).1]; exact lg_row0 a0 (by push_cast at h1; exact h1))

theorem L1 : LRow 64#32 RatData.F1 ((43 / 128 : ℚ) : ℝ) ((1 : ℚ) : ℝ) ((2 : ℚ) : ℝ) :=
  mk_row row1 rb1 sq1 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (fun a t p x a0 h0 h1 t0 tT hp hx e => cov_of Low.Row1.cov (by decide) (by decide) a0
      (by simp only [Low.Data1.I]; push_cast at h0 ⊢; linarith only [h0]) (by simp only [Low.Data1.I]; push_cast at h1 ⊢; linarith only [h1]) t0
      (by push_cast at tT; exact tT) hp hx e)
    (by decide +kernel) (fun a a0 h0 h1 => by
      rw [lws_eq.2.1, (argvs a).2.1]; push_cast at h0 h1; exact (lg_row1 h0 h1).trans b35)

theorem L2 : LRow 128#32 RatData.F2 ((3 / 8 : ℚ) : ℝ) ((2 : ℚ) : ℝ) ((4 : ℚ) : ℝ) :=
  mk_row row2 rb2 sq2 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (fun a t p x a0 h0 h1 t0 tT hp hx e => cov_of Low.Row2.cov (by decide) (by decide) a0
      (by simp only [Low.Data2.I]; push_cast at h0 ⊢; linarith only [h0]) (by simp only [Low.Data2.I]; push_cast at h1 ⊢; linarith only [h1]) t0
      (by push_cast at tT; exact tT) hp hx e)
    (by decide +kernel) (fun a a0 h0 h1 => by
      rw [lws_eq.2.2.1, (argvs a).2.2.1]; push_cast at h0 h1; exact (lg_row2 h0 h1).trans b35)

theorem L3 : LRow 192#32 RatData.F3 ((6335 / 16384 : ℚ) : ℝ) ((4 : ℚ) : ℝ) ((8 : ℚ) : ℝ) :=
  mk_row row3 rb3 sq3 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (fun a t p x a0 h0 h1 t0 tT hp hx e => by
      push_cast at tT h0 h1
      rcases le_total a 6 with k | k
      · exact cov_of Low.Row3.cov (by decide) (by decide) a0 (by simp only [Low.Data3.I]; push_cast; linarith only [h0])
          (by simp only [Low.Data3.I]; push_cast; linarith only [k]) t0 (tT.trans (by norm_num)) hp hx e
      · exact cov_of Low.Row4.cov (by decide) (by decide) a0 (by simp only [Low.Data4.I]; push_cast; linarith only [k])
          (by simp only [Low.Data4.I]; push_cast; linarith only [h1]) t0 (tT.trans (by norm_num)) hp hx e)
    (by decide +kernel) (fun a a0 h0 h1 => by
      rw [lws_eq.2.2.2.1, (argvs a).2.2.2.1]; push_cast at h0 h1; exact (lg_row3 h0 h1).trans b35)

theorem L4 : LRow 256#32 RatData.F4 ((6335 / 16384 : ℚ) : ℝ) ((8 : ℚ) : ℝ) ((12 : ℚ) : ℝ) :=
  mk_row row4 rb4 sq4 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (fun a t p x a0 h0 h1 t0 tT hp hx e => cov_of Low.Row5.cov (by decide) (by decide) a0
      (by simp only [Low.Data5.I]; push_cast at h0 ⊢; linarith only [h0]) (by simp only [Low.Data5.I]; push_cast at h1 ⊢; linarith only [h1]) t0
      (by push_cast at tT; exact tT.trans (by norm_num)) hp hx e)
    (by decide +kernel) (fun a a0 h0 h1 => by
      rw [lws_eq.2.2.2.2.1, (argvs a).2.2.2.2.1]; push_cast at h0 h1; exact (lg_row4 h0 h1).trans b35)

theorem L5 : LRow 320#32 RatData.F5 ((197 / 512 : ℚ) : ℝ) ((12 : ℚ) : ℝ) ((16 : ℚ) : ℝ) :=
  mk_row row5 rb5 sq5 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (fun a t p x a0 h0 h1 t0 tT hp hx e => cov_of Low.Row6.cov (by decide) (by decide) a0
      (by simp only [Low.Data6.I]; push_cast at h0 ⊢; linarith only [h0]) (by simp only [Low.Data6.I]; push_cast at h1 ⊢; linarith only [h1]) t0
      (by push_cast at tT; exact tT) hp hx e)
    (by decide +kernel) (fun a a0 h0 h1 => by
      rw [lws_eq.2.2.2.2.2, (argvs a).2.2.2.2.2]; push_cast at h0 h1; exact (lg_row5 h0 h1).trans b35)

/-! ## The choice of the row -/

theorem lt_cN {A : Binary64} (fA : Fin64 A) {n : ℕ} (hn : n < 40) : A < cN n ↔ val A < n := by
  obtain ⟨f, v⟩ := cN_spec hn; rw [lt_iff fA f, v]

theorem rowF_eq {A : Binary64} (fA : Fin64 A) :
    (val A < 1 → rowF A = 0#32) ∧ (1 ≤ val A → val A < 2 → rowF A = 64#32) ∧ (2 ≤ val A → val A < 4 → rowF A = 128#32) ∧
    (4 ≤ val A → val A < 8 → rowF A = 192#32) ∧ (8 ≤ val A → val A < 12 → rowF A = 256#32) ∧ (12 ≤ val A → rowF A = 320#32) := by
  have c1 := lt_cN fA (n := 1) (by norm_num)
  have c2 := lt_cN fA (n := 2) (by norm_num)
  have c3 := lt_cN fA (n := 4) (by norm_num)
  have c4 := lt_cN fA (n := 8) (by norm_num)
  have c5 := lt_cN fA (n := 12) (by norm_num)
  push_cast at c1 c2 c3 c4 c5
  generalize val A = a at *
  unfold rowF
  simp only [c1, c2, c3, c4, c5]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [ite_eq_left h, ite_eq_left (by linarith only [h]), ite_eq_left (by linarith only [h]), ite_eq_left (by linarith only [h]),
      ite_eq_left (by linarith only [h])]; decide
  · rw [ite_eq_right (by linarith only [h]), ite_eq_left h', ite_eq_left (by linarith only [h']), ite_eq_left (by linarith only [h']),
      ite_eq_left (by linarith only [h'])]; decide
  · rw [ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h]), ite_eq_left h', ite_eq_left (by linarith only [h']),
      ite_eq_left (by linarith only [h'])]; decide
  · rw [ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h]), ite_eq_left h',
      ite_eq_left (by linarith only [h'])]; decide
  · rw [ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h]),
      ite_eq_right (by linarith only [h]), ite_eq_left h']; decide
  · rw [ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h]),
      ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h])]; decide

section
variable {a p q x : ℝ} {A P Q : Binary64}

theorem low_mid {K : Ker} (hK : KerOK K) (h : In A P Q a p q) (h1 : 1 ≤ a) (h2 : a < 16) (hp : p ≤ 1 / 2 + 1 / 2 ^ 40) (hx : 0 < x)
    (e : igamma a x = p) : Close (lowF K A P Q) x := by
  have a0 : 0 < a := by linarith only [h1]
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) h.p0
  have T : ∀ T : ℝ, 0 < T → 501 / 1000 ≤ pOf a T → ∀ t, 0 < t → pOf a t ≤ p * (1 + a / 2 ^ 31) → t ≤ T := fun T T0 hT t _ ht => by
    refine (lt_of_pOf a0 T0 (lt_of_le_of_lt ht (lt_of_lt_of_le ?_ hT))).le
    have := mul_le_mul_of_nonneg_left h2.le p0.le
    linarith only [this, hp]
  have r := rowF_eq h.fA
  rw [h.eA] at r
  rcases lt_or_ge a 2 with k | k
  · exact L1.low_ok hK h (r.2.1 h1 k) (by push_cast; exact h1) (by push_cast; exact k.le)
      (by push_cast; exact T _ (by norm_num) (pOf_T1 h1 k.le)) hx e
  rcases lt_or_ge a 4 with k' | k'
  · exact L2.low_ok hK h (r.2.2.1 k k') (by push_cast; exact k) (by push_cast; exact k'.le)
      (by push_cast; exact T _ (by norm_num) (pOf_T2 k k'.le)) hx e
  rcases lt_or_ge a 8 with j | j
  · exact L3.low_ok hK h (r.2.2.2.1 k' j) (by push_cast; exact k') (by push_cast; exact j.le)
      (by push_cast; exact T _ (by norm_num) (pOf_T3 k' (by linarith only [j]))) hx e
  rcases lt_or_ge a 12 with i | i
  · exact L4.low_ok hK h (r.2.2.2.2.1 j i) (by push_cast; exact j) (by push_cast; exact i.le)
      (by push_cast; exact T _ (by norm_num) (pOf_T3 (by linarith only [j]) i.le)) hx e
  · exact L5.low_ok hK h (r.2.2.2.2.2 i) (by push_cast; exact i) (by push_cast; exact h2.le)
      (by push_cast; exact T _ (by norm_num) (pOf_T5 i h2.le)) hx e

theorem low_one {K : Ker} (hK : KerOK K) (h : In A P Q a p q) (h1 : a < 1) (hq : a * (phi a - 1 / 2 ^ 20) ≤ q) (hx : 0 < x)
    (e : igamma a x = p) : Close (lowF K A P Q) x := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) h.q0
  have r := rowF_eq h.fA
  rw [h.eA] at r
  refine L0.low_ok hK h (r.1 h1) (by push_cast; exact a0.le) (by push_cast; exact h1.le) (fun t _ ht => ?_) hx e
  push_cast
  refine (lt_of_pOf a0 (by norm_num) (lt_of_le_of_lt ht (lt_of_lt_of_le ?_ (pOf_T0 a0 h1.le)))).le
  have p1 : p ≤ 1 := by linarith only [h.pq, q0]
  have := mul_le_mul_of_nonneg_right p1 a0.le
  linarith only [this, hq, h.pq, a0]

end

end Mathri.Special.GammaIncInv.F32
