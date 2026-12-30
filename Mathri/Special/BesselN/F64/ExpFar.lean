/-
The scaling `sc2V` far out of the range: `far_dn`, below the least subnormal number, and `far_up`, above the greatest finite one.
-/
module

public import Mathri.Special.BesselN.F64.SmallScale
import Mathri.F64.Scale
import Mathri.F64.Ovf
import Mathri.F64.Quick
import Mathri.F64.EFT
import Mathri.Special.F64.RootScale
import Mathri.Complex.Sinh.F64.Last
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 3000

private theorem split {k : BitVec 64} (h : k.toNat ≤ 4000) : ∃ m1 m2 : ℤ, m1 + m2 = (k.toNat : ℤ) - 2000 ∧ m1 ≤ m2 ∧ m2 ≤ m1 + 1 ∧
    (Fin64 (pw (k >>> 1)) ∧ val (pw (k >>> 1)) = 2 ^ m1) ∧ Fin64 (pw (k - k >>> 1)) ∧ val (pw (k - k >>> 1)) = 2 ^ m2 := by
  have e1 : (k >>> 1).toNat = k.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
  have e2 : (k - k >>> 1).toNat = k.toNat - k.toNat / 2 := by rw [BitVec.toNat_sub, e1]; have := k.isLt; omega
  have a := pw_ok (j := k >>> 1) (by rw [e1]; omega)
  have b := pw_ok (j := k - k >>> 1) (by rw [e2]; omega)
  rw [e1] at a; rw [e2] at b
  exact ⟨_, _, by omega, by omega, by omega, a, b⟩

private theorem mul_le {a p : Binary64} {m n : ℤ} (fa : Fin64 a) (fp : Fin64 p) (hp : val p = 2 ^ m) (a0 : 0 ≤ val a) (a1 : val a ≤ 2 ^ n) (h : -1074 ≤ n + m) (h' : n + m ≤ 1000) :
    Fin64 (a * p) ∧ 0 ≤ val (a * p) ∧ val (a * p) ≤ 2 ^ (n + m) := by
  have p0 : (0 : ℝ) < 2 ^ m := by positivity
  have b : val a * val p ≤ 2 ^ (n + m) := by rw [hp, zpow_add₀ two_ne_zero]; exact mul_le_mul_of_nonneg_right a1 p0.le
  have b0 : 0 ≤ val a * val p := by rw [hp]; exact mul_nonneg a0 p0.le
  have f : Fin64 (a * p) := mul_fin fa fp (by rw [abs_of_nonneg b0]; exact b.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
  have g : OnGrid ((2 : ℝ) ^ (n + m)) := by simpa using onGrid_of_int 1 (n + m) (by norm_num) h
  refine ⟨f, ?_, ?_⟩ <;> rw [mul_val f]
  · have := Model.roundAt_mono fmt b0; rwa [roundAt_of_onGrid onGrid_zero] at this
  · have := Model.roundAt_mono fmt b; rwa [roundAt_of_onGrid g] at this

theorem far_dn {k : BitVec 64} {a : Binary64} (hk : k.toNat ≤ 920) (fa : Fin64 a) (a0 : 0 ≤ val a) (a1 : val a ≤ 8) {v D : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 2 ^ (-1074 : ℤ)) (D0 : 0 ≤ D) :
    F64.CondClose (sc2V k a) v D 0 := by
  obtain ⟨m1, m2, e, h1, h2, ⟨f1, w1⟩, f2, w2⟩ := split (k := k) (by omega)
  obtain ⟨g1, p1, q1⟩ := mul_le (n := 3) fa f1 w1 a0 (a1.trans (by norm_num)) (by omega) (by omega)
  have q1' : val (a * pw (k >>> 1)) ≤ 2 ^ (-1074 - m2) := q1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨g2, p2, q2⟩ := mul_le g1 f2 w2 p1 q1' (by omega) (by omega)
  rw [show -1074 - m2 + m2 = -1074 by ring] at q2
  refine .inl ⟨g2, ?_⟩
  have u : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp v := by
    obtain ⟨c, hc, e, -, -⟩ := ulp_spec v
    rw [e]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [zpow_zero, one_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) D0))
  refine le_trans ?_ u
  show |val (a * pw (k >>> 1) * pw (k - k >>> 1)) - v| ≤ _
  rw [abs_le]; constructor <;> linarith only [p2, q2, v0, v1]

private theorem ninf_mul {p : Binary64} (f : Fin64 p) (h : 0 < val p) : F64.ninf64 * p = F64.ninf64 := by
  rw [(Complex.inf_mul f h.ne').2]; unfold F64.infOf64; rw [ite_eq_left (by linarith only [h])]; rfl

theorem far_up {k : BitVec 64} {a : Binary64} (h0 : 3044 ≤ k.toNat) (h1 : k.toNat ≤ 3900) (fa : Fin64 a) (a0 : val a ≤ -2 ^ (-20 : ℤ)) {v D : ℝ} (hv : v ≤ -2 ^ (1024 : ℤ)) (D0 : 0 ≤ D) :
    F64.CondClose (sc2V k a) v D 0 := by
  obtain ⟨m1, m2, e, h1, h2, ⟨f1, w1⟩, f2, w2⟩ := split (k := k) (by omega)
  have an : val a < 0 := a0.trans_lt (neg_lt_zero.2 (by positivity))
  have inf : ∀ {r : ℝ}, r < 0 → F64.infOf64 r = F64.ninf64 := fun hr => by unfold F64.infOf64; rw [ite_eq_left hr]; rfl
  have fin : F64.CondClose F64.ninf64 v D 0 := by
    refine .inr (.inr ⟨rfl, ?_⟩)
    have u : 0 ≤ ulp v := le_trans (by positivity) (ulp_ge v)
    rw [zpow_zero, one_mul]
    have d : 0 ≤ (2 : ℝ) ^ (-53 : ℤ) * D := mul_nonneg (by positivity) D0
    have t : (0 : ℝ) < 2 ^ 971 := by positivity
    rw [show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (1024 : ℕ) from zpow_natCast _ _] at hv
    linarith only [u, d, t, hv]
  have gup : Model.roundAt fmt (2 ^ m1 * val a) = 2 ^ m1 * val a := by
    rw [mul_comm]; exact roundAt_of_onGrid (Special.RootFaithful.onGrid_scale_up (onGrid_val fa) (by omega))
  have n1 : (2 : ℝ) ^ m1 * val a < 0 := mul_neg_of_pos_of_neg (by positivity) an
  have s1 : val a * val (pw (k >>> 1)) = 2 ^ m1 * val a := by rw [w1, mul_comm]
  suffices h : sc2V k a = F64.ninf64 by rw [h]; exact fin
  unfold sc2V
  rcases Complex.mul_ovf' fa f1 with ⟨g, w⟩ | ⟨g, w⟩
  · rw [s1, gup] at w
    have n2 : val (a * pw (k >>> 1)) * val (pw (k - k >>> 1)) < 0 := by rw [w, w2]; exact mul_neg_of_neg_of_pos n1 (by positivity)
    rcases Complex.mul_ovf' g f2 with ⟨g', w'⟩ | ⟨g', w'⟩
    · exfalso
      have b := abs_val_le_max g'
      have l : val (a * pw (k >>> 1)) * val (pw (k - k >>> 1)) ≤ -2 ^ (1024 : ℤ) := by
        rw [w, w2, mul_right_comm, ← zpow_add₀ two_ne_zero]
        have p : (2 : ℝ) ^ (1044 : ℤ) ≤ 2 ^ (m1 + m2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have := mul_le_mul p (le_neg_of_le_neg a0) (by positivity) (by positivity)
        rw [← zpow_add₀ two_ne_zero, show (1044 : ℤ) + -20 = 1024 by norm_num] at this
        linarith only [this]
      have gg : OnGrid (-(2 : ℝ) ^ (1024 : ℤ)) := by simpa using onGrid_of_int (-1) 1024 (by norm_num) (by norm_num)
      have := Model.roundAt_mono fmt l
      rw [roundAt_of_onGrid gg, ← w'] at this
      rw [posMax_eq, abs_le] at b
      have b3 : (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) < 2 ^ (53 : ℤ) * 2 ^ (971 : ℤ) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [← zpow_add₀ two_ne_zero, show (53 : ℤ) + 971 = 1024 by norm_num] at b3
      linarith only [this, b.1, b3]
    · exact g'.trans (inf n2)
  · rw [s1] at g
    rw [g, inf n1]; exact ninf_mul f2 (by rw [w2]; positivity)

end Mathri.Special.BesselN.F64
