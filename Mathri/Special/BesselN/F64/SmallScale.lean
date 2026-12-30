/-
The last scaling of `powB` (`Mathri.Special.BesselN.F64.sc2E`): `a·2^m` in two multiplications, where the result may be subnormal
(`sc2_dn`, for `J_n`) or may overflow (`sc2_up`, for `Y_n`).
-/
module

public import Mathri.Special.BesselN.F64.Rnd
public import Mathri.Promise.Cond
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Ovf
import Mathri.F64.Quick
import Mathri.Special.F64.RootScale
import Mathri.Complex.Sinh.F64.Last
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 3000

/-- `2^(j - 1000)`. -/
def pw (j : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits ((j + 23#64) <<< 52).toNat

/-- A power of two by its exponent field. -/
theorem word_pow2 {E : ℕ} (h1 : 1 ≤ E) (h2 : E ≤ 2046) : Fin64 (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) = 2 ^ ((E : ℤ) - 1023) := by
  have b := toNatBits_ofNatBits_lt (E * 2 ^ 52) (by omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) := by
    unfold Fin64; rw [fin_iff_word64, b]; omega
  refine ⟨f, ?_⟩
  rw [val_word f (by rw [b]; omega), b, ite_eq_left (by omega), one_mul, wordAbs, show E * 2 ^ 52 % 2 ^ 63 % 2 ^ 52 = 0 by omega,
    show E * 2 ^ 52 % 2 ^ 63 / 2 ^ 52 = E by omega, add_zero, show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
  congr 1; ring

private theorem pw_word {j : BitVec 64} (h : j.toNat ≤ 2000) : ((j + 23#64) <<< 52).toNat = (j.toNat + 23) * 2 ^ 52 := by
  have a : (j + 23#64).toNat = j.toNat + 23 := by
    rw [BitVec.toNat_add, show (23#64).toNat = 23 from rfl]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.add_le_add_right h 23) (by norm_num))
  rw [BitVec.toNat_shiftLeft, a, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 23)) (by norm_num))

theorem pw_ok {j : BitVec 64} (h : j.toNat ≤ 2000) : Fin64 (pw j) ∧ val (pw j) = 2 ^ ((j.toNat : ℤ) - 1000) := by
  have w := pw_word h
  unfold pw
  generalize ((j + 23#64) <<< 52).toNat = W at w ⊢
  obtain ⟨E, hE⟩ : ∃ E, E = j.toNat + 23 := ⟨_, rfl⟩
  rw [← hE] at w
  rw [w, show (j.toNat : ℤ) - 1000 = (E : ℤ) - 1023 by omega]
  exact word_pow2 (by omega) (by omega)

/-- `a·2^(k - 2000)` in two steps. -/
def sc2V (k : BitVec 64) (a : Binary64) : Binary64 := a * pw (k >>> 1) * pw (k - k >>> 1)

/-- The two powers. -/
private theorem split {k : BitVec 64} (h : k.toNat ≤ 4000) : ∃ m1 m2 : ℤ, m1 + m2 = (k.toNat : ℤ) - 2000 ∧ m1 ≤ m2 ∧ m2 ≤ m1 + 1 ∧ m2 ≤ 1000 ∧ -1000 ≤ m1 ∧
    (Fin64 (pw (k >>> 1)) ∧ val (pw (k >>> 1)) = 2 ^ m1) ∧ Fin64 (pw (k - k >>> 1)) ∧ val (pw (k - k >>> 1)) = 2 ^ m2 := by
  have e1 : (k >>> 1).toNat = k.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
  have e2 : (k - k >>> 1).toNat = k.toNat - k.toNat / 2 := by rw [BitVec.toNat_sub, e1]; have := k.isLt; omega
  have a := pw_ok (j := k >>> 1) (by rw [e1]; omega)
  have b := pw_ok (j := k - k >>> 1) (by rw [e2]; omega)
  rw [e1] at a; rw [e2] at b
  exact ⟨_, _, by omega, by omega, by omega, by omega, by omega, a, b⟩

private theorem rn_le (z : ℝ) : |Model.roundAt fmt z| ≤ 2 * |z| := by
  have h := round_nearest onGrid_zero z
  have t := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
  rw [zero_sub, abs_neg] at h
  linarith only [h, t]

private theorem rn_ge {z : ℝ} {k : ℤ} (hk : -1074 ≤ k) (h : (2 : ℝ) ^ k ≤ |z|) : (2 : ℝ) ^ k ≤ |Model.roundAt fmt z| := by
  have g : OnGrid ((2 : ℝ) ^ k) := by simpa using onGrid_of_int 1 k (by norm_num) hk
  rcases le_total 0 z with s | s
  · rw [abs_of_nonneg s] at h
    have := Model.roundAt_mono fmt h
    rw [roundAt_of_onGrid g] at this
    exact this.trans (le_abs_self _)
  · rw [abs_of_nonpos s] at h
    have := Model.roundAt_mono fmt h
    rw [roundAt_of_onGrid g, Model.roundAt_neg_nearest] at this
    exact this.trans (neg_le_abs _)

private theorem ulp_min (v : ℝ) : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp v := by
  obtain ⟨c, hc, e, -, -⟩ := ulp_spec v
  rw [e]; exact zpow_le_zpow_right₀ (by norm_num) hc

/-- Where all is tiny. -/
private theorem tiny {w B v K t : ℝ} (hw : |w| ≤ t) (hB : |B| ≤ t) (h : |B - v| ≤ 99 / 100 * rlim v K) (K0 : 0 ≤ K) (ht : t ≤ 2 ^ (-1080 : ℤ) ∨ t ≤ K / 1000) :
    |w - v| ≤ ulp v + K := by
  have u := ulp_min v
  rw [show (2 : ℝ) ^ (-1074 : ℤ) = 64 * 2 ^ (-1080 : ℤ) by rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num] at u
  have q0 : (0 : ℝ) < 2 ^ (-1080 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (-1080 : ℤ) = q at *
  have r : rlim v K ≤ 1 / 2 ^ 53 * |v| + K := max_le (by linarith only [abs_nonneg v, K0]) (by linarith only [abs_nonneg v])
  have a := abs_sub_abs_le_abs_sub v B
  rw [abs_sub_comm] at a
  have b := abs_sub w v
  have v0 := abs_nonneg v
  rcases ht with ht | ht <;> linarith only [hw, hB, h, K0, ht, u, r, a, b, v0, q0]

private theorem cond {w : Binary64} {v D : ℝ} (f : Fin64 w) (h : |val w - v| ≤ ulp v + 1 / 2 ^ 53 * D) : F64.CondClose w v D 0 :=
  .inl ⟨f, h.trans (le_of_eq (by rw [zpow_zero, one_mul]; norm_num))⟩

/-- Two multiplications where neither overflows. -/
private theorem two_fin {a p1 p2 : Binary64} {m1 m2 : ℤ} (fa : Fin64 a) (f1 : Fin64 p1) (v1 : val p1 = 2 ^ m1) (f2 : Fin64 p2) (v2 : val p2 = 2 ^ m2)
    (ha : |val a| ≤ 2 ^ (400 : ℤ)) (h1 : m1 ≤ 40) (h2 : m2 ≤ 40) : Fin64 (a * p1 * p2) ∧ |val (a * p1 * p2)| ≤ 4 * (|val a| * 2 ^ (m1 + m2)) ∧
      (OnGrid (val a * 2 ^ m1) → val (a * p1 * p2) = Model.roundAt fmt (2 ^ (m1 + m2) * val a)) := by
  have e1 : |val a * val p1| = |val a| * 2 ^ m1 := by rw [v1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m1)]
  have b1 : |val a| * (2 : ℝ) ^ m1 ≤ 2 ^ (400 : ℤ) * 2 ^ (40 : ℤ) := mul_le_mul ha (zpow_le_zpow_right₀ (by norm_num) h1) (by positivity) (by positivity)
  rw [← zpow_add₀ two_ne_zero] at b1
  have g1 : Fin64 (a * p1) := mul_fin fa f1 (by rw [e1]; exact b1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have w1 := rn_le (val a * val p1)
  rw [← mul_val g1, e1] at w1
  have e2 : |val (a * p1) * val p2| = |val (a * p1)| * 2 ^ m2 := by rw [v2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m2)]
  have b2 : |val (a * p1)| * (2 : ℝ) ^ m2 ≤ 2 ^ (441 : ℤ) * 2 ^ (40 : ℤ) := by
    refine mul_le_mul (w1.trans ?_) (zpow_le_zpow_right₀ (by norm_num) h2) (by positivity) (by positivity)
    calc _ ≤ 2 * (2 : ℝ) ^ (400 + 40 : ℤ) := mul_le_mul_of_nonneg_left b1 (by norm_num)
      _ = _ := by norm_num
  rw [← zpow_add₀ two_ne_zero] at b2
  have g2 : Fin64 (a * p1 * p2) := mul_fin g1 f2 (by rw [e2]; exact b2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have w2 := rn_le (val (a * p1) * val p2)
  rw [← mul_val g2, e2] at w2
  refine ⟨g2, w2.trans ?_, fun g => ?_⟩
  · have := mul_le_mul_of_nonneg_right w1 (by positivity : (0 : ℝ) ≤ 2 ^ m2)
    rw [zpow_add₀ two_ne_zero]
    linarith only [this]
  · rw [mul_val g2, mul_val g1, v1, v2, roundAt_of_onGrid g, zpow_add₀ two_ne_zero]
    congr 1; ring

/-- **The scaling of `J_n`**: `E = n·e`, at least `-2000` in the program. -/
theorem sc2_dn {k : BitVec 64} {a : Binary64} {A v D : ℝ} {E : ℤ} (hk : (k.toNat : ℤ) = max (E + 2000) 0) (fa : Fin64 a) (va : val a = Model.roundAt fmt A)
    (hE : E ≤ 62) (A0 : (2 : ℝ) ^ (-400 : ℤ) ≤ |A|) (A1 : |A| ≤ 2 ^ (62 : ℤ)) (D0 : 0 ≤ D) (h : |2 ^ E * A - v| ≤ 99 / 100 * rlim v (1 / 2 ^ 53 * D))
    (hv : E ≤ 0 ∨ (2 : ℝ) ^ (E - 1074) ≤ ulp v) : F64.CondClose (sc2V k a) v D 0 := by
  obtain ⟨m1, m2, e, h1, h2, h3, h4, ⟨f1, v1⟩, f2, v2⟩ := split (k := k) (by omega)
  have a1 : |val a| ≤ 2 ^ (63 : ℤ) := by
    rw [va]; refine (rn_le A).trans ((mul_le_mul_of_nonneg_left A1 (by norm_num)).trans (by norm_num))
  obtain ⟨f, w1, w2⟩ := two_fin fa f1 v1 f2 v2 (a1.trans (by norm_num)) (by omega) (by omega)
  refine cond f ?_
  have K0 : 0 ≤ 1 / 2 ^ 53 * D := by positivity
  show |val (a * pw (k >>> 1) * pw (k - k >>> 1)) - v| ≤ _
  by_cases c : -1200 ≤ E
  · have em : m1 + m2 = E := by omega
    rw [w2 (Special.RootFaithful.onGrid_scale_down (onGrid_val fa) (k := -400) (by rw [va]; exact rn_ge (by norm_num) A0) (by omega)), em, va]
    exact rnd_twice h K0 hv
  · have s : ∀ {r : ℝ} {m : ℤ}, |r| ≤ 2 ^ (63 : ℤ) → m ≤ -1200 → |r| * (2 : ℝ) ^ m ≤ 2 ^ (-1137 : ℤ) := fun {r m} hr hm => by
      refine (mul_le_mul hr (zpow_le_zpow_right₀ (by norm_num) hm) (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [← zpow_add₀ two_ne_zero]; norm_num
    refine tiny (t := 2 ^ (-1080 : ℤ)) (w1.trans ?_) ?_ h K0 (.inl le_rfl)
    · refine (mul_le_mul_of_nonneg_left (s a1 (by omega)) (by norm_num)).trans ?_
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ E), mul_comm]
      exact (s (A1.trans (by norm_num)) (by omega)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem ninf_mul {p : Binary64} (f : Fin64 p) (h : 0 < val p) : F64.ninf64 * p = F64.ninf64 := by
  rw [(Complex.inf_mul f h.ne').2]; unfold F64.infOf64; rw [ite_eq_left (by linarith only [h])]; rfl

/-- **The scaling of `Y_n`**: `m = -n·e`, at most 2000 in the program. -/
theorem sc2_up {k : BitVec 64} {a : Binary64} {A v D : ℝ} {m : ℤ} (hk : (k.toNat : ℤ) = min (m + 2000) 4000) (fa : Fin64 a) (va : val a = Model.roundAt fmt A)
    (hm : -62 ≤ m) (A1 : |A| ≤ 2 ^ (300 : ℤ)) (D0 : 0 ≤ D) (h : |2 ^ m * A - v| ≤ 99 / 100 * rlim v (1 / 2 ^ 53 * D))
    (hK : (2 : ℝ) ^ (-262 : ℤ) ≤ 1 / 2 ^ 53 * D ∨ 0 < m) (hv : 0 < m → A ≤ -2 ^ (-100 : ℤ) ∧ v ≤ -2 ^ (m - 100)) : F64.CondClose (sc2V k a) v D 0 := by
  obtain ⟨m1, m2, e, h1, h2, h3, h4, ⟨f1, v1⟩, f2, v2⟩ := split (k := k) (by omega)
  have a1 : |val a| ≤ 2 ^ (301 : ℤ) := by
    rw [va]; refine (rn_le A).trans ((mul_le_mul_of_nonneg_left A1 (by norm_num)).trans (by norm_num))
  have K0 : 0 ≤ 1 / 2 ^ 53 * D := by positivity
  rcases le_or_gt m 0 with c | c
  · obtain ⟨f, w1, w2⟩ := two_fin fa f1 v1 f2 v2 (a1.trans (by norm_num)) (by omega) (by omega)
    refine cond f ?_
    show |val (a * pw (k >>> 1) * pw (k - k >>> 1)) - v| ≤ _
    have em : m1 + m2 = m := by omega
    rcases le_or_gt ((2 : ℝ) ^ (-900 : ℤ)) |val a| with q | q
    · rw [w2 (Special.RootFaithful.onGrid_scale_down (onGrid_val fa) q (by omega)), em, va]
      exact rnd_twice h K0 (.inl c)
    · have hK := hK.resolve_right (by omega)
      have pm : (2 : ℝ) ^ m ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) c
      have A2 : |A| ≤ 2 ^ (-900 : ℤ) := by
        by_contra hh
        exact absurd (rn_ge (by norm_num) (not_le.1 hh).le) (not_le.2 (by rw [← va]; exact q))
      refine tiny (t := 2 ^ (-898 : ℤ)) (w1.trans ?_) ?_ h K0 (.inr (le_trans ?_ (div_le_div_of_nonneg_right hK (by norm_num))))
      · rw [em]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul q.le pm (by positivity) (by positivity)) (by norm_num)).trans (le_of_eq ?_)
        rw [mul_one, show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
      · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
        refine (mul_le_mul pm A2 (abs_nonneg _) (by norm_num)).trans ?_
        rw [one_mul]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      · rw [le_div_iff₀ (by norm_num)]
        refine (mul_le_mul_of_nonneg_left (show (1000 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num) (by positivity)).trans ?_
        rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨A2, v3⟩ := hv c
  have a2 : val a ≤ -2 ^ (-100 : ℤ) := by
    have g : OnGrid (-(2 : ℝ) ^ (-100 : ℤ)) := by simpa using onGrid_of_int (-1) (-100) (by norm_num) (by norm_num)
    have := Model.roundAt_mono fmt A2
    rwa [roundAt_of_onGrid g, ← va] at this
  have a0 : val a < 0 := a2.trans_lt (neg_lt_zero.2 (by positivity))
  have va0 : |val a| = -val a := abs_of_neg a0
  have uv : (2 : ℝ) ^ (m - 1074) ≤ ulp v := by
    refine le_trans ?_ (ulp_ge v)
    rw [abs_of_nonpos (v3.trans (neg_nonpos.2 (by positivity)))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_neg_of_le_neg v3) (by positivity))
    rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have key := rnd_twice h K0 (.inr uv)
  rw [← va] at key
  have gup : ∀ {r : ℤ}, 0 ≤ r → Model.roundAt fmt (2 ^ r * val a) = 2 ^ r * val a := fun hr => by
    rw [mul_comm]; exact roundAt_of_onGrid (Special.RootFaithful.onGrid_scale_up (onGrid_val fa) hr)
  rw [gup c.le] at key
  have u0 := ulp_min v
  have q0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  -- above the range
  have far : 2000 < m → (2 : ℝ) ^ 1024 < -v := fun hh => by
    refine lt_of_lt_of_le ?_ (le_neg_of_le_neg v3)
    rw [← zpow_natCast]; exact zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega)
  have big : F64.max64 < -(2 ^ (m1 + m2) * val a) → (2 : ℝ) ^ 1024 - 2 ^ 971 < -v + 2 ^ (0 : ℤ) * (ulp v + 2 ^ (-53 : ℤ) * D) := fun hh => by
    rw [zpow_zero, one_mul, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    rcases le_or_gt m 2000 with hm' | hm'
    · rw [F64.max64_def, show m1 + m2 = m by omega] at hh
      linarith only [hh, (abs_le.1 key).1]
    · have := far hm'
      have p971 : (0 : ℝ) < 2 ^ 971 := by positivity
      linarith only [this, K0, u0, q0, p971]
  have inf : ∀ {r : ℝ}, r < 0 → F64.infOf64 r = F64.ninf64 := fun hr => by unfold F64.infOf64; rw [ite_eq_left hr]; rfl
  have s1 : val a * val (pw (k >>> 1)) = 2 ^ m1 * val a := by rw [v1, mul_comm]
  have n1 : (2 : ℝ) ^ m1 * val a < 0 := mul_neg_of_pos_of_neg (by positivity) a0
  have n2 : (2 : ℝ) ^ (m1 + m2) * val a < 0 := mul_neg_of_pos_of_neg (by positivity) a0
  unfold sc2V
  rcases Complex.mul_ovf' fa f1 with ⟨g, w⟩ | ⟨g, w⟩
  · rw [s1, gup (by omega)] at w
    have s2 : val (a * pw (k >>> 1)) * val (pw (k - k >>> 1)) = 2 ^ (m1 + m2) * val a := by rw [w, v2, zpow_add₀ two_ne_zero]; ring
    rcases Complex.mul_ovf' g f2 with ⟨g', w'⟩ | ⟨g', w'⟩
    · rw [s2, gup (by omega)] at w'
      refine cond g' ?_
      rw [w']
      rcases le_or_gt m 2000 with hm' | hm'
      · rw [show m1 + m2 = m by omega]; exact key
      · exfalso
        have b := abs_val_le_max g'
        rw [w', show m1 + m2 = 2000 by omega, abs_mul, va0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2000 : ℤ)), posMax_eq] at b
        have b2 := (mul_le_mul_of_nonneg_left (le_neg_of_le_neg a2) (by positivity : (0 : ℝ) ≤ 2 ^ (2000 : ℤ))).trans b
        have b3 : (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) < 2 ^ (53 : ℤ) * 2 ^ (971 : ℤ) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        have b4 := b2.trans_lt b3
        rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero] at b4
        exact absurd ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 b4) (by norm_num)
    · rw [s2] at g' w'
      rw [abs_of_neg n2] at w'
      exact .inr (.inr ⟨g'.trans (inf n2), big w'⟩)
  · rw [s1] at g w
    rw [abs_of_neg n1] at w
    refine .inr (.inr ⟨?_, big (w.trans_le ?_)⟩)
    · rw [g, inf n1]; exact ninf_mul f2 (by rw [v2]; positivity)
    · have : (2 : ℝ) ^ m1 ≤ 2 ^ (m1 + m2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right this (neg_nonneg.2 a0.le)
      linarith only [this]

end Mathri.Special.BesselN.F64
