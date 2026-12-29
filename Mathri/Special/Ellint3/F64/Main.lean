/-
`hotF` and `coldF` of `Mathri.Special.Ellint3.F64.Shell` against `Π`: from the pair `main3` with the replaced and the scaled arguments through
the last rounding (`cold_ok`, `hot_ok`).
-/
module

public import Mathri.Special.Ellint3.F64.Shell
public import Mathri.Special.Ellint3.F64.Cold
import Mathri.Special.Ellint3.F64.Last
import Mathri.Special.F64.RootScale
import Mathri.Special.F64.EllMain
import Mathri.Complex.Sinh.F64.Last
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.PHR
import Mathri.Cos.F64.Lower
import Mathri.F64.Class
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.Special.RootFaithful (onGrid_scale_down onGrid_scale_up scale_exact)

set_option exponentiation.threshold 2000

variable {k n x : Binary64} {Q : QF} {b : Bool}

/-- What a branch gives: a number, and one near `Π`. -/
def Res (ν m X : ℝ) (y : Binary64) : Prop :=
  ExecFloat.Binary.isNaN y = false ∧ (1 - ν * sin X ^ 2 ≠ 0 →
    (ν ≤ 1 → CondClose y (incP ν m X) 0 0) ∧ CondClose y (incP ν m X) (gD ν m X) 0)

theorem Res.mk' {ν m X : ℝ} {y : Binary64} (h1 : ExecFloat.Binary.isNaN y = false)
    (h2 : 1 - ν * sin X ^ 2 ≠ 0 → (ν ≤ 1 → CondClose y (incP ν m X) 0 0) ∧ (1 < ν → CondClose y (incP ν m X) (gD ν m X) 0)) : Res ν m X y := by
  refine ⟨h1, fun hw => ⟨(h2 hw).1, ?_⟩⟩
  rcases le_or_gt ν 1 with t | t
  · exact ((h2 hw).1 t).mono le_rfl (gD_nn _ _ _) le_rfl
  · exact (h2 hw).2 t

theorem mul_num {s K : Binary64} (fs : Fin64 s) (fK : Fin64 K) : ExecFloat.Binary.isNaN (s * K) = false := by
  rcases Mathri.Complex.mul_ovf' fs fK with ⟨f, -⟩ | ⟨f, -⟩
  · exact not_nan_of_fin f
  · rw [f]; unfold infOf64; split <;> decide +kernel

/-- A double above 1. -/
theorem gt_one (fn : Fin64 n) (h : 1 < val n) : 1 + 1 / 2 ^ 52 ≤ val n := by
  have := (aw_gt fn (c := 0x3ff0000000000000#64) (by decide) c_one).2 (by rw [abs_of_pos (by linarith only [h])]; exact h)
  have e : wordAbs (0x3ff0000000000001#64).toNat = 1 + 1 / 2 ^ 52 := by unfold wordAbs; norm_num
  have g := mt (aw_lt fn (c := 0x3ff0000000000001#64) (by decide) e).2 (by
    rw [BitVec.lt_def] at this ⊢
    rw [show (0x3ff0000000000001#64).toNat = (0x3ff0000000000000#64).toNat + 1 from rfl]; omega)
  rwa [abs_of_pos (by linarith only [h]), not_lt] at g

/-- The arguments of `coldF`. -/
theorem dm_of (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (fn : Fin64 n) (fx : Fin64 x) (x0 : 1 / 2 ^ 26 ≤ val x)
    (hd : val x < π / 2 ∨ (val k < 1 ∧ val n ≠ 1)) (hw : 1 - val n * sin (val x) ^ 2 ≠ 0) : Dm (val n) (val k ^ 2) (val x) := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have ls := Mathri.Sin.d1_sin_lower (onGrid_val fx) (by rw [abs_of_pos xp]; exact x0) (Mathri.Sin.abs_val_lt_1024 fx)
  have lc := Mathri.Cos.d1_cos_lower (onGrid_val fx) (Mathri.Sin.abs_val_lt_1024 fx)
  refine ⟨⟨sq_nonneg _, pow_le_one₀ k0 k1, xp, fun t => ?_, fun t => ?_, ?_, ?_, hw⟩, le_trans (by norm_num) ls, ?_⟩
  · rw [t, abs_zero] at ls; exact absurd ls (not_le.2 (by positivity))
  · rw [t, abs_zero] at lc; exact absurd lc (not_le.2 (by positivity))
  · rcases le_or_gt (val n) 1 with t | t
    · exact .inl t
    · exact .inr (gt_one fn t)
  · rcases hd with h | ⟨h, h'⟩
    · exact .inl ⟨h, cos_60 fx xp h⟩
    · exact .inr ⟨pow_lt_one₀ k0 h two_ne_zero, h'⟩
  · rcases k1.lt_or_eq with t | t
    · right
      have a := lt_one_le fk (by rwa [abs_of_nonneg k0])
      rw [abs_of_nonneg k0] at a
      have := mul_le_mul_of_nonneg_left k1 k0
      rw [sq]; linarith only [a, this]
    · left; rw [t, one_pow]

/-- From the pair at scaled arguments to `Π`: `f` is the scale of the result, `E` that of the pair. -/
theorem to_last {P S V G D f E B : ℝ} (f0 : 0 < f) (E0 : 0 < E) (D0 : 0 ≤ D) (h : |P - E * S| ≤ E * ((4996 / 10000 * |S| + 49 / 100 * G) / 2 ^ 53))
    (hS : |f * S - V| ≤ 101 / 100 / 2 ^ 60 * D) (hG : f * G ≤ (1 + 1 / 2 ^ 59) * D) (hB : B = f / E) :
    |P - V / B| ≤ (4998 / 10000 * |V / B| + 998 / 1000 * D / B / 2) / 2 ^ 53 := by
  have B0 : 0 < B := by rw [hB]; positivity
  have e : P - V / B = (P * B - V) / B := by field_simp
  rw [e, abs_div, abs_div, abs_of_pos B0,
    show (4998 / 10000 * (|V| / B) + 998 / 1000 * D / B / 2) / 2 ^ 53 = (4998 / 10000 * |V| + 998 / 1000 * D / 2) / 2 ^ 53 / B by ring]
  refine div_le_div_of_nonneg_right ?_ B0.le
  have a := mul_le_mul_of_nonneg_right h B0.le
  rw [← abs_of_pos B0, ← abs_mul, abs_of_pos B0, sub_mul] at a
  have e1 : E * S * B = f * S := by rw [hB]; field_simp
  have e2 : E * ((4996 / 10000 * |S| + 49 / 100 * G) / 2 ^ 53) * B = (4996 / 10000 * |f * S| + 49 / 100 * (f * G)) / 2 ^ 53 := by
    rw [hB, abs_mul, abs_of_pos f0]; field_simp
  rw [e1, e2] at a
  have q := abs_sub_le (P * B) (f * S) V
  have r := abs_sub_abs_le_abs_sub (f * S) V
  have v := abs_nonneg V
  generalize |f * S| = s at *
  norm_num at a hS hG r ⊢; linarith only [a, hS, hG, q, r, v, D0]

/-- The same for `ν ≤ 1`. -/
theorem to_last' {P S V f E B c d : ℝ} (f0 : 0 < f) (E0 : 0 < E) (c0 : 0 ≤ c) (d0 : 0 < d) (hc : c * (1 + d) + 2 ^ 53 * d ≤ 4998 / 10000)
    (h : |P - E * S| ≤ c / 2 ^ 53 * (E * S)) (hS : |f * S - V| ≤ d * V) (hB : B = f / E) :
    |P - V / B| ≤ (4998 / 10000 * |V / B| + 0 / 2) / 2 ^ 53 := by
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 ≤ V := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hS) d0
  have e1 : E * S = f * S / B := by rw [hB]; field_simp
  have k1 : |E * S - V / B| ≤ d * (V / B) := by
    rw [e1, ← sub_div, abs_div, abs_of_pos B0, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hS B0.le
  have W0 : 0 ≤ V / B := by positivity
  generalize V / B = W at *
  generalize E * S = T at *
  rw [abs_of_nonneg W0, zero_div, add_zero, le_div_iff₀ (by positivity)]
  have q := abs_sub_le P T W
  have a := (abs_le.1 k1).2
  have a1 := mul_le_mul_of_nonneg_left (show T ≤ (1 + d) * W by linarith only [a]) c0
  have a2 := mul_le_mul_of_nonneg_right hc W0
  have h' : |P - T| * 2 ^ 53 ≤ c * T := by
    have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    rwa [show c / 2 ^ 53 * T * 2 ^ 53 = c * T by ring] at this
  have k2 := mul_le_mul_of_nonneg_right k1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
  have q2 := mul_le_mul_of_nonneg_right q (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
  linarith only [q2, h', k2, a1, a2]

/-! ## The arguments of `main3` -/

/-- `n'` is `ν` replaced (`i = 0`), or a large `ν` times `4^-i`. -/
structure Sc (n n' : Binary64) (i : ℕ) : Prop where
  f : Fin64 n'
  l : 1 / 2 ^ 80 ≤ |val n'|
  u : |val n'| ≤ 2 ^ 251
  one : val n' = 1 ↔ val n = 1
  top : |val n| ≤ 2 ^ 251 * (2 ^ i) ^ 2
  v : i = 0 ∧ νe n' = rn (val n) ∨ νe n' = val n * (1 / 2 ^ i) ^ 2 ∧ val n' = val n * (1 / 2 ^ i) ^ 2 ∧ 2 ^ 249 ≤ |val n| * (1 / 2 ^ i) ^ 2

theorem sc_zero (fn : Fin64 n) (h : |val n| < 2 ^ 251) : Sc n (n80 n) 0 := by
  obtain ⟨a, c, d, e, f, g⟩ := n80_ok fn
  refine ⟨a, c, ?_, d, by simpa using h.le, .inl ⟨rfl, e⟩⟩
  rcases le_or_gt 1 |val n| with t | t
  · rw [f t]; exact h.le
  · exact (g t).le.trans (by norm_num)

theorem fs_pos {ν t : ℝ} (t0 : 0 < t) : 0 < fs ν t := by unfold fs; split_ifs <;> positivity

theorem gD_low {ν m X : ℝ} (h : Dm ν m X) (n1 : 1 < ν) : X / (2 * ν) ≤ gD ν m X := by
  unfold gD
  have s := sin_sq_le_one X
  have s' := sq_nonneg (sin X)
  have hq : 0 < 1 - m * sin X ^ 2 := by
    have c := sq_pos_of_ne_zero h.rep.hc
    have := mul_le_mul_of_nonneg_right h.rep.m1 s'
    have := sin_sq_add_cos_sq X
    linarith only [c, this, ‹m * sin X ^ 2 ≤ _›]
  have D0 : 0 < dl m X := Real.sqrt_pos.2 hq
  have D1 : dl m X ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg h.rep.m0 s'])
  rw [abs_of_pos h.rep.X0]
  refine div_le_div_of_nonneg_left h.rep.X0.le (mul_pos (abs_pos.2 h.rep.hw) D0) ?_
  have a : |1 - ν * sin X ^ 2| ≤ 2 * ν := by
    have t := mul_le_mul_of_nonneg_left s (by linarith only [n1] : 0 ≤ ν)
    have t' := mul_nonneg (by linarith only [n1] : 0 ≤ ν) s'
    rw [abs_le]; constructor <;> linarith only [t, t', n1]
  exact (mul_le_of_le_one_right (abs_nonneg _) D1).trans a

/-- **The pair against `Π`**, both divided by the scale `B`. -/
theorem core (hQ : QFn Q) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (fn : Fin64 n) (fx : Fin64 x) (x0 : 1 / 2 ^ 26 ≤ val x)
    (hd : val x < π / 2 ∨ (val k < 1 ∧ val n ≠ 1)) {n' xs : Binary64} {i : ℕ} {e : ℤ} (A : Sc n n' i) (ft : Fin64 xs) (vt : val xs = 2 ^ e)
    (he : e = 0 ∧ val x ≤ 2 ^ 400 ∨ e = -600 ∧ 2 ^ 400 ≤ val x) :
    let o := main3 b Q (k40 k) n' x xs
    let B := fs (val n) (1 / 2 ^ i) / 2 ^ e
    let V := incP (val n) (val k ^ 2) (val x)
    let D := gD (val n) (val k ^ 2) (val x)
    (Fin64 o.1 ∧ Fin64 o.2 ∧ |val o.1| ≤ 2 ^ 900 ∧ |val o.2| ≤ 2 ^ 900) ∧ (1 - val n * sin (val x) ^ 2 ≠ 0 →
      (val n ≤ 1 → |val o.1 + val o.2 - V / B| ≤ (4998 / 10000 * |V / B| + 0 / 2) / 2 ^ 53 ∧ (2 ^ 400 ≤ val x → 1 / 2 ^ 740 ≤ |V / B|)) ∧
      (1 < val n → |val o.1 + val o.2 - V / B| ≤ (4998 / 10000 * |V / B| + 998 / 1000 * D / B / 2) / 2 ^ 53 ∧
        (2 ^ 400 ≤ val x → 1 / 2 ^ 1000 * B ≤ 1 / 1000 * D))) := by
  intro o B V D
  obtain ⟨gk, gk0, gk1, gk2, gm⟩ := k40_ok fk k0 k1
  have hd' : val x < π / 2 ∨ (val (k40 k) < 1 ∧ val n' ≠ 1) := hd.imp_right fun ⟨p, q⟩ => ⟨gk2.2 p, mt A.one.1 q⟩
  obtain ⟨F, M⟩ := main3_ok b hQ gk gk0 gk1 A.f A.l A.u fx x0 hd' ft vt he
  refine ⟨F, fun hw => ?_⟩
  have dm := dm_of fk k0 k1 fn fx x0 hd hw
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  have t0 : (0 : ℝ) < 1 / 2 ^ i := by positivity
  have t1 : (1 : ℝ) / 2 ^ i ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have f0 := fs_pos (ν := val n) t0
  have B0 : 0 < B := div_pos f0 E0
  rw [gm] at M
  have M := fun h => M h
  have low : ∀ {S : ℝ}, 0 ≤ S → |fs (val n) (1 / 2 ^ i) * S - V| ≤ 1 / 2 ^ 59 * V → 1 / 2 ^ 130 ≤ S → 2 ^ 400 ≤ val x → 1 / 2 ^ 740 ≤ |V / B| := by
    intro S S0 h hS hx
    have e6 : (1 : ℝ) / 2 ^ 600 ≤ 2 ^ e := by
      rcases he with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h, zpow_zero]; exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      · rw [h, zpow_neg, one_div]; norm_cast
    have V0 : 0 ≤ V := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) (by positivity)
    have a := (abs_le.1 h).2
    have b1 : fs (val n) (1 / 2 ^ i) * S / 2 ≤ V := by norm_num at a ⊢; linarith only [a, V0]
    have b2 : fs (val n) (1 / 2 ^ i) * S / 2 / B = 2 ^ e * S / 2 := by show _ / 2 / (_ / _) = _; field_simp
    have b3 := div_le_div_of_nonneg_right b1 B0.le
    rw [b2] at b3
    rw [abs_of_nonneg (div_nonneg V0 B0.le)]
    have b4 := mul_le_mul e6 hS (by positivity) E0.le
    exact le_trans (by norm_num) ((div_le_div_of_nonneg_right b4 zero_le_two).trans b3)
  have x9 : 2 ^ 400 ≤ val x → π / 2 ≤ val x := fun t => le_trans (by linarith only [pi_le_four]) ((by norm_num : (2 : ℝ) ≤ 2 ^ 400).trans t)
  have bot : 1 < val n → 2 ^ 400 ≤ val x → 1 / 2 ^ 1000 * B ≤ 1 / 1000 * D := by
    intro n1 hx
    have np : 0 < val n := by linarith only [n1]
    have g := gD_low dm n1
    have e6 : 1 / (2 : ℝ) ^ e ≤ 2 ^ 600 := by
      rcases he with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h, zpow_zero, div_one]; exact one_le_pow₀ (by norm_num)
      · rw [h, zpow_neg, one_div, inv_inv]; norm_cast
    have ef : fs (val n) (1 / 2 ^ i) = (1 / 2 ^ i) ^ 2 := ite_eq_left np
    have eB : B = (1 / 2 ^ i) ^ 2 * (1 / 2 ^ e) := by show fs _ _ / _ = _; rw [ef]; ring
    have top := A.top
    rw [abs_of_pos np] at top
    have a1 : B ≤ (1 / 2 ^ i) ^ 2 * 2 ^ 600 := by rw [eB]; exact mul_le_mul_of_nonneg_left e6 (by positivity)
    have a2 : 2 ^ 400 * (1 / 2 ^ i) ^ 2 / 2 ^ 252 ≤ val x / (2 * val n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have c1 := mul_le_mul_of_nonneg_left top (show 0 ≤ 2 ^ 400 * (1 / 2 ^ i) ^ 2 * 2 by positivity)
      have c2 : (2 : ℝ) ^ 400 * (1 / 2 ^ i) ^ 2 * 2 * (2 ^ 251 * (2 ^ i) ^ 2) = 2 ^ 400 * 2 ^ 252 := by
        have : (2 : ℝ) ^ i ≠ 0 := by positivity
        field_simp
      have c3 := mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ 2 ^ 252 by positivity)
      linarith only [c1, c2, c3]
    have tp : 0 < ((1 : ℝ) / 2 ^ i) ^ 2 := by positivity
    generalize ((1 : ℝ) / 2 ^ i) ^ 2 = T at *
    have a3 := a2.trans g
    have a4 : 1 / 2 ^ 1000 * (T * 2 ^ 600) ≤ 1 / 1000 * (2 ^ 400 * T / 2 ^ 252) := by
      rw [show 1 / 2 ^ 1000 * (T * 2 ^ 600) = 1 / 2 ^ 400 * T by norm_num; ring, show 1 / 1000 * (2 ^ 400 * T / 2 ^ 252) = 2 ^ 148 / 1000 * T by norm_num; ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) tp.le
    exact (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (a4.trans (mul_le_mul_of_nonneg_left a3 (by norm_num)))
  rcases A.v with ⟨rfl, v⟩ | ⟨v, v', big⟩
  · have f1 : fs (val n) (1 / 2 ^ 0) = 1 := by unfold fs; norm_num
    obtain ⟨w, l, g⟩ := cold_one dm
    rw [v] at M
    obtain ⟨m1, m2⟩ := M w
    refine ⟨fun h => ?_, fun h => ⟨?_, bot h⟩⟩
    · have r1 : rn (val n) < 1 := by
        unfold rn; split_ifs with c c'
        · norm_num
        · norm_num
        · exact lt_of_le_of_ne h c'
      obtain ⟨s0, s1, -, s3⟩ := m1 r1
      have l' : |fs (val n) (1 / 2 ^ 0) * incP (rn (val n)) (rm (val k ^ 2)) (val x) - V| ≤ 1 / 2 ^ 70 * V := by rw [f1, one_mul]; exact l h
      have V0 : 0 ≤ V := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans l') (by positivity)
      exact ⟨to_last' f0 E0 (by norm_num) (by norm_num) (by norm_num) s1 l' rfl,
        fun t => low s0 (l'.trans (mul_le_mul_of_nonneg_right (by norm_num) V0)) (s3 (x9 t)) t⟩
    · have r1 : 1 < rn (val n) := by
        unfold rn
        rw [ite_eq_right (not_lt.2 (le_trans (by norm_num : (1 : ℝ) / 2 ^ 80 ≤ 1) (h.le.trans (le_abs_self _)))), ite_eq_right h.ne']; exact h
      obtain ⟨g1, g2⟩ := g h
      exact to_last f0 E0 (gD_nn _ _ _) (m2 r1) (by rw [f1, one_mul]; exact g1) (by rw [f1, one_mul]; exact g2) rfl
  · obtain ⟨w, l, g⟩ := cold_big dm t0 t1 big
    rw [v] at M
    obtain ⟨m1, m2⟩ := M w
    have tp := pow_pos t0 2
    refine ⟨fun h => ?_, fun h => ⟨?_, bot h⟩⟩
    · have n0 : val n ≤ 0 := by
        by_contra c
        rw [abs_of_pos (not_le.1 c)] at big
        have := (mul_le_mul_of_nonneg_right h tp.le).trans (mul_le_of_le_one_right zero_le_one (pow_le_one₀ t0.le t1))
        exact absurd (big.trans this) (by norm_num)
      rw [abs_of_nonpos n0, neg_mul] at big
      have r1 : val n * (1 / 2 ^ i) ^ 2 < 1 := lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg n0 tp.le) one_pos
      obtain ⟨s0, -, s2, s3⟩ := m1 r1
      have l' := l h
      have s2' := s2 (by rw [v']; norm_num at big ⊢; linarith only [big])
      exact ⟨to_last' f0 E0 (by norm_num) (by norm_num) (by norm_num) s2' l' rfl, fun t => low s0 l' (s3 (x9 t)) t⟩
    · rw [abs_of_pos (by linarith only [h])] at big
      obtain ⟨g1, g2⟩ := g h
      exact to_last f0 E0 (gD_nn _ _ _) (m2 (lt_of_lt_of_le (by norm_num) big)) g1 g2 rfl

/-- The last addition is finite. -/
theorem sum_fin {o : Pair} (F : Fin64 o.1 ∧ Fin64 o.2 ∧ |val o.1| ≤ 2 ^ 900 ∧ |val o.2| ≤ 2 ^ 900) :
    Fin64 (o.1 + o.2) ∧ val (o.1 + o.2) = Model.roundAt fmt (val o.1 + val o.2) := by
  have f := add_fin F.1 F.2.1 (by
    refine (abs_add_le _ _).trans ((add_le_add F.2.2.1 F.2.2.2).trans ?_)
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]; norm_num)
  exact ⟨f, add_val f⟩

/-- **The usual arguments.** -/
theorem hot_ok (hQ : QFn Q) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1) (fn : Fin64 n) (n2 : |val n| < 2 ^ 251) (n1 : val n ≠ 1) (fx : Fin64 x)
    (x0 : 1 / 2 ^ 26 ≤ val x) (x1 : val x < 2 ^ 400) : Res (val n) (val k ^ 2) (val x) (hotF b Q k n x) := by
  obtain ⟨ft, vt⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨F, M⟩ := core (b := b) hQ fk k0 k1.le fn fx x0 (.inr ⟨k1, n1⟩) (sc_zero fn n2) ft (e := 0) (by rw [vt]; norm_num) (.inl ⟨rfl, x1.le⟩)
  obtain ⟨f, v⟩ := sum_fin F
  have f1 : fs (val n) (1 / 2 ^ 0) / 2 ^ (0 : ℤ) = 1 := by unfold fs; norm_num
  rw [f1] at M
  have fin : ∀ {g V : ℝ}, 0 ≤ g → |val (main3 b Q (k40 k) (n80 n) x (d64 0x3ff0000000000000)).1 + val (main3 b Q (k40 k) (n80 n) x (d64 0x3ff0000000000000)).2 - V| ≤
      (4998 / 10000 * |V| + g / 2) / 2 ^ 53 → CondClose (hotF b Q k n x) V g 0 := by
    intro g V g0 h
    refine .inl ⟨f, ?_⟩
    have := last_add g0 h
    rw [← v] at this
    rw [zpow_zero, one_mul, show (2 : ℝ) ^ (-53 : ℤ) * g = g / 2 ^ 53 by rw [zpow_neg]; norm_num; ring]
    exact this
  refine .mk' (not_nan_of_fin f) fun hw => ⟨fun h => fin le_rfl ?_, fun h => (fin (g := 998 / 1000 * gD (val n) (val k ^ 2) (val x)) ?_ ?_).mono ?_ ?_ le_rfl⟩
  · have := ((M hw).1 h).1; rwa [div_one] at this
  · exact mul_nonneg (by norm_num) (gD_nn _ _ _)
  · have := ((M hw).2 h).1; rwa [div_one, div_one] at this
  · exact mul_nonneg (by norm_num) (gD_nn _ _ _)
  · have := gD_nn (val n) (val k ^ 2) (val x); linarith only [this]

theorem zp1 (i : ℕ) : (2 : ℝ) ^ (-(i : ℤ)) = 1 / 2 ^ i := by rw [zpow_neg, zpow_natCast, one_div]
theorem zp2 (i : ℕ) : (2 : ℝ) ^ (-((2 * i : ℕ) : ℤ)) = (1 / 2 ^ i) ^ 2 := by rw [zp1, div_pow, one_pow, ← pow_mul, mul_comm i 2]

/-- `coldF`'s scale of `ν`. -/
theorem sc_cold (fn : Fin64 n) : ∃ i : ℕ, i ≤ 387 ∧ (if aw n < 0x4fa0000000000000#64 then 0#64 else (xf n - 1272#64) >>> 1).toNat = i ∧
    Sc n (n80 n * xp (1023#64 - ((if aw n < 0x4fa0000000000000#64 then 0#64 else (xf n - 1272#64) >>> 1) <<< 1))) i := by
  by_cases c : aw n < 0x4fa0000000000000#64
  · have h := (aw_lt fn (by decide) c_251).1 c
    have S := sc_zero fn h
    refine ⟨0, by norm_num, by rw [ite_eq_left c]; rfl, ?_⟩
    rw [ite_eq_left c]
    obtain ⟨fK, vK⟩ := xp_ok (e := 1023#64 - (0#64 <<< 1)) (by decide) (by decide)
    have vK' : val (xp (1023#64 - (0#64 <<< 1))) = 2 ^ (0 : ℤ) := vK
    obtain ⟨f, v⟩ := scale_exact S.f fK vK' (by rw [zpow_zero, mul_one]; exact onGrid_val S.f)
      (by rw [zpow_zero, mul_one]; exact S.u.trans (by rw [show (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 from zpow_natCast 2 1000]; norm_num))
    rw [zpow_zero, mul_one] at v
    have eν : νe (n80 n * xp (1023#64 - (0#64 <<< 1))) = νe (n80 n) := by unfold νe; rw [v]
    exact ⟨f, by rw [v]; exact S.l, by rw [v]; exact S.u, by rw [v]; exact S.one, S.top, by rw [eν, v]; exact S.v⟩
  · have h := not_lt.1 (mt (aw_lt fn (by decide) c_251).2 c)
    obtain ⟨x1, x2, x3, x4⟩ := xf_ok fn (le_trans (by norm_num) h)
    rw [ite_eq_right c]
    have ha : 251 < ((xf n).toNat : ℤ) - 1022 := by
      have := h.trans_lt x4
      rw [show (2 : ℝ) ^ 251 = 2 ^ (251 : ℤ) from (zpow_natCast 2 251).symm] at this
      exact (zpow_lt_zpow_iff_right₀ one_lt_two).1 this
    obtain ⟨E, hE⟩ : ∃ E, (xf n).toNat = E := ⟨_, rfl⟩
    rw [hE] at x1 x2 x3 x4 ha
    have t : ((xf n - 1272#64) >>> 1).toNat = (E - 1272) / 2 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, hE, Nat.shiftRight_eq_div_pow, show (1272#64).toNat = 1272 by norm_num]
      omega
    obtain ⟨i, hi⟩ : ∃ i, (E - 1272) / 2 = i := ⟨_, rfl⟩
    rw [hi] at t
    have b1 : 1 ≤ 1023 - 2 * i ∧ 1023 - 2 * i ≤ 2046 ∧ ((1023 - 2 * i : ℕ) : ℤ) - 1023 = -(2 * i : ℤ) ∧ i ≤ 387 := by clear t; omega
    have b2 : (E : ℤ) - 1022 + -(2 * i : ℤ) ≤ 251 ∧ (249 : ℤ) ≤ E - 1023 + -(2 * i : ℤ) ∧ -1022 ≤ (E : ℤ) - 1023 + -(2 * i : ℤ) := by clear t; omega
    have t2 : (1023#64 - (((xf n - 1272#64) >>> 1) <<< 1)).toNat = 1023 - 2 * i := by
      rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, t, Nat.shiftLeft_eq, show (1023#64).toNat = 1023 by norm_num]
      omega
    obtain ⟨fK, vK⟩ := xp_ok (e := 1023#64 - (((xf n - 1272#64) >>> 1) <<< 1)) (by rw [t2]; exact b1.1) (by rw [t2]; exact b1.2.1)
    rw [t2, b1.2.2.1] at vK
    have ep : (2 : ℝ) ^ (-(2 * i : ℤ)) = (1 / 2 ^ i) ^ 2 := by rw [← zp2]; push_cast; rfl
    have hn : n80 n = n := (n80_ok fn).2.2.2.2.1 (le_trans (by norm_num) h)
    have up : |val n| * (1 / 2 ^ i) ^ 2 ≤ 2 ^ 251 := by
      rw [← ep, show (2 : ℝ) ^ 251 = 2 ^ (251 : ℤ) from (zpow_natCast 2 251).symm]
      refine (mul_le_mul_of_nonneg_right x4.le (by positivity)).trans ?_
      rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two b2.1
    have lo : 2 ^ 249 ≤ |val n| * (1 / 2 ^ i) ^ 2 := by
      rw [← ep, show (2 : ℝ) ^ 249 = 2 ^ (249 : ℤ) from (zpow_natCast 2 249).symm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right x3 (by positivity))
      rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two b2.2.1
    have ab : |val n * (1 / 2 ^ i) ^ 2| = |val n| * (1 / 2 ^ i) ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg (1 / 2 ^ i : ℝ))]
    obtain ⟨f, v⟩ := scale_exact fn fK vK (onGrid_scale_down (onGrid_val fn) x3 b2.2.2)
      (by rw [ep, ab]; exact up.trans (by rw [show (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 from zpow_natCast 2 1000]; norm_num))
    rw [ep] at v
    refine ⟨i, b1.2.2.2, t, ?_⟩
    rw [hn]
    have no : val n * (1 / 2 ^ i) ^ 2 ≠ 1 := fun h => by rw [← ab, h, abs_one] at lo; exact absurd lo (by norm_num)
    refine ⟨f, by rw [v, ab]; exact le_trans (by norm_num) lo, by rw [v, ab]; exact up, ?_, ?_, .inr ⟨?_, v, lo⟩⟩
    · rw [v]; exact ⟨fun h => absurd h no, fun h' => by rw [h', abs_one] at h; exact absurd h (by norm_num)⟩
    · have := mul_le_mul_of_nonneg_right up (show (0 : ℝ) ≤ (2 ^ i) ^ 2 by positivity)
      rwa [mul_assoc, ← mul_pow, one_div_mul_cancel (by positivity), one_pow, mul_one] at this
    · unfold νe; rw [v, ite_eq_right no]

/-- **Large arguments, `k = 1` and `ν = 1`.** -/
theorem cold_ok (hQ : QFn Q) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (fn : Fin64 n) (fx : Fin64 x) (x0 : 1 / 2 ^ 26 ≤ val x)
    (hd : val x < π / 2 ∨ (val k < 1 ∧ val n ≠ 1)) : Res (val n) (val k ^ 2) (val x) (coldF b Q k n x) := by
  have xp0 : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨i, i1, t, A⟩ := sc_cold fn
  obtain ⟨e, he, het⟩ : ∃ e : ℕ, (e = 0 ∧ val x ≤ 2 ^ 400 ∨ e = 600 ∧ 2 ^ 400 ≤ val x) ∧
      (if aw x < 0x58f0000000000000#64 then 0#64 else 600#64) = BitVec.ofNat 64 e := by
    have h := aw_lt fx (c := 0x58f0000000000000#64) (by decide) c_400
    rw [abs_of_pos xp0] at h
    by_cases c : aw x < 0x58f0000000000000#64
    · exact ⟨0, .inl ⟨rfl, (h.1 c).le⟩, ite_eq_left c⟩
    · exact ⟨600, .inr ⟨rfl, not_lt.1 (mt h.2 c)⟩, ite_eq_right c⟩
  unfold coldF
  dsimp only
  rw [het]
  generalize (if aw n < 0x4fa0000000000000#64 then 0#64 else (xf n - 1272#64) >>> 1) = j at t A ⊢
  have e6 : e ≤ 600 := by omega
  have ee : (BitVec.ofNat 64 e).toNat = e := by rw [BitVec.toNat_ofNat]; omega
  have b1 : 1 ≤ 1023 - e ∧ 1023 - e ≤ 2046 ∧ ((1023 - e : ℕ) : ℤ) - 1023 = -(e : ℤ) := by clear ee; omega
  have tx : (1023#64 - BitVec.ofNat 64 e).toNat = 1023 - e := by
    rw [BitVec.toNat_sub, ee, show (1023#64).toNat = 1023 by norm_num]; omega
  obtain ⟨ft, vt⟩ := xp_ok (e := 1023#64 - BitVec.ofNat 64 e) (by rw [tx]; exact b1.1) (by rw [tx]; exact b1.2.1)
  rw [tx, b1.2.2] at vt
  obtain ⟨F, M⟩ := core (b := b) hQ fk k0 k1 fn fx x0 hd A ft vt (he.imp (fun h => ⟨by rw [h.1]; rfl, h.2⟩) fun h => ⟨by rw [h.1]; rfl, h.2⟩)
  obtain ⟨f, v⟩ := sum_fin F
  generalize main3 b Q (k40 k) _ x _ = o at F M f v ⊢
  obtain ⟨q, q1, q2, q3⟩ : ∃ q : ℕ, (if d64 0 < n then j <<< 1 else j).toNat = q ∧ q ≤ 774 ∧ fs (val n) (1 / 2 ^ i) = 2 ^ (-(q : ℤ)) := by
    obtain ⟨z, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    by_cases c : d64 0 < n
    · have c' := (lt_iff z fn).1 c
      rw [vz, Rat.cast_zero] at c'
      refine ⟨2 * i, ?_, by omega, ?_⟩
      · rw [ite_eq_left c, BitVec.toNat_shiftLeft, t, Nat.shiftLeft_eq]; omega
      · rw [fs, ite_eq_left c', zp2]
    · have c' := mt (lt_iff z fn).2 c
      rw [vz, Rat.cast_zero] at c'
      refine ⟨i, by rw [ite_eq_right c, t], by omega, ?_⟩
      rw [fs, ite_eq_right c', zp1]
  generalize (if d64 0 < n then j <<< 1 else j) = w at q1 ⊢
  have b2 : 1 ≤ 1023 + e - q ∧ 1023 + e - q ≤ 2046 ∧ ((1023 + e - q : ℕ) : ℤ) - 1023 = (e : ℤ) - q := by clear ee tx q1; omega
  have tK : (1023#64 + BitVec.ofNat 64 e - w).toNat = 1023 + e - q := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, ee, q1, show (1023#64).toNat = 1023 by norm_num]; omega
  obtain ⟨fK, vK⟩ := xp_ok (e := 1023#64 + BitVec.ofNat 64 e - w) (by rw [tK]; exact b2.1) (by rw [tK]; exact b2.2.1)
  rw [tK, b2.2.2] at vK
  have eB : fs (val n) (1 / 2 ^ i) / 2 ^ (-(e : ℤ)) = 2 ^ ((e : ℤ) - q) := by
    rw [q3, ← zpow_sub₀ two_ne_zero, neg_sub_neg]
  rw [eB] at M
  have B0 : (0 : ℝ) < 2 ^ ((e : ℤ) - q) := by positivity
  have big : ¬(e : ℤ) - q ≤ 0 → 2 ^ 400 ≤ val x := fun h => by
    rcases he with ⟨h', -⟩ | ⟨-, h'⟩
    · omega
    · exact h'
  refine .mk' (mul_num f fK) fun hw => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨m1, m2⟩ := (M hw).1 h
    have := last_ok (D := 0) f v fK vK le_rfl m1 (by rw [zero_mul]) (by
      by_cases c : (e : ℤ) - q ≤ 0
      · exact .inl c
      · refine .inr (.inl (le_trans ?_ (m2 (big c))))
        rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 from zpow_natCast 2 1022]; norm_num)
    rwa [div_mul_cancel₀ _ B0.ne'] at this
  · obtain ⟨m1, m2⟩ := (M hw).2 h
    have G := gD_nn (val n) (val k ^ 2) (val x)
    have := last_ok (D := gD (val n) (val k ^ 2) (val x)) f v fK vK (div_nonneg (mul_nonneg (by norm_num) G) B0.le) m1
      (by rw [div_mul_cancel₀ _ B0.ne']; linarith only [G]) (by
      by_cases c : (e : ℤ) - q ≤ 0
      · exact .inl c
      · refine .inr (.inr ?_)
        rw [add_mul, div_mul_cancel₀ _ B0.ne']
        linarith only [m2 (big c), G])
    rwa [div_mul_cancel₀ _ B0.ne'] at this

end Mathri.Special.Ellint3.F64
