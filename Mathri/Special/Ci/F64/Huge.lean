/-
`Ci(a)` for `a ≥ 2^59` (docs/ci.md): `sin(a)/a` by the kernel of `sinc` (`Mathri.Special.Sinc.F64.sdKF`), scaled from `2^400` on
(`huge_spec`); and the last rounding near a zero of `Ci` (`rn_abs`).
-/
module

public import Mathri.Special.Sinc.F64.Fn
public import Mathri.Special.Ci.Spec
import Mathri.Special.Ci.F64.HugeReal
import Mathri.Special.F64.ScaleBack
import Mathri.F64.Word
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Ci.F64

-- `sin` and the quotient without FMA: one program serves both kinds of targets
attribute [local instance] Mathri.F64.FmaChoice.no

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.Sinc Mathri.Special.Sinc.F64 Mathri.Special.SinInt Mathri.Special.F64
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Sin

set_option exponentiation.threshold 3000

/-- **The last rounding** of a value with a relative and an absolute error `δ`. -/
theorem rn_abs {v w δ : ℝ} (h : |w - v| ≤ 1 / 2 ^ 55 * |v| + δ) : |Model.roundAt fmt w - v| ≤ max (ulp v) (7 * δ + 1 / 2 ^ 199) := by
  have hu := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have v0 := abs_nonneg v
  rcases le_or_gt δ (ulp v / 4) with h1 | h1
  · exact (faithful (h.trans (by linarith only [h1, hu]))).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have e := rn_err w
    have b := abs_le_of_sub h
    have t := abs_add_le (Model.roundAt fmt w - w) (w - v)
    rw [sub_add_sub_cancel] at t
    norm_num at t e b h h1 hu ⊢; linarith only [t, e, b, h, h1, hu, v0]

/-- The last rounding of a value with an absolute error `δ`. -/
theorem rn_abs' {v w δ : ℝ} (h : |w - v| ≤ δ) : |Model.roundAt fmt w - v| ≤ max (ulp v) (4 * δ * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 199) := by
  have hu := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have v0 := abs_nonneg v
  have d0 := (abs_nonneg _).trans h
  rcases le_or_gt δ (ulp v / 2) with h1 | h1
  · exact (faithful (h.trans h1)).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have e := rn_err w
    have b := abs_le_of_sub h
    have t := abs_add_le (Model.roundAt fmt w - w) (w - v)
    rw [sub_add_sub_cancel] at t
    norm_num at t e b h h1 hu ⊢; linarith only [t, e, b, h, h1, hu, v0, d0]

private theorem rn_neg (v : ℝ) : Model.roundAt fmt (-v) = -Model.roundAt fmt v := Model.roundAt_neg fmt v

/-- `round_back` for both signs. -/
private theorem back {V z : ℝ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |V|) (h2 : |z - V| ≤ 3 / 2 ^ 56 * |V|) :
    |Model.roundAt fmt (Model.roundAt fmt z * 2 ^ (-640 : ℤ)) - V * 2 ^ (-640 : ℤ)| ≤ ulp (V * 2 ^ (-640 : ℤ)) := by
  rcases le_total 0 V with h | h
  · rw [abs_of_nonneg h] at h1 h2; exact round_back h1 h2
  · rw [abs_of_nonpos h] at h1 h2
    have := round_back (k := -640) h1 (z := -z) (by rwa [show -z - -V = -(z - V) by ring, abs_neg])
    rwa [rn_neg, neg_mul, neg_mul, rn_neg, ulp_neg, show ∀ x y : ℝ, -x - -y = -(x - y) from fun x y => by ring, abs_neg] at this

/-- **`Ci(a)` for `a ≥ 2^59`.** -/
theorem huge_spec {x : Binary64} (hx : Fin64 x) (h : 2 ^ 59 ≤ val x) :
    Fin64 (sdKF (bits64 x &&& 0x7fffffffffffffff#64)) ∧
      |val (sdKF (bits64 x &&& 0x7fffffffffffffff#64)) - ciR (val x)| ≤ tol64 (val x) := by
  have a0 : 0 < val x := lt_of_lt_of_le (by positivity) h
  have ax : |val x| = val x := abs_of_pos a0
  have hn := word_normal (x := x) (by rw [ax]; exact le_trans (by norm_num) h)
  obtain ⟨fa, -, e1, e3⟩ := sp64_abs hx hn
  rw [← e3, ax] at e1
  have eC : (0x58f0000000000000#64).toNat = 0x58f0000000000000 := rfl
  have eW : wordAbs 0x58f0000000000000 = 2 ^ 400 := by
    unfold wordAbs
    rw [show ((2 ^ 52 + 0x58f0000000000000 % 2 ^ 52 : ℕ) : ℝ) = 2 ^ 52 by norm_num,
      show (((0x58f0000000000000 / 2 ^ 52 : ℕ) : ℤ) - 1075) = 348 by norm_num]
    norm_num
  have wl := (word_cmp hx (c := 0x58f0000000000000) (by norm_num)).1
  have wg := word_ge hx (c := 0x58f0000000000000) (by norm_num)
  rw [eW, ax] at wl wg
  unfold sdKF
  dsimp only
  generalize d64 (bits64 x &&& 0x7fffffffffffffff#64).toNat = a at *
  rw [word64_abs_toNat, eC]
  obtain ⟨f1, f2, h1, h2, h3⟩ := sinAPC_spec fa (by rw [e1]; exact le_trans (by norm_num) h)
  replace h1 := h1.trans (mul_le_mul_of_nonneg_right (by norm_num : (41 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 57) (abs_nonneg _))
  replace h2 := h2.trans (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 10 ≤ 1 / 2 ^ 9) (abs_nonneg _))
  have hc := ci_huge a0
  have hS1 := Real.abs_sin_le_one (val a)
  have hS : 1 / 2 ^ 64 ≤ |Real.sin (val a)| := le_trans (by norm_num) h3
  have hS2 : |Real.sin (val a)| ≤ 2 ^ 10 := hS1.trans (by norm_num)
  rw [e1] at hS hS1 hS2 h1 h2 h3
  generalize Real.sin (val x) = R at *
  have q0 : 0 < 1 / val x := by positivity
  have q1 : 1 / val x ≤ 1 / 2 ^ 59 := one_div_le_one_div_of_le (by positivity) h
  have eR : |R / val x| = |R| * (1 / val x) := by rw [abs_div, ax, div_eq_mul_one_div]
  have e2 : 2 / val x ^ 2 = 2 * (1 / val x * (1 / val x)) := by field_simp
  rw [e2] at hc
  -- from `2^120` on, `sin(x)/x` is `Ci(x)` relatively
  have big : 2 ^ 120 ≤ val x → |R / val x - ciR (val x)| ≤ 1 / 2 ^ 57 * |ciR (val x)| ∧ 1 / 2 ^ 62 * (1 / val x) ≤ |ciR (val x)| := by
    intro hb
    have q2 : 1 / val x ≤ 1 / 2 ^ 120 := one_div_le_one_div_of_le (by positivity) hb
    have k1 : 1 / val x * (1 / val x) ≤ 1 / 2 ^ 120 * (1 / val x) := mul_le_mul_of_nonneg_right q2 q0.le
    have k2 : 1 / 2 ^ 61 * (1 / val x) ≤ |R| * (1 / val x) := mul_le_mul_of_nonneg_right h3 q0.le
    have k3 := abs_sub_abs_le_abs_sub (R / val x) (ciR (val x))
    rw [abs_sub_comm] at hc
    rw [eR] at k3
    generalize R / val x = V at *
    generalize 1 / val x = q at *
    constructor <;> norm_num at k1 k2 k3 hc ⊢ <;> linarith only [k1, k2, k3, hc, q0]
  split_ifs with hw
  · have hlt := wl hw
    obtain ⟨f, z, ez, hz⟩ := dqPair_spec f1 f2 fa (S := R) hS hS2 h1 h2 (by rw [e1]; exact le_trans (by norm_num) h) (by rw [e1]; exact hlt.le)
    refine ⟨f, ?_⟩
    rw [ez]
    rw [e1] at hz
    unfold tol64
    have t := abs_add_le (z - R / val x) (R / val x - ciR (val x))
    rw [sub_add_sub_cancel] at t
    by_cases hb : 2 ^ 120 ≤ val x
    · rw [ite_eq_right (fun h => absurd h.2 (not_lt.2 hb))]
      obtain ⟨b1, -⟩ := big hb
      have b2 := abs_le_of_sub b1
      refine faithful ?_
      have hu := ulp_ge (ciR (val x))
      have c0 := abs_nonneg (ciR (val x))
      norm_num at t hz b1 b2 hu ⊢; linarith only [t, hz, b1, b2, hu, c0]
    · rw [ite_eq_left ⟨le_trans (by norm_num) h, not_le.1 hb⟩]
      have k1 : 1 / val x * (1 / val x) ≤ 1 / 2 ^ 59 * (1 / val x) := mul_le_mul_of_nonneg_right q1 q0.le
      rw [abs_sub_comm] at hc
      have b2 := abs_le_of_sub hc
      have b3 : 1 / 2 ^ 120 ≤ 1 / val x := one_div_le_one_div_of_le a0 (not_le.1 hb).le
      refine (rn_abs (δ := 1 / 2 ^ 58 * (1 + 1 / 2 ^ 50) * (1 / val x)) ?_).trans (max_le_max le_rfl ?_)
      · generalize R / val x = V at *
        generalize 1 / val x = q at *
        norm_num at t hz hc k1 b2 ⊢; linarith only [t, hz, hc, k1, b2, q0]
      · rw [div_eq_mul_one_div (1 / 2 ^ 55 : ℝ)]
        generalize 1 / val x = q at *
        norm_num at b3 ⊢; linarith only [b3, q0]
  · have hge := wg hw
    have hb : 2 ^ 120 ≤ val x := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hge
    unfold tol64
    rw [ite_eq_right (fun h => absurd h.2 (not_lt.2 hb))]
    obtain ⟨b1, b4⟩ := big hb
    obtain ⟨fk, ek⟩ := of_decodes (w := wScale) (q := 1 / 2 ^ 640) (by decide +kernel)
    push_cast at ek
    have ek' : val (d64 wScale) = 2 ^ (-640 : ℤ) := by rw [ek, zpow_neg, one_div]; norm_cast
    have hκ := two_zpow_pos (-640)
    have aM : val x < 2 ^ (1024 : ℤ) := (le_abs_self _).trans_lt (Mathri.Sin.abs_val_lt_1024 hx)
    have dM : val x * 2 ^ (-640 : ℤ) < 2 ^ 400 := by
      calc val x * 2 ^ (-640 : ℤ) < 2 ^ (1024 : ℤ) * 2 ^ (-640 : ℤ) := by gcongr
        _ = 2 ^ (384 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ 2 ^ (400 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 2 ^ 400 := by norm_cast
    have dm : 1 / 2 ^ 240 ≤ val x * 2 ^ (-640 : ℤ) := by
      calc (1 : ℝ) / 2 ^ 240 = 2 ^ 400 * 2 ^ (-640 : ℤ) := by
            rw [← zpow_natCast 2 400, ← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ val x * 2 ^ (-640 : ℤ) := by gcongr
    have fd : Fin64 (a * d64 wScale) := mul_fin fa fk (by
      rw [ek', e1, abs_of_pos (mul_pos a0 hκ)]
      exact dM.le.trans ((pow_le_pow_right₀ (by norm_num) (by norm_num : 400 ≤ 1023)).trans (le_of_eq (by norm_cast))))
    have vd : val (a * d64 wScale) = val x * 2 ^ (-640 : ℤ) := by
      rw [mul_exact fd ?_, ek', e1]
      rw [ek']
      obtain ⟨m, e, hv, hm, -⟩ := onGrid_val fa
      refine ⟨m, e + -640, by rw [hv, zpow_add₀ (by norm_num)]; ring, hm, ?_⟩
      by_contra hcc
      have k2 : |(m : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hm.le
      have k3 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have k4 : val a ≤ 2 ^ 53 := by
        rw [hv]
        calc (m : ℝ) * 2 ^ e ≤ |(m : ℝ)| * 2 ^ e := by gcongr; exact le_abs_self _
          _ ≤ 2 ^ 53 * 1 := by gcongr
          _ = 2 ^ 53 := by ring
      have k5 : (2 : ℝ) ^ 53 < 2 ^ 400 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
      rw [e1] at k4
      linarith only [hge, k4, k5]
    obtain ⟨f, z, ez, hz⟩ := dqPair_spec f1 f2 fd (S := R) hS hS2 h1 h2 (by rw [vd]; exact dm) (by rw [vd]; exact dM.le)
    set y := dqPair (sinAPC a).1 (sinAPC a).2 (a * d64 wScale)
    have fy : Fin64 (y * d64 wScale) := mul_fin f fk (by
      have k1 := Mathri.Sin.abs_val_lt_1024 f
      rw [ek', abs_mul, abs_of_pos hκ]
      calc |val y| * 2 ^ (-640 : ℤ) ≤ 2 ^ (1024 : ℤ) * 2 ^ (-640 : ℤ) := by gcongr
        _ = 2 ^ (384 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    refine ⟨fy, ?_⟩
    have hκ2 : (0 : ℝ) < 2 ^ (640 : ℤ) := two_zpow_pos 640
    have hk1 : (2 : ℝ) ^ (640 : ℤ) * 2 ^ (-640 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; norm_num
    have eV : ciR (val x) = ciR (val x) * 2 ^ (640 : ℤ) * 2 ^ (-640 : ℤ) := by rw [mul_assoc, hk1, mul_one]
    have eQ : R / val (a * d64 wScale) = R / val x * 2 ^ (640 : ℤ) := by
      rw [vd, div_eq_iff (mul_pos a0 hκ).ne', show R / val x * 2 ^ (640 : ℤ) * (val x * 2 ^ (-640 : ℤ)) =
        R / val x * val x * (2 ^ (640 : ℤ) * 2 ^ (-640 : ℤ)) by ring, hk1, mul_one, div_mul_cancel₀ _ a0.ne']
    rw [mul_val fy, ek', ez, eV]
    refine back ?_ ?_
    · rw [abs_mul, abs_of_pos hκ2]
      have k1 : (2 : ℝ) ^ (-1024 : ℤ) ≤ 1 / val x := by
        rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le a0 aM.le
      calc (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-62 : ℤ) * 2 ^ (-1024 : ℤ) * 2 ^ (640 : ℤ) := by
            rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ 1 / 2 ^ 62 * (1 / val x) * 2 ^ (640 : ℤ) := by
            rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]; gcongr
        _ ≤ |ciR (val x)| * 2 ^ (640 : ℤ) := mul_le_mul_of_nonneg_right b4 hκ2.le
    · rw [eQ] at hz
      rw [abs_mul, abs_of_pos hκ2] at hz ⊢
      have b2 := abs_le_of_sub b1
      have t := abs_add_le (z - R / val x * 2 ^ (640 : ℤ)) ((R / val x - ciR (val x)) * 2 ^ (640 : ℤ))
      rw [show z - R / val x * 2 ^ (640 : ℤ) + (R / val x - ciR (val x)) * 2 ^ (640 : ℤ) = z - ciR (val x) * 2 ^ (640 : ℤ) by ring,
        abs_mul (R / val x - ciR (val x)), abs_of_pos hκ2] at t
      have b1' := mul_le_mul_of_nonneg_right b1 hκ2.le
      have b2' := mul_le_mul_of_nonneg_right b2 hκ2.le
      have c0 := mul_nonneg (abs_nonneg (ciR (val x))) hκ2.le
      generalize (2 : ℝ) ^ (640 : ℤ) = κ at *
      norm_num at t hz b1' b2' ⊢; linarith only [t, hz, b1', b2', c0]

end Mathri.Special.Ci.F64
