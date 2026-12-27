/-
The real part of the directed modes' `catanh` between `2^-28` and `2^500`:
`log1p(4X / ((1-X)² + Y²)) / 4` within 16 ulp.
-/
module

public import Mathri.Complex.Atanh.F64.AnyMode.Kernel
import Mathri.Complex.Asin.F64.Core
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Ziv
import Mathri.F64.FastSum
import Mathri.Log1p.F64.AnyMode.NoFma.Inst

@[expose] public section

namespace Mathri.Complex.Atanh.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val ulp OnGrid)
open Mathri.Real (atan2R)
open Hypot (norm)
open Mathri.Complex.Asin.F64.AnyMode (ud_val ud_pos one half pool0)

/-- `2^-52`, the unit of the bounds. -/
local notation "υ" => Mathri.Complex.Asin.F64.AnyMode.ud

variable {m : Mode} {X Y : Binary64}

/-- The real part between. -/
theorem midRe_spec (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hX : Fin64 X) (px : 0 ≤ val X)
    (bx : val X ≤ 2 ^ 500) (h1 : val X ≠ 1) (hY : Fin64 Y) (py : 0 ≤ val Y)
    (by' : val Y ≤ 2 ^ 500) :
    Fin64 (reF m X Y) ∧ F64.Close64 (reF m X Y) (reA (val X) (val Y)) 4 := by
  have u0 := ud_pos
  obtain ⟨fD, eD, Dl, Dh⟩ := den_spec (m := m) hX px bx h1 hY py by'
  obtain ⟨D, hD⟩ : ∃ D, D = (1 - val X) ^ 2 + val Y ^ 2 := ⟨_, rfl⟩
  rw [← hD] at eD Dl Dh
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) Dl
  obtain ⟨z, hz⟩ : ∃ z, z = 4 * val X / D := ⟨_, rfl⟩
  have ez : reA (val X) (val Y) = Real.log (1 + z) / 4 := by
    unfold reA qA; rw [abs_of_nonneg px, hz, hD]
  have z0 : 0 ≤ z := hz ▸ div_nonneg (by linarith only [px]) D0.le
  have zh : z ≤ 2 ^ 608 := by
    rw [hz, div_le_iff₀ D0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Dl (by positivity))
    have a : 4 * val X ≤ 2 ^ 502 := by
      rw [show (502 : ℕ) = 500 + 2 by norm_num, pow_add, mul_comm ((2 : ℝ) ^ 500),
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left bx (by norm_num)
    refine a.trans (le_of_eq ?_)
    rw [show (608 : ℕ) = 502 + 106 by norm_num, pow_add, mul_one_div,
      mul_div_cancel_right₀ _ (by positivity)]
  -- `4 X`, exactly
  have f := four_spec
  have g4 : OnGrid (4 * val X) := by
    have := F64.onGrid_two_mul (F64.onGrid_two_mul (F64.onGrid_val hX))
    rwa [show 2 * (2 * val X) = 4 * val X by ring] at this
  have big4 : |val four * val X| ≤ 2 ^ (1023 : ℤ) := top (by
    rw [f.2, abs_of_nonneg (by linarith only [px])]
    refine le_trans (mul_le_mul_of_nonneg_left bx (by norm_num)) ?_
    exact le_trans (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 2 ^ 2 by norm_num)
      (by positivity)) (by rw [← pow_add]; exact pl (by norm_num)))
  obtain ⟨f4, e4⟩ := F64.mulM_exact m f.1 hX big4 (by rw [f.2]; exact g4)
  rw [f.2] at e4
  -- the quotient
  have eD' := abs_le.1 eD
  have su : 401 / 100 * υ ≤ 1 / 1000000 := by rw [ud_val]; norm_num
  have suD := mul_le_mul_of_nonneg_right su D0.le
  have vD0 : 0 < val (denF m X Y) := by linarith only [eD'.1, suD, D0]
  have qrel : |val (ExecFloat.Binary.mul four X m) / val (denF m X Y) - z| ≤
      40101 / 10000 * (υ * z) := by
    rw [e4]
    have e : 4 * val X / val (denF m X Y) - z = z * ((D - val (denF m X Y)) / val (denF m X Y)) := by
      rw [hz]; field_simp
    rw [e, abs_mul, abs_of_nonneg z0, mul_comm υ, ← mul_assoc, mul_comm (40101 / 10000 : ℝ),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ z0
    rw [abs_div, abs_of_pos vD0, div_le_iff₀ vD0, abs_sub_comm]
    refine eD.trans ?_
    have c : 40101 / 10000 * υ * (D - 1 / 1000000 * D) ≤ 40101 / 10000 * υ * val (denF m X Y) :=
      mul_le_mul_of_nonneg_left (by linarith only [eD'.1, suD])
        (mul_nonneg (by norm_num) u0.le)
    refine le_trans ?_ c
    have e2 : 40101 / 10000 * υ * (D - 1 / 1000000 * D) =
        (40101 / 10000 * (999999 / 1000000)) * (υ * D) := by ring
    have e3 : 401 / 100 * υ * D = 401 / 100 * (υ * D) := by ring
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg u0.le D0.le)
  have uz : 0 ≤ υ * z := mul_nonneg u0.le z0
  have qa : |val (ExecFloat.Binary.mul four X m) / val (denF m X Y)| ≤ z * (1 + 5 * υ) := by
    have h := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul four X m) / val (denF m X Y)) z
    rw [abs_of_nonneg z0] at h
    have e : z * (1 + 5 * υ) = z + 5 * (υ * z) := by ring
    linarith only [h, qrel, e, uz]
  have u5 : 1 + 5 * υ ≤ 2 := by rw [ud_val]; norm_num
  obtain ⟨fq, eq⟩ := F64.divM_err m f4 fD vD0.ne' (top (qa.trans
    ((mul_le_mul zh u5 (by rw [ud_val]; norm_num) (by positivity)).trans (by
      rw [← pow_succ]; exact pl (by norm_num)))))
  rw [two_u, eta2] at eq
  have hq : qF m X Y = ExecFloat.Binary.div (ExecFloat.Binary.mul four X m) (denF m X Y) m := rfl
  rw [← hq] at eq fq
  have qz : |val (qF m X Y) - z| ≤ 502 / 100 * (υ * z) + 1 / 2 ^ 1074 := by
    have t := abs_sub_le (val (qF m X Y))
      (val (ExecFloat.Binary.mul four X m) / val (denF m X Y)) z
    have a := mul_le_mul_of_nonneg_left qa u0.le
    have b : υ * (z * (1 + 5 * υ)) ≤ 10001 / 10000 * (υ * z) := by
      have c : 1 + 5 * υ ≤ 10001 / 10000 := by rw [ud_val]; norm_num
      have := mul_le_mul_of_nonneg_left c uz
      exact le_of_eq_of_le (by ring) (this.trans (le_of_eq (by ring)))
    linarith only [t, eq, a, b, qrel, uz]
  have q1 : -1 < val (qF m X Y) := by
    have a := (abs_le.1 qz).1
    have s2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
    have c : 502 / 100 * (υ * z) ≤ z := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left z0 (by rw [ud_val]; norm_num)
    linarith only [a, s2, c]
  have any := (Mathri.Log1p.F64.AnyMode.NoFma.Inst.any_spec "mathri_catanh_log1p" hm).1
    (qF m X Y) fq q1
  rw [zpow_zero, one_mul] at any
  change Fin64 (log1pFn.runM m (qF m X Y)) ∧ |val (log1pFn.runM m (qF m X Y)) -
    Real.log (1 + val (qF m X Y))| ≤ ulp (Real.log (1 + val (qF m X Y))) at any
  obtain ⟨fl, el⟩ := any
  have hre : reF m X Y = ExecFloat.Binary.mul (log1pFn.runM m (qF m X Y)) quarter m := rfl
  generalize log1pFn.runM m (qF m X Y) = l at fl el hre
  generalize val (qF m X Y) = q at *
  -- the logarithm
  have eta_small : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 1000000 :=
    one_div_le_one_div_of_le (by norm_num)
      (le_trans (show (1000000 : ℝ) ≤ 2 ^ 20 by norm_num) (pl (by norm_num)))
  have eta0 : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / 2 ^ 1074 := ⟨_, rfl⟩
  rw [← he] at qz eta_small eta0
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 502 / 100 * υ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ mul_nonneg (by norm_num) u0.le
  have εs : ε ≤ 1 / 1000000 := by rw [hε, ud_val]; norm_num
  have qz' : |q - z| ≤ ε * z + e := by rw [hε, mul_assoc]; exact qz
  have qz2 := abs_le.1 qz'
  have εz : ε * z ≤ z * (1 / 1000000) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left εs z0
  have m1 : -(1 / 2) < q := by
    linarith only [qz2.1, εz, eta_small, z0]
  have lq : |Real.log (1 + q) - Real.log (1 + z)| ≤
      ε / (1 - ε) * Real.log (1 + z) + 1002 / 1000 * e := by
    have hi : Real.log (1 + q) ≤ Real.log (1 + z * (1 + ε)) + e := by
      have p : 0 < 1 + z * (1 + ε) := by
        have : 0 ≤ z * (1 + ε) := mul_nonneg z0 (by linarith only [ε0])
        linarith only [this]
      have a := Real.log_le_log (by linarith only [m1]) (show 1 + q ≤ (1 + z * (1 + ε)) + e by
        have : z * (1 + ε) = z + ε * z := by ring
        linarith only [qz2.2, this])
      have b := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1 + z * (1 + ε) + e by
        linarith only [p, eta0]) p)
      rw [Real.log_div (by linarith only [p, eta0]) p.ne'] at b
      have c : (1 + z * (1 + ε) + e) / (1 + z * (1 + ε)) - 1 ≤ e := by
        rw [div_sub_one p.ne', div_le_iff₀ p]
        have : 0 ≤ e * (z * (1 + ε)) := mul_nonneg eta0 (mul_nonneg z0 (by linarith only [ε0]))
        have e2 : e * (1 + z * (1 + ε)) = e + e * (z * (1 + ε)) := by ring
        linarith only [this, e2]
      linarith only [a, b, c]
    have lo : Real.log (1 + z * (1 - ε)) - 1002 / 1000 * e ≤ Real.log (1 + q) := by
      have p : 0 ≤ z * (1 - ε) := mul_nonneg z0 (by linarith only [εs])
      have e1 : z * (1 - ε) = z - ε * z := by ring
      have a := Real.log_le_log (show 0 < 1 + z * (1 - ε) - e by
          linarith only [p, eta_small]) (show 1 + z * (1 - ε) - e ≤ 1 + q by
        linarith only [qz2.1, e1])
      have pm : 0 < 1 + z * (1 - ε) - e := by linarith only [p, eta_small]
      have b := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1 + z * (1 - ε) by
        linarith only [p]) pm)
      rw [Real.log_div (by linarith only [p]) pm.ne'] at b
      have c : (1 + z * (1 - ε)) / (1 + z * (1 - ε) - e) - 1 ≤ 1002 / 1000 * e := by
        rw [div_sub_one pm.ne', div_le_iff₀ pm]
        have d : 999 / 1000 ≤ 1 + z * (1 - ε) - e := by linarith only [p, eta_small]
        have f := mul_le_mul_of_nonneg_left d (show (0 : ℝ) ≤ 1002 / 1000 * e from
          mul_nonneg (by norm_num) eta0)
        have g : e ≤ 1002 / 1000 * e * (999 / 1000) := by
          rw [mul_right_comm]
          exact le_mul_of_one_le_left eta0 (by norm_num)
        linarith only [f, g]
      linarith only [a, b, c]
    have up := log1p_rel (q := z) (q' := z * (1 + ε)) (ε := ε) z0 ε0 (by linarith only [εs]) (by
      rw [show z * (1 + ε) - z = ε * z by ring, abs_of_nonneg (mul_nonneg ε0 z0)])
    have dn := log1p_rel (q := z) (q' := z * (1 - ε)) (ε := ε) z0 ε0 (by linarith only [εs]) (by
      rw [show z * (1 - ε) - z = -(ε * z) by ring, abs_neg, abs_of_nonneg (mul_nonneg ε0 z0)])
    have u' := abs_le.1 up
    have d' := abs_le.1 dn
    rw [abs_le]; constructor <;> linarith only [hi, lo, u'.2, d'.1, eta0]
  -- the sum
  have L0 : 0 ≤ Real.log (1 + z) := Real.log_nonneg (by linarith only [z0])
  have Lh : Real.log (1 + z) ≤ 2 ^ 608 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith only [z0])
    linarith only [this, zh]
  rw [ez]
  generalize Real.log (1 + z) = L at *
  have εr : ε / (1 - ε) ≤ 5021 / 1000 * υ := by
    rw [hε, ud_val]; norm_num
  have δ : |Real.log (1 + q) - L| ≤ 5021 / 1000 * (υ * L) + 1002 / 1000 * e := by
    have := mul_le_mul_of_nonneg_right εr L0
    rw [mul_assoc] at this
    linarith only [lq, this]
  generalize Real.log (1 + q) = M at *
  have uL : 0 ≤ υ * L := mul_nonneg u0.le L0
  have us : υ ≤ 1 / 1000000 := by rw [ud_val]; norm_num
  have uu : ∀ t : ℝ, 0 ≤ t → υ * t ≤ 1 / 1000000 * t := fun t t0 =>
    mul_le_mul_of_nonneg_right us t0
  have uLs := uu L L0
  have ue := uu e eta0
  have t1 := abs_sub_abs_le_abs_sub M L
  rw [abs_of_nonneg L0] at t1
  have um : ulp M ≤ υ * L + 1001 / 1000000 * (υ * L) + 1001 / 1000 * e := by
    have a := (ulp_le_max M).1
    rw [← he] at a
    have b : |M| ≤ L + 5021 / 1000 * (υ * L) + 1002 / 1000 * e := by linarith only [t1, δ]
    have c := mul_le_mul_of_nonneg_left b u0.le
    have d : υ * (L + 5021 / 1000 * (υ * L) + 1002 / 1000 * e) =
        υ * L + 5021 / 1000 * (υ * (υ * L)) + 1002 / 1000 * (υ * e) := by ring
    have f := uu _ uL
    linarith only [a, c, d, f, ue, eta0, uL]
  have lL : |val l - L| ≤ 6023 / 1000 * (υ * L) + 201 / 100 * e := by
    have := abs_sub_le (val l) M L
    linarith only [this, el, um, δ, uL, eta0]
  have la : |val l| ≤ L + |val l - L| := by
    have := abs_sub_abs_le_abs_sub (val l) L
    rw [abs_of_nonneg L0] at this
    linarith only [this]
  have lb : |val l - L| ≤ L + 3 * e := by
    have := uu _ uL
    linarith only [lL, this, uLs, L0, eta0]
  have c4 := quarter_spec
  have lq4 : |val l * val quarter| = |val l| / 4 := by
    rw [c4.2, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num), mul_one_div]
  obtain ⟨fr, er⟩ := F64.mulM_err m fl c4.1 (top (by
    rw [lq4]
    have s1 : (1 : ℝ) ≤ 2 ^ 608 := one_le_pow₀ (by norm_num)
    have s2 : (2 : ℝ) ^ 608 ≤ 2 ^ 1010 := pl (by norm_num)
    linarith only [la, lb, Lh, s1, s2, eta_small]))
  rw [two_u, eta2, lq4, ← he, c4.2, ← hre] at er
  rw [← hre] at fr
  refine ⟨fr, done2 fr ?_ (div_nonneg L0 (by norm_num))⟩
  rw [← he]
  have a := abs_sub_le (val (reF m X Y)) (val l * (1 / 4)) (L / 4)
  have b : |val l * (1 / 4) - L / 4| = |val l - L| / 4 := by
    rw [mul_one_div, ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have c : υ * (|val l| / 4) ≤ υ * ((L + |val l - L|) / 4) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right la (by norm_num)) u0.le
  have d : υ * ((L + |val l - L|) / 4) = υ * L / 4 + υ * |val l - L| / 4 := by ring
  have f := uu _ (abs_nonneg (val l - L))
  have g : υ * (L / 4) = υ * L / 4 := by ring
  rw [g]
  linarith only [a, b, c, d, f, er, lL, uL, eta0]
end Mathri.Complex.Atanh.F64.AnyMode
