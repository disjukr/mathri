/-
The imaginary part of the directed modes' `catanh` between `2^-28` and `2^500`.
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
import Mathri.Atan2.F64.AnyMode.NoFma.Spec
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Complex.Atanh.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val ulp OnGrid)
open Mathri.Real (atan2R)
open Hypot (norm)
open Mathri.Complex.Asin.F64.AnyMode (ud_val ud_pos one half pool0)
open Mathri.Atan2.F64.AnyMode (nfF)

/-- `2^-52`, the unit of the bounds. -/
local notation "υ" => Mathri.Complex.Asin.F64.AnyMode.ud

variable {m : Mode} {X Y : Binary64}

/-- `(1-X)(1+X) - Y²` as computed. -/
theorem m_spec (hX : Fin64 X) (px : 0 ≤ val X) (bx : val X ≤ 2 ^ 500) (h1 : val X ≠ 1)
    (hY : Fin64 Y) (py : 0 ≤ val Y) (by' : val Y ≤ 2 ^ 500) :
    Fin64 (mF m X Y) ∧
      |val (mF m X Y) - ((1 - val X) * (1 + val X) - val Y ^ 2)| ≤
        41 / 10 * υ * (|(1 - val X) * (1 + val X)| + val Y ^ 2) := by
  have u0 := ud_pos
  have lo := Mathri.Complex.Asin.one_sub_ge hX h1
  have p500 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  have ab : |1 - val X| ≤ 2 ^ 501 := by
    rw [show (501 : ℕ) = 500 + 1 by norm_num, pow_succ, abs_le]
    generalize (2 : ℝ) ^ 500 = k at *
    constructor <;> linarith only [px, bx, p500]
  have sb : |1 + val X| ≤ 2 ^ 501 := by
    rw [show (501 : ℕ) = 500 + 1 by norm_num, pow_succ, abs_of_nonneg (by linarith only [px])]
    generalize (2 : ℝ) ^ 500 = k at *
    linarith only [bx, p500]
  have us : υ ≤ 1 / 1000000 := by rw [ud_val]; norm_num
  have uu : ∀ t : ℝ, 0 ≤ t → υ * t ≤ 1 / 1000000 * t := fun t t0 =>
    mul_le_mul_of_nonneg_right us t0
  have o := one_spec
  obtain ⟨fd, ed⟩ := F64.subM_err m o.1 hX (by
    rw [o.2]; exact top (ab.trans (pl (by norm_num))))
  obtain ⟨fa, ea⟩ := F64.addM_err m o.1 hX (by
    rw [o.2]; exact top (sb.trans (pl (by norm_num))))
  rw [two_u, eta2, o.2] at ed ea
  have hm : mF m X Y = ExecFloat.Binary.sub
      (ExecFloat.Binary.mul (ExecFloat.Binary.sub one X m) (ExecFloat.Binary.add one X m) m)
      (ExecFloat.Binary.mul Y Y m) m := rfl
  generalize ExecFloat.Binary.sub one X m = d at fd ed hm
  generalize ExecFloat.Binary.add one X m = a at fa ea hm
  -- the absolute errors are far below
  have tiny : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 1000000 * (υ * (1 / 2 ^ 53)) := by
    rw [ud_pow]
    have e : (1 : ℝ) / 1000000 * (1 / 2 ^ 52 * (1 / 2 ^ 53)) = 1 / (1000000 * 2 ^ 105) := by
      rw [one_div_mul_one_div, one_div_mul_one_div, ← pow_add]
    rw [e]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact le_trans (mul_le_mul_of_nonneg_right (show (1000000 : ℝ) ≤ 2 ^ 20 by norm_num)
      (by positivity)) (by rw [← pow_add]; exact pl (by norm_num))
  have eta0 : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / 2 ^ 1074 := ⟨_, rfl⟩
  rw [← he] at ed ea tiny eta0
  have one53 : (1 : ℝ) / 2 ^ 53 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have a1 : 1 ≤ 1 + val X := by linarith only [px]
  have P53 : 1 / 2 ^ 53 ≤ |(1 - val X) * (1 + val X)| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + val X by linarith only [px])]
    exact lo.trans (le_mul_of_one_le_right (abs_nonneg _) a1)
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - val X := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + val X := ⟨_, rfl⟩
  rw [← hr] at ed ab lo
  rw [← hs] at ea sb a1
  rw [← hr, ← hs] at P53 ⊢
  have s0 : 0 ≤ s := le_trans (by norm_num) a1
  have edr : |val d - r| ≤ υ * |r| + 1 / 1000000 * (υ * |r|) := by
    have : e ≤ 1 / 1000000 * (υ * |r|) := tiny.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo u0.le) (by norm_num))
    linarith only [ed, this]
  have eas : |val a - s| ≤ υ * s + 1 / 1000000 * (υ * s) := by
    rw [abs_of_nonneg s0] at ea
    have : e ≤ 1 / 1000000 * (υ * s) := tiny.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one53.trans a1) u0.le) (by norm_num))
    linarith only [ea, this]
  obtain ⟨P, hP⟩ : ∃ P, P = r * s := ⟨_, rfl⟩
  rw [← hP] at P53 ⊢
  have aP : |r| * s = |P| := by rw [hP, abs_mul, abs_of_nonneg s0]
  have prod : |val d * val a - P| ≤ 2001 / 1000 * (υ * |P|) := by
    have e1 : val d * val a - P = (val d - r) * s + val d * (val a - s) := by rw [hP]; ring
    have dd : |val d| ≤ |r| * (1 + 2 * υ) := by
      have h := abs_sub_abs_le_abs_sub (val d) r
      have c : 0 ≤ υ * |r| := mul_nonneg u0.le (abs_nonneg _)
      have e2 : |r| * (1 + 2 * υ) = |r| + 2 * (υ * |r|) := by ring
      linarith only [h, edr, e2, c]
    have A : |(val d - r) * s| ≤ 1000001 / 1000000 * (υ * |P|) := by
      rw [abs_mul, abs_of_nonneg s0, ← aP]
      refine (mul_le_mul_of_nonneg_right edr s0).trans (le_of_eq (by ring))
    have B : |val d * (val a - s)| ≤ 1000004 / 1000000 * (υ * |P|) := by
      rw [abs_mul]
      refine (mul_le_mul dd eas (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (by linarith only [u0]))).trans ?_
      have e2 : |r| * (1 + 2 * υ) * (υ * s + 1 / 1000000 * (υ * s)) =
          ((1 + 2 * υ) * (1000001 / 1000000)) * (υ * (|r| * s)) := by ring
      rw [e2, aP]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg u0.le (abs_nonneg _))
      rw [ud_val]; norm_num
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have c : 0 ≤ υ * |P| := mul_nonneg u0.le (abs_nonneg _)
    linarith only [A, B, c]
  have P0 : 0 ≤ |P| := abs_nonneg _
  have uP : 0 ≤ υ * |P| := mul_nonneg u0.le P0
  have da : |val d * val a| ≤ |P| * (1 + 3 * υ) := by
    have h := abs_sub_abs_le_abs_sub (val d * val a) P
    have e2 : |P| * (1 + 3 * υ) = |P| + 3 * (υ * |P|) := by ring
    linarith only [h, prod, e2, uP]
  have Pb : |P| ≤ 2 ^ 1002 := by
    rw [← aP, show (1002 : ℕ) = 501 + 501 by norm_num, pow_add]
    exact mul_le_mul ab (le_trans (le_abs_self _) sb) s0 (by positivity)
  have u3 : 1 + 3 * υ ≤ 2 := by rw [ud_val]; norm_num
  have dab : |val d * val a| ≤ 2 ^ 1003 := by
    refine da.trans ((mul_le_mul Pb u3 (by rw [ud_val]; norm_num) (by positivity)).trans ?_)
    rw [← pow_succ]
  obtain ⟨fp, ep⟩ := F64.mulM_err m fd fa (top (dab.trans (pl (by norm_num))))
  rw [two_u, eta2, ← he] at ep
  generalize ExecFloat.Binary.mul d a m = p at fp ep hm
  have Bh : val Y ^ 2 ≤ 2 ^ 1000 := by
    have := pow_le_pow_left₀ py by' 2
    rwa [← pow_mul] at this
  have B0 : 0 ≤ val Y ^ 2 := sq_nonneg _
  have Y2 : |val Y * val Y| = val Y ^ 2 := by rw [abs_mul_self, sq]
  obtain ⟨fq, eq⟩ := F64.mulM_err m hY hY (top (by rw [Y2]; exact Bh.trans (pl (by norm_num))))
  rw [two_u, eta2, Y2, ← sq, ← he] at eq
  generalize ExecFloat.Binary.mul Y Y m = q at fq eq hm
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = val Y ^ 2 := ⟨_, rfl⟩
  rw [← hQ] at eq B0 Bh ⊢
  have eP : e ≤ 1 / 1000000 * (υ * |P|) := tiny.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left P53 u0.le) (by norm_num))
  have uQ : 0 ≤ υ * Q := mul_nonneg u0.le B0
  have pp : |val p - P| ≤ 3003 / 1000 * (υ * |P|) := by
    have t := abs_sub_le (val p) (val d * val a) P
    have c := mul_le_mul_of_nonneg_left da u0.le
    have d' : υ * (|P| * (1 + 3 * υ)) = υ * |P| + 3 * (υ * (υ * |P|)) := by ring
    have f := uu _ uP
    linarith only [t, ep, c, d', f, prod, eP, uP]
  have qq : |val q - Q| ≤ υ * Q + 1 / 1000000 * (υ * |P|) := by linarith only [eq, eP]
  have zz : |val p - val q - (P - Q)| ≤ 3004 / 1000 * (υ * |P|) + υ * Q := by
    have e1 : val p - val q - (P - Q) = (val p - P) - (val q - Q) := by ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    linarith only [pp, qq, uP]
  have PQ : |P - Q| ≤ |P| + Q := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg B0]
  have zb : |val p - val q| ≤ (|P| + Q) * (1 + 5 * υ) := by
    have h := abs_sub_abs_le_abs_sub (val p - val q) (P - Q)
    have e2 : (|P| + Q) * (1 + 5 * υ) = |P| + Q + 5 * (υ * |P|) + 5 * (υ * Q) := by ring
    linarith only [h, zz, PQ, e2, uP, uQ]
  have PQb : |P| + Q ≤ 2 ^ 1003 := by
    rw [show (2 : ℝ) ^ 1003 = 2 ^ 1002 + 2 ^ 1002 by
      rw [show (1003 : ℕ) = 1002 + 1 by norm_num, pow_succ, mul_two]]
    exact add_le_add Pb (Bh.trans (pl (by norm_num)))
  have u5 : 1 + 5 * υ ≤ 2 := by rw [ud_val]; norm_num
  obtain ⟨fr, er⟩ := F64.subM_err m fp fq (top (zb.trans
    ((mul_le_mul PQb u5 (by rw [ud_val]; norm_num) (by positivity)).trans (by
      rw [← pow_succ]; exact pl (by norm_num)))))
  rw [two_u, eta2, ← he] at er
  rw [hm]
  refine ⟨fr, ?_⟩
  have t := abs_sub_le (val (ExecFloat.Binary.sub p q m)) (val p - val q) (P - Q)
  have c := mul_le_mul_of_nonneg_left zb u0.le
  have d' : υ * ((|P| + Q) * (1 + 5 * υ)) =
      υ * |P| + υ * Q + 5 * (υ * (υ * |P|)) + 5 * (υ * (υ * Q)) := by ring
  have f := uu _ uP
  have g := uu _ uQ
  have e2 : 41 / 10 * υ * (|P| + Q) = 41 / 10 * (υ * |P|) + 41 / 10 * (υ * Q) := by ring
  rw [e2]
  linarith only [t, er, c, d', f, g, zz, eP, uP, uQ]

/-- The imaginary part between, where the `atan2` decides. -/
theorem midIm_spec (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hX : Fin64 X) (px : 0 ≤ val X)
    (bx : val X ≤ 2 ^ 500) (h1 : val X ≠ 1) (hY : Fin64 Y) (ly : 1 / 2 ^ 990 ≤ val Y)
    (by' : val Y ≤ 2 ^ 500) :
    NaN64 (imF m X Y) ∨ (Fin64 (imF m X Y) ∧
      F64.Close64 (imF m X Y) (ang ((1 - val X) * (1 + val X) - val Y ^ 2) (2 * val Y) / 2) 4) := by
  have u0 := ud_pos
  have py : 0 < val Y := lt_of_lt_of_le (by positivity) ly
  obtain ⟨fm, em⟩ := m_spec (m := m) hX px bx h1 hY py.le by'
  have Yh : |val Y + val Y| ≤ 2 ^ 1010 := by
    rw [abs_of_nonneg (by linarith only [py])]
    refine le_trans (add_le_add by' by') ?_
    rw [← mul_two, ← pow_succ]; exact pl (by norm_num)
  have g2 : OnGrid (val Y + val Y) := by
    rw [← two_mul]; exact F64.onGrid_two_mul (F64.onGrid_val hY)
  obtain ⟨fw, ew⟩ := F64.addM_exact m hY hY (top Yh) g2
  rw [← two_mul] at ew
  have him : imF m X Y = ExecFloat.Binary.mul
      (nfF m (ExecFloat.Binary.add Y Y m) (mF m X Y)) half m := rfl
  rcases Mathri.Atan2.F64.AnyMode.nfF_spec hm (ExecFloat.Binary.add Y Y m) (mF m X Y) with
    h | ⟨-, -, -, m0, ft, et⟩
  · refine .inl ?_
    rw [him]
    unfold NaN64 ExecFloat.Binary.isNaN at *
    rw [ExecFloat.Binary.toModel_mul]
    exact Formats.BinaryInterchange.Model.isNaN_mul_of_isNaN (Or.inl h) _
  refine .inr ?_
  generalize nfF m (ExecFloat.Binary.add Y Y m) (mF m X Y) = t at ft et him
  rw [ew] at et
  have w0 : 0 < 2 * val Y := by linarith only [py]
  rw [Atanh.atan2R_eq_ang w0 m0] at et
  obtain ⟨N, hN⟩ : ∃ N, N = (1 - val X) * (1 + val X) - val Y ^ 2 := ⟨_, rfl⟩
  rw [← hN] at em ⊢
  have N1 : N ≤ 1 := by
    have e : N = 1 - (val X ^ 2 + val Y ^ 2) := by rw [hN]; ring
    linarith only [e, sq_nonneg (val X), sq_nonneg (val Y)]
  have len : (|(1 - val X) * (1 + val X)| + val Y ^ 2) ^ 2 ≤ N ^ 2 + (2 * val Y) ^ 2 := by
    rw [hN]
    refine len_ge ?_
    have e : (1 - val X) * (1 + val X) = 1 - val X ^ 2 := by ring
    linarith only [e, sq_nonneg (val X)]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 41 / 10 * υ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ mul_nonneg (by norm_num) u0.le
  have ε1 : ε < 1 := by rw [hε, ud_val]; norm_num
  have a := ang_rel (N := N) (N' := val (mF m X Y)) (ε := ε) w0 ε0 ε1 len
    (by rw [hε]; exact em)
  have ε2 : ε / (1 - ε) ^ 2 ≤ 411 / 100 * υ := by rw [hε, ud_val]; norm_num
  have θ0 : 0 < ang N (2 * val Y) := ang_pos N _
  have θ4 : ang N (2 * val Y) ≤ 4 := (ang_lt_pi N _).le.trans Real.pi_lt_four.le
  have θy : min (val Y) 1 / 2 ≤ ang N (2 * val Y) := ang_ge py N1
  generalize ang N (2 * val Y) = θ at *
  generalize ang (val (mF m X Y)) (2 * val Y) = θ' at *
  have b : |θ' - θ| ≤ 411 / 100 * (υ * θ) := by
    rw [← mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_right ε2 θ0.le)
  have us : υ ≤ 1 / 1000000 := by rw [ud_val]; norm_num
  have uu : ∀ t : ℝ, 0 ≤ t → υ * t ≤ 1 / 1000000 * t := fun t t0 =>
    mul_le_mul_of_nonneg_right us t0
  have uθ : 0 ≤ υ * θ := mul_nonneg u0.le θ0.le
  have eta0 : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  have eta1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have c := (ulp_le_max θ').1
  have h4 := half_spec
  have θ'b : |θ'| ≤ θ + 411 / 100 * (υ * θ) := by
    have h := abs_sub_abs_le_abs_sub θ' θ
    rw [abs_of_pos θ0] at h
    linarith only [h, b]
  have d := mul_le_mul_of_nonneg_left θ'b u0.le
  have d' : υ * (θ + 411 / 100 * (υ * θ)) = υ * θ + 411 / 100 * (υ * (υ * θ)) := by ring
  have f := uu _ uθ
  have tθ : |val t - θ'| ≤ 1001 / 1000 * (υ * θ) + 1 / 2 ^ 1074 := by
    linarith only [et, c, d, d', f, uθ]
  have eta2' : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num)
    (le_trans (show (1000 : ℝ) ≤ 2 ^ 10 by norm_num) (pl (by norm_num)))
  have uθs := uu θ θ0.le
  have tb : |val t| ≤ 6 := by
    have h := abs_sub_abs_le_abs_sub (val t) θ'
    linarith only [h, tθ, θ'b, θ4, uθs, eta2']
  have th : |val t * val half| = |val t| / 2 := by
    rw [h4.2, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), mul_one_div]
  obtain ⟨fr, er⟩ := F64.mulM_err m ft h4.1 (top (by
    rw [th]
    have s1 : (3 : ℝ) ≤ 2 ^ 1010 := le_trans (show (3 : ℝ) ≤ 2 ^ 2 by norm_num) (pl (by norm_num))
    linarith only [tb, s1]))
  rw [two_u, eta2, th, h4.2, ← him] at er
  rw [← him] at fr
  refine ⟨fr, done2 fr ?_ (div_nonneg θ0.le (by norm_num))⟩
  have t1 := abs_sub_le (val (imF m X Y)) (val t * (1 / 2)) (θ / 2)
  have t2 : |val t * (1 / 2) - θ / 2| = |val t - θ| / 2 := by
    rw [mul_one_div, ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have t3 := abs_sub_le (val t) θ' θ
  have vt : |val t| ≤ θ + |val t - θ| := by
    have h := abs_sub_abs_le_abs_sub (val t) θ
    rw [abs_of_pos θ0] at h
    linarith only [h]
  have g := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right vt (show (0 : ℝ) ≤ 2 by norm_num))
    u0.le
  have g' : υ * ((θ + |val t - θ|) / 2) = υ * θ / 2 + υ * |val t - θ| / 2 := by ring
  have g2' := uu _ (abs_nonneg (val t - θ))
  have g3 : υ * (θ / 2) = υ * θ / 2 := by ring
  rw [g3]
  linarith only [t1, t2, t3, tθ, b, g, g', g2', er, uθ, eta0]

end Mathri.Complex.Atanh.F64.AnyMode
