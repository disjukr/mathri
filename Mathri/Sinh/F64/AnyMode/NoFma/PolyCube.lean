/-
For the error of `Mathri.Sinh.shaPoly` (`PolySpec`): the term `a s² q`.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.PolyFn
public import Mathri.F64.Mode
public import Mathri.Sinh.F64.AnyMode.NoFma.PolyTerms
import Mathri.Sinh.F64.AnyMode.NoFma.PolyOps
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.NoFma Finset
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

open Poly

namespace Poly

/-- `a s² q`. -/
theorem c3_spec (m : Mode) {a s : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a)
    (h2 : val a ≤ 1 / 2) (fs : Fin64 s)
    (es' : |val s - val a ^ 2| ≤ 1002 / 1000 / 2 ^ 52 * val a ^ 2) :
    let c3 := ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.mul a s m) s m)
      (shaPolyQ m s) m
    Fin64 c3 ∧ |val c3 - val a ^ 5 * polyR (val a ^ 2)| ≤
        65 / 10 * (1 / 2 ^ 52) * (val a * (val a ^ 2) ^ 2) / 120 ∧
      |val c3| ≤ val a * (val a ^ 2) ^ 2 / 119 := by
  intro c3'
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h1
  set A2 := val a ^ 2 with hA2
  clear_value A2
  have A0 : 0 ≤ A2 := hA2 ▸ sq_nonneg _
  have A1 : A2 ≤ 1 / 4 := by
    rw [hA2]; exact (pow_le_pow_left₀ ha0.le h2 2).trans (by norm_num)
  have Alo : 1 / 2 ^ 52 ≤ A2 := by
    rw [hA2]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) h1 2)
  have aA : 1 / 2 ^ 78 ≤ val a * A2 :=
    le_trans (by norm_num) (mul_le_mul h1 Alo (by positivity) ha0.le)
  have aA0 : 0 ≤ val a * A2 := le_trans (by positivity) aA
  have aA4 : val a * A2 ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left A1 ha0.le
    linarith only [this, h2]
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := big1
  have W0' : (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 := by positivity
  have tiny : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 := by norm_num
  have aA2 : 1 / 2 ^ 130 ≤ val a * A2 ^ 2 := le_trans (by norm_num)
    (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) Alo 2) (by positivity) ha0.le)
  have sb : A2 * (1 - 1002 / 1000 / 2 ^ 52) ≤ val s ∧ val s ≤ A2 * (1 + 1002 / 1000 / 2 ^ 52) := by
    have := abs_le.1 es'
    constructor <;> linarith only [this.1, this.2]
  have s0 : 0 ≤ val s := le_trans (mul_nonneg A0 (by norm_num)) sb.1
  have s1 : val s ≤ 251 / 1000 := by
    refine sb.2.trans ?_
    exact (mul_le_mul_of_nonneg_right A1 (by norm_num)).trans (by norm_num)
  have sm {r x : ℝ} (h : |r - x| ≤ 1001 / 1000 / 2 ^ 52 * |x| + 1 / 2 ^ 400)
      (hx : 1 / 2 ^ 200 ≤ x) : |r - x| ≤ 1002 / 1000 / 2 ^ 52 * x := by
    have x0 : 0 ≤ x := le_trans (by positivity) hx
    rw [abs_of_nonneg x0] at h
    have k : (1 : ℝ) / 2 ^ 400 ≤ 1 / 1000 / 2 ^ 52 * (1 / 2 ^ 200) := by norm_num
    have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 52)
    linarith only [h, k, this]
  -- `a s² q`
  have as0 : 0 ≤ val a * val s := mul_nonneg ha0.le s0
  have asu : val a * val s ≤ val a * A2 * (1 + 1002 / 1000 / 2 ^ 52) :=
    (mul_le_mul_of_nonneg_left sb.2 ha0.le).trans (le_of_eq (by ring))
  have asl : val a * A2 * (1 - 1002 / 1000 / 2 ^ 52) ≤ val a * val s :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left sb.1 ha0.le)
  obtain ⟨fx, ex⟩ := mul_op m ha fs (by
    rw [abs_of_nonneg as0]
    have := mul_le_mul_of_nonneg_right aA4
      (show (0 : ℝ) ≤ 1 + 1002 / 1000 / 2 ^ 52 by positivity)
    linarith only [asu, this])
  set x := ExecFloat.Binary.mul a s m with hx
  clear_value x
  have ex' := sm ex (le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right aA
    (by norm_num : (0 : ℝ) ≤ 1 - 1002 / 1000 / 2 ^ 52))) asl)
  have xb : val a * A2 * (1 - 2005 / 1000 / 2 ^ 52) ≤ val x ∧
      val x ≤ val a * A2 * (1 + 2005 / 1000 / 2 ^ 52) := by
    have k := abs_le.1 ex'
    have l1 := mul_le_mul_of_nonneg_right asl
      (show (0 : ℝ) ≤ 1 - 1002 / 1000 / 2 ^ 52 by norm_num)
    have l2 := mul_le_mul_of_nonneg_right asu
      (show (0 : ℝ) ≤ 1 + 1002 / 1000 / 2 ^ 52 by positivity)
    have n1 := mul_le_mul_of_nonneg_left (show (1 - 2005 / 1000 / 2 ^ 52 : ℝ) ≤
      (1 - 1002 / 1000 / 2 ^ 52) * (1 - 1002 / 1000 / 2 ^ 52) by norm_num) aA0
    have n2 := mul_le_mul_of_nonneg_left (show ((1 + 1002 / 1000 / 2 ^ 52) *
      (1 + 1002 / 1000 / 2 ^ 52) : ℝ) ≤ 1 + 2005 / 1000 / 2 ^ 52 by norm_num) aA0
    constructor <;> linarith only [k.1, k.2, l1, l2, n1, n2]
  have x0 : 0 ≤ val x := le_trans (mul_nonneg aA0 (by norm_num)) xb.1
  set Z := val a * A2 ^ 2 with hZ
  clear_value Z
  have Z0 : 0 ≤ Z := le_trans (by positivity) aA2
  have Z1 : Z ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A0 A1 2) ha0.le
    linarith only [this, h2, hZ]
  have xs0 : 0 ≤ val x * val s := mul_nonneg x0 s0
  have xsb : Z * (1 - 301 / 100 / 2 ^ 52) ≤ val x * val s ∧
      val x * val s ≤ Z * (1 + 301 / 100 / 2 ^ 52) := by
    have l1 := mul_le_mul xb.1 sb.1 (mul_nonneg A0 (by norm_num)) x0
    have l2 := mul_le_mul xb.2 sb.2 s0 (mul_nonneg aA0 (by positivity))
    have n1 := mul_le_mul_of_nonneg_left (show (1 - 301 / 100 / 2 ^ 52 : ℝ) ≤
      (1 - 2005 / 1000 / 2 ^ 52) * (1 - 1002 / 1000 / 2 ^ 52) by norm_num) Z0
    have n2 := mul_le_mul_of_nonneg_left (show ((1 + 2005 / 1000 / 2 ^ 52) *
      (1 + 1002 / 1000 / 2 ^ 52) : ℝ) ≤ 1 + 301 / 100 / 2 ^ 52 by norm_num) Z0
    have r : val a * A2 ^ 2 = val a * A2 * A2 := by ring
    constructor <;> linarith only [l1, l2, n1, n2, r, hZ]
  obtain ⟨fz, ez⟩ := mul_op m fx fs (by
    rw [abs_of_nonneg xs0]
    have := mul_le_mul_of_nonneg_right Z1
      (show (0 : ℝ) ≤ 1 + 301 / 100 / 2 ^ 52 by positivity)
    linarith only [xsb.2, this])
  set z := ExecFloat.Binary.mul x s m with hz
  clear_value z
  have ez' := sm ez (le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right aA2
    (by norm_num : (0 : ℝ) ≤ 1 - 301 / 100 / 2 ^ 52))) xsb.1)
  have zb : Z * (1 - 4015 / 1000 / 2 ^ 52) ≤ val z ∧ val z ≤ Z * (1 + 4015 / 1000 / 2 ^ 52) := by
    have k := abs_le.1 ez'
    have l1 := mul_le_mul_of_nonneg_right xsb.1
      (show (0 : ℝ) ≤ 1 - 1002 / 1000 / 2 ^ 52 by norm_num)
    have l2 := mul_le_mul_of_nonneg_right xsb.2
      (show (0 : ℝ) ≤ 1 + 1002 / 1000 / 2 ^ 52 by positivity)
    have n1 := mul_le_mul_of_nonneg_left (show (1 - 4015 / 1000 / 2 ^ 52 : ℝ) ≤
      (1 - 301 / 100 / 2 ^ 52) * (1 - 1002 / 1000 / 2 ^ 52) by norm_num) Z0
    have n2 := mul_le_mul_of_nonneg_left (show ((1 + 301 / 100 / 2 ^ 52) *
      (1 + 1002 / 1000 / 2 ^ 52) : ℝ) ≤ 1 + 4015 / 1000 / 2 ^ 52 by norm_num) Z0
    constructor <;> linarith only [k.1, k.2, l1, l2, n1, n2]
  have z0 : 0 ≤ val z := le_trans (mul_nonneg Z0 (by norm_num)) zb.1
  obtain ⟨fq, qe⟩ := polyQ_spec m fs A0 A1 s0 s1 es'
  set Q := shaPolyQ m s with hQ
  clear_value Q
  set P := polyR A2 with hP
  clear_value P
  have P0 : 1 / 120 ≤ P := by
    rw [hP]; unfold polyR; exact le_add_of_nonneg_right (by positivity)
  have P1 : P ≤ 1006 / 1000 / 120 := by
    rw [hP]; unfold polyR
    have p1 := A1
    have p0 := A0
    refine le_trans (add_le_add le_rfl (mul_le_mul p1 (add_le_add le_rfl (mul_le_mul p1
      (add_le_add le_rfl (mul_le_mul p1 (add_le_add le_rfl (mul_le_mul p1 (add_le_add le_rfl
      (mul_le_mul p1 le_rfl (by positivity) (by norm_num))) (by positivity) (by norm_num)))
      (by positivity) (by norm_num))) (by positivity) (by norm_num))) (by positivity)
      (by norm_num))) (by norm_num)
  have Pp : 0 ≤ P := le_trans (by norm_num) P0
  have Qb : P * (1 - 12 / 10 / 2 ^ 52) ≤ val Q ∧ val Q ≤ P * (1 + 12 / 10 / 2 ^ 52) := by
    have k := abs_le.1 qe
    constructor <;> linarith only [k.1, k.2]
  have Q0 : 0 ≤ val Q := le_trans (mul_nonneg Pp (by norm_num)) Qb.1
  have zq0 : 0 ≤ val z * val Q := mul_nonneg z0 Q0
  have zqb : Z * P * (1 - 522 / 100 / 2 ^ 52) ≤ val z * val Q ∧
      val z * val Q ≤ Z * P * (1 + 522 / 100 / 2 ^ 52) := by
    have l1 := mul_le_mul zb.1 Qb.1 (mul_nonneg Pp (by norm_num)) z0
    have l2 := mul_le_mul zb.2 Qb.2 Q0 (mul_nonneg Z0 (by positivity))
    have n1 := mul_le_mul_of_nonneg_left (show (1 - 522 / 100 / 2 ^ 52 : ℝ) ≤
      (1 - 4015 / 1000 / 2 ^ 52) * (1 - 12 / 10 / 2 ^ 52) by norm_num) (mul_nonneg Z0 Pp)
    have n2 := mul_le_mul_of_nonneg_left (show ((1 + 4015 / 1000 / 2 ^ 52) *
      (1 + 12 / 10 / 2 ^ 52) : ℝ) ≤ 1 + 522 / 100 / 2 ^ 52 by norm_num) (mul_nonneg Z0 Pp)
    constructor <;> linarith only [l1, l2, n1, n2]
  have ZPu : Z * P ≤ Z * (1006 / 1000 / 120) := mul_le_mul_of_nonneg_left P1 Z0
  have ZPl : Z * (1 / 120) ≤ Z * P := mul_le_mul_of_nonneg_left P0 Z0
  have ZP0 : 0 ≤ Z * P := mul_nonneg Z0 Pp
  obtain ⟨fc3, ec3⟩ := mul_op m fz fq (by
    rw [abs_of_nonneg zq0]
    have := mul_le_mul_of_nonneg_left (show (1 + 522 / 100 / 2 ^ 52 : ℝ) ≤ 2 by norm_num) ZP0
    linarith only [zqb.2, this, ZPu, Z1])
  set c3 := ExecFloat.Binary.mul z Q m with hc3
  clear_value c3
  have zqlo : (1 : ℝ) / 2 ^ 200 ≤ val z * val Q := by
    have k := mul_le_mul_of_nonneg_left (show (99 / 100 : ℝ) ≤ 1 - 522 / 100 / 2 ^ 52 by norm_num)
      ZP0
    have k2 := mul_le_mul_of_nonneg_right aA2 (by norm_num : (0 : ℝ) ≤ 1 / 120)
    have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * (1 / 120) * (99 / 100) := by norm_num
    linarith only [zqb.1, k, k2, t, ZPl]
  have ec3' := sm ec3 zqlo
  have c3e : |val c3 - Z * P| ≤ 63 / 10 / 2 ^ 52 * (Z * P) := by
    have k := abs_le.1 ec3'
    have l1 := mul_le_mul_of_nonneg_right zqb.1
      (show (0 : ℝ) ≤ 1 - 1002 / 1000 / 2 ^ 52 by norm_num)
    have l2 := mul_le_mul_of_nonneg_right zqb.2
      (show (0 : ℝ) ≤ 1 + 1002 / 1000 / 2 ^ 52 by positivity)
    have n1 := mul_le_mul_of_nonneg_left (show (1 - 63 / 10 / 2 ^ 52 : ℝ) ≤
      (1 - 522 / 100 / 2 ^ 52) * (1 - 1002 / 1000 / 2 ^ 52) by norm_num) ZP0
    have n2 := mul_le_mul_of_nonneg_left (show ((1 + 522 / 100 / 2 ^ 52) *
      (1 + 1002 / 1000 / 2 ^ 52) : ℝ) ≤ 1 + 63 / 10 / 2 ^ 52 by norm_num) ZP0
    rw [abs_le]; constructor <;> linarith only [k.1, k.2, l1, l2, n1, n2]
  have c3a : |val c3 - val a ^ 5 * P| ≤ 65 / 10 * (1 / 2 ^ 52) * (val a * A2 ^ 2) / 120 := by
    have e : val a ^ 5 * P = Z * P := by rw [hZ, hA2]; ring
    rw [e, ← hZ]
    refine c3e.trans ?_
    have := mul_le_mul_of_nonneg_left ZPu (by positivity : (0 : ℝ) ≤ 63 / 10 / 2 ^ 52)
    linarith only [this, Z0]
  have c3b : |val c3| ≤ val a * A2 ^ 2 / 119 := by
    have k := abs_le_of_sub c3e
    rw [abs_of_nonneg ZP0] at k
    have k2 := mul_le_mul_of_nonneg_right
      (show (63 / 10 / 2 ^ 52 : ℝ) ≤ 1 / 1000 by norm_num) ZP0
    rw [← hZ]
    linarith only [k, k2, ZPu, Z0]
  subst_vars
  exact ⟨fc3, c3a, c3b⟩

end Poly

end Mathri.Sinh
