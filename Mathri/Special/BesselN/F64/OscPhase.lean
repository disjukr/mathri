/-
**The phase of the oscillating region** (`OIn.oX_ok`): `√(x² - n²) - n·arccos(n/x)`, plus `nπ/2` for `x > 2n`, as the pair `oX`, for every `n` and every `x` up to the
largest double.
-/
module

public import Mathri.Special.BesselN.F64.OscGeo
import Mathri.Special.BesselN.F64.OscAtan
import Mathri.Special.BesselN.F64.OscQ
import Mathri.Special.BesselN.F64.OscNear
import Mathri.Special.BesselN.F64.OscFar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {n x : Binary64} {r : ℝ}

/-- `t`, `z` and `q` as pairs, and the arctangent. -/
private theorem OIn.tzq (h : OIn n x r) (b : Bool) : ∃ q : ℝ, -1 / 3 ≤ q ∧ q ≤ -1 / 5 ∧
    Pb (oZ b (oT b n x)) (tOs n x r ^ 2) (tOs n x r ^ 2 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (tOs n x r ^ 2 / 2 ^ 53 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (tOs n x r ^ 2 / 2 ^ 90 + 1 / 2 ^ 135) ∧
    Pb (oQ b (oZ b (oT b n x))) q (45 / 100) (1 / 2 ^ 53) (1 / 2 ^ 91) ∧
    |Real.arctan (tOs n x r) - tOs n x r * (1 + tOs n x r ^ 2 * q)| ≤ 6 / 2 ^ 56 * (tOs n x r * (tOs n x r ^ 2) ^ 3) := by
  have t0 := h.t0
  have t1 := h.t1.1
  have hT := h.t_ok b
  have hZ := z_ok b t0 t1 hT
  set t := tOs n x r
  have a := atan_fit t0.le ((pow_le_pow_left₀ t0.le t1 2).trans (by norm_num))
  have z1 : t ^ 2 ≤ 33334459 / 100000000 := (pow_le_pow_left₀ t0.le t1 2).trans (by norm_num)
  obtain ⟨z, hz⟩ : ∃ z, z = t ^ 2 := ⟨_, rfl⟩
  have z0 : 0 < z := hz ▸ by positivity
  rw [← hz] at hZ z1 a ⊢
  have hd : |val (oZ b (oT b n x)).1 - z| ≤ 1 / 2 ^ 54 := by
    have e := abs_le.1 hZ.e; have l := abs_le.1 hZ.l
    rw [abs_le]; norm_num at e l ⊢; constructor <;> linarith only [e.1, e.2, l.1, l.2, z1]
  obtain ⟨p1, p2, p3⟩ := pA_ok b hZ.fh z0.le (z1.trans (by norm_num)) hd
  change Fin64 (oP b (oZ b (oT b n x))) at p1
  change |val (oP b (oZ b (oT b n x))) - _| ≤ _ at p2
  have p4 : |val (oP b (oZ b (oT b n x)))| ≤ 26 / 100 := by
    have := abs_add_le (val (oP b (oZ b (oT b n x))) - pA z) (pA z)
    rw [sub_add_cancel] at this
    exact this.trans ((add_le_add p2 p3).trans (by norm_num))
  obtain ⟨q1, q2, q3⟩ := q_ok b z0.le (z1.trans (by norm_num)) (hZ.mono (by norm_num; linarith only [z1]) (by norm_num; linarith only [z1]) (by norm_num; linarith only [z1])) p1 p4
  refine ⟨_, q2, q3, hZ, q1, ?_⟩
  set P := val (oP b (oZ b (oT b n x)))
  have w : 0 ≤ t * z ^ 3 := by positivity
  have k : |t * z ^ 3 * (P - pA z)| ≤ t * z ^ 3 * (5 / 2 ^ 56) := by rw [abs_mul, abs_of_nonneg w]; exact mul_le_mul_of_nonneg_left p2 w
  refine (le_of_eq ?_).trans ((abs_sub _ _).trans ((add_le_add a k).trans (le_of_eq (by ring))))
  congr 1; ring

/-- `arccos(n/x)` as an arctangent. -/
private theorem OIn.acos (h : OIn n x r) : Real.arccos (val n / val x) = Real.arctan (r / val n) := by
  have n0 : 0 < val n := by linarith only [h.n2]
  have x0 := h.x0
  rw [Real.arccos_eq_arctan (by positivity)]
  congr 1
  rw [show 1 - (val n / val x) ^ 2 = (r / val x) ^ 2 by rw [div_pow r, h.hr]; field_simp, Real.sqrt_sq (div_nonneg h.r0.le x0.le)]
  field_simp

private theorem OIn.acos_near (h : OIn n x r) (c : ¬OFar n x) : Real.arccos (val n / val x) = 2 * Real.arctan (tOs n x r) := by
  have n0 : 0 < val n := by linarith only [h.n2]
  have x0 := h.x0
  have r0 := h.r0
  have t0 := h.t0
  have t1 := h.t1.1
  rw [h.acos, Real.two_mul_arctan (by linarith only [t0]) (by linarith only [t1])]
  congr 1
  have e : tOs n x r * (val x + val n) = r := by rw [tOs, ite_eq_right c]; field_simp
  have w : 0 < 1 - tOs n x r ^ 2 := by have := pow_le_pow_left₀ t0.le t1 2; linarith only [this]
  rw [div_eq_div_iff n0.ne' w.ne']
  have s : 0 < (val x + val n) ^ 2 := by positivity
  refine mul_right_cancel₀ s.ne' ?_
  rw [show r * (1 - tOs n x r ^ 2) * (val x + val n) ^ 2 = r * ((val x + val n) ^ 2 - (tOs n x r * (val x + val n)) ^ 2) by ring, e,
    show 2 * tOs n x r * val n * (val x + val n) ^ 2 = 2 * val n * (val x + val n) * (tOs n x r * (val x + val n)) by ring, e, h.hr]
  ring

private theorem OIn.acos_far (h : OIn n x r) (c : OFar n x) : Real.arccos (val n / val x) = Real.pi / 2 - 2 * Real.arctan (tOs n x r) := by
  have n0 : 0 < val n := by linarith only [h.n2]
  have x0 := h.x0
  have r0 := h.r0
  have t0 := h.t0
  have t1 := h.t1.1
  rw [h.acos, Real.two_mul_arctan (by linarith only [t0]) (by linarith only [t1]), ← inv_div (val n) r, Real.arctan_inv_of_pos (by positivity)]
  congr 2
  have e : tOs n x r * (val x + r) = val n := by rw [tOs, ite_eq_left c]; field_simp
  have w : 0 < 1 - tOs n x r ^ 2 := by have := pow_le_pow_left₀ t0.le t1 2; linarith only [this]
  rw [div_eq_div_iff r0.ne' w.ne']
  have s : 0 < (val x + r) ^ 2 := by positivity
  refine mul_right_cancel₀ s.ne' ?_
  rw [show val n * (1 - tOs n x r ^ 2) * (val x + r) ^ 2 = val n * ((val x + r) ^ 2 - (tOs n x r * (val x + r)) ^ 2) by ring, e,
    show 2 * tOs n x r * r * (val x + r) ^ 2 = 2 * r * (val x + r) * (tOs n x r * (val x + r)) by ring, e]
  linear_combination -val n * h.hr

/-- **The phase**, but for `π/4`: its error is in proportion to `r`, to `r/(1 + n²/r²)`, and bounded. -/
theorem OIn.oX_ok (h : OIn n x r) (b : Bool) (g : 41 * val n ^ 2 ≤ r ^ 3) :
    Fin64 (oX b n x).1 ∧ Fin64 (oX b n x).2 ∧ 1 / 2 ^ 26 ≤ val (oX b n x).1 ∧ |val (oX b n x).2| ≤ 40 ∧ |val (oX b n x).2| ≤ val (oX b n x).1 / 2 ^ 52 ∧
      ∃ A : ℝ, |val (oX b n x).1 + val (oX b n x).2 - (r - val n * Real.arccos (val n / val x) + if OFar n x then val n * (Real.pi / 2) else 0)| ≤ A / 2 ^ 53 + 1 / 2 ^ 60 ∧
        A ≤ 21 / 1000 * r ∧ A ≤ 35 / 1000 * (r / (1 + val n ^ 2 / r ^ 2)) ∧ A ≤ 162 / 10000 * 2 ^ 32 := by
  obtain ⟨q, q0, q1, hZ, hQ, ha⟩ := h.tzq b
  have hT := h.t_ok b
  have r0 := h.r0
  have x0 := h.x0
  have t0 := h.t0
  have t1 := h.t1
  have n0 : 0 < val n := by linarith only [h.n2]
  have n31 := h.n31
  have ex : 1 + val n ^ 2 / r ^ 2 = val x ^ 2 / r ^ 2 := by rw [eq_div_iff (by positivity)]; field_simp; linarith only [h.hr]
  rw [ex]
  by_cases c : OFar n x
  · obtain ⟨g1, g2, -⟩ := h.far_geo c
    rw [h.acos_far c, ite_eq_left c]
    obtain ⟨o1, o2, o3, o4, o5, K, o6, o7, o8⟩ := h.far b c rfl rfl hT hZ hQ q0 q1
    have eX : oX b n x = oFx b n x (oT b n x) (oZ b (oT b n x)) (oQ b (oZ b (oT b n x))) := ite_eq_left c
    rw [eX]
    refine ⟨o1, o2, o3, o4, o5, ?_⟩
    generalize val (oFx b n x (oT b n x) (oZ b (oT b n x)) (oQ b (oZ b (oT b n x)))).1 + val (oFx b n x (oT b n x) (oZ b (oT b n x)) (oQ b (oZ b (oT b n x)))).2 = V at o6 ⊢
    have t1 := t1.2 c
    set t := tOs n x r
    obtain ⟨M, hM⟩ : ∃ M, M = val n * t := ⟨_, rfl⟩
    have M0 : 0 < M := hM ▸ mul_pos n0 t0
    have M1 : M ≤ 2 ^ 31 * (26796 / 100000) := hM ▸ mul_le_mul n31 t1 t0.le (by positivity)
    rw [← hM] at g1 o6
    have z3 : (t ^ 2) ^ 3 ≤ 1 / 1000 := by rw [← pow_mul]; exact (pow_le_pow_left₀ t0.le t1 6).trans (by norm_num)
    have m := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * val n by positivity)
    rw [← abs_of_pos (show 0 < 2 * val n by positivity), ← abs_mul, abs_of_pos (show 0 < 2 * val n by positivity)] at m
    have m : |2 * val n * (Real.arctan t - t * (1 + t ^ 2 * q))| ≤ 12 / 2 ^ 56 * (M * (1 / 1000)) :=
      m.trans ((le_of_eq (by rw [hM]; ring)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z3 M0.le) (by positivity)))
    have s := (abs_sub _ _).trans (add_le_add o6 m)
    have rX : 74 / 100 * r ≤ r / (val x ^ 2 / r ^ 2) := by
      rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by positivity) g2 2
      have := mul_le_mul_of_nonneg_left (show 74 / 100 * val x ^ 2 ≤ r ^ 2 by linarith only [this, sq_nonneg (val x)]) r0.le
      linarith only [this]
    have xr : val x ≤ 116 / 100 * r := by linarith only [g2, x0]
    have M2 : M ≤ 16 / 100 * r := by linarith only [g1, xr]
    norm_num at M1 o8
    refine ⟨K + M / 2 ^ 32 + M * (3 / 2000), ?_, by linarith only [o8, xr, M2, r0], by linarith only [o8, xr, M2, r0, rX], by linarith only [o7, M1]⟩
    refine (le_of_eq ?_).trans (s.trans (by norm_num; linarith only [M0]))
    congr 1
    rw [hM] at g1 ⊢
    linear_combination -g1
  · obtain ⟨g1, g2, g3, g4⟩ := h.near_geo c g
    rw [h.acos_near c, ite_eq_right c]
    have t1 := t1.1
    have z1 : tOs n x r ^ 2 ≤ 33335 / 100000 := (pow_le_pow_left₀ t0.le t1 2).trans (by norm_num)
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.near b c g rfl rfl hT hZ hQ q0 q1 z1
    have eX : oX b n x = oNx b n (oT b n x) (oZ b (oT b n x)) (oQ b (oZ b (oT b n x))) (oR b n x) := ite_eq_right c
    rw [eX]
    refine ⟨o1, o2, o3, o4, o5, ?_⟩
    generalize val (oNx b n (oT b n x) (oZ b (oT b n x)) (oQ b (oZ b (oT b n x))) (oR b n x)).1 + val (oNx b n (oT b n x) (oZ b (oT b n x)) (oQ b (oZ b (oT b n x))) (oR b n x)).2 = V at o6 ⊢
    have e : tOs n x r * (val x + val n) = r := by rw [tOs, ite_eq_right c]; field_simp
    set t := tOs n x r
    obtain ⟨z, hz⟩ : ∃ z, z = t ^ 2 := ⟨_, rfl⟩
    have z0 : 0 < z := hz ▸ by positivity
    have zx : z * (val x + val n) = val x - val n := by
      refine mul_right_cancel₀ (show val x + val n ≠ 0 by positivity) ?_
      rw [h.prod, ← e, hz]; ring
    rw [← hz] at g1 g2 z1 ha o6
    have m := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * val n by positivity)
    rw [← abs_of_pos (show 0 < 2 * val n by positivity), ← abs_mul, abs_of_pos (show 0 < 2 * val n by positivity)] at m
    have s := (abs_add_le _ _).trans (add_le_add o6 m)
    have f1 : z * (1 - z) ≤ 33335 / 100000 * (1 - 33335 / 100000) := by
      have := mul_nonneg (show 0 ≤ 33335 / 100000 - z by linarith only [z1]) (show 0 ≤ 1 - 33335 / 100000 - z by linarith only [z1])
      linarith only [this]
    have f2 : z ^ 2 ≤ (33335 / 100000) ^ 2 := pow_le_pow_left₀ z0.le z1 2
    have f3 : z ^ 3 * (1 - z) ≤ 24698 / 1000000 := by
      rw [show z ^ 3 * (1 - z) = z ^ 2 * (z * (1 - z)) by ring]
      exact (mul_le_mul f2 f1 (mul_nonneg z0.le (by linarith only [z1])) (by positivity)).trans (by norm_num)
    have B : r * (3 / 4 * (z ^ 3 * (1 - z)) + z / 2 ^ 33) ≤ r * (18524 / 1000000) := mul_le_mul_of_nonneg_left (by norm_num; linarith only [f3, z1]) r0.le
    refine ⟨r * (3 / 4 * (z ^ 3 * (1 - z)) + z / 2 ^ 33), ?_, by linarith only [B, r0], ?_, by linarith only [B, g4, n31]⟩
    · refine (le_of_eq ?_).trans (s.trans ((le_of_eq ?_).trans (le_add_of_nonneg_right (by positivity))))
      · congr 1; linear_combination g1
      · linear_combination (6 / 2 ^ 56 * z ^ 3) * g1
    · have ez : r ^ 2 * (1 + z) ^ 2 = 4 * z * val x ^ 2 := by
        have a1 : (1 + z) * (val x + val n) = 2 * val x := by linear_combination zx
        have a2 : r ^ 2 = z * (val x + val n) ^ 2 := by rw [← e, hz]; ring
        rw [a2]; linear_combination z * ((1 + z) * (val x + val n) + 2 * val x) * a1
      have er : r / (val x ^ 2 / r ^ 2) = r * (4 * z / (1 + z) ^ 2) := by
        rw [div_div_eq_mul_div, mul_div_assoc]; congr 1
        rw [div_eq_div_iff (by positivity) (by positivity)]; exact ez
      rw [er, show 35 / 1000 * (r * (4 * z / (1 + z) ^ 2)) = r * (35 / 1000 * (4 * z / (1 + z) ^ 2)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ r0.le
      rw [show (35 : ℝ) / 1000 * (4 * z / (1 + z) ^ 2) = 14 / 100 * z / (1 + z) ^ 2 by ring, le_div_iff₀ (by positivity)]
      have f4 : 3 / 4 * (z * (z * (1 - z))) + 1 / 2 ^ 33 ≤ 56 / 1000 := by
        have := mul_le_mul z1 f1 (mul_nonneg z0.le (by linarith only [z1])) (by norm_num)
        norm_num at this ⊢; linarith only [this]
      have f5 : (1 + z) ^ 2 ≤ (133335 / 100000) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [z1]) 2
      have f6 := mul_le_mul f4 f5 (by positivity) (by norm_num)
      have f7 := mul_le_mul_of_nonneg_left (f6.trans (by norm_num : _ ≤ (14 : ℝ) / 100)) z0.le
      linarith only [f7]

end Mathri.Special.BesselN.F64
