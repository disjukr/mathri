/-
The phase of the far path against its value at `t = 2^s/a` (`far_phase`): the computed `Y` is `t·ρ`, `ρ` about `1`, and `e` is `1 - ρ`.
-/
module

public import Mathri.Special.BesselJ.F64.FarPhF

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The phase `t·(c0 + cl) + t³·Q(t²)`. -/
noncomputable def phi (c0 cl : Binary64) (ws : List ℕ) (t : ℝ) : ℝ := t * (val c0 + val cl) + t * (t * t) * pvF (fls ws) (t * t)

theorem pvF_lip {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : ∀ cs : List Binary64, |pvF cs u - pvF cs v| ≤ cs.length * absF cs * |u - v|
  | [] => by simp [pvF]
  | c :: cs => by
    have ih := pvF_lip hu hv cs
    have h1 := abs_pvF_le hv cs
    have a0 : 0 ≤ absF cs := (abs_nonneg _).trans h1
    show |(val c + u * pvF cs u) - (val c + v * pvF cs v)| ≤ ((cs.length + 1 : ℕ) : ℝ) * (|val c| + absF cs) * |u - v|
    rw [show (val c + u * pvF cs u) - (val c + v * pvF cs v) = u * (pvF cs u - pvF cs v) + (u - v) * pvF cs v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b1 := mul_le_mul hu ih (abs_nonneg _) zero_le_one
    have b2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (u - v))
    have b3 := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (cs.length : ℝ) + 1) (abs_nonneg (val c))) (abs_nonneg (u - v))
    push_cast
    linarith only [b1, b2, b3]

/-- `ρ(1 + e)` is `1` to second order. -/
private theorem rho {ρ e : ℝ} (h1 : |ρ - 1| ≤ 1 / 2 ^ 52) (h2 : |e - (1 - ρ)| ≤ 1 / 2 ^ 96) : |ρ * (1 + e) - 1| ≤ 1 / 2 ^ 94 := by
  rw [show ρ * (1 + e) - 1 = -((ρ - 1) * (ρ - 1)) + (ρ - 1) * (e - (1 - ρ)) + (e - (1 - ρ)) by ring]
  have a := mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
  have b := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at a b
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_neg]
  linarith only [a, b, h2]

/-- The cubic term at `tρ` and at `t`. -/
private theorem cub {t ρ A : ℝ} {ws : List ℕ} (t0 : 0 ≤ t) (t1 : t ≤ 8 / 11) (h1 : |ρ - 1| ≤ 1 / 2 ^ 52) (n : ws.length ≤ 8)
    (hA : absF (fls ws) ≤ A) :
    |t * ρ * (t * ρ * (t * ρ)) * pvF (fls ws) (t * ρ * (t * ρ)) - t * (t * t) * pvF (fls ws) (t * t)| ≤ t * ((8 / 11) ^ 2 * (49 / 4 / 2 ^ 52 * A)) := by
  have r := abs_le.1 h1
  have r1 : |ρ| ≤ 1 + 1 / 2 ^ 52 := by rw [abs_le]; constructor <;> linarith only [r.1, r.2]
  have tt0 := mul_nonneg t0 t0
  have tt : t * t ≤ (8 / 11) ^ 2 := by rw [pow_two]; exact mul_le_mul t1 t1 t0 (by norm_num)
  have e1 : t * ρ * (t * ρ) - t * t = t * t * ((ρ - 1) * (ρ - 1) + 2 * (ρ - 1)) := by ring
  have q := mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
  have e2 : |(ρ - 1) * (ρ - 1) + 2 * (ρ - 1)| ≤ 17 / 8 / 2 ^ 52 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]; linarith only [q, h1]
  have e3 : |t * ρ * (t * ρ) - t * t| ≤ t * t * (17 / 8 / 2 ^ 52) := by
    rw [e1, abs_mul, abs_of_nonneg tt0]; exact mul_le_mul_of_nonneg_left e2 tt0
  have v1 : |t * t| ≤ 1 := by rw [abs_of_nonneg tt0]; exact tt.trans (by norm_num)
  have u1 : |t * ρ * (t * ρ)| ≤ 1 := by
    have := abs_add_le (t * ρ * (t * ρ) - t * t) (t * t)
    rw [sub_add_cancel, abs_of_nonneg tt0] at this
    linarith only [this, tt, e3]
  have L := pvF_lip u1 v1 (fls ws)
  have hn : ((fls ws).length : ℝ) ≤ 8 := by have : (fls ws).length ≤ 8 := by simpa [fls] using n
                                            exact_mod_cast this
  have A0 : 0 ≤ absF (fls ws) := (abs_nonneg _).trans (abs_pvF_le v1 _)
  have L' : |pvF (fls ws) (t * ρ * (t * ρ)) - pvF (fls ws) (t * t)| ≤ 8 * A * (t * t * (17 / 8 / 2 ^ 52)) :=
    L.trans (mul_le_mul (mul_le_mul hn hA A0 (by norm_num)) e3 (abs_nonneg _) (by linarith only [A0, hA]))
  have P := (abs_pvF_le u1 (fls ws)).trans hA
  -- `ρ³ - 1`
  have c3 : |ρ * ρ * ρ - 1| ≤ 13 / 4 / 2 ^ 52 := by
    rw [show ρ * ρ * ρ - 1 = (ρ - 1) * ((ρ - 1) * (ρ - 1)) + 3 * ((ρ - 1) * (ρ - 1)) + 3 * (ρ - 1) by ring]
    have q3 := mul_le_mul h1 q (by positivity) (by norm_num)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul, Nat.abs_ofNat]
    linarith only [q, q3, h1]
  rw [show t * ρ * (t * ρ * (t * ρ)) * pvF (fls ws) (t * ρ * (t * ρ)) - t * (t * t) * pvF (fls ws) (t * t) =
    t * (t * t * ((ρ * ρ * ρ - 1) * pvF (fls ws) (t * ρ * (t * ρ)) + (pvF (fls ws) (t * ρ * (t * ρ)) - pvF (fls ws) (t * t)))) by ring,
    abs_mul, abs_of_nonneg t0, abs_mul, abs_of_nonneg tt0]
  refine mul_le_mul_of_nonneg_left ?_ t0
  have A1 : 0 ≤ A := A0.trans hA
  have w : |(ρ * ρ * ρ - 1) * pvF (fls ws) (t * ρ * (t * ρ)) + (pvF (fls ws) (t * ρ * (t * ρ)) - pvF (fls ws) (t * t))| ≤ 49 / 4 / 2 ^ 52 * A := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have w1 := mul_le_mul c3 P (abs_nonneg _) (by norm_num)
    have w2 := mul_le_mul_of_nonneg_right tt (mul_nonneg A1 (by norm_num : (0 : ℝ) ≤ 17 / 2 ^ 52))
    linarith only [w1, w2, L', A1]
  exact mul_le_mul tt w (abs_nonneg _) (by norm_num)

/-- **The phase.** -/
theorem far_phase (b j : Bool) {c0 cl Y e : Binary64} {ws : List ℕ} (P : PhOK j c0 cl ws) (hc : |val c0| ≤ if j then 1 / 64 else 3 / 256) (fY : Fin64 Y)
    (fe : Fin64 e) {t ρ : ℝ} (t0 : 0 < t) (t1 : t ≤ if j then 128 / 255 else 8 / 11) (hY : val Y = t * ρ) (h1 : |ρ - 1| ≤ 1 / 2 ^ 52)
    (h2 : |val e - (1 - ρ)| ≤ 1 / 2 ^ 96) :
    Fin64 (phF b c0 cl ws Y e).1 ∧ Fin64 (phF b c0 cl ws Y e).2 ∧ |val (phF b c0 cl ws Y e).1| ≤ 853 / 100000 ∧
      |val (phF b c0 cl ws Y e).2| ≤ 1 / 2 ^ 58 ∧ |phi c0 cl ws t| ≤ 8525 / 1000000 ∧
      |val (phF b c0 cl ws Y e).1 + val (phF b c0 cl ws Y e).2 - phi c0 cl ws t| ≤ 21 / 4 / 2 ^ 67 := by
  have r := abs_le.1 h1
  have t2 : t ≤ 8 / 11 := t1.trans (by split_ifs <;> norm_num)
  have Y0 : 0 < val Y := by rw [hY]; exact mul_pos t0 (by linarith only [r.1])
  have Y1 : val Y ≤ t * (1 + 1 / 2 ^ 52) := by rw [hY]; exact mul_le_mul_of_nonneg_left (by linarith only [r.2]) t0.le
  have Y2 : val Y ≤ if j then 129 / 256 else 187 / 256 := by
    refine Y1.trans ((mul_le_mul_of_nonneg_right t1 (by norm_num)).trans ?_)
    split_ifs <;> norm_num
  have he : |val e| ≤ 1 / 2 ^ 51 := by
    have a := abs_add_le (val e - (1 - ρ)) (1 - ρ)
    rw [sub_add_cancel, abs_sub_comm 1 ρ] at a
    linarith only [a, h1, h2]
  obtain ⟨F1, F2, H1, H2⟩ := phF_spec b j P fY fe Y0 Y2 he
  have cu := cub t0.le t2 h1 P.n P.A
  have rr := rho h1 h2
  have l := P.l
  have z : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have c64 : |val c0| ≤ 1 / 64 := P.h1
  -- the linear terms
  have d1 : |t * val c0 * (ρ * (1 + val e) - 1)| ≤ t * (1 / 64) * (1 / 2 ^ 94) := by
    rw [abs_mul, abs_mul, abs_of_pos t0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left c64 t0.le) rr (abs_nonneg _) (by positivity)
  have d2 : |t * val cl * (ρ - 1)| ≤ t * (1 / 2 ^ 58) * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_mul, abs_of_pos t0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left l t0.le) h1 (abs_nonneg _) (by positivity)
  have key : |val (phF b c0 cl ws Y e).1 + val (phF b c0 cl ws Y e).2 - phi c0 cl ws t| ≤ 21 / 4 / 2 ^ 67 := by
    rw [show val (phF b c0 cl ws Y e).1 + val (phF b c0 cl ws Y e).2 - phi c0 cl ws t =
      (val (phF b c0 cl ws Y e).1 + val (phF b c0 cl ws Y e).2 -
        (val Y * (val c0 + val c0 * val e + val cl) + val Y * (val Y * val Y) * pvF (fls ws) (val Y * val Y))) +
      t * val c0 * (ρ * (1 + val e) - 1) + t * val cl * (ρ - 1) +
      (t * ρ * (t * ρ * (t * ρ)) * pvF (fls ws) (t * ρ * (t * ρ)) - t * (t * t) * pvF (fls ws) (t * t)) by rw [phi, hY]; ring]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    cases j
    · rw [ite_eq_right Bool.false_ne_true] at t1 cu
      linarith only [H2, d1, d2, cu, Y1, t1, z, t0]
    · rw [ite_eq_left rfl] at t1 cu
      linarith only [H2, d1, d2, cu, Y1, t1, z, t0]
  have Φ : |phi c0 cl ws t| ≤ 8525 / 1000000 := by
    have tt : |t * t| ≤ (8 / 11) ^ 2 := by rw [abs_mul_self, pow_two]; exact mul_le_mul t2 t2 t0.le (by norm_num)
    have q := (abs_pvF_le (tt.trans (by norm_num)) (fls ws)).trans P.A
    have q' : |t * (t * t) * pvF (fls ws) (t * t)| ≤ (if j then 128 / 255 else 8 / 11) * (8 / 11) ^ 2 * (if j then 1 / 96400 else 1 / 180400) := by
      rw [abs_mul, abs_mul, abs_of_pos t0]
      exact mul_le_mul (mul_le_mul t1 tt (abs_nonneg _) (by split_ifs <;> norm_num)) q (abs_nonneg _) (by split_ifs <;> norm_num)
    have q'' : |t * (val c0 + val cl)| ≤ (if j then 128 / 255 else 8 / 11) * ((if j then 1 / 64 else 3 / 256) + 1 / 2 ^ 58) := by
      rw [abs_mul, abs_of_pos t0]
      exact mul_le_mul t1 ((abs_add_le (val c0) (val cl)).trans (add_le_add hc l)) (abs_nonneg _) (by split_ifs <;> norm_num)
    unfold phi
    refine (abs_add_le _ _).trans ((add_le_add q'' q').trans ?_)
    split_ifs <;> norm_num
  refine ⟨F1, F2, ?_, H1.trans ?_, Φ, key⟩
  · have a := abs_add_le (val (phF b c0 cl ws Y e).1 + val (phF b c0 cl ws Y e).2 - phi c0 cl ws t) (phi c0 cl ws t - val (phF b c0 cl ws Y e).2)
    rw [show val (phF b c0 cl ws Y e).1 + val (phF b c0 cl ws Y e).2 - phi c0 cl ws t + (phi c0 cl ws t - val (phF b c0 cl ws Y e).2) =
      val (phF b c0 cl ws Y e).1 by ring] at a
    have a' := abs_sub (phi c0 cl ws t) (val (phF b c0 cl ws Y e).2)
    linarith only [a, a', H1, Φ, key, Y1, t2, z]
  · linarith only [Y1, t2, z]

end Mathri.Special.BesselJ.F64
