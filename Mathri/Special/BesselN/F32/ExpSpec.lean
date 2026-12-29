/-
**Below the transition region: the binary32 `J_n` and `Y_n`** (`expJ_spec`, `expY_spec`): for every `n` from 16 to `2^32 - 1` and every
binary32 `x > 0` that passes `tstE`, the binary64 value `expF` is within `2^-26·(|f| + 2·|D|)` of `f = J_n(x)` or `Y_n(x)`, `D = x·f'(x)`,
with FMA or without; or both are below `2^-200` in magnitude (`J_n`), or below `-2^200` (`Y_n`).
-/
module

public import Mathri.Special.BesselN.F32.ExpFn
public import Mathri.Special.BesselN.F32.TrnTst
public import Mathri.Special.BesselN.Osc
import Mathri.Special.BesselN.F32.ExpArg
import Mathri.Special.BesselN.F32.ExpPoly
import Mathri.Special.BesselN.ExpRelJ
import Mathri.Special.BesselN.ExpRelY
import Mathri.Special.BesselN.Order
import Mathri.Real.PiBounds
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselJ Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## The product -/

private theorem mul_err {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 1000) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 1075 := by
  have f := mul_fin fa fb (h.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  rw [mul_val f]
  have := roundAt_err (val a * val b)
  rw [show (2 : ℝ) ^ 53 = 9007199254740992 by norm_num]
  rwa [u_eq, show η = 1 / 2 ^ 1075 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl] at this

private theorem exp_bd : (2 : ℝ) ^ 280 ≤ Real.exp 198 ∧ Real.exp 200 ≤ 2 ^ 300 := by
  constructor
  · refine le_trans ?_ (le_trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 198) (le_of_eq (by rw [← Real.exp_nat_mul]; norm_num)))
    norm_num
  · refine le_trans (le_trans (le_of_eq (by rw [← Real.exp_nat_mul]; norm_num)) (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 200)) ?_
    norm_num

/-- The product of the amplitude, the polynomial and the exponential. -/
private theorem prod_ok {k p h : Binary64} {c P H : ℝ} (fk : Fin64 k) (ek : Rl (val k) c 5) (c1 : |c| ≤ 1) (fp : Fin64 p) (hp : |val p - 1| ≤ 3 / 10)
    (fh : Fin64 h) (hh : |val h| ≤ 200) (eP : P = val p) (eH : H = val h) :
    Fin64 (k * p * Mathri.Exp.expE T512 .nearest h) ∧
      |val (k * p * Mathri.Exp.expE T512 .nearest h) - c * P * Real.exp H| ≤ Real.exp H * (1 / 2 ^ 48 * |c| + 1 / 2 ^ 1000) + 1 / 2 ^ 1000 := by
  subst eP eH
  obtain ⟨fe, ee, -⟩ := Mathri.Exp.expE_spec tab512OK .nearest fh (hh.trans_lt (by norm_num))
  have E0 := Real.exp_pos (val h)
  have E1 : Real.exp (val h) ≤ 2 ^ 300 := (Real.exp_le_exp.2 (abs_le.1 hh).2).trans exp_bd.2
  set E := Real.exp (val h)
  set e := Mathri.Exp.expE T512 .nearest h
  have p1 : |val p| ≤ 13 / 10 := by rw [abs_le] at hp ⊢; constructor <;> linarith only [hp.1, hp.2]
  rw [Rl] at ek
  have k1 : |val k| ≤ 2 * |c| := by
    have := abs_sub_abs_le_abs_sub (val k) c
    norm_num at ek; linarith only [this, ek, abs_nonneg c]
  have c0 := abs_nonneg c
  have kp : |val k * val p| ≤ 26 / 10 * |c| := by
    rw [abs_mul]
    exact (mul_le_mul k1 p1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have b3 : (3 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num : (3 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b4 : (2 : ℝ) ^ 302 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have small : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have sm2 : 4 * ((1 : ℝ) / 2 ^ 1075) ≤ 1 / 2 ^ 1000 := by
    rw [show 4 * ((1 : ℝ) / 2 ^ 1075) = 1 / 2 ^ 1073 by rw [show (2 : ℝ) ^ 1075 = 2 ^ 1073 * 4 by rw [pow_add _ 1073 2]; norm_num]; field_simp]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have T0 : (0 : ℝ) < 1 / 2 ^ 1075 := by positivity
  obtain ⟨f1, e1⟩ := mul_err fk fp (kp.trans (le_trans (by linarith only [c1]) b3))
  have d1 : |val (k * p) - c * val p| ≤ 10 / 2 ^ 53 * |c| + 1 / 2 ^ 1075 := by
    have t := abs_add_le (val (k * p) - val k * val p) ((val k - c) * val p)
    have m : |(val k - c) * val p| ≤ 5 / 2 ^ 53 * |c| * (13 / 10) := by rw [abs_mul]; exact mul_le_mul ek p1 (abs_nonneg _) (by positivity)
    rw [show val (k * p) - val k * val p + (val k - c) * val p = val (k * p) - c * val p by ring] at t
    generalize (1 : ℝ) / 2 ^ 1075 = T at *
    norm_num [-abs_mul] at m e1 kp ⊢; linarith only [t, m, e1, kp, c0]
  have ab := (abs_le.1 ee)
  have e2 : |val e| ≤ 101 / 100 * E := by rw [abs_le]; norm_num at ab; constructor <;> linarith only [ab.1, ab.2, E0]
  have cP : |c * val p| ≤ 13 / 10 * |c| := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left p1 c0).trans (le_of_eq (by ring))
  have d2 : |val (k * p) * val e - c * val p * E| ≤ E * (14 / 2 ^ 53 * |c| + 2 * (1 / 2 ^ 1075)) := by
    have t := abs_add_le ((val (k * p) - c * val p) * val e) (c * val p * (val e - E))
    have m1 : |(val (k * p) - c * val p) * val e| ≤ (10 / 2 ^ 53 * |c| + 1 / 2 ^ 1075) * (101 / 100 * E) := by
      rw [abs_mul]; exact mul_le_mul d1 e2 (abs_nonneg _) (by positivity)
    have m2 : |c * val p * (val e - E)| ≤ 13 / 10 * |c| * (5 / 2 ^ 54 * E) := by
      rw [abs_mul]; exact mul_le_mul cP ee (abs_nonneg _) (by positivity)
    rw [show (val (k * p) - c * val p) * val e + c * val p * (val e - E) = val (k * p) * val e - c * val p * E by ring] at t
    have cE := mul_nonneg c0 E0.le
    generalize (1 : ℝ) / 2 ^ 1075 = T at *
    have TE := mul_nonneg T0.le E0.le
    norm_num [-abs_mul] at m1 m2 ⊢; linarith only [t, m1, m2, cE, TE]
  have d3 : |c * val p * E| ≤ 13 / 10 * |c| * E := by rw [abs_mul, abs_of_pos E0]; exact mul_le_mul_of_nonneg_right cP E0.le
  have d4 : |val (k * p) * val e| ≤ E * (2 * |c| + 2 * (1 / 2 ^ 1075)) := by
    have t := abs_sub_abs_le_abs_sub (val (k * p) * val e) (c * val p * E)
    have cE := mul_nonneg c0 E0.le
    generalize (1 : ℝ) / 2 ^ 1075 = T at *
    norm_num [-abs_mul] at d2 ⊢; linarith only [t, d2, d3, cE]
  obtain ⟨f2, e3⟩ := mul_err f1 fe (d4.trans ((mul_le_mul E1 (show _ ≤ (4 : ℝ) by
    generalize (1 : ℝ) / 2 ^ 1075 = T at *
    norm_num at small; linarith only [small, c1]) (by positivity) (by positivity)).trans ((le_of_eq (by norm_num)).trans b4)))
  refine ⟨f2, ?_⟩
  have t := abs_sub_le (val (k * p * e)) (val (k * p) * val e) (c * val p * E)
  have cE := mul_nonneg c0 E0.le
  have m := mul_le_mul_of_nonneg_left sm2 E0.le
  generalize (1 : ℝ) / 2 ^ 1075 = T at *
  generalize (1 : ℝ) / 2 ^ 1000 = T' at *
  have TE := mul_nonneg T0.le E0.le
  norm_num [-abs_mul] at e3 d2 d4 ⊢; linarith only [t, e3, d2, d4, cE, TE, m, sm2, T0]

private theorem exp_one2 {x : ℝ} (h : |x| ≤ 113 / 100) : |Real.exp x - 1| ≤ 2 * |x| := by
  rcases le_total x 0 with c | c
  · have a := Real.add_one_le_exp x
    have b := Real.exp_le_one_iff.2 c
    rw [abs_of_nonpos c, abs_of_nonpos (by linarith only [b])]; linarith only [a, c]
  · rw [abs_of_nonneg c] at h ⊢
    have b := Real.one_le_exp c
    rw [abs_of_nonneg (by linarith only [b])]
    have e := Real.exp_bound' (x := x / 2) (by positivity) (by linarith only [h]) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    set y := x / 2 with hy
    have y0 : 0 ≤ y := by positivity
    have y1 : y ≤ 565 / 1000 := by rw [hy]; linarith only [h]
    have q : y ^ 2 ≤ 565 / 1000 * y := by rw [sq]; exact mul_le_mul_of_nonneg_right y1 y0
    have q3 : y ^ 3 ≤ (565 / 1000) ^ 2 * y := by
      calc y ^ 3 = y ^ 2 * y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y0 y1 2) y0
    have e1 : Real.exp y ≤ 1 + 1354 / 1000 * y := by norm_num at q3; linarith only [e, q, q3, y0]
    have e2 := pow_le_pow_left₀ (Real.exp_pos y).le e1 2
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * y = x by rw [hy]; push_cast; ring] at e2
    have ex : x = 2 * y := by rw [hy]; ring
    rw [ex] at e2 ⊢
    linarith only [e2, q, y0]

/-- From the parts to the relative error. -/
private theorem rel_all {A E₀ E W P v f δ θ p m t : ℝ} (E0 : 0 < E₀) (hE : |E - E₀| ≤ θ * E₀) (hE' : 0 ≤ E) (hW : m ≤ W) (m0 : 0 < m) (θ0 : 0 ≤ θ)
    (p0 : 0 ≤ p) (hF : |A * E₀ * W - f| ≤ δ * |f|) (hP : |P - W| ≤ p) (hv : |v - A * P * E| ≤ E * (1 / 2 ^ 48 * |A| + t) + t)
    (t1 : t ≤ 1 / 2 ^ 60 * |A|) (t2 : t ≤ 1 / 2 ^ 60 * (|A| * E₀)) :
    |v - f| ≤ (δ + (1 + δ) * ((1 + θ) * (p + 1 / 2 ^ 47) / m + θ)) * |f| := by
  have W0 : 0 < W := m0.trans_le hW
  have A0 := abs_nonneg A
  have e1 : E ≤ (1 + θ) * E₀ := by linarith only [(abs_le.1 hE).2]
  have B0 : 0 ≤ |A| * E₀ := mul_nonneg A0 E0.le
  have BW : |A| * E₀ * W ≤ (1 + δ) * |f| := by
    have := abs_sub_abs_le_abs_sub (A * E₀ * W) f
    rw [abs_mul, abs_mul, abs_of_pos E0, abs_of_pos W0] at this
    linarith only [this, hF]
  have B1 : |A| * E₀ ≤ (1 + δ) * |f| / m := by
    rw [le_div_iff₀ m0]; exact (mul_le_mul_of_nonneg_left hW B0).trans BW
  have a1 : |A * (P * E - W * E₀)| ≤ |A| * E₀ * ((1 + θ) * p) + |A| * E₀ * W * θ := by
    rw [abs_mul, show P * E - W * E₀ = (P - W) * E + W * (E - E₀) by ring]
    have t := abs_add_le ((P - W) * E) (W * (E - E₀))
    rw [abs_mul, abs_mul, abs_of_nonneg hE', abs_of_pos W0] at t
    have u1 := mul_le_mul hP e1 hE' p0
    have u2 := mul_le_mul_of_nonneg_left hE W0.le
    exact (mul_le_mul_of_nonneg_left (t.trans (add_le_add u1 u2)) A0).trans (le_of_eq (by ring))
  have a2 : E * (1 / 2 ^ 48 * |A| + t) + t ≤ |A| * E₀ * ((1 + θ) * (1 / 2 ^ 47)) := by
    have u1 := mul_le_mul e1 (show 1 / 2 ^ 48 * |A| + t ≤ (1 / 2 ^ 48 + 1 / 2 ^ 60) * |A| by linarith only [t1]) 
    have u2 : E * (1 / 2 ^ 48 * |A| + t) ≤ (1 + θ) * E₀ * ((1 / 2 ^ 48 + 1 / 2 ^ 60) * |A|) :=
      (mul_le_mul_of_nonneg_left (by linarith only [t1]) hE').trans (mul_le_mul_of_nonneg_right e1 (by positivity))
    have u3 := mul_nonneg B0 θ0
    norm_num at u2 t2 ⊢; linarith only [u2, t2, u3, B0]
  have t := abs_add_three (v - A * P * E) (A * (P * E - W * E₀)) (A * E₀ * W - f)
  rw [show v - A * P * E + A * (P * E - W * E₀) + (A * E₀ * W - f) = v - f by ring] at t
  have k1 := mul_le_mul_of_nonneg_right B1 (by positivity : 0 ≤ (1 + θ) * (p + 1 / 2 ^ 47))
  have k2 := mul_le_mul_of_nonneg_right BW θ0
  have k3 : (δ + (1 + δ) * ((1 + θ) * (p + 1 / 2 ^ 47) / m + θ)) * |f| =
      δ * |f| + (1 + δ) * |f| / m * ((1 + θ) * (p + 1 / 2 ^ 47)) + (1 + δ) * |f| * θ := by ring
  rw [k3]
  linarith only [t, hv, a1, a2, hF, k1, k2]

/-- The last steps, for both functions: `σ = 1` or `-1`. -/
private theorem fin_core {k u p h : Binary64} {c σ r η W f δ pb m : ℝ} (hσ : |σ| = 1) (fk : Fin64 k) (ek : Rl (val k) c 1) (c0 : 3 / 10 ≤ |c|) (c1 : |c| ≤ 1)
    (r0 : 49 / 5 ≤ r) (r1 : r ≤ 2 ^ 32) (fu : Fin64 u) (eu : Rl (val u) (1 / r) (37 / 10)) (fp : Fin64 p) (hp : |val p - 1| ≤ 3 / 10)
    (hP : |val p - W| ≤ pb) (hW : m ≤ W) (m0 : 0 < m) (hF : |c * (√(1 / r) * Real.exp (σ * η) * W) - f| ≤ δ * |f|)
    (fh : Fin64 h) (hh : |val h| ≤ 200) (η0 : 0 ≤ η) :
    (1 / 2 ^ 16 ≤ √(1 / r) ∧ √(1 / r) ≤ 1) ∧ Fin64 (k * ExecFloat.Binary.sqrt u * p * Mathri.Exp.expE T512 .nearest h) ∧
      |val (k * ExecFloat.Binary.sqrt u * p * Mathri.Exp.expE T512 .nearest h) - c * √(1 / r) * val p * Real.exp (val h)| ≤
        Real.exp (val h) * (1 / 2 ^ 48 * |c * √(1 / r)| + 1 / 2 ^ 1000) + 1 / 2 ^ 1000 ∧
      (|val h - σ * η| ≤ (51900 + 288 * r) / 2 ^ 40 → η ≤ 202 →
        |val (k * ExecFloat.Binary.sqrt u * p * Mathri.Exp.expE T512 .nearest h) - f| ≤
          (δ + (1 + δ) * ((1 + (103800 + 576 * r) / 2 ^ 40) * (pb + 1 / 2 ^ 47) / m + (103800 + 576 * r) / 2 ^ 40)) * |f|) := by
  have rp : 0 < r := by linarith only [r0]
  have s0 : 1 / 2 ^ 16 ≤ √(1 / r) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ rp]; norm_num at r1 ⊢; linarith only [r1]
  have s1 : √(1 / r) ≤ 1 := Real.sqrt_le_one.2 (by rw [div_le_one rp]; linarith only [r0])
  have sp : 0 < √(1 / r) := lt_of_lt_of_le (by positivity) s0
  obtain ⟨fs, es⟩ := rl_sqrt fu eu (by norm_num) (by positivity) (.inr (by
    rw [abs_of_pos sp]
    exact ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans s0, s1.trans (one_le_pow₀ (by norm_num))⟩))
  have a0 : 1 / 2 ^ 18 ≤ |c * √(1 / r)| := by
    rw [abs_mul, abs_of_pos sp]; exact le_trans (by norm_num) (mul_le_mul c0 s0 (by positivity) (abs_nonneg c))
  have a1 : |c * √(1 / r)| ≤ 1 := by rw [abs_mul, abs_of_pos sp]; exact (mul_le_mul c1 s1 sp.le zero_le_one).trans_eq (one_mul 1)
  obtain ⟨f1, e1⟩ := rl_mul fk fs ek es (by norm_num) (by norm_num) (by norm_num) (.inr
    ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans a0, a1.trans (one_le_pow₀ (by norm_num))⟩)
  obtain ⟨f2, e2⟩ := prod_ok f1 (e1.mono (by norm_num)) a1 fp hp fh hh rfl rfl
  refine ⟨⟨s0, s1⟩, f2, e2, fun hd hη => ?_⟩
  have E0 := Real.exp_pos (σ * η)
  have pb0 : 0 ≤ pb := (abs_nonneg _).trans hP
  refine rel_all (A := c * √(1 / r)) E0 ?_ (Real.exp_pos _).le hW m0 (by positivity) pb0 ?_ hP e2 ?_ ?_
  · rw [show val h = σ * η + (val h - σ * η) by ring, Real.exp_add, show Real.exp (σ * η) * Real.exp (val h - σ * η) - Real.exp (σ * η) =
      (Real.exp (val h - σ * η) - 1) * Real.exp (σ * η) by ring, abs_mul, abs_of_pos E0]
    refine mul_le_mul_of_nonneg_right ?_ E0.le
    refine (exp_one2 (hd.trans ?_)).trans ((mul_le_mul_of_nonneg_left hd (by norm_num)).trans (le_of_eq (by ring)))
    norm_num at r1 ⊢; linarith only [r1]
  · rw [show c * √(1 / r) * Real.exp (σ * η) * W = c * (√(1 / r) * Real.exp (σ * η) * W) by ring]; exact hF
  · have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 78 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at this a0 ⊢; linarith only [this, a0]
  · have x0 : -202 ≤ σ * η := by
      have := neg_abs_le (σ * η); rw [abs_mul, hσ, one_mul, abs_of_nonneg η0] at this; linarith only [this, hη]
    have x1 : 1 / 2 ^ 304 ≤ Real.exp (σ * η) := by
      refine le_trans ?_ (Real.exp_le_exp.2 x0)
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (Real.exp_pos _) ?_
      refine le_trans (le_trans (le_of_eq (by rw [← Real.exp_nat_mul]; norm_num)) (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 202)) ?_
      norm_num
    have m := mul_le_mul a0 x1 (by positivity) (abs_nonneg _)
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 18 * (1 / 2 ^ 304)) := by
      rw [show (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 18 * (1 / 2 ^ 304)) = 1 / 2 ^ 382 by norm_num]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (mul_le_mul_of_nonneg_left m (by positivity))

/-! ## The constants -/

private theorem s2p : |√(2 / Real.pi) - 0x19884533d43651 / 2 ^ 53| ≤ 1 / 2 ^ 54 := by
  obtain ⟨p0, p1⟩ := Mathri.Real.pi_mem96
  have hπ := Real.pi_pos
  rw [abs_le]
  constructor
  · have h : 0x19884533d43651 / 2 ^ 53 - 1 / 2 ^ 54 ≤ √(2 / Real.pi) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hπ]
      exact le_trans (mul_le_mul_of_nonneg_left p1 (by positivity)) (by norm_num)
    linarith only [h]
  · have h : √(2 / Real.pi) ≤ 0x19884533d43651 / 2 ^ 53 + 1 / 2 ^ 54 := by
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ hπ]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left p0 (by positivity))
    linarith only [h]

private theorem kJ_ok : (Fin64 (f64w 0x3fd9884533d43651) ∧ Rl (val (f64w 0x3fd9884533d43651)) cJ 1) ∧ 3 / 10 ≤ |cJ| ∧ |cJ| ≤ 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fd9884533d43651) (q := 0x19884533d43651 / 2 ^ 54) (by decide +kernel)
  have a := abs_le.1 s2p
  rw [cJ]
  generalize √(2 / Real.pi) = s at *
  norm_num at a
  have c0 : 3 / 10 ≤ s / 2 := by linarith only [a.1]
  have c1 : s / 2 ≤ 1 := by linarith only [a.2]
  rw [Rl, abs_of_nonneg (by linarith only [c0] : 0 ≤ s / 2)]
  refine ⟨⟨f, ?_⟩, c0, c1⟩
  rw [f64w, v, abs_le]
  norm_num
  constructor <;> linarith only [a.1, a.2]

private theorem kY_ok : (Fin64 (f64w 0xbfe9884533d43651) ∧ Rl (val (f64w 0xbfe9884533d43651)) cY 1) ∧ 3 / 10 ≤ |cY| ∧ |cY| ≤ 1 ∧ cY ≤ -(3 / 4) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbfe9884533d43651) (q := -0x19884533d43651 / 2 ^ 53) (by decide +kernel)
  have a := abs_le.1 s2p
  rw [cY]
  generalize √(2 / Real.pi) = s at *
  norm_num at a
  have c0 : -s ≤ -(3 / 4) := by linarith only [a.1]
  have c1 : -1 ≤ -s := by linarith only [a.2]
  rw [Rl, abs_of_neg (by linarith only [c0] : -s < 0)]
  refine ⟨⟨f, ?_⟩, by linarith only [c0], by linarith only [c1], c0⟩
  rw [f64w, v, abs_le]
  norm_num
  constructor <;> linarith only [a.1, a.2]

/-! ## Where the exponent counts as 200 -/

private theorem tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 280 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem exp_sm {y : ℝ} (hy : 198 ≤ y) : Real.exp (-y) ≤ 1 / 2 ^ 280 := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) (exp_bd.1.trans (Real.exp_le_exp.2 hy))

private theorem sm_v {A P E v t : ℝ} (hA : |A| ≤ 1) (hP : |P - 1| ≤ 3 / 10) (E0 : 0 < E) (E1 : E ≤ 1 / 2 ^ 280) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2 ^ 280)
    (hv : |v - A * P * E| ≤ E * (1 / 2 ^ 48 * |A| + t) + t) : |v| ≤ 1 / 2 ^ 200 := by
  have p2 : |P| ≤ 13 / 10 := by have := abs_le.1 hP; exact abs_le.2 ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have m1 : |A * P * E| ≤ 1 * (13 / 10) * (1 / 2 ^ 280) := by
    rw [abs_mul, abs_mul, abs_of_pos E0]; exact mul_le_mul (mul_le_mul hA p2 (abs_nonneg _) (by norm_num)) E1 E0.le (by norm_num)
  have m2 : E * (1 / 2 ^ 48 * |A| + t) ≤ 1 / 2 ^ 280 * 1 :=
    mul_le_mul E1 (by norm_num at t1 ⊢; linarith only [t1, hA]) (by positivity) (by positivity)
  have b := abs_sub_abs_le_abs_sub v (A * P * E)
  norm_num [-abs_mul] at m1 m2 t1 ⊢; linarith only [b, hv, m1, m2, t1]

private theorem sm_f {c S E W f δ : ℝ} (hc : |c| ≤ 1) (S0 : 0 ≤ S) (S1 : S ≤ 1) (E0 : 0 < E) (E1 : E ≤ 1 / 2 ^ 280) (W0 : 0 < W) (W1 : W ≤ 40) (hδ : δ ≤ 1 / 4)
    (hF : |c * (S * E * W) - f| ≤ δ * |f|) : |f| ≤ 1 / 2 ^ 200 := by
  have m : |c * (S * E * W)| ≤ 1 * (1 * (1 / 2 ^ 280) * 40) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ S * E * W)]
    exact mul_le_mul hc (mul_le_mul (mul_le_mul S1 E1 E0.le (by norm_num)) W1 W0.le (by norm_num)) (by positivity) (by norm_num)
  have b := abs_sub_abs_le_abs_sub f (c * (S * E * W))
  rw [abs_sub_comm] at b
  have d := mul_le_mul_of_nonneg_right hδ (abs_nonneg f)
  norm_num [-abs_mul] at m ⊢; linarith only [b, m, hF, d]

private theorem bg_v {c S P E v t : ℝ} (hc : c ≤ -(3 / 4)) (hc1 : |c| ≤ 1) (S0 : 1 / 2 ^ 16 ≤ S) (S1 : S ≤ 1) (hP : |P - 1| ≤ 3 / 10) (E1 : 2 ^ 280 ≤ E)
    (t1 : t ≤ 1 / 2 ^ 280) (hv : |v - c * S * P * E| ≤ E * (1 / 2 ^ 48 * |c * S| + t) + t) : v ≤ -2 ^ 200 := by
  have E0 : 0 < E := lt_of_lt_of_le (by positivity) E1
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) S0
  have cs : |c * S| ≤ 1 := by rw [abs_mul, abs_of_pos Sp]; exact (mul_le_mul hc1 S1 Sp.le zero_le_one).trans_eq (one_mul 1)
  have p1 : 7 / 10 ≤ P := by linarith only [(abs_le.1 hP).1]
  have m1 : 3 / 4 * (1 / 2 ^ 16) * (7 / 10) ≤ -c * S * P :=
    mul_le_mul (mul_le_mul (by linarith only [hc]) S0 (by positivity) (by linarith only [hc])) p1 (by norm_num) (by have := neg_pos.2 (hc.trans_lt (by norm_num : -(3 / 4 : ℝ) < 0)); positivity)
  have m2 := mul_le_mul_of_nonneg_right m1 E0.le
  have m3 : E * (1 / 2 ^ 48 * |c * S| + t) ≤ E * (1 / 2 ^ 47) := mul_le_mul_of_nonneg_left (by norm_num [-abs_mul] at t1 ⊢; linarith only [t1, cs]) E0.le
  have b := (abs_le.1 hv).2
  norm_num [-abs_mul] at m2 m3 E1 t1 ⊢; linarith only [b, m2, m3, E1, t1]

private theorem bg_f {c S E W f δ : ℝ} (hc : c ≤ -(3 / 4)) (S0 : 1 / 2 ^ 16 ≤ S) (E1 : 2 ^ 280 ≤ E) (W0 : 3 / 4 ≤ W) (hδ : δ ≤ 1 / 4)
    (hF : |c * (S * E * W) - f| ≤ δ * |f|) : f ≤ -2 ^ 200 := by
  have m : 3 / 4 * (1 / 2 ^ 16 * 2 ^ 280 * (3 / 4)) ≤ -c * (S * E * W) :=
    mul_le_mul (by linarith only [hc]) (mul_le_mul (mul_le_mul S0 E1 (by positivity) (le_trans (by positivity) S0)) W0 (by norm_num)
      (mul_nonneg (le_trans (by positivity) S0) (le_trans (by positivity) E1))) (by positivity) (by linarith only [hc])
  have d := mul_le_mul_of_nonneg_right hδ (abs_nonneg f)
  have b := (abs_le.1 hF).1
  rcases abs_cases f with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at b d <;> norm_num at m ⊢ <;> linarith only [b, m, d]

/-! ## The two functions -/

private theorem numJ {r : ℝ} (r0 : 49 / 5 ≤ r) (r1 : r ≤ 2 ^ 32) :
    1 / 9000000 + (1 + 1 / 9000000) * ((1 + (103800 + 576 * r) / 2 ^ 40) * ((5540 + 9015 * r) / 2 ^ 40 + 1 / 2 ^ 47) / (983 / 1024) +
      (103800 + 576 * r) / 2 ^ 40) ≤ 1 / 2 ^ 26 * (1 + 2 * r) := by
  norm_num at r1 ⊢
  linarith only [mul_nonneg (sub_nonneg.2 r0) (sub_nonneg.2 r1), r0, r1]

private theorem numY {r : ℝ} (r0 : 49 / 5 ≤ r) (r1 : r ≤ 2 ^ 32) :
    1 / 14000000 + (1 + 1 / 14000000) * ((1 + (103800 + 576 * r) / 2 ^ 40) * ((5720 + 7511 * r) / 2 ^ 40 + 1 / 2 ^ 47) / (1023 / 1024) +
      (103800 + 576 * r) / 2 ^ 40) ≤ 1 / 2 ^ 26 * (1 + 8 / 5 * r) := by
  norm_num at r1 ⊢
  linarith only [mul_nonneg (sub_nonneg.2 r0) (sub_nonneg.2 r1), r0, r1]

/-- **`J_n`** below the transition region. -/
theorem expJ_spec (fma : Bool) {x : Binary64} {n : BitVec 32} (hx : Xs x) (n16 : 16 ≤ n.toNat)
    (ht : tstE (s2F x (nF n)) (nF n * nF n) = true) :
    let v := expF fma false x (nF n) (nF n * nF n) (s2F x (nF n))
    Fin64 v ∧ (|val v - sN (jR 0) (jR 1) n.toNat (val x)| ≤
        1 / 2 ^ 26 * (|sN (jR 0) (jR 1) n.toNat (val x)| + 2 * |dN (jR 0) (jR 1) n.toNat (val x)|) ∨
      |val v| ≤ 1 / 2 ^ 200 ∧ |sN (jR 0) (jR 1) n.toNat (val x)| ≤ 1 / 2 ^ 200) := by
  intro v
  obtain ⟨t0, t1⟩ := tstE_true hx n16 ht
  have n1 : (16 : ℝ) ≤ n.toNat := by exact_mod_cast n16
  obtain ⟨hxn, hs⟩ := tstE_real n1 hx.p t0 t1
  obtain ⟨hF, hD, hW, r0⟩ := exp_j n16 hx.p hxn (hs.trans (by norm_num))
  rw [sN_jR _ hx.p]
  obtain ⟨⟨fr, er⟩, ⟨fu, eu⟩, fg, eg⟩ := arg_all hx n16 hxn r0
  obtain ⟨fp, p1, hP⟩ := pJ_ok fma n1 hx.p hxn fu fg (eu.mono (by norm_num)) eg (by linarith only [r0]) hs
  obtain ⟨fe, e2, r1, he⟩ := eta_ok fma hx n16 hxn hs r0 fr er
  have η0 := etaE_nn hx.p hxn
  obtain ⟨⟨fk, ek⟩, c0, c1⟩ := kJ_ok
  obtain ⟨⟨s0, s1⟩, fv, b1, b2⟩ := fin_core (σ := -1) (by norm_num) fk ek c0 c1 r0 r1 fu eu fp p1 hP hW (by norm_num) hF (neg_fin fe)
    (by rw [val_neg fe, abs_neg]; exact e2) η0
  refine ⟨fv, ?_⟩
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine (b2 (by rw [val_neg fe, show ∀ a b : ℝ, -a - -1 * b = -(a - b) by intros; ring, abs_neg]; exact h1) h2).trans ?_
    refine (mul_le_mul_of_nonneg_right (numJ r0 r1) (abs_nonneg _)).trans ?_
    linarith only [hD]
  · right
    rw [val_neg fe, h1] at b1
    have S0 := Real.sqrt_nonneg (1 / rE n.toNat (val x))
    refine ⟨sm_v ?_ p1 (Real.exp_pos _) (exp_sm (by norm_num)) (by positivity) tn b1, ?_⟩
    · rw [abs_mul, abs_of_nonneg S0]; exact (mul_le_mul c1 s1 S0 zero_le_one).trans_eq (one_mul 1)
    · refine sm_f c1 S0 s1 (Real.exp_pos _) (by rw [neg_one_mul]; exact exp_sm h2) (lt_of_lt_of_le (by norm_num) hW) ?_ (by norm_num) hF
      have a := (abs_le.1 hP).1
      have b := (abs_le.1 p1).2
      norm_num at a r1; linarith only [a, b, r1]

/-- **`Y_n`** below the transition region. -/
theorem expY_spec (fma : Bool) {x : Binary64} {n : BitVec 32} (hx : Xs x) (n16 : 16 ≤ n.toNat)
    (ht : tstE (s2F x (nF n)) (nF n * nF n) = true) :
    let v := expF fma true x (nF n) (nF n * nF n) (s2F x (nF n))
    Fin64 v ∧ (|val v - sN (yR 0) (yR 1) n.toNat (val x)| ≤
        1 / 2 ^ 26 * (|sN (yR 0) (yR 1) n.toNat (val x)| + 2 * |dN (yR 0) (yR 1) n.toNat (val x)|) ∨
      val v ≤ -2 ^ 200 ∧ sN (yR 0) (yR 1) n.toNat (val x) ≤ -2 ^ 200) := by
  intro v
  obtain ⟨t0, t1⟩ := tstE_true hx n16 ht
  have n1 : (16 : ℝ) ≤ n.toNat := by exact_mod_cast n16
  obtain ⟨hxn, hs⟩ := tstE_real n1 hx.p t0 t1
  have g0 := gE_pos hx.p hxn
  have r0 : 49 / 5 ≤ rE n.toNat (val x) := (exp_j n16 hx.p hxn (hs.trans (by norm_num))).2.2.2
  rw [sN_yR _ hx.p]
  obtain ⟨⟨fr, er⟩, ⟨fu, eu⟩, fg, eg⟩ := arg_all hx n16 hxn r0
  obtain ⟨fp, p1, k, k3, k0, k1, hP⟩ := pY_ok fma n1 hx.p hxn fu fg (eu.mono (by norm_num)) eg (by linarith only [r0]) hs
  obtain ⟨hF, hD, hW, -⟩ := exp_y n16 hx.p hxn k3 k0 k1
  obtain ⟨fe, e2, r1, he⟩ := eta_ok fma hx n16 hxn hs r0 fr er
  have η0 := etaE_nn hx.p hxn
  obtain ⟨⟨fk, ek⟩, c0, c1, c2⟩ := kY_ok
  obtain ⟨⟨s0, s1⟩, fv, b1, b2⟩ := fin_core (σ := 1) (by norm_num) fk ek c0 c1 r0 r1 fu eu fp p1 hP hW (by norm_num) hF fe e2 η0
  refine ⟨fv, ?_⟩
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine (b2 (by rw [one_mul]; exact h1) h2).trans ?_
    refine (mul_le_mul_of_nonneg_right (numY r0 r1) (abs_nonneg _)).trans ?_
    linarith only [hD]
  · right
    rw [h1] at b1
    refine ⟨bg_v c2 c1 s0 s1 p1 (exp_bd.1.trans (Real.exp_le_exp.2 (by norm_num))) tn b1, ?_⟩
    exact bg_f c2 s0 (by rw [one_mul]; exact exp_bd.1.trans (Real.exp_le_exp.2 h2)) (le_trans (by norm_num) hW) (by norm_num) hF

end Mathri.Special.BesselN.F32
