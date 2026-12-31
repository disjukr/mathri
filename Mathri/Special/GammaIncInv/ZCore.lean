/-
The normal quantile from a function `Z(r)` whose `Ψ` is small: `Φ(-Z(r)) = e^(-r²)` up to a relative `2^-37`, hence `Z(r)` is within `2^-37` of the
true quantile (`ZRow.near`). The pieces are checked by `ZP.ok`, `Ψ` at `r = 1` by `ZRow.ok`.
-/
module

public import Mathri.Special.GammaIncInv.ZCell
public import Mathri.Special.GammaIncInv.UInv
import Mathri.Special.GammaIncInv.Low
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set

/-- The logarithm of `φ(Z)·Z'` over `2r·e^(-r²)`. -/
noncomputable def psiZ (t z z1 : ℝ) : ℝ := -z ^ 2 / 2 + Real.log z1 + t ^ 2 - Real.log t - Real.log (8 * Real.pi) / 2

theorem nd_mul {t z z1 : ℝ} (ht : 0 < t) (h1 : 0 < z1) : nd z * z1 = 2 * t * Real.exp (-t ^ 2) * Real.exp (psiZ t z z1) := by
  have p := Real.pi_pos
  have e : Real.exp (Real.log (8 * Real.pi) / 2) = 2 * √(2 * Real.pi) := by
    rw [Real.exp_half, Real.exp_log (by positivity), show 8 * Real.pi = 2 ^ 2 * (2 * Real.pi) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have s : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [psiZ, Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log h1, Real.exp_log ht, e, nd, show -t ^ 2 = -(t ^ 2) by ring, Real.exp_neg (t ^ 2)]
  have := Real.exp_pos (t ^ 2)
  field_simp

theorem hasDerivAt_psiZ {f g : ℝ → ℝ} {t e : ℝ} (ht : 0 < t) (hf : HasDerivAt f (g t) t) (hg : HasDerivAt g e t) (h1 : 0 < g t) :
    HasDerivAt (fun t => psiZ t (f t) (g t)) (-f t * g t + e / g t + 2 * t - 1 / t) t := by
  have k := ((((hf.pow 2).neg.div_const 2).add (hg.log h1.ne')).add (hasDerivAt_pow 2 t)).sub (Real.hasDerivAt_log ht.ne') |>.sub_const (Real.log (8 * Real.pi) / 2)
  exact k.congr_deriv (by push_cast; ring)

/-- `Φ(-Z)` against `e^(-r²)`. -/
theorem massZ {f g : ℝ → ℝ} {l κ τ : ℝ} (l0 : 0 < l) (hd : ∀ t, HasDerivAt f (g t) t) (h1 : ∀ t ∈ Icc l 12, 0 < g t)
    (hb : ∀ t ∈ Icc l 12, |Real.exp (psiZ t (f t) (g t)) - 1| ≤ κ) (κ0 : 0 ≤ κ) (e1 : ndtr (-f 12) ≤ τ) (e2 : Real.exp (-12 ^ 2) ≤ τ) {t : ℝ} (ht : t ∈ Icc l 12) :
    |ndtr (-f t) - Real.exp (-t ^ 2)| ≤ κ * Real.exp (-t ^ 2) + τ := by
  have dF : ∀ t, HasDerivAt (fun t => ndtr (-f t)) (-(nd (f t) * g t)) t := fun t => by
    have := (hasDerivAt_ndtr (-f t)).comp t (hd t).neg
    exact this.congr_deriv (by rw [nd, neg_pow_two]; ring)
  have dH : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (-(2 * t * Real.exp (-t ^ 2))) t := fun t => by
    have h : HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * t)) t := (hasDerivAt_pow 2 t).neg.congr_deriv (by push_cast; ring)
    exact h.exp.congr_deriv (by ring)
  have key : ∀ s : ℝ, |s| = 1 → AntitoneOn (fun t => κ * Real.exp (-t ^ 2) + s * (ndtr (-f t) - Real.exp (-t ^ 2))) (Icc l 12) := fun s hs => by
    have D := fun t => ((dH t).const_mul κ).add (((dF t).sub (dH t)).const_mul s)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun u _ => (D u).continuousAt.continuousWithinAt)
      (fun u _ => (D u).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    have hu := interior_subset hu
    have u0 : 0 < u := l0.trans_le hu.1
    rw [show deriv (fun t => κ * Real.exp (-t ^ 2) + s * (ndtr (-f t) - Real.exp (-t ^ 2))) u = _ from (D u).deriv, nd_mul u0 (h1 u hu)]
    have p : 0 ≤ 2 * u * Real.exp (-u ^ 2) := by positivity
    have k : |s * (Real.exp (psiZ u (f u) (g u)) - 1)| ≤ κ := by rw [abs_mul, hs, one_mul]; exact hb u hu
    have := mul_le_mul_of_nonneg_left (abs_le.1 k).1 p
    linarith only [this]
  have m : (12 : ℝ) ∈ Icc l 12 := ⟨ht.1.trans ht.2, le_rfl⟩
  have k1 := key 1 (by simp) ht m ht.2
  have k2 := key (-1) (by simp) ht m ht.2
  have p := ndtr_pos (-f 12)
  have q := Real.exp_pos (-12 ^ 2 : ℝ)
  have := mul_nonneg κ0 q.le
  simp only at k1 k2
  rw [abs_le]; constructor <;> linarith only [k1, k2, p, q, this, e1, e2]

/-- From the relative error of `Φ` to the quantile. -/
theorem quant {z y κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 1000) (hz : -(1 / 50) ≤ z) (h : |ndtr (-y) - ndtr (-z)| ≤ κ * ndtr (-z)) : |z - y| ≤ 13 / 10 * κ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have p := ndtr_pos (-z)
  by_contra c
  rcases lt_abs.1 (not_le.1 c) with c | c
  · have g := ndtr_grow (t := -z) (h := 13 / 10 * κ) (by positivity) (by linarith only [κ1, hz])
    have m := strictMono_ndtr (show -z + 13 / 10 * κ < -y by linarith only [c])
    have := mul_nonneg p.le κ0
    linarith only [g, m, h2, this]
  · have g := ndtr_grow (t := -z - 13 / 10 * κ) (h := 13 / 10 * κ) (by positivity) (by linarith only [hz])
    rw [sub_add_cancel] at g
    have m := strictMono_ndtr (show -y < -z - 13 / 10 * κ by linarith only [c])
    have k := mul_le_mul_of_nonneg_right m.le (by positivity : 0 ≤ 1 + 13 / 10 * κ * (100 / 128))
    have k1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + 13 / 10 * κ * (100 / 128))
    have k2 : 0 ≤ ndtr (-z) * (κ * (1 / 64 - 65 / 64 * κ)) := mul_nonneg p.le (mul_nonneg κ0 (by linarith only [κ1]))
    rcases κ0.eq_or_lt with e | e
    · subst e; simp only [mul_zero, zero_mul, sub_zero, neg_zero] at m h1; linarith only [m, h1]
    · have : 0 < ndtr (-z) * (κ * (1 / 64 - 65 / 64 * κ)) := mul_pos p (mul_pos e (by linarith only [κ1]))
      linarith only [g, k, k1, this]

/-- Pieces on `[P.lo, 12]`, the one from `r = 1` on (number `j`), and `log(Z'(1)²/(8π))` (`T`, up to `e`). -/
structure ZRow where
  P : UP
  Ps : List UP
  j : ℕ
  m : ℕ
  T : ℚ
  e : ℚ

namespace ZRow

def S (r : ZRow) : UP := ((r.P :: r.Ps)[r.j]?).getD r.P

theorem S_mem (r : ZRow) : r.S ∈ r.P :: r.Ps := by
  unfold S
  cases h : (r.P :: r.Ps)[r.j]? with
  | none => simp
  | some x => exact List.mem_of_getElem? h

/-- The value and the slope at an end of a piece. -/
def val (P : UP) (z : Int) : ℚ := (pat z P.Q).headI / 2 ^ P.k
def der (P : UP) (z : Int) : ℚ := (pat z (pmap rder P.Q)).headI / 2 ^ P.k * (P.q0 / P.th)

def last : UP → List UP → UP
  | P, [] => P
  | _, Q :: Ps => last Q Ps

def ok (r : ZRow) : Bool :=
  let l := last r.P r.Ps
  let v := val r.S (-2)
  let d := der r.S (-2)
  joins r.P r.Ps && decide ((r.S.tm - 2 * r.S.th : Int) = r.S.q0) && decide ((l.tm + 2 * l.th : Int) = 12 * l.q0) &&
  decide (33 / 2 ≤ val l 2) && decide (0 < d) && numLog (8 * (31415926535897932385 / 10 ^ 19) / d ^ 2) r.m (-r.T) r.e &&
  decide (|r.T / 2 + 1 - v ^ 2 / 2| + r.e / 2 + 1 / 10 ^ 18 ≤ 1 / 2 ^ 40)

theorem val_eq {P : UP} {z : Int} {t : ℝ} (h : P.z t = z) : (val P z : ℝ) = P.R 0 t := by
  rw [UP.R, h, ← rv_pat, val]; cases pat z P.Q <;> simp [rv]

theorem der_eq {P : UP} {z : Int} {t : ℝ} (h : P.z t = z) : (der P z : ℝ) = P.R1 0 t := by
  rw [UP.R1, h, ← rv_pat, der]; cases pat z (pmap rder P.Q) <;> simp [rv]

/-- `log π` from a rational near it. -/
private theorem log_pi : |Real.log Real.pi - Real.log (31415926535897932385 / 10 ^ 19)| ≤ 1 / 10 ^ 18 := by
  have p0 := Real.pi_pos
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have a := Real.log_le_sub_one_of_pos (show 0 < Real.pi / (31415926535897932385 / 10 ^ 19) by positivity)
  have b := Real.log_le_sub_one_of_pos (show 0 < (31415926535897932385 / 10 ^ 19) / Real.pi by positivity)
  rw [Real.log_div p0.ne' (by norm_num)] at a
  rw [Real.log_div (by norm_num) p0.ne'] at b
  have c : Real.pi / (31415926535897932385 / 10 ^ 19) ≤ 1 + 1 / 10 ^ 18 := by rw [div_le_iff₀ (by norm_num)]; linarith only [h2]
  have d : (31415926535897932385 / 10 ^ 19) / Real.pi ≤ 1 + 1 / 10 ^ 18 := by rw [div_le_iff₀ p0]; linarith only [h1]
  rw [abs_le]; constructor <;> linarith only [a, b, c, d]

theorem base {z d T e : ℝ} (hd : 0 < d) (h : |Real.log (8 * (31415926535897932385 / 10 ^ 19) / d ^ 2) - -T| ≤ e) (h2 : |T / 2 + 1 - z ^ 2 / 2| + e / 2 + 1 / 10 ^ 18 ≤ 1 / 2 ^ 40) :
    |psiZ 1 z d| ≤ 1 / 2 ^ 40 := by
  have p0 := Real.pi_pos
  rw [Real.log_div (by norm_num) (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at h
  rw [psiZ, Real.log_one, Real.log_mul (by norm_num) p0.ne']
  push_cast at h
  obtain ⟨a1, a2⟩ := abs_le.1 h
  obtain ⟨b1, b2⟩ := abs_le.1 log_pi
  have c1 := le_abs_self (T / 2 + 1 - z ^ 2 / 2)
  have c2 := neg_abs_le (T / 2 + 1 - z ^ 2 / 2)
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, c1, c2, h2]

theorem endOf_last : ∀ (P : UP) (Ps : List UP), endOf P Ps = (last P Ps).hi
  | _, [] => rfl
  | _, Q :: Ps => endOf_last Q Ps

theorem last_mem : ∀ (P : UP) (Ps : List UP), last P Ps ∈ P :: Ps
  | _, [] => by simp [last]
  | _, Q :: Ps => List.mem_cons_of_mem _ (last_mem Q Ps)

/-- `Ψ` along the pieces. -/
theorem psi_row {P : UP} {Ps : List UP} (hj : joins P Ps = true) (hP : ∀ S ∈ P :: Ps, ZP.ok 42 S = true) {s t : ℝ} (h1 : P.lo ≤ s) (h2 : s ≤ t) (h3 : t ≤ endOf P Ps) :
    |psiZ t (spl (fun P => P.R 0) P Ps t) (spl (fun P => P.R1 0) P Ps t) - psiZ s (spl (fun P => P.R 0) P Ps s) (spl (fun P => P.R1 0) P Ps s)| ≤
      1 / 2 ^ 42 * t - 1 / 2 ^ 42 * s := by
  refine spl_sum (F := fun t => psiZ t (spl (fun P => P.R 0) P Ps t) (spl (fun P => P.R1 0) P Ps t)) (G := fun t => 1 / 2 ^ 42 * t) hj (fun S m s t h1 h2 h3 => ?_) s t h1 h2 h3
  have es := spl_eq 0 hj m (t := s) ⟨h1, h2.trans h3⟩
  have et := spl_eq 0 hj m (t := t) ⟨h1.trans h2, h3⟩
  simp only [es.1, es.2, et.1, et.2]
  have k := (convex_Icc S.lo S.hi).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => psiZ t (S.R 0 t) (S.R1 0 t)) (C := 1 / 2 ^ 42)
    (fun u hu => (hasDerivAt_psiZ (ZP.good (hP S m) hu).1 (S.hasDerivAt_R 0 u) (S.hasDerivAt_R1 0 u) (ZP.good (hP S m) hu).2.1).hasDerivWithinAt)
    (fun u hu => (ZP.good (hP S m) hu).2.2) ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h2)] at k
  exact k.trans (le_of_eq (by ring))

private theorem tail {t : ℝ} (t0 : 0 ≤ t) (ht : t ≤ 41 / 4) : Real.exp (-(33 / 2) ^ 2 / 2) ≤ 1 / 2 ^ 44 * Real.exp (-t ^ 2) := by
  have k : -(33 / 2 : ℝ) ^ 2 / 2 ≤ -31 + -t ^ 2 := by have := mul_self_le_mul_self t0 ht; linarith only [this]
  have e : Real.exp (-31) ≤ 1 / 2 ^ 44 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h := Real.exp_one_gt_d9.le
    calc (2 : ℝ) ^ 44 ≤ 2.7182818283 ^ 31 := by norm_num
      _ ≤ Real.exp 1 ^ 31 := pow_le_pow_left₀ (by norm_num) h _
      _ = Real.exp 31 := by rw [← Real.exp_nat_mul]; norm_num
  refine (Real.exp_le_exp.2 k).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right e (Real.exp_pos _).le

/-- **The quantile.** -/
theorem near {r : ZRow} (h : r.ok = true) (hP : ∀ S ∈ r.P :: r.Ps, ZP.ok 42 S = true) {S : UP} (hS : S ∈ r.P :: r.Ps) {t z : ℝ} (ht : t ∈ Icc S.lo S.hi)
    (t1 : t ≤ 41 / 4) (hz : -(1 / 50) ≤ z) (hp : ndtr (-z) = Real.exp (-t ^ 2)) : |z - S.R 0 t| ≤ 1 / 2 ^ 37 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hj, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h
  have hl := last_mem r.P r.Ps
  have pos : ∀ Q ∈ r.P :: r.Ps, 0 < Q.th ∧ 0 < Q.q0 := fun Q m => by
    have := hP Q m; simp only [ZP.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨this.1.1.1.1, this.1.1.1.2⟩
  have E : endOf r.P r.Ps = 12 := by
    have q : (0 : ℝ) < (last r.P r.Ps).q0 := by exact_mod_cast (pos _ hl).2
    rw [endOf_last, UP.hi, div_eq_iff q.ne']; exact_mod_cast c2
  have O : r.S.lo = 1 := by
    have q : (0 : ℝ) < r.S.q0 := by exact_mod_cast (pos _ r.S_mem).2
    rw [UP.lo, div_eq_iff q.ne', one_mul]; exact_mod_cast c1
  have l0 : 0 < r.P.lo := by
    have p := pos r.P (by simp)
    exact (ZP.good (hP r.P (by simp)) ⟨le_rfl, (UP.lo_lt_hi p.1 p.2).le⟩).1
  set f := spl (fun P => P.R 0) r.P r.Ps with hf
  set g := spl (fun P => P.R1 0) r.P r.Ps with hg
  have g0 : ∀ t ∈ Icc r.P.lo 12, 0 < g t := fun t ht => by
    obtain ⟨Q, m, i, H⟩ := spl_mem hj ht.1 (by rw [E]; exact ht.2)
    rw [hg, H]; exact (ZP.good (hP Q m) i).2.1
  have p := pos _ r.S_mem
  have i1 : (1 : ℝ) ∈ Icc r.S.lo r.S.hi := ⟨O.le, by rw [← O]; exact (UP.lo_lt_hi p.1 p.2).le⟩
  have e1 := spl_eq 0 hj r.S_mem i1
  have z1 : r.S.z 1 = ((-2 : Int) : ℝ) := by rw [← O, UP.z_lo p.1 p.2]; norm_num
  have b1 : |psiZ 1 (f 1) (g 1)| ≤ 1 / 2 ^ 40 := by
    have hd : (0 : ℝ) < der r.S (-2) := by exact_mod_cast c4
    refine (hf ▸ hg ▸ e1).1 ▸ (hf ▸ hg ▸ e1).2 ▸ ?_
    rw [← val_eq z1, ← der_eq z1]
    have k := numLog_ok c5
    have k6 := (Rat.cast_le (K := ℝ)).2 c6
    push_cast at k k6
    exact base hd k k6
  have lo1 : r.P.lo ≤ 1 := (lo_le_of_mem hj r.S_mem).trans O.le
  have b2 : ∀ t ∈ Icc r.P.lo 12, |psiZ t (f t) (g t)| ≤ 1 / 2 ^ 38 := fun t ht => by
    have k : |psiZ t (f t) (g t) - psiZ 1 (f 1) (g 1)| ≤ 1 / 2 ^ 42 * 11 := by
      rcases le_total t 1 with c | c
      · have := psi_row hj hP ht.1 c (by rw [E]; norm_num)
        rw [abs_sub_comm]; refine this.trans ?_
        linarith only [l0.trans_le ht.1]
      · refine (psi_row hj hP lo1 c (by rw [E]; exact ht.2)).trans ?_
        linarith only [ht.2]
    have := abs_add_le (psiZ t (f t) (g t) - psiZ 1 (f 1) (g 1)) (psiZ 1 (f 1) (g 1))
    rw [sub_add_cancel] at this
    linarith only [this, k, b1]
  have b3 : ∀ t ∈ Icc r.P.lo 12, |Real.exp (psiZ t (f t) (g t)) - 1| ≤ 102 / 100 / 2 ^ 38 := fun t ht => by
    have k := Real.abs_exp_sub_one_sub_id_le ((b2 t ht).trans (by norm_num))
    have k2 := abs_add_le (Real.exp (psiZ t (f t) (g t)) - 1 - psiZ t (f t) (g t)) (psiZ t (f t) (g t))
    rw [sub_add_cancel] at k2
    have k3 := pow_le_pow_left₀ (abs_nonneg _) (b2 t ht) 2
    rw [sq_abs] at k3
    linarith only [k, k2, k3, b2 t ht]
  have t0 : r.P.lo ≤ t := (lo_le_of_mem hj hS).trans ht.1
  have f12 : 33 / 2 ≤ f 12 := by
    have q := pos _ hl
    have hi : (last r.P r.Ps).hi = 12 := by rw [← endOf_last, E]
    have m : (12 : ℝ) ∈ Icc (last r.P r.Ps).lo (last r.P r.Ps).hi := ⟨by rw [← hi]; exact (UP.lo_lt_hi q.1 q.2).le, hi.ge⟩
    rw [hf, (spl_eq 0 hj hl m).1, ← val_eq (z := 2) (by rw [← hi, UP.z_hi q.1 q.2]; norm_num)]
    have := (Rat.cast_le (K := ℝ)).2 c3
    push_cast at this; exact this
  have sq2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have u1 : ndtr (-f 12) ≤ Real.exp (-(33 / 2) ^ 2 / 2) := by
    refine (strictMono_ndtr.monotone (neg_le_neg f12)).trans ((ndtr_le_exp (by linarith only [sq2])).trans ?_)
    rw [neg_pow_two]; linarith only [Real.exp_pos (-(33 / 2 : ℝ) ^ 2 / 2)]
  have u2 : Real.exp (-12 ^ 2) ≤ Real.exp (-(33 / 2) ^ 2 / 2) := Real.exp_le_exp.2 (by norm_num)
  have M := massZ l0 (hasDerivAt_spl 0 hj) g0 b3 (by norm_num) u1 u2 ⟨t0, by linarith only [t1]⟩
  have k := quant (z := z) (y := f t) (κ := 105 / 100 / 2 ^ 38) (by norm_num) (by norm_num) hz (by
    rw [hp]
    refine M.trans ?_
    have := tail (l0.trans_le t0).le t1
    have := Real.exp_pos (-t ^ 2)
    linarith only [‹Real.exp (-(33 / 2) ^ 2 / 2) ≤ _›, this])
  rw [hf, (spl_eq 0 hj hS ht).1] at k
  exact k.trans (by norm_num)

end ZRow

end Mathri.Special.GammaIncInv
