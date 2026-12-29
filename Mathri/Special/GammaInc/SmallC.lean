/-
The certificate for `0 < a ≤ 1`, `a = (2 + t)/4`, in integers over `2^86` (`SC`): `h(x) = h₀ + (2 + z)·g` for `x = (2 + z)/4 ≤ 1`, and `C` on
`[1, 4]`, `1/(x + 3/2) = (16 + 3z)/55`, and on `[4, ∞)`, `1/(x + 3) = (2 + z)/28`. The kernel bounds the residuals of
`Mathri.Special.GammaInc.SmallR` as polynomials in `t` and `z` (`Mathri.Special.GammaInc.Cheb`), with `e^-x` by its Taylor polynomial (`eR`), the
jump of `C` at 4 and `h(1) + e^-1·C(1)`. `SC.P`, `SC.Q4` and `SC.Q5` are what follows for `P` and `Q`.
-/
module

public import Mathri.Special.GammaInc.Cheb
public import Mathri.Special.GammaInc.SmallR
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Cheb

/-- `4^n·(k+1)…(k+n)`. -/
def eS : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => 4 * (k + 1) * eS n (k + 1)

/-- `Σ_{j ≤ n} (-x)^j·k!/(k+j)!`, `x = (2 + z)/4`, times `eS n k`. -/
def eR : ℕ → ℕ → Row
  | 0, _ => [1]
  | n + 1, k => radd [(eS (n + 1) k : Int)] (radd (rsc (-2) (eR n (k + 1))) (0 :: rsc (-1) (eR n (k + 1))))

theorem eS_pos : ∀ n k, 0 < eS n k
  | 0, _ => one_pos
  | n + 1, k => Nat.mul_pos (by omega) (eS_pos n (k + 1))

theorem rv_shift (r : Row) (z : ℝ) : rv (0 :: r) z = z * rv r z := by simp [rv]

theorem rv_const (c : Int) (z : ℝ) : rv [c] z = c := by simp [rv]

theorem eR_eq (z : ℝ) : ∀ n k, rv (eR n k) z = eS n k * ∑ j ∈ Finset.range (n + 1), (-((2 + z) / 4)) ^ j * (k.factorial / (k + j).factorial)
  | 0, k => by
    have := (Nat.cast_pos (α := ℝ)).2 k.factorial_pos
    simp [eR, eS, rv, div_self this.ne']
  | n + 1, k => by
    have f0 := (Nat.cast_pos (α := ℝ)).2 k.factorial_pos
    rw [eR, rv_radd, rv_radd, rv_rsc, rv_shift, rv_rsc, rv_const, eR_eq z n (k + 1), Finset.sum_range_succ' _ (n + 1)]
    have e : ∀ j ∈ Finset.range (n + 1), (-((2 + z) / 4)) ^ (j + 1) * ((k.factorial : ℝ) / (k + (j + 1)).factorial) =
        -((2 + z) / 4) / (k + 1) * ((-((2 + z) / 4)) ^ j * ((k + 1).factorial / (k + 1 + j).factorial)) := fun j _ => by
      rw [show k + (j + 1) = k + 1 + j by omega, Nat.factorial_succ k, pow_succ]; push_cast; field_simp
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, eS]
    generalize ∑ j ∈ Finset.range (n + 1), (-((2 + z) / 4)) ^ j * (((k + 1).factorial : ℝ) / (k + 1 + j).factorial) = X
    push_cast [eS]
    rw [add_zero, pow_zero, div_self f0.ne']
    field_simp; ring

/-- `e^-x = 1 - x·Σ`, to within `x·2^-78`. -/
theorem eR_near {z : ℝ} (h0 : -2 < z) (h1 : z ≤ 2) : |Real.exp (-((2 + z) / 4)) - (1 - (2 + z) / 4 * (rv (eR 22 1) z / eS 22 1))| ≤ 1 / 2 ^ 78 * ((2 + z) / 4) := by
  have x0 : 0 < (2 + z) / 4 := by linarith only [h0]
  have x1 : (2 + z) / 4 ≤ 1 := by linarith only [h1]
  have s0 : (eS 22 1 : ℝ) ≠ 0 := by exact_mod_cast (eS_pos 22 1).ne'
  rw [eR_eq, mul_div_cancel_left₀ _ s0]
  generalize (2 + z) / 4 = x at x0 x1
  have b := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_pos x0]; exact x1) (n := 24) (by norm_num)
  rw [Finset.sum_range_succ'] at b
  have e : ∑ j ∈ Finset.range 23, (-x) ^ (j + 1) / ((j + 1).factorial : ℝ) = -(x * ∑ j ∈ Finset.range (22 + 1), (-x) ^ j * ((Nat.factorial 1 : ℝ) / (1 + j).factorial)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.factorial_one, Nat.cast_one, add_comm 1 j, pow_succ]; ring
  rw [e, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, abs_neg, abs_of_pos x0] at b
  have p : x ^ 24 ≤ x := by
    calc x ^ 24 ≤ x ^ 1 := pow_le_pow_of_le_one x0.le x1 (by norm_num)
      _ = x := pow_one x
  rw [show ∀ s : ℝ, 1 - x * s = -(x * s) + 1 by intros; ring]
  refine b.trans ((mul_le_mul_of_nonneg_right p (by positivity)).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num [Nat.factorial]) x0.le

/-- A row in `t` times one in `z`. -/
def rout (r e : Row) : Poly := r.map fun c => rsc c e

theorem ev_rout (e : Row) (t z : ℝ) : ∀ r : Row, ev (rout r e) t z = rv r t * rv e z
  | [] => by simp [rout, ev, rv]
  | c :: r => by
    have := ev_rout e t z r
    unfold rout at this ⊢
    rw [List.map_cons, ev, this, rv_rsc, rv]; ring

/-- `2^88·(1 + a·h₀)`. -/
def cR (h : Row) : Row := radd [2 ^ 88] (radd (rsc 2 h) (0 :: h))

theorem cR_eq (h : Row) (t : ℝ) : rv (cR h) t = 2 ^ 88 * (1 + (2 + t) / 4 * (rv h t / 2 ^ 86)) := by
  rw [cR, rv_radd, rv_radd, rv_rsc, rv_shift, rv_const]; push_cast; ring

/-- `2^88·eS·r/x`. -/
def resH (h : Row) (g : Poly) : Poly :=
  padd (pmap (rsc (eS 22 1)) (padd (pt 24 4 g) (pz 32 16 (pmap rder g)))) (rout (cR h) (eR 22 1))

/-- `R` times `4·m·2^86·(n₀ + n₁·z)`: `1/(x + σ) = (p + q·z)/N`. -/
def resC (m p q n0 n1 k : Int) (h : Row) (C : Poly) : Poly :=
  padd (pz n0 n1 (padd (pmap (rsc (4 * m)) C) (padd (pmap (rsc 4) (pz p q (pz p q (pmap rder C)))) (pmap (rsc (-m)) (rout (cR h) [1])))))
    (pmap (rsc (k * m)) (pt 2 (-1) (pz p q C)))

theorem ev_resH (h : Row) (g : Poly) (t z : ℝ) : ev (resH h g) t z = eS 22 1 * ((24 + 4 * t) * ev g t z + (32 + 16 * z) * ev (pmap rder g) t z) + rv (cR h) t * rv (eR 22 1) z := by
  rw [resH, ev_padd, ev_sc, ev_padd, ev_pt, ev_pz, ev_rout]; push_cast; ring

theorem ev_resC (m p q n0 n1 k : Int) (h : Row) (C : Poly) (t z : ℝ) : ev (resC m p q n0 n1 k h C) t z =
    (n0 + n1 * z) * (4 * m * ev C t z + 4 * ((p + q * z) * ((p + q * z) * ev (pmap rder C) t z)) - m * rv (cR h) t) + k * m * ((2 - t) * ((p + q * z) * ev C t z)) := by
  rw [resC, ev_padd, ev_pz, ev_padd, ev_padd, ev_sc, ev_sc, ev_sc, ev_sc, ev_pt, ev_pz, ev_pz, ev_pz, ev_rout, rv_const]; push_cast; ring

/-- The data. -/
structure SC where
  h : Row
  g : Poly
  c4 : Poly
  c5 : Poly

/-- `h(1) + e^-1·C(1)`, times `2^86·eS`. -/
def SC.nrm (D : SC) : Row :=
  radd (rsc (eS 22 1) (radd D.h (rsc 4 (pat 2 D.g)))) (rsc (eS 22 1 - rat 2 (eR 22 1)) (pat 2 D.c4))

def SC.ok (D : SC) : Bool := decide (pmag (pE (resH D.h D.g)) * 2 ^ 62 ≤ 2 ^ 88 * eS 22 1 ∧ pmag (pE (resC 165 16 3 62 (-9) 2 D.h D.c4)) * 2 ^ 61 ≤ 4 * 165 * 2 ^ 86 * 44 ∧
  pmag (pE (resC 28 2 1 22 (-3) 1 D.h D.c5)) * 2 ^ 62 ≤ 4 * 28 * 2 ^ 86 * 16)
def SC.ok2 (D : SC) : Bool := decide (rmag (rE (radd (pat (-2) D.c4) (rsc (-1) (pat 2 D.c5)))) * 2 ^ 66 ≤ 2 ^ 86 ∧ rmag (rE D.nrm) * 2 ^ 66 ≤ 2 ^ 86 * eS 22 1 ∧
  (2 ^ 85 : Int) ≤ rlow (rE (pat 2 D.c4)) ∧ rmag (rE (pat 2 D.c4)) ≤ 5 * 2 ^ 84 ∧ (2 ^ 85 : Int) ≤ rlow (rE (pat 2 D.c5)) ∧ rmag (rE D.h) ≤ 2 ^ 87 ∧ -(2 ^ 85 : Int) ≤ rlow (rE D.h) ∧ pmag (pE D.c5) ≤ 2 ^ 88 ∧ pmag (pE D.g) ≤ 2 ^ 86)

noncomputable def SC.H (D : SC) (t x : ℝ) : ℝ := (rv D.h t + (2 + (4 * x - 2)) * ev D.g t (4 * x - 2)) / 2 ^ 86
noncomputable def SC.C4 (D : SC) (t x : ℝ) : ℝ := ev D.c4 t ((55 / (x + 3 / 2) - 16) / 3) / 2 ^ 86
noncomputable def SC.C5 (D : SC) (t x : ℝ) : ℝ := ev D.c5 t (28 / (x + 3) - 2) / 2 ^ 86
/-- `1 + a·h₀`. -/
noncomputable def SC.c (D : SC) (t : ℝ) : ℝ := 1 + (2 + t) / 4 * D.H t 0

structure SC.Ok (D : SC) : Prop where
  h1 : D.ok = true
  h2 : D.ok2 = true

variable {D : SC} {t : ℝ}

theorem SC.H0 (D : SC) (t : ℝ) : D.H t 0 = rv D.h t / 2 ^ 86 := by unfold SC.H; ring_nf

theorem SC.c_eq (D : SC) (t : ℝ) : rv (cR D.h) t = 2 ^ 88 * D.c t := by rw [cR_eq, SC.c, SC.H0]

theorem SC.c_range (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) : 1 / 2 ≤ D.c t ∧ D.c t ≤ 3 := by
  have H := of_decide_eq_true K.h2
  have ht : |t| ≤ 2 := abs_le.2 ⟨t0.le, t2⟩
  have b1 : |rv D.h t| ≤ 2 ^ 87 := (abs_rv_le ht D.h).trans (by exact_mod_cast H.2.2.2.2.2.1)
  have b2 : -(2 ^ 85 : ℝ) ≤ rv D.h t := le_trans (by exact_mod_cast H.2.2.2.2.2.2.1) (rlow_le ht D.h)
  have a0 : 0 < (2 + t) / 4 := by linarith only [t0]
  have a1 : (2 + t) / 4 ≤ 1 := by linarith only [t2]
  have u : rv D.h t / 2 ^ 86 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; norm_num; norm_num at b1; linarith only [(abs_le.1 b1).2]
  have l : -(1 / 2) ≤ rv D.h t / 2 ^ 86 := by rw [le_div_iff₀ (by positivity)]; norm_num; norm_num at b2; linarith only [b2]
  rw [SC.c, SC.H0]
  have m1 := mul_le_mul_of_nonneg_left u a0.le
  have m2 := mul_le_mul_of_nonneg_left l a0.le
  constructor <;> linarith only [m1, m2, a0, a1]

theorem SC.small (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) :
    |x ^ ((2 + t) / 4) * (1 + (2 + t) / 4 * D.H t x) - D.c t * Real.Gamma ((2 + t) / 4 + 1) * igamma ((2 + t) / 4) x| ≤
      (1 / 2 ^ 62 + 3 / 2 ^ 78) * ((2 + t) / 4) * x ^ ((2 + t) / 4) := by
  have H := of_decide_eq_true K.h1
  have ht : |t| ≤ 2 := abs_le.2 ⟨t0.le, t2⟩
  have s0 : (0 : ℝ) < eS 22 1 := by exact_mod_cast eS_pos 22 1
  refine small_P (h' := fun y => (4 * ev D.g t (4 * y - 2) + 4 * y * (ev (pmap rder D.g) t (4 * y - 2) * 4)) / 2 ^ 86) (by linarith only [t0]) (by positivity) x0 x1 (fun y _ => ?_) (fun y hy => ?_)
  · have d1 : HasDerivAt (fun y : ℝ => 4 * y - 2) 4 y := by simpa using ((hasDerivAt_id y).const_mul 4).sub_const 2
    have d2 : HasDerivAt (fun y : ℝ => 2 + (4 * y - 2)) 4 y := d1.const_add 2
    have d3 := (hasDerivAt_ev t D.g (4 * y - 2)).comp y d1
    refine (((d2.mul d3).const_add (rv D.h t)).div_const (2 ^ 86)).congr_deriv ?_
    simp only [Function.comp]; ring
  · have z0 : -2 < 4 * y - 2 := by linarith only [hy.1]
    have z1 : 4 * y - 2 ≤ 2 := by linarith only [hy.2]
    have b := (abs_ev_le ht (abs_le.2 ⟨z0.le, z1⟩) (resH D.h D.g)).trans (show _ ≤ (2 : ℝ) ^ 88 * eS 22 1 / 2 ^ 62 by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast H.1)
    have e := eR_near z0 z1
    rw [ev_resH, D.c_eq] at b
    rw [show (2 + (4 * y - 2)) / 4 = y by ring] at e
    have ec : 1 + (2 + t) / 4 * D.H t 0 = D.c t := rfl
    have c3 := SC.c_range K t0 t2
    rw [ec]
    have eh : (2 + t) / 4 * D.H t y = D.c t - 1 + (2 + t) / 4 * (4 * y * ev D.g t (4 * y - 2) / 2 ^ 86) := by rw [← ec, D.H0, SC.H]; ring
    rw [eh]
    generalize D.c t = c at *
    generalize ev D.g t (4 * y - 2) = g at *
    generalize ev (pmap rder D.g) t (4 * y - 2) = g' at *
    generalize rv (eR 22 1) (4 * y - 2) = V at *
    generalize (eS 22 1 : ℝ) = s at *
    set X := s * ((24 + 4 * t) * g + (32 + 16 * (4 * y - 2)) * g') + 2 ^ 88 * c * V with hX
    rw [show y * ((4 * g + 4 * y * (g' * 4)) / 2 ^ 86) + (c - 1 + (2 + t) / 4 * (4 * y * g / 2 ^ 86)) + 1 - c * Real.exp (-y) =
      y * (X / (2 ^ 88 * s)) - c * (Real.exp (-y) - (1 - y * (V / s))) by rw [hX]; field_simp; ring]
    have q1 : |X / (2 ^ 88 * s)| ≤ 1 / 2 ^ 62 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 88 * s), div_le_iff₀ (by positivity)]; refine b.trans (le_of_eq ?_); ring
    have q2 : |y * (X / (2 ^ 88 * s))| ≤ 1 / 2 ^ 62 * y := by rw [abs_mul, abs_of_pos hy.1, mul_comm]; exact mul_le_mul_of_nonneg_right q1 hy.1.le
    have q3 : |c * (Real.exp (-y) - (1 - y * (V / s)))| ≤ 3 / 2 ^ 78 * y := by
      rw [abs_mul, abs_of_pos (by linarith only [c3.1])]
      refine (mul_le_mul c3.2 e (abs_nonneg _) (by norm_num)).trans (le_of_eq ?_); ring
    refine (abs_sub _ _).trans ?_
    linarith only [q2, q3]

end Mathri.Special.GammaInc
