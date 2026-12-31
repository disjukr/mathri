/-
The normal quantile `Z(r)`, `Φ(-Z(r)) = e^(-r²)`, as a polynomial on each piece of an interval of `r`: the checks of a piece. `ZP.ok`: the logarithm of
`φ(Z)·Z'` over `2r·e^(-r²)` changes at a rate below `2^-d`. `ZP.cmp`: a rational `N/D` is within `15/2^36·(1 + Z)` of the piece. A piece is a `UP` with one row.
-/
module

public import Mathri.Special.GammaIncInv.USpl
public import Mathri.Special.GammaIncInv.UBase
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc.Cheb Set

namespace ZP

open Ex in
/-- `(-Z·Z'² + Z''/r⁰ + 2r·Z' - Z'/r)·r`, times `2^(3k)·th²·q0`. -/
def num (P : UP) : Ex :=
  let a := poly P.Q
  let d := poly (pmap rder P.Q)
  let e := poly (pmap rder (pmap rder P.Q))
  let t := poly [[P.tm, P.th]]
  add (mul (cst (P.q0 ^ 2)) (add (mul (mul (cst (-1)) a) (mul (mul d d) t)) (add (mul (cst (2 ^ (2 * P.k))) (mul e t)) (mul (cst (-(2 ^ (2 * P.k) * P.th))) d))))
    (mul (cst (2 * 2 ^ (2 * P.k) * P.th)) (mul (mul t t) d))

def ok (d : ℕ) (P : UP) : Bool :=
  let l := (Ex.poly (pmap rder P.Q)).lo
  decide (0 < P.th) && decide (0 < P.q0) && decide ((2 * P.th : Int) < P.tm) && decide (0 < l) &&
  decide ((2 ^ d * (num P).hi : Int) ≤ l * (P.tm - 2 * P.th) * 2 ^ (2 * P.k) * P.th * P.q0)

theorem ev_num {P : UP} (h1 : 0 < P.th) (h2 : 0 < P.q0) (t : ℝ) (t0 : t ≠ 0) (hd : P.R1 0 t ≠ 0) :
    (num P).ev 0 (P.z t) = (-P.R 0 t * P.R1 0 t + P.R2 0 t / P.R1 0 t + 2 * t - 1 / t) * (P.R1 0 t * t * (2 ^ P.k) ^ 3 * P.th ^ 2 * P.q0) := by
  have a : (P.th : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have b : (P.q0 : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  have K : (2 : ℝ) ^ P.k ≠ 0 := by positivity
  have T : (P.tm + P.th * P.z t : ℝ) = t * P.q0 := by rw [UP.z]; field_simp; ring
  have e : (-P.R 0 t * P.R1 0 t + P.R2 0 t / P.R1 0 t + 2 * t - 1 / t) * (P.R1 0 t * t * (2 ^ P.k) ^ 3 * P.th ^ 2 * P.q0) =
      (-P.R 0 t * P.R1 0 t ^ 2 * t + P.R2 0 t * t + 2 * t ^ 2 * P.R1 0 t - P.R1 0 t) * ((2 ^ P.k) ^ 3 * P.th ^ 2 * P.q0) := by
    field_simp
  rw [e]
  simp only [num, Ex.ev, UP.R, UP.R1, UP.R2]
  rw [show ev [[P.tm, (P.th : Int)]] 0 (P.z t) = t * P.q0 by rw [← T]; simp [ev, rv]; ring]
  push_cast
  rw [pow_mul']
  generalize (2 : ℝ) ^ P.k = K' at *
  field_simp; ring

theorem good {d : ℕ} {P : UP} (h : ok d P = true) {t : ℝ} (ht : t ∈ Icc P.lo P.hi) :
    0 < t ∧ 0 < P.R1 0 t ∧ |-P.R 0 t * P.R1 0 t + P.R2 0 t / P.R1 0 t + 2 * t - 1 / t| ≤ 1 / 2 ^ d := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have a : (0 : ℝ) < P.th := by exact_mod_cast h1
  have b : (0 : ℝ) < P.q0 := by exact_mod_cast h2
  have K : (0 : ℝ) < 2 ^ P.k := by positivity
  have hz := UP.abs_z h1 h2 ht
  have l := Ex.lo_le (w := 0) (by norm_num) hz (Ex.poly (pmap rder P.Q))
  have h4' : (0 : ℝ) < (Ex.poly (pmap rder P.Q)).lo := by exact_mod_cast h4
  have h3' : (2 * P.th : ℝ) < P.tm := by exact_mod_cast h3
  have t1 : (P.tm - 2 * P.th : ℝ) ≤ t * P.q0 := (div_le_iff₀ b).1 ht.1
  have t0 : 0 < t := pos_of_mul_pos_left (by linarith only [t1, h3'] : 0 < t * P.q0) b.le
  have D : 0 < P.R1 0 t := mul_pos (div_pos (h4'.trans_le l) K) (div_pos b a)
  refine ⟨t0, D, ?_⟩
  have k := Ex.abs_le (w := 0) (by norm_num) hz (num P)
  rw [ev_num h1 h2 t t0.ne' D.ne', abs_mul] at k
  have M : 0 < P.R1 0 t * t * (2 ^ P.k) ^ 3 * P.th ^ 2 * P.q0 := by positivity
  rw [abs_of_pos M] at k
  refine le_of_mul_le_mul_right (k.trans ?_) M
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  have h5' : (2 ^ d * (num P).hi : ℝ) ≤ (Ex.poly (pmap rder P.Q)).lo * (P.tm - 2 * P.th) * 2 ^ (2 * P.k) * P.th * P.q0 := by exact_mod_cast h5
  have e : P.R1 0 t * t * (2 ^ P.k) ^ 3 * P.th ^ 2 * P.q0 = (Ex.poly (pmap rder P.Q)).ev 0 (P.z t) * (t * P.q0) * 2 ^ (2 * P.k) * P.th * P.q0 := by
    rw [UP.R1, pow_mul']; simp only [Ex.ev]; field_simp
  rw [e, mul_comm]
  refine h5'.trans ?_
  have := mul_le_mul l t1 (by linarith only [h3']) (h4'.le.trans l)
  gcongr

/-- `q^m·p((tm + th·z)/q)`. -/
def hom (tm th : Int) (q : ℕ) : ℕ → Row → Row
  | _, [] => []
  | 0, _ :: _ => []
  | m + 1, a :: r => radd [a * q ^ (m + 1)] (rprod [tm, th] (hom tm th q m r))

theorem rv_hom {tm th : Int} {q : ℕ} (hq : 0 < q) (z : ℝ) : ∀ (m : ℕ) (p : Row), p.length ≤ m → rv (hom tm th q m p) z = q ^ m * rv p ((tm + th * z) / q)
  | _, [], _ => by simp [hom, rv]
  | 0, _ :: _, h => by simp at h
  | m + 1, a :: r, h => by
    have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    simp only [hom, rv_radd, rv_rprod, rv, rv_hom hq z m r (by simpa using h)]; push_cast; rw [pow_succ]; field_simp; ring

open Ex in
def cmp (N D : Row) (P : UP) : Bool :=
  let n := poly [hom P.tm P.th P.q0 7 N]
  let d := poly [hom P.tm P.th P.q0 7 D]
  let a := poly P.Q
  decide (0 < P.th) && decide (0 < P.q0) && decide (N.length ≤ 7) && decide (D.length ≤ 7) && decide (0 < d.lo) &&
  decide ((2 ^ 36 * (add (mul (cst (2 ^ P.k)) n) (mul (cst (-1)) (mul a d))).hi : Int) ≤ 15 * (mul d (add (cst (2 ^ P.k)) a)).lo)

theorem cmp_ok {N D : Row} {P : UP} (h : cmp N D P = true) {t : ℝ} (ht : t ∈ Icc P.lo P.hi) :
    0 < rv D t ∧ |rv N t / rv D t - P.R 0 t| ≤ 15 / 2 ^ 36 * (1 + P.R 0 t) := by
  simp only [cmp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have a : (0 : ℝ) < P.th := by exact_mod_cast h1
  have b : (0 : ℝ) < P.q0 := by exact_mod_cast h2
  have hz := UP.abs_z h1 h2 ht
  have T : ((P.tm : ℝ) + (P.th : Int) * P.z t) / P.q0 = t := by rw [UP.z]; push_cast; field_simp; ring
  have en := rv_hom (tm := P.tm) (th := P.th) h2 (P.z t) 7 N h3
  have ed := rv_hom (tm := P.tm) (th := P.th) h2 (P.z t) 7 D h4
  rw [T] at en ed
  have l1 := Ex.lo_le (w := 0) (by norm_num) hz (Ex.poly [hom P.tm P.th P.q0 7 D])
  have l2 := Ex.lo_le (w := 0) (by norm_num) hz (Ex.mul (Ex.poly [hom P.tm P.th P.q0 7 D]) (Ex.add (Ex.cst (2 ^ P.k)) (Ex.poly P.Q)))
  have l3 := Ex.abs_le (w := 0) (by norm_num) hz (Ex.add (Ex.mul (Ex.cst (2 ^ P.k)) (Ex.poly [hom P.tm P.th P.q0 7 N]))
    (Ex.mul (Ex.cst (-1)) (Ex.mul (Ex.poly P.Q) (Ex.poly [hom P.tm P.th P.q0 7 D]))))
  rw [ev_row, ed] at l1
  have Q0 : (0 : ℝ) < P.q0 ^ 7 := by positivity
  have h5' : (0 : ℝ) < (Ex.poly [hom P.tm P.th P.q0 7 D]).lo := by exact_mod_cast h5
  have D0 : 0 < rv D t := pos_of_mul_pos_right (h5'.trans_le l1) Q0.le
  refine ⟨D0, ?_⟩
  have ev1 : ∀ (r : Row) (v w : ℝ), ev [r] v w = rv r w := fun r v w => ev_row r v w
  simp only [Ex.ev, ev1, en, ed] at l2 l3
  have h6' : (2 ^ 36 * (Ex.add (Ex.mul (Ex.cst (2 ^ P.k)) (Ex.poly [hom P.tm P.th P.q0 7 N]))
    (Ex.mul (Ex.cst (-1)) (Ex.mul (Ex.poly P.Q) (Ex.poly [hom P.tm P.th P.q0 7 D])))).hi : ℝ) ≤
      15 * (Ex.mul (Ex.poly [hom P.tm P.th P.q0 7 D]) (Ex.add (Ex.cst (2 ^ P.k)) (Ex.poly P.Q))).lo := by exact_mod_cast h6
  have K : (0 : ℝ) < 2 ^ P.k := by positivity
  have M : 0 < rv D t * P.q0 ^ 7 * 2 ^ P.k := by positivity
  refine le_of_mul_le_mul_right ?_ M
  rw [← abs_of_pos M, ← abs_mul, abs_of_pos M]
  have e1 : (rv N t / rv D t - P.R 0 t) * (rv D t * P.q0 ^ 7 * 2 ^ P.k) =
      ((2 ^ P.k : Int) : ℝ) * (P.q0 ^ 7 * rv N t) + ((-1 : Int) : ℝ) * (ev P.Q 0 (P.z t) * (P.q0 ^ 7 * rv D t)) := by
    rw [UP.R]; push_cast; field_simp; ring
  have e2 : 15 / 2 ^ 36 * (1 + P.R 0 t) * (rv D t * P.q0 ^ 7 * 2 ^ P.k) = 15 / 2 ^ 36 * (P.q0 ^ 7 * rv D t * (((2 ^ P.k : Int) : ℝ) + ev P.Q 0 (P.z t))) := by
    rw [UP.R]; push_cast; field_simp
  rw [e1, e2]
  refine l3.trans ?_
  linarith only [l2, h6']

end ZP

end Mathri.Special.GammaIncInv
