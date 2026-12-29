/-
The arctangent of a small pair by its series (`aSer`, `aSer_ok`), as `arctan u = u·R(u²)`.
-/
module

public import Mathri.Special.F64.Wp
public import Mathri.Special.Ellint3.F64.Poly
import Mathri.Special.F64.WpMore
import Mathri.Special.Ellint3.F64.Term
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real

set_option exponentiation.threshold 2000

/-- `arctan u`, `u ≤ 0.031`. -/
def aSer (b : Bool) (u : Pair) : Pair :=
  let z := u.1 * u.1
  pF2 u.1 (pFm b (u.1 * z) (paF b z) u.2)

/-- `u₁²`. -/
private theorem at_sq {u : Binary64} {I : ℝ} (fu : Fin64 u) (I0 : 0 < I) (hI : I ≤ 31 / 1000) (h : |val u - I| ≤ (9 / 8 + 1 / 2 ^ 20) / 2 ^ 53 * I) :
    Fin64 (u * u) ∧ |val (u * u) - I ^ 2| ≤ (13 / 4 + 1 / 2 ^ 17) / 2 ^ 53 * I ^ 2 + 1 / 2 ^ 1000 := by
  have a := abs_le.1 h
  have k : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  have p : |val u * val u - I ^ 2| ≤ (9 / 4 + 1 / 2 ^ 18) / 2 ^ 53 * I ^ 2 := by
    have q := wp_bmul h h
    have r := wp_bmul (abs_of_pos I0).le h
    rw [show val u * val u - I ^ 2 = (val u - I) * (val u - I) + 2 * (I * (val u - I)) by ring]
    have s := abs_add_le ((val u - I) * (val u - I)) (2 * (I * (val u - I)))
    rw [abs_mul 2, abs_two] at s
    have t := sq_nonneg I
    linarith only [q, r, s, t]
  have p2 : |val u * val u| ≤ (1 + 1 / 2 ^ 50) * I ^ 2 := by
    have := abs_add_le (val u * val u - I ^ 2) (I ^ 2)
    rw [sub_add_cancel, abs_of_nonneg (sq_nonneg I)] at this
    linarith only [this, p, sq_nonneg I]
  have I2 : I ^ 2 ≤ 1 := pow_le_one₀ I0.le (by linarith only [hI])
  obtain ⟨f, -, e⟩ := op_mul fu fu (p2.trans (by linarith only [I2, (by norm_num : (2 : ℝ) ≤ 2 ^ 1000)]))
  refine ⟨f, ?_⟩
  have := abs_add_le (val (u * u) - val u * val u) (val u * val u - I ^ 2)
  rw [sub_add_sub_cancel] at this
  linarith only [this, e, p, p2, sq_nonneg I]

theorem aSer_ok (b : Bool) {u : Pair} {k I : ℝ} {n : ℕ} (h : Wp k (9 / 8) n u I) (I0 : 0 < I) (hI : I ≤ 31 / 1000) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 24) (hn : n ≤ 470) :
    Wp (1002 / 1000 * k + 346 / 100000 * 2 ^ 47) (9 / 8) (n + 1) (aSer b u) (I * rcI (I ^ 2)) := by
  have r1 := h.err
  have r2 := h.ln
  have I1 := h.lo.resolve_left I0.ne'
  rw [abs_of_pos I0] at r1 r2 I1
  have I470 : 1 / 2 ^ 470 ≤ I := (wp_two hn).1.trans I1
  have k' : k / 2 ^ 100 ≤ 1 / 2 ^ 20 / 2 ^ 53 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at hk ⊢; linarith only [hk]
  have a1 : |val u.1 - I| ≤ (9 / 8 + 1 / 2 ^ 20) / 2 ^ 53 * I := by
    have := h.head_err
    rw [abs_of_pos I0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith only [k']) I0.le)
  obtain ⟨f2, a2⟩ := at_sq h.fh I0 hI a1
  set z := u.1 * u.1 with hz
  set e := I ^ 2 with he
  have E0 : 0 < e := by positivity
  have h2 : e ≤ 961 / 1000000 := by
    have := pow_le_pow_left₀ I0.le hI 2
    exact this.trans (by norm_num)
  have aE : |e| = e := abs_of_pos E0
  obtain ⟨p1, p2, p3⟩ := pa_near b f2 (e := e) (by rw [aE]; linarith only [h2]) (a2.trans (by linarith only [h2, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70)]))
  rw [aE] at p3
  have R0 := rcI_two (e := e) (by rw [aE]; linarith only [h2])
  have R1 : 999 / 1000 ≤ rcI e ∧ rcI e ≤ 1001 / 1000 := by
    have x := abs_le.1 R0
    have : e ^ 2 ≤ 1 / 1000 * e := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [h2]) E0.le
    constructor <;> linarith only [x.1, x.2, this, E0, h2]
  set P := val (paF b z) with hP
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * I := by linarith only [I470, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * (1 / 2 ^ 470))]
  have W0 : 0 ≤ I * e := by positivity
  have W1 : I * e ≤ 961 / 1000000 * I := by linarith only [mul_le_mul_of_nonneg_left h2 I0.le]
  have z1 : |val z| ≤ (1 + 1 / 2 ^ 50) * e + 1 / 2 ^ 1000 := by
    have := abs_add_le (val z - e) e
    rw [sub_add_cancel, aE] at this
    linarith only [this, a2, E0]
  have i1 : |val u.1| ≤ (1 + 1 / 2 ^ 52) * I := by
    have := abs_add_le (val u.1 - I) I
    rw [sub_add_cancel, abs_of_pos I0] at this
    linarith only [this, a1, I0]
  have m1 : |val u.1 * val z| ≤ (1 + 1 / 2 ^ 49) * (I * e) + 1 / 2 ^ 499 * I := by
    have := wp_bmul i1 z1
    linarith only [this, W0, I0, T]
  obtain ⟨g1, -, m2⟩ := op_mul h.fh f2 (m1.trans (by linarith only [W1, hI, I0, (by norm_num : (1 : ℝ) ≤ 2 ^ 1000)]))
  set g := val (u.1 * z) with hg
  have m3 : |g| ≤ (1 + 1 / 2 ^ 48) * (I * e) + 1 / 2 ^ 498 * I := by
    have := abs_add_le (g - val u.1 * val z) (val u.1 * val z)
    rw [sub_add_cancel] at this
    linarith only [this, m1, m2, T, W0, I0]
  have m4 := wp_bmul m3 p2
  obtain ⟨g2, m5⟩ := fm_tight b g1 p1 h.fl (m4.trans (by linarith only [W1, hI, I0, (by norm_num : (1 : ℝ) ≤ 2 ^ 500)]))
    (r2.trans (by linarith only [hI, (by norm_num : (1 : ℝ) ≤ 2 ^ 500)]))
  set c := val (pFm b (u.1 * z) (paF b z) u.2) with hc
  have m6 := abs_add_le (g * P) (val u.2)
  have m7 : |c - (g * P + val u.2)| ≤ 671 / 1000 / 2 ^ 53 * (I * e) + 5 / 4 / 2 ^ 106 * I := by
    linarith only [m4, m5, m6, r2, T, W0, I0]
  have m8 : |c| ≤ 34 / 100 * (I * e) + 1 / 100 * I := by
    have := abs_add_le (c - (g * P + val u.2)) (g * P + val u.2)
    rw [sub_add_cancel] at this
    linarith only [this, m4, m6, m7, r2, W0, I0]
  have i2 : 99 / 100 * I ≤ |val u.1| := by
    have := abs_sub_abs_le_abs_sub I (val u.1)
    rw [abs_sub_comm I, abs_of_pos I0] at this
    linarith only [this, a1, I0]
  obtain ⟨F1, F2, F3, F4⟩ := wp_f2s h.fh g2 (i1.trans (by linarith only [hI, I0, (by norm_num : (1 : ℝ) ≤ 2 ^ 900)])) (m8.trans (by linarith only [i2, W1, I0]))
  have tot : |val u.1 + c - I * rcI e| ≤ k / 2 ^ 100 * I + 356 / 100 / 2 ^ 53 * (I * e) + 3 / 2 / 2 ^ 106 * I := by
    have x1 := wp_bmul m2 p2
    have x2 := wp_bmul (wp_bmul a1 z1) p2
    have x3 := wp_bmul (wp_bmul (abs_of_pos I0).le a2) p2
    have x4 := wp_bmul (abs_of_pos I0).le p3
    rw [show val u.1 + c - I * rcI e = (c - (g * P + val u.2)) + (val u.1 + val u.2 - I) + (g - val u.1 * val z) * P + (val u.1 - I) * val z * P +
      I * (val z - e) * P + I * (e * P - (rcI e - 1)) by ring]
    have y1 := abs_add_le ((c - (g * P + val u.2)) + (val u.1 + val u.2 - I) + (g - val u.1 * val z) * P + (val u.1 - I) * val z * P +
      I * (val z - e) * P) (I * (e * P - (rcI e - 1)))
    have y2 := abs_add_le ((c - (g * P + val u.2)) + (val u.1 + val u.2 - I) + (g - val u.1 * val z) * P + (val u.1 - I) * val z * P) (I * (val z - e) * P)
    have y3 := abs_add_le ((c - (g * P + val u.2)) + (val u.1 + val u.2 - I) + (g - val u.1 * val z) * P) ((val u.1 - I) * val z * P)
    have y4 := abs_add_le ((c - (g * P + val u.2)) + (val u.1 + val u.2 - I)) ((g - val u.1 * val z) * P)
    have y5 := abs_add_le (c - (g * P + val u.2)) (val u.1 + val u.2 - I)
    linarith only [x1, x2, x3, x4, y1, y2, y3, y4, y5, m1, m7, r1, T, W0, I0]
  have X0 : 999 / 1000 * I ≤ I * rcI e := by linarith only [mul_le_mul_of_nonneg_left R1.1 I0.le]
  have X1 : I * rcI e ≤ 1001 / 1000 * I := by linarith only [mul_le_mul_of_nonneg_left R1.2 I0.le]
  have aX : |I * rcI e| = I * rcI e := abs_of_pos (by linarith only [X0, I0])
  have ks : k / 2 ^ 100 * I ≤ 1 / 2 ^ 55 * I := mul_le_mul_of_nonneg_right (by linarith only [k']) I0.le
  have n1 : (1 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
  have n2 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  rw [show aSer b u = pF2 u.1 (pFm b (u.1 * z) (paF b z) u.2) from rfl]
  refine ⟨F1, F2, .inr (by rw [aX, n1]; linarith only [X0, I1, I0]), by rw [aX]; linarith only [X1, hI, I0, n2], ?_, ?_⟩
  · rw [aX]
    have := abs_add_le (val u.1 + c - I * rcI e) (I * rcI e)
    rw [sub_add_cancel, aX] at this
    linarith only [F4, this, tot, X0, X1, I0, W1, ks, T]
  · rw [F3, aX]
    refine tot.trans ?_
    have y := mul_le_mul_of_nonneg_left X0 (show 0 ≤ (1002 / 1000 * k + 346 / 100000 * 2 ^ 47) / 2 ^ 100 by positivity)
    have h1 : 0 ≤ k * I := by positivity
    linarith only [y, h1, W1, I0]

end Mathri.Special.Ellint3.F64
