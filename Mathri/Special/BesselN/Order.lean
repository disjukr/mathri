/-
`J_n` and `Y_n`, which `Mathri.Special.BesselJ.Real` defines by their series for every order `n ≥ 0`:

* `jR_rec`, `yR_rec`: `F_n + F_{n+2} = 2(n+1)/x·F_{n+1}`, term by term. So they are the solutions `sN` of
  `Mathri.Special.BesselN.Rec` from the orders 0 and 1 (`sN_jR`, `sN_yR`);
* `jR_has`, `yR_has`, `deriv_jR`, `deriv_yR`: `x·F_n' = n·F_n - x·F_{n+1}`;
* `jR_neg`: the parity of `J_n`;
* `jZ`, `yZ`: also the orders `n < 0`, by `F_{-n} = (-1)^n·F_n`, with the recurrence, the derivative and the parity.
-/
module

public import Mathri.Special.BesselN.Rec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Finset Mathri.Special.BesselI Mathri.Special.BesselK Mathri.Special.BesselJ

/-! ## `J_n` -/

private theorem ic_low (n k : ℕ) : ic n k = (n + 1 + k) * ic (n + 1) k := by
  rw [ic, ic, show k + (n + 1) = k + n + 1 by ring, Nat.factorial_succ (k + n)]; push_cast; field_simp; ring

private theorem ic_shift (n k : ℕ) : (k + 1) * ic (n + 1) (k + 1) = ic (n + 2) k := by
  rw [ic, ic, show k + 1 + (n + 1) = k + (n + 2) by ring, Nat.factorial_succ k]; push_cast; field_simp

/-- `e_n = (n+1)·e_{n+1} + s·e_{n+2}`. -/
private theorem E_rec (n : ℕ) (s : ℝ) : E (ic n) s = (n + 1) * E (ic (n + 1)) s + s * E (ic (n + 2)) s := by
  have s0 := (ic_small n).summable s
  have s1 := (ic_small (n + 1)).summable s
  have s2 := ((ic_small (n + 2)).summable s).mul_left s
  rw [E, E, E, ← tsum_mul_left (a := s), s0.tsum_eq_zero_add, s1.tsum_eq_zero_add]
  have e : ∀ k, ic n (k + 1) * s ^ (k + 1) = (n + 1) * (ic (n + 1) (k + 1) * s ^ (k + 1)) + s * (ic (n + 2) k * s ^ k) := fun k => by
    rw [ic_low n (k + 1), ← ic_shift n k]; push_cast; ring
  rw [tsum_congr e, (((summable_nat_add_iff 1).2 s1).mul_left _).tsum_add s2, tsum_mul_left, ic_low n 0]
  push_cast; ring

/-- **The recurrence of `J_n`.** -/
theorem jR_rec (n : ℕ) {x : ℝ} (hx : x ≠ 0) : jR (n + 2) x = 2 * (n + 1) / x * jR (n + 1) x - jR n x := by
  rw [jR_eq, jR_eq, jR_eq, E_rec n]
  generalize E (ic (n + 1)) (-(x ^ 2 / 4)) = a
  generalize E (ic (n + 2)) (-(x ^ 2 / 4)) = b
  rw [pow_succ (x / 2) (n + 1), pow_succ (x / 2) n]; field_simp; ring

/-! ## `Y_n` -/

/-- The coefficients `(H_k + H_{k+n})/(2·k!·(k+n)!)`. -/
noncomputable def hc (n k : ℕ) : ℝ := (hsum k + hsum (k + n)) / 2 * ic n k

theorem hc_small (n : ℕ) : Small (hc n) := fun k => by
  obtain ⟨a1, a2⟩ := hsum_bounds k
  obtain ⟨b1, b2⟩ := hsum_bounds (k + n)
  have h1 : (((k + n : ℕ) : ℝ)) ≤ (k + n).factorial := by exact_mod_cast Nat.self_le_factorial _
  have h2 : (0 : ℝ) < k.factorial := by positivity
  have h3 : (0 : ℝ) < (k + n).factorial := by positivity
  have h0 : (hsum k + hsum (k + n)) / 2 ≤ (k + n).factorial := by
    have : (k : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k n
    linarith only [a2, b2, h1, this]
  rw [hc, ic, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right h0 (by positivity)).trans (le_of_eq ?_)
  field_simp

private theorem hc_low (n k : ℕ) : hc n k = (n + 1 + k) * hc (n + 1) k - ic (n + 1) k / 2 := by
  rw [hc, hc, ic_low n k, show k + (n + 1) = (k + n) + 1 by ring, hsum]; push_cast; field_simp; ring

private theorem hc_shift (n k : ℕ) : (k + 1) * hc (n + 1) (k + 1) = hc (n + 2) k + ic (n + 1) (k + 1) / 2 := by
  rw [hc, hc, ← ic_shift n k, show k + 1 + (n + 1) = k + (n + 2) by ring, hsum]; field_simp; ring

private theorem ic_zero (n : ℕ) : ic n 0 = 1 / (n.factorial : ℝ) := by simp [ic]

private theorem Eh_rec (n : ℕ) (s : ℝ) :
    E (hc n) s = (n + 1) * E (hc (n + 1)) s + s * E (hc (n + 2)) s - 1 / (2 * ((n + 1).factorial : ℝ)) := by
  have s0 := (hc_small n).summable s
  have s1 := (hc_small (n + 1)).summable s
  have s2 := ((hc_small (n + 2)).summable s).mul_left s
  rw [E, E, E, ← tsum_mul_left (a := s), s0.tsum_eq_zero_add, s1.tsum_eq_zero_add]
  have e : ∀ k, hc n (k + 1) * s ^ (k + 1) = (n + 1) * (hc (n + 1) (k + 1) * s ^ (k + 1)) + s * (hc (n + 2) k * s ^ k) := fun k => by
    have h := hc_shift n k
    rw [hc_low n (k + 1), show hc (n + 2) k = (k + 1) * hc (n + 1) (k + 1) - ic (n + 1) (k + 1) / 2 by linarith only [h]]
    push_cast; ring
  rw [tsum_congr e, (((summable_nat_add_iff 1).2 s1).mul_left _).tsum_add s2, tsum_mul_left, hc_low n 0, ic_zero]
  push_cast; field_simp; ring

/-- The finite sum, times `(x/2)^n`, of `w = (x/2)²`. -/
noncomputable def finS (n : ℕ) (w : ℝ) : ℝ := ∑ k ∈ range n, ((n - k - 1).factorial : ℝ) / k.factorial * w ^ k

private theorem fin_rec (n : ℕ) (w : ℝ) :
    w * finS n w + finS (n + 2) w = (n + 1) * finS (n + 1) w + w ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have e : ∀ k ∈ range n, ((n + 2 - (k + 1) - 1).factorial : ℝ) / (k + 1).factorial * w ^ (k + 1) =
      (n + 1) * (((n + 1 - (k + 1) - 1).factorial : ℝ) / (k + 1).factorial * w ^ (k + 1)) -
        w * (((n - k - 1).factorial : ℝ) / k.factorial * w ^ k) := fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by have := mem_range.1 hk; omega⟩
    rw [show k + 1 + j + 2 - (k + 1) - 1 = j + 1 by omega, show k + 1 + j + 1 - (k + 1) - 1 = j by omega,
      show k + 1 + j - k - 1 = j by omega, Nat.factorial_succ j, Nat.factorial_succ k]
    push_cast; field_simp; ring
  rw [finS, finS, finS, sum_range_succ (n := n + 1), sum_range_succ', sum_range_succ', sum_congr rfl e, sum_sub_distrib,
    ← mul_sum, ← mul_sum, show n + 2 - (n + 1) - 1 = 0 by omega, show n + 2 - 0 - 1 = n + 1 by omega,
    show n + 1 - 0 - 1 = n by omega, Nat.factorial_succ n]
  push_cast; simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one]; field_simp; ring

/-- `Y_n` by the entire series and the finite sum. -/
theorem yR_eq (n : ℕ) (x : ℝ) : yR n x = 2 / Real.pi * ((Real.log (x / 2) + Real.eulerMascheroniConstant) * jR n x) -
    1 / Real.pi * (finS n ((x / 2) ^ 2) / (x / 2) ^ n) - 2 / Real.pi * ((x / 2) ^ n * E (hc n) (-(x ^ 2 / 4))) := by
  have e1 : ∑ k ∈ range n, ((n - k - 1).factorial : ℝ) / k.factorial * ((x / 2) ^ (2 * k) / (x / 2) ^ n) =
      finS n ((x / 2) ^ 2) / (x / 2) ^ n := by
    rw [finS, sum_div]; exact sum_congr rfl fun k _ => by rw [pow_mul]; ring
  have e2 : ∑' k : ℕ, (-1) ^ k * ((harmonic k : ℝ) + (harmonic (k + n) : ℝ)) * (x / 2) ^ (2 * k + n) /
      ((k.factorial : ℝ) * ((k + n).factorial : ℝ)) = 2 * ((x / 2) ^ n * E (hc n) (-(x ^ 2 / 4))) := by
    rw [E, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [hc, ic, pow_neg_sq, hsum_eq, hsum_eq, pow_add]; ring
  rw [yR, e1, e2]; ring

/-- **The recurrence of `Y_n`.** -/
theorem yR_rec (n : ℕ) {x : ℝ} (hx : x ≠ 0) : yR (n + 2) x = 2 * (n + 1) / x * yR (n + 1) x - yR n x := by
  have h := fin_rec n ((x / 2) ^ 2)
  have g := Eh_rec n (-(x ^ 2 / 4))
  rw [yR_eq, yR_eq, yR_eq, jR_rec n hx, g]
  rw [show finS (n + 2) ((x / 2) ^ 2) = (n + 1) * finS (n + 1) ((x / 2) ^ 2) + ((x / 2) ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) -
    (x / 2) ^ 2 * finS n ((x / 2) ^ 2) by linarith only [h]]
  generalize finS n ((x / 2) ^ 2) = a
  generalize finS (n + 1) ((x / 2) ^ 2) = b
  generalize E (hc (n + 1)) (-(x ^ 2 / 4)) = c
  generalize E (hc (n + 2)) (-(x ^ 2 / 4)) = d
  generalize (Real.log (x / 2) + Real.eulerMascheroniConstant) = l
  have hz : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  rw [show -(x ^ 2 / 4) = -(x / 2) ^ 2 by ring, show 2 * ((n : ℝ) + 1) / x = (n + 1) / (x / 2) by field_simp]
  generalize x / 2 = z at *
  have hp := Real.pi_pos.ne'
  have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [← pow_mul, show 2 * (n + 1) = n + n + 2 by ring, pow_add z (n + n), pow_add z n n, pow_add z n 2, pow_succ z n]
  have hzn := pow_ne_zero n hz
  generalize z ^ n = zn at *
  field_simp; ring

/-! ## The solutions -/

/-- `J_n` is the solution of order `n` from `J_0` and `J_1`. -/
theorem sN_jR (n : ℕ) {x : ℝ} (hx : 0 < x) : sN (jR 0) (jR 1) n x = jR n x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rw [sN_rec, ih (n + 1) (by omega), ih n (by omega), jR_rec n hx.ne']

theorem sN_yR (n : ℕ) {x : ℝ} (hx : 0 < x) : sN (yR 0) (yR 1) n x = yR n x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rw [sN_rec, ih (n + 1) (by omega), ih n (by omega), yR_rec n hx.ne']

theorem dN_jR (n : ℕ) {x : ℝ} (hx : 0 < x) : dN (jR 0) (jR 1) n x = n * jR n x - x * jR (n + 1) x := by
  rw [dN, sN_jR _ hx, sN_jR _ hx]

theorem dN_yR (n : ℕ) {x : ℝ} (hx : 0 < x) : dN (yR 0) (yR 1) n x = n * yR n x - x * yR (n + 1) x := by
  rw [dN, sN_yR _ hx, sN_yR _ hx]

/-! ## Parity -/

theorem jR_neg (n : ℕ) (x : ℝ) : jR n (-x) = (-1) ^ n * jR n x := by
  rw [jR_eq, jR_eq, show -x / 2 = -1 * (x / 2) by ring, mul_pow, neg_sq]; ring

/-! ## The derivatives -/

theorem yR_has (n : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (yR n) (n / x * yR n x - yR (n + 1) x) x := by
  have h := (sN_deriv sol_y hx n).1
  rw [sN_yR _ hx, sN_yR _ hx] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using (sN_yR n hy).symm

private theorem jR_has_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (jR n) (n / x * jR n x - jR (n + 1) x) x := by
  have h := (sN_deriv sol_j hx n).1
  rw [sN_jR _ hx, sN_jR _ hx] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using (sN_jR n hy).symm

theorem jR_has (n : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (jR n) (n / x * jR n x - jR (n + 1) x) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have a := ((jR_has_pos n (neg_pos.2 h)).comp x (hasDerivAt_neg x)).const_mul ((-1) ^ n)
    have e : (fun y => (-1) ^ n * (jR n ∘ Neg.neg) y) = jR n := funext fun y => by
      rw [Function.comp, jR_neg, ← mul_assoc, ← mul_pow]; simp
    rw [e] at a
    refine a.congr_deriv ?_
    have s : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [jR_neg, jR_neg, pow_succ, div_neg]
    linear_combination (n / x * jR n x - jR (n + 1) x) * s
  · exact jR_has_pos n h

/-- `x·J_n'`. -/
theorem deriv_jR (n : ℕ) {x : ℝ} (hx : x ≠ 0) : x * deriv (jR n) x = n * jR n x - x * jR (n + 1) x := by
  rw [(jR_has n hx).deriv]; field_simp

/-- `x·Y_n'`. -/
theorem deriv_yR (n : ℕ) {x : ℝ} (hx : 0 < x) : x * deriv (yR n) x = n * yR n x - x * yR (n + 1) x := by
  rw [(yR_has n hx).deriv]; field_simp

/-! ## Every integer order -/

/-- The sign of the order: `F_{-n} = (-1)^n·F_n`. -/
def sg (n : ℤ) : ℝ := if n < 0 then (-1) ^ n.natAbs else 1

/-- `J_n x`, for every integer `n`. -/
noncomputable def jZ (n : ℤ) (x : ℝ) : ℝ := sg n * jR n.natAbs x

/-- `Y_n x`, for every integer `n` and `x > 0`. -/
noncomputable def yZ (n : ℤ) (x : ℝ) : ℝ := sg n * yR n.natAbs x

theorem sg_nat (n : ℕ) : sg n = 1 := ite_eq_right (by omega)

theorem sg_neg_nat (n : ℕ) : sg (-n) = (-1) ^ n := by
  cases n with
  | zero => simp [sg]
  | succ n => rw [sg, ite_eq_left (by omega), Int.natAbs_neg, Int.natAbs_natCast]

theorem abs_sg (n : ℤ) : |sg n| = 1 := by
  unfold sg; split
  · rw [abs_pow, abs_neg, abs_one, one_pow]
  · exact abs_one

private def ext (F : ℕ → ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ := sg n * F n.natAbs x

private theorem ext_nat (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ext F n x = F n x := by rw [ext, sg_nat, one_mul, Int.natAbs_natCast]

private theorem ext_neg_nat (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ext F (-n) x = (-1) ^ n * F n x := by
  rw [ext, sg_neg_nat, Int.natAbs_neg, Int.natAbs_natCast]

/-- The recurrence holds through `n = 0`. -/
private theorem ext_rec {F : ℕ → ℝ → ℝ} {x : ℝ} (h : ∀ n : ℕ, F (n + 2) x = 2 * (n + 1) / x * F (n + 1) x - F n x) (n : ℤ) :
    ext F (n + 1) x = 2 * n / x * ext F n x - ext F (n - 1) x := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · cases m with
    | zero =>
      have a := ext_nat F 1 x
      have b := ext_neg_nat F 1 x
      push_cast at a b
      simp only [Nat.cast_zero, Int.cast_zero, zero_add, zero_sub, a, b]; ring
    | succ m =>
      rw [show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
        ext_nat, ext_nat, ext_nat, h m]
      push_cast; ring
  · cases m with
    | zero =>
      have a := ext_nat F 1 x
      have b := ext_neg_nat F 1 x
      push_cast at a b
      simp only [Nat.cast_zero, Int.cast_zero, neg_zero, zero_add, zero_sub, a, b]; ring
    | succ m =>
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, show -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) by push_cast; ring,
        ext_neg_nat, ext_neg_nat, ext_neg_nat, h m]
      push_cast; ring

theorem jZ_rec (n : ℤ) {x : ℝ} (hx : x ≠ 0) : jZ (n + 1) x = 2 * n / x * jZ n x - jZ (n - 1) x := ext_rec (fun n => jR_rec n hx) n

theorem yZ_rec (n : ℤ) {x : ℝ} (hx : x ≠ 0) : yZ (n + 1) x = 2 * n / x * yZ n x - yZ (n - 1) x := ext_rec (fun n => yR_rec n hx) n

theorem jZ_neg_order (n : ℕ) (x : ℝ) : jZ (-n) x = (-1) ^ n * jR n x := ext_neg_nat _ _ _

theorem yZ_neg_order (n : ℕ) (x : ℝ) : yZ (-n) x = (-1) ^ n * yR n x := ext_neg_nat _ _ _

theorem jZ_has (n : ℤ) {x : ℝ} (hx : 0 < x) : HasDerivAt (jZ n) (sg n * dN (jR 0) (jR 1) n.natAbs x / x) x := by
  refine ((jR_has n.natAbs hx.ne').const_mul (sg n)).congr_deriv ?_
  rw [dN_jR _ hx]; field_simp

theorem yZ_has (n : ℤ) {x : ℝ} (hx : 0 < x) : HasDerivAt (yZ n) (sg n * dN (yR 0) (yR 1) n.natAbs x / x) x := by
  refine ((yR_has n.natAbs hx).const_mul (sg n)).congr_deriv ?_
  rw [dN_yR _ hx]; field_simp

/-- `x·J_n'` and `x·Y_n'` for every integer order. -/
theorem deriv_jZ (n : ℤ) {x : ℝ} (hx : 0 < x) : x * deriv (jZ n) x = sg n * dN (jR 0) (jR 1) n.natAbs x := by
  rw [(jZ_has n hx).deriv]; field_simp

theorem deriv_yZ (n : ℤ) {x : ℝ} (hx : 0 < x) : x * deriv (yZ n) x = sg n * dN (yR 0) (yR 1) n.natAbs x := by
  rw [(yZ_has n hx).deriv]; field_simp

theorem jZ_neg (n : ℤ) (x : ℝ) : jZ n (-x) = (-1) ^ n.natAbs * jZ n x := by rw [jZ, jZ, jR_neg]; ring

/-- `|x·J_n'|` is even. -/
theorem deriv_jZ_neg (n : ℤ) (x : ℝ) : |-x * deriv (jZ n) (-x)| = |x * deriv (jZ n) x| := by
  have e : deriv (fun y => jZ n (-y)) x = (-1) ^ n.natAbs * deriv (jZ n) x := by
    rw [show (fun y => jZ n (-y)) = fun y => (-1) ^ n.natAbs * jZ n y from funext (jZ_neg n), deriv_const_mul_field]
  rw [deriv_comp_neg] at e
  rw [neg_mul_comm, e, mul_left_comm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end Mathri.Special.BesselN
