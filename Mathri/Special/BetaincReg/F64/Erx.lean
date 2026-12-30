/-
`erfcx(s)/2` for `0 ≤ s ≤ 4` by the program's polynomial in `z = h + k/(3/2 + s)`, times `1/(3/2 + s)` (`exq_near`): a polynomial of degree 26 nearly
solves the differential equation of `erfcx` (`Mathri.Special.GammaInc.ecx_back`, from the value at 4), and the program's is near it.
-/
module

public import Mathri.Special.BetaincReg.F64.HornerE
public import Mathri.Special.BetaincReg.F64.Tab.EX
public import Mathri.Special.BetaincReg.F64.Tab.EXR
public import Mathri.Special.GammaInc.Cheb
public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.Special.GammaInc.EcxCell
import Mathri.Real.ErfcxChk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set

set_option exponentiation.threshold 2000

/-- `2^130 h` and `2^130 k`. -/
def exH : ℤ := iv (Tab.EX.exZ.getD 1 0)
def exK : ℤ := iv (Tab.EX.exZ.getD 0 0)

/-- `2z`, for `v = 1/(3/2 + s)`. -/
noncomputable def exX (v : ℝ) : ℝ := (exH + exK * v) / 2 ^ 129

/-- `2^90/√π`. -/
def exC : ℤ := 698432875221511754675081770

/-- `2^132 k²` times the residual. -/
def exE : Row :=
  let V : Row := [-2 * exH, 2 ^ 130]
  let V2 := rprod V V
  radd (radd (rsc (-1) (rprod (rprod V2 V) (rder Tab.EXR.exR))) (rsc (-2 ^ 130) (rprod V2 Tab.EXR.exR)))
    (radd (rprod (radd [-2 ^ 133 * exK * exK] (rsc (3 * 2 ^ 131 * exK) V)) Tab.EXR.exR) [2 ^ 132 * exK * exK * exC])

/-- The residual is at most `2^-58`. -/
def exOK : Bool := decide (rmag (rE exE) * 2 ^ 58 ≤ (2 ^ 132 * exK * exK * 2 ^ 90).natAbs)

set_option maxRecDepth 100000 in
theorem ex_ok : exOK = true := by decide +kernel

theorem exC_near : |(exC : ℝ) / 2 ^ 90 - 1 / √Real.pi| ≤ 1 / 2 ^ 62 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have p : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have a1 : (exC : ℝ) / 2 ^ 90 - 1 / 2 ^ 62 ≤ 1 / √Real.pi := by
    rw [le_div_iff₀ p, ← le_div_iff₀' (by unfold exC; push_cast; norm_num), Real.sqrt_le_left (by unfold exC; push_cast; norm_num)]
    refine h2.le.trans ?_
    unfold exC; push_cast; norm_num
  have a2 : 1 / √Real.pi ≤ (exC : ℝ) / 2 ^ 90 + 1 / 2 ^ 62 := by
    rw [div_le_iff₀ p, ← div_le_iff₀' (by unfold exC; push_cast; norm_num)]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h1.le)
    unfold exC; push_cast; norm_num
  rw [abs_le]; constructor <;> linarith only [a1, a2]

/-! ## The differential equation -/

/-- What nearly solves it. -/
noncomputable def exY (s : ℝ) : ℝ := 2 * (rv Tab.EXR.exR (exX (1 / (3 / 2 + s))) / 2 ^ 90 * (1 / (3 / 2 + s)))

private theorem kh : exK < 0 ∧ -(2 ^ 130 * 3 : ℤ) ≤ 3 * exH + 2 * exK ∧ 11 * exH + 2 * exK ≤ 2 ^ 130 * 11 := by decide +kernel

theorem exX_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 4) : |exX (1 / (3 / 2 + s))| ≤ 2 := by
  obtain ⟨k0, k1, k2⟩ := kh
  have k0' : (exK : ℝ) < 0 := by exact_mod_cast k0
  have k1' : (-(2 ^ 130 * 3) : ℝ) ≤ 3 * exH + 2 * exK := by exact_mod_cast k1
  have k2' : (11 * exH + 2 * exK : ℝ) ≤ 2 ^ 130 * 11 := by exact_mod_cast k2
  have p : 0 < 3 / 2 + s := by linarith only [h0]
  have v0 : 1 / (3 / 2 + s) ≤ 2 / 3 := by rw [div_le_iff₀ p]; linarith only [h0]
  have v1 : 2 / 11 ≤ 1 / (3 / 2 + s) := by rw [le_div_iff₀ p]; linarith only [h1]
  have a := mul_le_mul_of_nonneg_left v0 (neg_nonneg.2 k0'.le)
  have c := mul_le_mul_of_nonneg_left v1 (neg_nonneg.2 k0'.le)
  unfold exX
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 129), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith only [a, c, k1', k2']

theorem exY_ode {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 4) : ∃ Y', HasDerivAt exY Y' s ∧ |Y' - 2 * s * exY s + 2 / √Real.pi| ≤ 1 / 2 ^ 57 * (2 / √Real.pi) := by
  have p : 0 < 3 / 2 + s := by linarith only [h0]
  have dv : HasDerivAt (fun s : ℝ => 1 / (3 / 2 + s)) (-(1 / (3 / 2 + s)) ^ 2) s := by
    refine (((hasDerivAt_id s).const_add (3 / 2)).inv p.ne').congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp only [id]; field_simp
    · exact Filter.Eventually.of_forall fun y => by simp
  have hx := exX_mem h0 h1
  obtain ⟨v, hv⟩ : ∃ v, v = 1 / (3 / 2 + s) := ⟨_, rfl⟩
  rw [← hv] at dv hx
  have v0 : 0 < v := by rw [hv]; positivity
  have hs : s = 1 / v - 3 / 2 := by rw [hv, one_div_one_div]; ring
  have dx : HasDerivAt (fun s : ℝ => exX (1 / (3 / 2 + s))) (exK * (-v ^ 2) / 2 ^ 129) s := ((dv.const_mul (exK : ℝ)).const_add (exH : ℝ)).div_const _
  have dp := ((show HasDerivAt (rv Tab.EXR.exR) _ (exX (1 / (3 / 2 + s))) from hasDerivAt_rv _ _).comp s dx).div_const (2 ^ 90)
  refine ⟨_, (dp.mul dv).const_mul 2, ?_⟩
  have b := abs_rv_le hx exE
  have b' : (rmag (rE exE) : ℝ) * 2 ^ 58 ≤ 2 ^ 132 * exK * exK * 2 ^ 90 := by
    have h := of_decide_eq_true ex_ok
    have h2 : ((2 ^ 132 * exK * exK * 2 ^ 90).natAbs : ℤ) = 2 ^ 132 * exK * exK * 2 ^ 90 := Int.natAbs_of_nonneg (by
      rw [show 2 ^ 132 * exK * exK * 2 ^ 90 = 2 ^ 132 * (exK * exK) * 2 ^ 90 by ring]; exact mul_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg _)) (by norm_num))
    have h3 : ((rmag (rE exE) * 2 ^ 58 : ℕ) : ℤ) ≤ 2 ^ 132 * exK * exK * 2 ^ 90 := by rw [← h2]; exact_mod_cast h
    exact_mod_cast h3
  have K0 : (0 : ℝ) < (exK : ℝ) * exK := mul_self_pos.2 (by have := kh.1; exact_mod_cast this.ne)
  simp only [Function.comp_apply, exY]
  rw [← hv]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = rmag (rE exE) := ⟨_, rfl⟩
  rw [← hm] at b b'
  simp only [exE, rv_radd, rv_rsc, rv_rprod, rv] at b
  push_cast at b
  have ex : exX v = (exH + exK * v) / 2 ^ 129 := rfl
  have nc := exC_near
  generalize rv Tab.EXR.exR (exX v) = Q at b ⊢
  generalize rv (rder Tab.EXR.exR) (exX v) = Q' at b ⊢
  rw [ex] at b
  generalize (exK : ℝ) = K at *
  generalize (exH : ℝ) = H at *
  generalize (exC : ℝ) = C at *
  have b2 : |2 ^ 132 * (K * K) * 2 ^ 90 * ((-(K * v ^ 3 * Q' / 2 ^ 129) - v ^ 2 * Q - (2 - 3 * v) * Q + C) / 2 ^ 90)| ≤ m := by
    refine le_trans (le_of_eq (congrArg _ ?_)) b
    field_simp; ring
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 132 * (K * K) * 2 ^ 90)] at b2
  have b3 : |(-(K * v ^ 3 * Q' / 2 ^ 129) - v ^ 2 * Q - (2 - 3 * v) * Q + C) / 2 ^ 90| ≤ 1 / 2 ^ 58 := by
    refine le_of_mul_le_mul_left (b2.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 132 * (K * K) * 2 ^ 90)
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith only [b']
  have e : 2 * (Q' * (K * -v ^ 2 / 2 ^ 129) / 2 ^ 90 * v + Q / 2 ^ 90 * -v ^ 2) - 2 * s * (2 * (Q / 2 ^ 90 * v)) + 2 / √Real.pi =
      2 * ((-(K * v ^ 3 * Q' / 2 ^ 129) - v ^ 2 * Q - (2 - 3 * v) * Q + C) / 2 ^ 90) - 2 * (C / 2 ^ 90 - 1 / √Real.pi) := by
    rw [hs]; field_simp; ring
  rw [e]
  have c1 : 1 / 2 + 1 / 20 ≤ 1 / √Real.pi := by
    have h : √Real.pi ≤ 20 / 11 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_lt_d2]
    refine le_trans (by norm_num) (one_div_le_one_div_of_le (Real.sqrt_pos.2 Real.pi_pos) h)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (2 : ℝ), abs_mul (2 : ℝ), abs_two, show 2 / √Real.pi = 2 * (1 / √Real.pi) by ring]
  norm_num at b3 nc c1 ⊢; linarith only [b3, nc, c1]

/-! ## The value at 4 -/

/-- `exY 4`. -/
def exY4 : ℚ := 2 * (Tab.EXR.exR.foldr (fun (a : ℤ) q => (a : ℚ) + (11 * exH + 2 * exK) / (11 * 2 ^ 129) * q) 0 / 2 ^ 90 * (2 / 11))

theorem exY4_eq : exY 4 = exY4 := by
  have h : ∀ (x : ℚ) (l : Row), rv l x = ((l.foldr (fun (a : ℤ) q => (a : ℚ) + x * q) 0 : ℚ) : ℝ) := fun x l => by
    induction l with
    | nil => simp [rv]
    | cons a l ih => rw [rv, ih, List.foldr_cons]; push_cast; ring
  have e : exX (1 / (3 / 2 + 4)) = (((11 * exH + 2 * exK) / (11 * 2 ^ 129) : ℚ) : ℝ) := by
    unfold exX; push_cast; field_simp; ring
  unfold exY exY4
  rw [e, h]; push_cast; ring

set_option maxRecDepth 100000 in
private theorem ex4_ok : Mathri.Real.erfcxChk 4 (1 / 2 ^ 80) [exY4] 100 1 100 1 ≤ 1 / 2 ^ 61 ∧ 1 / 7 - 1 / 50 ≤ exY4 := by decide +kernel

/-- **`exY` is `erfcx`.** -/
theorem exY_near {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 4) : |exY s - erfcx s| ≤ 1 / 2 ^ 57 * erfcx s := by
  have k := Mathri.Real.abs_sub_erfcx_le_chk (c := 4) (r := 1 / 2 ^ 80) (by norm_num) (P := [exY4]) (n := 100) (N := 1) (k := 100) (m := 1) one_pos one_pos
    (h := 0) (by rw [abs_zero]; positivity)
  have k2 : ((Mathri.Real.erfcxChk 4 (1 / 2 ^ 80) [exY4] 100 1 100 1 : ℚ) : ℝ) ≤ 1 / 2 ^ 61 := by
    have := (Rat.cast_le (K := ℝ)).2 ex4_ok.1; push_cast at this; exact this
  have k3 := k.trans k2
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil, mul_zero, add_zero] at k3
  rw [← exY4_eq] at k3
  push_cast at k3
  have k4 : (1 : ℝ) / 7 - 1 / 50 ≤ exY 4 := by
    rw [exY4_eq]; have := (Rat.cast_le (K := ℝ)).2 ex4_ok.2; push_cast at this; exact this
  refine ecx_back (Y := exY) (Y' := fun y => if h : y ∈ Icc s 4 then (exY_ode (h0.trans h.1) h.2).choose else 0) (δ := 1 / 2 ^ 57) h0 h1
    (fun y hy => by simp only [hy, dite_true]; exact (exY_ode (h0.trans hy.1) hy.2).choose_spec.1)
    (fun y hy => by simp only [hy, dite_true]; exact (exY_ode (h0.trans hy.1) hy.2).choose_spec.2) ?_ le_rfl
  refine k3.trans ?_
  have := (abs_le.1 k3).2
  norm_num at this k4 ⊢; linarith only [this, k4]

/-! ## The program's polynomial -/

/-- The coefficients by the powers of `2z`, times `2^152`. -/
def exQ : Row :=
  let n : List ℤ := [iv (Tab.EX.exA.getD 0 0) + iv (Tab.EX.exA.getD 1 0), iv (Tab.EX.exA.getD 2 0) + iv (Tab.EX.exA.getD 3 0)] ++ Tab.EX.exP.map iv
  n.zipIdx.map fun p => p.1 * 2 ^ (22 - p.2)

def exQOK : Bool := (Tab.EX.exA ++ Tab.EX.exP ++ Tab.EX.exZ).all ivOK && decide (rmag (rE (radd exQ (rsc (-2 ^ 62) Tab.EXR.exR))) * 100 ≤ 8 * 2 ^ 99)

set_option maxRecDepth 100000 in
theorem exQ_ok : exQOK = true := by decide +kernel

/-- The program's polynomial, exactly. -/
noncomputable def exF (z : ℝ) : ℝ := val (d64 (Tab.EX.exA.getD 0 0).toNat) + val (d64 (Tab.EX.exA.getD 1 0).toNat) +
  z * (val (d64 (Tab.EX.exA.getD 2 0).toNat) + val (d64 (Tab.EX.exA.getD 3 0).toNat) + z * hR z (fun w : BitVec 64 => val (d64 w.toNat)) Tab.EX.exP)

theorem exF_eq (z : ℝ) : exF z = rv exQ (2 * z) / 2 ^ 152 := by
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.1 exQ_ok
  have ok : ∀ w ∈ Tab.EX.exA ++ Tab.EX.exP ++ Tab.EX.exZ, (iv w : ℝ) = 2 ^ 130 * val (d64 w.toNat) := fun w hw => ivOK_spec (List.all_eq_true.1 h w hw)
  have g : ∀ (l : List ℤ) (n : ℕ), n + l.length ≤ 22 → rv ((l.zipIdx n).map fun p => p.1 * 2 ^ (22 - p.2)) (2 * z) = 2 ^ (22 - n) * hR z (fun a : ℤ => (a : ℝ)) l := by
    intro l
    induction l with
    | nil => intro n _; simp [rv, hR]
    | cons a l ih =>
      intro n hn
      rw [List.length_cons] at hn
      have := ih (n + 1) (by omega)
      simp only [List.zipIdx_cons, List.map_cons, rv, this, hR, List.foldr_cons]
      rw [show 22 - n = 22 - (n + 1) + 1 by omega]
      push_cast; ring
  have a0 := ok (Tab.EX.exA.getD 0 0) (by decide +kernel)
  have a1 := ok (Tab.EX.exA.getD 1 0) (by decide +kernel)
  have a2 := ok (Tab.EX.exA.getD 2 0) (by decide +kernel)
  have a3 := ok (Tab.EX.exA.getD 3 0) (by decide +kernel)
  have e := hR_smul z (2 ^ 130) (r := fun w => (iv w : ℝ)) (r' := fun w : BitVec 64 => val (d64 w.toNat)) (l := Tab.EX.exP)
    (fun w hw => ok w (List.mem_append_left _ (List.mem_append_right _ hw)))
  have e2 : hR z (fun a : ℤ => (a : ℝ)) (Tab.EX.exP.map iv) = hR z (fun w => (iv w : ℝ)) Tab.EX.exP := hR_map z _ _ _
  unfold exQ
  rw [g _ 0 (by decide +kernel)]
  have c : ∀ (a : ℤ) l, hR z (fun a : ℤ => (a : ℝ)) (a :: l) = a + z * hR z (fun a : ℤ => (a : ℝ)) l := fun a l => rfl
  rw [List.cons_append, List.cons_append, List.nil_append, c, c, e2, e, Int.cast_add, Int.cast_add, a0, a1, a2, a3]
  unfold exF
  ring

/-- **`erfcx/2`.** -/
theorem exq_near {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 4) :
    |exF ((exH + exK * (1 / (3 / 2 + s))) / 2 ^ 130) * (1 / (3 / 2 + s)) - erfcx s / 2| ≤ 9 / 100 / 2 ^ 53 := by
  have x := exX_mem h0 h1
  have y := exY_near h0 h1
  obtain ⟨-, h⟩ := Bool.and_eq_true_iff.1 exQ_ok
  have h' : (rmag (rE (radd exQ (rsc (-2 ^ 62) Tab.EXR.exR))) : ℝ) * 100 ≤ 8 * 2 ^ 99 := by exact_mod_cast of_decide_eq_true h
  have b := abs_rv_le x (radd exQ (rsc (-2 ^ 62) Tab.EXR.exR))
  rw [rv_radd, rv_rsc] at b
  have p : 0 < 3 / 2 + s := by linarith only [h0]
  have v0 : 1 / (3 / 2 + s) ≤ 2 / 3 := by rw [div_le_iff₀ p]; linarith only [h0]
  have v1 : 0 < 1 / (3 / 2 + s) := by positivity
  have e1 := erfcx_pos s
  have e2 := erfcx_le_one h0
  unfold exY at y
  rw [exF_eq, show 2 * (((exH : ℝ) + exK * (1 / (3 / 2 + s))) / 2 ^ 130) = exX (1 / (3 / 2 + s)) by unfold exX; ring]
  generalize 1 / (3 / 2 + s) = v at *
  generalize rv exQ (exX v) = q at *
  generalize rv Tab.EXR.exR (exX v) = r at *
  have b2 : |q / 2 ^ 152 - r / 2 ^ 90| ≤ 8 / 100 / 2 ^ 53 := by
    rw [show q / 2 ^ 152 - r / 2 ^ 90 = (q + ((-2 ^ 62 : ℤ) : ℝ) * r) / 2 ^ 152 by push_cast; ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 152),
      div_le_iff₀ (by positivity)]
    refine b.trans ?_; norm_num at h' ⊢; linarith only [h']
  have b3 : |(q / 2 ^ 152 - r / 2 ^ 90) * v| ≤ 8 / 100 / 2 ^ 53 * (2 / 3) := by
    rw [abs_mul, abs_of_pos v1]; exact mul_le_mul b2 v0 v1.le (by positivity)
  have t := abs_add_le ((q / 2 ^ 152 - r / 2 ^ 90) * v) (1 / 2 * (2 * (r / 2 ^ 90 * v) - erfcx s))
  rw [show (q / 2 ^ 152 - r / 2 ^ 90) * v + 1 / 2 * (2 * (r / 2 ^ 90 * v) - erfcx s) = q / 2 ^ 152 * v - erfcx s / 2 by ring, abs_mul (1 / 2 : ℝ),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t
  refine t.trans ?_
  norm_num at b3 y ⊢; linarith only [b3, y, e2]

end Mathri.Special.BetaincReg.F64
