/-
What the rows of the binary64 `dilog` are checked against (docs/dilog.md): around `c = 1 + σ·a/2^t`, `σ = ±1`, a Taylor
polynomial of `Li₂` with integer coefficients (`tayOK`, `tayOK_spec`), from `(c + z)·Li₂'(c + z) = -log|1 - c - z|`, whose
right side has the series of `log (a/2^t ± z)`, and the value `Li₂(c)` (`Mathri.Special.Dilog.dlOK`).
-/
module

public import Mathri.Special.Dilog.Encl
public import Mathri.Special.F64.TayRow
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof

@[expose] public section

namespace Mathri.Special.Dilog.F64

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Special.F64 Mathri.Poly FloatLib.Floats
  FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- The coefficients of `p(-x)`. -/
def altL : List ℤ → List ℤ
  | [] => []
  | a :: p => a :: smul (-1) (altL p)

theorem ev_altL (x : ℝ) : ∀ p : List ℤ, ev (altL p) x = ev p (-x)
  | [] => rfl
  | a :: p => by rw [altL, ev, ev_smul, ev_altL x p, ev]; push_cast; ring

/-- `σ·p(σ·x)`, `σ = 1` or `-1`. -/
def flipL (pos : Bool) (p : List ℤ) : List ℤ := if pos then p else smul (-1) (altL p)

/-- The sign. -/
def sgn (pos : Bool) : ℤ := if pos then 1 else -1

theorem ev_flipL (pos : Bool) (p : List ℤ) (x : ℝ) : ev (flipL pos p) x = sgn pos * ev p (sgn pos * x) := by
  cases pos
  · simp only [flipL, sgn, Bool.false_eq_true, ite_false]; rw [ev_smul, ev_altL]; push_cast; rw [neg_one_mul x]
  · simp only [flipL, sgn, ite_true]; push_cast; rw [one_mul, one_mul]

/-- What the check of a Taylor polynomial is given: `c = 1 + σ·a/2^t`, `|z| ≤ 2^-q`, the coefficients `L` of the logarithm
(`Mathri.Special.F64.LogRow.logOK`), and `Y = 2^100·log (a/2^t)`. -/
structure TayC where
  pos : Bool
  t : ℕ
  a : ℕ
  q : ℕ
  L : List ℤ
  Y : ℤ

/-- The center. -/
def TayC.c (D : TayC) : ℚ := 1 + sgn D.pos * (D.a / 2 ^ D.t)

/-- `2^(100+t)` times `log|1 - c - z| + (c + z)·P'(z)`, `P = z·S(z)/2^100`. -/
def resid (D : TayC) (S : List ℤ) : List ℤ :=
  add (smul (2 ^ D.t) (D.Y :: flipL D.pos D.L))
    (add (smul (2 ^ D.t + sgn D.pos * D.a) (deriv (0 :: S))) (0 :: smul (2 ^ D.t) (deriv (0 :: S))))

/-- The check of the Taylor polynomial `S` of the row `C`. -/
def tayOK (D : TayC) (C : TayRow.RowC) : Bool :=
  decide (0 < D.a ∧ 1 ≤ D.q ∧ C.b * 2 ^ D.q ≤ 2 ^ C.s) && decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b) &&
    decide (2 * (C.b * 2 ^ D.t) ≤ D.a * 2 ^ C.s) && decide (1 / 32 + (C.b / 2 ^ C.s : ℚ) ≤ |D.c|) &&
    LogRow.logOK D.t D.a 1 0 D.L &&
    decide (2 * (C.b / 2 ^ C.s : ℚ) ^ D.L.length / ((D.a : ℚ) / 2 ^ D.t) ^ (D.L.length + 1) ≤ 1 / 2 ^ 70) &&
    (fun I : RationalInterval => decide (|I.lo - D.Y / 2 ^ 100| + (I.hi - I.lo) ≤ 1 / 2 ^ 98))
      (Enclosure.BinaryGrid.log ((D.a : ℚ) / 2 ^ D.t) 80 160) &&
    Nat.ble (LogRow.ab D.q (resid D C.S)) (Nat.pow 2 (Nat.add 31 D.t)) &&
    dlOK 140 130 90 160 D.c (C.y / 2 ^ 120) (1 / 2 ^ 107)

private theorem ev_shift (S : List ℤ) (z : ℝ) : ev (0 :: S) z = z * ev S z := by rw [ev]; push_cast; ring

/-- The residual. -/
private theorem resid_le {D : TayC} {S : List ℤ} {z r : ℝ} (ha : 0 < D.a) (hq : |z| ≤ 1 / 2 ^ D.q) (hz : |z| ≤ r) (hr : r ≤ 1 / 2)
    (hrc : r ≤ (D.a : ℝ) / 2 ^ D.t / 2) (hL : LogRow.logOK D.t D.a 1 0 D.L = true)
    (hT : 2 * r ^ D.L.length / ((D.a : ℝ) / 2 ^ D.t) ^ (D.L.length + 1) ≤ 1 / 2 ^ 70)
    (hY : |Real.log ((D.a : ℝ) / 2 ^ D.t) - D.Y / 2 ^ 100| ≤ 1 / 2 ^ 98)
    (hR : LogRow.ab D.q (resid D S) ≤ 2 ^ (31 + D.t)) :
    |Real.log ((D.a : ℝ) / 2 ^ D.t + sgn D.pos * z) + ((D.c : ℝ) + z) * (ev (deriv (0 :: S)) z / 2 ^ 100)| ≤ 1 / 2 ^ 68 := by
  have s1 : |(sgn D.pos : ℝ)| = 1 := by unfold sgn; split_ifs <;> norm_num
  have hz' : |(sgn D.pos : ℝ) * z| ≤ r := by rw [abs_mul, s1, one_mul]; exact hz
  have k1 := LogRow.log_near (lam := 1) ha hL hz' hr hrc (ε := 1 / 2 ^ 70) (by rw [Int.cast_one, abs_one, one_mul]; exact hT)
  rw [Int.cast_one, one_mul, one_mul] at k1
  have k2 := (LogRow.ab_spec hq (resid D S)).trans ((Nat.cast_le (α := ℝ)).2 hR)
  have eR : ev (resid D S) z / (2 ^ 100 * 2 ^ D.t) = D.Y / 2 ^ 100 + z * (sgn D.pos * ev D.L (sgn D.pos * z)) / 2 ^ 100 +
      ((D.c : ℝ) + z) * (ev (deriv (0 :: S)) z / 2 ^ 100) := by
    unfold resid TayC.c
    rw [ev_add, ev_add, ev_smul, ev_smul, ev, ev, ev_smul, ev_flipL]; push_cast
    field_simp; ring
  have k3 : |ev (resid D S) z / (2 ^ 100 * 2 ^ D.t)| ≤ 1 / 2 ^ 69 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 100 * 2 ^ D.t), div_le_iff₀ (by positivity)]
    refine k2.trans (le_of_eq ?_)
    push_cast; rw [pow_add]; field_simp
  rw [eR] at k3
  have e2 := abs_mul (sgn D.pos : ℝ) z
  rw [s1, one_mul] at e2
  rw [e2] at k1
  have k5 : |z| * (1 / 2 ^ 70 + 2 / 2 ^ 100) ≤ 1 / 2 * (1 / 2 ^ 70 + 2 / 2 ^ 100) :=
    mul_le_mul_of_nonneg_right (hz.trans hr) (by positivity)
  set lg := Real.log ((D.a : ℝ) / 2 ^ D.t + sgn D.pos * z)
  set l0 := Real.log ((D.a : ℝ) / 2 ^ D.t)
  set Q := ((D.c : ℝ) + z) * (ev (deriv (0 :: S)) z / 2 ^ 100)
  set T := ev D.L (sgn D.pos * z)
  rw [show lg + Q = (lg - l0 - sgn D.pos * z * (T / 2 ^ 100)) + (l0 - D.Y / 2 ^ 100) +
    (D.Y / 2 ^ 100 + z * (sgn D.pos * T) / 2 ^ 100 + Q) by ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  norm_num at k1 k3 k5 hY ⊢
  linarith only [k1, k3, k5, hY]

/-- **The Taylor polynomial** of `Li₂` around `c`. -/
theorem tayOK_spec {D : TayC} {C : TayRow.RowC} (h : tayOK D C = true) : TayRow.Tay dilog D.c C := by
  simp only [tayOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hq1, hq⟩, b1⟩, b2⟩, h2⟩, hc⟩, hL⟩, hT⟩, hY⟩, hR⟩, hv⟩ := h
  have hv := dlOK_spec hv
  refine ⟨by push_cast at hv; exact hv, fun z h1 h2' => ?_⟩
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have ht : (0 : ℝ) < 2 ^ D.t := by positivity
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have hz : |z| ≤ (C.b : ℝ) / 2 ^ C.s := by
    rw [abs_le, ← neg_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hs.le).trans h1,
      h2'.trans (div_le_div_of_nonneg_right b1' hs.le)⟩
  have hq' : (C.b : ℝ) * 2 ^ D.q ≤ 2 ^ C.s := by exact_mod_cast hq
  have hrq : (C.b : ℝ) / 2 ^ C.s ≤ 1 / 2 ^ D.q := by
    rw [div_le_div_iff₀ hs (by positivity)]; linarith only [hq']
  have hr : (C.b : ℝ) / 2 ^ C.s ≤ 1 / 2 := by
    refine hrq.trans ?_
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [this]
  have h2r : 2 * ((C.b : ℝ) * 2 ^ D.t) ≤ D.a * 2 ^ C.s := by exact_mod_cast h2
  have hrc : (C.b : ℝ) / 2 ^ C.s ≤ (D.a : ℝ) / 2 ^ D.t / 2 := by
    rw [div_div, div_le_div_iff₀ hs (by positivity)]; linarith only [h2r]
  have hT' := (Rat.cast_le (K := ℝ)).2 hT
  push_cast at hT'
  have hc' := (Rat.cast_le (K := ℝ)).2 hc
  push_cast at hc'
  have ha' : (0 : ℝ) < D.a := by exact_mod_cast ha
  have hY' : |Real.log ((D.a : ℝ) / 2 ^ D.t) - D.Y / 2 ^ 100| ≤ 1 / 2 ^ 98 := by
    have hd := (Rat.cast_le (K := ℝ)).2 hY
    push_cast at hd
    have hk := Enclosure.BinaryGrid.contains_log ((D.a : ℚ) / 2 ^ D.t) 80 160 (by
      have : (0 : ℚ) < D.a := by exact_mod_cast ha
      positivity)
    push_cast at hk
    obtain ⟨c1, c2⟩ := hk
    set I := Enclosure.BinaryGrid.log ((D.a : ℚ) / 2 ^ D.t) 80 160
    refine (abs_sub_le _ (I.lo : ℝ) _).trans (le_trans ?_ hd)
    rw [abs_of_nonneg (by linarith only [c1])]; linarith only [c2]
  set r := (C.b : ℝ) / 2 ^ C.s
  set c' := (D.a : ℝ) / 2 ^ D.t with hc'd
  have c0 : 0 < c' := by positivity
  -- the derivative of the difference
  have ec : (D.c : ℝ) = 1 + sgn D.pos * c' := by unfold TayC.c; push_cast; rfl
  have key : ∀ w : ℝ, |w| ≤ |z| → HasDerivAt (fun w => dilog (D.c + w) - w * (ev C.S w / 2 ^ 100))
      (-(Real.log (1 - (D.c + w)) / (D.c + w)) - ev (deriv (0 :: C.S)) w / 2 ^ 100) w ∧
      |-(Real.log (1 - (D.c + w)) / (D.c + w)) - ev (deriv (0 :: C.S)) w / 2 ^ 100| ≤ 4 / 2 ^ 64 := by
    intro w hw
    have hwr := hw.trans hz
    have cw : 1 / 32 ≤ |(D.c : ℝ) + w| := by
      have := abs_sub_abs_le_abs_sub (D.c : ℝ) (-w)
      rw [abs_neg, sub_neg_eq_add] at this; linarith only [this, hc', hwr]
    have cw0 : (D.c : ℝ) + w ≠ 0 := fun h => by rw [h, abs_zero] at cw; norm_num at cw
    have pos : 0 < c' + sgn D.pos * w := by
      have t : |(sgn D.pos : ℝ) * w| = |w| := by
        rw [abs_mul, show |(sgn D.pos : ℝ)| = 1 by unfold sgn; split_ifs <;> norm_num, one_mul]
      have := (abs_le.1 (t.le.trans hwr)).1
      linarith only [this, hrc, c0]
    have eone : 1 - ((D.c : ℝ) + w) = -(sgn D.pos * (c' + sgn D.pos * w)) := by
      rw [ec]; unfold sgn; split_ifs <;> push_cast <;> ring
    have elog : Real.log (1 - ((D.c : ℝ) + w)) = Real.log (c' + sgn D.pos * w) := by
      rw [eone, Real.log_neg_eq_log]; unfold sgn; split_ifs
      · push_cast; rw [one_mul]
      · push_cast; rw [neg_one_mul (_ + _), Real.log_neg_eq_log]
    have cw1 : (D.c : ℝ) + w ≠ 1 := fun h => by
      rw [h, sub_self] at eone
      have : (sgn D.pos : ℝ) ≠ 0 := by unfold sgn; split_ifs <;> norm_num
      exact (mul_ne_zero this pos.ne') (neg_eq_zero.1 eone.symm)
    constructor
    · have d1 := (dilog_hasDerivAt cw0 cw1).comp_const_add (D.c : ℝ) w
      have d2 := (hasDerivAt_ev (0 :: C.S) w).div_const ((2 : ℝ) ^ 100)
      have e : (fun w => ev (0 :: C.S) w / 2 ^ 100) = fun w => w * (ev C.S w / 2 ^ 100) := by
        funext w; rw [ev_shift, mul_div_assoc]
      rw [e] at d2
      exact d1.sub d2
    · have R := resid_le (S := C.S) ha (hwr.trans hrq) hwr hr hrc hL hT' hY' (Nat.le_of_ble_eq_true hR)
      rw [← hc'd, ← elog] at R
      rw [show -(Real.log (1 - (D.c + w)) / (D.c + w)) - ev (deriv (0 :: C.S)) w / 2 ^ 100 =
        -(Real.log (1 - (D.c + w)) + (D.c + w) * (ev (deriv (0 :: C.S)) w / 2 ^ 100)) / (D.c + w) by field_simp; ring,
        abs_div, abs_neg, div_le_iff₀ (by linarith only [cw])]
      norm_num at R ⊢; linarith only [R, cw]
  have mv := (convex_Icc (-|z|) |z|).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 4 / 2 ^ 64)
    (f := fun w => dilog (D.c + w) - w * (ev C.S w / 2 ^ 100))
    (f' := fun w => -(Real.log (1 - (D.c + w)) / (D.c + w)) - ev (deriv (0 :: C.S)) w / 2 ^ 100)
    (fun w hw => (key w (abs_le.2 hw)).1.hasDerivWithinAt)
    (fun w hw => by rw [Real.norm_eq_abs]; exact (key w (abs_le.2 hw)).2)
    (x := 0) (y := z) ⟨neg_nonpos.2 (abs_nonneg z), abs_nonneg z⟩ (abs_le.1 le_rfl)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, add_zero, zero_mul, sub_zero] at mv
  rw [show dilog (D.c + z) - dilog D.c - z * (ev C.S z / 2 ^ 100) = dilog (D.c + z) - z * (ev C.S z / 2 ^ 100) - dilog D.c by ring]
  linarith only [mv]

end Mathri.Special.Dilog.F64
