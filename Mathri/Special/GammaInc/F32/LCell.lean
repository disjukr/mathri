/-
`L(a) = log(Γ(1 + a))/a` on `(0, 1]` by the polynomial of the words `wL`, within `2^-36`
(`Mathri.Special.GammaInc.F32.LCert`): on cells around `c = 1 + a₀`
with the Taylor model of `log Γ` there; around `c = 1` it is relative to `a`.
-/
module

public import Mathri.Real.LogGammaTM1
public import Mathri.Special.GammaInc.F32.Coef
public import Mathri.Erf.F32.Poly
public import FloatLib.Numerics.Enclosure.Special.Gamma

@[expose] public section

namespace Mathri.Special.GammaInc.F32

open Mathri.Real FloatLib.Numerics Data
open Mathri.Erf (dq)

/-- The polynomial `a·L`. -/
def aL : List ℚ := 0 :: wL.map dq

/-- The error times `a` around `a₀`, `|a - a₀| ≤ r`, `a₀ > r`. -/
def lErr (a0 r : ℚ) : ℚ :=
  if h : 0 < 1 + a0 + (2 : ℕ) then
    let T := zTM (1 + a0) r 2 h 12 56 60 24
    let I := Enclosure.lgamma (1 + a0) 52
    pabs (padd (padd T.p [(I.lo + I.hi) / 2]) (psmul (-1) (pshift aL a0))) r + r * |T.e| + (I.hi - I.lo) / 2
  else 1

/-- And relative to `a`, `a ≤ r`. -/
def lErr0 (r : ℚ) : ℚ :=
  if h : 0 < (1 : ℚ) + (2 : ℕ) then
    let T := zTM 1 r 2 h 12 56 60 24
    let D := padd T.p (psmul (-1) aL)
    if D.headI = 0 then pabs D.tail r + T.e else 1
  else 1

/-- What a cell shows: the error within `2^-36·(a₀ - r)`. -/
def lOK (a0 r : ℚ) : Bool :=
  decide (0 ≤ r) && decide (0 < a0 - r) && decide (lErr a0 r ≤ 1 / 2 ^ 36 * (a0 - r))

theorem lcell0 (hl : lErr0 (1 / 256) ≤ 1 / 2 ^ 36) {a : ℝ} (h0 : 0 < a) (h : a ≤ 1 / 256) : |Real.log (Real.Gamma (1 + a)) - a * pv (wL.map dq) a| ≤ 1 / 2 ^ 36 * a := by
  have hp : 0 < (1 : ℚ) + (2 : ℕ) := by norm_num
  have hT := tm1_zTM (c := 1) (r := 1 / 256) (m := 2) hp (by norm_num) (by norm_num) (fun j _ => by
    have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    rw [abs_of_pos (by linarith only [this])]; linarith only [this]) 12 56 60 24 a
    (by rw [abs_of_pos h0]; push_cast; exact h)
  unfold lErr0 at hl
  rw [dite_eq_left hp] at hl
  simp only at hl
  generalize zTM 1 (1 / 256) 2 hp 12 56 60 24 = T at hT hl
  split at hl
  · next hD =>
    have e : pv (padd T.p (psmul (-1) aL)) a = pv T.p a - a * pv (wL.map dq) a := by
      rw [pv_padd, pv_psmul, aL]; simp only [pv]; push_cast; ring
    have hc := abs_pv_le (r := 1 / 256) (s := a) (by rw [abs_of_pos h0]; push_cast; exact h) (padd T.p (psmul (-1) aL)).tail
    have e2 : pv (padd T.p (psmul (-1) aL)) a = a * pv (padd T.p (psmul (-1) aL)).tail a := by
      cases hq : padd T.p (psmul (-1) aL) with
      | nil => simp [pv]
      | cons d ds => rw [hq] at hD; simp only [List.headI] at hD; simp [pv, hD]
    push_cast at hT
    rw [Real.Gamma_one, abs_one, Real.log_one, sub_zero, abs_of_pos (Real.Gamma_pos_of_pos (by linarith only [h0])), abs_of_pos h0] at hT
    have hl' : (pabs (padd T.p (psmul (-1) aL)).tail (1 / 256) : ℝ) + T.e ≤ 1 / 2 ^ 36 := by
      have := (Rat.cast_le (K := ℝ)).2 hl; push_cast at this ⊢; exact this
    have k := mul_le_mul_of_nonneg_right hl' h0.le
    have k2 := mul_le_mul_of_nonneg_left hc h0.le
    have s := abs_sub_le (Real.log (Real.Gamma (1 + a))) (pv T.p a) (a * pv (wL.map dq) a)
    rw [← e, e2, abs_mul, abs_of_pos h0] at s
    linarith only [hT, k, k2, s]
  · norm_num at hl

theorem lcell {a0 r : ℚ} (hk : lOK a0 r = true) {a : ℝ} (h1 : (a0 : ℝ) - r ≤ a) (h2 : a ≤ a0 + r) :
    |Real.log (Real.Gamma (1 + a)) - a * pv (wL.map dq) a| ≤ 1 / 2 ^ 36 * a := by
  unfold lOK at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨r0, d0⟩, hl⟩ := hk
  have a00 : 0 < a0 := by linarith only [r0, d0]
  have hp : 0 < 1 + a0 + (2 : ℕ) := by push_cast; linarith only [a00]
  have hh : |a - a0| ≤ r := by rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hT := tm1_zTM (c := 1 + a0) (r := r) (m := 2) hp r0 (by push_cast; linarith only [d0]) (fun j _ => by
    have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    rw [abs_of_pos (by linarith only [this, a00])]; linarith only [this, d0]) 12 56 60 24 (a - a0) hh
  have c0 : (0 : ℝ) < 1 + a0 := by exact_mod_cast (by linarith only [a00] : (0 : ℚ) < 1 + a0)
  have a0' : 0 < a := lt_of_lt_of_le (by exact_mod_cast d0) h1
  have hI := (Enclosure.lgamma_spec (x := 1 + a0) (fun m hm => by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    linarith only [hm, this, a00]) 52).1
  obtain ⟨i1, i2⟩ := hI
  rw [lgamma_eq_log_abs] at i1 i2
  unfold lErr at hl
  rw [dite_eq_left hp] at hl
  simp only at hl
  generalize zTM (1 + a0) r 2 hp 12 56 60 24 = T at hT hl
  generalize Enclosure.lgamma (1 + a0) 52 = I at i1 i2 hl
  have hc := abs_pv_le hh (padd (padd T.p [(I.lo + I.hi) / 2]) (psmul (-1) (pshift aL a0)))
  have hl' : (pabs (padd (padd T.p [(I.lo + I.hi) / 2]) (psmul (-1) (pshift aL a0))) r : ℝ) + r * |(T.e : ℝ)| + (I.hi - I.lo) / 2 ≤
      1 / 2 ^ 36 * (a0 - r) := by
    have := (Rat.cast_le (K := ℝ)).2 hl; push_cast at this ⊢; exact this
  have e : pv (padd (padd T.p [(I.lo + I.hi) / 2]) (psmul (-1) (pshift aL a0))) (a - a0) =
      pv T.p (a - a0) + (I.lo + I.hi) / 2 - a * pv (wL.map dq) a := by
    rw [pv_padd, pv_padd, pv_psmul, pv_pshift, add_sub_cancel, aL]; simp only [pv]; push_cast; ring
  rw [e] at hc
  push_cast at hT i1 i2
  rw [show (1 : ℝ) + a0 + (a - a0) = 1 + a by ring, abs_of_pos (Real.Gamma_pos_of_pos (by linarith only [a0'] : 0 < 1 + a)),
    abs_of_pos (Real.Gamma_pos_of_pos c0)] at hT
  rw [abs_of_pos (Real.Gamma_pos_of_pos c0)] at i1 i2
  have hT' : |Real.log (Real.Gamma (1 + a)) - Real.log (Real.Gamma (1 + a0)) - pv T.p (a - a0)| ≤ r * |(T.e : ℝ)| := by
    have k1 := mul_le_mul_of_nonneg_right (le_abs_self (T.e : ℝ)) (abs_nonneg (a - a0))
    have k2 := mul_le_mul_of_nonneg_left hh (abs_nonneg (T.e : ℝ))
    linarith only [hT, k1, k2]
  have m := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 36)
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨t1, t2⟩ := abs_le.1 hT'
  rw [abs_le]
  constructor
  · linarith only [c1, t1, i1, hl', m]
  · linarith only [c2, t2, i2, hl', m]

end Mathri.Special.GammaInc.F32
