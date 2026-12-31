/-
`L(a) = log(Γ(a + 1))/a` against a polynomial of binary64 words in the normalised variable of a row `[lo, hi]` of `a`,
`v = α·a + β`. On `[0, 1]` it is compared with the polynomial `wL` of the incomplete gamma functions, which is within `2^-36`
(`lpoly_near`). A row further up is one Taylor model of `log Γ` around its middle; the difference of the polynomials is bounded on
an interval cut into pieces (`pbnd`).
-/
module

public import Mathri.Real.LogGammaTM1
public import Mathri.Real.PieceBound
public import Mathri.Special.GammaInc.F32.Coef
public import Mathri.Erf.F32.Poly
public import FloatLib.Numerics.Enclosure.Special.Gamma
import Mathri.Special.GammaInc.F32.LCert
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Real FloatLib.Numerics Mathri.Special.GammaInc.F32.Data
open Mathri.Erf (dq)

/-- `p(α·x + β)`. -/
def plin (α β : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: p => padd [c] (pmul [β, α] (plin α β p))

theorem pv_plin (α β : ℚ) (x : ℝ) : ∀ p, pv (plin α β p) x = pv p (α * x + β)
  | [] => rfl
  | c :: p => by simp only [plin, pv_padd, pv_pmul, pv_cons, pv_nil, pv_plin α β x p]; ring

/-- The check on `[0, 1]`. -/
def lgOK0 (ws : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m) && decide (pbnd (padd (plin 2 (-1) (ws.map dq)) (psmul (-1) (wL.map dq))) 0 (1 / m) m ≤ 9 / 10 / 2 ^ 32 - 1 / 2 ^ 36)

theorem lg0 {ws : List ℕ} {m : ℕ} (hk : lgOK0 ws m = true) {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) :
    |pv (ws.map dq) (2 * a - 1) - Real.log (Real.Gamma (a + 1)) / a| ≤ 9 / 10 / 2 ^ 32 := by
  simp only [lgOK0, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨m0, hk⟩ := hk
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have h := abs_pv_le_pbnd (padd (plin 2 (-1) (ws.map dq)) (psmul (-1) (wL.map dq))) (w := 1 / m) (by positivity) m 0 (s := a)
    (by simpa using h0.le) (by push_cast; rw [mul_one_div, div_self m0'.ne']; linarith only [h1])
  have hk' := (Rat.cast_le (K := ℝ)).2 hk
  rw [pv_padd, pv_psmul, pv_plin] at h
  push_cast at h hk'
  have k := Mathri.Special.GammaInc.F32.lpoly_near h0 h1
  rw [add_comm 1 a] at k
  have e : pv (wL.map dq) a - Real.log (Real.Gamma (a + 1)) / a = -((Real.log (Real.Gamma (a + 1)) - a * pv (wL.map dq) a) / a) := by
    field_simp; ring
  have k2 : |pv (wL.map dq) a - Real.log (Real.Gamma (a + 1)) / a| ≤ 1 / 2 ^ 36 := by
    rw [e, abs_neg, abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact k
  rw [← sub_eq_add_neg] at h
  have s := abs_sub_le (pv (ws.map dq) (2 * a - 1)) (pv (wL.map dq) a) (Real.log (Real.Gamma (a + 1)) / a)
  rw [show pv (ws.map dq) (2 * a - 1) - pv (wL.map dq) a = pv (ws.map dq) (2 * a - 1) + -1 * pv (wL.map dq) a by ring] at s
  linarith only [h, hk', k2, s]

/-- `log Γ(1 + a₀ + h) - (a₀ + h)·p(α(a₀ + h) + β)`, but for the error of the model. -/
def lgD (a0 α β : ℚ) (ws : List ℕ) (T : TMod) (I : RationalInterval) : List ℚ :=
  padd (padd T.p [(I.lo + I.hi) / 2]) (psmul (-1) (pmul [a0, 1] (plin α (α * a0 + β) (ws.map dq))))

/-- The check on `[a₀ - r, a₀ + r]`, for the tolerance `2^-e`. -/
def lgOK (a0 r α β : ℚ) (ws : List ℕ) (m e : ℕ) : Bool :=
  if h : 0 < 1 + a0 + (2 : ℕ) then
    let T := zTM (1 + a0) r 2 h 12 56 60 24
    let I := Enclosure.lgamma (1 + a0) 52
    decide (0 < m) && decide (0 ≤ r) && decide (0 < a0 - r) &&
      decide (pbnd (lgD a0 α β ws T I) (-r) (2 * r / m) m + r * |T.e| + (I.hi - I.lo) / 2 ≤ 1 / 2 ^ e * (a0 - r))
  else false

theorem lg1 {a0 r α β : ℚ} {ws : List ℕ} {m e : ℕ} (hk : lgOK a0 r α β ws m e = true) {a : ℝ} (h1 : (a0 : ℝ) - r ≤ a) (h2 : a ≤ a0 + r) :
    |pv (ws.map dq) (α * a + β) - Real.log (Real.Gamma (a + 1)) / a| ≤ 1 / 2 ^ e := by
  unfold lgOK at hk
  split at hk
  swap; · exact absurd hk (by simp)
  next hp =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨m0, r0⟩, d0⟩, hl⟩ := hk
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have a00 : 0 < a0 := by linarith only [r0, d0]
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
  generalize zTM (1 + a0) r 2 hp 12 56 60 24 = T at hT hl
  generalize Enclosure.lgamma (1 + a0) 52 = I at i1 i2 hl
  have hc := abs_pv_le_pbnd (lgD a0 α β ws T I) (w := 2 * r / m) (by positivity) m (-r) (s := a - a0)
    (by push_cast; linarith only [h1]) (by
      push_cast; rw [mul_div_cancel₀ _ m0'.ne']; linarith only [h2])
  have hl' : (pbnd (lgD a0 α β ws T I) (-r) (2 * r / m) m : ℝ) + r * |(T.e : ℝ)| + (I.hi - I.lo) / 2 ≤ 1 / 2 ^ e * (a0 - r) := by
    have := (Rat.cast_le (K := ℝ)).2 hl; push_cast at this ⊢; exact this
  have e1 : pv (lgD a0 α β ws T I) (a - a0) = pv T.p (a - a0) + (I.lo + I.hi) / 2 - a * pv (ws.map dq) (α * a + β) := by
    rw [lgD, pv_padd, pv_padd, pv_psmul, pv_pmul, pv_plin]
    push_cast
    rw [show (α : ℝ) * (a - a0) + (α * a0 + β) = α * a + β by ring]
    simp only [pv]; push_cast; ring
  rw [e1] at hc
  push_cast at hT i1 i2
  rw [show (1 : ℝ) + a0 + (a - a0) = a + 1 by ring, abs_of_pos (Real.Gamma_pos_of_pos (by linarith only [a0'] : 0 < a + 1)),
    abs_of_pos (Real.Gamma_pos_of_pos c0)] at hT
  rw [abs_of_pos (Real.Gamma_pos_of_pos c0)] at i1 i2
  have hT' : |Real.log (Real.Gamma (a + 1)) - Real.log (Real.Gamma (1 + a0)) - pv T.p (a - a0)| ≤ r * |(T.e : ℝ)| := by
    have k1 := mul_le_mul_of_nonneg_right (le_abs_self (T.e : ℝ)) (abs_nonneg (a - a0))
    have k2 := mul_le_mul_of_nonneg_left hh (abs_nonneg (T.e : ℝ))
    linarith only [hT, k1, k2]
  have m := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ e)
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨t1, t2⟩ := abs_le.1 hT'
  have e2 : pv (ws.map dq) (α * a + β) - Real.log (Real.Gamma (a + 1)) / a =
      -((Real.log (Real.Gamma (a + 1)) - a * pv (ws.map dq) (α * a + β)) / a) := by field_simp; ring
  rw [e2, abs_neg, abs_div, abs_of_pos a0', div_le_iff₀ a0', abs_le]
  constructor
  · linarith only [c1, t1, i1, hl', m]
  · linarith only [c2, t2, i2, hl', m]

end Mathri.Special.GammaIncInv
