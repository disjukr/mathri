/-
`1/Γ(1+z)` for `0 ≤ z < 9` by the polynomials `wR`, within `2^-34` relatively (`Mathri.Special.BetaincReg.F32.Cert.Rg`). On a cell of
`f = z - i` one Taylor model of `1/Γ(1+f) = exp(-log Γ(1+f))` serves every `i`: `Γ(1+i+f) = Γ(1+f)·Π_{k ≤ i} (f+k)`.
-/
module

public import Mathri.Special.BetaincReg.F32.RgData
public import Mathri.Special.GammaInc.F32.LCell
public import Mathri.Real.TaylorModel
import Mathri.Special.GammaInc.F32.LCert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F32

open Mathri.Real
open Mathri.Erf (dq)
open Mathri.Special.GammaInc.F32 (aL)

/-- `c_j·2^j`. -/
def scl : ℚ → List ℚ → List ℚ
  | _, [] => []
  | s, c :: cs => s * c :: scl (2 * s) cs

/-- `Π_{k ≤ i} (f0 + k + u)`. -/
def rise (f0 : ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k + 1 => pmul [f0 + (k + 1 : ℕ), 1] (rise f0 k)

/-- The model of `1/Γ(1+f)` around `f0`. -/
def rgT (f0 r : ℚ) : TMod := tmExp r 14 60 12 ⟨psmul (-1) (pshift aL f0), 0⟩

/-- Row `i` with its product, by powers of `f - f0`. -/
def rgP (f0 : ℚ) (i : ℕ) : List ℚ := pmul (pshift (scl 1 ((wR.getD i []).map dq)) (f0 - 1 / 2)) (rise f0 i)

def rgCell (f0 r : ℚ) : Bool :=
  let T := rgT f0 r
  decide (pabs (psmul (-1) (pshift aL f0)) r + 0 ≤ 1) &&
    (List.range 9).all fun i => decide (pabs (padd (rgP f0 i) (psmul (-1) T.p)) r + T.e ≤ 1 / 2 ^ 36)

theorem pv_scl : ∀ (cs : List ℚ) (s : ℚ) (x : ℝ), pv (scl s cs) x = s * pv cs (2 * x)
  | [], s, x => by simp [scl]
  | c :: cs, s, x => by simp only [scl, pv_cons, pv_scl cs]; push_cast; ring

/-- `Π_{k ≤ i} (f + k)`. -/
noncomputable def rp (f : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (f + (k + 1 : ℕ)) * rp f k

theorem pv_rise (f0 : ℚ) (u : ℝ) : ∀ i, pv (rise f0 i) u = rp (f0 + u) i
  | 0 => by simp [rise, rp]
  | k + 1 => by simp only [rise, rp, pv_pmul, pv_rise f0 u k, pv_cons, pv_nil]; push_cast; ring

theorem gam_rp {f : ℝ} (hf : 0 ≤ f) : ∀ i : ℕ, Real.Gamma (1 + i + f) = Real.Gamma (1 + f) * rp f i
  | 0 => by simp [rp]
  | k + 1 => by
    have p : 0 < 1 + (k : ℝ) + f := by positivity
    rw [show (1 : ℝ) + ((k + 1 : ℕ) : ℝ) + f = (1 + k + f) + 1 by push_cast; ring, Real.Gamma_add_one p.ne', gam_rp hf k, rp]
    push_cast; ring

private theorem aux1 {A : List ℚ} {r : ℚ} (h : pabs A r + 0 ≤ 1) {u : ℝ} (hu : |u| ≤ r) :
    |Real.exp (pv A u) - pv (tmExp r 14 60 12 ⟨A, 0⟩).p u| ≤ (tmExp r 14 60 12 ⟨A, 0⟩).e :=
  tm_exp (f := pv A) (A := ⟨A, 0⟩) (r := r) (fun x _ => by simp) 14 60 12 (by norm_num) h u hu

private theorem aux2 {Q T : List ℚ} {e r : ℚ} (h : pabs (padd Q (psmul (-1) T)) r + e ≤ 1 / 2 ^ 36) {u X : ℝ} (hu : |u| ≤ r)
    (hX : |X - pv T u| ≤ e) : |pv Q u - X| ≤ 1 / 2 ^ 36 := by
  have k := abs_pv_le hu (padd Q (psmul (-1) T))
  have h := (Rat.cast_le (K := ℝ)).2 h
  rw [pv_padd, pv_psmul] at k
  push_cast at k h
  have t := abs_sub_le (pv Q u) (pv T u) X
  rw [abs_sub_comm (pv T u) X] at t
  rw [show pv Q u + -1 * pv T u = pv Q u - pv T u by ring] at k
  linarith only [t, k, h, hX]

private theorem lg_near {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : |Real.log (Real.Gamma (1 + f)) - pv aL f| ≤ 1 / 2 ^ 36 := by
  rw [aL, pv_cons]
  push_cast
  rcases h0.eq_or_lt with z | z
  · rw [← z]; simp
  · rw [zero_add]
    exact (Mathri.Special.GammaInc.F32.lpoly_near z h1).trans (by linarith only [h1])

theorem gam_le {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : Real.Gamma (1 + f) ≤ 1 := by
  have := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by simp) (show (2 : ℝ) ∈ Set.Ioi 0 by simp)
    (by linarith only [h1] : 0 ≤ 1 - f) h0 (by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one] at this
  rwa [show 1 - f + f * 2 = 1 + f by ring, show 1 - f + f = 1 by ring] at this

private theorem fin {G L P Q : ℝ} (G0 : 0 < G) (G1 : G ≤ 1) (l : |Real.log G - L| ≤ 1 / 2 ^ 36) (s : |P * Q - Real.exp (-L)| ≤ 1 / 2 ^ 36) :
    |P * (G * Q) - 1| ≤ 1 / 2 ^ 34 := by
  have ex : G * Real.exp (-L) = Real.exp (Real.log G - L) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log G0]
  have q := Real.abs_exp_sub_one_le (x := Real.log G - L) (l.trans (by norm_num))
  rw [← ex] at q
  have m := mul_le_mul G1 s (abs_nonneg _) one_pos.le
  have m' : |G * (P * Q - Real.exp (-L))| ≤ 1 * (1 / 2 ^ 36) := by rw [abs_mul, abs_of_pos G0]; exact m
  have t := abs_add_le (G * (P * Q - Real.exp (-L))) (G * Real.exp (-L) - 1)
  rw [show G * (P * Q - Real.exp (-L)) + (G * Real.exp (-L) - 1) = P * (G * Q) - 1 by ring] at t
  norm_num at t q l m' ⊢
  linarith only [t, q, l, m']

attribute [local irreducible] aL wR tmExp pabs padd pshift pmul psmul

/-- **A cell.** -/
theorem rg_cell {f0 r : ℚ} (h : rgCell f0 r = true) {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) (hf : |f - f0| ≤ r) {i : ℕ} (hi : i < 9) :
    |pv ((wR.getD i []).map dq) (2 * f - 1) * Real.Gamma (1 + i + f) - 1| ≤ 1 / 2 ^ 34 := by
  unfold rgCell at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨a1, a2⟩ := h
  have k1 := aux1 (of_decide_eq_true a1) hf
  have s := aux2 (of_decide_eq_true (a2 i (List.mem_range.2 hi))) hf k1
  have e1 : pv (rgP f0 i) (f - f0) = pv ((wR.getD i []).map dq) (2 * f - 1) * rp f i := by
    rw [rgP, pv_pmul, pv_rise, pv_pshift, pv_scl]
    push_cast
    rw [show 2 * ((f0 : ℝ) - 1 / 2 + (f - f0)) = 2 * f - 1 by ring, show (f0 : ℝ) + (f - f0) = f by ring, one_mul]
  have e2 : pv (psmul (-1) (pshift aL f0)) (f - f0) = -(pv aL f) := by
    rw [pv_psmul, pv_pshift]; push_cast; rw [show (f0 : ℝ) + (f - f0) = f by ring]; ring
  rw [e1, e2] at s
  rw [gam_rp h0]
  exact fin (Real.Gamma_pos_of_pos (by linarith only [h0])) (gam_le h0 h1) (lg_near h0 h1) s

end Mathri.Special.BetaincReg.F32
