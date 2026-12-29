/-
Bounds of `P` and `Q` of `Mathri.Special.BesselN.osc_trial` and of their derivatives for `U ≤ 1/8` and `G ≤ 0.101` (`pq_bd`).
-/
module

public import Mathri.Special.BesselN.OscCert
public import Mathri.Special.BesselN.F32.OscPQ

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Special.BesselN

set_option exponentiation.threshold 2000

/-- `σ·M + c ≥ 0` for the rows of `M` of at most 15 entries. -/
def bdOK (c σ : ℤ) (M : List (List ℤ)) : Bool := nnOK 15 1 [1] ((ad2 σ [[c]] M).map (pad 15))

theorem bdOK_spec {c σ : ℤ} {M : List (List ℤ)} (h : bdOK c σ M = true) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    0 ≤ c + σ * ev2 a b M := by
  have := nnOK_spec h a0 a1 b0 b1
  rw [pad2_ev, ad2_ev] at this
  simpa [ev2, ev1] using this

private theorem bP : bdOK (-(99 * 2 ^ 50 / 100)) 1 PZ = true ∧ bdOK (1001 * 2 ^ 50 / 1000) (-1) PZ = true := by decide +kernel
private theorem bQ : bdOK (2 ^ 46) 1 QZ = true ∧ bdOK (2 ^ 46) (-1) QZ = true := by decide +kernel
private theorem bP1 : bdOK (2 ^ 45) 1 (matF (fun e => (e : ℤ) ^ 1) 0 PZ) = true ∧ bdOK (2 ^ 45) (-1) (matF (fun e => (e : ℤ) ^ 1) 0 PZ) = true := by
  decide +kernel
private theorem bQ1 : bdOK (2 ^ 46) 1 (matF (fun e => (e : ℤ) ^ 1) 0 QZ) = true ∧ bdOK (2 ^ 46) (-1) (matF (fun e => (e : ℤ) ^ 1) 0 QZ) = true := by
  decide +kernel

/-- `P`, `Q` and their derivatives. -/
theorem pq_bd {U G : ℝ} (U0 : 0 ≤ U) (U1 : U ≤ 1 / 8) (G0 : 0 ≤ G) (G1 : G ≤ 101 / 1000) :
    (989 / 1000 ≤ pe 0 (polM 8 (1000 / 101) 0 PZ) U G ∧ pe 0 (polM 8 (1000 / 101) 0 PZ) U G ≤ 1002 / 1000) ∧
      |pe 0 (polM 8 (1000 / 101) 0 QZ) U G| ≤ 1 / 16 ∧ |pe 1 (polM 8 (1000 / 101) 0 PZ) U G| ≤ 1 / 32 ∧
        |pe 1 (polM 8 (1000 / 101) 0 QZ) U G| ≤ 1 / 16 := by
  have a0 : 0 ≤ 8 * U := by positivity
  have a1 : 8 * U ≤ 1 := by linarith only [U1]
  have b0 : 0 ≤ 1000 / 101 * G := by positivity
  have b1 : 1000 / 101 * G ≤ 1 := by linarith only [G1]
  have h1 := bdOK_spec bP.1 a0 a1 b0 b1
  have h2 := bdOK_spec bP.2 a0 a1 b0 b1
  have h3 := bdOK_spec bQ.1 a0 a1 b0 b1
  have h4 := bdOK_spec bQ.2 a0 a1 b0 b1
  have h5 := bdOK_spec bP1.1 a0 a1 b0 b1
  have h6 := bdOK_spec bP1.2 a0 a1 b0 b1
  have h7 := bdOK_spec bQ1.1 a0 a1 b0 b1
  have h8 := bdOK_spec bQ1.2 a0 a1 b0 b1
  have p1 : ∀ M, pe 1 (polM 8 (1000 / 101) 0 M) U G = ev2 (8 * U) (1000 / 101 * G) (matF (fun e => (e : ℤ) ^ 1) 0 M) / 2 ^ 50 := fun M => by
    have := polM_pe 8 (1000 / 101) 1 U G M 0
    rw [pow_zero, one_mul] at this
    push_cast at this
    rw [eq_div_iff (by positivity), mul_comm]; simpa using this
  rw [pe0, pe0, p1, p1, abs_le, abs_le, abs_le]
  generalize ev2 _ _ PZ = p at *
  generalize ev2 _ _ QZ = q at *
  generalize ev2 _ _ (matF _ 0 PZ) = p' at *
  generalize ev2 _ _ (matF _ 0 QZ) = q' at *
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

end Mathri.Special.BesselN.F32
