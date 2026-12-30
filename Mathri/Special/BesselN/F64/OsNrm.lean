/-
The sizes of `P - 1`, `Q` and their derivatives in the oscillating region, from the sums of the coefficients.
-/
module

public import Mathri.Special.BesselN.F64.Cert.Osc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

private def s1 : List ℤ → ℕ
  | [] => 0
  | c :: p => c.natAbs + s1 p
private def s2 : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => s1 r + s2 M

private theorem step {x c e S : ℝ} (hx : |x| ≤ 1) (h : |e| ≤ S) : |c + x * e| ≤ |c| + S := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]; exact (mul_le_mul hx h (abs_nonneg _) zero_le_one).trans (one_mul S).le

private theorem ev1_le {x : ℝ} (hx : |x| ≤ 1) : ∀ p : List ℤ, |ev1 x p| ≤ s1 p
  | [] => by simp [ev1, s1]
  | c :: p => by
    have := step (c := c) hx (ev1_le hx p)
    rw [ev1, s1]; push_cast [Nat.cast_natAbs]; exact this

private theorem ev2_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ∀ M : List (List ℤ), |ev2 a b M| ≤ s2 M
  | [] => by simp [ev2, s2]
  | r :: M => by
    have := step (c := ev1 b r) ha (ev2_le ha hb M)
    rw [ev2, s2]; push_cast; exact this.trans (add_le_add (ev1_le hb r) le_rfl)

/-- The matrix without its first entry. -/
private def tl : List (List ℤ) → List (List ℤ)
  | (_ :: r) :: M => (0 :: r) :: M
  | M => M

private theorem ev2_tl (a b : ℝ) (c : ℤ) (r : List ℤ) (M : List (List ℤ)) : ev2 a b ((c :: r) :: M) = c + ev2 a b (tl ((c :: r) :: M)) := by
  simp only [tl, ev2, ev1]; push_cast; ring

private theorem hd : ∀ {M : List (List ℤ)} {c : ℤ}, (M.headD []).head? = some c → ∃ r N, M = (c :: r) :: N
  | [], _, h => by simp at h
  | [] :: _, _, h => by simp at h
  | (a :: r) :: N, _, h => by simp at h; exact ⟨r, N, by rw [h]⟩

private theorem c0 : ((matF (fun e => (e : ℤ) ^ 0) 0 OscData.oP).headD []).head? = some (2 ^ 100) := by decide +kernel
private theorem cP : s2 (tl (matF (fun e => (e : ℤ) ^ 0) 0 OscData.oP)) * 10 ^ 5 ≤ 90 * 2 ^ 100 := by decide +kernel
private theorem cQ : s2 (matF (fun e => (e : ℤ) ^ 0) 0 OscData.oQ) * 10 ^ 5 ≤ 1125 * 2 ^ 100 := by decide +kernel
private theorem cP' : s2 (matF (fun e => (e : ℤ) ^ 1) 0 OscData.oP) * 10 ^ 5 ≤ 465 * 2 ^ 100 := by decide +kernel
private theorem cQ' : s2 (matF (fun e => (e : ℤ) ^ 1) 0 OscData.oQ) * 10 ^ 5 ≤ 2355 * 2 ^ 100 := by decide +kernel

private theorem fin5 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) {M : List (List ℤ)} {k : ℕ} (h : s2 M * 10 ^ 5 ≤ k * 2 ^ 100) : |ev2 a b M / 2 ^ 100| ≤ (k : ℝ) / 10 ^ 5 := by
  have t : ((s2 M * 10 ^ 5 : ℕ) : ℝ) ≤ ((k * 2 ^ 100 : ℕ) : ℝ) := Nat.cast_le.2 h
  push_cast at t
  have p : (0 : ℝ) < 2 ^ 100 := by positivity
  rw [abs_div, abs_of_pos p, div_le_iff₀ p]
  refine (ev2_le ha hb M).trans ?_
  linarith only [t]

/-- **The sizes.** -/
theorem os_nrm {u g : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 437 / 10000) (g0 : 0 ≤ g) (g1 : g ≤ 241 / 10000) :
    |pe 0 Cert.Osc.pO u g - 1| ≤ 90 / 10 ^ 5 ∧ |pe 0 Cert.Osc.qO u g| ≤ 1125 / 10 ^ 5 ∧ |pe 1 Cert.Osc.pO u g| ≤ 465 / 10 ^ 5 ∧ |pe 1 Cert.Osc.qO u g| ≤ 2355 / 10 ^ 5 := by
  have ha : |((10000 / 463 : ℚ) : ℝ) * u| ≤ 1 := by push_cast; rw [abs_le]; constructor <;> linarith only [u0, u1]
  have hb : |((10000 / 254 : ℚ) : ℝ) * g| ≤ 1 := by push_cast; rw [abs_le]; constructor <;> linarith only [g0, g1]
  rw [Cert.Osc.pO, Cert.Osc.qO, polS_pe, polS_pe, polS_pe, polS_pe]
  refine ⟨?_, fin5 ha hb cQ, fin5 ha hb cP', fin5 ha hb cQ'⟩
  obtain ⟨r, N, e⟩ := hd c0
  have k := fin5 ha hb cP
  rw [e] at k ⊢
  rw [ev2_tl]
  refine le_trans (le_of_eq ?_) k
  congr 1; push_cast; field_simp; ring

end Mathri.Special.BesselN.F64
