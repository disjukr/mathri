/-
The integers, in units of `2^-K`, of a list of binary64 words of a table (`wordsOK`).
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.F64 FloatLib.Floats

/-- The binary64 of the word `w` in units of `2^-K`, rounded down in magnitude. -/
def wz (K w : ℕ) : ℤ :=
  let e := w / 2 ^ 52 % 2048
  let a : ℕ := if 1075 ≤ e + K then (2 ^ 52 + w % 2 ^ 52) * 2 ^ (e + K - 1075) else 0
  if w < 2 ^ 63 then (a : ℤ) else -(a : ℤ)

/-- `P` are the values of the words, in units of `2^-K`. -/
def wordsOK (K : ℕ) : List ℕ → List ℤ → Bool
  | [], [] => true
  | w :: ws, p :: ps => decodes w (mkRat p (2 ^ K)) && wordsOK K ws ps
  | _, _ => false

theorem wordsOK_get {K : ℕ} : ∀ {ws : List ℕ} {P : List ℤ}, wordsOK K ws P = true →
    P.length = ws.length ∧ ∀ i < ws.length, Fin64 (ExecFloat.Binary.ofNatBits (ws.getD i 0) : Binary64) ∧
      2 ^ K * val (ExecFloat.Binary.ofNatBits (ws.getD i 0) : Binary64) = (P.getD i 0 : ℤ)
  | [], [], _ => ⟨rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | [], _ :: _, h => by simp [wordsOK] at h
  | _ :: _, [], h => by simp [wordsOK] at h
  | w :: ws, p :: ps, h => by
    simp only [wordsOK, Bool.and_eq_true] at h
    obtain ⟨f, v⟩ := of_decodes h.1
    obtain ⟨i1, i2⟩ := wordsOK_get h.2
    refine ⟨by simp [i1], fun i hi => ?_⟩
    rcases i with - | i
    · refine ⟨f, ?_⟩
      simp only [List.getD_cons_zero]
      rw [v, Rat.mkRat_eq_div]; push_cast; field_simp
    · simp only [List.getD_cons_succ]
      exact i2 i (by simpa using hi)

end Mathri.Special.RiemannZeta
