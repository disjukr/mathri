/-
The check of the table of `rcbrtf` and `rcbrt` (`Mathri.Special.Rcbrt.Data`), decided by the kernel
there, and what it gives on real numbers: for `n = 128i + j`, `T[2n] = h` is in `[1/2, 1)` and
`T[2n + 1] = lam`, `|lam| ≤ 2^-53`, takes it to `∛(R[j]/2^i)`: `(h·(1 + lam))³·2^i` is within `2^-100`
of `R[j]`, the reciprocal of `Mathri.Cbrt.Data`.
-/
module

public import Mathri.Cbrt.Data

@[expose] public section

namespace Mathri.Special.Rcbrt

open Mathri.Cbrt Mathri.F64 FloatLib.Floats

/-- The obligations of `h` and `lam`, with `R[j] = r`. -/
def rcOK (i : ℕ) (r h lam : ℚ) : Bool :=
  decide (|lam| ≤ 1 / 2 ^ 53) && decide (|(h * (1 + lam)) ^ 3 * 2 ^ i - r| ≤ 1 / 2 ^ 100)

/-- **The check of the table.** -/
def rcTabOK (R T : List (BitVec 64)) : Bool :=
  T.length == 1024 &&
  (List.range 128).all fun j => (List.range 3).all fun i =>
    (T.getD (2 * (128 * i + j)) 0).toNat / 2 ^ 52 == 1022 &&
    match cbQ (R.getD j 0).toNat, cbQ (T.getD (2 * (128 * i + j)) 0).toNat,
        cbQ (T.getD (2 * (128 * i + j) + 1) 0).toNat with
    | some r, some h, some lam => rcOK i r h lam
    | _, _, _ => false

/-- The facts of `h` and `lam`. -/
structure RcL (r h lam : ℝ) (i : ℕ) : Prop where
  small : |lam| ≤ 1 / 2 ^ 53
  cube : |(h * (1 + lam)) ^ 3 * 2 ^ i - r| ≤ 1 / 2 ^ 100

private theorem qle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := (Rat.cast_le (K := ℝ)).2 h

/-- **What the check gives.** -/
theorem rcTabOK_spec {R T : List (BitVec 64)} (h : rcTabOK R T = true) :
    T.length = 1024 ∧ ∀ j < 128, ∀ i < 3,
      (T.getD (2 * (128 * i + j)) 0).toNat / 2 ^ 52 = 1022 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (T.getD (2 * (128 * i + j) + 1) 0).toNat : Binary64) ∧
      RcL (val (ExecFloat.Binary.ofNatBits (R.getD j 0).toNat : Binary64))
        (val (ExecFloat.Binary.ofNatBits (T.getD (2 * (128 * i + j)) 0).toNat : Binary64))
        (val (ExecFloat.Binary.ofNatBits (T.getD (2 * (128 * i + j) + 1) 0).toNat : Binary64)) i := by
  unfold rcTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj i hi => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 j hj i hi
  refine ⟨h1, ?_⟩
  cases ha : cbQ (R.getD j 0).toNat with
  | none => rw [ha] at h2; simp at h2
  | some r =>
    cases hb : cbQ (T.getD (2 * (128 * i + j)) 0).toNat with
    | none => rw [ha, hb] at h2; simp at h2
    | some g =>
      cases hc : cbQ (T.getD (2 * (128 * i + j) + 1) 0).toNat with
      | none => rw [ha, hb, hc] at h2; simp at h2
      | some lam =>
        rw [ha, hb, hc] at h2
        simp only [rcOK, Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨-, vr⟩ := cbQ_spec ha
        obtain ⟨-, vg⟩ := cbQ_spec hb
        obtain ⟨fl, vl⟩ := cbQ_spec hc
        refine ⟨fl, ?_, ?_⟩
        · rw [vl]; have := qle h2.1; push_cast at this; exact this
        · rw [vr, vg, vl]; have := qle h2.2; push_cast at this; exact this

end Mathri.Special.Rcbrt
