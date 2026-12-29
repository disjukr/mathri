/-
The Estrin scheme (`estF`) on binary64 words: within `estC` units of the polynomial of their values, `pv (ws.map dq)`.
-/
module

public import Mathri.Special.GammaInc.Estrin
public import Mathri.Erf.F32.Poly
public import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Real FloatLib.Floats
open Mathri.Erf (dq)

/-- The words are finite binary64 values of a moderate size. -/
def wsOK (m : ℕ) (ws : List ℕ) : Bool := ws.all fun w => decodes w (dq w) && decide (1 / 2 ^ 60 ≤ |dq w|) && decide (|dq w| ≤ 2 ^ m)

theorem al_words {m : ℕ} : ∀ {ws : List ℕ}, wsOK m ws = true →
    Al 0 m (ws.map fun w => ExecFloat.Binary.ofNatBits w) (ws.map fun w => (dq w : ℝ)) (ws.map fun w => |(dq w : ℝ)|)
  | [], _ => .nil
  | w :: ws, h => by
    simp only [wsOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨f, v⟩ := of_decodes h1
    refine .cons ⟨f, le_rfl, by rw [v]; simp⟩ ?_ ?_ (al_words h4)
    · have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this ⊢; exact this
    · have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this ⊢; exact this

theorem pr_words (w : ℝ) : ∀ ws : List ℕ, pr (ws.map fun w => (dq w : ℝ)) w = pv (ws.map dq) w
  | [] => rfl
  | c :: ws => by simp only [List.map_cons, pr, pv, pr_words w ws]

theorem pr_words_abs (W : ℚ) : ∀ ws : List ℕ, pr (ws.map fun w => |(dq w : ℝ)|) W = pabs (ws.map dq) W
  | [] => by simp [pr, pabs]
  | c :: ws => by simp only [List.map_cons, pr, pabs, pr_words_abs W ws]; push_cast; ring

/-- `sqs`: the squares, each with the error of the squarings before it. -/
theorem pw_sqs : ∀ (n : ℕ) {V : Binary64} {w W : ℝ} {k : ℕ}, Ab k V w W → 1 / 2 ^ 60 ≤ W ^ 2 ^ n → W ≤ 1 → 0 ≤ W → 2 ^ n * (k + 1) ≤ 2 ^ 20 →
    Pw (sqs V n) w W k
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, V, w, W, k, hV, h1, h2, h0, hk => by
    have W1 : 1 / 2 ^ 60 ≤ W := h1.trans (pow_le_of_le_one h0 h2 (by positivity))
    have hk' : 2 ^ n * (k + 1) * 2 ≤ 2 ^ 20 := by rw [pow_succ] at hk; linarith only [hk]
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have kk : k + 1 ≤ 2 ^ 19 := by
      have := Nat.mul_le_mul_right (k + 1) h2n; omega
    have k2 : 1 / 2 ^ 60 ≤ W ^ 2 := by
      refine h1.trans (pow_le_pow_of_le_one h0 h2 ?_)
      rw [pow_succ]; omega
    refine ⟨⟨hV, W1, h2⟩, ?_⟩
    refine pw_sqs n ?_ (by rwa [← pow_mul, ← pow_succ']) (pow_le_one₀ h0 h2) (by positivity) (by
      have : 2 ^ n * (2 * k + 1 + 1) = 2 ^ n * (k + 1) * 2 := by ring
      rw [this]; exact hk')
    have := hV.mul hV (by
      rw [← pow_two]
      exact ⟨le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) k2,
        (pow_le_one₀ h0 h2).trans (one_le_pow₀ (by norm_num))⟩) (by omega)
    rw [← pow_two, ← pow_two, ← two_mul] at this
    exact this

/-- **A polynomial of words by Estrin's scheme.** -/
theorem est_words {ws : List ℕ} {l m k : ℕ} {V : Binary64} {w : ℝ} {W : ℚ} (h : wsOK m ws = true) (hw : ws ≠ []) (hl : ws.length ≤ 2 ^ l)
    (hV : Ab k V w W) (h1 : 1 / 2 ^ 60 ≤ (W : ℝ) ^ 2 ^ l) (h2 : (W : ℝ) ≤ 1) (h0 : (0 : ℝ) ≤ W) (hk : 2 ^ l * (k + 1) ≤ 2 ^ 20)
    (hc : estC l 0 k ≤ 2 ^ 22) (hm : m + l ≤ 700) :
    Ab (estC l 0 k) (estF (sqs V l) (ws.map fun w => ExecFloat.Binary.ofNatBits w)) (pv (ws.map dq) w) (pabs (ws.map dq) W) := by
  have hs : ∀ (n : ℕ) (V : Binary64), (sqs V n).length = n := fun n => by
    induction n with
    | zero => intro; rfl
    | succ n ih => intro V; rw [sqs, List.length_cons, ih]
  have := est_near (sqs V l) w W 0 m k _ _ _ (by simpa using hw) (by simpa [hs] using hl) (by rw [hs]; exact hc) (by rw [hs]; exact hm)
    (al_words h) (pw_sqs l hV h1 h2 h0 hk)
  rwa [pr_words, pr_words_abs, hs] at this

end Mathri.Special.GammaInc
