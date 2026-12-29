/-
**The complete integral of the third kind as a pair and two powers of two** (`compS_ok6`, `compS_ok2`): the parameter (`arg_ok`), the first
state (`cInit_ok`), the steps (`cjSix_ok`, `cjTail_two`) and the end (`end_near`, `end_pole`, `end_far`).
-/
module

public import Mathri.Special.CompEllint3.F64.Pair
import Mathri.Special.CompEllint3.F64.EndQ
import Mathri.Special.CompEllint3.F64.Init
import Mathri.Special.CompEllint3.F64.Chain
import Mathri.Special.F64.DqDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k n : Binary64}

/-- For `k ≤ 27/32` the parameter is near 1. -/
private theorem arg_fast (k0 : 0 ≤ val k) (hk : val k ≤ 27 / 32) (far : Bool) (fi : far = true ↔ val k < |val n| ∧ 1 / 2 ^ 90 < |val n|) :
    (1 - val k ^ 2) * (32 / 59) ≤ argX far k n ∧ argX far k n ≤ 59 / 32 := by
  suffices h : |1 - argX far k n| ≤ val k ∨ |1 - argX far k n| ≤ 1 / 2 ^ 90 by
    rcases h with h | h
    · have a := abs_le.1 h
      have b := mul_nonneg (by linarith only [hk] : 0 ≤ 1 - val k) (by linarith only [hk] : 0 ≤ 27 / 32 - val k)
      exact ⟨by linarith only [a.2, b, hk], by linarith only [a.1, hk]⟩
    · have a := abs_le.1 h
      norm_num at a; exact ⟨by linarith only [a.2, sq_nonneg (val k)], by linarith only [a.1]⟩
  cases far
  · have nf : ¬ (val k < |val n| ∧ 1 / 2 ^ 90 < |val n|) := fun h => Bool.false_ne_true (fi.2 h)
    rw [show 1 - argX false k n = val n by simp [argX]]
    rcases le_or_gt |val n| (val k) with t | t
    · exact .inl t
    · exact .inr (not_lt.1 fun h => nf ⟨t, h⟩)
  · obtain ⟨h1, h2⟩ := fi.1 rfl
    have N0 : 0 < |val n| := lt_of_lt_of_le (by positivity) h2.le
    refine .inl ?_
    rw [show 1 - argX true k n = val k ^ 2 / val n by simp [argX], abs_div, abs_of_nonneg (sq_nonneg _), div_le_iff₀ N0, sq]
    exact mul_le_mul_of_nonneg_left h1.le k0

/-- The integral from the first state, with six steps or with those that `k` needs. -/
private theorem cJY_ok (b six : Bool) {v : CVars} (fk : Fin64 k) (k0 : 0 ≤ val k) {far : Bool} {X : ℝ} (X0 : 0 < X)
    (h : v.Ok (2 ^ 20) (cS0 far √(1 - val k ^ 2) √X).next) (r : (cS0 far √(1 - val k ^ 2) √X).next.Run 5793 (14143 / 10000) 1)
    (hf : val k ≤ 27 / 32 → (1 - val k ^ 2) * (32 / 59) ≤ X ∧ X ≤ 59 / 32) :
    Wp ((if six then 29 / 1000 else 487 / 1000) / 2 ^ 53 * 2 ^ 100) (9 / 8) 83 (cJY b six k v) (cS0 far √(1 - val k ^ 2) √X).next.J := by
  have s := cjSix_ok b h r
  cases six
  · have c := of_decodes (w := 0x3feb000000000000) (q := 27 / 32) (by decide +kernel)
    have e : d64 0x3feb000000000000 < k ↔ 27 / 32 < val k := by rw [lt_iff c.1 fk, c.2]; norm_num
    unfold cJY
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    by_cases hk : d64 0x3feb000000000000 < k
    · rw [ite_eq_left (decide_eq_true hk)]
      exact s.mono (by norm_num) le_rfl le_rfl
    · rw [ite_eq_right (by rw [decide_eq_false hk]; exact Bool.false_ne_true)]
      have hk' := not_lt.1 fun g => hk (e.2 g)
      obtain ⟨f1, f2⟩ := hf hk'
      have M := sq_nonneg (val k)
      have B : 295 / 1024 ≤ 1 - val k ^ 2 := by have := pow_le_pow_left₀ k0 hk' 2; norm_num at this ⊢; linarith only [this]
      have B0 : 0 ≤ 1 - val k ^ 2 := by linarith only [B]
      obtain ⟨g1, g2⟩ := cel_fast (far := far) (b := √(1 - val k ^ 2)) (P := √X) (by rw [Real.sq_sqrt B0]; exact B) (Real.sqrt_pos.2 (by linarith only [B]))
        (Real.sqrt_le_one.2 (by linarith only [M])) (by rw [Real.sq_sqrt B0, Real.sq_sqrt X0.le]; exact f1) (by rw [Real.sq_sqrt X0.le]; exact f2) (Real.sqrt_pos.2 X0)
      exact cjTail_two b h r g1 g2
  · unfold cJY
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact s

private theorem compS_eq (b six : Bool) (k n : Binary64) : compS b six k n =
    cEnd b (isFar k n) (decide (d64 0x3ff0000000000000 < n)) k (cSc n).r (cSc n).j (cSc n).h (pSqD b (kcut k))
      (pDiv b (cSel (isFar k n) (cNm b (kcut k) (cSc n).sr (cSc n).h).2 (t2s (cSc n).r4 (-(n * (cSc n).r4))))
        (if isFar k n then (cSc n).h else d64 0x3ff0000000000000, d64 0))
      (cSel (isFar k n) (cNm b (kcut k) (cSc n).sr (cSc n).h).2 (t2s (cSc n).r4 (-(n * (cSc n).r4)))) (t2s (cSc n).r4 (-(n * (cSc n).r4)))
      (cJY b six k (cInit b (isFar k n) k (pDiv b (cSel (isFar k n) (cNm b (kcut k) (cSc n).sr (cSc n).h).2 (t2s (cSc n).r4 (-(n * (cSc n).r4))))
        (if isFar k n then (cSc n).h else d64 0x3ff0000000000000, d64 0)))) := rfl

private theorem compS_near (b six : Bool) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1) (fn : Fin64 n) (nz : val n ≠ 1) (hp : 1 < val n → 1 / 2 ^ 537 ≤ val k) :
    Near ((if six then 29 / 1000 else 487 / 1000) / 2 ^ 53 + 1 / 2 ^ 78) (compS b six k n) (incP (val n) (val k ^ 2) (Real.pi / 2)) := by
  obtain ⟨σ, j, S⟩ := cSc_ok fn
  have fi := far_iff fk S
  obtain ⟨wN, wp, X0, X1, X2, H0, H8⟩ := arg_ok b fk k0 k1 fn S (isFar k n) rfl
  obtain ⟨-, β0, β1⟩ := kc_ok b fk k0 k1
  have O : 1 / 2 ^ 53 ≤ 1 - val k ^ 2 := by
    have a := lt_one_le fk (by rwa [abs_of_nonneg k0])
    rw [abs_of_nonneg k0] at a
    have := mul_le_mul_of_nonneg_left a k0
    rw [sq]; norm_num at a this ⊢; linarith only [a, this]
  have P0 : 1 / 2 ^ 27 ≤ √(argX (isFar k n) k n) := Real.le_sqrt_of_sq_le (by norm_num at O ⊢; linarith only [O, X1])
  have fast := fun h => arg_fast k0 h (isFar k n) fi
  obtain ⟨hI, hR⟩ := cInit_ok b (isFar k n) fk k0 k1 wp le_rfl (by positivity) X0 X1 X2
  have wY := cJY_ok b six fk k0 X0 hI hR fast
  have k00 := cS0_ok (far := isFar k n) (R := 2 ^ 27) (lt_of_lt_of_le (by positivity) β0) β1 (by norm_num at β0 ⊢; linarith only [β0]) (Real.sqrt_pos.2 X0)
  rw [CS.next_J k00, cS0_J _ (Real.sqrt_pos.2 X0), Real.sq_sqrt X0.le] at wY
  have e0 : (0 : ℝ) ≤ (if six then 29 / 1000 else 487 / 1000) / 2 ^ 53 := by split <;> positivity
  have e1 : (if six then 29 / 1000 else 487 / 1000 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 54 := by split <;> norm_num
  have pole := lt_iff dq_one_ok.1 fn
  rw [dq_one_ok.2] at pole
  have hm := kcut_sq b fk k1
  rw [compS_eq]
  generalize (if six then 29 / 1000 else 487 / 1000 : ℝ) / 2 ^ 53 = e at *
  generalize pDiv b (cSel (isFar k n) (cNm b (kcut k) (cSc n).sr (cSc n).h).2 (t2s (cSc n).r4 (-(n * (cSc n).r4))))
    (if isFar k n then (cSc n).h else d64 0x3ff0000000000000, d64 0) = p at *
  generalize cJY b six k (cInit b (isFar k n) k p) = Y at *
  generalize pSqD b (kcut k) = m at *
  generalize cSel (isFar k n) (cNm b (kcut k) (cSc n).sr (cSc n).h).2 (t2s (cSc n).r4 (-(n * (cSc n).r4))) = N at *
  generalize isFar k n = far at *
  rcases lt_or_gt_of_ne nz with n1 | n1
  · rw [show decide (d64 0x3ff0000000000000 < n) = false from decide_eq_false fun h => absurd (pole.1 h) (not_lt.2 n1.le)]
    cases far
    · simp only [argX, Bool.false_eq_true, ite_false, one_mul] at wN wY X0 X2 P0
      exact end_near k0 k1 n1 m _ _ _ β0 P0 (Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [X2]⟩) e1 wN wY
    · obtain ⟨h1, h2⟩ := fi.1 rfl
      simp only [argX, ite_true] at wN wY X0 X1 X2 P0 wp
      obtain ⟨wU, U0, U1⟩ := one_ok fn S n1
      refine end_far k0 k1 n1 S h1 h2 _ β0 P0 X0 X1 X2 e0 e1 ?_ wU U0 U1 wp wN wY
      obtain ⟨f1, f2, C⟩ := hm
      rcases C with ⟨hk, hs, -, E, -, -, E2, E3⟩ | ⟨hk, z1, z2⟩
      · have m1 : 1 / 2 ^ 180 ≤ val k ^ 2 := by
          have := mul_le_mul hk.le hk.le (by positivity) k0; rw [sq]; norm_num at this ⊢; exact this
        have e53 : (2 : ℝ) ^ (E - 53) = 1 / 2 ^ 53 * 2 ^ E := by rw [zpow_sub₀ (by norm_num)]; norm_num; ring
        have a := abs_of_nonneg (sq_nonneg (val k))
        have c := sq_nonneg (val k)
        refine .inl ⟨⟨f1, f2, .inr (by rw [a]; exact le_trans (by norm_num) m1), by rw [a]; exact le_trans (by linarith only [O, (by positivity : (0 : ℝ) < 1 / 2 ^ 53)] : _ ≤ (1 : ℝ)) (by norm_num), ?_, by rw [hs]; simp⟩, m1⟩
        rw [a]; rw [e53] at E3; norm_num at *; linarith only [E3, E2, c]
      · exact .inr ⟨hk, f1, f2, z1, z2⟩
  · have ff : far = true := fi.2 (by
      have : 1 < |val n| := n1.trans_le (le_abs_self _)
      exact ⟨k1.trans this, lt_of_lt_of_le (by norm_num) this.le⟩)
    subst ff
    rw [show decide (d64 0x3ff0000000000000 < n) = true from decide_eq_true (pole.2 n1)]
    simp only [argX, ite_true] at wN wY P0
    exact end_pole fk (hp n1) k1 n1 S m _ _ β0 P0 e1 wN wY

private theorem near_ok {ε ε' : ℝ} {s : Scaled} {P : ℝ} (h : Near ε s P) (e : ε ≤ ε') : Near ε' s P := by
  obtain ⟨V, i, j, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
  exact ⟨V, i, j, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14.trans (mul_le_mul_of_nonneg_right e (le_trans (by positivity) a11)), a15⟩

/-- **`Π(n, k²)` as a pair and two powers of two, by six steps.** -/
theorem compS_ok6 (b : Bool) : PairOk (1 / 2 ^ 58) (compS b true) := fun _ _ fk k0 k1 fn nz hp =>
  near_ok (compS_near b true fk k0 k1 fn nz hp) (by norm_num)

/-- **`Π(n, k²)` as a pair and two powers of two, by two steps for `k ≤ 27/32`.** -/
theorem compS_ok2 (b : Bool) : PairOk (99 / 200 / 2 ^ 53) (compS b false) := fun _ _ fk k0 k1 fn nz hp =>
  near_ok (compS_near b false fk k0 k1 fn nz hp) (by norm_num)

end Mathri.Special.CompEllint3.F64
