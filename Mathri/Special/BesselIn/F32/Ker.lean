/-
The kernel of the binary32 `i0e`, `i1e` and `i2` (`ker`) is within `2^-26.9` relatively of `e^(-a)·I_n(a)`, for `n = 1`
over `a` (`lapN`), at every `a ≥ 0` of binary32 (`ker_spec`), in every rounding mode (`kerM`, `ker_specM`).
-/
module

public import Mathri.Special.BesselIn.F32.Fn
public import Mathri.Special.BesselI.F32.Rel
import Mathri.Special.BesselIn.F32.Cert
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.BesselIn.F32

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.BesselI Mathri.Special.BesselI.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `e^(-a)·I_n(a)`, for `n = 1` over `a`. -/
noncomputable def lapN (n : ℕ) (a : ℝ) : ℝ := if n = 2 then a ^ 2 * lapI 2 0 a else lapI n 0 a

private theorem rows_ok {n : ℕ} (hn : n ≤ 2) : RowsOK (tb n) 8184 1 40 (lapI n 0) := by
  have h : ∀ k, (fun x => 2 ^ 0 * lapI k 0 x) = lapI k 0 := fun k => funext fun x => by rw [pow_zero, one_mul]
  interval_cases n
  · rw [← h]; exact Cert.rows0
  · rw [← h]; exact Cert.rows1
  · rw [← h]; exact Cert.rows2

private theorem far_ok {n : ℕ} (hn : n ≤ 2) : ∃ E, farOK (fw n) (mI n) kI (gI 16 n) E = true := by
  interval_cases n
  · exact ⟨_, Cert.far0⟩
  · exact ⟨_, Cert.far1⟩
  · exact ⟨_, Cert.far2⟩

/-- **The kernel** in any mode. -/
theorem ker_specM (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 2) {a : Binary64} (fa : Fin64 a) (hg : F32.OnGrid (val a))
    (h0 : 0 ≤ val a) (h1 : val a ≤ 2 ^ 128) (h2 : n = 2 → 1 / 2 ^ 149 ≤ val a) {ax : BitVec 32}
    (hx1 : ax.toNat < (0x41f80000#32).toNat → val a < 31) (hx2 : ¬ ax.toNat < (0x41f80000#32).toNat → 31 ≤ val a) :
    Rl (kerM m fma n a ax) (lapN n (val a)) (1 / 2 ^ 27 + 1 / 2 ^ 35) ∧ 1 / 2 ^ 400 ≤ lapN n (val a) ∧ lapN n (val a) ≤ 2 ^ 32 := by
  obtain ⟨fo, vo⟩ := one_spec
  unfold kerM lapN
  by_cases c : ax.toNat < (0x41f80000#32).toNat
  · rw [ite_eq_left c]
    by_cases n2 : n = 2
    · -- a row, `n = 2`
      subst n2
      simp only [ite_true]
      have a0 : 0 < val a := lt_of_lt_of_le (by positivity) (h2 rfl)
      obtain ⟨hy, y0, y1⟩ := rowIM m (rows_ok hn) fo vo fa hg h0 (hx1 c) fma
      have q0 : 1 / 2 ^ 298 ≤ val a * val a := by
        have := mul_le_mul (h2 rfl) (h2 rfl) (by positivity) a0.le; norm_num at this ⊢; exact this
      have q1 : val a * val a ≤ 961 := by
        have := mul_le_mul (hx1 c).le (hx1 c).le a0.le (by norm_num); norm_num at this; exact this
      have hs := (Rl.exact fa).mulM m (Rl.exact fa) le_rfl le_rfl (by norm_num) (by norm_num) a0 a0
        (le_trans (by norm_num) q0) (q1.trans (by norm_num))
      have lo : 1 / 2 ^ 329 ≤ val a * val a * lapI 2 0 (val a) := by
        have := mul_le_mul q0 y0 (by positivity) (by positivity); norm_num at this ⊢; exact this
      have hi : val a * val a * lapI 2 0 (val a) ≤ 2 ^ 32 := by
        have := mul_le_mul q1 y1 (by linarith only [y0, (by positivity : (0 : ℝ) < 1 / 2 ^ 31)]) (by norm_num)
        norm_num at this ⊢; linarith only [this]
      rw [sq]
      refine ⟨?_, le_trans (by norm_num) lo, hi⟩
      exact (hs.mulM m hy (by norm_num) (by positivity) (by norm_num) (by norm_num) (by positivity)
        (by linarith only [y0, (by positivity : (0 : ℝ) < 1 / 2 ^ 31)]) (le_trans (by norm_num) lo) (hi.trans (by norm_num))).mono
        (by linarith only [lo, (by positivity : (0 : ℝ) < 1 / 2 ^ 329)]) (by norm_num)
    · -- a row
      simp only [n2, ite_false]
      obtain ⟨hy, y0, y1⟩ := rowIM m (rows_ok hn) fo vo fa hg h0 (hx1 c) fma
      exact ⟨hy.mono (by linarith only [y0, (by positivity : (0 : ℝ) < 1 / 2 ^ 31)]) (by norm_num),
        le_trans (by norm_num) y0, y1.trans (by norm_num)⟩
  · rw [ite_eq_right c]
    have ha := hx2 c
    have a0 : 0 < val a := by linarith only [ha]
    have r0 : √(val a) ≠ 0 := (Real.sqrt_pos.2 a0).ne'
    obtain ⟨E, hE⟩ := far_ok hn
    obtain ⟨t1, t2⟩ := inv_okM m fa ha h1
    have ti : 1 / val a ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) ha
    obtain ⟨p1, p2, p3⟩ := farOK_specM m hE fma kI_ok (by unfold mI; split_ifs <;> norm_num) (by positivity) ti t1 t2 (serI ha hn)
    obtain ⟨d1, d2, d3⟩ := far_divM m fa ha h1 p1 p2 p3
    rw [mul_div_cancel_left₀ _ r0] at d1 d2 d3
    have pos : 0 < val a ^ n * lapI n 0 (val a) := lt_of_lt_of_le (by positivity) d2
    by_cases n1 : n = 1
    · subst n1
      have e : 1 / val a * (val a ^ 1 * lapI 1 0 (val a)) = lapI 1 0 (val a) := by rw [pow_one]; field_simp
      have lo : 1 / 2 ^ 128 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
      have l1 : 1 / 2 ^ 259 ≤ lapI 1 0 (val a) := by
        rw [← e]
        have := mul_le_mul lo d2 (by positivity) (by positivity); norm_num at this ⊢; exact this
      have l2 : lapI 1 0 (val a) ≤ 1 := by
        rw [← e]
        have := mul_le_mul ti d3 pos.le (by norm_num); linarith only [this]
      have q := t1.mulM m d1 (by positivity) (by positivity) (by norm_num) (by norm_num) (by positivity) pos
        (by rw [e]; exact le_trans (by norm_num) l1) (by rw [e]; exact l2.trans (by norm_num))
      rw [e] at q
      simp only [ite_true, OfNat.one_ne_ofNat, ite_false]
      exact ⟨q.mono (le_trans (by positivity) l1) (by norm_num), le_trans (by norm_num) l1, l2.trans (by norm_num)⟩
    · have e : (if n = 2 then val a ^ 2 * lapI 2 0 (val a) else lapI n 0 (val a)) = val a ^ n * lapI n 0 (val a) := by
        split_ifs with n2
        · rw [n2]
        · rw [show n = 0 by omega, pow_zero, one_mul]
      rw [e]
      simp only [n1, ite_false]
      exact ⟨d1.mono pos.le (by norm_num), le_trans (by norm_num) d2, d3.trans (by norm_num)⟩

/-- **The kernel.** -/
theorem ker_spec (fma : Bool) {n : ℕ} (hn : n ≤ 2) {a : Binary64} (fa : Fin64 a) (hg : F32.OnGrid (val a))
    (h0 : 0 ≤ val a) (h1 : val a ≤ 2 ^ 128) (h2 : n = 2 → 1 / 2 ^ 149 ≤ val a) {ax : BitVec 32}
    (hx1 : ax.toNat < (0x41f80000#32).toNat → val a < 31) (hx2 : ¬ ax.toNat < (0x41f80000#32).toNat → 31 ≤ val a) :
    Rl (ker fma n a ax) (lapN n (val a)) (1 / 2 ^ 27 + 1 / 2 ^ 35) ∧ 1 / 2 ^ 400 ≤ lapN n (val a) ∧ lapN n (val a) ≤ 2 ^ 32 := by
  rw [← kerM_nearest]
  exact ker_specM .nearest fma hn fa hg h0 h1 h2 hx1 hx2

/-- `√a·e^(-a)·I₂(a)` is not small. -/
theorem i2_low {a : Binary64} (fa : Fin64 a) (h : 31 ≤ val a) (h1 : val a ≤ 2 ^ 128) :
    1 / 8 ≤ √(val a) * (val a ^ 2 * lapI 2 0 (val a)) := by
  have a0 : 0 < val a := by linarith only [h]
  obtain ⟨t1, t2⟩ := inv_ok fa h h1
  obtain ⟨E, hE⟩ := far_ok (n := 2) le_rfl
  exact (farOK_spec hE true kI_ok (by unfold mI; norm_num) (by positivity) (one_div_le_one_div_of_le (by norm_num) h) t1 t2
    (serI h le_rfl)).2.1

end Mathri.Special.BesselIn.F32
