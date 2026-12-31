/-
The binary32 `gamma_p_inv` and `gamma_q_inv` are within an ulp (`fn_spec`): the three paths, the last rounding, and the ends.
-/
module

public import Mathri.Special.GammaIncInv.Spec
public import Mathri.Special.GammaIncInv.F32.Rnd
public import Mathri.Special.GammaIncInv.F32.Arg
public import Mathri.Special.GammaIncInv.Range
public import Mathri.Special.GammaIncInv.F32.Fn
import Mathri.Special.GammaIncInv.F32.Run
import Mathri.Special.GammaIncInv.F32.LowRows
import Mathri.Special.GammaIncInv.F32.TailE
import Mathri.Special.GammaIncInv.F32.BigE
import Mathri.Special.GammaIncInv.Exist
import Mathri.Special.GammaIncInv.Over
import Mathri.F32.InTiny
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.EFT
import Mathri.F32.Dual
import Mathri.F32.Directed
import Mathri.F32.Decode
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data Mathri.Special.GammaInc
open Mathri.Special.Beta (Pos32 Zero32 Neg32)
open Mathri.Erf (dq)

/-! ## The kernel -/

section
variable {A P Q : Binary64} {a p q x : ℝ}

/-- The test for the tail. -/
theorem tail_iff (h : In A P Q a p q) (h1 : a < 1) :
    (tailF A Q = true → q ≤ a * (GammaIncInv.phi a + 1 / 2 ^ 20)) ∧ (¬ tailF A Q = true → a * (GammaIncInv.phi a - 1 / 2 ^ 20) ≤ q) := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  obtain ⟨f2, v2⟩ := of_decodes (w := wPhi2) (q := dq wPhi2) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := wPhi1) (q := dq wPhi1) (by decide +kernel)
  obtain ⟨f0, v0⟩ := of_decodes (w := wPhi0) (q := dq wPhi0) (by decide +kernel)
  have b : |dq wPhi2| ≤ 1 ∧ |dq wPhi1| ≤ 1 ∧ |dq wPhi0| ≤ 1 := by decide +kernel
  have b2 : |(dq wPhi2 : ℝ)| ≤ 1 := by exact_mod_cast b.1
  have b1 : |(dq wPhi1 : ℝ)| ≤ 1 := by exact_mod_cast b.2.1
  have b0 : |(dq wPhi0 : ℝ)| ≤ 1 := by exact_mod_cast b.2.2
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ma : ∀ {t B : ℝ}, |t| ≤ B → |t * a| ≤ B := fun {t B} ht => by
    rw [abs_mul, abs_of_pos a0]; exact (mul_le_of_le_one_right (abs_nonneg _) h1.le).trans ht
  -- `c·a + d` with an error
  have st : ∀ {T D : Binary64} {t d B δ : ℝ}, Fin64 T → Fin64 D → |val T - t| ≤ δ → val D = d → |t| ≤ B → |d| ≤ 1 → B ≤ 4 → δ ≤ 1 / 2 ^ 40 →
      Fin64 (T * A + D) ∧ |val (T * A + D) - (t * a + d)| ≤ δ + 1 / 2 ^ 49 ∧ |t * a + d| ≤ B + 1 := fun {T D t d B δ} fT fD hT hD hB hd B4 δ1 => by
    have k1 : |val T * a - t * a| ≤ δ := by rw [← sub_mul]; exact ma hT
    have k2 := ma hB
    have k3 := abs_sub_abs_le_abs_sub (val T * a) (t * a)
    obtain ⟨g1, e1⟩ := mul_r fT h.fA (by rw [h.eA]; linarith only [k1, k2, k3, B4, δ1, big])
    rw [h.eA] at e1
    have k4 : |t * a + d| ≤ B + 1 := (abs_add_le _ _).trans (add_le_add k2 hd)
    obtain ⟨a1, a2⟩ := abs_le.1 e1
    obtain ⟨a3, a4⟩ := abs_le.1 k1
    obtain ⟨a5, a6⟩ := abs_le.1 k4
    have k5 : |val (T * A) + val D| ≤ 6 := by
      rw [hD, abs_le]; constructor <;> linarith only [a1, a2, a3, a4, a5, a6, k1, k2, k3, B4, δ1, sm]
    obtain ⟨g2, e2⟩ := add_r g1 fD (by linarith only [k5, big])
    rw [hD] at e2 k5
    obtain ⟨a7, a8⟩ := abs_le.1 e2
    exact ⟨g2, by rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, a7, a8, k1, k2, k3, k5, B4, δ1, sm], k4⟩
  obtain ⟨g1, e1, u1⟩ := st (δ := 0) f2 f1 (by rw [v2, sub_self, abs_zero]) v1 b2 b1 (by norm_num) (by norm_num)
  obtain ⟨g0, e0, u0⟩ := st (δ := 0 + 1 / 2 ^ 49) g1 f0 e1 v0 u1 b0 (by norm_num) (by norm_num)
  set T := (c64 wPhi2 * A + c64 wPhi1) * A + c64 wPhi0
  have ep : (dq wPhi2 * a + dq wPhi1) * a + dq wPhi0 = GammaIncInv.phi a := rfl
  rw [ep] at e0 u0
  have k1 : |a * val T - a * GammaIncInv.phi a| ≤ a * (1 / 2 ^ 47) := by
    rw [← mul_sub, abs_mul, abs_of_pos a0]; exact mul_le_mul_of_nonneg_left (e0.trans (by norm_num)) a0.le
  have k2 : |a * GammaIncInv.phi a| ≤ a * 3 := by
    rw [abs_mul, abs_of_pos a0]; exact mul_le_mul_of_nonneg_left (u0.trans (by norm_num)) a0.le
  have k3 := abs_sub_abs_le_abs_sub (a * val T) (a * GammaIncInv.phi a)
  obtain ⟨g, e⟩ := mul_r h.fA g0 (by rw [h.eA]; linarith only [k1, k2, k3, h1, big])
  rw [h.eA] at e
  have sa : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.a0 (by positivity))
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨a1, a2⟩ := abs_le.1 e
  obtain ⟨a3, a4⟩ := abs_le.1 k1
  obtain ⟨a5, a6⟩ := abs_le.1 h.hQ
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) h.q0
  have c1 : A < cN 1 := by rw [lt_cN h.fA (by norm_num), h.eA]; exact_mod_cast h1
  have eT : tailF A Q = decide (Q < A * T) := by unfold tailF; rw [ite_eq_left c1]
  have up : |GammaIncInv.phi a| ≤ 3 := u0.trans (by norm_num)
  have up' := mul_le_mul_of_nonneg_left (abs_le.1 up).2 a0.le
  rw [eT, decide_eq_true_eq, lt_iff h.fQ g]
  constructor
  · intro H; linarith only [H, a2, a4, a5, a6, k1, k2, k3, sa, a0, q0, up']
  · intro H; have H := not_lt.1 H; linarith only [H, a1, a3, a5, a6, k1, k2, k3, sa, a0, q0, up']

theorem ker_close {K : Ker} (hK : KerOK K) (h : In A P Q a p q) (hx : 0 < x) (e : igamma a x = p) : Close (kerF K A P Q) x := by
  have h2 : a ≤ 2 ^ 128 := h.a1.trans (by norm_num)
  have e' : igammac a x = q := by unfold igammac; linarith only [h.pq, e]
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) h.p0
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) h.q0
  have c16 := lt_cN h.fA (n := 16) (by norm_num)
  have c1 := lt_cN h.fA (n := 1) (by norm_num)
  rw [h.eA] at c16 c1
  push_cast at c16 c1
  have small : a < 1 → Close (if tailF A Q then farF K A Q else lowF K A P Q) x := fun h1 => by
    by_cases t : tailF A Q = true
    · rw [ite_eq_left t]; exact far_ok hK h h1 ((tail_iff h h1).1 t) hx e'
    · rw [ite_eq_right t]; exact low_one hK h h1 ((tail_iff h h1).2 t) hx e
  have nt : 1 ≤ a → ¬ tailF A Q = true := fun h1 => by
    unfold tailF; rw [ite_eq_right (by rw [c1]; exact not_lt.2 h1)]; decide
  unfold kerF
  by_cases hPQ : P < Q
  · rw [ite_eq_left hPQ]
    by_cases k : a < 16
    · rw [ite_eq_left (c16.2 k)]
      rcases lt_or_ge a 1 with h1 | h1
      · exact small h1
      · rw [ite_eq_right (nt h1)]
        refine low_mid hK h h1 k ?_ hx e
        rw [lt_iff h.fP h.fQ] at hPQ
        linarith only [(abs_le.1 h.hP).1, (abs_le.1 h.hQ).2, hPQ, h.pq, q0]
    · rw [ite_eq_right (fun h => k (c16.1 h))]
      exact big_p hK h (not_lt.1 k) h2 hPQ hx e
  · rw [ite_eq_right hPQ]
    by_cases k : a < 1
    · rw [ite_eq_left (c1.2 k)]; exact small k
    · rw [ite_eq_right (fun h => k (c1.1 h))]
      exact big_q hK h (not_lt.1 k) h2 hPQ hx e'

end

/-! ## The arguments -/

private theorem min_le {x : Binary32} (h : Pos32 x) : 1 / 2 ^ 149 ≤ F32.val x := by
  have := F32.min_le_abs_val h.1 h.2.ne'
  rw [abs_of_pos h.2] at this
  refine le_trans (le_of_eq ?_) this; norm_num

private theorem sub_ge {x : Binary32} (h : Pos32 x) (h1 : F32.val x < 1) : 1 / 2 ^ 149 ≤ 1 - F32.val x := by
  obtain ⟨n, e, hv, -, he⟩ := F32.onGrid_val h.1
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = -149 + k := ⟨(e + 149).toNat, by omega⟩
  have e1 : F32.val x = ((n * 2 ^ k : ℤ) : ℝ) * (1 / 2 ^ 149) := by
    rw [hv, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num]; ring
  have p : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  have e2 : (1 : ℝ) = ((2 ^ 149 : ℤ) : ℝ) * (1 / 2 ^ 149) := by push_cast; norm_num
  generalize n * 2 ^ k = N at e1
  have lt : (N : ℝ) < ((2 ^ 149 : ℤ) : ℝ) := by
    rw [e1] at h1; nth_rewrite 2 [e2] at h1; exact lt_of_mul_lt_mul_right h1 p.le
  have le : N + 1 ≤ 2 ^ 149 := by exact_mod_cast lt
  have le' : (N : ℝ) + 1 ≤ ((2 ^ 149 : ℤ) : ℝ) := by exact_mod_cast le
  have := mul_le_mul_of_nonneg_right le' p.le
  rw [← e2] at this; rw [e1]; linarith only [this]

theorem in_ok {K : Ker} (hK : KerOK K) (c : Bool) {a q : Binary32} (ha : Pos32 a) (hq : Pos32 q) (h1 : F32.val q < 1) :
    ∃ x : ℝ, 0 < x ∧ (∀ y : ℝ, 0 < y → (pqR c (F32.val a) y = F32.val q ↔ y = x)) ∧
      F32.Fin32 (inF K c a q) ∧ |F32.val (inF K c a q) - x| ≤ 2 ^ (0 : ℤ) * F32.ulp x := by
  obtain ⟨x, x0, ex, u⟩ := exists_pqR c ha.2 hq.2 h1
  refine ⟨x, x0, u, ?_⟩
  obtain ⟨fA, vA⟩ := ext_spec ha.1
  obtain ⟨fY, vY⟩ := ext_spec hq.1
  have a0 := min_le ha
  have y0 := min_le hq
  have y1 := sub_ge hq h1
  have amax : F32.val a ≤ 340282346638528859811704183484516925440 := by
    have := (le_abs_self _).trans (F32.abs_val_le_max ha.1)
    rw [F32.maxR, F32.posMax_eq] at this
    exact this.trans (by norm_num)
  rw [← vY] at y0 y1
  obtain ⟨fS, e1, e2, f2, -, f3, v3⟩ := one_sub fY y0 y1
  have Y0 : 0 < val (extF q) := lt_of_lt_of_le (by positivity) y0
  have exact0 : |val (extF q) - val (extF q)| ≤ 1 / 2 ^ 52 * val (extF q) := by rw [sub_self, abs_zero]; positivity
  cases c with
  | true =>
    have I : In (extF a) (cN 1 - extF q) (extF q) (F32.val a) (1 - val (extF q)) (val (extF q)) :=
      { pq := by ring, p0 := y1, q0 := y0, a0 := a0, a1 := amax, fA := fA, eA := vA, fP := fS, hP := e1, fQ := fY, hQ := exact0,
        dq := by rw [abs_sub_comm]; exact e2, fD := f3, hD := v3 }
    have e : igammac (F32.val a) x = val (extF q) := by rw [vY]; simpa [pqR] using ex
    have C := ker_close hK I x0 (by unfold igammac at e; linarith only [e])
    exact close_rnd C x0.le (x_over ha.2 amax x0 (by rw [e]; exact y0))
  | false =>
    have z : cN 1 - extF q - (cN 1 - extF q) = cN 1 - extF q - (cN 1 - extF q) := rfl
    have g := sub_r fS fS (by rw [sub_self, abs_zero]; positivity)
    have v0 : val (cN 1 - extF q - (cN 1 - extF q)) = 0 := by
      rw [sub_exact g.1 (by rw [sub_self]; simpa using onGrid_int 0 (by norm_num)), sub_self]
    have I : In (extF a) (extF q) (cN 1 - extF q) (F32.val a) (val (extF q)) (1 - val (extF q)) :=
      { pq := by ring, p0 := y0, q0 := y1, a0 := a0, a1 := amax, fA := fA, eA := vA, fP := fY, hP := exact0, fQ := fS, hQ := e1,
        dq := by rw [sub_self, abs_zero]; linarith only [h1, vY], fD := g.1, hD := by rw [v0, sub_self] }
    have e : igamma (F32.val a) x = val (extF q) := by rw [vY]; simpa [pqR] using ex
    have C := ker_close hK I x0 e
    exact close_rnd C x0.le (x_over ha.2 amax x0 (by unfold igammac; rw [e]; exact y1))

/-! ## The ends -/

private theorem wn (x : Binary32) : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := F32.wordOf_toNat x

private theorem pos_w {x : Binary32} (h : Pos32 x) :
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  obtain ⟨f, h0⟩ := h
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x f
  have h1 := F32.word_fin f
  have h2 := F32.word_nonzero f h0.ne'
  have h3 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := hs2 (by omega)
    linarith only [this, h0]
  omega

private theorem zero_w {x : Binary32} (h : Zero32 x) :
    ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by
  have h1 := F32.word_zero h.1 h.2
  have h2 := F32.bits32_lt x
  omega

private theorem isNaN32 : ExecFloat.Binary.isNaN nan32 = true := by decide

private theorem pos_iff (a : Binary32) : posW (F32.wordOf a) = true ↔ 0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7f800000 := by
  have h2 := F32.bits32_lt a
  unfold posW
  rw [decide_eq_true_eq, BitVec.toNat_sub, wn, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  omega

private theorem word_pos {a : Binary32} (h1 : 0 < ExecFloat.Binary.toNatBits a) (h2 : ExecFloat.Binary.toNatBits a < 0x7f800000) : Pos32 a := by
  have f : F32.Fin32 a := F32.fin_of_magword (by omega)
  obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign a f
  refine ⟨f, lt_of_le_of_ne (hs1 (by omega)) fun h => ?_⟩
  have := F32.word_zero f h.symm
  omega

private theorem good_iff (a x : Binary32) : goodW (F32.wordOf a) (F32.wordOf x) = true ↔ posW (F32.wordOf a) = true ∧
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3f800000 := by
  have h2 := F32.bits32_lt x
  unfold goodW
  by_cases h : posW (F32.wordOf a) = true
  · rw [ite_eq_left h, decide_eq_true_eq, BitVec.toNat_sub, wn, show (1#32).toNat = 1 from rfl, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl]
    simp only [h, true_and]; omega
  · rw [ite_eq_right h]; simp [h]

private theorem wa_one : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num

private theorem one_w : ExecFloat.Binary.toNatBits one32 = 0x3f800000 := by decide

/-- **Within an ulp**, and the ends. -/
theorem fn_spec {K : Ker} (hK : KerOK K) (name cold : String) (n : Names) (c : Bool) : Spec32 c (fn name cold n K c).run 0 := by
  refine ⟨fun a q ha hq h1 => ?_, fun a q h => ?_, fun a q h => ?_, fun a q h h' => ?_, fun a q h h' => ?_⟩ <;> rw [fn_run] <;> unfold fnF
  · have w := pos_w hq
    have : ExecFloat.Binary.toNatBits q < 0x3f800000 := by
      obtain ⟨-, c1, c2⟩ := F32.word_cmp32 hq.1 (c := 0x3f800000) (by norm_num)
      rw [wa_one, abs_of_pos hq.2] at c1 c2
      by_contra hc
      rcases (not_lt.1 hc).eq_or_lt with k | k
      · have := c1 (by omega); linarith only [this, h1]
      · have := c2 (by omega); linarith only [this, h1]
    rw [ite_eq_left ((good_iff a q).2 ⟨(pos_iff a).2 (pos_w ha), w.1, this⟩)]
    exact in_ok hK c ha hq h1
  · have np : ¬ posW (F32.wordOf a) = true := fun k => h (word_pos ((pos_iff a).1 k).1 ((pos_iff a).1 k).2)
    rw [ite_eq_right (fun g => np ((good_iff a q).1 g).1), coldF, ite_eq_right np]; exact isNaN32
  · have w : 0x3f800000 < ExecFloat.Binary.toNatBits q ∧ ExecFloat.Binary.toNatBits q ≠ 0x80000000 := by
      rcases h with h | (rfl | ⟨f, h⟩) | rfl | ⟨f, h⟩
      · have h1 := F32.nan_ax h
        rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h1
        omega
      · decide
      · obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign q f
        have h1 := F32.word_nonzero f h.ne
        have h3 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits q := by
          by_contra hc
          have := hs1 (by omega)
          linarith only [this, h]
        omega
      · decide
      · obtain ⟨c0, c1, -⟩ := F32.word_cmp32 f (c := 0x3f800000) (by norm_num)
        have w := pos_w ⟨f, by linarith only [h]⟩
        rw [wa_one, abs_of_pos (by linarith only [h])] at c0 c1
        refine ⟨?_, by omega⟩
        by_contra hc
        rcases (not_lt.1 hc).eq_or_lt with k | k
        · have := c1 (by omega); linarith only [this, h]
        · have := c0 (by omega); linarith only [this, h]
    rw [ite_eq_right (fun g => by have := ((good_iff a q).1 g).2.2; omega), coldF]
    by_cases k : posW (F32.wordOf a) = true
    · rw [ite_eq_left k, ite_eq_right, ite_eq_right]
      · exact isNaN32
      · rw [decide_eq_true_eq]; intro e
        have := congrArg BitVec.toNat e; rw [wn] at this; simp at this; omega
      · rw [decide_eq_true_eq]; intro e
        have := congrArg BitVec.toNat e; rw [F32.ax_toNat] at this; simp at this
        have := F32.bits32_lt q; omega
    · rw [ite_eq_right k]; exact isNaN32
  · have w := zero_w h'
    rw [ite_eq_right (fun g => by have := ((good_iff a q).1 g).2; omega), coldF, ite_eq_left ((pos_iff a).2 (pos_w h)), ite_eq_left]
    rw [decide_eq_true_eq]
    exact BitVec.eq_of_toNat_eq (by rw [F32.ax_toNat]; simp; omega)
  · subst h'
    rw [ite_eq_right (fun g => by have := ((good_iff a one32).1 g).2.2; rw [one_w] at this; omega), coldF, ite_eq_left ((pos_iff a).2 (pos_w h)),
      ite_eq_right (by decide), ite_eq_left (by decide)]

end Mathri.Special.GammaIncInv.F32
