/-
The continued fraction of `Q` cut after 12 terms, for `a < 8` and `x ≥ max(4, a)`: `|c_12|/B_12² ≤ 2.3·10^-9` (`frac12`), by the
polynomials `B_12` and `c_12` in `a` on pieces of `[0, 8]`, at `x = max(4, a)`, from where on `B_12` increases.
-/
module

public import Mathri.Special.GammaInc.Frac
public import Mathri.Real.ListPoly
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.Real FloatLib.Numerics

/-- `B_n` and `B_{n+1}` as polynomials in `t`, `a = c + t`, `x` a polynomial `X`. -/
def pfB (c : ℚ) (X : List ℚ) : ℕ → List ℚ × List ℚ
  | 0 => ([1], padd X [1 - c, -1])
  | n + 1 =>
    match pfB c X n with
    | (p, q) => (q, padd (pmul (padd X [2 * (n + 1) + 1 - c, -1]) q) (psmul (-1) (pmul (psmul (n + 1) [n + 1 - c, -1]) p)))

def pfc (c : ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => pmul (psmul (n + 1) [n + 1 - c, -1]) (pfc c n)

theorem pfB_spec (c : ℚ) (X : List ℚ) (t : ℝ) : ∀ n, pv (pfB c X n).1 t = fB (c + t) (pv X t) n ∧
    pv (pfB c X n).2 t = fB (c + t) (pv X t) (n + 1)
  | 0 => by
    constructor
    · simp [pfB, pv, fB_zero]
    · rw [zero_add, fB_one, pfB, pv_padd]; simp [pv]; ring
  | n + 1 => by
    obtain ⟨h1, h2⟩ := pfB_spec c X t n
    refine ⟨h2, ?_⟩
    rw [fB_two, ← h1, ← h2, pfB]
    simp only [pv_padd, pv_pmul, pv_psmul]
    simp [pv]; ring

theorem pfc_spec (c : ℚ) (t : ℝ) : ∀ n, pv (pfc c n) t = fc (c + t) n
  | 0 => by simp [pfc, pv, fc]
  | n + 1 => by
    rw [pfc, pv_pmul, pfc_spec c t n, pv_psmul, fc]
    simp only [pv]; push_cast; ring

/-- On `|t| ≤ r`: `|c_12| ≤ e·B_12²`. -/
def fOK (e c r : ℚ) (X : List ℚ) : Bool :=
  match (pfB c X 12).1 with
  | [] => false
  | b :: bs =>
    let l := b - pabs (0 :: bs) r
    decide (0 < l) && decide (pabs (pfc c 12) r ≤ e * (l * l))

theorem fOK_spec {e c r : ℚ} {X : List ℚ} (h : fOK e c r X = true) (he : 0 ≤ e) {t : ℝ} (ht : |t| ≤ r) :
    |fc (c + t) 12| ≤ e * fB (c + t) (pv X t) 12 ^ 2 := by
  have h1 := (pfB_spec c X t 12).1
  unfold fOK at h
  split at h
  · simp at h
  · next b bs hb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨l0, l1⟩ := h
    have k1 := abs_pv_le ht (pfc c 12)
    have k2 := abs_pv_le ht (0 :: bs)
    rw [pfc_spec] at k1
    rw [hb] at h1
    simp only [pv] at h1 k2
    push_cast at k2
    rw [zero_add] at k2
    have l0' : (0 : ℝ) < b - pabs (0 :: bs) r := by exact_mod_cast l0
    have l1' : (pabs (pfc c 12) r : ℝ) ≤ e * ((b - pabs (0 :: bs) r) * (b - pabs (0 :: bs) r)) := by exact_mod_cast l1
    have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
    have k3 := (abs_le.1 k2).1
    have k4 : (b : ℝ) - pabs (0 :: bs) r ≤ fB (c + t) (pv X t) 12 := by rw [← h1]; linarith only [k3]
    refine k1.trans (l1'.trans (mul_le_mul_of_nonneg_left ?_ he'))
    rw [pow_two]
    exact mul_self_le_mul_self l0'.le k4

private theorem c12 : ([(1/16, 1/16), (3/16, 1/16), (3/8, 1/8), (3/4, 1/4), (5/4, 1/4), (7/4, 1/4), (9/4, 1/4), (11/4, 1/4), (13/4, 1/4),
      (15/4, 1/4)] : List (ℚ × ℚ)).all (fun p => fOK (23 / 10 ^ 10) p.1 p.2 [4]) = true ∧
    ([(9/2, 1/2), (11/2, 1/2), (7, 1)] : List (ℚ × ℚ)).all (fun p => fOK (23 / 10 ^ 10) p.1 p.2 [p.1, 1]) = true := by decide +kernel

private theorem at4 {a : ℝ} (h0 : 0 ≤ a) (h4 : a ≤ 4) : |fc a 12| ≤ 23 / 10 ^ 10 * fB a 4 12 ^ 2 := by
  have h := c12.1
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10⟩ := h
  have key : ∀ {c r : ℚ}, fOK (23 / 10 ^ 10) c r [4] = true → (c - r : ℝ) ≤ a → a ≤ c + r → |fc a 12| ≤ 23 / 10 ^ 10 * fB a 4 12 ^ 2 := by
    intro c r h l u
    have := fOK_spec h (by norm_num) (t := a - c) (by rw [abs_le]; constructor <;> linarith only [l, u])
    rw [add_sub_cancel] at this
    simp only [pv, mul_zero, add_zero] at this
    push_cast at this
    exact this
  rcases le_or_gt a 2 with g | g
  · rcases le_or_gt a (1 / 2) with g1 | g1
    · rcases le_or_gt a (1 / 8) with g2 | g2
      · exact key h1 (by push_cast; linarith only [h0]) (by push_cast; linarith only [g2])
      · rcases le_or_gt a (1 / 4) with g3 | g3
        · exact key h2 (by push_cast; linarith only [g2]) (by push_cast; linarith only [g3])
        · exact key h3 (by push_cast; linarith only [g3]) (by push_cast; linarith only [g1])
    · rcases le_or_gt a 1 with g2 | g2
      · exact key h4' (by push_cast; linarith only [g1]) (by push_cast; linarith only [g2])
      · rcases le_or_gt a (3 / 2) with g3 | g3
        · exact key h5 (by push_cast; linarith only [g2]) (by push_cast; linarith only [g3])
        · exact key h6 (by push_cast; linarith only [g3]) (by push_cast; linarith only [g])
  · rcases le_or_gt a 3 with g1 | g1
    · rcases le_or_gt a (5 / 2) with g2 | g2
      · exact key h7 (by push_cast; linarith only [g]) (by push_cast; linarith only [g2])
      · exact key h8 (by push_cast; linarith only [g2]) (by push_cast; linarith only [g1])
    · rcases le_or_gt a (7 / 2) with g2 | g2
      · exact key h9 (by push_cast; linarith only [g1]) (by push_cast; linarith only [g2])
      · exact key h10 (by push_cast; linarith only [g2]) (by push_cast; linarith only [h4])

private theorem atD {a : ℝ} (h0 : 4 ≤ a) (h8 : a ≤ 8) : |fc a 12| ≤ 23 / 10 ^ 10 * fB a a 12 ^ 2 := by
  have h := c12.2
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ {c r : ℚ}, fOK (23 / 10 ^ 10) c r [c, 1] = true → (c - r : ℝ) ≤ a → a ≤ c + r → |fc a 12| ≤ 23 / 10 ^ 10 * fB a a 12 ^ 2 := by
    intro c r h l u
    have := fOK_spec h (by norm_num) (t := a - c) (by rw [abs_le]; constructor <;> linarith only [l, u])
    rw [add_sub_cancel] at this
    simp only [pv, mul_zero, add_zero] at this
    push_cast at this
    rw [mul_one, add_sub_cancel] at this
    exact this
  rcases le_or_gt a 5 with g | g
  · exact key h1 (by push_cast; linarith only [h0]) (by push_cast; linarith only [g])
  · rcases le_or_gt a 6 with g1 | g1
    · exact key h2 (by push_cast; linarith only [g]) (by push_cast; linarith only [g1])
    · exact key h3 (by push_cast; linarith only [g1]) (by push_cast; linarith only [h8])

theorem frac12 {a x : ℝ} (h0 : 0 < a) (h8 : a ≤ 8) (hx4 : 4 ≤ x) (hxa : a ≤ x) : |fc a 12| / fB a x 12 ^ 2 ≤ 23 / 10 ^ 10 := by
  have p := (fB_grow h0 hxa 12).1
  rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt a 4 with h | h
  · refine (at4 h0.le h).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact pow_le_pow_left₀ (by linarith only [(fB_grow h0 h 12).1]) (fB_mono h0 h hx4 12) 2
  · refine (atD h.le h8).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact pow_le_pow_left₀ (by linarith only [(fB_grow h0 le_rfl 12).1]) (fB_mono h0 le_rfl hxa 12) 2

/-- `10^-13·B_12² ± c_12` at `a = 8 + t`, `x = 2a`, has no negative coefficient. -/
private theorem far12 : (padd (psmul (1 / 10 ^ 13) (pmul (pfB 8 [16, 2] 12).1 (pfB 8 [16, 2] 12).1)) (pfc 8 12)).all (fun q => decide (0 ≤ q)) = true ∧
    (padd (psmul (1 / 10 ^ 13) (pmul (pfB 8 [16, 2] 12).1 (pfB 8 [16, 2] 12).1)) (psmul (-1) (pfc 8 12))).all (fun q => decide (0 ≤ q)) = true := by
  decide +kernel

private theorem pv_nonneg {t : ℝ} (ht : 0 ≤ t) : ∀ {p : List ℚ}, p.all (fun q => decide (0 ≤ q)) = true → 0 ≤ pv p t
  | [], _ => by simp [pv]
  | q :: p, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0 : ℝ) ≤ q := by exact_mod_cast h.1
    have h2 := pv_nonneg ht (p := p) h.2
    simp only [pv]; positivity

/-- For `a ≥ 8` and `x ≥ 2a`. -/
theorem frac12_far {a x : ℝ} (h8 : 8 ≤ a) (hx : 2 * a ≤ x) : |fc a 12| / fB a x 12 ^ 2 ≤ 1 / 10 ^ 13 := by
  have h0 : 0 < a := by linarith only [h8]
  have p : 1 ≤ fB a x 12 := (fB_grow h0 (by linarith only [h0, hx]) 12).1
  have p2 := (fB_grow h0 (by linarith only [h0] : a ≤ 2 * a) 12).1
  rw [div_le_iff₀ (pow_pos (by linarith only [p]) 2)]
  have m := pow_le_pow_left₀ (by linarith only [p2]) (fB_mono h0 (by linarith only [h0]) hx 12) 2
  have t0 : 0 ≤ a - 8 := by linarith only [h8]
  have h1 := pv_nonneg t0 far12.1
  have h2 := pv_nonneg t0 far12.2
  have e1 := (pfB_spec 8 [16, 2] (a - 8) 12).1
  have e2 := pfc_spec 8 (a - 8) 12
  have e3 : pv [16, 2] (a - 8) = 2 * a := by simp only [pv]; push_cast; ring
  have e4 : ((8 : ℚ) : ℝ) + (a - 8) = a := by push_cast; ring
  rw [e3, e4] at e1
  rw [e4] at e2
  simp only [pv_padd, pv_psmul, pv_pmul, e1, e2] at h1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith only [h1, h2, m]

end Mathri.Special.GammaInc
