/-
The checks of `Mathri.Special.BetaincReg.Check` prove the inequalities of the numbers they pack (`monoOK_spec`, `cmpOK_spec`),
and with them the bound of the tail on the box (`box_tail`).
-/
module

public import Mathri.Special.BetaincReg.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BetaincReg

section
variable {B D E : ℕ} {p k : ℝ → ℝ → ℝ} {P K : Pk}

theorem lk_ok (hp : IsP B D E (fun u v _ => p u v) P) (hk : IsP B D E (fun u v _ => k u v) K) (c : ℤ) :
    IsP B D E (fun u v _ => p u v + c * k u v) (lk P K c) := addP_ok hp (smulP_ok c hk)

theorem prP_ok (hp : IsP B D E (fun u v _ => p u v) P) (hk : IsP B D E (fun u v _ => k u v) K) (j : ℕ) :
    ∀ n, IsP B D E (fun u v _ => pr (p u v) (k u v) j n) (prP P K j n)
  | 0 => (cP_ok 1).congr fun u v s => by simp [pr]
  | n + 1 => by
    rw [prP, forceP_eq]
    exact (mulP_ok (prP_ok hp hk j n) (lk_ok hp hk _)).congr fun u v s => by rw [pr]; push_cast; ring

theorem powP_ok {f : ℝ → ℝ → ℝ → ℝ} (hp : IsP B D E f P) : ∀ n, IsP B D E (fun u v s => f u v s ^ n) (powP P n)
  | 0 => (cP_ok 1).congr fun u v s => by simp
  | n + 1 => by rw [powP, forceP_eq]; exact (mulP_ok (powP_ok hp n) hp).congr fun u v s => by rw [pow_succ]
end

/-- `b` packs `A`, …, `Z`. -/
structure IsBox (B D E : ℕ) (A b K X Z : ℝ → ℝ → ℝ) (q : Box) : Prop where
  hA : IsP B D E (fun u v _ => A u v) q.A
  hB : IsP B D E (fun u v _ => b u v) q.B
  hK : IsP B D E (fun u v _ => K u v) q.K
  hX : IsP B D E (fun u v _ => X u v) q.X
  hZ : IsP B D E (fun u v _ => Z u v) q.Z

section
variable {B D E : ℕ} {A b K X Z R : ℝ → ℝ → ℝ} {q : Box} {rP wP X2 : Pk} {w : ℝ → ℝ → ℝ → ℝ}

theorem nrP_ok (h : IsBox B D E A b K X Z q) (hR : IsP B D E (fun u v _ => R u v) rP)
    (hX : IsP B D E (fun u v _ => X u v ^ 2) X2) (n : ℕ) :
    ∀ i, IsP B D E (fun u v _ => nr (b u v) (K u v) (R u v) (X u v) n i) (nrP q rP X2 n i)
  | 0 => (cP_ok 1).congr fun u v s => by simp [nr]
  | i + 1 => by
    rw [nrP, forceP_eq]
    refine (mulP_ok (nrP_ok h hR hX n i) (mulP_ok (smulP_ok _ (mulP_ok (lk_ok (p := R) (k := K) hR h.hK _) (lk_ok (p := b) (k := K) h.hB h.hK _))) hX)).congr fun u v s => ?_
    rw [nr]; push_cast; ring

theorem boxG_ok {α : Type} (h : IsBox B D E A b K X Z q) (hR : IsP B D E (fun u v _ => R u v) rP) (hw : IsP B D E w wP) (n : ℕ) :
    ∀ (i : ℕ) (k : Pk → Pk → Pk → Pk → α), ∃ d wi g g0, boxG q rP wP n i k = k d wi g g0 ∧
      IsP B D E (fun u v _ => dr (A u v) (K u v) (Z u v) n i) d ∧ IsP B D E (fun u v s => w u v s ^ i) wi ∧
      IsP B D E (fun u v s => gr (A u v) (K u v) (R u v) (X u v) (Z u v) (w u v s) n i) g ∧
      IsP B D E (fun u v _ => gr (A u v) (K u v) (R u v) (X u v) (Z u v) 1 n i) g0
  | 0, k => ⟨_, _, _, _, rfl, (cP_ok 1).congr fun u v s => by simp [dr], (cP_ok 1).congr fun u v s => by simp,
      (cP_ok 1).congr fun u v s => by simp [gr], (cP_ok 1).congr fun u v s => by simp [gr]⟩
  | i + 1, k => by
    rw [boxG]
    obtain ⟨d, wi, g, g0, e, h1, h2, h3, h4⟩ := boxG_ok h hR hw n i (α := α) _
    rw [e]
    simp only [forceP_eq]
    have d1 : IsP B D E (fun u v _ => dr (A u v) (K u v) (Z u v) n (i + 1)) (mulP d (mulP (smulP (n - i) (lk q.A q.K (n + i))) q.Z)) :=
      (mulP_ok h1 (mulP_ok (smulP_ok _ (lk_ok (p := A) (k := K) h.hA h.hK _)) h.hZ)).congr fun u v s => by rw [dr]; push_cast; ring
    have w1 : IsP B D E (fun u v s => w u v s ^ (i + 1)) (mulP wi wP) := (mulP_ok h2 hw).congr fun u v s => by rw [pow_succ]
    have t1 : IsP B D E (fun u v _ => -(i + 1) * (R u v + i * K u v) * X u v) (mulP (smulP (-(i + 1)) (lk rP q.K i)) q.X) :=
      (mulP_ok (smulP_ok _ (lk_ok (p := R) (k := K) hR h.hK _)) h.hX).congr fun u v s => by push_cast; ring
    refine ⟨_, _, _, _, rfl, d1, w1, ?_, ?_⟩
    · exact (addP_ok (mulP_ok w1 d1) (mulP_ok t1 h3)).congr fun u v s => by rw [gr]
    · exact (addP_ok d1 (mulP_ok t1 h4)).congr fun u v s => by rw [gr, one_pow, one_mul]

theorem monoOK_spec {n m : ℕ} (h : IsBox B D E A b K X Z q) (hB : 0 < B) (hc : monoOK B D E q n m = true) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 < gr (A u v) (K u v) (A u v + b u v) (X u v) (Z u v) 1 n n ∧
      ∀ s : ℝ, 0 ≤ s → (1 + s) ^ m * gr (A u v) (K u v) (A u v + b u v) (X u v) (Z u v) 1 n n ≤
        gr (A u v) (K u v) (A u v + b u v) (X u v) (Z u v) (1 + s) n n := by
  have hR : IsP B D E (fun u v _ => A u v + b u v) (addP q.A q.B) := addP_ok h.hA h.hB
  have hw : IsP B D E (fun _ _ s => 1 + s) (addP (cP 1) (sP B D E)) := (addP_ok (cP_ok 1) sP_ok).congr fun u v s => by push_cast; rfl
  unfold monoOK at hc
  rw [forceB_eq, forceP_eq, forceP_eq] at hc
  obtain ⟨d, wi, g, g0, e, -, -, h3, h4⟩ := boxG_ok (R := fun u v => A u v + b u v) h hR hw n n (α := Bool) _
  rw [e, Bool.and_eq_true] at hc
  constructor
  · have := nnP_spec (addP_ok h4 (cP_ok (-1))) hc.1 hB hu hv le_rfl
    push_cast at this; linarith only [this]
  · intro s hs
    have := nnP_spec (addP_ok h3 (smulP_ok (-1) (mulP_ok (powP_ok hw m) h4))) hc.2 hB hu hv hs
    push_cast at this; linarith only [this]

theorem cmpOK_spec {n e : ℕ} {wa : Bool} (h : IsBox B D E A b K X Z q) (hB : 0 < B) (hc : cmpOK B D E q n e wa = true) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 ^ e * |nr (b u v) (K u v) (A u v + b u v) (X u v) n n * K u v ^ (bif wa then n - 1 else n)| ≤
      gr (A u v) (K u v) (A u v + b u v) (X u v) (Z u v) 1 n n ^ 2 *
        pr (A u v) (K u v) (bif wa then 1 else 0) (bif wa then n - 1 else n) := by
  have hR : IsP B D E (fun u v _ => A u v + b u v) (addP q.A q.B) := addP_ok h.hA h.hB
  have hw : IsP B D E (fun _ _ _ => 1) (cP 1) := (cP_ok 1).congr fun u v s => by push_cast; rfl
  have hX : IsP B D E (fun u v _ => X u v ^ 2) (mulP q.X q.X) := (mulP_ok h.hX h.hX).congr fun u v s => by rw [pow_two]
  unfold cmpOK at hc
  rw [forceB_eq, forceP_eq, forceP_eq] at hc
  obtain ⟨d, wi, g, g0, e1, -, -, -, h4⟩ := boxG_ok (R := fun u v => A u v + b u v) h hR hw n n (α := Bool) _
  rw [e1, forceP_eq, forceP_eq, Bool.and_eq_true] at hc
  have hL := mulP_ok (mulP_ok h4 h4) (prP_ok (p := A) (k := K) h.hA h.hK (bif wa then 1 else 0) (bif wa then n - 1 else n))
  have hN := smulP_ok (2 ^ e : ℕ) (mulP_ok (nrP_ok (R := fun u v => A u v + b u v) h hR hX n n) (powP_ok h.hK (bif wa then n - 1 else n)))
  have k1 := nnP_spec (addP_ok hL hN) hc.1 hB hu hv le_rfl
  have k2 := nnP_spec (addP_ok hL (smulP_ok (-1) hN)) hc.2 hB hu hv le_rfl
  push_cast at k1 k2
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e), ← abs_mul, abs_le]
  constructor <;> linarith only [k1, k2]
end

private theorem pr_split (p K : ℝ) : ∀ n, pr p K 0 (n + 1) = p * pr p K 1 n
  | 0 => by simp [pr]
  | n + 1 => by rw [pr, pr_split p K n, pr]; push_cast; ring

/-- **The tail on a box**, for `a = A/K`, `b = B/K` and `x0 = X/Z`. -/
theorem box_tail {B D E B' D' E' n e m : ℕ} {wa : Bool} {A b K X Z : ℝ → ℝ → ℝ} {q q' : Box}
    (h : IsBox B D E A b K X Z q) (h' : IsBox B' D' E' A b K X Z q') (hB : 0 < B) (hB' : 0 < B') (hn : 0 < n)
    (hm : monoOK B D E q n m = true) (hc : cmpOK B' D' E' q' n e wa = true) {u v α β x0 : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hα : 0 < α) (hK : 0 < K u v) (hZ : 0 < Z u v) (h0 : 0 < x0) (eA : A u v = α * K u v) (eB : b u v = β * K u v)
    (eX : X u v = x0 * Z u v) {t : ℝ} (ht : 0 < t) (htx : t ≤ x0) :
    0 < qn α β t n ∧ |cn α β t n| ≤ (bif wa then 1 / α else 1) / 2 ^ e * (t / x0) ^ (2 * m) * qn α β t n ^ 2 := by
  obtain ⟨g1, g2⟩ := monoOK_spec h hB hm hu hv
  have g3 := cmpOK_spec h' hB' hc hu hv
  have hR : A u v + b u v = (α + β) * K u v := by rw [eA, eB]; ring
  rw [hR, eA, eX] at g1 g2 g3
  rw [eB] at g3
  refine tail_ok hα hK hZ h0 g1 g2 ?_ ht htx
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  cases wa with
  | false =>
    simp only [Bool.cond_false] at g3 ⊢
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp]; linarith only [g3]
  | true =>
    simp only [Bool.cond_true] at g3 ⊢
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at g3
    rw [Nat.succ_eq_add_one, pr_split, pow_succ, ← mul_assoc, abs_mul, abs_of_pos hK, div_div, one_div_mul_eq_div,
      le_div_iff₀ (mul_pos hα hp)]
    have := mul_le_mul_of_nonneg_left g3 (mul_pos hα hK).le
    linarith only [this]

end Mathri.Special.BetaincReg
