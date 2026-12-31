/-
The rounding of `ratF`: the rational of a row of the table against that of `RatData.lean`, `RatDataU.lean` or `RatDataT.lean` (`rat_near`). The bounds
of the coefficients are compared with `N` and `D` by `Sq.lean`.
-/
module

public import Mathri.Special.GammaIncInv.F32.Arg
public import Mathri.Special.GammaIncInv.Sq
public import Mathri.Special.GammaInc.Rel
public import Mathri.Special.GammaInc.Words
import Mathri.Special.GammaIncInv.SqCert
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats Data Mathri.Special.GammaInc
open Mathri.Special.GammaInc.Cheb (Row Poly ev rv pn rn)
open Mathri.Erf (dq)

/-- The word of the table's entry `r + k`. -/
def tw (r : BitVec 32) (k : ℕ) : ℕ := (tab.getD ((r + BitVec.ofNat 32 k).toNat % tab.length) 0).toNat

theorem tbF_tw (r : BitVec 32) (k : ℕ) : tbF r k = ExecFloat.Binary.ofNatBits (tw r k) := rfl

/-- `1`. -/
def w1 : ℕ := 0x3ff0000000000000

/-- The words of the denominator. -/
def dW (r : BitVec 32) : List (List ℕ) := (w1 :: d0Ix.map (tw r)) :: dIx.map fun l => l.map (tw r)
def nW (r : BitVec 32) : List (List ℕ) := nIx.map fun l => l.map (tw r)

/-- The coefficients of a row in units of `2^-s`. -/
def qs (s : ℕ) (P : Poly) : List (List ℚ) := P.map fun l => l.map fun c : ℤ => (c : ℚ) / 2 ^ s

/-- The row `r` of the table is `F`. -/
def rowOK (F : RatP) (r : BitVec 32) : Bool :=
  (nW r).all (fun l => wsOK 8 l && !l.isEmpty) && (dW r).all (fun l => wsOK 8 l && !l.isEmpty) &&
  decide (qs F.s F.N = (nW r).map fun l => l.map dq) && decide (qs F.s F.D = ((dW r).map fun l => l.map dq) ++ [[], []]) &&
  ([0, 1, 2, 3].all fun k => decodes (tw r k) (dq (tw r k))) &&
  decide (dq (tw r 0) * 2 ^ F.h = F.C0) && decide (dq (tw r 1) * 2 ^ F.h = F.C1) && decide (dq (tw r 2) * 2 ^ F.h = F.E0) &&
  decide (dq (tw r 3) * 2 ^ F.h = F.E1)

/-! ## The polynomials -/

theorem rv_qs (s : ℕ) (v : ℝ) : ∀ l : Row, pv (l.map fun c : ℤ => (c : ℚ) / 2 ^ s) v = rv l v / 2 ^ s
  | [] => by simp [rv]
  | c :: l => by simp only [List.map_cons, pv, rv, rv_qs s v l]; push_cast; ring

theorem ev_qs (s : ℕ) (x v : ℝ) : ∀ P : Poly, pr ((qs s P).map fun l => pv l v) x = ev P x v / 2 ^ s
  | [] => by simp [qs, pr, ev]
  | l :: P => by
    have := ev_qs s x v P
    simp only [qs, List.map_cons, pr, ev, rv_qs] at this ⊢; rw [this]; ring

theorem pabs_qs (s : ℕ) : ∀ l : Row, pabs (l.map fun c : ℤ => (c : ℚ) / 2 ^ s) 1 = (rn l : ℚ) / 2 ^ s
  | [] => by simp [pabs, rn]
  | c :: l => by
    simp only [List.map_cons, pabs, rn, pabs_qs s l]; push_cast
    rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ s)]
    have hc : ((c.natAbs : ℕ) : ℚ) = |(c : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hc]; ring

theorem pn_qs (s : ℕ) : ∀ P : Poly, pr ((qs s P).map fun l => ((pabs l 1 : ℚ) : ℝ)) 1 = pn P / 2 ^ s
  | [] => by simp [qs, pr, pn]
  | l :: P => by
    have := pn_qs s P
    simp only [qs, List.map_cons, pr, pn, pabs_qs] at this ⊢; rw [this]; push_cast; ring

theorem pr_pad (x : ℝ) : ∀ L : List ℝ, pr (L ++ [0, 0]) x = pr L x
  | [] => by simp [pr]
  | c :: L => by simp only [List.cons_append, pr, pr_pad x L]

/-- The rows. -/
theorem al_rows {V : Binary64} {v : ℝ} {k : ℕ} (hV : Ab k V v 1) (hk : 8 * (k + 1) ≤ 2 ^ 12) : ∀ {L : List (List ℕ)},
    L.all (fun l => wsOK 8 l && !l.isEmpty) = true → (∀ l ∈ L, l.length ≤ 8) →
    Al (estC 3 0 k) 11 (L.map fun l => estF (sqs V 3) (l.map fun w => ExecFloat.Binary.ofNatBits w)) (L.map fun l => pv (l.map dq) v)
      (L.map fun l => ((pabs (l.map dq) 1 : ℚ) : ℝ))
  | [], _, _ => .nil
  | l :: L, h, hl => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    have h8 := hl l (by simp)
    have h' := est_words (l := 3) (W := 1) h.1.1 h.1.2 (by simpa using h8) (by simpa using hV) (by norm_num) (by norm_num) (by norm_num) (by norm_num; omega)
      (by simp only [estC]; omega) (by norm_num)
    refine .cons h' ?_ ?_ (al_rows hV hk h.2 fun m hm => hl m (by simp [hm]))
    · -- the first coefficient
      cases l with
      | nil => exact absurd rfl h.1.2
      | cons w ws =>
        have a := h.1.1
        simp only [wsOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at a
        have a2 := (Rat.cast_le (K := ℝ)).2 a.1.1.2
        have a3 : (0 : ℚ) ≤ pabs (ws.map dq) 1 := by
          clear a a2 h h' h8 hl
          induction ws with
          | nil => simp [pabs]
          | cons c cs ih => simp only [List.map_cons, pabs]; positivity
        have a4 : (0 : ℝ) ≤ ((pabs (ws.map dq) 1 : ℚ) : ℝ) := by exact_mod_cast a3
        simp only [List.map_cons, pabs]; push_cast at a2 ⊢; linarith only [a2, a4]
    · have key : ∀ ws : List ℕ, wsOK 8 ws = true → pabs (ws.map dq) 1 ≤ ws.length * 2 ^ 8 := by
        intro ws
        induction ws with
        | nil => intro _; simp [pabs]
        | cons c cs ih =>
          intro a
          simp only [wsOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at a
          have := ih a.2
          simp only [List.map_cons, pabs, List.length_cons]; push_cast; linarith only [this, a.1.2]
      have k1 := key l h.1.1
      have k2 : (l.length : ℚ) ≤ 8 := by exact_mod_cast h8
      have : pabs (l.map dq) 1 ≤ 2 ^ 11 := by linarith only [k1, k2]
      have t := (Rat.cast_le (K := ℝ)).2 this
      push_cast at t ⊢; exact t

/-! ## The rational -/

theorem Ab.toNr {n M m : ℕ} {X : Binary64} {x b : ℝ} (h : Ab n X x b) (hb : b ≤ M * x) (hx : 0 ≤ x) (hm : n * M ≤ m) : Nr m X x := by
  refine ⟨h.1, (abs_of_nonneg hx).le, h.2.2.trans ?_⟩
  have : ((n * M : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at this
  have k := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have k2 := mul_le_mul_of_nonneg_right this hx
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [k, k2]) (by positivity)

theorem rat_near {F : RatP} {r : BitVec 32} {c : Cut} (h : rowOK F r = true) (hs : F.sq 20000 c = true) {S W : Binary64} {x v : ℝ} {kx kv n : ℕ}
    (hX : Ab kx (S * tbF r 0 + tbF r 1) x 1) (hV : Ab kv (W * tbF r 2 + tbF r 3) v 1) (h1 : 8 * (kx + 1) ≤ 2 ^ 12) (h2 : 8 * (kv + 1) ≤ 2 ^ 12)
    (hn : estC 3 (estC 3 0 kv) kx = n) (h3 : n ≤ 200) (N0 : 1 / 2 ^ 300 ≤ F.num x v / F.den x v ∧ F.num x v / F.den x v ≤ 2 ^ 300) :
    Nr (n * 20000 + n * 20000 + 1) (ratF S W r) (F.num x v / F.den x v) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨b1, b2⟩ := RatP.of_sq hs hX.2.1 hV.2.1
  have s0 : (0 : ℝ) < 2 ^ F.s := by positivity
  have px := pw_sqs 3 hX (by norm_num) le_rfl (by norm_num) (by omega)
  have e1 := est_near _ x 1 (estC 3 0 kv) 11 kx _ _ _ (by simp [nW, nIx]) (by simp [nW, nIx, sqs]) (by simp only [sqs, List.length]; rw [hn]; omega)
    (by simp [sqs]) (al_rows hV h2 a1 (by simp [nW, nIx])) px
  have e2 := est_near _ x 1 (estC 3 0 kv) 11 kx _ _ _ (by simp [dW, dIx]) (by simp [dW, dIx, sqs]) (by simp only [sqs, List.length]; rw [hn]; omega)
    (by simp [sqs]) (al_rows hV h2 a2 (by simp [dW, dIx, d0Ix])) px
  have n1 : pr ((nW r).map fun l => pv (l.map dq) v) x = F.num x v := by
    rw [RatP.num, ← ev_qs, a3, List.map_map]; rfl
  have n2 : pr ((nW r).map fun l => ((pabs (l.map dq) 1 : ℚ) : ℝ)) 1 = pn F.N / 2 ^ F.s := by
    rw [← pn_qs, a3, List.map_map]; rfl
  have d1 : pr ((dW r).map fun l => pv (l.map dq) v) x = F.den x v := by
    rw [RatP.den, ← ev_qs, a4, List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, pv]; rw [pr_pad]; rfl
  have d2 : pr ((dW r).map fun l => ((pabs (l.map dq) 1 : ℚ) : ℝ)) 1 = pn F.D / 2 ^ F.s := by
    rw [← pn_qs, a4, List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, pabs, Rat.cast_zero]; rw [pr_pad]; rfl
  rw [n1, n2] at e1
  rw [d1, d2] at e2
  simp only [sqs, List.length] at e1 e2
  rw [hn] at e1 e2
  have p : ∀ {P : Poly}, (pn P : ℝ) ≤ (20000 : ℕ) * ev P x v → (pn P / 2 ^ F.s : ℝ) ≤ (20000 : ℕ) * (ev P x v / 2 ^ F.s) := fun h => by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h s0.le
  have c1 := p b1
  have c2 := p b2
  have q1 : 0 ≤ F.num x v := by
    have : (0 : ℝ) ≤ pn F.N / 2 ^ F.s := by positivity
    rw [RatP.num]; push_cast at c1; linarith only [c1, this]
  have q2 : 0 ≤ F.den x v := by
    have : (0 : ℝ) ≤ pn F.D / 2 ^ F.s := by positivity
    rw [RatP.den]; push_cast at c2; linarith only [c2, this]
  have q3 : 0 < F.den x v := by
    rcases q2.lt_or_eq with h | h
    · exact h
    · have := N0.1; rw [← h, div_zero] at this; exact absurd this (not_le.2 (by positivity))
  have r1 := Ab.toNr e1 c1 q1 le_rfl
  have r2 := Ab.toNr e2 c2 q2 le_rfl
  have := r1.div r2 q3 (mid_of (n := 300) (by norm_num) N0.1 N0.2) (by omega)
  exact this

/-! ## Bounds, and the arguments -/

theorem rv_le (v : ℝ) (hv : |v| ≤ 1) : ∀ l : Row, |rv l v| ≤ rn l
  | [] => by simp [rv, rn]
  | c :: l => by
    have ih := rv_le v hv l
    simp only [rv, rn]
    have h1 := abs_add_le (c : ℝ) (v * rv l v)
    have h2 := mul_le_mul hv ih (abs_nonneg _) one_pos.le
    rw [abs_mul] at h1
    have hc : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast [hc]; linarith only [h1, h2]

theorem ev_le (x v : ℝ) (hx : |x| ≤ 1) (hv : |v| ≤ 1) : ∀ P : Poly, |ev P x v| ≤ pn P
  | [] => by simp [ev, pn]
  | l :: P => by
    have ih := ev_le x v hx hv P
    simp only [ev, pn]
    have h1 := abs_add_le (rv l v) (x * ev P x v)
    have h2 := mul_le_mul hx ih (abs_nonneg _) one_pos.le
    rw [abs_mul] at h1
    push_cast; linarith only [h1, h2, rv_le v hv l]

/-- The sums of the coefficients are between 1 and `2^10`. -/
def rowB (F : RatP) : Bool :=
  decide (2 ^ F.s ≤ pn F.N) && decide (pn F.N ≤ 2 ^ 10 * 2 ^ F.s) && decide (2 ^ F.s ≤ pn F.D) && decide (pn F.D ≤ 2 ^ 10 * 2 ^ F.s)

theorem nd_range {F : RatP} {c : Cut} (hb : rowB F = true) (hs : F.sq 20000 c = true) {x v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) :
    (1 / 20000 ≤ F.num x v ∧ F.num x v ≤ 2 ^ 10) ∧ 1 / 20000 ≤ F.den x v ∧ F.den x v ≤ 2 ^ 10 := by
  simp only [rowB, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  obtain ⟨b1, b2⟩ := RatP.of_sq hs hx hv
  have s0 : (0 : ℝ) < 2 ^ F.s := by positivity
  have key : ∀ P : Poly, 2 ^ F.s ≤ pn P → pn P ≤ 2 ^ 10 * 2 ^ F.s → (pn P : ℝ) ≤ (20000 : ℕ) * ev P x v →
      1 / 20000 ≤ ev P x v / 2 ^ F.s ∧ ev P x v / 2 ^ F.s ≤ 2 ^ 10 := fun P k1 k2 k3 => by
    have k1' : (2 ^ F.s : ℝ) ≤ pn P := by exact_mod_cast k1
    have k2' : (pn P : ℝ) ≤ 2 ^ 10 * 2 ^ F.s := by exact_mod_cast k2
    have k4 := (abs_le.1 (ev_le x v hx hv P)).2
    push_cast at k3
    exact ⟨by rw [le_div_iff₀ s0]; linarith only [k1', k3], by rw [div_le_iff₀ s0]; linarith only [k2', k4]⟩
  exact ⟨key _ h1 h2 b1, key _ h3 h4 b2⟩

/-- `rat_near` with the bounds of `N/D` from the row. -/
theorem rat_nr {F : RatP} {r : BitVec 32} {c : Cut} (h : rowOK F r = true) (hb : rowB F = true) (hs : F.sq 20000 c = true) {S W : Binary64}
    {x v : ℝ} {kx kv n : ℕ} (hX : Ab kx (S * tbF r 0 + tbF r 1) x 1) (hV : Ab kv (W * tbF r 2 + tbF r 3) v 1) (h1 : 8 * (kx + 1) ≤ 2 ^ 12)
    (h2 : 8 * (kv + 1) ≤ 2 ^ 12) (hn : estC 3 (estC 3 0 kv) kx = n) (h3 : n ≤ 200) :
    Nr (n * 20000 + n * 20000 + 1) (ratF S W r) (F.num x v / F.den x v) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := nd_range hb hs hX.2.1 hV.2.1
  have d0 : 0 < F.den x v := by linarith only [a3]
  refine rat_near h hs hX hV h1 h2 hn h3 ⟨?_, ?_⟩
  · rw [le_div_iff₀ d0]
    have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 30 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have k := mul_le_mul this a4 d0.le (by positivity)
    norm_num at k a1 ⊢; linarith only [k, a1]
  · rw [div_le_iff₀ d0]
    have : (2 : ℝ) ^ 30 ≤ 2 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have k := mul_le_mul this a3 (by positivity) (by positivity)
    norm_num at k a2 ⊢; linarith only [k, a2]

/-- The scalings of a row. -/
theorem row_scal {F : RatP} {r : BitVec 32} (h : rowOK F r = true) :
    (Fin64 (tbF r 0) ∧ val (tbF r 0) = F.C0 / 2 ^ F.h) ∧ (Fin64 (tbF r 1) ∧ val (tbF r 1) = F.C1 / 2 ^ F.h) ∧
    (Fin64 (tbF r 2) ∧ val (tbF r 2) = F.E0 / 2 ^ F.h) ∧ (Fin64 (tbF r 3) ∧ val (tbF r 3) = F.E1 / 2 ^ F.h) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil] at h
  obtain ⟨⟨⟨⟨⟨-, d0, d1, d2, d3, -⟩, e0⟩, e1⟩, e2⟩, e3⟩ := h
  have key : ∀ {k : ℕ} {C : ℤ}, decodes (tw r k) (dq (tw r k)) = true → dq (tw r k) * 2 ^ F.h = C →
      Fin64 (tbF r k) ∧ val (tbF r k) = C / 2 ^ F.h := fun {k C} hd e => by
    obtain ⟨f, v⟩ := of_decodes hd
    refine ⟨f, ?_⟩
    rw [tbF_tw, v, eq_div_iff (by positivity)]; exact_mod_cast e
  exact ⟨key d0 e0, key d1 e1, key d2 e2, key d3 e3⟩

/-- `S·C + D` for a sum within `[-1, 1]`. -/
theorem aff_ab {S C D : Binary64} {s : ℝ} {B : ℕ} (fS : Fin64 S) (fC : Fin64 C) (fD : Fin64 D) (h : |val S * val C| ≤ B) (hB : B ≤ 2 ^ 8)
    (hs : val S * val C + val D = s) (h1 : |s| ≤ 1) : Ab (B + 1) (S * C + D) s 1 := by
  have hB' : (B : ℝ) ≤ 2 ^ 8 := by exact_mod_cast hB
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f1, e1⟩ := mul_r fS fC (by linarith only [h, hB', big])
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨a3, a4⟩ := abs_le.1 h1
  have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have e2 : |val (S * C) + val D| ≤ 1 + 1 / 2 ^ 40 := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, hs, h, hB', sm, b0]
  obtain ⟨f2, e3⟩ := add_r f1 fD (by linarith only [e2, big])
  obtain ⟨a5, a6⟩ := abs_le.1 e3
  refine ⟨f2, h1, ?_⟩
  push_cast
  rw [abs_le]; constructor <;> linarith only [a1, a2, a5, a6, hs, h, hB', sm, b0, e2]

end Mathri.Special.GammaIncInv.F32
