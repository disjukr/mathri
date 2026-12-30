/-
Lommel's polynomials as `B.chorn` computes them from the words of `ProgData.Lommel`: `pol_ok`, an error below `2^-70` in a polynomial that
stays below `2^22`.
-/
module

public import Mathri.Special.BesselN.F64.LomErr
public import Mathri.Special.BesselN.F64.LomCell
import Mathri.F64.Ops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Poly
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-! ## The error -/

/-- Bounds `m/2^20` of the partial sums for `1/x ≤ 16/X`, the last at most `M/2^20`. -/
def chOK (X M : ℕ) : ℕ → List ℤ → Bool
  | m, [] => decide (m ≤ M)
  | m, c :: l => decide (m ≤ 2 ^ 80) && decide (c.natAbs ≤ 2 ^ 60) && chOK X M (c.natAbs * 2 ^ 20 + 256 * m / X ^ 2 + m / 2 ^ 30 + c.natAbs / 2 ^ 10 + 4) l

/-- The value of the scheme. -/
noncomputable def chV (τ : ℝ) : ℝ → List ℤ → ℝ
  | v, [] => v
  | v, c :: l => chV τ (c + τ * v) l

theorem chD_ok (b : Bool) {X M : ℕ} {t : Binary64 × Binary64} {τ : ℝ} (X0 : 0 < X) (hT : 256 / (X : ℝ) ^ 2 ≤ 21 / 16) (hτ : |τ| ≤ 256 / (X : ℝ) ^ 2)
    (ht : Pb t τ (256 / (X : ℝ) ^ 2 * (1 + 1 / 2 ^ 51)) (256 / (X : ℝ) ^ 2 / 2 ^ 52) (256 / (X : ℝ) ^ 2 / 2 ^ 98)) :
    ∀ {l : List Binary64} {z : List ℤ}, List.Forall₂ (fun c z => Fin64 c ∧ val c = ((z : ℤ) : ℝ)) l z → ∀ {h : Binary64} {e : Option Binary64} {V : ℝ} {m k : ℕ},
      ChB h e V ((m : ℝ) / 2 ^ 20) (5 * k) (8 * k) → k + l.length ≤ 7 → chOK X M m z = true → M ≤ 2 ^ 42 →
      Pb (chD b t l h e) (chV τ V z) (|chV τ V z| + |chV τ V z| / 2 ^ 53 + 1 / 2 ^ 70) (|chV τ V z| / 2 ^ 53 + 1 / 2 ^ 70) (1 / 2 ^ 70) ∧ |chV τ V z| ≤ 2 ^ 23
  | [], _, .nil, h, e, V, m, k, H, hk, ho, hM => by
    rw [chOK, decide_eq_true_eq] at ho
    have mM : (m : ℝ) ≤ 2 ^ 42 := by exact_mod_cast ho.trans hM
    have k7 : (k : ℝ) ≤ 7 := by exact_mod_cast (by simpa using hk : k ≤ 7)
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have km : (k : ℝ) * m ≤ 7 * 2 ^ 42 := mul_le_mul k7 mM m0 (by norm_num)
    have q1 : |val (e.getD (word 0))| ≤ 35 / 2 ^ 31 := H.le.trans (by linarith only [km])
    have q2 : |val h + val (e.getD (word 0)) - V| ≤ 7 / 2 ^ 75 := H.d.trans (by linarith only [km])
    have fe : Fin64 (e.getD (word 0)) := by
      cases e with
      | none => exact w0_ok.1
      | some e => exact H.fe e rfl
    have s := tri2 q2 (le_refl |V|)
    rw [sub_add_cancel] at s
    have V0 := abs_nonneg V
    have T : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 80 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 := by constructor <;> norm_num
    have w := (fast_err2 H.fh fe (H.lh.trans (by linarith only [mM, show (2 : ℝ) ^ 42 ≤ 2 ^ 900 by norm_num, m0])) q1 (by norm_num) s).near q2
    have V1 : |V| ≤ 2 ^ 23 := by
      have := tri3 H.lh q1 (ng q2)
      rw [show val h + val (e.getD (word 0)) + -(val h + val (e.getD (word 0)) - V) = V by ring] at this
      linarith only [this, mM]
    rw [chV]
    exact ⟨w.mono (by linarith only [V1, T.2]) (by linarith only [V1, V0, T.1]) (by linarith only [V1, T.1]), V1⟩
  | a :: l, c :: z, .cons hc hl, h, e, V, m, k, H, hk, ho, hM => by
    simp only [chOK, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨o1, o2⟩, o3⟩ := ho
    rw [List.length_cons] at hk
    have k6 : (k : ℝ) ≤ 6 := by exact_mod_cast (by omega : k ≤ 6)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have m1 : (m : ℝ) ≤ 2 ^ 80 := by exact_mod_cast o1
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have ca : |val a| = (c.natAbs : ℝ) := by rw [hc.2, Nat.cast_natAbs, Int.cast_abs]
    have c1 : (c.natAbs : ℝ) ≤ 2 ^ 60 := by exact_mod_cast o2
    have c0 : (0 : ℝ) ≤ c.natAbs := Nat.cast_nonneg _
    have s := H.step b hc.1 ht hτ hT (by linarith only [m1]) (by rw [ca]; linarith only [c1]) (by linarith only [k0]) (by linarith only [k6]) (by linarith only [k0])
    set m' := c.natAbs * 2 ^ 20 + 256 * m / X ^ 2 + m / 2 ^ 30 + c.natAbs / 2 ^ 10 + 4 with hm'
    have g : chA (256 / (X : ℝ) ^ 2) (val a) ((m : ℝ) / 2 ^ 20) ≤ (m' : ℝ) / 2 ^ 20 := by
      have d1 : 256 / (X : ℝ) ^ 2 * m ≤ ((256 * m / X ^ 2 : ℕ) : ℝ) + 1 := by
        have := (Nat.lt_floor_add_one ((256 * m : ℕ) / (X ^ 2 : ℕ) : ℝ)).le
        rw [Nat.floor_div_eq_div] at this
        refine le_trans (le_of_eq ?_) this
        push_cast; ring
      have d2 : (m : ℝ) / 2 ^ 30 ≤ ((m / 2 ^ 30 : ℕ) : ℝ) + 1 := by
        have := (Nat.lt_floor_add_one ((m : ℕ) / (2 ^ 30 : ℕ) : ℝ)).le
        rw [Nat.floor_div_eq_div] at this
        exact_mod_cast this
      have d3 : (c.natAbs : ℝ) / 2 ^ 10 ≤ ((c.natAbs / 2 ^ 10 : ℕ) : ℝ) + 1 := by
        have := (Nat.lt_floor_add_one ((c.natAbs : ℕ) / (2 ^ 10 : ℕ) : ℝ)).le
        rw [Nat.floor_div_eq_div] at this
        exact_mod_cast this
      have d4 : 256 / (X : ℝ) ^ 2 * m ≤ 21 / 16 * m := mul_le_mul_of_nonneg_right hT m0
      have e : (m' : ℝ) = c.natAbs * 2 ^ 20 + ((256 * m / X ^ 2 : ℕ) : ℝ) + ((m / 2 ^ 30 : ℕ) : ℝ) + ((c.natAbs / 2 ^ 10 : ℕ) : ℝ) + 4 := by
        rw [hm']; push_cast; ring
      have d5 : 256 / (X : ℝ) ^ 2 * ((m : ℝ) / 2 ^ 20) = 256 / (X : ℝ) ^ 2 * m / 2 ^ 20 := by ring
      rw [chA, ca, e, d5]
      linarith only [d1, d2, d3, d4, c0, m0, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 20 by norm_num]
    have A0 := (abs_nonneg _).trans s.lh
    have kA := mul_le_mul_of_nonneg_left g k0
    have s' : ChB _ _ (c + τ * V) ((m' : ℝ) / 2 ^ 20) (5 * (k + 1 : ℕ)) (8 * (k + 1 : ℕ)) :=
      ⟨s.fh, s.lh.trans g, s.fe, s.le.trans (by push_cast; linarith only [kA, g]), by
        rw [← hc.2]; exact s.d.trans (by push_cast; linarith only [kA, g])⟩
    exact chD_ok b X0 hT hτ ht hl s' (by omega) o3 hM

/-- From the coefficients `z` and their words. -/
theorem polD_ok (b : Bool) {X M : ℕ} {t : Binary64 × Binary64} {τ : ℝ} (X0 : 0 < X) (hT : 256 / (X : ℝ) ^ 2 ≤ 21 / 16) (hτ : |τ| ≤ 256 / (X : ℝ) ^ 2)
    (ht : Pb t τ (256 / (X : ℝ) ^ 2 * (1 + 1 / 2 ^ 51)) (256 / (X : ℝ) ^ 2 / 2 ^ 52) (256 / (X : ℝ) ^ 2 / 2 ^ 98))
    {c : Fin 8 → Binary64} {z : Fin 8 → ℤ} (hc : ∀ i, Fin64 (c i) ∧ val (c i) = z i)
    (ho : chOK X M ((z 7).natAbs * 2 ^ 20) [z 6, z 5, z 4, z 3, z 2, z 1, z 0] = true) (hM : M ≤ 2 ^ 42) :
    Pb (polD b (List.ofFn c) t) (ev (List.ofFn z) τ) (|ev (List.ofFn z) τ| + |ev (List.ofFn z) τ| / 2 ^ 53 + 1 / 2 ^ 70)
      (|ev (List.ofFn z) τ| / 2 ^ 53 + 1 / 2 ^ 70) (1 / 2 ^ 70) ∧ |ev (List.ofFn z) τ| ≤ 2 ^ 23 := by
  have H : ChB (c 7) none (z 7) ((((z 7).natAbs * 2 ^ 20 : ℕ) : ℝ) / 2 ^ 20) (5 * (0 : ℕ)) (8 * (0 : ℕ)) := by
    have e : (((z 7).natAbs * 2 ^ 20 : ℕ) : ℝ) / 2 ^ 20 = |((z 7 : ℤ) : ℝ)| := by rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]; push_cast; ring
    refine ⟨(hc 7).1, by rw [(hc 7).2, e], fun v hv => by simp at hv, ?_, ?_⟩
    · rw [Option.getD_none, w0_ok.2]; simp
    · rw [Option.getD_none, w0_ok.2, (hc 7).2]; simp
  have := chD_ok b X0 hT hτ ht (l := [c 6, c 5, c 4, c 3, c 2, c 1, c 0]) (z := [z 6, z 5, z 4, z 3, z 2, z 1, z 0])
    (.cons (hc 6) (.cons (hc 5) (.cons (hc 4) (.cons (hc 3) (.cons (hc 2) (.cons (hc 1) (.cons (hc 0) .nil))))))) H (by simp) ho hM
  have e : chV τ (z 7) [z 6, z 5, z 4, z 3, z 2, z 1, z 0] = ev (List.ofFn z) τ := by
    simp only [chV, List.ofFn_succ, List.ofFn_zero, ev]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    simp only [show (Fin.succ 2 : Fin 8) = 3 from rfl, show (Fin.succ (Fin.succ 2) : Fin 8) = 4 from rfl]
    ring_nf; rfl
  rw [e] at this
  have l : List.ofFn c = [c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7] := rfl
  rw [l]; exact this

/-! ## The words -/

/-- The coefficients of the parity `o` of `p`. -/
def par (o : ℕ) (p : List ℤ) (k : Fin 8) : ℤ := p.getD (2 * k + o) 0

/-- Zeros between the coefficients. -/
def ilv (o : ℕ) : List ℤ → List ℤ
  | [] => []
  | z :: l => (if o = 0 then z :: 0 :: ilv o l else 0 :: z :: ilv o l)

theorem ev_ilv {o : ℕ} (ho : o < 2) (r : ℝ) : ∀ l : List ℤ, ev (ilv o l) r = r ^ o * ev l (r ^ 2)
  | [] => by simp [ilv, ev]
  | z :: l => by
    rw [ilv]
    interval_cases o
    · rw [ite_eq_left rfl, ev, ev, ev_ilv ho r l, ev]; push_cast; ring
    · rw [ite_eq_right one_ne_zero, ev, ev, ev_ilv ho r l, ev]; push_cast; ring

theorem ev_zeros (r : ℝ) (k : ℕ) : ∀ l : List ℤ, ev (l ++ List.replicate k 0) r = ev l r
  | [] => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.nil_append] at ih ⊢
      have e : ev (0 :: List.replicate k 0) r = ((0 : ℤ) : ℝ) + r * ev (List.replicate k 0) r := rfl
      rw [List.replicate_succ, e, ih]; simp [ev]
  | z :: l => by rw [List.cons_append, ev, ev, ev_zeros r k l]

/-- The word `k` of the row of the order `n`. -/
def lomWd (n k : ℕ) : ℕ := (ProgData.Lommel.getD ((((BitVec.ofNat 32 n - 2#32) <<< 4) + BitVec.ofNat 32 k).toNat % ProgData.Lommel.length) 0).toNat

/-- The parity of the powers in `P`; `Q` has the other. -/
def loO (n : ℕ) : ℕ := (n + 1) % 2

/-- What is checked of an order: the words, the parities and the bound of the partial sums. -/
def lomOK (n : ℕ) : Bool :=
  (List.finRange 8).all (fun k => decodes (lomWd n k) (par (loO n) (lomP n) k) && decodes (lomWd n (8 + k)) (par (1 - loO n) (lomQ n) k)) &&
  decide (lomP n ++ List.replicate (16 - (lomP n).length) 0 = ilv (loO n) (List.ofFn (par (loO n) (lomP n)))) &&
  decide (lomQ n ++ List.replicate (16 - (lomQ n).length) 0 = ilv (1 - loO n) (List.ofFn (par (1 - loO n) (lomQ n)))) &&
  decide (14 ≤ XY n) && decide (XY n ≤ XJ n) &&
  forceB' (par (loO n) (lomP n)) (XY n) && forceB' (par (1 - loO n) (lomQ n)) (XY n)
where
  forceB' (z : Fin 8 → ℤ) (X : ℕ) : Bool := chOK X (2 ^ 42) ((z 7).natAbs * 2 ^ 20) [z 6, z 5, z 4, z 3, z 2, z 1, z 0]

theorem lom_ok : ∀ n < 16, 2 ≤ n → lomOK n = true := by decide +kernel

/-- **The polynomials of the order `n`** at `r = 1/x`. -/
theorem pol_ok (b : Bool) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 16 / (XY n : ℝ)) {t : Binary64 × Binary64}
    (ht : Pb t (r ^ 2) (r ^ 2 * (1 + 1 / 2 ^ 51)) (r ^ 2 / 2 ^ 52) (r ^ 2 / 2 ^ 98)) :
    ∃ P Q : ℝ, ev (lomP n) r = r ^ loO n * P ∧ ev (lomQ n) r = r ^ (1 - loO n) * Q ∧ |P| ≤ 2 ^ 23 ∧ |Q| ≤ 2 ^ 23 ∧
      Pb (polD b (List.ofFn fun k : Fin 8 => word (lomWd n k)) t) P (|P| + |P| / 2 ^ 53 + 1 / 2 ^ 70) (|P| / 2 ^ 53 + 1 / 2 ^ 70) (1 / 2 ^ 70) ∧
      Pb (polD b (List.ofFn fun k : Fin 8 => word (lomWd n (8 + k))) t) Q (|Q| + |Q| / 2 ^ 53 + 1 / 2 ^ 70) (|Q| / 2 ^ 53 + 1 / 2 ^ 70) (1 / 2 ^ 70) := by
  have H := lom_ok n (by omega) h2
  simp only [lomOK, lomOK.forceB', Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨w, e1⟩, e2⟩, x14⟩, -⟩, o1⟩, o2⟩ := H
  have X14 : (14 : ℝ) ≤ XY n := by exact_mod_cast x14
  have X0 : (0 : ℝ) < XY n := by linarith only [X14]
  have hT : 256 / (XY n : ℝ) ^ 2 ≤ 21 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul X14 X14 (by norm_num) X0.le
    rw [pow_two]; linarith only [this]
  have rT : r ^ 2 ≤ 256 / (XY n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ r0.le r1 2
    rwa [div_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at this
  have r20 : 0 ≤ r ^ 2 := by positivity
  have ht' := ht.mono (H' := 256 / (XY n : ℝ) ^ 2 * (1 + 1 / 2 ^ 51)) (L' := 256 / (XY n : ℝ) ^ 2 / 2 ^ 52) (e' := 256 / (XY n : ℝ) ^ 2 / 2 ^ 98)
    (by linarith only [rT]) (by linarith only [rT]) (by linarith only [rT])
  have hτ : |r ^ 2| ≤ 256 / (XY n : ℝ) ^ 2 := by rwa [abs_of_nonneg r20]
  have p1 := polD_ok b (c := fun k : Fin 8 => word (lomWd n k)) (by omega) hT hτ ht' (fun k => by
    have := of_decodes (w k (List.mem_finRange k)).1; exact ⟨this.1, by rw [show word (lomWd n k) = _ from rfl]; rw [this.2]; norm_cast⟩) o1 le_rfl
  have p2 := polD_ok b (c := fun k : Fin 8 => word (lomWd n (8 + k))) (by omega) hT hτ ht' (fun k => by
    have := of_decodes (w k (List.mem_finRange k)).2; exact ⟨this.1, by rw [show word (lomWd n (8 + k)) = _ from rfl]; rw [this.2]; norm_cast⟩) o2 le_rfl
  have l2 : loO n < 2 := Nat.mod_lt _ (by norm_num)
  refine ⟨_, _, ?_, ?_, p1.2, p2.2, p1.1, p2.1⟩
  · rw [← ev_ilv l2, ← e1, ev_zeros]
  · rw [← ev_ilv (by omega), ← e2, ev_zeros]

end Mathri.Special.BesselN.F64
