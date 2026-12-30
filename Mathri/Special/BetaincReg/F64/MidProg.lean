/-
Checks of the program's polynomial `mdR` (`Mathri.Special.BetaincReg.F64.MidFn`) on a box of `t`, `b`, `n`, with its words as exact integers:
`nBox`, that it is within `1/K` of a table of `Mathri.Special.BetaincReg.F64.MidData` relatively, and `lBox`, a slope and a lower bound of its
part `mdM` without `n`.
-/
module

public import Mathri.Special.BetaincReg.F64.MidCheck
public import Mathri.Special.BetaincReg.F64.MidFn
public import Mathri.Special.BetaincReg.F64.Tab.MidZ
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Tab.Mid Tab.MidZ

section
variable {α β : Type} (A : Alg α)

/-- `N^e·Σ_k (F l_k)·(x/N)^k`. -/
def tabN (x : α) (N : ℕ) (F : β → α) : ℕ → List β → α
  | _, [] => A.c 0
  | e, [a] => A.sm (N ^ e : ℕ) (F a)
  | e, a :: l => A.fo (tabN x N F (e - 1) l) fun q => A.add (A.sm (N ^ e : ℕ) (F a)) (A.mul x q)

theorem tabN_re (x : ℝ) {N : ℕ} (hN : 0 < N) (F : β → ℝ) : ∀ (l : List β) (e : ℕ), l.length ≤ e + 1 →
    tabN Alg.re x N F e l = N ^ e * hR (x / N) F l
  | [], e, _ => by simp [tabN, hR, Alg.re]
  | [a], e, _ => by simp [tabN, hR, Alg.re]
  | a :: c :: l, e, h => by
    have h1 : 1 ≤ e := by simp only [List.length_cons] at h; omega
    have := tabN_re x hN F (c :: l) (e - 1) (by simp only [List.length_cons] at h ⊢; omega)
    simp only [tabN, Alg.re] at this ⊢
    rw [this]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel, hR, List.foldr_cons]
    generalize List.foldr (fun a q => F a + x / N * q) 0 l = L
    push_cast; field_simp; ring

/-- The factor of a power of `s1`, times `2^130·64^27`; `u = 64·s2`, `Q = u⁴`. -/
def mdJG (s0 u Q : α) (l : List (List (List ℤ))) : α := tabN A Q (64 ^ 4) (tab A s0 (tabN A u 64 A.c 3)) 6 l

/-- `2^130·64^27·mdR`. -/
def mdG (t B n : α) : α :=
  A.fo (A.add (A.sm 256 t) (A.c (-101))) fun u => A.fo (A.mul u u) fun u2 => A.fo (A.mul u2 u2) fun Q =>
    A.fo (A.add (A.sm 2 B) (A.c (-1))) fun s0 => A.fo (A.add (A.sm 112 n) (A.c (-1))) fun s1 =>
      A.fo (A.add (A.c ((64 ^ 27 : ℕ) * midAZ)) (A.mul u (tabN A u 64 A.c 26 midCZ))) fun f =>
        A.fo (mdJG A s0 u Q (midZ.headD [])) fun g => A.fo (tab A s1 (mdJG A s0 u Q) midZ.tail) fun h =>
          A.add (A.add f (A.mul s0 g)) (A.mul s1 h)
end

/-- The integers are those of the words, and the lengths fit the evaluation. -/
def mdOK : Bool :=
  mdT.map (List.map (List.map (List.map iv))) == midZ && midC.map iv == midCZ && iv (midA.getD 0 0) + iv (midA.getD 1 0) == midAZ &&
    mdT.all (fun l => l.length ≤ 7 && l.all fun c => c.all fun r => r.length ≤ 4 && r.all ivOK) && midC.all ivOK && midC.length ≤ 27 &&
    ivOK (midA.getD 0 0) && ivOK (midA.getD 1 0)

/-- `mdR` is within `1/K` of the table. -/
def nBox (P : List (List (List ℤ))) (K T : ℕ) (b : Bx) : Bool :=
  forceH (hx b) fun t => forceH (hy b) fun B => forceH (hz b) fun n => forceH ((Alg.hp b).sm (64 ^ 27 : ℕ) (t3 (Alg.hp b) n B t P)) fun f =>
    forceH (mdG (Alg.hp b) t B n) fun g => forceH ((Alg.hp b).sub f g) fun d =>
      hnS b T ((Alg.hp b).add f ((Alg.hp b).sm (K : ℕ) d)) && hnS b T ((Alg.hp b).add f ((Alg.hp b).sm (-(K : ℕ)) d))

/-- `2^130·64^27·mdM`. -/
def mdMG {α : Type} (A : Alg α) (t B : α) : α :=
  A.fo (A.add (A.sm 256 t) (A.c (-101))) fun u => A.fo (A.mul u u) fun u2 => A.fo (A.mul u2 u2) fun Q =>
    A.fo (A.add (A.sm 2 B) (A.c (-1))) fun s0 =>
      A.add (A.add (A.c ((64 ^ 27 : ℕ) * midAZ)) (A.mul u (tabN A u 64 A.c 26 midCZ))) (A.mul s0 (mdJG A s0 u Q (midZ.headD [])))

/-- `|∂_t| ≤ L/100` and `lo/1000 ≤ ·` for `mdM`. -/
def lBox (L lo T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun t => forceD (dy b) fun B => forceD (mdMG (Alg.du b) t B) fun g =>
    hnS b T ((Alg.hp b).add ((Alg.hp b).c (L * (2 ^ 130 * 64 ^ 27) : ℕ)) ((Alg.hp b).sm 100 g.d)) &&
      hnS b T ((Alg.hp b).add ((Alg.hp b).c (L * (2 ^ 130 * 64 ^ 27) : ℕ)) ((Alg.hp b).sm (-100) g.d)) &&
        hnS b T ((Alg.hp b).add ((Alg.hp b).c (-(lo * (2 ^ 130 * 64 ^ 27) : ℕ))) ((Alg.hp b).sm 1000 g.v))

end Mathri.Special.BetaincReg.F64
