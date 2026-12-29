/-
The certificate of the residual of the oscillating form (`Res`) on `u ≤ 343/2000`, `g ≤ 1/5`: with `x`, `y` in `[0, 1]` the ratios to these, and `lin`
the allowance `K·(u + g)` in its scale, at most `C`, `|C - lin ± z| ≤ C` says `|z| ≤ lin` (`oM`, `res_of`).
-/
module

public import Mathri.Special.BesselN.OscRes
public import Mathri.Special.BesselN.OscErr
public import Mathri.Special.BesselJV.BoxAbs
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN

/-- `C - lin + σ·z`, rows of `m` entries. -/
def oM (m : ℕ) (K σ s : ℤ) (P Q : List (List ℤ)) : List (List ℤ) :=
  force2 (zM 343 400 2000 s P Q) fun Z => (ad2 σ [[2972 * K, -1600 * K], [-1372 * K]] Z).map (pad m)

/-- `|p| ≤ r` for `b` in `[l, h]/15`, every `a`. -/
def Strip (r : ℕ) (M : List (List ℤ)) (l h : ℤ) : Prop := ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → (l : ℝ) ≤ 15 * b → 15 * b ≤ h → |ev2 a b M| ≤ r

theorem Strip.of {m r : ℕ} {E : List ℤ} {M : List (List ℤ)} {l h : ℤ} (k : bxOK m 15 E r M l h = true) (w : l < h) : Strip r M l h :=
  fun _ _ a0 a1 b0 b1 => bxOK_spec k (by norm_num) w a0 a1 (by push_cast; exact b0) (by push_cast; exact b1)

theorem Strip.join {r : ℕ} {M : List (List ℤ)} {l m h : ℤ} (p : Strip r M l m) (q : Strip r M m h) : Strip r M l h := fun a b a0 a1 b0 b1 =>
  (le_total (15 * b) m).elim (fun k => p a b a0 a1 b0 k) fun k => q a b a0 a1 k b1

theorem res_of {m K : ℕ} {P Q : List (List ℤ)} (h1 : Strip (2972 * K) (oM m K 1 2 P Q) 0 15) (h2 : Strip (2972 * K) (oM m K (-1) 2 P Q) 0 15)
    (h3 : Strip (2972 * K) (oM m K 1 (-2) Q P) 0 15) (h4 : Strip (2972 * K) (oM m K (-1) (-2) Q P) 0 15) :
    Res (K / 2 ^ 50) (343 / 2000) (1 / 5) (polM (2000 / 343) 5 0 P) (polM (2000 / 343) 5 0 Q) := by
  intro u g u0 u1 g0 g1
  have key : ∀ (s : ℤ) (P Q : List (List ℤ)), Strip (2972 * K) (oM m K 1 s P Q) 0 15 → Strip (2972 * K) (oM m K (-1) s P Q) 0 15 →
      |rs s (polM (2000 / 343) 5 0 P) (polM (2000 / 343) 5 0 Q) u g| ≤ K / 2 ^ 50 * (u + g) := fun s P Q p n => by
    have z := zM_ev (α := 2000 / 343) (β := 5) (cu := 343) (cg := 400) (X := 2000) (by norm_num) (by norm_num) s P Q u g
    push_cast at z
    have p := p (2000 / 343 * u) (5 * g) (by positivity) (by linarith only [u1]) (by push_cast; linarith only [g0]) (by push_cast; linarith only [g1])
    have n := n (2000 / 343 * u) (5 * g) (by positivity) (by linarith only [u1]) (by push_cast; linarith only [g0]) (by push_cast; linarith only [g1])
    rw [oM, force2_eq, pad2_ev, ad2_ev, z] at p n
    simp only [ev2, ev1] at p n
    push_cast at p n
    rw [abs_le] at p n ⊢
    constructor
    · linarith only [n.2]
    · linarith only [p.2]
  have a := key 2 P Q h1 h2
  have b := key (-2) Q P h3 h4
  push_cast at a b
  exact ⟨a, b⟩

end Mathri.Special.BesselJV
