/-
`Mathri.Special.GammaInc.Kern2` for programs with full TwoSums (`Mathri.Special.GammaInc.Two`): the checks `rndTOK` of the rounding errors and
`polyTOK` of the polynomial, and what they give together (`kernT_near`).
-/
module

public import Mathri.Special.GammaInc.Kern2
public import Mathri.Special.GammaInc.Two
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc.Cheb

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `π_n` as a value. -/
def syA (n : ℕ) : Sy := ⟨0, [], atom n⟩

theorem syA_val {s y : ℝ} {π : ℕ → ℝ} (n : ℕ) : (syA n).val s y π = π n := by simp [syA, Sy.val, ev, dot_atom]

/-- `symRun` with TwoSums, whose values but the last are unknowns. -/
def symRunT : ℕ → List SL.Stp → List Sy → Option (List Sy)
  | _, [], as => some as
  | n, .one o :: os, as => do symRunT (n + 1) os ((← opSy n as o) ++ as)
  | n, .two a b :: os, as => do
    symRunT (n + 5) os (((← argSy as a).add (← argSy as b)).add ((syA (n + 4)).sc (-1)) :: syA n :: syA (n + 1) :: syA (n + 2) :: syA (n + 3) :: syA (n + 4) :: as)

theorem symRunT_val {s y : ℝ} {π : ℕ → ℝ} : ∀ (os : List SL.Stp) (n : ℕ) {as rs : List Sy} (ps : List ℝ) {Xs : List ℝ}, (∀ m, ps.getD m 0 = π (n + m)) →
    Sys s y π as Xs → symRunT n os as = some rs → Sys s y π rs (SL.irunTG os ps Xs)
  | [], n, as, rs, ps, Xs, _, h, hr => by obtain rfl := Option.some.inj hr; exact h
  | .one o :: os, n, as, rs, ps, Xs, hp, h, hr => by
    simp only [symRunT, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨r, h1, h2⟩ := hr
    have e : ps.headD 0 = π n := by have := hp 0; cases ps <;> simpa using this
    refine symRunT_val os (n + 1) ps.tail (fun m => ?_) ?_ h2
    · have := hp (m + 1)
      rw [show n + 1 + m = n + (m + 1) by omega, ← this]
      cases ps <;> simp
    · rw [e]; exact List.rel_append (opSy_val h h1) h
  | .two a b :: os, n, as, rs, ps, Xs, hp, h, hr => by
    simp only [symRunT, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨u, h1, w, h2, h3⟩ := hr
    refine symRunT_val os (n + 5) (ps.drop 5) (fun m => ?_) ?_ h3
    · rw [show n + 5 + m = n + (5 + m) by omega, ← hp (5 + m)]; simp [List.getD_eq_getElem?_getD]
    · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ h)))))
      · rw [Sy.val_add, Sy.val_add, Sy.val_sc, syA_val, argSy_val h h1, argSy_val h h2, hp 4]; push_cast; ring
      · rw [syA_val]; exact hp 0
      · rw [syA_val]; exact hp 1
      · rw [syA_val]; exact hp 2
      · rw [syA_val]; exact hp 3
      · rw [syA_val]; exact hp 4

/-- `polyOK` with TwoSums. -/
def polyTOK (os : List SL.Stp) (is : List Sy) (co : List ℕ) (i j : ℕ) (K : Sb) (k : ℕ) (q : Poly) (e : ℕ) : Bool :=
  match cosy co with
  | none => false
  | some as => match symRunT 0 os (is ++ as) with
    | none => false
    | some rs => match rs[i]?, rs[j]? with
      | some a, some b => let c := a.add b; c.L.all (· == 0) && nearOK K.A K.B K.E K.a K.b K.D K.n K.m c.k k c.P q e
      | _, _ => false

theorem polyTOK_near {os : List SL.Stp} {is : List Sy} {co : List ℕ} {i j k : ℕ} {K : Sb} {q : Poly} {e : ℕ} (H : polyTOK os is co i j K k q e = true) {t z : ℝ}
    (ht : |t| ≤ 2) (hz : |z| ≤ 2) (xs : List Binary64) {Is : List ℝ} (hi : ∀ π, Sys ((K.A + K.B * t) / K.E) ((K.a + K.b * z) / K.D) π is Is) :
    let Xs := Is ++ co.map fun w => val (SL.word w)
    |(SL.irunT os xs Xs).getD i 0 + (SL.irunT os xs Xs).getD j 0 - ev q t z / 2 ^ k| ≤ (e : ℝ) / 2 ^ 90 := by
  intro Xs
  obtain ⟨ps, he⟩ := SL.irunT_eq os xs Xs
  rw [he]
  unfold polyTOK at H
  split at H
  · exact absurd H (by simp)
  rename_i as has
  split at H
  · exact absurd H (by simp)
  rename_i rs hr
  split at H
  · rename_i a b ha hb
    have h0 : Sys ((K.A + K.B * t) / K.E) ((K.a + K.b * z) / K.D) (fun m => ps.getD m 0) (is ++ as) Xs :=
      List.rel_append (hi _) (cosy_sys has)
    have R := symRunT_val (π := fun m => ps.getD m 0) os 0 ps (fun m => by rw [zero_add]) h0 hr
    rw [R.get ha, R.get hb, ← Sy.val_add]
    simp only [Bool.and_eq_true] at H
    have d0 : ∀ (L : Row) (π : ℕ → ℝ) (n : ℕ), L.all (· == 0) = true → dot L π n = 0 := fun L => by
      induction L with
      | nil => intros; rfl
      | cons a L ih =>
        intro π n hL
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hL
        simp only [dot, hL.1, ih π (n + 1) hL.2]; simp
    unfold Sy.val
    rw [d0 _ _ _ H.1, add_zero]
    exact poly_near H.2 ht hz
  · exact absurd H (by simp)

/-- `rndOK` with TwoSums. -/
def rndTOK (c : SL.Cfg) (os : List SL.Stp) (vs : List SL.AV) (co : List ℕ) (i j m l m' e : ℕ) : Bool :=
  match coav co with
  | none => false
  | some as => match SL.absRunT c os (vs ++ as) with
    | none => false
    | some rs => match rs[i]?, rs[j]? with
      | some a, some b => a.p == 0 && b.p == 0 && a.e == 0 && decide (a.m ≤ m ∧ l ≤ a.l ∧ b.m + b.e ≤ m' ∧ b.e ≤ e)
      | _, _ => false

theorem rndTOK_spec {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {os : List SL.Stp} {vs : List SL.AV} {co : List ℕ} {i j m l m' e : ℕ}
    (H : rndTOK c os vs co i j m l m' e = true) {ys : List Binary64} {Ys : List ℝ} (hs : SL.Goods ρ vs ys Ys) :
    let xs := ys ++ co.map SL.word
    let Xs := Ys ++ co.map fun w => val (SL.word w)
    let hi := (SL.run (SL.flat os) xs).getD i (SL.word 0)
    let lo := (SL.run (SL.flat os) xs).getD j (SL.word 0)
    Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ (m : ℝ) / 2 ^ 256 ∧ (l : ℝ) / 2 ^ 256 ≤ |val hi| ∧ |val lo| ≤ (m' : ℝ) / 2 ^ 256 ∧
      |val hi + val lo - ((SL.irunT os xs Xs).getD i 0 + (SL.irunT os xs Xs).getD j 0)| ≤ (e : ℝ) / 2 ^ 256 := by
  intro xs Xs hi lo
  unfold rndTOK at H
  split at H
  · exact absurd H (by simp)
  rename_i as has
  split at H
  · exact absurd H (by simp)
  rename_i rs hr
  split at H
  · rename_i a b ha hb
    have g : SL.Goods ρ (vs ++ as) xs Xs := SL.goods_append hs (coav_good has)
    have R := SL.absRunT_good ok os g hr
    obtain ⟨f1, G1⟩ := SL.goods_nth R ha
    obtain ⟨f2, G2⟩ := SL.goods_nth R hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    obtain ⟨⟨⟨p1, p2⟩, e1⟩, h1, h2, h3, h4⟩ := H
    obtain ⟨m1, l1, r1, -⟩ := G1
    obtain ⟨m2, l2, r2, -⟩ := G2
    rw [p1, pow_zero, mul_one, SL.S_eq] at m1 l1 r1
    rw [p2, pow_zero, mul_one, SL.S_eq] at m2 r2
    have T : (0 : ℝ) < 2 ^ 256 := by positivity
    have x1 : val hi = (SL.irunT os xs Xs).getD i 0 := by
      have : |val hi - (SL.irunT os xs Xs).getD i 0| ≤ 0 := by
        refine le_of_mul_le_mul_right (r1.trans ?_) T
        rw [e1]; simp
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
    have h1' : (a.m : ℝ) ≤ m := by exact_mod_cast h1
    have h2' : (l : ℝ) ≤ a.l := by exact_mod_cast h2
    have h3' : (b.m : ℝ) + b.e ≤ m' := by exact_mod_cast h3
    have h4' : (b.e : ℝ) ≤ e := by exact_mod_cast h4
    refine ⟨f1, f2, ?_, ?_, ?_, ?_⟩
    · rw [x1, le_div_iff₀ T]; exact m1.trans h1'
    · rw [x1, div_le_iff₀ T]; exact h2'.trans l1
    · rw [le_div_iff₀ T]
      have t := abs_add_le (val lo - (SL.irunT os xs Xs).getD j 0) ((SL.irunT os xs Xs).getD j 0)
      rw [sub_add_cancel] at t
      have := mul_le_mul_of_nonneg_right t T.le
      rw [add_mul] at this
      change _ ≤ _
      linarith only [this, m2, r2, h3']
    · rw [x1, le_div_iff₀ T, add_sub_add_left_eq_sub]; exact r2.trans h4'
  · exact absurd H (by simp)

/-- **The program's polynomial**, from its arguments to the certified one. -/
theorem kernT_near {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {os : List SL.Stp} {vs : List SL.AV} {co : List ℕ} {i j m l m' e e' k : ℕ} {K : Sb}
    {q : Poly} {is : List Sy} (H : rndTOK c os vs co i j m l m' e = true) (H' : polyTOK os is co i j K k q e' = true) {ys : List Binary64} {Ys : List ℝ} {t z : ℝ}
    (ht : |t| ≤ 2) (hz : |z| ≤ 2) (hs : SL.Goods ρ vs ys Ys) (hi : ∀ π, Sys ((K.A + K.B * t) / K.E) ((K.a + K.b * z) / K.D) π is Ys) :
    let hi := (SL.run (SL.flat os) (ys ++ co.map SL.word)).getD i (SL.word 0)
    let lo := (SL.run (SL.flat os) (ys ++ co.map SL.word)).getD j (SL.word 0)
    Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ (m : ℝ) / 2 ^ 256 ∧ (l : ℝ) / 2 ^ 256 ≤ |val hi| ∧ |val lo| ≤ (m' : ℝ) / 2 ^ 256 ∧
      |val hi + val lo - ev q t z / 2 ^ k| ≤ (e : ℝ) / 2 ^ 256 + (e' : ℝ) / 2 ^ 90 := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := rndTOK_spec ok H hs
  refine ⟨f1, f2, h1, h2, h3, ?_⟩
  refine (abs_sub_le _ _ _).trans (add_le_add h4 (polyTOK_near H' ht hz _ hi))

end Mathri.Special.GammaInc.Cheb
