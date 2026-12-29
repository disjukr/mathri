/-
A polynomial in two variables as a program computes it, a form of Estrin with a double-double head (`Mathri.IR.SL`), against a certified
polynomial in other variables. Two computations: `polyOK`, that the operations stand for a polynomial close to the certified one
(`symRun`, `nearOK`); `rndOK`, their rounding errors (`Mathri.IR.SL.absRun`). `kern_near` joins them.
-/
module

public import Mathri.Special.GammaInc.Sym
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc.Cheb

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The coefficients of a table row, as polynomials. -/
def cosy : List ℕ → Option (List Sy)
  | [] => some []
  | w :: ws => do return (← wsy w) :: (← cosy ws)

/-- Their bounds. -/
def coav : List ℕ → Option (List SL.AV)
  | [] => some []
  | w :: ws => do return (← SL.cst w) :: (← coav ws)

theorem cosy_sys {s y : ℝ} {π : ℕ → ℝ} : ∀ {ws : List ℕ} {as : List Sy}, cosy ws = some as →
    Sys s y π as (ws.map fun w => val (SL.word w))
  | [], as, h => by obtain rfl := Option.some.inj h; exact .nil
  | w :: ws, as, h => by
    simp only [cosy, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    exact .cons (wsy_val hu s y π) (cosy_sys hv)

theorem coav_good {ρ : ℝ} : ∀ {ws : List ℕ} {as : List SL.AV}, coav ws = some as →
    SL.Goods ρ as (ws.map SL.word) (ws.map fun w => val (SL.word w))
  | [], as, h => by obtain rfl := Option.some.inj h; trivial
  | w :: ws, as, h => by
    simp only [coav, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    exact ⟨SL.cst_good w hu, coav_good hv⟩

/-- `s` and `y`. -/
def syS : Sy := ⟨0, [[], [1]], []⟩
def syY : Sy := ⟨0, [[0, 1]], []⟩

theorem sys_y {s y : ℝ} (π : ℕ → ℝ) : Sys s y π [syY] [y] := .cons (by simp [syY, Sy.val, ev, rv, dot]) .nil
theorem sys_sy {s y : ℝ} (π : ℕ → ℝ) : Sys s y π [syS, syY] [s, y] := .cons (by simp [syS, Sy.val, ev, rv, dot]) (sys_y π)

/-- The substitution `s = (A + B·t)/E`, `y = (a + b·z)/D`, and bounds of the number of rows and of their lengths. -/
structure Sb where
  A : Int
  B : Int
  E : Int
  a : Int
  b : Int
  D : Int
  n : ℕ
  m : ℕ

/-- The values `i` and `j` add up to `q/2^k` within `e/2^90`. -/
def polyOK (os : List SL.Op) (is : List Sy) (co : List ℕ) (i j : ℕ) (K : Sb) (k : ℕ) (q : Poly) (e : ℕ) : Bool :=
  match cosy co with
  | none => false
  | some as => match symRun 0 os (is ++ as) with
    | none => false
    | some rs => match rs[i]?, rs[j]? with
      | some a, some b => let c := a.add b; c.L.all (· == 0) && nearOK K.A K.B K.E K.a K.b K.D K.n K.m c.k k c.P q e
      | _, _ => false

theorem polyOK_near {os : List SL.Op} {is : List Sy} {co : List ℕ} {i j k : ℕ} {K : Sb} {q : Poly} {e : ℕ} (H : polyOK os is co i j K k q e = true) {t z : ℝ}
    (ht : |t| ≤ 2) (hz : |z| ≤ 2) (xs : List Binary64) {Is : List ℝ} (hi : ∀ π, Sys ((K.A + K.B * t) / K.E) ((K.a + K.b * z) / K.D) π is Is) :
    let Xs := Is ++ co.map fun w => val (SL.word w)
    |(SL.irun os xs Xs).getD i 0 + (SL.irun os xs Xs).getD j 0 - ev q t z / 2 ^ k| ≤ (e : ℝ) / 2 ^ 90 := by
  intro Xs
  obtain ⟨ps, he⟩ := SL.irun_eq os xs Xs
  rw [he]
  unfold polyOK at H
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
    have R := symRun_val (π := fun m => ps.getD m 0) os 0 ps (fun m => by rw [zero_add]) h0 hr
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

/-- The value `i` is its own ideal, in `[l, m]·2^-256` in magnitude; `j` is at most `m'·2^-256`, with an error of `e·2^-256`. -/
def rndOK (c : SL.Cfg) (os : List SL.Op) (vs : List SL.AV) (co : List ℕ) (i j m l m' e : ℕ) : Bool :=
  match coav co with
  | none => false
  | some as => match SL.absRun c os (vs ++ as) with
    | none => false
    | some rs => match rs[i]?, rs[j]? with
      | some a, some b => a.p == 0 && b.p == 0 && a.e == 0 && decide (a.m ≤ m ∧ l ≤ a.l ∧ b.m + b.e ≤ m' ∧ b.e ≤ e)
      | _, _ => false

theorem rndOK_spec {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {os : List SL.Op} {vs : List SL.AV} {co : List ℕ} {i j m l m' e : ℕ}
    (H : rndOK c os vs co i j m l m' e = true) {ys : List Binary64} {Ys : List ℝ} (hs : SL.Goods ρ vs ys Ys) :
    let xs := ys ++ co.map SL.word
    let Xs := Ys ++ co.map fun w => val (SL.word w)
    let hi := (SL.run os xs).getD i (SL.word 0)
    let lo := (SL.run os xs).getD j (SL.word 0)
    Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ (m : ℝ) / 2 ^ 256 ∧ (l : ℝ) / 2 ^ 256 ≤ |val hi| ∧ |val lo| ≤ (m' : ℝ) / 2 ^ 256 ∧
      |val hi + val lo - ((SL.irun os xs Xs).getD i 0 + (SL.irun os xs Xs).getD j 0)| ≤ (e : ℝ) / 2 ^ 256 := by
  intro xs Xs hi lo
  unfold rndOK at H
  split at H
  · exact absurd H (by simp)
  rename_i as has
  split at H
  · exact absurd H (by simp)
  rename_i rs hr
  split at H
  · rename_i a b ha hb
    have g : SL.Goods ρ (vs ++ as) xs Xs := SL.goods_append hs (coav_good has)
    have R := SL.absRun_good ok os g hr
    obtain ⟨f1, G1⟩ := SL.goods_nth R ha
    obtain ⟨f2, G2⟩ := SL.goods_nth R hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    obtain ⟨⟨⟨p1, p2⟩, e1⟩, h1, h2, h3, h4⟩ := H
    obtain ⟨m1, l1, r1, -⟩ := G1
    obtain ⟨m2, l2, r2, -⟩ := G2
    rw [p1, pow_zero, mul_one, SL.S_eq] at m1 l1 r1
    rw [p2, pow_zero, mul_one, SL.S_eq] at m2 r2
    have T : (0 : ℝ) < 2 ^ 256 := by positivity
    have x1 : val hi = (SL.irun os xs Xs).getD i 0 := by
      have : |val hi - (SL.irun os xs Xs).getD i 0| ≤ 0 := by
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
      have t := abs_add_le (val lo - (SL.irun os xs Xs).getD j 0) ((SL.irun os xs Xs).getD j 0)
      rw [sub_add_cancel] at t
      have := mul_le_mul_of_nonneg_right t T.le
      rw [add_mul] at this
      change _ ≤ _
      linarith only [this, m2, r2, h3']
    · rw [x1, le_div_iff₀ T, add_sub_add_left_eq_sub]; exact r2.trans h4'
  · exact absurd H (by simp)

/-- **The program's polynomial**, from its arguments to the certified one. -/
theorem kern_near {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {os : List SL.Op} {vs : List SL.AV} {co : List ℕ} {i j m l m' e e' k : ℕ} {K : Sb}
    {q : Poly} {is : List Sy} (H : rndOK c os vs co i j m l m' e = true) (H' : polyOK os is co i j K k q e' = true) {ys : List Binary64} {Ys : List ℝ} {t z : ℝ}
    (ht : |t| ≤ 2) (hz : |z| ≤ 2) (hs : SL.Goods ρ vs ys Ys) (hi : ∀ π, Sys ((K.A + K.B * t) / K.E) ((K.a + K.b * z) / K.D) π is Ys) :
    let hi := (SL.run os (ys ++ co.map SL.word)).getD i (SL.word 0)
    let lo := (SL.run os (ys ++ co.map SL.word)).getD j (SL.word 0)
    Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ (m : ℝ) / 2 ^ 256 ∧ (l : ℝ) / 2 ^ 256 ≤ |val hi| ∧ |val lo| ≤ (m' : ℝ) / 2 ^ 256 ∧
      |val hi + val lo - ev q t z / 2 ^ k| ≤ (e : ℝ) / 2 ^ 256 + (e' : ℝ) / 2 ^ 90 := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := rndOK_spec ok H hs
  refine ⟨f1, f2, h1, h2, h3, ?_⟩
  refine (abs_sub_le _ _ _).trans (add_le_add h4 (polyOK_near H' ht hz _ hi))

end Mathri.Special.GammaInc.Cheb
