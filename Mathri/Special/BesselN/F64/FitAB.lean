/-
The coefficients of `A` and `B` against the polynomials of the transition's form (`abOK_spec`). The polynomials are in
`a = (200σ + 129)/262` and `b = 256/n²`, those of the program in `u = (κσ - c)·s` and `ν = 2b - 1`. In powers of `ν` there are seven coefficients,
functions of `σ` alone; their differences are expanded over a cell of `σ`
(`Ta`), taken together to the coefficients of Chebyshev's polynomials on the range of `ν` that occurs there, and bounded on tiles.
-/
module

public import Mathri.Special.BesselN.F64.FitZ
public import Mathri.Special.BesselN.TransRes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly Mathri.Special.BesselN Mathri.Special.RiemannZeta

/-- The coefficients of `b^k`. -/
def colN (k : ℕ) (M : List (List ℤ)) : List ℤ := M.map fun r => r.getD k 0

/-- `64` times the coefficient of `ν^j`, `b = (1 + ν)/2`. -/
def nuL (M : List (List ℤ)) (j : ℕ) : List ℤ :=
  (List.range 7).foldr (fun k L => add (smul (Nat.choose k j * 2 ^ (6 - k)) (colN k M)) L) []

private theorem row7 (b : ℝ) : ∀ r : List ℤ, r.length ≤ 7 → ev1 b r = r.getD 0 0 + b * r.getD 1 0 + b ^ 2 * r.getD 2 0 + b ^ 3 * r.getD 3 0 +
    b ^ 4 * r.getD 4 0 + b ^ 5 * r.getD 5 0 + b ^ 6 * r.getD 6 0 := by
  intro r h
  rcases r with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, r⟩⟩⟩⟩⟩⟩⟩⟩ <;> first | (simp only [List.length_cons] at h; omega) | (simp [ev1]; done) | (simp [ev1]; ring)

private theorem col_ev (a b : ℝ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length ≤ 7) → ev2 a b M = ev (colN 0 M) a + b * ev (colN 1 M) a + b ^ 2 * ev (colN 2 M) a +
    b ^ 3 * ev (colN 3 M) a + b ^ 4 * ev (colN 4 M) a + b ^ 5 * ev (colN 5 M) a + b ^ 6 * ev (colN 6 M) a
  | [], _ => by simp [ev2, colN, ev]
  | r :: M, h => by
    rw [ev2, col_ev a b M fun r m => h r (List.mem_cons_of_mem _ m), row7 b r (h r List.mem_cons_self)]
    simp only [colN, List.map_cons, ev]; ring

theorem nu_split (a ν : ℝ) {M : List (List ℤ)} (h : M.all (fun r => Nat.ble r.length 7) = true) :
    64 * ev2 a ((1 + ν) / 2) M = ev (nuL M 0) a + ν * (ev (nuL M 1) a + ν * (ev (nuL M 2) a + ν * (ev (nuL M 3) a + ν * (ev (nuL M 4) a +
      ν * (ev (nuL M 5) a + ν * ev (nuL M 6) a))))) := by
  rw [col_ev a _ M fun r m => Nat.le_of_ble_eq_true (List.all_eq_true.1 h r m)]
  simp only [nuL, List.range, List.range.loop, List.foldr, ev_add, ev_smul, ev]
  norm_num [Nat.choose]
  ring

/-- `m` words of the row for the sign `g`, from `o` on. -/
def abRow (g o m : ℕ) : List ℕ := ((ProgData.TurnAB.drop (128 * g + o)).take m).map BitVec.toNat

/-- The center of the cell of `τ` in units of `2^-60`, and the inverse radius in units of `2^-51`: the words 102 and 103. -/
def abC (g : ℕ) : ℤ := if g = 0 then -498298601298240576 else 459439219585828544
def abS (g : ℕ) : ℤ := if g = 0 then 5210025519846027 else 5650689620289204

/-- The variable of the program. -/
noncomputable def abU (g : ℕ) (σ : ℝ) : ℝ := (kap / 2 ^ 100 * σ - abC g / 2 ^ 60) * (abS g / 2 ^ 51)

/-- The polynomial that the coefficients `j` stand for: `A - 1`, or `-κ/2·B`. -/
def abL (B : Bool) (j : ℕ) : List ℤ :=
  if B then nuL TransData.mB j else if j = 0 then add (nuL TransData.mA 0) [-(2 ^ 106)] else nuL TransData.mA j

noncomputable def abM (B : Bool) : ℝ := if B then -(kap / 2 ^ 100) / 2 else 1

private theorem mrg0 : ∀ P : List ℤ, mrg 0 P = P
  | [] => rfl
  | a :: l => by
    rw [mrg, mrg0 l]
    intro _ _ _ h; omega

/-- The difference of the coefficients of `ν^j`; `o`, `m` the place and the number of the words. -/
def abD (B : Bool) (g : ℕ) (u a : Ta) (o m j : ℕ) : Ta :=
  ((Ta.ev 100 26 u ((abRow g o m).map (wz 180))).smul 64).sub
    ((if B then Ta.mul 100 26 (Ta.con 100 (-kap) (2 ^ 101)) (Ta.ev 100 26 a (smul (2 ^ 20) (abL B j))) else Ta.ev 100 26 a (smul (2 ^ 20) (abL B j))).smul (2 ^ 60))

/-- Its value over `2^86`. -/
noncomputable def abV (B : Bool) (g o m j : ℕ) (σ : ℝ) : ℝ := rv 0 (abRow g o m) (abU g σ) - abM B * (ev (abL B j) (ta σ) / 2 ^ 106)

/-- The places of the rows. -/
def abO (B : Bool) : List (ℕ × ℕ) :=
  if B then [(53, 16), (69, 13), (82, 10), (92, 7), (99, 3), (102, 0), (102, 0)] else [(0, 16), (16, 13), (29, 11), (40, 8), (48, 5), (53, 0), (53, 0)]

/-- The seven differences, each evaluated once. -/
def abDs {α : Type} (B : Bool) (g : ℕ) (u a : Ta) : ℕ → List (ℕ × ℕ) → (List Ta → α) → α
  | _, [], k => k []
  | j, (o, m) :: L, k => (abD B g u a o m j).frc fun T => abDs B g u a (j + 1) L fun Ts => k (T :: Ts)

def cmbT : List ℤ → List Ta → Ta
  | c :: cs, T :: Ts => (T.smul c).add (cmbT cs Ts)
  | _, _ => ⟨[], 0⟩

/-- `32·64^6` times the coefficients of the Chebyshev polynomial `T_k(v)` in the powers of `ν = (M + R v)/64`. -/
def chC (M R : ℤ) : List (List ℤ) :=
  [[32 * 64 ^ 6, 32 * 64 ^ 5 * M, 64 ^ 4 * (32 * M ^ 2 + 16 * R ^ 2), 64 ^ 3 * (32 * M ^ 3 + 48 * M * R ^ 2), 64 ^ 2 * (32 * M ^ 4 + 96 * M ^ 2 * R ^ 2 + 12 * R ^ 4),
      64 * (32 * M ^ 5 + 160 * M ^ 3 * R ^ 2 + 60 * M * R ^ 4), 32 * M ^ 6 + 240 * M ^ 4 * R ^ 2 + 180 * M ^ 2 * R ^ 4 + 10 * R ^ 6],
    [0, 32 * 64 ^ 5 * R, 64 ^ 4 * (64 * M * R), 64 ^ 3 * (96 * M ^ 2 * R + 24 * R ^ 3), 64 ^ 2 * (128 * M ^ 3 * R + 96 * M * R ^ 3),
      64 * (160 * M ^ 4 * R + 240 * M ^ 2 * R ^ 3 + 20 * R ^ 5), 192 * M ^ 5 * R + 480 * M ^ 3 * R ^ 3 + 120 * M * R ^ 5],
    [0, 0, 64 ^ 4 * (16 * R ^ 2), 64 ^ 3 * (48 * M * R ^ 2), 64 ^ 2 * (96 * M ^ 2 * R ^ 2 + 16 * R ^ 4), 64 * (160 * M ^ 3 * R ^ 2 + 80 * M * R ^ 4),
      240 * M ^ 4 * R ^ 2 + 240 * M ^ 2 * R ^ 4 + 15 * R ^ 6],
    [0, 0, 0, 64 ^ 3 * (8 * R ^ 3), 64 ^ 2 * (32 * M * R ^ 3), 64 * (80 * M ^ 2 * R ^ 3 + 10 * R ^ 5), 160 * M ^ 3 * R ^ 3 + 60 * M * R ^ 5],
    [0, 0, 0, 0, 64 ^ 2 * (4 * R ^ 4), 64 * (20 * M * R ^ 4), 60 * M ^ 2 * R ^ 4 + 6 * R ^ 6],
    [0, 0, 0, 0, 0, 64 * (2 * R ^ 5), 12 * M * R ^ 5],
    [0, 0, 0, 0, 0, 0, R ^ 6]]

/-- The bounds of the coefficients: `S` of all together. -/
def tilesC (Ts : List Ta) : List (List ℤ) → List (ℕ × List ℤ) → ℕ → Bool
  | [], [], S => Nat.beq S 0
  | c :: cs, (e, E) :: L, S => tileOK (cmbT c Ts) e E && Nat.ble e S && tilesC Ts cs L (S - e)
  | _, _, _ => false

/-- The check on `σ ∈ [l, h]/2^20` and `64ν ∈ [M - R, M + R]`. -/
def abOK (B : Bool) (g : ℕ) (l h M R : ℤ) (S : ℕ) (L : List (ℕ × List ℤ)) : Bool :=
  decide (l < h) && decide (0 < R) && (abO B).all (fun p => wordsOK 180 (abRow g p.1 p.2) ((abRow g p.1 p.2).map (wz 180))) &&
    force [l * 2 ^ 80, (h - l) * 2 ^ 80] fun s =>
      (Ta.mul 100 26 ((Ta.mul 100 26 (Ta.con 100 kap (2 ^ 100)) ⟨s, 0⟩).sub (Ta.con 100 (abC g) (2 ^ 60))) (Ta.con 100 (abS g) (2 ^ 51))).frc fun u =>
        (Ta.mul 100 26 ((Ta.smul 200 ⟨s, 0⟩).add (Ta.con 100 129 1)) (Ta.con 100 1 262)).frc fun a => abDs B g u a 0 (abO B) fun Ts => tilesC Ts (chC M R) L S

/-- `Σ cᵢ·vᵢ`. -/
noncomputable def dot : List ℤ → List ℝ → ℝ
  | c :: cs, v :: vs => c * v + dot cs vs
  | _, _ => 0

section
variable {y : ℝ} {B : Bool} {g : ℕ} {σ : ℝ} {u a : Ta}

private theorem abD_in (y0 : 0 ≤ y) (y1 : y ≤ 1) (hu : TIn 100 u y (abU g σ)) (ha : TIn 100 a y (ta σ)) {o m : ℕ} (j : ℕ)
    (hw : wordsOK 180 (abRow g o m) ((abRow g o m).map (wz 180)) = true) : TIn 100 (abD B g u a o m j) y (2 ^ 86 * abV B g o m j σ) := by
  have V := hu.ev 26 y0 y1 ((abRow g o m).map (wz 180))
  have R := ha.ev 26 y0 y1 (smul (2 ^ 20) (abL B j))
  rw [ev1_eq, show ev ((abRow g o m).map (wz 180)) (abU g σ) = 2 ^ 180 * rv 0 (abRow g o m) (abU g σ) by
    have := mrg_ev 0 hw (abU g σ); rwa [mrg0] at this] at V
  rw [ev1_eq, ev_smul] at R
  have Q : TIn 100 (if B then Ta.mul 100 26 (Ta.con 100 (-kap) (2 ^ 101)) (Ta.ev 100 26 a (smul (2 ^ 20) (abL B j))) else Ta.ev 100 26 a (smul (2 ^ 20) (abL B j))) y
      (abM B * (((2 ^ 20 : ℤ) : ℝ) * ev (abL B j) (ta σ) / 2 ^ 100)) := by
    cases B
    · rw [abM]; simp only [Bool.false_eq_true, ite_false, one_mul]; exact R
    · have := (TIn.con 100 (-kap) (b := 2 ^ 101) (by positivity) y).mul 26 y0 y1 R
      rw [abM]; simp only [ite_true]
      rwa [show ((-kap : ℤ) : ℝ) / ((2 ^ 101 : ℕ) : ℝ) = -(kap / 2 ^ 100) / 2 by push_cast; ring] at this
  refine cast (congrArg _ ?_) ((V.smul 64).sub (Q.smul (2 ^ 60)))
  rw [abV]; push_cast; ring

private theorem cmbT_in : ∀ (c : List ℤ) (Ts : List Ta) (vs : List ℝ), List.Forall₂ (fun T v => TIn 100 T y v) Ts vs → TIn 100 (cmbT c Ts) y (dot c vs)
  | [], _, _, _ => by simp [cmbT, dot, TIn, ev1]
  | _ :: _, [], [], _ => by simp [cmbT, dot, TIn, ev1]
  | c :: cs, _ :: _, _ :: _, .cons h t => (h.smul c).add (cmbT_in cs _ _ t)

private theorem tilesC_ok (y0 : 0 ≤ y) (y1 : y ≤ 1) {Ts : List Ta} {vs : List ℝ} (h : List.Forall₂ (fun T v => TIn 100 T y v) Ts vs) :
    ∀ (cs : List (List ℤ)) (L : List (ℕ × List ℤ)) (S : ℕ), tilesC Ts cs L S = true → 2 ^ 100 * ((cs.map fun c => |dot c vs|).sum) ≤ S
  | [], [], S, _ => by simp
  | c :: cs, (e, E) :: L, S, H => by
    simp only [tilesC, Bool.and_eq_true] at H
    have a := tile_ok (cmbT_in c Ts vs h) H.1.1 y0 y1
    have b := tilesC_ok y0 y1 h cs L (S - e) H.2
    rw [Nat.cast_sub (Nat.le_of_ble_eq_true H.1.2)] at b
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 100)] at a
    rw [List.map_cons, List.sum_cons]; linarith only [a, b]
  | [], _ :: _, _, H => by simp [tilesC] at H
  | _ :: _, [], _, H => by simp [tilesC] at H

end

/-- `Σ Tₖ(cos φ)·sₖ`. -/
private theorem cheb {v : ℝ} (h0 : -1 ≤ v) (h1 : v ≤ 1) : |2 * v ^ 2 - 1| ≤ 1 ∧ |4 * v ^ 3 - 3 * v| ≤ 1 ∧ |8 * v ^ 4 - 8 * v ^ 2 + 1| ≤ 1 ∧
    |16 * v ^ 5 - 20 * v ^ 3 + 5 * v| ≤ 1 ∧ |32 * v ^ 6 - 48 * v ^ 4 + 18 * v ^ 2 - 1| ≤ 1 := by
  obtain ⟨φ, rfl⟩ : ∃ φ, v = Real.cos φ := ⟨_, (Real.cos_arccos h0 h1).symm⟩
  have s := Real.sin_sq_add_cos_sq φ
  have c2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
  have c3 : Real.cos (3 * φ) = 4 * Real.cos φ ^ 3 - 3 * Real.cos φ := Real.cos_three_mul φ
  have c4 : Real.cos (2 * (2 * φ)) = 8 * Real.cos φ ^ 4 - 8 * Real.cos φ ^ 2 + 1 := by rw [Real.cos_two_mul, c2]; ring
  have c6 : Real.cos (2 * (3 * φ)) = 32 * Real.cos φ ^ 6 - 48 * Real.cos φ ^ 4 + 18 * Real.cos φ ^ 2 - 1 := by rw [Real.cos_two_mul, c3]; ring
  have c5 : Real.cos (2 * φ + 3 * φ) = 16 * Real.cos φ ^ 5 - 20 * Real.cos φ ^ 3 + 5 * Real.cos φ := by
    rw [Real.cos_add, c2, c3, Real.sin_two_mul, Real.sin_three_mul]
    linear_combination (2 * Real.cos φ * (-4 * Real.sin φ ^ 2 - 4 * (1 - Real.cos φ ^ 2) + 3) * -1) * s
  exact ⟨c2 ▸ Real.abs_cos_le_one _, c3 ▸ Real.abs_cos_le_one _, c4 ▸ Real.abs_cos_le_one _, c5 ▸ Real.abs_cos_le_one _, c6 ▸ Real.abs_cos_le_one _⟩

private theorem mul1 {T s : ℝ} (h : |T| ≤ 1) : |T * s| ≤ |s| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h

private theorem sum7 {d0 d1 d2 d3 d4 d5 d6 v : ℝ} (M R : ℤ) (h0 : -1 ≤ v) (h1 : v ≤ 1) :
    2 ^ 41 * |d0 + (M + R * v) / 64 * (d1 + (M + R * v) / 64 * (d2 + (M + R * v) / 64 * (d3 + (M + R * v) / 64 * (d4 + (M + R * v) / 64 *
      (d5 + (M + R * v) / 64 * d6)))))| ≤ ((chC M R).map fun c => |dot c [d0, d1, d2, d3, d4, d5, d6]|).sum := by
  obtain ⟨c2, c3, c4, c5, c6⟩ := cheb h0 h1
  have c1 : |v| ≤ 1 := abs_le.2 ⟨h0, h1⟩
  simp only [chC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set s0 := dot _ _
  set s1 := dot _ _
  set s2 := dot _ _
  set s3 := dot _ _
  set s4 := dot _ _
  set s5 := dot _ _
  set s6 := dot _ _
  have e : 2 ^ 41 * (d0 + (M + R * v) / 64 * (d1 + (M + R * v) / 64 * (d2 + (M + R * v) / 64 * (d3 + (M + R * v) / 64 * (d4 + (M + R * v) / 64 *
      (d5 + (M + R * v) / 64 * d6)))))) = s0 + (v * s1 + ((2 * v ^ 2 - 1) * s2 + ((4 * v ^ 3 - 3 * v) * s3 + ((8 * v ^ 4 - 8 * v ^ 2 + 1) * s4 +
        ((16 * v ^ 5 - 20 * v ^ 3 + 5 * v) * s5 + (32 * v ^ 6 - 48 * v ^ 4 + 18 * v ^ 2 - 1) * s6))))) := by
    simp only [s0, s1, s2, s3, s4, s5, s6, dot]; push_cast; ring
  rw [show ∀ x : ℝ, 2 ^ 41 * |x| = |2 ^ 41 * x| from fun x => by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 41)], e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add (mul1 c1) ((abs_add_le _ _).trans (add_le_add (mul1 c2)
    ((abs_add_le _ _).trans (add_le_add (mul1 c3) ((abs_add_le _ _).trans (add_le_add (mul1 c4) ((abs_add_le _ _).trans (add_le_add (mul1 c5) (mul1 c6))))))))))))

/-- The polynomial of the program, on `u` and `ν`. -/
noncomputable def abP (B : Bool) (g : ℕ) (u ν : ℝ) : ℝ :=
  let p := fun i => rv 0 (abRow g ((abO B).getD i (0, 0)).1 ((abO B).getD i (0, 0)).2) u
  p 0 + ν * (p 1 + ν * (p 2 + ν * (p 3 + ν * p 4)))

/-- What it stands for. -/
noncomputable def abT (B : Bool) (ν σ : ℝ) : ℝ :=
  if B then -(kap / 2 ^ 100) / 2 * tf 100 TransData.mB ((1 + ν) / 2) σ else tf 100 TransData.mA ((1 + ν) / 2) σ - 1

theorem abOK_spec {B : Bool} {g S : ℕ} {l h M R : ℤ} {L : List (ℕ × List ℤ)} (H : abOK B g l h M R S L = true) {σ ν : ℝ} (h0 : (l : ℝ) / 2 ^ 20 ≤ σ)
    (h1 : σ ≤ (h : ℝ) / 2 ^ 20) (n0 : M - R ≤ 64 * ν) (n1 : 64 * ν ≤ M + R) : |abP B g (abU g σ) ν - abT B ν σ| ≤ (S : ℝ) / 2 ^ 227 := by
  simp only [abOK, force_eq, Ta.frc_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨hl, hR⟩, hw⟩, H⟩ := H
  have d0 : (0 : ℝ) < h - l := by have : (l : ℝ) < h := by exact_mod_cast hl
                                  linarith only [this]
  rw [div_le_iff₀ (by positivity)] at h0
  rw [le_div_iff₀ (by positivity)] at h1
  obtain ⟨y, hy⟩ : ∃ y, y = (σ * 2 ^ 20 - l) / (h - l) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith only [h0]) d0.le
  have y1 : y ≤ 1 := by rw [hy, div_le_one d0]; linarith only [h1]
  have ew : σ * 2 ^ 20 = l + (h - l) * y := by rw [hy]; field_simp; ring
  have S' := TIn.pt 100 (l * 2 ^ 80) ((h - l) * 2 ^ 80) y
  rw [show (((l * 2 ^ 80 : ℤ) : ℝ) + ((h - l) * 2 ^ 80 : ℤ) * y) / 2 ^ 100 = σ by push_cast; linear_combination (-(1 / 2 ^ 20 : ℝ)) * ew] at S'
  have Ck := TIn.con 100 kap (b := 2 ^ 100) (by positivity) y
  have u := ((Ck.mul 26 y0 y1 S').sub (TIn.con 100 (abC g) (b := 2 ^ 60) (by positivity) y)).mul 26 y0 y1 (TIn.con 100 (abS g) (b := 2 ^ 51) (by positivity) y)
  have a := ((S'.smul 200).add (TIn.con 100 129 (b := 1) one_pos y)).mul 26 y0 y1 (TIn.con 100 1 (b := 262) (by norm_num) y)
  have eu : (kap / ((2 ^ 100 : ℕ) : ℝ) * σ - abC g / ((2 ^ 60 : ℕ) : ℝ)) * (abS g / ((2 ^ 51 : ℕ) : ℝ)) = abU g σ := by rw [abU]; norm_num
  have ea : (((200 : ℤ) : ℝ) * σ + ((129 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) * (((1 : ℤ) : ℝ) / ((262 : ℕ) : ℝ)) = ta σ := by rw [ta]; push_cast; ring
  rw [eu] at u
  rw [ea] at a
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨v, hv⟩ : ∃ v, v = (64 * ν - M) / R := ⟨_, rfl⟩
  have v0 : -1 ≤ v := by rw [hv, le_div_iff₀ R0]; linarith only [n0]
  have v1 : v ≤ 1 := by rw [hv, div_le_iff₀ R0]; linarith only [n1]
  have eν : ν = (M + R * v) / 64 := by rw [hv]; field_simp; ring
  have w := List.all_eq_true.1 hw
  cases B
  · simp only [abO, Bool.false_eq_true, ite_false, abDs, Ta.frc_eq] at H w
    have F := tilesC_ok y0 y1 (vs := [2 ^ 86 * abV false g 0 16 0 σ, 2 ^ 86 * abV false g 16 13 1 σ, 2 ^ 86 * abV false g 29 11 2 σ, 2 ^ 86 * abV false g 40 8 3 σ,
      2 ^ 86 * abV false g 48 5 4 σ, 2 ^ 86 * abV false g 53 0 5 σ, 2 ^ 86 * abV false g 53 0 6 σ])
      (.cons (abD_in y0 y1 u a _ (w (0, 16) (by simp))) (.cons (abD_in y0 y1 u a _ (w (16, 13) (by simp))) (.cons (abD_in y0 y1 u a _ (w (29, 11) (by simp)))
        (.cons (abD_in y0 y1 u a _ (w (40, 8) (by simp))) (.cons (abD_in y0 y1 u a _ (w (48, 5) (by simp))) (.cons (abD_in y0 y1 u a _ (w (53, 0) (by simp)))
          (.cons (abD_in y0 y1 u a _ (w (53, 0) (by simp))) .nil))))))) _ _ _ H
    have G := (mul_le_mul_of_nonneg_left (sum7 M R v0 v1) (by positivity : (0 : ℝ) ≤ 2 ^ 100)).trans F
    rw [← eν] at G
    have N := nu_split (ta σ) ν (M := TransData.mA) (by decide +kernel)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) G
    rw [show ∀ x : ℝ, 2 ^ 100 * (2 ^ 41 * |x|) = |x / 2 ^ 86| * 2 ^ 227 from fun x => by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86)]; ring]
    refine congrArg (|·| * _) ?_
    simp only [abP, abT, abO, abV, abM, abL, Bool.false_eq_true, ite_false, List.getD_cons_zero, List.getD_cons_succ, tf, ev_add, ev,
      show (1 : ℕ) = 0 ↔ False by decide, show (2 : ℕ) = 0 ↔ False by decide, show (3 : ℕ) = 0 ↔ False by decide, show (4 : ℕ) = 0 ↔ False by decide,
      show (5 : ℕ) = 0 ↔ False by decide, show (6 : ℕ) = 0 ↔ False by decide, ite_true]
    simp only [show ∀ x : ℝ, rv 0 (abRow g 53 0) x = 0 from fun x => by simp [abRow, rv]]
    push_cast
    linear_combination (-(1 / 2 ^ 106 : ℝ)) * N
  · simp only [abO, ite_true, abDs, Ta.frc_eq] at H w
    have F := tilesC_ok y0 y1 (vs := [2 ^ 86 * abV true g 53 16 0 σ, 2 ^ 86 * abV true g 69 13 1 σ, 2 ^ 86 * abV true g 82 10 2 σ, 2 ^ 86 * abV true g 92 7 3 σ,
      2 ^ 86 * abV true g 99 3 4 σ, 2 ^ 86 * abV true g 102 0 5 σ, 2 ^ 86 * abV true g 102 0 6 σ])
      (.cons (abD_in y0 y1 u a _ (w (53, 16) (by simp))) (.cons (abD_in y0 y1 u a _ (w (69, 13) (by simp))) (.cons (abD_in y0 y1 u a _ (w (82, 10) (by simp)))
        (.cons (abD_in y0 y1 u a _ (w (92, 7) (by simp))) (.cons (abD_in y0 y1 u a _ (w (99, 3) (by simp))) (.cons (abD_in y0 y1 u a _ (w (102, 0) (by simp)))
          (.cons (abD_in y0 y1 u a _ (w (102, 0) (by simp))) .nil))))))) _ _ _ H
    have G := (mul_le_mul_of_nonneg_left (sum7 M R v0 v1) (by positivity : (0 : ℝ) ≤ 2 ^ 100)).trans F
    rw [← eν] at G
    have N := nu_split (ta σ) ν (M := TransData.mB) (by decide +kernel)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) G
    rw [show ∀ x : ℝ, 2 ^ 100 * (2 ^ 41 * |x|) = |x / 2 ^ 86| * 2 ^ 227 from fun x => by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86)]; ring]
    refine congrArg (|·| * _) ?_
    simp only [abP, abT, abO, abV, abM, abL, ite_true, List.getD_cons_zero, List.getD_cons_succ, tf]
    simp only [show ∀ x : ℝ, rv 0 (abRow g 102 0) x = 0 from fun x => by simp [abRow, rv]]
    linear_combination (kap / 2 ^ 207 : ℝ) * N

end Mathri.Special.BesselN.F64
