/-
The kernel check of a cell of the tables of the transition region (`tCellOK`): the 64 binary64 coefficients of the program's cell give, on
the cell of `Mathri.Special.BesselN.pT` with `t = (l + k·a)/2` and `u = 2b - 1`, a polynomial within `5000/2^40·(|p| + 2·|v|/q)` of `p`,
`p = pT`, `v = pV` (`tCellOK_spec`); the errors left for the argument `u` and for the rounding are taken off.

On a box of a grid of `[0, 1]²` the right side is bounded from below by a linear form `w₁·p + w₂·(2/q')·v`, `|w₁|, |w₂| ≤ 1`, `q'` the
largest `q` there, and `boxOK` compares it with the difference.
-/
module

public import Mathri.Special.BesselN.TransLow
public import Mathri.Special.BesselN.F32.TrnBox
public import Mathri.Special.BesselN.F32.OscPoly

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselN FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The rows of the 64 coefficients. -/
def rows9 (ws : List ℕ) : List (List ℕ) := [(ws.drop 0).take 10, (ws.drop 10).take 10, (ws.drop 20).take 9, (ws.drop 29).take 8,
  (ws.drop 37).take 8, (ws.drop 45).take 7, (ws.drop 52).take 6, (ws.drop 58).take 4, (ws.drop 62).take 2]

/-- The words of the cell `i`. -/
def cw64 (T : List (BitVec 64)) (i : ℕ) : List ℕ := (List.range 64).map fun k => (T.getD (64 * i + k) 0).toNat

/-- `Σ |c|`. -/
noncomputable def absS : List (List ℕ) → ℝ
  | [] => 0
  | r :: R => absF (fls r) + absS R

theorem tv_evS (t s : ℝ) : ∀ (R : List (List ℕ)) (N : List (List ℤ)), (List.zipWith (wordsOK 120) R N).all id = true → R.length = N.length →
    2 ^ 120 * tv t s R = ev2 t s N ∧ (∀ r ∈ R, ∀ c ∈ fls r, Fin64 c) ∧ 2 ^ 120 * absS R = l1M N
  | [], [], _, _ => ⟨by simp [tv, ev2], fun r hr => absurd hr List.not_mem_nil, by simp [absS, l1M]⟩
  | r :: R, p :: N, h, hl => by
    rw [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨i1, i2, i3⟩ := tv_evS t s R N h.2 (by simpa using hl)
    obtain ⟨f, w, l⟩ := wordsOK_spec (show wordsOK 120 r p = true from h.1)
    refine ⟨?_, fun q hq => ?_, ?_⟩
    · rw [tv, ev2, ev1_ev, ← w s, ← i1]; ring
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact f
      · exact i2 q hq
    · rw [absS, l1M, Nat.cast_add, mul_add, l, i3]

/-! ## The argument `u` -/

/-- Bounds the derivative in `u` for `|t| ≤ 1/2`. -/
def lpN : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => dl r + (lpN M / 2 + 1)

theorem lpN_spec {t u u' : ℝ} (ht : |t| ≤ 1 / 2) (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) : ∀ M : List (List ℤ),
    |ev2 t u M - ev2 t u' M| ≤ |u - u'| * lpN M
  | [] => by simp [ev2, lpN]
  | r :: M => by
    have ih := lpN_spec ht hu hu' M
    have h := dl_spec r hu hu'
    have d0 := abs_nonneg (u - u')
    have k : ((lpN M : ℕ) : ℝ) ≤ 2 * ((lpN M / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : lpN M ≤ 2 * (lpN M / 2 + 1))
    have m : |t * (ev2 t u M - ev2 t u' M)| ≤ |u - u'| * ((lpN M / 2 + 1 : ℕ) : ℝ) := by
      rw [abs_mul]
      refine (mul_le_mul ht ih (abs_nonneg _) (by norm_num)).trans ?_
      have := mul_le_mul_of_nonneg_left k d0
      linarith only [this]
    rw [ev2, ev2, ev1_ev, ev1_ev, show lpN (r :: M) = dl r + (lpN M / 2 + 1) from rfl, Nat.cast_add, mul_add,
      show ev r u + t * ev2 t u M - (ev r u' + t * ev2 t u' M) = ev r u - ev r u' + t * (ev2 t u M - ev2 t u' M) by ring]
    exact (abs_add_le _ _).trans (add_le_add h m)

/-! ## The check -/

theorem zsm_ev (c : ℤ) (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (M.map fun r => r.map (c * ·)) = c * ev2 a b M
  | [] => by simp [ev2]
  | r :: M => by rw [List.map_cons, ev2, zsm_ev c a b M, smul_ev, ev2]; ring

/-- `2^128·(P - Z/2^50)` in `a` and `b`, `N` being `2^120·P` in `t = (l + k·a)/2` and `u = 2b - 1`. -/
def dfM (l k : ℤ) (Z N : List (List ℤ)) : List (List ℤ) :=
  force2 ((N.map (pad 10)).map (comp 0 (-1) 2)) fun R => force2 ((cols 10 R).map (comp 1 l k)) fun C => ad2 (-(2 ^ 78)) (cols 9 C) Z

theorem dfM_ev {l k : ℤ} {Z N : List (List ℤ)} (h : ∀ r ∈ N.map (pad 10), r.length = 10) (h9 : N.length = 9) (a b : ℝ) :
    ev2 a b (dfM l k Z N) = 2 ^ 8 * ev2 ((l + k * a) / 2) (2 * b - 1) N - 2 ^ 78 * ev2 a b Z := by
  have h' : ∀ r ∈ (N.map (pad 10)).map (comp 0 (-1) 2), r.length = 10 := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr; rw [comp_length, h p hp]
  have lc := cols_len 10 _ h'
  rw [List.length_map, List.length_map, h9] at lc
  have h2 : ∀ r ∈ (cols 10 ((N.map (pad 10)).map (comp 0 (-1) 2))).map (comp 1 l k), r.length = 9 := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr; rw [comp_length, lc p hp]
  have e1 := compM_ev 0 (-1) 2 10 ((l + k * a) / 2) b _ h
  have e2 := compM_ev 1 l k 9 b a _ lc
  rw [cols_ev _ _ 10 _ h'] at e2
  rw [pad2_ev] at e1
  simp only [dfM, force2_eq]
  rw [ad2_ev, cols_ev _ _ 9 _ h2]
  push_cast at e1 e2 ⊢
  norm_num at e1 e2 ⊢
  rw [show (-1 + 2 * b : ℝ) = 2 * b - 1 by ring] at e1
  rw [e1] at e2
  linarith only [e2]

/-- `n` rows of `m`, by zeros. -/
def nrm (n m : ℕ) (M : List (List ℤ)) : List (List ℤ) := (ad2 1 M (List.replicate n [])).map (pad m)

theorem nrm_ev (n m : ℕ) (a b : ℝ) (M : List (List ℤ)) : ev2 a b (nrm n m M) = ev2 a b M := by
  have : ∀ n : ℕ, ev2 a b (List.replicate n []) = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, ev2, ih, ev1]; ring
  rw [nrm, pad2_ev, ad2_ev, this]; ring

/-- The form of a box, less `K`. -/
def fmM (c₁ c₂ K : ℤ) (Z V : List (List ℤ)) : List (List ℤ) := ad2 1 [[-K]] (ad2 c₂ (Z.map fun r => r.map (c₁ * ·)) V)

/-- The boxes of a column of the grid: `W` has their weights. -/
def colOK (n m : ℕ) (κ : ℤ) (Z V D : List (List ℤ)) (A B s : ℕ) : ℕ → List (ℤ × ℤ) → Bool
  | _, [] => true
  | r, (x₁, x₂) :: W => (decide (|x₁| ≤ 4 ∧ |x₂| ≤ 4) && force2 (nrm n m (fmM (5000 * (11250 * (r + 1) * x₁)) (5000 * (B * x₂))
      (45000 * (r + 1) * κ) Z V)) fun F => boxOK n m (45000 * (r + 1) * 4096) s A r B F D) && colOK n m κ Z V D A B s (r + 1) W

/-- The numbers of a box: `R = r + 1`, `J = 12.5·B/R`. -/
private theorem num {R J κ fl z v y₁ y₂ N0 N1 P cn B : ℝ} (R0 : 0 < R) (J0 : 0 ≤ J) (hJ : J * R = 25 / 2 * B)
    (key : |45000 * R * 4096 * fl| ≤ -(45000 * R * (κ + 2 ^ 51)) + (5000 * (11250 * R * y₁) * z + 5000 * (B * y₂) * v))
    (x1 : |y₁| ≤ 4) (x2 : |y₂| ≤ 4) (f1 : 2 ^ 50 * fl ≤ 2 ^ 8 * N0 - 2 ^ 78 * z) (f2 : 2 ^ 8 * N0 - 2 ^ 78 * z ≤ 2 ^ 50 * fl + 2 ^ 50 * cn)
    (lc : cn ≤ 1024) (e1 : 2 ^ 120 * P = N1) (lp : |N1 - N0| ≤ 1 / 2 ^ 33 * (2 ^ 63 * κ)) :
    |P - z / 2 ^ 50| + 3 / 2 ^ 41 ≤ 5000 / 2 ^ 40 * (|z / 2 ^ 50| + J * |v / (140625 * 2 ^ 50)|) := by
  have a : |45000 * R * 4096 * fl| = R * (45000 * 4096 * |fl|) := by
    rw [show 45000 * R * 4096 * fl = R * (45000 * 4096 * fl) by ring, abs_mul, abs_of_pos R0, abs_mul]; norm_num
  have b : -(45000 * R * (κ + 2 ^ 51)) + (5000 * (11250 * R * y₁) * z + 5000 * (B * y₂) * v) =
      R * (-(45000 * (κ + 2 ^ 51)) + 56250000 * (y₁ * z) + 400 * J * (y₂ * v)) := by linear_combination (-400 * y₂ * v) * hJ
  rw [a, b] at key
  have key := le_of_mul_le_mul_left key R0
  have m1 : y₁ * z ≤ 4 * |z| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right x1 (abs_nonneg _))
  have m2 : J * (y₂ * v) ≤ J * (4 * |v|) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right x2 (abs_nonneg _))) J0
  have e : P - z / 2 ^ 50 = (N1 - N0) / 2 ^ 120 + (2 ^ 8 * N0 - 2 ^ 78 * z) / 2 ^ 128 := by rw [← e1]; norm_num; ring
  have d : |P - z / 2 ^ 50| ≤ κ / 2 ^ 90 + (|fl| + 1024) / 2 ^ 78 := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)]
      norm_num at lp ⊢; linarith only [lp]
    · rw [abs_le]
      have t1 := neg_abs_le fl
      have t2 := le_abs_self fl
      norm_num at f1 f2 ⊢
      constructor <;> linarith only [t1, t2, f1, f2, lc]
  rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50), abs_of_pos (by positivity : (0 : ℝ) < 140625 * 2 ^ 50)]
  norm_num at key d ⊢
  linarith only [key, d, m1, m2]

/-- The columns. -/
def gridOK (n m : ℕ) (κ : ℤ) (Z V D : List (List ℤ)) (A B : ℕ) : ℕ → List (List (ℤ × ℤ)) → Bool
  | _, [] => true
  | s, W :: G => (decide (W.length = B) && colOK n m κ Z V D A B s 0 W) && gridOK n m κ Z V D A B (s + 1) G

/-- **The check**: `Z` is the matrix of `pT` with `L`, `ws` the 64 words, `G` the weights of the boxes. -/
def tCellOK (n m : ℕ) (l k L : ℤ) (Z : List (List ℤ)) (ws : List ℕ) (B : ℕ) (G : List (List (ℤ × ℤ))) : Bool :=
  force2 ((rows9 ws).map fun r => r.map (wz 120)) fun N =>
    ((List.zipWith (wordsOK 120) (rows9 ws) N).all id && decide (l1M N ≤ 14 * 2 ^ 120) && (N.map (pad 10)).all (fun r => decide (r.length = 10)) && decide (0 < B ∧ B ≤ 8 ∧ 0 < G.length)) &&
    force2 (dfM l k Z N) fun D => decide (cnt D ≤ 1024) && force2 (nrm n m (flM D)) fun D => force2 (vM L Z) fun V =>
      gridOK n m ((lpN N / 2 ^ 63 + 1 : ℕ) + 2 ^ 51) Z V D G.length B 0 G

private theorem col_get {n m : ℕ} {κ : ℤ} {Z V D : List (List ℤ)} {A B s : ℕ} : ∀ (W : List (ℤ × ℤ)) (r₀ : ℕ), colOK n m κ Z V D A B s r₀ W = true →
    ∀ j (hj : j < W.length), |W[j].1| ≤ 4 ∧ |W[j].2| ≤ 4 ∧ boxOK n m (45000 * ((r₀ + j : ℕ) + 1) * 4096) s A (r₀ + j : ℕ) B
      (nrm n m (fmM (5000 * (11250 * ((r₀ + j : ℕ) + 1) * W[j].1)) (5000 * (B * W[j].2)) (45000 * ((r₀ + j : ℕ) + 1) * κ) Z V)) D = true
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | (x₁, x₂) :: W, r₀, h, j, hj => by
    rw [colOK, force2_eq, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases j with _ | j
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · have := col_get W (r₀ + 1) h.2 j (by simpa using hj)
      rw [show r₀ + 1 + j = r₀ + (j + 1) by omega] at this
      simpa using this

private theorem grid_get {n m : ℕ} {κ : ℤ} {Z V D : List (List ℤ)} {A B : ℕ} : ∀ (G : List (List (ℤ × ℤ))) (s₀ : ℕ), gridOK n m κ Z V D A B s₀ G = true →
    ∀ i (hi : i < G.length), G[i].length = B ∧ colOK n m κ Z V D A B (s₀ + i) 0 G[i] = true
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | W :: G, s₀, h, i, hi => by
    rw [gridOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases i with _ | i
    · exact ⟨h.1.1, h.1.2⟩
    · have := grid_get G (s₀ + 1) h.2 i (by simpa using hi)
      rw [show s₀ + 1 + i = s₀ + (i + 1) by omega] at this
      simpa using this

/-- The interval `[i, i + 1]/n` of `x` in `[0, 1]`. -/
private theorem part {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∃ i < n, (i : ℝ) ≤ n * x ∧ n * x ≤ i + 1 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge (⌊n * x⌋₊) n with h | h
  · exact ⟨_, h, Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · have a := Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * x)
      have b : ((n - 1 : ℕ) : ℝ) ≤ ⌊(n : ℝ) * x⌋₊ := by exact_mod_cast (by omega : n - 1 ≤ ⌊(n : ℝ) * x⌋₊)
      exact b.trans a
    · rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
      exact mul_le_of_le_one_right n0.le h1

theorem tCellOK_spec {n m : ℕ} {l k L : ℤ} {Z : List (List ℤ)} {ws : List ℕ} {B : ℕ} {G : List (List (ℤ × ℤ))}
    (h : tCellOK n m l k L Z ws B G = true) :
    ((∀ r ∈ rows9 ws, ∀ c ∈ fls r, Fin64 c) ∧ absS (rows9 ws) ≤ 14) ∧ ∀ a b u : ℝ, 0 ≤ a → a ≤ 1 → 0 < b → b ≤ 1 →
      |((l : ℝ) + k * a) / 2| ≤ 1 / 2 → |u| ≤ 1 → |u - (2 * b - 1)| ≤ 1 / 2 ^ 33 → ∃ j : ℝ, 0 ≤ j ∧ j ≤ 100 ∧ j ≤ 25 / 2 / b ∧
        |tv ((l + k * a) / 2) u (rows9 ws) - ev2 a b Z / 2 ^ 50| + 3 / 2 ^ 41 ≤
          5000 / 2 ^ 40 * (|ev2 a b Z / 2 ^ 50| + j * |ev2 a b (vM L Z) / (140625 * 2 ^ 50)|) := by
  rw [tCellOK, force2_eq] at h
  set N := (rows9 ws).map fun r => r.map (wz 120) with hN
  simp only [force2_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, hl⟩, l3⟩, B0, B8, G0⟩, lc, h2⟩ := h
  have lN : (rows9 ws).length = N.length := by simp [N]
  have l9 : N.length = 9 := by simp [N, rows9]
  have l3 : ∀ r ∈ N.map (pad 10), r.length = 10 := fun r hr => of_decide_eq_true (List.all_eq_true.1 l3 r hr)
  obtain ⟨-, fw, lw⟩ := tv_evS 0 0 _ N h1 lN
  refine ⟨⟨fw, le_of_mul_le_mul_left (by rw [lw, mul_comm]; exact_mod_cast hl) (by positivity : (0 : ℝ) < 2 ^ 120)⟩, fun a b u a0 a1 b0 b1 ht hu hd => ?_⟩
  obtain ⟨s, sA, s0, s1⟩ := part G0 a0 a1
  obtain ⟨r, rB, r0, r1⟩ := part B0 b0.le b1
  obtain ⟨g1, g2⟩ := grid_get G 0 h2 s sA
  obtain ⟨x1, x2, g3⟩ := col_get _ 0 g2 r (by rw [g1]; exact rB)
  rw [Nat.zero_add, Nat.zero_add] at g3
  have key := boxOK_spec g3 (a := a) (b := b) (by exact_mod_cast s0) (by exact_mod_cast s1) (by exact_mod_cast r0) (by exact_mod_cast r1)
  generalize (G[s][r]'(by rw [g1]; exact rB)).1 = y₁ at *
  generalize (G[s][r]'(by rw [g1]; exact rB)).2 = y₂ at *
  have x1 : |(y₁ : ℝ)| ≤ 4 := by exact_mod_cast x1
  have x2 : |(y₂ : ℝ)| ≤ 4 := by exact_mod_cast x2
  obtain ⟨f1, f2⟩ := fl_ev a0 a1 b0.le b1 (dfM l k Z N)
  have lc : ((cnt (dfM l k Z N) : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast lc
  have e1 := (tv_evS ((l + k * a) / 2) u _ N h1 lN).1
  have lp := lpN_spec ht hu (u' := 2 * b - 1) (abs_le.2 ⟨by linarith only [b0], by linarith only [b1]⟩) N
  have lp' := lp.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (lpN N)))
  have q : ((lpN N : ℕ) : ℝ) ≤ 2 ^ 63 * ((lpN N / 2 ^ 63 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : lpN N ≤ 2 ^ 63 * (lpN N / 2 ^ 63 + 1))
  have lp' := lp'.trans (mul_le_mul_of_nonneg_left q (by positivity))
  rw [← Int.cast_natCast (R := ℝ) (lpN N / 2 ^ 63 + 1)] at lp'
  rw [nrm_ev, nrm_ev, fmM, ad2_ev, ad2_ev, zsm_ev] at key
  rw [dfM_ev l3 l9] at f1 f2
  clear lp q g3 g2 h2 h1 hu hd ht
  generalize ((lpN N / 2 ^ 63 + 1 : ℕ) : ℤ) = κ at *
  generalize ((cnt (dfM l k Z N) : ℕ) : ℝ) = cn at *
  generalize ev2 a b (flM (dfM l k Z N)) = fl at *
  generalize ev2 _ (2 * b - 1) N = N0 at *
  generalize ev2 _ u N = N1 at *
  generalize tv _ u (rows9 ws) = P at *
  generalize ev2 a b (vM L Z) = v at *
  generalize ev2 a b Z = z at *
  have R0 : (0 : ℝ) < r + 1 := by positivity
  have B1 : (0 : ℝ) < B := by exact_mod_cast B0
  have B2 : (B : ℝ) ≤ 8 := by exact_mod_cast B8
  have r2 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  refine ⟨25 / 2 * B / (r + 1), by positivity, ?_, ?_, num R0 (by positivity) (div_mul_cancel₀ _ R0.ne') ?_ x1 x2 f1 f2 lc e1 lp'⟩
  · rw [div_le_iff₀ R0]; linarith only [B2, r2]
  · rw [div_le_div_iff₀ R0 b0]; linarith only [r1]
  · simp only [ev2, ev1] at key
    push_cast at key
    refine key.trans (le_of_eq (by ring))

end Mathri.Special.BesselN.F32
