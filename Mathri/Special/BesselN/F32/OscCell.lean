/-
The kernel check of a cell of the table of `P` or `Q` (`oCellOK`): the binary64 coefficients give a polynomial of the place `t`, `s` in the
cell that is within `e/2^50` of the polynomial with the integer matrix `Z` (`PZ`, `QZ` of `Mathri.Special.BesselN.OscCert`) at
`a = (i + (1 + t)/2)/4`, `b = (j + (1 + s)/2)/4` (`oCellOK_spec`). Both are written as polynomials of `(1 + t)/2` and `(1 + s)/2` (`cmp2`),
and `Mathri.Special.BesselN.Box` bounds the difference.
-/
module

public import Mathri.Special.BesselN.OscRes
public import Mathri.Special.BesselN.F32.RowsPack
public import Mathri.Special.RiemannZeta.F32.Row

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselN FloatLib.Floats

set_option exponentiation.threshold 2000

theorem ev1_ev (x : ℝ) : ∀ p : List ℤ, ev1 x p = ev p x
  | [] => rfl
  | c :: p => by rw [ev1, ev, ev1_ev x p]

/-! ## Two variables -/

private theorem zip_ev (a b : ℝ) : ∀ (r : List ℤ) (C : List (List ℤ)), r.length = C.length →
    ev2 b a (List.zipWith List.cons r C) = ev1 b r + a * ev2 b a C
  | [], [], _ => by simp [ev2, ev1]
  | c :: r, l :: C, h => by
    have := zip_ev a b r C (by simpa using h)
    rw [List.zipWith_cons_cons, ev2, this, ev2, ev1, ev1]; ring

/-- The rows and the columns change places. -/
theorem cols_ev (a b : ℝ) (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) → ev2 b a (cols m M) = ev2 a b M
  | [], _ => by
    rw [cols, ev2]
    clear * -
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, ev2, ih, ev1]; ring
  | r :: M, h => by
    have hM := fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [cols, zip_ev _ _ _ _ (by rw [h r List.mem_cons_self, cols_length m M hM]), cols_ev a b m M hM, ev2]

theorem cols_len (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) → ∀ c ∈ cols m M, c.length = M.length
  | [], _, c, hc => by rw [List.eq_of_mem_replicate hc]; rfl
  | r :: M, h, c, hc => by
    have hM := fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [cols] at hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    rw [List.getElem_zipWith, List.length_cons, List.length_cons, cols_len m M hM _ (List.getElem_mem _)]

/-- `2^(s·(m - 1) + s·(l - 1))·M((b₁ + c·α)/2^s, (b₂ + c·β)/2^s)` for `l` rows of `m`, as a polynomial of `β` and `α`. -/
def cmp2 (s : ℕ) (b₁ b₂ c : ℤ) (m : ℕ) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (M.map (comp s b₂ c)) fun R => force2 (cols m R) fun C => C.map (comp s b₁ c)

theorem compM_ev (s : ℕ) (b c : ℤ) (l : ℕ) (x y : ℝ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = l) →
    2 ^ s * ev2 x y (M.map (comp s b c)) = 2 ^ (s * l) * ev2 x ((b + c * y) / 2 ^ s) M
  | [], _ => by simp [ev2]
  | r :: M, h => by
    have ih := compM_ev s b c l x y M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have e := ev_comp s b c y r
    rw [h r List.mem_cons_self] at e
    rw [List.map_cons, ev2, ev2, ev1_ev, ev1_ev]
    linear_combination e + x * ih

theorem cmp2_ev (s : ℕ) (b₁ b₂ c : ℤ) (m : ℕ) (M : List (List ℤ)) (h : ∀ r ∈ M, r.length = m) (α β : ℝ) :
    2 ^ s * (2 ^ s * ev2 β α (cmp2 s b₁ b₂ c m M)) =
      2 ^ (s * m) * (2 ^ (s * M.length) * ev2 ((b₁ + c * α) / 2 ^ s) ((b₂ + c * β) / 2 ^ s) M) := by
  have h' : ∀ r ∈ M.map (comp s b₂ c), r.length = m := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr; rw [comp_length, h p hp]
  have l := cols_len m _ h'
  rw [List.length_map] at l
  rw [cmp2, force2_eq, force2_eq, compM_ev s b₁ c M.length β α _ l, cols_ev _ _ m _ h']
  have := compM_ev s b₂ c m ((b₁ + c * α) / 2 ^ s) β M h
  linear_combination 2 ^ (s * M.length) * this

/-! ## The check -/

/-- The rows of the coefficients of a cell. -/
def rows4 (ws : List ℕ) : List (List ℕ) := [ws.take 5, (ws.drop 5).take 5, (ws.drop 10).take 4, (ws.drop 14).take 2]

/-- `Σ t^i·(row i at s)`. -/
noncomputable def tv (t s : ℝ) : List (List ℕ) → ℝ
  | [] => 0
  | r :: R => pvF (fls r) s + t * tv t s R

def intsOK (r : List ℕ) (p : List ℤ) : Bool := wordsOK 120 r p && decide (l1 p ≤ 2 * 2 ^ 120)

/-- The difference of the two polynomials, in units of `2^-120`. -/
def diffM (Z N : List (List ℤ)) (i j : ℤ) : List (List ℤ) :=
  force2 (cmp2 2 i j 1 15 Z) fun A => force2 (cmp2 0 (-1) (-1) 2 5 (N.map (pad 5))) fun B => ad2 (-(2 ^ 24)) B A

/-- The matrix in units `2^50` times as large, rounded down. -/
def flM (D : List (List ℤ)) : List (List ℤ) := D.map fun r => r.map fun c => Int.ediv c (2 ^ 50)

/-- The number of entries. -/
def cnt : List (List ℤ) → ℕ
  | [] => 0
  | r :: D => Nat.add r.length (cnt D)

private theorem fl1 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ r : List ℤ, 2 ^ 50 * ev1 x (r.map fun c => Int.ediv c (2 ^ 50)) ≤ ev1 x r ∧
    ev1 x r ≤ 2 ^ 50 * ev1 x (r.map fun c => Int.ediv c (2 ^ 50)) + 2 ^ 50 * r.length
  | [] => by simp [ev1]
  | c :: r => by
    obtain ⟨a, b⟩ := fl1 h0 h1 r
    have p : ((Int.ediv c (2 ^ 50) : ℤ) : ℝ) * 2 ^ 50 ≤ c := by exact_mod_cast Int.ediv_mul_le c (by norm_num)
    have q : (c : ℝ) ≤ (Int.ediv c (2 ^ 50) : ℤ) * 2 ^ 50 + 2 ^ 50 := by
      have := Int.lt_ediv_add_one_mul_self c (by norm_num : (0 : ℤ) < 2 ^ 50)
      have : c ≤ Int.ediv c (2 ^ 50) * 2 ^ 50 + 2 ^ 50 := by change c < (Int.ediv c (2 ^ 50) + 1) * 2 ^ 50 at this; linarith only [this]
      exact_mod_cast this
    have l0 : (0 : ℝ) ≤ 2 ^ 50 * r.length := by positivity
    have a' := mul_le_mul_of_nonneg_left a h0
    have b' := mul_le_mul_of_nonneg_left b h0
    have l := mul_le_of_le_one_left l0 h1
    rw [List.map_cons, ev1, ev1, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [p, a']
    · linarith only [q, b', l]

theorem fl_ev {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) : ∀ D : List (List ℤ),
    2 ^ 50 * ev2 x y (flM D) ≤ ev2 x y D ∧ ev2 x y D ≤ 2 ^ 50 * ev2 x y (flM D) + 2 ^ 50 * cnt D
  | [] => by simp [flM, ev2, cnt]
  | r :: D => by
    obtain ⟨a, b⟩ := fl_ev x0 x1 y0 y1 D
    obtain ⟨p, q⟩ := fl1 y0 y1 r
    have l0 : (0 : ℝ) ≤ 2 ^ 50 * cnt D := by positivity
    have a' := mul_le_mul_of_nonneg_left a x0
    have b' := mul_le_mul_of_nonneg_left b x0
    have l := mul_le_of_le_one_left l0 x1
    have e : ((cnt (r :: D) : ℕ) : ℝ) = r.length + cnt D := by rw [cnt]; exact Nat.cast_add _ _
    rw [e, show flM (r :: D) = (r.map fun c => Int.ediv c (2 ^ 50)) :: flM D from rfl, ev2, ev2]
    constructor
    · linarith only [p, a']
    · linarith only [q, b', l]

/-- **The check** of the cell `i`, `j`: `ws` are the 16 words, `Z` has 10 rows of 15. -/
def oCellOK (Z : List (List ℤ)) (ws : List ℕ) (i j : ℤ) (e : ℕ) : Bool :=
  force2 ((rows4 ws).map fun r => r.map (wz 120)) fun N =>
    (List.zipWith intsOK (rows4 ws) N).all id && decide (Z.length = 10 ∧ Z.all (fun r => decide (r.length = 15)) = true ∧
      (N.map (pad 5)).all (fun r => decide (r.length = 5)) = true) &&
    force2 (diffM Z N i j) fun D => decide (cnt D ≤ 256) && force2 (flM D) fun D =>
      nnOK 10 2 [1, 2] ((ad2 1 [[e * 2 ^ 20 - 256]] D).map (pad 10)) && nnOK 10 2 [1, 2] ((ad2 (-1) [[e * 2 ^ 20 - 256]] D).map (pad 10))

private theorem tv_ev (t s : ℝ) : ∀ (R : List (List ℕ)) (N : List (List ℤ)), (List.zipWith intsOK R N).all id = true → R.length = N.length →
    2 ^ 120 * tv t s R = ev2 t s N ∧ ∀ r ∈ R, (∀ c ∈ fls r, Fin64 c) ∧ absF (fls r) ≤ 2
  | [], [], _, _ => ⟨by simp [tv, ev2], fun r hr => absurd hr List.not_mem_nil⟩
  | r :: R, p :: N, h, hl => by
    rw [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨i1, i2⟩ := tv_ev t s R N h.2 (by simpa using hl)
    have h1 : intsOK r p = true := h.1
    rw [intsOK, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨f, w, l⟩ := wordsOK_spec h1.1
    refine ⟨?_, fun q hq => ?_⟩
    · rw [tv, ev2, ev1_ev, ← w s, ← i1]; ring
    · rcases List.mem_cons.1 hq with rfl | hq
      · refine ⟨f, le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 120)⟩
        rw [l, mul_comm]; exact_mod_cast h1.2
      · exact i2 q hq

theorem oCellOK_spec {Z : List (List ℤ)} {ws : List ℕ} {i j : ℤ} {e : ℕ} (h : oCellOK Z ws i j e = true) :
    (∀ r ∈ rows4 ws, (∀ c ∈ fls r, Fin64 c) ∧ absF (fls r) ≤ 2) ∧ ∀ t s : ℝ, |t| ≤ 1 → |s| ≤ 1 →
      |tv t s (rows4 ws) - ev2 ((i + (1 + t) / 2) / 4) ((j + (1 + s) / 2) / 4) Z / 2 ^ 50| ≤ (e : ℝ) / 2 ^ 50 := by
  rw [oCellOK, force2_eq] at h
  set N := (rows4 ws).map fun r => r.map (wz 120)
  simp only [force2_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, l1, l2, l3⟩, lc, h2, h3⟩ := h
  have lN : (rows4 ws).length = N.length := by simp [N]
  refine ⟨(tv_ev 0 0 _ N h1 lN).2, fun t s ht hs => ?_⟩
  have l2 : ∀ r ∈ Z, r.length = 15 := fun r hr => of_decide_eq_true (List.all_eq_true.1 l2 r hr)
  have l3 : ∀ r ∈ N.map (pad 5), r.length = 5 := fun r hr => of_decide_eq_true (List.all_eq_true.1 l3 r hr)
  have l4 : (N.map (pad 5)).length = 4 := by simp [N, rows4]
  have e1 := (tv_ev t s _ N h1 lN).1
  obtain ⟨t0, t1⟩ := abs_le.1 ht
  obtain ⟨s0, s1⟩ := abs_le.1 hs
  have a0 : 0 ≤ (1 + t) / 2 := by linarith only [t0]
  have a1 : (1 + t) / 2 ≤ 1 := by linarith only [t1]
  have b0 : 0 ≤ (1 + s) / 2 := by linarith only [s0]
  have b1 : (1 + s) / 2 ≤ 1 := by linarith only [s1]
  have p := nnOK_spec h2 b0 b1 a0 a1
  have q := nnOK_spec h3 b0 b1 a0 a1
  have eA := cmp2_ev 2 i j 1 15 Z l2 ((1 + t) / 2) ((1 + s) / 2)
  have eB := cmp2_ev 0 (-1) (-1) 2 5 (N.map (pad 5)) l3 ((1 + t) / 2) ((1 + s) / 2)
  rw [l1] at eA
  rw [l4, pad2_ev] at eB
  rw [pad2_ev, ad2_ev] at p q
  obtain ⟨f1, f2⟩ := fl_ev b0 b1 a0 a1 (diffM Z N i j)
  have lc : ((cnt (diffM Z N i j) : ℕ) : ℝ) ≤ 256 := by exact_mod_cast lc
  generalize ((cnt (diffM Z N i j) : ℕ) : ℝ) = cn at *
  generalize ev2 _ _ (flM (diffM Z N i j)) = Fl at *
  rw [diffM, force2_eq, force2_eq, ad2_ev] at f1 f2
  have et : (((-1 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) * ((1 + t) / 2)) / 2 ^ 0 = t := by push_cast; ring
  have es : (((-1 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) * ((1 + s) / 2)) / 2 ^ 0 = s := by push_cast; ring
  rw [et, es, ← e1] at eB
  have ea : ((i : ℝ) + ((1 : ℤ) : ℝ) * ((1 + t) / 2)) / 2 ^ 2 = (i + (1 + t) / 2) / 4 := by push_cast; ring
  have eb : ((j : ℝ) + ((1 : ℤ) : ℝ) * ((1 + s) / 2)) / 2 ^ 2 = (j + (1 + s) / 2) / 4 := by push_cast; ring
  rw [ea, eb] at eA
  generalize ev2 _ _ (cmp2 2 i j 1 15 Z) = A at *
  generalize ev2 _ _ (cmp2 0 (-1) (-1) 2 5 (N.map (pad 5))) = B at *
  generalize ev2 _ _ Z = V at *
  generalize tv t s (rows4 ws) = W at *
  have eA : A = 2 ^ 46 * V := by norm_num at eA ⊢; linarith only [eA]
  have eB : B = 2 ^ 120 * W := by norm_num at eB ⊢; linarith only [eB]
  rw [eA, eB] at f1 f2
  simp only [ev2, ev1] at p q
  push_cast at p q f1 f2
  rw [abs_le]
  constructor
  · norm_num at p f1 ⊢; linarith only [p, f1]
  · norm_num at q f2 ⊢; linarith only [q, f2, lc]

/-- `√(p² + q²) + 3.29·6824248·(u + g/3) ≤ K` in the cell, in units of `2^-50`; `u + g/3 ≤ (375·(i + 1) + 101·(j + 1))/12000`. -/
def sumOK (K p q i j : ℕ) : Bool :=
  forceN (329 * 6824248 * (375 * (i + 1) + 101 * (j + 1))) fun c =>
    decide (c ≤ K * 1200000) && decide ((p ^ 2 + q ^ 2) * 1200000 ^ 2 ≤ (K * 1200000 - c) ^ 2)

theorem sumOK_spec {K p q i j : ℕ} (h : sumOK K p q i j = true) {x y : ℝ} (hx : x ≤ (i + 1) / 32) (hy : y ≤ 101 / 1000 * ((j + 1) / 4)) :
    √((p : ℝ) ^ 2 + (q : ℝ) ^ 2) + 329 / 100 * 6824248 * (x + y / 3) ≤ K := by
  rw [sumOK, forceN_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ((329 * 6824248 * (375 * (i + 1) + 101 * (j + 1)) : ℕ) : ℝ) ≤ (K * 1200000 : ℕ) := by exact_mod_cast h1
  have h2' : (((p ^ 2 + q ^ 2) * 1200000 ^ 2 : ℕ) : ℝ) ≤
      ((K * 1200000 : ℕ) - (329 * 6824248 * (375 * (i + 1) + 101 * (j + 1)) : ℕ) : ℝ) ^ 2 := by
    rw [← Nat.cast_sub h1]; exact_mod_cast h2
  push_cast at h1' h2'
  have : √((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤ K - 329 * 6824248 * (375 * (i + 1) + 101 * (j + 1)) / 1200000 := by
    rw [Real.sqrt_le_left (by linarith only [h1'])]
    linarith only [h2']
  linarith only [this, hx, hy]

/-- The words of the cell `q`. -/
def cw (T : List (BitVec 64)) (q : ℕ) : List ℕ := (List.range 16).map fun k => (T.getD (16 * q + k) 0).toNat

end Mathri.Special.BesselN.F32
