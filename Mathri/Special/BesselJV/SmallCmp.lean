/-
One row of the small region: the program's tables of `G` and `H` against `J_v` and `Y_v`, with the bounds that `Mathri.Special.BesselJV.Refl` asks for
(`row_out`), from checks of integer polynomials on a grid of `a = 16y/N` and `s = 2|μ|`.
-/
module

public import Mathri.Special.BesselJV.SmallM
import Mathri.Special.BesselN.F32.OscCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Finset Mathri.Special.BesselN Mathri.Special.BesselV

/-- `n` rows of `k`. -/
def shp (n k : ℕ) (M : List (List ℤ)) : List (List ℤ) := (ad2 1 M (List.replicate n [])).map (cut k)

theorem shp_ev (n k : ℕ) (a b : ℝ) (M : List (List ℤ)) : ev2 a b (shp n k M) = ev2 a b M := by
  rw [shp, cut2_ev, ad2_ev, repl_ev]; simp

/-- The transpose of a table whose rows have at most `w` entries. -/
def tr (w : ℕ) (M : List (List ℤ)) : List (List ℤ) := cols w (M.map (pad w))

theorem tr_ev {w : ℕ} {M : List (List ℤ)} (h : (M.all fun r => decide (r.length ≤ w)) = true) (a b : ℝ) : ev2 b a (tr w M) = ev2 a b M := by
  have l : ∀ r ∈ M.map (pad w), r.length = w := fun r hr => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    have := of_decide_eq_true (List.all_eq_true.1 h s hs)
    simp only [pad, List.length_append, List.length_replicate]; omega
  rw [tr, F32.cols_ev _ _ w _ l]
  clear l h
  induction M with
  | nil => rfl
  | cons r M ih => rw [List.map_cons, ev2, ih, ev2, pad_ev]

theorem tr_len (w : ℕ) (M : List (List ℤ)) : (tr w M).length = w := by
  rw [tr]
  induction M with
  | nil => simp [cols]
  | cons r M ih =>
    rw [List.map_cons, cols, List.length_zipWith, ih]
    simp only [pad, List.length_append, List.length_replicate]; omega

theorem tr_row (w : ℕ) (M : List (List ℤ)) : ((tr w M).all fun r => decide (r.length ≤ M.length)) = true := by
  refine List.all_eq_true.2 fun r hr => decide_eq_true ?_
  rw [tr] at hr
  induction M generalizing r with
  | nil => obtain ⟨-, rfl⟩ := List.mem_replicate.1 hr; simp
  | cons s M ih =>
    rw [List.map_cons, cols, List.mem_iff_getElem] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    rw [List.getElem_zipWith, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (ih _ (List.getElem_mem _))

structure RowC where
  k : ℕ
  m : ℕ
  σ : ℤ
  D : ℤ
  S : List ℤ
  E : List ℤ
  JM : List (List ℤ)
  J1 : List (List ℤ)
  HM : List (List ℤ)
  H1 : List (List ℤ)
  RJ : List (List ℕ)
  RJD : List (List ℕ)
  RH : List (List ℕ)
  RHD : List (List ℕ)
  tG : ℕ
  RG : List (List ℕ)
  tH : ℕ
  RP : List (List ℕ)
  QT : List (List ℚ)
  eJ : List ℚ
  eJ1 : List ℚ
  eH : List ℚ
  eH1 : List ℚ
  bG : ℚ
  bH : ℚ

namespace RowC
variable (c : RowC)

def N : ℕ := (c.k + 1) ^ 2 + 136
/-- The piece of `G`, and its `y`-range. -/
def gi : ℕ := if c.k < 6 then 0 else 1
def gd : ℕ := if c.k < 6 then 43 else 70
def Y : ℚ := c.N / 16

def jd : List (List ℤ) := shp 26 21 (ad2 (-1) (mAB (8 * c.m) 0 (4 * c.σ) 0 c.JM) (mAB 0 c.N 0 0 c.J1))
def hd : List (List ℤ) := shp 26 21 (ad2 1 (mAB (8 * c.m) 0 (4 * c.σ) 0 c.HM) (if c.k < 2 then c.H1.map (fun r => r.map (16 * ·)) else mAB 0 c.N 0 0 c.H1))
def dg (NG : List (List ℤ)) : List (List ℤ) :=
  force2 NG fun NG => force2 (tr 16 NG) fun T => difM (-(2 * c.gd)) c.N (2 * c.gd) (2 * c.m - 3 * (2 * c.gi + 1)) c.σ 3 NG.length 56 26 21 T c.JM
def dh (NH : List (List ℤ)) : List (List ℤ) :=
  force2 NH fun NH => force2 (tr 16 NH) fun T => difM (-1) 2 1 (4 * c.m - 2 * c.k - 1) (2 * c.σ) 1 NH.length 72 26 21 T (c.HM.map fun r => r.map ((-1) ^ c.m * ·))

/-- The edges in `y`, and the greatest `y` of a cell. -/
def yE (j : ℕ) : ℚ := c.Y * c.E.getD j 0 / c.D
def yU (j : ℕ) : ℚ := c.yE (j + 1)

/-! The numbers of a cell. `xJ`, …: the errors of the matrices, by the cells of `y`. -/
def xJ (j : ℕ) : ℚ := c.eJ.getD j 0
def xJ1 (j : ℕ) : ℚ := c.eJ1.getD j 0
def xH (j : ℕ) : ℚ := c.eH.getD j 0
def xH1 (j : ℕ) : ℚ := c.eH1.getD j 0
def rj (i j : ℕ) : ℚ := rAt c.RJ i j / 2 ^ 64 + c.xJ j
def rjd (i j : ℕ) : ℚ := rAt c.RJD i j / 2 ^ 67 + ((c.m + 1 / 2) * c.xJ j + 2 * c.yU j * c.xJ1 j)
def Q (i j : ℕ) : ℚ := (c.QT.getD i []).getD j 0
def q (i j : ℕ) : ℚ := 31831 / 100000 * c.Q i j
def rh (i j : ℕ) : ℚ := rAt c.RH i j / 2 ^ 48 + c.xH j + c.q i j * c.rj i j
def rhd (i j : ℕ) : ℚ := rAt c.RHD i j / 2 ^ 51 + ((c.m + 1 / 2) * c.xH j + (if c.k < 2 then 2 else 2 * c.yU j) * c.xH1 j) + c.q i j * c.rjd i j
def mJ (i j : ℕ) : ℚ := max (c.rjd i j) (c.rj i j / 2)
def mY (i j : ℕ) : ℚ := max (c.rhd i j) (c.rh i j / 2)
def fG (NG : List (List ℤ)) : ℚ := (2 * c.gd) ^ 15 * 3 ^ (NG.length - 1) * 2 ^ 120
def dG (NG : List (List ℤ)) (i j : ℕ) : ℚ := rAt c.RG i j * 2 ^ c.tG / c.fG NG + c.xJ j
def dH (i j : ℕ) : ℚ := rAt c.RP i j * 2 ^ c.tH / 2 ^ 120 + c.xH j

/-- The least `min(m, v)` and the greatest `μ`, at least 0, of a strip. -/
def pL (i : ℕ) : ℚ := if c.σ = 1 then c.m else c.m - c.S.getD (i + 1) 0 / (2 * c.D)
def nU (i : ℕ) : ℚ := if c.σ = 1 then c.S.getD (i + 1) 0 / (2 * c.D) else 0

/-- The errors of `G` and `Y`, all told. -/
def tG' (NG : List (List ℤ)) (i j : ℕ) : ℚ := c.dG NG i j + c.bG
def tY (NG : List (List ℤ)) (i j : ℕ) : ℚ := c.dH i j + c.bH + c.q i j * c.tG' NG i j + 3 / 2 * c.Q i j * c.rj i j / 2 ^ 33

/-- The bound's part with `|f|`, and both parts together: `ε` and `2ε` are what `Mathri.Special.BesselJV.aL` allows. -/
def finOK (NG : List (List ℤ)) (ε : ℚ) : Bool :=
  (List.range (c.S.length - 1)).all fun i => (List.range (c.E.length - 1)).all fun j =>
    qOK c.m (c.pL i) (c.nU i) (c.yE j) (c.yE (j + 1)) (c.Q i j) && decide (1 / 16 ≤ c.Q i j) &&
    decide (15708 / 10000 * (c.mJ i j * c.tY NG i j + c.mY i j * c.tG' NG i j + 7 * (c.mJ i j * c.mY i j) / 2 ^ 35) ≤ ε ∧
      15708 / 10000 * ((c.mJ i j + c.rj i j) * c.tY NG i j + (c.mY i j + c.rh i j) * c.tG' NG i j + 21 * (c.mJ i j * c.mY i j) / 2 ^ 35) ≤ 2 * ε)

/-- Everything but the boxes. -/
def okA (P : List (List ℤ)) (L L' : List (List ℤ × ℕ)) (NG NH : List (List ℤ)) : Bool :=
  decide (0 < c.D ∧ c.S.getD 0 1 = 0 ∧ c.S.getD (c.S.length - 1) 0 = c.D ∧ 2 ≤ c.S.length ∧ 2 ≤ c.E.length ∧ 0 ≤ c.E.getD 0 (-1) ∧
    c.E.getD (c.E.length - 1) 0 = c.D ∧ c.m + c.JM.length ≤ P.length ∧ c.m + 1 + c.J1.length ≤ P.length ∧
    c.HM.length = L.length ∧ c.H1.length = L'.length ∧ c.m ≤ L.length ∧ 0 < NG.length ∧ 0 < NH.length) &&
  decide (0 ≤ c.bG ∧ 0 ≤ c.bH) &&
  ((List.range (c.E.length - 1)).all fun j => decide (4 * c.yU j ≤ (c.JM.length + 1) * (c.m + c.JM.length + 1) ∧
    4 * c.yU j ≤ (c.J1.length + 1) * (c.m + 1 + c.J1.length + 1) ∧ 4 * c.yU j ≤ (L.length - c.m + 1) * (L.length + 1) ∧
    10 * c.JM.length / 2 ^ 64 + jE c.m (c.yU j) c.JM.length ≤ c.xJ j ∧ 10 * c.J1.length / 2 ^ 64 + jE (c.m + 1) (c.yU j) c.J1.length ≤ c.xJ1 j ∧
    10 * c.HM.length / 2 ^ 48 + rowE c.m (c.yU j) L ≤ c.xH j)) &&
  (NG.all fun r => decide (r.length ≤ 16)) && (NH.all fun r => decide (r.length ≤ 16))

/-- The neighbour, `m'` its integer. -/
def okB (m' : ℕ) (L' : List (List ℤ × ℕ)) : Bool :=
  decide ((if c.k < 2 then m' = c.m + 1 else c.m = m' + 1) ∧ (c.k < 2 ∨ 1 ≤ m' ∨ c.σ = 1) ∧ m' ≤ L'.length) &&
  (List.range (c.E.length - 1)).all fun j => decide (4 * c.yU j ≤ (L'.length - m' + 1) * (L'.length + 1) ∧
    10 * c.H1.length / 2 ^ 48 + rowE m' (c.yU j) L' ≤ c.xH1 j)

end RowC

/-- What a row says at one point: `J` and `Y` with their powers of `t` taken off, `δ` the tables' errors. -/
structure RowAt (m k : ℕ) (gi gd : ℕ) (NG NH : List (List ℤ)) (bG bH ε : ℝ) (μ x : ℝ) : Prop where
  out : ∃ mJ mY Q dG dH bJ bY : ℝ, 0 ≤ mJ ∧ 0 ≤ mY ∧ 1 / 16 ≤ Q ∧ 0 ≤ dG ∧ 0 ≤ dH ∧ |jdh m μ x| ≤ mJ ∧ |jh m μ x| ≤ bJ ∧ bJ ≤ 2 * mJ ∧ |ydh m μ x| ≤ mY ∧
    |yh m μ x| ≤ bY ∧ bY ≤ 2 * mY ∧
    |qh m μ (x / 2)| ≤ 31831 / 100000 * Q ∧ |(x / 2) ^ (m + μ) * (x / 2) ^ (m + μ) * lam μ (x / 2)| ≤ Q ∧
    |ev2 (2 / 3 * (m + μ) - (2 * gi + 1)) (8 / gd * (x ^ 2 / 4) - 1) NG / 2 ^ 120 - jh m μ x| ≤ dG ∧
    |ev2 (4 * (m + μ) - (2 * k + 1)) (32 / ((k + 1) ^ 2 + 136) * (x ^ 2 / 4) - 1) NH / 2 ^ 120 + qh m μ (x / 2) * jh m μ x - yh m μ x| ≤ dH ∧
    15708 / 10000 * (mJ * (dH + bH + 31831 / 100000 * Q * (dG + bG) + 3 / 2 * Q * bJ / 2 ^ 33) + mY * (dG + bG) + 7 * (mJ * mY) / 2 ^ 35) ≤ ε ∧
    15708 / 10000 * ((mJ + bJ) * (dH + bH + 31831 / 100000 * Q * (dG + bG) + 3 / 2 * Q * bJ / 2 ^ 33) + (mY + bY) * (dG + bG) + 21 * (mJ * mY) / 2 ^ 35) ≤ 2 * ε

private theorem tri {a b c e₁ e₂ : ℝ} (h1 : |a - b| ≤ e₁) (h2 : |b - c| ≤ e₂) : |a - c| ≤ e₁ + e₂ := by
  have := abs_add_le (a - b) (b - c)
  rw [show a - b + (b - c) = a - c by ring] at this
  linarith only [this, h1, h2]

private theorem lcomb {p q u v e₁ e₂ A B : ℝ} (hp : |p| ≤ A) (hq : |q| ≤ B) (hu : |u| ≤ e₁) (hv : |v| ≤ e₂) : |p * u + q * v| ≤ A * e₁ + B * e₂ := by
  have a := mul_le_mul hp hu (abs_nonneg _) ((abs_nonneg _).trans hp)
  have b := mul_le_mul hq hv (abs_nonneg _) ((abs_nonneg _).trans hq)
  have t := abs_add_le (p * u) (q * v)
  rw [abs_mul, abs_mul] at t
  linarith only [a, b, t]

private theorem of_sub {a b e r : ℝ} (h : |a - b| ≤ e) (hb : |b| ≤ r) : |a| ≤ r + e := by
  linarith only [abs_sub_abs_le_abs_sub a b, h, hb]

/-- **A row**, from its checks. -/
theorem row_out {c : RowC} {P Q : List (List ℤ)} {S : List ℤ} {L L' : List (List ℤ × ℕ)} {NG NH : List (List ℤ)} {m' : ℕ} {ε : ℚ}
    (HS : ∀ s : ℝ, 0 < s → s ≤ 1 → Side (c.σ * s / 2) s P Q S) (hσ : c.σ = 1 ∨ c.σ = -1) (A : c.okA P L L' NG NH = true) (B : c.okB m' L' = true)
    (r1 : rowOK P Q S c.σ c.m 0 L = true) (r2 : rowOK P Q S c.σ m' 0 L' = true)
    (k1 : jOKm P c.m c.N c.JM = true) (k2 : jOKm P (c.m + 1) c.N c.J1 = true) (k3 : hOKm c.N L c.HM = true) (k4 : hOKm c.N L' c.H1 = true)
    (b1 : bxG 20 c.D c.S c.E c.RJ (shp 26 21 c.JM) = true) (b2 : bxG 20 c.D c.S c.E c.RJD c.jd = true) (b3 : bxG 20 c.D c.S c.E c.RH (shp 26 21 c.HM) = true)
    (b4 : bxG 20 c.D c.S c.E c.RHD c.hd = true) (b5 : bxS c.tG 20 c.D c.S c.E c.RG (c.dg NG) = true) (b6 : bxS c.tH 20 c.D c.S c.E c.RP (c.dh NH) = true)
    (F : c.finOK NG ε = true) {s x : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hx : 0 < x) (y0 : (c.yE 0 : ℝ) ≤ x ^ 2 / 4) (y1 : x ^ 2 / 4 ≤ c.Y) :
    RowAt c.m c.k c.gi c.gd NG NH c.bG c.bH ε (c.σ * s / 2) x := by
  obtain ⟨⟨⟨⟨A1, g0, g1⟩, A2⟩, A3⟩, A4⟩ : (((_ ∧ _) ∧ _) ∧ _) ∧ _ := by
    rw [RowC.okA] at A; simpa only [Bool.and_eq_true, decide_eq_true_eq] using A
  obtain ⟨D0, S0, S1, S2, E2, E0, E1, l1, l2, h1, h2, m1, n1, n2⟩ := A1
  rw [RowC.okB, Bool.and_eq_true, decide_eq_true_eq] at B
  obtain ⟨⟨m2, m4, m3⟩, B⟩ := B
  have D0' : (0 : ℝ) < c.D := by exact_mod_cast D0
  set y := x ^ 2 / 4 with hy
  have yp : 0 < y := by positivity
  have N0 : (0 : ℝ) < c.N := by rw [RowC.N]; positivity
  have YN : (c.Y : ℝ) = c.N / 16 := by rw [RowC.Y]; push_cast; ring
  -- the cell
  set a := 16 * y / c.N with ha
  have hya : 16 * y = c.N * a := by rw [ha]; field_simp
  have hz : 16 * y = ((c.N : ℤ) : ℝ) * a := by push_cast; exact hya
  have a0 : 0 ≤ a := by positivity
  have a1 : a ≤ 1 := by rw [ha, div_le_one N0]; linarith only [y1, YN]
  obtain ⟨i, hi, i0, i1⟩ := cell_of (E := c.S) (y := c.D * s) (c.S.length - 2) (by omega)
    (by have : c.S.getD 0 0 = 0 := by
          match h : c.S, S2 with
          | _ :: _, _ => rw [h] at S0; simpa using S0
        rw [this, Int.cast_zero]; positivity)
    (by rw [show c.S.length - 2 + 1 = c.S.length - 1 by omega, S1]; exact mul_le_of_le_one_right D0'.le s1)
  have yj : ∀ j, (c.yE j : ℝ) = c.N / 16 * c.E.getD j 0 / c.D := fun j => by rw [RowC.yE]; push_cast; rw [YN]
  obtain ⟨j, hj, j0, j1⟩ := cell_of (E := c.E) (y := c.D * a) (c.E.length - 2) (by omega)
    (by rw [yj, div_le_iff₀ D0'] at y0
        have : (c.N : ℝ) * c.E.getD 0 0 ≤ c.N * (c.D * a) := by linear_combination 16 * y0 + (c.D : ℝ) * hya
        exact le_of_mul_le_mul_left this N0)
    (by rw [show c.E.length - 2 + 1 = c.E.length - 1 by omega, E1]; exact mul_le_of_le_one_right D0'.le a1)
  obtain ⟨Y1, Y2, Y3, e1, e2, e3⟩ := of_decide_eq_true (List.all_eq_true.1 A2 j (List.mem_range.2 (by omega)))
  obtain ⟨Y4, e4⟩ := of_decide_eq_true (List.all_eq_true.1 B j (List.mem_range.2 (by omega)))
  have F := List.all_eq_true.1 (List.all_eq_true.1 F i (List.mem_range.2 (by omega))) j (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at F
  obtain ⟨⟨F1, F3⟩, F2, F4⟩ := F
  have sg : (c.σ : ℝ) = 1 ∨ (c.σ : ℝ) = -1 := by rcases hσ with h | h <;> rw [h] <;> simp
  set μ := (c.σ : ℝ) * s / 2 with hμ
  have μa : |μ| ≤ 1 / 2 := by rw [abs_le]; rcases sg with h | h <;> rw [hμ, h] <;> constructor <;> linarith only [s0, s1]
  have va : |(c.m : ℝ) + μ| ≤ c.m + 1 / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg c.m)]; linarith only [μa]
  have y1 : y ≤ (c.yU j : ℝ) := by rw [RowC.yU, yj, le_div_iff₀ D0']; linear_combination (c.N / 16 : ℝ) * j1 + (c.D / 16 : ℝ) * hya
  have Y0 : (0 : ℝ) ≤ c.yU j := yp.le.trans y1
  -- the matrices against the functions
  have dj0 : |ev2 a s c.JM / 2 ^ 64 - jh c.m μ x| ≤ (c.xJ j : ℝ) := by
    refine (tri (jOKm_spec k1 hz a0 a1 s0 s1) (jraw HS l1 hx y1 Y1 s0 s1)).trans ?_
    have : ((10 * c.JM.length / 2 ^ 64 + jE c.m (c.yU j) c.JM.length : ℚ) : ℝ) ≤ c.xJ j := by exact_mod_cast e1
    push_cast at this; exact this
  have dj1 : |ev2 a s c.J1 / 2 ^ 64 - jh (c.m + 1) μ x| ≤ (c.xJ1 j : ℝ) := by
    refine (tri (jOKm_spec k2 hz a0 a1 s0 s1) (jraw HS l2 hx y1 (by push_cast; exact Y2) s0 s1)).trans ?_
    have : ((10 * c.J1.length / 2 ^ 64 + jE (c.m + 1) (c.yU j) c.J1.length : ℚ) : ℝ) ≤ c.xJ1 j := by exact_mod_cast e2
    push_cast at this; exact this
  have cH := hOKm_spec k3 h1 hz a0 a1 s0 s1
  have cH1 := hOKm_spec k4 h2 hz a0 a1 s0 s1
  have yr := yraw HS (by rcases hσ with h | h <;> rw [h] <;> norm_num) r1 m1 hx y1 Y3 s0 s1
  have yr1 := yraw HS (by rcases hσ with h | h <;> rw [h] <;> norm_num) r2 m3 hx y1 Y4 s0 s1
  rw [← hμ] at yr yr1
  have e3 : (10 * c.HM.length : ℝ) / 2 ^ 48 + rowE c.m (c.yU j) L ≤ (c.xH j : ℝ) := by
    have : ((10 * c.HM.length / 2 ^ 48 + rowE c.m (c.yU j) L : ℚ) : ℝ) ≤ c.xH j := by exact_mod_cast e3
    push_cast at this; exact this
  have e4 : (10 * c.H1.length : ℝ) / 2 ^ 48 + rowE m' (c.yU j) L' ≤ (c.xH1 j : ℝ) := by
    have : ((10 * c.H1.length / 2 ^ 48 + rowE m' (c.yU j) L' : ℚ) : ℝ) ≤ c.xH1 j := by exact_mod_cast e4
    push_cast at this; exact this
  -- the boxes
  have B1 := bxG_spec b1 D0 hi hj j0 j1 i0 i1
  have B2 := bxG_spec b2 D0 hi hj j0 j1 i0 i1
  have B3 := bxG_spec b3 D0 hi hj j0 j1 i0 i1
  have B4 := bxG_spec b4 D0 hi hj j0 j1 i0 i1
  rw [RowC.dg, force2_eq, force2_eq] at b5
  rw [RowC.dh, force2_eq, force2_eq] at b6
  have B5 := bxS_spec b5 D0 hi hj j0 j1 i0 i1
  have B6 := bxS_spec b6 D0 hi hj j0 j1 i0 i1
  rw [shp_ev] at B1 B3
  have eJ0 : (0 : ℝ) ≤ c.xJ j := (abs_nonneg _).trans dj0
  have eJ1 : (0 : ℝ) ≤ c.xJ1 j := (abs_nonneg _).trans dj1
  -- `J`
  have R1 : |jh c.m μ x| ≤ (c.rj i j : ℝ) := by
    have : |ev2 a s c.JM / 2 ^ 64| ≤ (rAt c.RJ i j : ℝ) / 2 ^ 64 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right B1 (by positivity)
    rw [RowC.rj]; push_cast
    exact of_sub ((abs_sub_comm _ _).trans_le dj0) this
  have R2 : |jdh c.m μ x| ≤ (c.rjd i j : ℝ) := by
    have e : ev2 a s c.jd = 2 ^ 67 * ((c.m + μ) * (ev2 a s c.JM / 2 ^ 64) - 2 * y * (ev2 a s c.J1 / 2 ^ 64)) := by
      rw [RowC.jd, shp_ev, ad2_ev, mAB_ev, mAB_ev]; push_cast
      linear_combination (-8 : ℝ) * ev2 a s c.JM * hμ + ev2 a s c.J1 * hya
    have : |ev2 a s c.jd / 2 ^ 67| ≤ (rAt c.RJD i j : ℝ) / 2 ^ 67 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 67)]; exact div_le_div_of_nonneg_right B2 (by positivity)
    rw [RowC.rjd]; push_cast
    refine of_sub ?_ this
    have := lcomb va (by rw [abs_of_nonneg (by positivity)]; linarith only [y1] : |2 * y| ≤ 2 * (c.yU j : ℝ)) ((abs_sub_comm _ _).trans_le dj0) dj1
    refine (le_of_eq (congrArg _ ?_)).trans this
    rw [jdh_eq hx, e, hy]; ring
  -- the logarithm's part
  obtain ⟨Q1, Q2⟩ : |qh c.m μ (x / 2)| ≤ 31831 / 100000 * c.Q i j ∧ |(x / 2) ^ (c.m + μ) * (x / 2) ^ (c.m + μ) * lam μ (x / 2)| ≤ c.Q i j := by
    have S0' : 0 ≤ (c.S.getD (i + 1) 0 : ℝ) / (2 * c.D) := div_nonneg ((by positivity : 0 ≤ c.D * s).trans i1) (by positivity)
    have S1' : s / 2 ≤ (c.S.getD (i + 1) 0 : ℝ) / (2 * c.D) := by rw [le_div_iff₀ (by positivity)]; linarith only [i1]
    refine qh_le F1 hx μa ?_ ?_ ?_ ?_ ?_
    · rw [RowC.pL]; split_ifs
      · push_cast; exact le_rfl
      · push_cast; linarith only [S0']
    · rw [RowC.pL]; split_ifs with h
      · rw [hμ, h]; push_cast; linarith only [s0]
      · rw [hμ, hσ.resolve_left h]; push_cast; linarith only [S1']
    · rw [RowC.nU]; split_ifs with h
      · rw [hμ, h]; push_cast; linarith only [S1']
      · rw [hμ, hσ.resolve_left h]; push_cast; linarith only [s0]
    · rw [yj, div_le_iff₀ D0']; linear_combination (c.N / 16 : ℝ) * j0 - (c.D / 16 : ℝ) * hya
    · rw [yj, le_div_iff₀ D0']; linear_combination (c.N / 16 : ℝ) * j1 + (c.D / 16 : ℝ) * hya
  have q0 : 0 ≤ 31831 / 100000 * (c.Q i j : ℝ) := (abs_nonneg _).trans Q1
  have hq : (c.q i j : ℝ) = 31831 / 100000 * (c.Q i j : ℝ) := by rw [RowC.q]; push_cast; ring
  have p1 : ∀ n : ℕ, |(-1 : ℝ) ^ n| = 1 := fun n => by rw [abs_pow, abs_neg, abs_one, one_pow]
  -- `Y`
  have R3 : |yh c.m μ x| ≤ (c.rh i j : ℝ) := by
    have b : |ev2 a s c.HM / 2 ^ 48| ≤ (rAt c.RH i j : ℝ) / 2 ^ 48 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]; exact div_le_div_of_nonneg_right B3 (by positivity)
    have h := of_sub ((abs_sub_comm _ _).trans_le cH) b
    rw [yF_eq hx, ← hy] at yr
    have t := abs_add_le ((-1) ^ c.m * suV s y 0 L) (qh c.m μ (x / 2) * jh c.m μ x)
    rw [abs_mul, p1, one_mul, abs_mul] at t
    have u := mul_le_mul Q1 R1 (abs_nonneg _) q0
    have := of_sub yr (t.trans (add_le_add h u))
    rw [RowC.rh]; push_cast; rw [hq]
    linarith only [this, e3]
  have R4 : |ydh c.m μ x| ≤ (c.rhd i j : ℝ) := by
    have b : |ev2 a s c.hd / 2 ^ 51| ≤ (rAt c.RHD i j : ℝ) / 2 ^ 51 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 51)]; exact div_le_div_of_nonneg_right B4 (by positivity)
    have u := mul_le_mul Q1 R2 (abs_nonneg _) q0
    have m0 : (0 : ℝ) ≤ c.m + 1 / 2 := by positivity
    have w1 := mul_le_mul_of_nonneg_left e3 m0
    have cH := (abs_sub_comm _ _).trans_le cH
    have cH1 := (abs_sub_comm _ _).trans_le cH1
    have fin : ∀ Z E K : ℝ, |ydh c.m μ x - ((-1) ^ c.m * Z + qh c.m μ (x / 2) * jdh c.m μ x)| ≤ E → |Z| ≤ K →
        |ydh c.m μ x| ≤ K + E + 31831 / 100000 * (c.Q i j : ℝ) * (c.rjd i j : ℝ) := fun Z E K h1 h => by
      have t := abs_add_le ((-1) ^ c.m * Z) (qh c.m μ (x / 2) * jdh c.m μ x)
      rw [abs_mul, p1, one_mul, abs_mul] at t
      linarith only [of_sub h1 (t.trans (add_le_add h u))]
    rw [RowC.rhd]; push_cast; rw [hq]
    by_cases k2 : c.k < 2
    · rw [ite_eq_left k2] at m2 ⊢
      subst m2
      have e := yd_up (m := c.m) (μ := μ) hx _ _ s L L' rfl rfl
      have f := lcomb va (by norm_num : |(-2 : ℝ)| ≤ 2) yr yr1
      have E1 := (le_of_eq (congrArg _ (e.trans (by ring)))).trans f
      have ed : ev2 a s c.hd / 2 ^ 51 = (c.m + μ) * (ev2 a s c.HM / 2 ^ 48) + 2 * (ev2 a s c.H1 / 2 ^ 48) := by
        rw [RowC.hd, ite_eq_left k2, shp_ev, ad2_ev, mAB_ev, F32.zsm_ev]; push_cast
        linear_combination (-8 / 2 ^ 51 : ℝ) * ev2 a s c.HM * hμ
      have g := lcomb va (by norm_num : |(2 : ℝ)| ≤ 2) cH cH1
      have K1 : |(c.m + μ) * suV s (x ^ 2 / 4) 0 L + 2 * suV s (x ^ 2 / 4) 0 L' - ev2 a s c.hd / 2 ^ 51| ≤ _ :=
        (le_of_eq (congrArg _ (by rw [ed]; ring))).trans g
      have := fin _ _ _ E1 (of_sub K1 b)
      push_cast
      linarith only [this, w1, e4]
    · rw [ite_eq_right k2] at m2 ⊢
      have v0 : (0 : ℝ) ≤ m' + μ := by
        rcases m4 with h | h | h
        · exact absurd h k2
        · have : (1 : ℝ) ≤ m' := by exact_mod_cast h
          linarith only [this, (abs_le.1 μa).1]
        · rw [hμ, h]; positivity
      have e := yd_dn (m := m') (μ := μ) hx v0 (suV s (x ^ 2 / 4) 0 L) (suV s (x ^ 2 / 4) 0 L') s L L' rfl rfl
      have pw : (-1 : ℝ) ^ c.m = -(-1) ^ m' := by rw [m2, pow_succ]; ring
      rw [← m2] at e
      have yy : |2 * y| ≤ 2 * (c.yU j : ℝ) := by rw [abs_of_nonneg (by positivity)]; linarith only [y1]
      have f := lcomb ((abs_neg (c.m + μ)).trans_le va) yy yr yr1
      have ed : ev2 a s c.hd / 2 ^ 51 = (c.m + μ) * (ev2 a s c.HM / 2 ^ 48) + 2 * y * (ev2 a s c.H1 / 2 ^ 48) := by
        rw [RowC.hd, ite_eq_right k2, shp_ev, ad2_ev, mAB_ev, mAB_ev]; push_cast
        linear_combination (-8 / 2 ^ 51 : ℝ) * ev2 a s c.HM * hμ - ev2 a s c.H1 / 2 ^ 51 * hya
      have g := lcomb va yy cH cH1
      have E1 : |ydh c.m μ x - ((-1) ^ c.m * -((c.m + μ) * suV s y 0 L + 2 * y * suV s y 0 L') + qh c.m μ (x / 2) * jdh c.m μ x)| ≤ _ :=
        (le_of_eq (congrArg _ (by rw [pw]; rw [hy]; linear_combination e))).trans f
      have K1 : |(c.m + μ) * suV s y 0 L + 2 * y * suV s y 0 L' - ev2 a s c.hd / 2 ^ 51| ≤ _ := (le_of_eq (congrArg _ (by rw [ed]; ring))).trans g
      have K2 := of_sub K1 b
      rw [← abs_neg] at K2
      have := fin _ _ _ E1 K2
      have w2 := mul_le_mul_of_nonneg_left e4 (by linarith only [Y0] : 0 ≤ 2 * (c.yU j : ℝ))
      push_cast
      linarith only [this, w1, w2]
  -- the tables
  have G1 : |ev2 (2 / 3 * (c.m + μ) - (2 * c.gi + 1)) (8 / c.gd * y - 1) NG / 2 ^ 120 - jh c.m μ x| ≤ (c.dG NG i j : ℝ) := by
    have gd0 : 0 < c.gd := by rw [RowC.gd]; split_ifs <;> norm_num
    have gd0' : (0 : ℝ) < c.gd := by exact_mod_cast gd0
    have h := difM_le (A := 2 * c.gd) (by exact_mod_cast (by omega : 0 < 2 * c.gd)) (by norm_num) n1 (by rw [tr_len]; norm_num) (tr_row 16 NG) (by norm_num) B5
    rw [tr_ev A3, tr_len] at h
    have t := tri h dj0
    rw [RowC.dG, RowC.fG]
    refine (le_of_eq ?_).trans (t.trans (le_of_eq ?_))
    · congr 5
      · rw [hμ]; push_cast; field_simp; ring
      · push_cast; field_simp; linear_combination hya
    · push_cast; rfl
  have H1 : |ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 + qh c.m μ (x / 2) * jh c.m μ x - yh c.m μ x| ≤ (c.dH i j : ℝ) := by
    have h := difM_le (A := 1) (B := 1) (by norm_num) (by norm_num) n2 (by rw [tr_len]; norm_num) (tr_row 16 NH) (by norm_num) B6
    rw [tr_ev A4, tr_len, F32.zsm_ev] at h
    have t : ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 + qh c.m μ (x / 2) * jh c.m μ x - yh c.m μ x =
        (ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 - (-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48)) +
          ((-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48 - suV s y 0 L) - yF L c.m μ s x) := by
      rw [yF_eq hx]; ring
    have h' : |ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 - (-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48)| ≤ (rAt c.RP i j : ℝ) * 2 ^ c.tH / 2 ^ 120 := by
      refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
      · have w : (c.N : ℝ) = (c.k + 1) ^ 2 + 136 := by rw [RowC.N]; push_cast; ring
        rw [← w, show (32 : ℝ) / c.N * y - 1 = (((-1 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) * a) / ((1 : ℤ) : ℝ) by rw [ha]; push_cast; ring,
          show (4 : ℝ) * (c.m + μ) - (2 * c.k + 1) = (((4 * c.m - 2 * c.k - 1 : ℤ) : ℝ) + ((2 * c.σ : ℤ) : ℝ) * s) / ((1 : ℤ) : ℝ) by rw [hμ]; push_cast; ring]
        push_cast; rw [mul_div_assoc]
      · simp
    rw [t, RowC.dH]
    have u := abs_sub ((-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48 - suV s y 0 L)) (yF L c.m μ s x)
    rw [abs_mul, p1, one_mul] at u
    push_cast
    linarith only [abs_add_le (ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 - (-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48))
      ((-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48 - suV s y 0 L) - yF L c.m μ s x), u, h', cH, yr, e3]
  have J1 : (c.rjd i j : ℝ) ≤ c.mJ i j := by exact_mod_cast le_max_left _ _
  have J2 : (c.rj i j : ℝ) ≤ 2 * c.mJ i j := by
    have : ((c.rj i j / 2 : ℚ) : ℝ) ≤ c.mJ i j := by exact_mod_cast le_max_right _ _
    push_cast at this; linarith only [this]
  have K1 : (c.rhd i j : ℝ) ≤ c.mY i j := by exact_mod_cast le_max_left _ _
  have K2 : (c.rh i j : ℝ) ≤ 2 * c.mY i j := by
    have : ((c.rh i j / 2 : ℚ) : ℝ) ≤ c.mY i j := by exact_mod_cast le_max_right _ _
    push_cast at this; linarith only [this]
  refine ⟨c.mJ i j, c.mY i j, c.Q i j, c.dG NG i j, c.dH i j, c.rj i j, c.rh i j, (abs_nonneg _).trans (R2.trans J1), (abs_nonneg _).trans (R4.trans K1),
    by have : ((1 / 16 : ℚ) : ℝ) ≤ c.Q i j := by { exact_mod_cast F3 }; push_cast at this; exact this,
    (abs_nonneg _).trans G1, (abs_nonneg _).trans H1, R2.trans J1, R1, J2, R4.trans K1, R3, K2, Q1, Q2, G1, H1, ?_, ?_⟩
  · have F2 := (Rat.cast_le (K := ℝ)).2 F2
    rw [RowC.tY, RowC.tG'] at F2
    push_cast at F2
    rw [hq] at F2
    exact F2
  · have F4 := (Rat.cast_le (K := ℝ)).2 F4
    rw [RowC.tY, RowC.tG'] at F4
    push_cast at F4
    rw [hq] at F4
    exact F4

end Mathri.Special.BesselJV
