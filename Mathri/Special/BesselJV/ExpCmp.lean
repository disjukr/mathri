/-
The program's tables below the transition region against the polynomials `eW` of the cells (`Pe`). They are in `t = 240/31·u - 1`, `u = 1/r = ω·g`,
and `κ·g - z`, so `u` leaves their range in the corners of a cell, where no order `n ≥ 6` comes: the comparison goes by strips of `b`, `a` on each
only up to its greatest value there (`stripsOK`).
-/
module

public import Mathri.Special.BesselJV.ExpCell
public import Mathri.Special.BesselJV.ExpFin
public import Mathri.Special.BesselJV.SmallCmp
public import Mathri.Special.BesselJV.OscUnit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN hiding along_of
open Mathri.Special.BesselV hiding gE gE_pos

/-- `Σ x_i(b)·t^i`, times the second component, for `t = (w₀ + w₁a + w₃ab)/T`. -/
def horE (w₀ w₁ w₃ T : ℤ) : List (List ℤ) → List (List ℤ) × ℤ
  | [] => ([], 1)
  | r :: R => match horE w₀ w₁ w₃ T R with
    | (S, d) => Mathri.Poly.forceZ (Int.mul T d) fun e => force2 (mAB w₀ w₁ 0 w₃ S) fun X => force2 (ad2 1 [r.map (Int.mul e ·)] X) fun X => (X, e)

theorem horE_ev {w₀ w₁ w₃ T : ℤ} {a b t : ℝ} (h : T * t = w₀ + w₁ * a + w₃ * (a * b)) : ∀ R : List (List ℤ),
    ((horE w₀ w₁ w₃ T R).2 : ℝ) = (T : ℝ) ^ R.length ∧ ev2 a b (horE w₀ w₁ w₃ T R).1 = (T : ℝ) ^ R.length * ev2 t b R
  | [] => by simp [horE, ev2]
  | r :: R => by
    obtain ⟨p, q⟩ := horE_ev h R
    have e2 : (horE w₀ w₁ w₃ T (r :: R)).2 = T * (horE w₀ w₁ w₃ T R).2 := by simp only [horE, Mathri.Poly.forceZ_eq, force2_eq]; rfl
    have e1 : (horE w₀ w₁ w₃ T (r :: R)).1 = ad2 1 [r.map (T * (horE w₀ w₁ w₃ T R).2 * ·)] (mAB w₀ w₁ 0 w₃ (horE w₀ w₁ w₃ T R).1) := by
      simp only [horE, Mathri.Poly.forceZ_eq, force2_eq]; rfl
    rw [e1, e2, List.length_cons, ad2_ev, mAB_ev, q]
    simp only [ev2, smul_ev]
    push_cast
    rw [p]
    constructor
    · ring
    · linear_combination -(T : ℝ) ^ R.length * ev2 t b R * h

/-- The rows at `(A' + B'·b)/D'`, times `D'^n`, for rows of at most `n` entries. -/
def rowsE (A' B' D' : ℤ) (n : ℕ) (N : List (List ℤ)) : List (List ℤ) := N.map fun r => (cmp A' B' D' (pad n r)).1

theorem rowsE_ev {A' B' D' : ℤ} (hD : 0 < D') {n : ℕ} {t b x : ℝ} (hx : D' * x = A' + B' * b) : ∀ N : List (List ℤ),
    (N.all fun r => decide (r.length ≤ n)) = true → ev2 t b (rowsE A' B' D' n N) = (D' : ℝ) ^ n * ev2 t x N
  | [], _ => by simp [rowsE, ev2]
  | r :: N, h => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := rowsE_ev hD hx (t := t) N h.2
    rw [rowsE] at ih ⊢
    rw [List.map_cons, ev2, ih, (cmp_ev hD hx _).2, pad_ev, ev2, show (pad n r).length = n by rw [pad, List.length_append, List.length_replicate]; omega]
    ring

/-- `(1550·D)^rows·D^n·H·2^120` times the table less `W`. -/
def cmpE (c : Ec) (M : List (List ℤ)) (κ z : ℤ) (N : List (List ℤ)) (n rs k : ℕ) : List (List ℤ) :=
  force2 (rowsE (κ * c.A - z * c.D) (κ * c.B) c.D n N) fun X => match horE (-1550 * c.D) (3 * c.p * c.A) (3 * c.p * c.B) (1550 * c.D) X with
    | (S, d) => force2 S fun S => Mathri.Poly.forceZ (-(d * c.D ^ n * 2 ^ 66)) fun e => shp rs k (ad2 e (S.map fun r => r.map (c.H * ·)) M)

/-- `b` from `s/D₀` on in strips, each with its last edge and the edges of `a`. -/
def stripsOK (c : Ec) (t m : ℕ) (D₀ : ℤ) (r : ℕ) (G : List (List ℤ)) (hi : ℤ) : ℤ → List (ℤ × List ℤ) → Bool
  | s, [] => decide (hi ≤ s)
  | s, (s', E) :: L => decide (s ≤ s' ∧ 0 ≤ s ∧ 2 ≤ E.length ∧ E.getD 0 0 = 0 ∧ 0 ≤ E.getD (E.length - 1) 0 ∧ (E.getD (E.length - 1) 0 = D₀ ∨
      4000 ^ 3 * D₀ ^ 5 * c.D ^ 2 ≤ 36 * (c.p * E.getD (E.length - 1) 0) ^ 3 * (c.A * D₀ + c.B * s) ^ 2)) &&
    bxS t m D₀ [s, s'] E [List.replicate E.length r] G && stripsOK c t m D₀ r G hi s' L

theorem w3 {n x : ℝ} (hn : 6 ≤ n) (hx : 0 < x) (h : x < n) : 36 * (wE n x ^ 3 * gE n x ^ 2) ≤ 1 := by
  have r0 := rE_pos hx h
  have g0 := gE_pos hx h
  have w0 := wE_pos hx h
  have e : wE n x ^ 3 * gE n x ^ 2 * n ^ 2 = 1 := by
    have a : gE n x * rE n x ^ 3 = n ^ 2 := by rw [gE]; field_simp
    calc _ = (wE n x * gE n x * rE n x) ^ 3 := by rw [← a]; ring
      _ = 1 := by rw [wgr hx h, one_pow]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn 2) (by positivity : 0 ≤ wE n x ^ 3 * gE n x ^ 2)
  linarith only [this, e]

theorem stripsOK_spec {c : Ec} (hc : c.ok = true) {t m : ℕ} {D₀ : ℤ} (hD : 0 < D₀) {r : ℕ} {G : List (List ℤ)} {hi : ℤ} {n x : ℝ} (hn : 6 ≤ n) (hx : 0 < x)
    (h : x < n) (i : InE c n x) (h1 : D₀ * eb c n x ≤ hi) : ∀ (L : List (ℤ × List ℤ)) (s : ℤ), stripsOK c t m D₀ r G hi s L = true → (s : ℝ) ≤ D₀ * eb c n x →
      (L = [] → D₀ * eb c n x < s) → |ev2 (ea c n x) (eb c n x) G| ≤ r * 2 ^ t
  | [], s, _, h0, k => absurd h0 (not_le.2 (k rfl))
  | (s', E) :: L, s, ok, h0, _ => by
    rw [stripsOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ss, s0, E2, e0, eN, e1⟩, B⟩, rest⟩ := ok
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := i.ab hc hx h
    have D0 : (0 : ℝ) < D₀ := by exact_mod_cast hD
    by_cases k : D₀ * eb c n x ≤ s'
    · set e := E.getD (E.length - 1) 0 with he
      have ae : D₀ * ea c n x ≤ e := by
        rcases e1 with e1 | e1
        · rw [e1]; exact mul_le_of_le_one_right D0.le a1
        obtain ⟨p0, A0, B0, cD, -⟩ := Ec.ok_spec hc
        have e1 : (4000 : ℝ) ^ 3 * D₀ ^ 5 * c.D ^ 2 ≤ 36 * (c.p * e) ^ 3 * (c.A * D₀ + c.B * s) ^ 2 := by exact_mod_cast e1
        have e0' : (0 : ℝ) ≤ e := by exact_mod_cast eN
        have s0' : (0 : ℝ) ≤ s := by exact_mod_cast s0
        by_contra q
        have q := not_le.1 q
        have gb : (c.A * D₀ + c.B * s : ℝ) ≤ D₀ * (c.D * gE n x) := by
          have := mul_le_mul_of_nonneg_left h0 B0.le
          have e : (c.B : ℝ) * (D₀ * eb c n x) = D₀ * (c.D * gE n x - c.A) := by rw [eb]; field_simp
          rw [e] at this; linarith only [this]
        have pa : (c.p : ℝ) * (D₀ * ea c n x) = D₀ * (4000 * wE n x) := by rw [ea]; field_simp
        have q1 := mul_lt_mul_of_pos_left q p0
        rw [pa] at q1
        have k1 := pow_lt_pow_left₀ q1 (by positivity) (by norm_num : 3 ≠ 0)
        have g0 := gE_pos hx h
        have k2 := pow_le_pow_left₀ (by positivity) gb 2
        have g2 : 0 < (D₀ * (c.D * gE n x)) ^ 2 := by positivity
        have k3 := (mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ ((c.p : ℝ) * e) ^ 3)).trans_lt (mul_lt_mul_of_pos_right k1 g2)
        have k4 := mul_le_mul_of_nonneg_left (w3 hn hx h) (by positivity : (0 : ℝ) ≤ 4000 ^ 3 * D₀ ^ 5 * c.D ^ 2)
        linarith only [k3, k4, e1]
      obtain ⟨v, hv, v0, v1⟩ := cell_of (E := E) (y := D₀ * ea c n x) (E.length - 2) (by omega) (by rw [e0, Int.cast_zero]; positivity)
        (by rw [show E.length - 2 + 1 = E.length - 1 by omega]; exact ae)
      have := bxS_spec B hD (i := 0) (by simp) hv v0 v1 (by simpa using h0) (by simpa using k)
      rwa [show rAt [List.replicate E.length r] 0 v = r by simp [rAt, List.getD, (by omega : v < E.length)]] at this
    · refine stripsOK_spec hc hD hn hx h i h1 L s' rest (not_le.1 k).le fun e => ?_
      rw [e, stripsOK, decide_eq_true_eq] at rest
      exact absurd (h1.trans (by exact_mod_cast rest)) k

/-- The table `N` in `κ·g - z` is near `W` for `g` in `[gl, gh]` in the cell. -/
def Pe (c : Ec) (M : List (List ℤ)) (κ z : ℤ) (N : List (List ℤ)) (gl gh ρ : ℚ) : Prop := ∀ n x : ℝ, 6 ≤ n → 0 < x → x < n → InE c n x →
  (gl : ℝ) ≤ gE n x → gE n x ≤ gh → |ev2 (240 / 31 * (1 / rE n x) - 1) (κ * gE n x - z) N / 2 ^ 120 - eW c M n x| ≤ (ρ : ℝ)

def peOK (c : Ec) (M : List (List ℤ)) (κ z : ℤ) (N : List (List ℤ)) (gl gh ρ : ℚ) (n rs k t : ℕ) (D₀ lo hi : ℤ) (r : ℕ) (L : List (ℤ × List ℤ)) : Bool :=
  decide (0 < D₀ ∧ L ≠ [] ∧ (lo ≤ 0 ∨ (lo : ℚ) * c.B + D₀ * c.A ≤ D₀ * c.D * gl) ∧ (D₀ ≤ hi ∨ D₀ * c.D * gh ≤ hi * c.B + D₀ * c.A) ∧
    (r : ℚ) * 2 ^ t / ((1550 * c.D) ^ N.length * c.D ^ n * c.H * 2 ^ 120) ≤ ρ) && (N.all fun r => decide (r.length ≤ n)) &&
  force2 (cmpE c M κ z N n rs (k + 1)) fun G => stripsOK c t k D₀ r G hi lo L

theorem Pe.of {c : Ec} (hc : c.ok = true) {M : List (List ℤ)} {κ z : ℤ} {N : List (List ℤ)} {gl gh ρ : ℚ} {m rs k t : ℕ} {D₀ lo hi : ℤ} {r : ℕ}
    {L : List (ℤ × List ℤ)} (ok : peOK c M κ z N gl gh ρ m rs k t D₀ lo hi r L = true) : Pe c M κ z N gl gh ρ := fun n x hn hx h i g0 g1 => by
  rw [peOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, force2_eq] at ok
  obtain ⟨⟨⟨D0, L0, o1, o2, o3⟩, l⟩, st⟩ := ok
  have o3 := (Rat.cast_le (K := ℝ)).2 o3
  push_cast at o3
  obtain ⟨p0, A0, B0, cD, H0⟩ := Ec.ok_spec hc
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := i.ab hc hx h
  have DR : (0 : ℝ) < D₀ := by exact_mod_cast D0
  have be : (c.B : ℝ) * eb c n x = c.D * gE n x - c.A := by rw [eb]; field_simp
  have pa : (c.p : ℝ) * ea c n x = 4000 * wE n x := by rw [ea]; field_simp
  have s0 : (lo : ℝ) ≤ D₀ * eb c n x := by
    rcases o1 with o | o
    · exact (by exact_mod_cast o : (lo : ℝ) ≤ 0).trans (by positivity)
    · have o := (Rat.cast_le (K := ℝ)).2 o
      push_cast at o
      have := mul_le_mul_of_nonneg_left g0 (by positivity : (0 : ℝ) ≤ D₀ * c.D)
      refine le_of_mul_le_mul_left ?_ B0
      linear_combination o + this - D₀ * be
  have s1 : D₀ * eb c n x ≤ hi := by
    rcases o2 with o | o
    · exact (mul_le_of_le_one_right DR.le b1).trans (by exact_mod_cast o)
    · have o := (Rat.cast_le (K := ℝ)).2 o
      push_cast at o
      have := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℝ) ≤ D₀ * c.D)
      refine le_of_mul_le_mul_left ?_ B0
      linear_combination o + this + D₀ * be
  have R := stripsOK_spec hc D0 hn hx h i s1 L lo st s0 (fun e => absurd e L0)
  have r0 := rE_pos hx h
  have u : 1 / rE n x = wE n x * gE n x := by rw [div_eq_iff r0.ne']; exact (wgr hx h).symm
  have cDZ : 0 < c.D := by exact_mod_cast cD
  have ht : ((1550 * c.D : ℤ) : ℝ) * (240 / 31 * (1 / rE n x) - 1) =
      ((-1550 * c.D : ℤ) : ℝ) + ((3 * c.p * c.A : ℤ) : ℝ) * ea c n x + ((3 * c.p * c.B : ℤ) : ℝ) * (ea c n x * eb c n x) := by
    rw [u]; push_cast
    linear_combination -3 * (c.A + c.B * eb c n x) * pa - 12000 * wE n x * be
  have hs : (c.D : ℝ) * (κ * gE n x - z) = ((κ * c.A - z * c.D : ℤ) : ℝ) + ((κ * c.B : ℤ) : ℝ) * eb c n x := by
    push_cast; linear_combination -(κ : ℝ) * be
  obtain ⟨d, v⟩ := horE_ev ht (rowsE (κ * c.A - z * c.D) (κ * c.B) c.D m N)
  rw [rowsE_ev cDZ hs N l, show (rowsE (κ * c.A - z * c.D) (κ * c.B) c.D m N).length = N.length by rw [rowsE, List.length_map]] at v
  rw [show (rowsE (κ * c.A - z * c.D) (κ * c.B) c.D m N).length = N.length by rw [rowsE, List.length_map]] at d
  simp only [cmpE, force2_eq, Mathri.Poly.forceZ_eq] at R
  rw [shp_ev, ad2_ev, F32.zsm_ev, v] at R
  push_cast at R d
  rw [d] at R
  refine le_trans ?_ o3
  have p : (0 : ℝ) < (1550 * c.D) ^ N.length * c.D ^ m * c.H * 2 ^ 120 := by positivity
  rw [le_div_iff₀ p, ← abs_of_pos p, ← abs_mul]
  refine (le_of_eq (congrArg _ ?_)).trans R
  rw [eW, eS]
  field_simp
  ring

/-- From `y/c' = a·W·(1 + E)` and a table near `W` to the relative error. -/
theorem rel_tab {y c' a w N E ρ m ε : ℝ} (hc : c' ≠ 0) (a0 : 0 < a) (m0 : 0 < m) (hw : m ≤ w) (h1 : |y / c' / (a * w) - 1| ≤ E) (h2 : |N - w| ≤ ρ)
    (hε : ρ / m + E ≤ ε * (1 - E)) (E1 : E < 1) : |c' * a * N - y| ≤ ε * |y| := by
  have w0 := m0.trans_le hw
  have c0 := abs_pos.2 hc
  have aw : 0 < a * w := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = y / c' / (a * w) - 1 := ⟨_, rfl⟩
  rw [← hθ] at h1
  have ey : y = c' * (a * w) * (1 + θ) := by rw [hθ]; field_simp; ring
  have t := abs_le.1 h1
  have ay : |y| = |c'| * (a * w) * (1 + θ) := by
    rw [ey, abs_mul, abs_mul, abs_of_pos aw, abs_of_pos (by linarith only [t.1, E1] : 0 < 1 + θ)]
  have E0 := (abs_nonneg _).trans h1
  have ρ0 := (abs_nonneg _).trans h2
  have ε0 : 0 ≤ ε := by
    by_contra k
    have := mul_neg_of_neg_of_pos (not_le.1 k) (by linarith only [E1] : 0 < 1 - E)
    have : 0 ≤ ρ / m := by positivity
    linarith only [this, hε, E0, ‹ε * (1 - E) < 0›]
  rw [ay, show c' * a * N - y = c' * a * ((N - w) + -(w * θ)) by rw [ey]; ring, abs_mul, abs_mul, abs_of_pos a0]
  have b1 : |N - w + -(w * θ)| ≤ w * (ρ / m + E) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos w0, mul_add]
    refine add_le_add (h2.trans ?_) (mul_le_mul_of_nonneg_left h1 w0.le)
    rw [mul_div_assoc', le_div_iff₀ m0]; exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hw ρ0)
  have b2 : ε * (1 - E) ≤ ε * (1 + θ) := mul_le_mul_of_nonneg_left (by linarith only [t.1]) ε0
  have := mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left (hε.trans b2) w0.le)) (by positivity : 0 ≤ |c'| * a)
  refine this.trans (le_of_eq ?_); ring

/-! ## Sizes and the start -/

theorem Sz.unit {c : Ec} {M : List (List ℤ)} {z : ℤ} {r r₁ m m' k k' : ℕ} {D D' : ℤ} {S E S' E' : List ℤ}
    (h : bxU m D S E r (shp k (m + 1) (ad2 1 [[-z]] M)) = true) (h' : bxU m' D' S' E' r₁ (shp k' (m' + 1) (eN c.A c.B 0 M)) = true) : Sz c M z r r₁ where
  w a b a0 a1 b0 b1 := by
    have := bxU_spec h a0 a1 b0 b1
    rw [shp_ev, ad2_ev] at this
    simp only [ev2, ev1] at this
    push_cast at this
    convert this using 2; ring
  d a b a0 a1 b0 b1 := by have := bxU_spec h' a0 a1 b0 b1; rwa [shp_ev] at this

theorem exists_qA {n : ℝ} (hn : 6 ≤ n) : ∃ q : ℝ, 0 < q ∧ q ≤ 10 / 33 ∧ q ^ 3 * n ^ 2 = 1 := by
  have n0 : 0 < n := by linarith only [hn]
  have e : ((1 / n ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = 1 / n ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨(1 / n ^ 2) ^ (1 / 3 : ℝ), by positivity, ?_, by rw [e]; field_simp⟩
  refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by norm_num) ?_
  rw [e, div_le_iff₀ (by positivity)]
  have := pow_le_pow_left₀ (by norm_num) hn 2
  linarith only [this]

theorem sA_g : (1 : ℝ) / sA ^ 3 = 19683 / 39304 := by rw [sA]; norm_num

/-- The cell of the edge. -/
theorem inE_edge {n q : ℝ} (hn : 6 ≤ n) (hq : 0 < q) (hq1 : q ≤ 10 / 33) (h3 : q ^ 3 * n ^ 2 = 1) {e : Ec} (he : e.ok = true)
    (hg : e.A * 39304 + e.B * 39304 = e.D * 19683) : InE e n (xT n q (-sA ^ 2)) := by
  have n0 : 0 < n := by linarith only [hn]
  obtain ⟨⟨x0, xn⟩, -, g, -, -⟩ := edgeA n0 hq hq1 h3
  obtain ⟨p0, A0, B0, D0, -⟩ := Ec.ok_spec he
  have hg : (e.A : ℝ) * 39304 + e.B * 39304 = e.D * 19683 := by exact_mod_cast hg
  refine inE_of he hn x0 xn ?_ ?_ <;> rw [g, sA_g]
  · rw [div_le_iff₀ D0]; linarith only [hg, B0]
  · rw [le_div_iff₀ D0]; linarith only [hg]

/-- `start_of` from the checks. -/
theorem start_e {f df : ℝ → ℝ} {n q : ℝ} (hn : 6 ≤ n) (hq : 0 < q) (hq1 : q ≤ 10 / 33) (h3 : q ^ 3 * n ^ 2 = 1) {σ : ℤ} (hσ : |(σ : ℝ)| = 1) {c' : ℝ}
    (hc' : c' ≠ 0) {κn κd K Kz : ℤ} (hκ : K0 * √sA = c' * (κn / κd)) {c : Cl} {T M : List (List ℤ)} {e : Ec} {X : List ℤ} {z : ℤ} {r r₁ : ℕ}
    (he : e.ok = true) (cB : 0 < c.B) (q1 : (c.A : ℝ) / 132 ≤ q) (q2 : q ≤ (c.A + c.B) / 132) (hz : Sz e M z r r₁)
    (hg : e.A * 39304 + e.B * 39304 = e.D * 19683) (ev : evOK κn κd K c T e M X = true) (ez : ezOK σ Kz c T e M = true) {ε B dΦ dV E ζ : ℚ}
    (hX : |ev1 (33 / 10 * q) X / 2 ^ 50 - Real.exp (σ * etA q)| ≤ (ε : ℝ)) (hB : Real.exp (-(σ * etA q)) ≤ B)
    (hΦ : |fT n q f (-sA ^ 2) - pT c T q (-sA ^ 2)| ≤ (dΦ : ℝ)) (hV : |vT n q df (-sA ^ 2) - pV c T q (-sA ^ 2)| ≤ (dV : ℝ))
    (ok : stOK (κn / κd) B (e.lo z r) (e.hi z r) (r₁ / (e.B * e.H * 2 ^ 54)) (K / 2 ^ 54) (Kz / 2 ^ 54) ε dΦ dV E ζ = true) :
    |f (xT n q (-sA ^ 2)) / c' / (aE σ n (xT n q (-sA ^ 2)) * eW e M n (xT n q (-sA ^ 2))) - 1| ≤ E ∧
      |zE σ n (fun x => f x / c') (fun x => df x / c') (eW e M n) (eW₁ e M n) (xT n q (-sA ^ 2))| ≤
        ζ * (aE σ n (xT n q (-sA ^ 2)) ^ 2 * rE n (xT n q (-sA ^ 2))) := by
  have n0 : 0 < n := by linarith only [hn]
  obtain ⟨⟨x0, xn⟩, -, g, w, -⟩ := edgeA n0 hq hq1 h3
  have i := inE_edge hn hq hq1 h3 he hg
  obtain ⟨⟨w0, w1⟩, w2⟩ := hz.le he x0 xn i
  have bR : (0 : ℝ) < c.B := by exact_mod_cast cB
  have b0 : 0 ≤ bC c q := div_nonneg (by linarith only [q1]) bR.le
  have b1 : bC c q ≤ 1 := (div_le_one bR).2 (by linarith only [q2])
  have v := evOK_spec ev he cB g w b0 b1
  have y := ezOK_spec ez he cB g w b0 b1
  refine start_of n0 hq hq1 h3 hσ hc' ok (by rw [hκ]; push_cast; rfl) (by rw [Ec.lo]; push_cast; exact w0) (by rw [Ec.hi]; push_cast; exact w1)
    (by push_cast; exact w2) hΦ hV hX hB ?_ ?_
  · push_cast; exact v
  · push_cast; exact y

/-- `2·√(170/243)` and `-√(170/243)` over `2^60`. -/
def KEJ : ℤ := 1928639509751646985
def KEY : ℤ := -964319754875823492

/-- `J`'s and `Y`'s constants, near `1/√(2π)` and `-√(2/π)`: the ones that make `K₀·√s/c` rational. -/
noncomputable def cEJ : ℝ := K0 * √sA / (((KEJ : ℤ) : ℝ) / ((2 ^ 60 : ℤ) : ℝ))
noncomputable def cEY : ℝ := K0 * √sA / (((KEY : ℤ) : ℝ) / ((2 ^ 60 : ℤ) : ℝ))

theorem cEJ_pos : 0 < cEJ := by
  have := K0_pos
  have : 0 < √sA := Real.sqrt_pos.2 (by rw [sA]; norm_num)
  rw [cEJ, KEJ]; positivity

theorem cEY_neg : cEY < 0 := by
  have := K0_pos
  have : 0 < √sA := Real.sqrt_pos.2 (by rw [sA]; norm_num)
  rw [cEY, KEY]
  exact div_neg_of_pos_of_neg (by positivity) (by norm_num)

theorem cEJ_k : K0 * √sA = cEJ * (((KEJ : ℤ) : ℝ) / ((2 ^ 60 : ℤ) : ℝ)) := by rw [cEJ, div_mul_cancel₀]; rw [KEJ]; norm_num
theorem cEY_k : K0 * √sA = cEY * (((KEY : ℤ) : ℝ) / ((2 ^ 60 : ℤ) : ℝ)) := by rw [cEY, div_mul_cancel₀]; rw [KEY]; norm_num

end Mathri.Special.BesselJV
