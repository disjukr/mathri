/-
A cell of the transition region from its checks (`TK.out`): the errors of its polynomial from those at its right edge, and its sizes; and the
program's table there (`pg_le`). The table's coordinates are `t = 200/157·(S + 27/17) - (2i + 1)`, part `i` of 3, and `s = 33/5·q - 1`.
-/
module

public import Mathri.Special.BesselJV.Cell
public import Mathri.Special.BesselJV.BoxUnit
public import Mathri.Special.BesselJV.SmallCmp
public import Mathri.Special.BesselJV.Trans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN hiding S1 phT eF eV sumR hdR sumR_ev hdR_ev joinOK join_of vM pT pV pR EB vM_ev pT_has pV_has edge_u edge_g edge_sq th_edge K0 K0_pos cs phOK phOK_spec eFL eVL edgeOK edgeOK_spec szOK stepOK step join xT fT vT xT_pos xT_sq xT_has
open Mathri.Special.BesselV

structure TK where
  c : Cl
  M : List (List ℤ)
  r : ℕ
  nM : ℕ
  nV : ℕ
  μ₀ : ℚ
  H₀ : ℚ
  st : List St
  μ : ℚ
  H : ℚ
  dE : ℚ
  dV : ℚ

namespace TK
variable (k : TK)

def l : ℚ := 81 / 200 * k.c.L
def h : ℚ := 81 / 200 * (k.c.L + k.c.W)
def ok : Bool := decide (0 < k.c.W ∧ 0 < k.c.B ∧ 0 ≤ k.c.A ∧ 0 ≤ k.dE ∧ 0 ≤ k.dV ∧ k.st ≠ []) &&
  runOK (k.c.A / 132) ((k.c.A + k.c.B) / 132) (k.r / (200 * (10692 * k.c.W) ^ 2 * 2 ^ 54)) k.dE k.dV k.l k.μ k.H k.h k.μ₀ k.H₀ k.st

end TK

theorem TK.out {k : TK} {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ} {S₁ E₁ S₂ E₂ S₃ E₃ : List ℤ} (ok : k.ok = true) (b1 : bxU m₁ 15 S₁ E₁ k.r (shp n₁ (m₁ + 1) (rM k.c k.M)) = true)
    (b2 : bxU m₂ 15 S₂ E₂ k.nM (shp n₂ (m₂ + 1) k.M) = true) (b3 : bxU m₃ 15 S₃ E₃ k.nV (shp n₃ (m₃ + 1) (vM k.c k.M)) = true)
    {q : ℝ} {Φ V : ℝ → ℝ} (hs : TSol q Φ V) (q1 : (k.c.A : ℝ) / 132 ≤ q) (q2 : q ≤ (k.c.A + k.c.B) / 132) (h : EB k.c k.M q Φ V k.μ₀ k.H₀ k.h) :
    EB k.c k.M q Φ V k.μ k.H k.l ∧ ∀ S : ℝ, (k.l : ℝ) ≤ S → S ≤ k.h →
      (|Φ S - pT k.c k.M q S| ≤ k.dE ∧ |V S - pV k.c k.M q S| ≤ k.dV) ∧ |pT k.c k.M q S| ≤ k.nM / 2 ^ 54 ∧ |pV k.c k.M q S| ≤ k.nV / (10692 * k.c.W * 2 ^ 54) := by
  rw [TK.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨W0, B0, A0, e0, v0, ne⟩, ok⟩ := ok
  have wR : (0 : ℝ) < k.c.W := by exact_mod_cast W0
  have el : (k.l : ℝ) = 81 / 200 * k.c.L := by rw [TK.l]; push_cast; ring
  have eh : (k.h : ℝ) = 81 / 200 * (k.c.L + k.c.W) := by rw [TK.h]; push_cast; ring
  have i : ∀ S : ℝ, (k.l : ℝ) ≤ S → S ≤ k.h → k.c.In q S := fun S a b => ⟨W0, B0, q1, q2, by rw [← el]; exact a, by rw [← eh]; exact b⟩
  have hq : 0 ≤ q := le_trans (div_nonneg (by exact_mod_cast A0) (by norm_num)) q1
  have R := run W0 B0 hs hq (by push_cast; exact q1) (by push_cast; exact q2) e0 v0 _ _ _ _ ok ne (fun S a b => by
    push_cast
    exact pR_le (fun a b a0 a1 c0 c1 => by have := bxU_spec b1 a0 a1 c0 c1; rwa [shp_ev] at this) (i S a b)) h
  refine ⟨R.1, fun S a b => ⟨R.2.2 S a b, ?_, ?_⟩⟩
  · obtain ⟨⟨a0, a1⟩, c0, c1⟩ := (i S a b).ab
    have := bxU_spec b2 a0 a1 c0 c1
    rw [shp_ev] at this
    rw [pT, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
    exact div_le_div_of_nonneg_right this (by positivity)
  · obtain ⟨⟨a0, a1⟩, c0, c1⟩ := (i S a b).ab
    have := bxU_spec b3 a0 a1 c0 c1
    rw [shp_ev] at this
    rw [pV, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10692 * k.c.W * 2 ^ 54)]
    exact div_le_div_of_nonneg_right this (by positivity)

/-! ## The table -/

/-- `K0·2^62`. -/
def kK : ℤ := 2742606747200285189

theorem kK_near : |K0 - kK / 2 ^ 62| ≤ 1 / 2 ^ 50 := by
  have h := K0_sq
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have K := K0_pos
  have q1 : 10 / (9 * Real.pi) ≤ (kK / 2 ^ 62 : ℝ) ^ 2 + 1 / 2 ^ 51 := by
    rw [div_le_iff₀ (by positivity), kK]; push_cast; linarith only [p1]
  have q2 : (kK / 2 ^ 62 : ℝ) ^ 2 - 1 / 2 ^ 51 ≤ 10 / (9 * Real.pi) := by
    rw [le_div_iff₀ (by positivity), kK]; push_cast; linarith only [p2]
  have k0 : (1 / 2 : ℝ) ≤ kK / 2 ^ 62 := by rw [kK]; norm_num
  have e : (K0 - kK / 2 ^ 62) * (K0 + kK / 2 ^ 62) = 10 / (9 * Real.pi) - (kK / 2 ^ 62 : ℝ) ^ 2 := by rw [← h]; ring
  have a : |(K0 - kK / 2 ^ 62) * (K0 + kK / 2 ^ 62)| ≤ 1 / 2 ^ 51 := by rw [e, abs_le]; constructor <;> linarith only [q1, q2]
  rw [abs_mul, abs_of_pos (by linarith only [K, k0] : 0 < K0 + kK / 2 ^ 62)] at a
  have := mul_le_mul_of_nonneg_left (by linarith only [K, k0] : (1 / 2 : ℝ) ≤ K0 + kK / 2 ^ 62) (abs_nonneg (K0 - kK / 2 ^ 62))
  linarith only [a, this]

/-- The table in the coordinates of the cell, against `kK·M`. -/
def pgM (c : Cl) (M : List (List ℤ)) (i : ℤ) (n k : ℕ) (N : List (List ℤ)) : List (List ℤ) :=
  force2 N fun N => force2 (M.map fun r => r.map (kK * ·)) fun M =>
    difM (1377 * c.L + 5400 - 2669 * (2 * i + 1)) (1377 * c.W) 2669 (c.A - 20) c.B 20 11 4 n k N M

/-- `t·2669` at `a = e/D`, times `D`. -/
def tAt (c : Cl) (i D e : ℤ) : ℤ := (1377 * c.L + 5400 - 2669 * (2 * i + 1)) * D + 1377 * c.W * e

/-- The boxes `S`, `E` over `D`; `E` covers what the part `i` of the table has of the cell. -/
def pgOK (c : Cl) (M : List (List ℤ)) (i : ℤ) (N : List (List ℤ)) (n k t : ℕ) (D : ℤ) (S E : List ℤ) (r : ℕ) : Bool :=
  decide (0 < D ∧ 0 < c.W ∧ 0 < c.B ∧ 2 ≤ S.length ∧ 2 ≤ E.length ∧ S.getD 0 0 = 0 ∧ S.getD (S.length - 1) 0 = D ∧ 0 < N.length ∧
    (E.getD 0 0 = 0 ∨ 2 ^ 20 * tAt c i D (E.getD 0 0) ≤ -(2 ^ 20 + 1) * (2669 * D)) ∧
    (E.getD (E.length - 1) 0 = D ∨ (2 ^ 20 + 1) * (2669 * D) ≤ 2 ^ 20 * tAt c i D (E.getD (E.length - 1) 0))) &&
  (N.all fun r => decide (r.length ≤ 11)) &&
  bxS t k D S E (List.replicate S.length (List.replicate E.length r)) (pgM c M i n (k + 1) N)

theorem pg_le {c : Cl} {M : List (List ℤ)} {i : ℤ} {N : List (List ℤ)} {n k t : ℕ} {D : ℤ} {S E : List ℤ} {r : ℕ} (h : pgOK c M i N n k t D S E r = true)
    {q s : ℝ} (hi : c.In q s) (ht : |200 / 157 * (s + 27 / 17) - (2 * i + 1)| ≤ 1 + 1 / 2 ^ 20) :
    |ev2 (200 / 157 * (s + 27 / 17) - (2 * i + 1)) (33 / 5 * q - 1) N / 2 ^ 120 - kK / 2 ^ 62 * pT c M q s| ≤
      (r : ℝ) * 2 ^ t / (2669 ^ (N.length - 1) * 20 ^ 10 * 2 ^ 120) := by
  rw [pgOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨D0, W0, B0, S2, E2, s0, s1, n0, e0, e1⟩, l⟩, h⟩ := h
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hi.ab
  have D0' : (0 : ℝ) < D := by exact_mod_cast D0
  have wR : (0 : ℝ) < c.W := by exact_mod_cast W0
  have bR : (0 : ℝ) < c.B := by exact_mod_cast B0
  have es : 200 / 81 * s = c.L + c.W * aC c s := by rw [aC]; field_simp; ring
  have eq' : 132 * q = c.A + c.B * bC c q := by rw [bC]; field_simp; ring
  set a := aC c s with ha
  set b := bC c q with hb
  have et : 200 / 157 * (s + 27 / 17) - (2 * i + 1) = (((1377 * c.L + 5400 - 2669 * (2 * i + 1) : ℤ) : ℝ) + ((1377 * c.W : ℤ) : ℝ) * a) / ((2669 : ℤ) : ℝ) := by
    push_cast; rw [eq_div_iff (by norm_num)]; linear_combination 1377 * es
  have eu : 33 / 5 * q - 1 = (((c.A - 20 : ℤ) : ℝ) + (c.B : ℝ) * b) / ((20 : ℤ) : ℝ) := by
    push_cast; rw [eq_div_iff (by norm_num)]; linear_combination eq'
  have tA : ∀ e : ℤ, (tAt c i D e : ℝ) = 2669 * D * (200 / 157 * (s + 27 / 17) - (2 * i + 1)) + 1377 * c.W * (e - D * a) := fun e => by
    rw [et, tAt]; push_cast; ring
  rw [abs_le] at ht
  have g0 : (E.getD 0 0 : ℝ) ≤ D * a := by
    rcases e0 with e | e
    · rw [e]; push_cast; positivity
    · have e : (2 : ℝ) ^ 20 * tAt c i D (E.getD 0 0) ≤ -(2 ^ 20 + 1) * (2669 * D) := by exact_mod_cast e
      rw [tA] at e
      have := mul_le_mul_of_nonneg_left ht.1 (by positivity : (0 : ℝ) ≤ 2 ^ 20 * (2669 * D))
      have : (1377 * (c.W : ℝ)) * E.getD 0 0 ≤ 1377 * c.W * (D * a) := by linarith only [this, e]
      exact le_of_mul_le_mul_left this (by positivity)
  have g1 : D * a ≤ (E.getD (E.length - 1) 0 : ℤ) := by
    rcases e1 with e | e
    · rw [e]; exact mul_le_of_le_one_right D0'.le a1
    · have e : ((2 : ℝ) ^ 20 + 1) * (2669 * D) ≤ 2 ^ 20 * tAt c i D (E.getD (E.length - 1) 0) := by exact_mod_cast e
      rw [tA] at e
      have := mul_le_mul_of_nonneg_left ht.2 (by positivity : (0 : ℝ) ≤ 2 ^ 20 * (2669 * D))
      have : (1377 * (c.W : ℝ)) * (D * a) ≤ 1377 * c.W * E.getD (E.length - 1) 0 := by linarith only [this, e]
      exact le_of_mul_le_mul_left this (by positivity)
  obtain ⟨u, hu, u0, u1⟩ := cell_of (E := S) (y := D * b) (S.length - 2) (by omega) (by rw [s0, Int.cast_zero]; positivity)
    (by rw [show S.length - 2 + 1 = S.length - 1 by omega, s1]; exact mul_le_of_le_one_right D0'.le b1)
  obtain ⟨v, hv, v0, v1⟩ := cell_of (E := E) (y := D * a) (E.length - 2) (by omega) g0 (by rw [show E.length - 2 + 1 = E.length - 1 by omega]; exact g1)
  have B := bxS_spec h D0 hu hv v0 v1 u0 u1
  have rr : rAt (List.replicate S.length (List.replicate E.length r)) u v = r := by simp [rAt, List.getD, (by omega : u < S.length), (by omega : v < E.length)]
  rw [rr, pgM, force2_eq, force2_eq] at B
  have R := difM_le (by norm_num) (by norm_num) (by norm_num) n0 l (by norm_num) B
  rw [et, eu]
  refine (le_of_eq (congrArg _ ?_)).trans (R.trans (le_of_eq ?_))
  · rw [F32.zsm_ev, pT]; norm_num; ring
  · push_cast; rfl

/-- What the program needs of the part `i` of its table on a cell. -/
def Pg (c : Cl) (M : List (List ℤ)) (i : ℤ) (N : List (List ℤ)) (ρ : ℚ) : Prop := ∀ q s : ℝ, c.In q s →
  |200 / 157 * (s + 27 / 17) - (2 * i + 1)| ≤ 1 + 1 / 2 ^ 20 →
    |ev2 (200 / 157 * (s + 27 / 17) - (2 * i + 1)) (33 / 5 * q - 1) N / 2 ^ 120 - kK / 2 ^ 62 * pT c M q s| ≤ (ρ : ℝ)

theorem Pg.of {c : Cl} {M : List (List ℤ)} {i : ℤ} {N : List (List ℤ)} {n k t : ℕ} {D : ℤ} {S E : List ℤ} {r : ℕ} {ρ : ℚ}
    (h : pgOK c M i N n k t D S E r = true) (hr : decide ((r : ℚ) * 2 ^ t / (2669 ^ (N.length - 1) * 20 ^ 10 * 2 ^ 120) ≤ ρ) = true) : Pg c M i N ρ :=
  fun q s hi ht => (pg_le h hi ht).trans (by have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true hr); push_cast at this; exact this)

/-- A part that does not reach the cell. -/
theorem Pg.none {c : Cl} {M : List (List ℤ)} {i : ℤ} {N : List (List ℤ)} {ρ : ℚ}
    (h : decide (0 < c.W ∧ ((2 ^ 20 + 1) * 2669 < 2 ^ 20 * tAt c i 1 0 ∨ 2 ^ 20 * tAt c i 1 1 < -(2 ^ 20 + 1) * 2669)) = true) : Pg c M i N ρ := fun q s hi ht => by
  exfalso
  obtain ⟨W0, h⟩ := of_decide_eq_true h
  obtain ⟨⟨a0, a1⟩, -⟩ := hi.ab
  have wR : (0 : ℝ) < c.W := by exact_mod_cast W0
  have es : 200 / 81 * s = c.L + c.W * aC c s := by rw [aC]; field_simp; ring
  have tA : ∀ e : ℤ, (tAt c i 1 e : ℝ) = 2669 * (200 / 157 * (s + 27 / 17) - (2 * i + 1)) + 1377 * c.W * (e - aC c s) := fun e => by
    rw [tAt]; push_cast; linear_combination -1377 * es
  rw [abs_le] at ht
  have g0 := mul_nonneg wR.le a0
  have g1 := mul_nonneg wR.le (sub_nonneg.2 a1)
  rcases h with h | h
  · have h : ((2 : ℝ) ^ 20 + 1) * 2669 < 2 ^ 20 * tAt c i 1 0 := by exact_mod_cast h
    rw [tA] at h; push_cast at h
    linarith only [h, ht.2, g0]
  · have h : (2 : ℝ) ^ 20 * tAt c i 1 1 < -(2 ^ 20 + 1) * 2669 := by exact_mod_cast h
    rw [tA] at h; push_cast at h
    linarith only [h, ht.1, g1]

/-- One function `f = K0·Φ` (`F/√q`) with `v = K0·V` (`√q·x·F'`) at a point: `m` bounds `|v|` and `q·|f|/2`, `d` the error of the table. -/
def TB (N : ℤ → List (List ℤ)) (q S : ℝ) (Φ V : ℝ → ℝ) (m d : ℚ) : Prop :=
  |K0 * V S| ≤ (m : ℝ) ∧ q * |K0 * Φ S| ≤ 2 * (m : ℝ) ∧ ∀ i : ℤ, 0 ≤ i → i < 3 → |200 / 157 * (S + 27 / 17) - (2 * i + 1)| ≤ 1 + 1 / 2 ^ 20 →
    |ev2 (200 / 157 * (S + 27 / 17) - (2 * i + 1)) (33 / 5 * q - 1) (N i) / 2 ^ 120 - K0 * Φ S| ≤ (d : ℝ)

theorem K0_le : K0 ≤ 5948 / 10000 := by
  have h := abs_le.1 kK_near
  rw [kK] at h; push_cast at h; linarith only [h.2]

/-- The numbers of `TB` on a cell. -/
def TK.tbOK (k : TK) (ρ m d : ℚ) : Bool := decide (0 < k.c.W ∧ 0 ≤ k.c.A ∧ 0 < k.c.B ∧
  5948 / 10000 * (k.nV / (10692 * k.c.W * 2 ^ 54) + k.dV) ≤ m ∧ (k.c.A + k.c.B) / 132 * (5948 / 10000 * (k.nM / 2 ^ 54 + k.dE)) ≤ 2 * m ∧
  ρ + k.nM / 2 ^ 104 + 5948 / 10000 * k.dE ≤ d)

theorem TK.tb {k : TK} {ρ m d : ℚ} (ok : k.tbOK ρ m d = true) {N : ℤ → List (List ℤ)} (p0 : Pg k.c k.M 0 (N 0) ρ) (p1 : Pg k.c k.M 1 (N 1) ρ)
    (p2 : Pg k.c k.M 2 (N 2) ρ) {q S : ℝ} {Φ V : ℝ → ℝ} (q1 : (k.c.A : ℝ) / 132 ≤ q) (q2 : q ≤ (k.c.A + k.c.B) / 132) (s1 : (k.l : ℝ) ≤ S) (s2 : S ≤ k.h)
    (h : (|Φ S - pT k.c k.M q S| ≤ k.dE ∧ |V S - pV k.c k.M q S| ≤ k.dV) ∧ |pT k.c k.M q S| ≤ k.nM / 2 ^ 54 ∧ |pV k.c k.M q S| ≤ k.nV / (10692 * k.c.W * 2 ^ 54)) :
    TB N q S Φ V m d := by
  obtain ⟨W0, A0, B0, o1, o2, o3⟩ := of_decide_eq_true ok
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have o1 : (5948 : ℝ) / 10000 * (k.nV / (10692 * k.c.W * 2 ^ 54) + k.dV) ≤ m := by
    have := (Rat.cast_le (K := ℝ)).2 o1; push_cast at this; exact this
  have o2 : ((k.c.A : ℝ) + k.c.B) / 132 * (5948 / 10000 * (k.nM / 2 ^ 54 + k.dE)) ≤ 2 * m := by
    have := (Rat.cast_le (K := ℝ)).2 o2; push_cast at this; exact this
  have o3 : (ρ : ℝ) + k.nM / 2 ^ 104 + 5948 / 10000 * k.dE ≤ d := by
    have := (Rat.cast_le (K := ℝ)).2 o3; push_cast at this; exact this
  have K := K0_pos
  have Kl := K0_le
  have fs : |Φ S| ≤ k.nM / 2 ^ 54 + k.dE := by linarith only [abs_sub_abs_le_abs_sub (Φ S) (pT k.c k.M q S), h1, h3]
  have vs : |V S| ≤ k.nV / (10692 * k.c.W * 2 ^ 54) + k.dV := by linarith only [abs_sub_abs_le_abs_sub (V S) (pV k.c k.M q S), h2, h4]
  have hq : 0 ≤ q := le_trans (div_nonneg (by exact_mod_cast A0) (by norm_num)) q1
  have i : k.c.In q S := ⟨W0, B0, q1, q2, by rw [TK.l] at s1; push_cast at s1; exact s1, by rw [TK.h] at s2; push_cast at s2; exact s2⟩
  refine ⟨?_, ?_, fun j j0 j3 ht => ?_⟩
  · rw [abs_mul, abs_of_pos K]
    exact (mul_le_mul Kl vs (abs_nonneg _) (by norm_num)).trans o1
  · rw [abs_mul, abs_of_pos K]
    exact (mul_le_mul q2 (mul_le_mul Kl fs (abs_nonneg _) (by norm_num)) (by positivity) (hq.trans q2)).trans o2
  · have P : |ev2 (200 / 157 * (S + 27 / 17) - (2 * j + 1)) (33 / 5 * q - 1) (N j) / 2 ^ 120 - kK / 2 ^ 62 * pT k.c k.M q S| ≤ (ρ : ℝ) := by
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · exact p0 q S i ht
      · exact p1 q S i ht
      · exact p2 q S i ht
    have a := mul_le_mul kK_near h3 (abs_nonneg _) (by positivity)
    have b := mul_le_mul Kl h1 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at a
    have b' : |K0 * (Φ S - pT k.c k.M q S)| ≤ 5948 / 10000 * k.dE := by rw [abs_mul, abs_of_pos K]; exact b
    generalize ev2 (200 / 157 * (S + 27 / 17) - (2 * (j : ℝ) + 1)) (33 / 5 * q - 1) (N j) / 2 ^ 120 = E at *
    rw [show E - K0 * Φ S = (E - kK / 2 ^ 62 * pT k.c k.M q S) + (-((K0 - kK / 2 ^ 62) * pT k.c k.M q S) + -(K0 * (Φ S - pT k.c k.M q S))) by ring]
    have t := abs_add_le (E - kK / 2 ^ 62 * pT k.c k.M q S) (-((K0 - kK / 2 ^ 62) * pT k.c k.M q S) + -(K0 * (Φ S - pT k.c k.M q S)))
    have u := abs_add_le (-((K0 - kK / 2 ^ 62) * pT k.c k.M q S)) (-(K0 * (Φ S - pT k.c k.M q S)))
    rw [abs_neg, abs_neg] at u
    linarith only [P, a, b', o3, t, u]

/-- The tables of `J_a` and `Y_a` at a point: `π/2·(m_J·d_Y + m_Y·d_J) ≤ ε`, which bounds the part of the error of `c·J_a - s·Y_a` that goes
with its size, and the errors by themselves, for the part that goes with the slope. -/
def TransAt (NJ NY : ℤ → List (List ℤ)) (ε : ℚ) (a q S : ℝ) : Prop := ∃ mJ mY dJ dY : ℚ,
  TB NJ q S (fT a q (jV a)) (vT a q (jD a)) mJ dJ ∧ TB NY q S (fT a q (yV a)) (vT a q (yD a)) mY dY ∧ 15708 / 10000 * (mJ * dY + mY * dJ) ≤ ε ∧
  mJ ≤ 11 / 10 ∧ mY ≤ 5 / 2 ∧ dJ ≤ 37 / 10 ^ 10 ∧ dY ≤ 11 / 10 ^ 9

end Mathri.Special.BesselJV
