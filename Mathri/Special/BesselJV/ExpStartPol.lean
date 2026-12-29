/-
The numbers of the start of the exponential form (`Mathri.Special.BesselJV.ExpStart`): `η` and `e^(σ·η)` by the polynomials `T`, `X` in `33q/10`
(`exOK`), and the form at `b = 1` of its cell against the polynomial of the transition cell `c`, in the variable `b` of `c`: the value (`evOK`) and
the derivative (`ezOK`). `start_of` puts them together.
-/
module

public import Mathri.Special.BesselJV.ExpStart
public import Mathri.Special.BesselJV.ExpCell
public import Mathri.Special.BesselJV.Edge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN hiding edge_val evOK ezOK teOK_spec evOK_spec ezOK_spec
open Mathri.Poly (mul deriv)

/-- `|p| ≤ r` on `[0, 1]`. -/
def cOZ (r : ℤ) (p : List ℤ) : Bool := decide (0 ≤ r) && cOK r.toNat p

theorem cOZ_spec {r : ℤ} {p : List ℤ} (h : cOZ r p = true) {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) : |ev1 b p| ≤ r := by
  rw [cOZ, Bool.and_eq_true, decide_eq_true_eq] at h
  have := cOK_spec h.2 b0 b1
  rwa [show ((r.toNat : ℕ) : ℝ) = ((r.toNat : ℤ) : ℝ) by push_cast; rfl, Int.toNat_of_nonneg h.1] at this

/-! ## The exponential -/

/-- `T/2^50` against `η`, `X/2^50` against `e^(σ·T/2^50)`, in `33q/10`. -/
def exOK (Kt Kx σ : ℤ) (T X : List ℤ) : Bool :=
  cOZ (216513 * Kt) (ad1 1 [-432344 * 2 ^ 50] (mul [216513, -104040] (ad1 2 (T.map (3 * ·)) (0 :: deriv T)))) &&
  (cOZ (2 ^ 50 * Kx) (ad1 (-σ) ((deriv X).map (2 ^ 50 * ·)) (mul (deriv T) X)) && cOZ (2 ^ 50) (ad1 5 [-4 * 2 ^ 50] T))

private theorem exp_le_3 {u : ℝ} (hu : u ≤ 101 / 100) : Real.exp u ≤ 3 := by
  have a : Real.exp (101 / 100) = Real.exp 1 * Real.exp (1 / 100) := by rw [← Real.exp_add]; norm_num
  have b : Real.exp (1 / 100) ≤ 100 / 99 :=
    (Real.exp_bound_div_one_sub_of_interval (x := 1 / 100) (by norm_num) (by norm_num)).trans (by norm_num)
  have c : Real.exp 1 ≤ 2719 / 1000 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have := mul_le_mul c b (Real.exp_pos _).le (by norm_num)
  rw [← a] at this
  exact ((Real.exp_le_exp.2 hu).trans this).trans (by norm_num)

private theorem exp_sub_le {u v : ℝ} (hu : u ≤ 101 / 100) (hv : v ≤ 101 / 100) : |Real.exp u - Real.exp v| ≤ 3 * |u - v| := by
  have key : ∀ u v : ℝ, u ≤ 101 / 100 → Real.exp u - Real.exp v ≤ 3 * |u - v| := fun u v h => by
    have a := Real.add_one_le_exp (v - u)
    have b : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add]; ring_nf
    have c := mul_le_mul_of_nonneg_left a (Real.exp_pos u).le
    have d := mul_le_mul_of_nonneg_left (le_abs_self (u - v)) (Real.exp_pos u).le
    have e := mul_le_mul_of_nonneg_right (exp_le_3 h) (abs_nonneg (u - v))
    rw [b]
    linarith only [c, d, e]
  rw [abs_sub_le_iff]
  exact ⟨key u v hu, by rw [abs_sub_comm]; exact key v u hv⟩

theorem exOK_spec {Kt Kx σ : ℤ} {T X : List ℤ} (h : exOK Kt Kx σ T X = true) (hσ : |(σ : ℝ)| = 1) {ε₀ : ℝ}
    (h0 : |ev1 0 X / 2 ^ 50 - Real.exp (σ * (ev1 0 T / 2 ^ 50))| ≤ ε₀) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 10 / 33) (small : (Kt : ℝ) ≤ 2 ^ 43) :
    |ev1 (33 / 10 * q) X / 2 ^ 50 - Real.exp (σ * etA q)| ≤ 3 * (Kx / 2 ^ 50 + ε₀) + 3 * (Kt / 2 ^ 50) ∧
      Real.exp (-etA q) ≤ 3 / 5 ∧ Real.exp (etA q) ≤ 3 := by
  rw [exOK, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have tb : ∀ b, 0 ≤ b → b ≤ 1 → 3 / 5 ≤ ev1 b T / 2 ^ 50 ∧ ev1 b T / 2 ^ 50 ≤ 1 := fun b b0 b1 => by
    have x := abs_le.1 (cOZ_spec h3 b0 b1)
    simp only [ad1_ev, ev1] at x
    push_cast at x
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · linarith only [x.1]
    · linarith only [x.2]
  have b0 : 0 ≤ 33 / 10 * q := by positivity
  have b1 : 33 / 10 * q ≤ 1 := by linarith only [hq1]
  have t := etA_near (f := fun q => ev1 (33 / 10 * q) T / 2 ^ 50) (f' := fun q => ev1 (33 / 10 * q) (deriv T) * (33 / 10) / 2 ^ 50) (ε := Kt / 2 ^ 50)
    (fun q => (((ev1_has T _).comp q ((hasDerivAt_id q).const_mul (33 / 10 : ℝ))).div_const _).congr_deriv (by simp only [id]; ring))
    (fun q q0 q1 => by
      have L := cOZ_spec h1 (b := 33 / 10 * q) (by positivity) (by linarith only [q1])
      rw [ad1_ev, mul_ev1, ad1_ev, smul_ev] at L
      simp only [ev1] at L
      push_cast at L
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 216513)
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50), ← abs_mul, ← abs_of_pos (by norm_num : (0 : ℝ) < 216513), ← abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 216513)]
      refine (le_of_eq ?_).trans L
      congr 1
      rw [sA]; field_simp; ring) hq hq1
  have x := exA_near (τ := fun b => ev1 b T / 2 ^ 50) (τ' := fun b => ev1 b (deriv T) / 2 ^ 50) (X := fun b => ev1 b X / 2 ^ 50)
    (X' := fun b => ev1 b (deriv X) / 2 ^ 50) (ε := Kx / 2 ^ 50) hσ (fun b => (ev1_has T b).div_const _) (fun b => (ev1_has X b).div_const _)
    (fun b b0 b1 => by
      have L := cOZ_spec h2 b0 b1
      rw [ad1_ev, mul_ev1, smul_ev] at L
      push_cast at L
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 50)
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50), ← abs_mul, ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)]
      refine (le_of_eq ?_).trans (L.trans_eq (by norm_num))
      congr 1
      field_simp; ring) h0 (fun b c b0 b1 c0 c1 => by
        have u := tb b b0 b1; have v := tb c c0 c1
        rw [abs_le]; constructor <;> linarith only [u.1, u.2, v.1, v.2]) b0 b1
  have tq := tb _ b0 b1
  have t' := abs_le.1 t
  have k0 : (Kt : ℝ) / 2 ^ 50 ≤ 1 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith only [small]
  have tl : 59 / 100 ≤ etA q := by linarith only [t'.2, k0, tq.1]
  have tu : etA q ≤ 101 / 100 := by linarith only [t'.1, k0, tq.2]
  have e6 : Real.exp (-etA q) ≤ 3 / 5 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 59 / 100) (by norm_num)
    refine (Real.exp_le_exp.2 (neg_le_neg tl)).trans ?_
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
  refine ⟨?_, e6, exp_le_3 tu⟩
  have s1 : ∀ u : ℝ, 0 ≤ u → u ≤ 101 / 100 → σ * u ≤ 101 / 100 := fun u h0 h => by
    have := le_abs_self (σ * u)
    rw [abs_mul, hσ, one_mul, abs_of_nonneg h0] at this
    exact this.trans h
  have d := exp_sub_le (s1 (ev1 (33 / 10 * q) T / 2 ^ 50) (by linarith only [tq.1]) (by linarith only [tq.2])) (s1 (etA q) (by linarith only [tl]) tu)
  rw [← mul_sub, abs_mul, hσ, one_mul] at d
  have := abs_sub_le (ev1 (33 / 10 * q) X / 2 ^ 50) (Real.exp (σ * (ev1 (33 / 10 * q) T / 2 ^ 50))) (Real.exp (σ * etA q))
  linarith only [this, x, d, t]

/-! ## The form against the transition region -/

/-- `M` at `b = 1`, in the variable `b` of the cell `c`; with its scale. -/
def r1 (e : Ec) (c : Cl) (M : List (List ℤ)) : List ℤ × ℤ := cmp (1156000 * c.A) (1156000 * c.B) (24057 * e.p) (rs1 M)

/-- `T` at `S = -s²`; the scale is `(59049·W)^length`. -/
def rT (c : Cl) (T : List (List ℤ)) : List ℤ := rowE (-231200 - 59049 * c.L) (59049 * c.W) T

/-- `κ·pT` against `X·W`, `κ = κn/κd`, in units of `2^-54`. -/
def evOK (κn κd K : ℤ) (c : Cl) (T : List (List ℤ)) (e : Ec) (M : List (List ℤ)) (X : List ℤ) : Bool :=
  decide (0 < κd ∧ 0 < c.W ∧ e.A * 39304 + e.B * 39304 = e.D * 19683) &&
  match cmp c.A c.B 40 X, r1 e c M with
  | (x, dx), (w, dw) => cOZ (K * (κd * (59049 * c.W) ^ T.length * dx * 2 ^ 50 * dw * e.H))
      (ad1 (-(κd * (59049 * c.W) ^ T.length)) ((rT c T).map (κn * dx * 2 ^ 50 * dw * e.H * ·)) (mul x w))

/-- `s²·W·pV - pT·(((1 - ω)/2 - σ·s³)·W + (1 - ω)·E W)`, in units of `2^-54`. -/
def ezOK (σ K : ℤ) (c : Cl) (T : List (List ℤ)) (e : Ec) (M : List (List ℤ)) : Bool :=
  decide (0 < c.W ∧ e.A * 39304 + e.B * 39304 = e.D * 19683) &&
  match r1 e c M, r1 e c (eN e.A e.B 0 M) with
  | (w, dw), (w', dw') => cOZ (K * (433026 * (59049 * c.W) ^ T.length * (59049 * c.W) ^ (vM c T).length * (10692 * c.W) * dw * dw' * e.B * e.H * 2 ^ 54))
      (ad1 (-((59049 * c.W) ^ (vM c T).length * (10692 * c.W))) ((mul w (rT c (vM c T))).map (686664 * (59049 * c.W) ^ T.length * dw' * e.B * ·))
        (mul (rT c T) (ad1 1 ((mul [216513 - 2601 * c.A - 864688 * σ, -2601 * c.B] w).map (dw' * e.B * ·))
          ((mul [433026 - 5202 * c.A, -5202 * c.B] w').map (dw * ·)))))

private theorem scale {A B c K : ℝ} (c0 : 0 < c) (h : |A| ≤ K * c) (e : A = B * c) : |B| ≤ K := by
  rw [e, abs_mul, abs_of_pos c0] at h
  exact le_of_mul_le_mul_right h c0

section
variable {c : Cl} {e : Ec} {n x q : ℝ}

private theorem a_e (hW : 0 < c.W) : ((59049 * c.W : ℤ) : ℝ) * aC c (-sA ^ 2) = ((-231200 - 59049 * c.L : ℤ) : ℝ) := by
  have w : (c.W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  rw [aC, sA]; push_cast; field_simp; norm_num

private theorem b_e (hc : e.ok = true) (hg : gE n x = 1 / sA ^ 3) (h : e.A * 39304 + e.B * 39304 = e.D * 19683) : eb e n x = 1 := by
  obtain ⟨-, -, B0, D0, -⟩ := Ec.ok_spec hc
  have h : (e.A : ℝ) * 39304 + e.B * 39304 = e.D * 19683 := by exact_mod_cast h
  rw [eb, hg, sA, div_eq_one_iff_eq B0.ne']; norm_num; linarith only [h]

private theorem r1_ev (hc : e.ok = true) (hB : 0 < c.B) (hw : wE n x = sA ^ 2 * q) (M : List (List ℤ)) :
    ((r1 e c M).2 : ℝ) = (24057 * e.p) ^ M.length ∧ ev1 (bC c q) (r1 e c M).1 = (24057 * e.p) ^ M.length * ev2 (ea e n x) 1 M := by
  obtain ⟨p0, -, -, -, -⟩ := Ec.ok_spec hc
  have p : 0 < e.p := by exact_mod_cast p0
  have B0 : (0 : ℝ) < c.B := by exact_mod_cast hB
  have := cmp_ev (A' := 1156000 * c.A) (B' := 1156000 * c.B) (D' := 24057 * e.p) (by positivity) (b := bC c q) (x := ea e n x) (by
    rw [ea, bC, hw, sA]; push_cast; field_simp; ring) (rs1 M)
  rw [rs1_ev, rs1, List.length_map] at this
  push_cast at this
  exact this

theorem evOK_spec {κn κd K : ℤ} {T M : List (List ℤ)} {X : List ℤ} (h : evOK κn κd K c T e M X = true) (hc : e.ok = true) (hB : 0 < c.B)
    (hg : gE n x = 1 / sA ^ 3) (hw : wE n x = sA ^ 2 * q) (b0 : 0 ≤ bC c q) (b1 : bC c q ≤ 1) :
    |κn / κd * pT c T q (-sA ^ 2) - ev1 (33 / 10 * q) X / 2 ^ 50 * eW e M n x| ≤ (K : ℝ) / 2 ^ 54 := by
  obtain ⟨p0, -, -, -, H0⟩ := Ec.ok_spec hc
  have B0 : (0 : ℝ) < c.B := by exact_mod_cast hB
  rw [evOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, W0, hE⟩, h⟩ := h
  have eb1 := b_e hc hg hE
  obtain ⟨d2, v2⟩ := r1_ev hc hB hw M
  obtain ⟨d1, v1⟩ := cmp_ev (A' := c.A) (B' := c.B) (D' := 40) (by norm_num) (b := bC c q) (x := 33 / 10 * q) (by
    rw [bC]; push_cast; field_simp; ring) X
  generalize r1 e c M = rw' at *
  generalize cmp c.A c.B 40 X = rx at *
  obtain ⟨w, dw⟩ := rw'
  obtain ⟨xx, dx⟩ := rx
  dsimp only at *
  have L := cOZ_spec h b0 b1
  rw [ad1_ev, smul_ev, mul_ev1, rT, rowE_ev (a_e W0), v1, v2] at L
  have d0 : (0 : ℝ) < κd := by exact_mod_cast hd
  have W0' : (0 : ℝ) < c.W := by exact_mod_cast W0
  rw [pT, eW, eS, eb1]
  push_cast at L d1
  rw [d1, d2] at L
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
  have q1 : 0 < (59049 * (c.W : ℝ)) ^ T.length := by positivity
  have q2 : 0 < (40 : ℝ) ^ X.length := by positivity
  have q3 : 0 < (24057 * (e.p : ℝ)) ^ M.length := by positivity
  generalize (59049 * (c.W : ℝ)) ^ T.length = c₁ at *
  generalize (40 : ℝ) ^ X.length = c₂ at *
  generalize (24057 * (e.p : ℝ)) ^ M.length = c₃ at *
  refine scale (c := κd * c₁ * c₂ * 2 ^ 50 * c₃ * e.H) (by positivity) (L.trans_eq (by norm_num)) ?_
  field_simp; ring

theorem ezOK_spec {σ K : ℤ} {T M : List (List ℤ)} (h : ezOK σ K c T e M = true) (hc : e.ok = true) (hB : 0 < c.B)
    (hg : gE n x = 1 / sA ^ 3) (hw : wE n x = sA ^ 2 * q) (b0 : 0 ≤ bC c q) (b1 : bC c q ≤ 1) :
    |sA ^ 2 * eW e M n x * pV c T q (-sA ^ 2) -
      pT c T q (-sA ^ 2) * (((1 - wE n x) / 2 - σ * sA ^ 3) * eW e M n x + (1 - wE n x) * eW₁ e M n x)| ≤ (K : ℝ) / 2 ^ 54 := by
  obtain ⟨p0, -, B0', -, H0⟩ := Ec.ok_spec hc
  have B0 : (0 : ℝ) < c.B := by exact_mod_cast hB
  rw [ezOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨W0, hE⟩, h⟩ := h
  have eb1 := b_e hc hg hE
  obtain ⟨d2, v2⟩ := r1_ev hc hB hw M
  obtain ⟨d3, v3⟩ := r1_ev hc hB hw (eN e.A e.B 0 M)
  generalize r1 e c M = rw' at *
  generalize r1 e c (eN e.A e.B 0 M) = rx at *
  obtain ⟨w, dw⟩ := rw'
  obtain ⟨w', dw'⟩ := rx
  dsimp only at *
  have L := cOZ_spec h b0 b1
  rw [ad1_ev, smul_ev, mul_ev1, mul_ev1, ad1_ev, smul_ev, smul_ev, mul_ev1, mul_ev1, rT, rT, rowE_ev (a_e W0), rowE_ev (a_e W0), v2, v3] at L
  simp only [ev1] at L
  have W0' : (0 : ℝ) < c.W := by exact_mod_cast W0
  have oq : wE n x = 289 * (c.A + c.B * bC c q) / 24057 := by rw [hw, bC, sA]; field_simp; ring
  rw [pT, pV, eW, eW₁, eS, eS, eb1, oq]
  push_cast at L
  rw [d2, d3] at L
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
  have q1 : 0 < (59049 * (c.W : ℝ)) ^ T.length := by positivity
  have q2 : 0 < (59049 * (c.W : ℝ)) ^ (vM c T).length := by positivity
  have q3 : 0 < (24057 * (e.p : ℝ)) ^ M.length := by positivity
  have q4 : 0 < (24057 * (e.p : ℝ)) ^ (eN e.A e.B 0 M).length := by positivity
  generalize (59049 * (c.W : ℝ)) ^ T.length = c₁ at *
  generalize (59049 * (c.W : ℝ)) ^ (vM c T).length = c₂ at *
  generalize (24057 * (e.p : ℝ)) ^ M.length = c₃ at *
  generalize (24057 * (e.p : ℝ)) ^ (eN e.A e.B 0 M).length = c₄ at *
  generalize ev2 _ _ T = t at *
  generalize ev2 _ _ (vM c T) = v at *
  generalize ev2 _ _ M = m at *
  generalize ev2 _ _ (eN e.A e.B 0 M) = m₁ at *
  generalize bC c q = b at *
  refine scale (c := 433026 * c₁ * c₂ * (10692 * c.W) * c₃ * c₄ * e.B * e.H * 2 ^ 54) (by positivity) (L.trans_eq (by norm_num)) ?_
  rw [sA]; field_simp; ring

end

/-! ## The start -/

/-- `Ed` and `ζ` bound the quotient and `Z` at the start: `m ≤ W ≤ M'`, `|E W| ≤ M₁`, `B` bounds `e^(-σ·η)`. -/
def stOK (κ B m M' M₁ Ke Kz ε dΦ dV E ζ : ℚ) : Bool :=
  decide (0 < m ∧ 0 ≤ B ∧ 0 ≤ dV ∧ (|κ| * dΦ + Ke + ε * M') * B / m ≤ E ∧
    |κ| * B / (34 / 27) ^ 3 * (Kz + (34 / 27) ^ 2 * M' * dV + dΦ * ((1 / 2 + (34 / 27) ^ 3) * M' + M₁)) ≤ ζ)

theorem start_of {f df : ℝ → ℝ} {n q : ℝ} (hn : 0 < n) (hq : 0 < q) (hq1 : q ≤ 10 / 33) (h3 : q ^ 3 * n ^ 2 = 1) {σ : ℤ} (hσ : |(σ : ℝ)| = 1) {c' : ℝ}
    (hc' : c' ≠ 0) {κ B m M' M₁ Ke Kz ε dΦ dV E ζ : ℚ} (ok : stOK κ B m M' M₁ Ke Kz ε dΦ dV E ζ = true) (hκ : K0 * √sA = c' * κ) {W W₁ : ℝ → ℝ}
    {pΦ pV X : ℝ} (w0 : (m : ℝ) ≤ W (xT n q (-sA ^ 2))) (w1 : W (xT n q (-sA ^ 2)) ≤ M') (w2 : |W₁ (xT n q (-sA ^ 2))| ≤ M₁)
    (hΦ : |fT n q f (-sA ^ 2) - pΦ| ≤ (dΦ : ℝ)) (hV : |vT n q df (-sA ^ 2) - pV| ≤ (dV : ℝ)) (hX : |X - Real.exp (σ * etA q)| ≤ ε)
    (hB : Real.exp (-(σ * etA q)) ≤ B) (h1 : |κ * pΦ - X * W (xT n q (-sA ^ 2))| ≤ (Ke : ℝ))
    (h2 : |sA ^ 2 * W (xT n q (-sA ^ 2)) * pV - pΦ * (((1 - wE n (xT n q (-sA ^ 2))) / 2 - σ * sA ^ 3) * W (xT n q (-sA ^ 2)) +
      (1 - wE n (xT n q (-sA ^ 2))) * W₁ (xT n q (-sA ^ 2)))| ≤ (Kz : ℝ)) :
    |f (xT n q (-sA ^ 2)) / c' / (aE σ n (xT n q (-sA ^ 2)) * W (xT n q (-sA ^ 2))) - 1| ≤ E ∧
      |zE σ n (fun x => f x / c') (fun x => df x / c') W W₁ (xT n q (-sA ^ 2))| ≤ ζ * (aE σ n (xT n q (-sA ^ 2)) ^ 2 * rE n (xT n q (-sA ^ 2))) := by
  obtain ⟨m0, B0, V0, o1, o2⟩ := of_decide_eq_true ok
  have m0 : (0 : ℝ) < m := by exact_mod_cast m0
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast B0
  have o1 := (Rat.cast_le (K := ℝ)).2 o1
  have o2 := (Rat.cast_le (K := ℝ)).2 o2
  push_cast at o1 o2
  obtain ⟨⟨x0, xn⟩, -, -, -, -⟩ := edgeA hn hq hq1 h3
  have W0 := m0.trans_le w0
  have sp : 0 < sA := by rw [sA]; norm_num
  obtain ⟨e1, e2⟩ := edge_val (f := f) (df := df) hn hq hq1 h3 (σ := σ) hc' hκ W W₁ W0
  have a0 := aE_pos σ x0 xn
  have r0 := rE_pos x0 xn
  have ω0 := wE_pos x0 xn
  have ω1 := wE_lt x0 xn
  have y := edge_yA hΦ hX W0.le w1 h1
  have z := edge_zA (σ := σ) hΦ hV W0.le w1 w2 ω0.le ω1.le hσ h2
  have e0 := Real.exp_pos (-(σ * etA q))
  have ee : Real.exp (σ * etA q) * Real.exp (-(σ * etA q)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  generalize W (xT n q (-sA ^ 2)) = w at *
  generalize W₁ (xT n q (-sA ^ 2)) = w₁ at *
  generalize wE n (xT n q (-sA ^ 2)) = ω at *
  generalize fT n q f (-sA ^ 2) = Φ at *
  generalize vT n q df (-sA ^ 2) = V at *
  constructor
  · rw [e1]
    have t : (κ : ℝ) * Φ * Real.exp (-(σ * etA q)) / w - 1 = (κ * Φ - Real.exp (σ * etA q) * w) * Real.exp (-(σ * etA q)) / w := by
      field_simp; linear_combination w * ee
    rw [t, abs_div, abs_mul, abs_of_pos e0, abs_of_pos W0]
    exact (div_le_div₀ (mul_nonneg ((abs_nonneg _).trans y) B0) (mul_le_mul y hB e0.le ((abs_nonneg _).trans y)) m0 w0).trans o1
  · refine (congrArg abs e2).trans_le ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < aE σ n (xT n q (-sA ^ 2)) ^ 2 * rE n (xT n q (-sA ^ 2)))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_mul, abs_div, abs_mul, abs_of_pos e0, abs_of_pos (by positivity : 0 < sA ^ 3)]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (abs_nonneg _)) (by positivity)) z (abs_nonneg _) (by positivity)) ?_
    rw [sA]; exact o2

end Mathri.Special.BesselJV
