/-
The numbers of the region below the transition at the borders of its cells: from a cell to the next at `g = k/(N·s³)` (`jnOK`), and at the right
end against the leftmost cell of the transition region (`ejOK`, `eyOK`, `ezOK`), with `η` and `e^(σ·η)` by the polynomials `T`, `X` (`TeOK`).
-/
module

public import Mathri.Special.BesselN.ExpPol
public import Mathri.Special.BesselN.ExpEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (force mul deriv)

/-- The value at `b = 0`. -/
def hd0 (M : List (List ℤ)) : List ℤ := M.map fun r => r.headD 0

/-- The value at `b = 1`. -/
def rs1 (M : List (List ℤ)) : List ℤ := M.map fun r => r.foldr (fun x y => Int.add x y) 0

/-- `v^(length)·L` at `x = u·y/v`. -/
def scl (u v : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: L => v ^ (L.length + 1) * c :: (scl u v L).map (u * ·)

/-- `v^(length)·M` at `a = u/v`. -/
def rowE (u v : ℤ) : List (List ℤ) → List ℤ
  | [] => []
  | r :: M => ad1 u (r.map (v ^ (M.length + 1) * ·)) (rowE u v M)

theorem hd0_ev (a : ℝ) : ∀ M : List (List ℤ), ev1 a (hd0 M) = ev2 a 0 M
  | [] => rfl
  | r :: M => by
    have := hd0_ev a M
    rw [hd0] at this
    rw [hd0, List.map_cons, ev1, this, ev2]
    cases r <;> simp [ev1]

theorem rs1_ev (a : ℝ) : ∀ M : List (List ℤ), ev1 a (rs1 M) = ev2 a 1 M
  | [] => rfl
  | r :: M => by
    have := rs1_ev a M
    rw [rs1] at this
    rw [rs1, List.map_cons, ev1, this, ev2]
    congr 1
    induction r with
    | nil => simp [ev1]
    | cons c r ih => rw [List.foldr_cons, ev1, ← ih, one_mul]; simp only [Int.add_def]; push_cast; ring

theorem scl_ev {u v : ℤ} {x y : ℝ} (h : v * x = u * y) : ∀ L : List ℤ, ev1 y (scl u v L) = v ^ L.length * ev1 x L
  | [] => by simp [scl, ev1]
  | c :: L => by
    rw [scl, ev1, smul_ev, scl_ev h L, ev1, List.length_cons]; push_cast
    linear_combination -(v : ℝ) ^ L.length * ev1 x L * h

theorem rowE_ev {u v : ℤ} {a : ℝ} (h : v * a = u) (b : ℝ) : ∀ M : List (List ℤ), ev1 b (rowE u v M) = v ^ M.length * ev2 a b M
  | [] => by simp [rowE, ev1, ev2]
  | r :: M => by
    rw [rowE, ad1_ev, smul_ev, rowE_ev h b M, ev2, List.length_cons]; push_cast
    linear_combination -(v : ℝ) ^ M.length * ev2 a b M * h

theorem eM_length (k : ℤ) : ∀ (M : List (List ℤ)) (i : ℤ), (eM k i M).length = M.length
  | [], _ => rfl
  | r :: M, i => by rw [eM, List.length_cons, eM_length k M, List.length_cons]

/-! ## From a cell to the next -/

def jnOK (m : ℕ) (D : ℤ) (E : List ℤ) (K p' p : ℤ) (M' M : List (List ℤ)) : Bool :=
  linOK m D E (K * p ^ M.length) (ad1 (-1) ((hd0 M').map (p ^ M.length * ·)) (scl p' p (rs1 M)))

theorem jnOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {K p' p : ℤ} {M' M : List (List ℤ)} (h : jnOK m D E K p' p M' M = true) (hp : 0 < p) (hp' : 0 < p')
    {N k : ℤ} {n x : ℝ} (hx : 0 < x) (hn : x < n) (hg : N * s3 * gE n x = k + 1) (hw : 16 * wE n x ≤ p') :
    |wC N (k + 1) p' M' n x - wC N k p M n x| ≤ K / 2 ^ 50 := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have p0' : (0 : ℝ) < p' := by exact_mod_cast hp'
  have w0 := wE_pos hx hn
  have a1 : aC p' n x ≤ 1 := by rw [aC, div_mul_eq_mul_div, div_le_one p0']; exact hw
  have L := linOK_spec h (b := aC p' n x) (by rw [aC]; positivity) a1
  have e1 : bC N (k + 1) n x = 0 := by rw [bC, hg]; push_cast; ring
  have e2 : bC N k n x = 1 := by rw [bC, hg]; ring
  have e3 : (p : ℝ) * aC p n x = p' * aC p' n x := by rw [aC, aC]; field_simp
  rw [ad1_ev, smul_ev, hd0_ev, scl_ev e3, rs1_ev, rs1, List.length_map] at L
  rw [wC, wC, e1, e2, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have pl : (0 : ℝ) < p ^ M.length := by positivity
  refine le_of_mul_le_mul_left ?_ pl
  rw [← abs_of_pos pl, ← abs_mul, abs_of_pos pl]
  push_cast at L
  convert L using 1 <;> ring_nf

/-! ## The exponential at the right end -/

private theorem exp_le_8 {u : ℝ} (hu : u ≤ 33 / 16) : Real.exp u ≤ 8 := by
  have a : Real.exp (33 / 16) = Real.exp 1 ^ 2 * Real.exp (1 / 16) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have b : Real.exp (1 / 16) ≤ 16 / 15 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 16) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have c : Real.exp 1 ≤ 2719 / 1000 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have d := pow_le_pow_left₀ (Real.exp_pos 1).le c 2
  rw [← Real.exp_le_exp] at hu
  rw [a] at hu
  have := mul_le_mul d b (Real.exp_pos _).le (by norm_num)
  linarith only [hu, this]

private theorem exp_half : Real.exp (-(15 / 16)) ≤ 1 / 2 := by
  have := Real.quadratic_le_exp_of_nonneg (x := 15 / 16) (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [this])

private theorem exp_sub_le {u v : ℝ} (hu : u ≤ 33 / 16) (hv : v ≤ 33 / 16) : |Real.exp u - Real.exp v| ≤ 8 * |u - v| := by
  have key : ∀ u v : ℝ, u ≤ 33 / 16 → Real.exp u - Real.exp v ≤ 8 * |u - v| := fun u v h => by
    have a := Real.add_one_le_exp (v - u)
    have b : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add]; ring_nf
    have c := mul_le_mul_of_nonneg_left a (Real.exp_pos u).le
    have d := mul_le_mul_of_nonneg_left (le_abs_self (u - v)) (Real.exp_pos u).le
    have e := mul_le_mul_of_nonneg_right (exp_le_8 h) (abs_nonneg (u - v))
    rw [b]
    linarith only [c, d, e]
  rw [abs_sub_le_iff]
  exact ⟨key u v hu, by rw [abs_sub_comm]; exact key v u hv⟩

/-- `τ = T/2^50` against `η`, `X/2^50` against `e^(σ·τ)`, `b = 25q/4`. -/
structure TeOK (Kt Kx σ : ℤ) (T X : List ℤ) : Prop where
  t : linOK 17 7 [1, 3, 6, 7] (Kt * 32768000000) (ad1 (-1) (mul [32768000000, -13021106688] (ad1 2 (T.map (3 * ·)) (0 :: deriv T)))
    [5043 ^ 3 * 1125899906842624]) = true
  x : linOK 32 7 [1, 3, 6, 7] (Kx * 1125899906842624) (ad1 (-σ) ((deriv X).map (1125899906842624 * ·)) (mul (deriv T) X)) = true
  lo : nnOK 17 7 [1, 3, 6, 7] [pad 17 (ad1 1 [-1125899906842624] T)] = true
  hi : nnOK 17 7 [1, 3, 6, 7] [pad 17 (ad1 (-1) [2251799813685248] T)] = true

theorem teOK_spec {Kt Kx σ : ℤ} {T X : List ℤ} (h : TeOK Kt Kx σ T X) (hσ : |(σ : ℝ)| = 1) {ε₀ : ℝ}
    (h0 : |ev1 0 X / 2 ^ 50 - Real.exp (σ * (ev1 0 T / 2 ^ 50))| ≤ ε₀) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) (small : (Kt : ℝ) ≤ 2 ^ 46) :
    |ev1 (25 / 4 * q) X / 2 ^ 50 - Real.exp (σ * etT q)| ≤ 3 * (Kx / 2 ^ 50 + ε₀) + 8 * (Kt / 2 ^ 50) ∧
      Real.exp (-etT q) ≤ 1 / 2 ∧ Real.exp (etT q) ≤ 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : ∀ q : ℝ, 25 / 4 * (4 / 25 * q) = q := fun q => by ring
  have tb : ∀ b, 0 ≤ b → b ≤ 1 → 1 ≤ ev1 b T / 2 ^ 50 ∧ ev1 b T / 2 ^ 50 ≤ 2 := fun b b0 b1 => by
    have x := nnOK_spec h3 le_rfl zero_le_one b0 b1
    have y := nnOK_spec h4 le_rfl zero_le_one b0 b1
    simp only [ev2, pad_ev, ad1_ev, ev1] at x y
    push_cast at x y
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · linarith only [x]
    · linarith only [y]
  have b0 : 0 ≤ 25 / 4 * q := by positivity
  have b1 : 25 / 4 * q ≤ 1 := by linarith only [hq1]
  have t := eta_near (f := fun q => ev1 (25 / 4 * q) T / 2 ^ 50) (f' := fun q => ev1 (25 / 4 * q) (deriv T) * (25 / 4) / 2 ^ 50) (ε := Kt / 2 ^ 50)
    (fun q => (((ev1_has T _).comp q ((hasDerivAt_id q).const_mul (25 / 4 : ℝ))).div_const _).congr_deriv (by simp only [id]; ring))
    (fun q q0 q1 => by
      have L := linOK_spec h1 (b := 25 / 4 * q) (by positivity) (by linarith only [q1])
      rw [ad1_ev, mul_ev1, ad1_ev, smul_ev] at L
      simp only [ev1] at L
      push_cast at L
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 32768000000)
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50), ← abs_mul, ← abs_of_pos (by norm_num : (0 : ℝ) < 32768000000), ← abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32768000000), mul_comm (32768000000 : ℝ) Kt]
      refine (le_of_eq ?_).trans L
      congr 1
      rw [sE]; ring) hq hq1
  have x := exp_near (τ := fun b => ev1 b T / 2 ^ 50) (τ' := fun b => ev1 b (deriv T) / 2 ^ 50) (X := fun b => ev1 b X / 2 ^ 50)
    (X' := fun b => ev1 b (deriv X) / 2 ^ 50) (ε := Kx / 2 ^ 50) hσ (fun b => (ev1_has T b).div_const _) (fun b => (ev1_has X b).div_const _)
    (fun b b0 b1 => by
      have L := linOK_spec h2 b0 b1
      rw [ad1_ev, mul_ev1, smul_ev] at L
      push_cast at L
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 50)
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50), ← abs_mul, ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)]
      refine (le_of_eq ?_).trans (L.trans (le_of_eq (by ring)))
      congr 1
      ring) h0 tb b0 b1
  have tq := tb _ b0 b1
  have t' := abs_le.1 t
  have k0 : (Kt : ℝ) / 2 ^ 50 ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; linarith only [small]
  have E8 : ∀ u : ℝ, u ≤ 33 / 16 → Real.exp u ≤ 8 := fun u hu => exp_le_8 hu
  have tl : -etT q ≤ -(15 / 16) := by linarith only [t'.2, k0, tq.1]
  have tu : etT q ≤ 33 / 16 := by linarith only [t'.1, k0, tq.2]
  refine ⟨?_, (Real.exp_le_exp.2 tl).trans exp_half, E8 _ tu⟩
  have s1 : ∀ u : ℝ, 0 ≤ u → u ≤ 33 / 16 → σ * u ≤ 33 / 16 := fun u h0 h => by
    have := le_abs_self (σ * u)
    rw [abs_mul, hσ, one_mul, abs_of_nonneg h0] at this
    exact this.trans h
  have d := exp_sub_le (s1 (ev1 (25 / 4 * q) T / 2 ^ 50) (by linarith only [tq.1]) (by linarith only [tq.2])) (s1 (etT q) (by linarith only [tl]) tu)
  rw [← mul_sub, abs_mul, hσ, one_mul] at d
  have := abs_sub_le (ev1 (25 / 4 * q) X / 2 ^ 50) (Real.exp (σ * (ev1 (25 / 4 * q) T / 2 ^ 50))) (Real.exp (σ * etT q))
  linarith only [this, x, d, t]

/-! ## The right end against the transition region -/

/-- `κ·pT` against `X·W` at the right end, `κ = κn/κd`, in units of `2^-50`. -/
def evOK (m : ℕ) (D : ℤ) (E : List ℤ) (κn κd p K : ℤ) (T M : List (List ℤ)) (X : List ℤ) : Bool :=
  linOK m D E (K * (κd * 1125899906842624 * 3072000 ^ T.length * (p * 256000000) ^ M.length))
    (ad1 (-(κd * 3072000 ^ T.length)) ((rowE 173469 3072000 T).map (κn * 1125899906842624 * (p * 256000000) ^ M.length * ·))
      (mul X (scl (64 * 5043 ^ 2) (p * 256000000) (rs1 M))))

/-- `s²·W·pV - pT·(((1 - ω)/2 - σ·s³)·W + (1 - ω)·E W)` at the right end, in units of `2^-50`. -/
def ezOK (m : ℕ) (D : ℤ) (E : List ℤ) (σ k p K : ℤ) (T M : List (List ℤ)) : Bool :=
  force2 (vM (-3168) T) fun V => force2 (eM k 0 M) fun M₁ => force (scl (64 * 5043 ^ 2) (p * 256000000) (rs1 M)) fun W =>
    force (scl (64 * 5043 ^ 2) (p * 256000000) (rs1 M₁)) fun W₁ =>
    linOK m D E (K * (2 * 3200 ^ 3 * 64000000 * 140625 * 1125899906842624 * 3072000 ^ T.length * 3072000 ^ V.length * (p * 256000000) ^ M.length))
      (ad1 (-1) ((mul W (rowE 173469 3072000 V)).map (2 * 5043 ^ 2 * 3200 * 64000000 * 3072000 ^ T.length * ·))
        ((mul (rowE 173469 3072000 T) (ad1 1 (mul [3200 ^ 3 * 64000000 - 2 * σ * 5043 ^ 3 * 64000000, -(3200 ^ 3 * 5043 ^ 2)] W)
          (mul [2 * 3200 ^ 3 * 64000000, -(2 * 3200 ^ 3 * 5043 ^ 2)] W₁))).map (140625 * 3072000 ^ V.length * ·)))

theorem ev_scale {A B c K : ℝ} (c0 : 0 < c) (h : |A| ≤ K * c) (e : A = B * c) : |B| ≤ K := by
  rw [e, abs_mul, abs_of_pos c0] at h
  exact le_of_mul_le_mul_right h c0

private theorem a_e : ((3072000 : ℤ) : ℝ) * aS (-3168) (-sE ^ 2) = (173469 : ℤ) := by rw [aS, sE]; norm_num

private theorem w_e {p : ℤ} (hp : 0 < p) {n x q : ℝ} (hw : wE n x = sE ^ 2 * q) :
    ((p * 256000000 : ℤ) : ℝ) * aC p n x = (64 * 5043 ^ 2 : ℤ) * (25 / 4 * q) := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [aC, hw, sE]; push_cast; field_simp; norm_num; ring

theorem evOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {κn κd p K : ℤ} {T M : List (List ℤ)} {X : List ℤ} (h : evOK m D E κn κd p K T M X = true)
    (hd : 0 < κd) (hp : 0 < p) {N k : ℤ} {n x q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) (hw : wE n x = sE ^ 2 * q) (hb : bC N k n x = 1) :
    |κn / κd * pT (-3168) T q (-sE ^ 2) - ev1 (25 / 4 * q) X / 2 ^ 50 * wC N k p M n x| ≤ (K : ℝ) / 2 ^ 50 := by
  have L := linOK_spec h (b := 25 / 4 * q) (by positivity) (by linarith only [hq1])
  rw [ad1_ev, smul_ev, mul_ev1, rowE_ev a_e, scl_ev (w_e hp hw), rs1_ev, rs1, List.length_map] at L
  have d0 : (0 : ℝ) < κd := by exact_mod_cast hd
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [pT, wC, hb]
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)]
  push_cast at L
  refine ev_scale (c := κd * 1125899906842624 * 3072000 ^ T.length * (p * 256000000) ^ M.length) (by positivity) L ?_
  field_simp; ring

theorem ezOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {σ k p K : ℤ} {T M : List (List ℤ)} (h : ezOK m D E σ k p K T M = true)
    (hp : 0 < p) {N : ℤ} {n x q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) (hw : wE n x = sE ^ 2 * q) (hb : bC N k n x = 1) :
    |sE ^ 2 * wC N k p M n x * pV (-3168) T q (-sE ^ 2) -
      pT (-3168) T q (-sE ^ 2) * (((1 - wE n x) / 2 - σ * sE ^ 3) * wC N k p M n x + (1 - wE n x) * wC N k p (eM k 0 M) n x)| ≤ (K : ℝ) / 2 ^ 50 := by
  simp only [ezOK, force2_eq, Mathri.Poly.force_eq] at h
  have L := linOK_spec h (b := 25 / 4 * q) (by positivity) (by linarith only [hq1])
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [ad1_ev, smul_ev, smul_ev, mul_ev1, mul_ev1, ad1_ev, mul_ev1, mul_ev1, rowE_ev a_e, rowE_ev a_e, scl_ev (w_e hp hw), scl_ev (w_e hp hw),
    rs1_ev, rs1_ev, rs1, rs1, List.length_map, List.length_map, eM_length] at L
  simp only [ev1] at L
  rw [pT, pV, wC, wC, hb, hw]
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)]
  push_cast at L
  refine ev_scale (c := 664082786653543858176000000000000000000 * 3072000 ^ T.length * 3072000 ^ (vM (-3168) T).length *
    (p * 256000000) ^ M.length) (by positivity) L ?_
  rw [sE]
  generalize ev2 _ _ T = t
  generalize ev2 _ _ (vM _ T) = v
  generalize ev2 _ _ M = w
  generalize ev2 _ _ (eM k 0 M) = w₁
  generalize (3072000 : ℝ) ^ T.length = c₁
  generalize (3072000 : ℝ) ^ (vM (-3168) T).length = c₂
  generalize ((p : ℝ) * 256000000) ^ M.length = c₃
  ring

end Mathri.Special.BesselN
