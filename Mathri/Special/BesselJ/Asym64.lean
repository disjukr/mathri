/-
`J_ν` and `Y_ν`, `ν ≤ 1`, at a large `x` as an amplitude and a phase, as `Mathri.Special.BesselJ.asyOK` does, with the sine to
degree 11 and the cosine to degree 10: next to a zero the binary64 functions need the phase within about `2^-114`.
-/
module

public import Mathri.Special.BesselJ.Asym
public import Mathri.Special.Real.PolyMul
import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox
import Mathri.Sin.F32.CR.Poly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Special.BesselJ

open Complex Finset Mathri.Special.SqrtSer Mathri.Real Mathri.Poly Mathri.Special.F64.LogRow Mathri.Special.PolyMul

/-- `cos v` to degree 10, with its remainder. -/
private theorem cos_taylor10 (v : ℝ) :
    |Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320 - v ^ 10 / 3628800)| ≤ |v| ^ 12 / 479001600 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le v 11
  rw [show 11 + 1 = 2 * 5 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- `sin v` to degree 11, with its degree-13 remainder. -/
private theorem sin_taylor11 (v : ℝ) :
    |Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 + v ^ 9 / 362880 - v ^ 11 / 39916800)| ≤ |v| ^ 13 / 6227020800 := by
  have h := Mathri.Real.abs_sin_sub_taylor_le v 12
  rw [Finset.sum_range_succ, show 12 = 2 * 5 + 2 by norm_num, Mathri.Kernel.sin_taylor_odd] at h
  have h12 : iteratedDeriv (2 * 5 + 2) Real.sin 0 = 0 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [FloatLib.Numerics.Enclosure.sinCoefficient]
  rw [h12] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- `11!·M¹¹·sin(F/M)` to degree 11, by Horner's scheme in `F2 = F²`. -/
def snH (M : ℤ) (F F2 : List ℤ) : List ℤ :=
  mul F (add [39916800 * M ^ 10] (mul F2 (add [-6652800 * M ^ 8] (mul F2 (add [332640 * M ^ 6] (mul F2 (add [-7920 * M ^ 4]
    (mul F2 (add [110 * M ^ 2] (smul (-1) F2))))))))))

/-- `11!·M¹⁰·cos(F/M)` to degree 10. -/
def csH (M : ℤ) (F2 : List ℤ) : List ℤ :=
  add [39916800 * M ^ 10] (mul F2 (add [-19958400 * M ^ 8] (mul F2 (add [1663200 * M ^ 6] (mul F2 (add [-55440 * M ^ 4]
    (mul F2 (add [990 * M ^ 2] (smul (-11) F2)))))))))

private theorem ev_one (c : ℤ) (y : ℝ) : ev [c] y = c := by simp [ev]

theorem snH_ev {M : ℤ} (hM : (0 : ℝ) < M) (F : List ℤ) (y : ℝ) :
    |ev (snH M F (mul F F)) y - 39916800 * M ^ 11 * Real.sin (ev F y / M)| ≤ 39916800 * M ^ 11 * (|ev F y / M| ^ 13 / 6227020800) := by
  have h := mul_le_mul_of_nonneg_left (sin_taylor11 (ev F y / M)) (by positivity : (0 : ℝ) ≤ 39916800 * M ^ 11)
  have e : ev (snH M F (mul F F)) y - 39916800 * M ^ 11 * Real.sin (ev F y / M) = -(39916800 * M ^ 11 * (Real.sin (ev F y / M) -
      (ev F y / M - (ev F y / M) ^ 3 / 6 + (ev F y / M) ^ 5 / 120 - (ev F y / M) ^ 7 / 5040 + (ev F y / M) ^ 9 / 362880 -
        (ev F y / M) ^ 11 / 39916800))) := by
    simp only [snH, ev_mul, ev_add, ev_smul, ev_one]; push_cast; field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 39916800 * M ^ 11)]; exact h

theorem csH_ev {M : ℤ} (hM : (0 : ℝ) < M) (F : List ℤ) (y : ℝ) :
    |ev (csH M (mul F F)) y - 39916800 * M ^ 10 * Real.cos (ev F y / M)| ≤ 39916800 * M ^ 10 * (|ev F y / M| ^ 12 / 479001600) := by
  have h := mul_le_mul_of_nonneg_left (cos_taylor10 (ev F y / M)) (by positivity : (0 : ℝ) ≤ 39916800 * M ^ 10)
  have e : ev (csH M (mul F F)) y - 39916800 * M ^ 10 * Real.cos (ev F y / M) = -(39916800 * M ^ 10 * (Real.cos (ev F y / M) -
      (1 - (ev F y / M) ^ 2 / 2 + (ev F y / M) ^ 4 / 24 - (ev F y / M) ^ 6 / 720 + (ev F y / M) ^ 8 / 40320 -
        (ev F y / M) ^ 10 / 3628800))) := by
    simp only [csH, ev_mul, ev_add, ev_smul, ev_one]; push_cast; field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 39916800 * M ^ 10)]; exact h

/-- `supIv` for `t` of `[0, 2a/2^s]`, `|t| ≤ 1/2^q`: the coefficients from the `n`-th on by their magnitudes. -/
def supT (n s q : ℕ) (a : ℤ) (p : List ℤ) (E : ℕ) : Bool :=
  force (p.take n) fun l => force (p.drop n) fun r => forceN (ab q r / 2 ^ (q * n) + 1) fun e =>
    Nat.ble e E && supIv s a a l (Nat.sub E e)

theorem supT_spec {n s q : ℕ} {a : ℤ} {p : List ℤ} {E : ℕ} (h : supT n s q a p E = true) {t : ℝ}
    (h1 : (a - a : ℝ) / 2 ^ s ≤ t) (h2 : t ≤ (a + a : ℝ) / 2 ^ s) (h3 : |t| ≤ 1 / 2 ^ q) : |ev p t| ≤ E := by
  simp only [supT, force_eq, forceN_eq, Bool.and_eq_true] at h
  obtain ⟨he, h⟩ := h
  have he := Nat.le_of_ble_eq_true he
  set e := ab q (p.drop n) / 2 ^ (q * n) + 1 with e_def
  have k1 := supIv_spec h h1 h2
  have k2 := ab_spec h3 (p.drop n)
  have k3 : (ab q (p.drop n) : ℝ) ≤ 2 ^ (q * n) * e := by
    have := (Nat.lt_mul_div_succ (ab q (p.drop n)) (Nat.two_pow_pos (q * n))).le
    exact_mod_cast this
  have k4 : |t ^ n * ev (p.drop n) t| ≤ e := by
    rw [abs_mul, abs_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) h3 n) (k2.trans k3) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [div_pow, one_pow, ← pow_mul]; field_simp
  rw [ev_take_drop t n p]
  refine (abs_add_le _ _).trans ((add_le_add k1 k4).trans (le_of_eq ?_))
  rw [show Nat.sub E e = E - e from rfl, Nat.cast_sub he]; ring

/-- `c + F2·r`. -/
def hz (c : ℤ) (F2 r : ℤ) : ℤ := forceZ r fun r => Int.add c (Int.mul F2 r)
def hn (c : ℤ) (F2 r : ℕ) : ℕ := forceN r fun r => Nat.add c.natAbs (Nat.mul F2 r)

theorem hz_eq (c F2 r : ℤ) : hz c F2 r = c + F2 * r := by rw [hz, forceZ_eq]; rfl
theorem hn_eq (c : ℤ) (F2 r : ℕ) : hn c F2 r = c.natAbs + F2 * r := by rw [hn, forceN_eq]; rfl

/-- `snH` and `csH` over `F` and `1`, at a point, and their magnitudes. -/
def snZ (M F2 : ℤ) : ℤ :=
  hz (39916800 * M ^ 10) F2 (hz (-6652800 * M ^ 8) F2 (hz (332640 * M ^ 6) F2 (hz (-7920 * M ^ 4) F2 (hz (110 * M ^ 2) (-1) F2))))
def csZ (M F2 : ℤ) : ℤ :=
  hz (39916800 * M ^ 10) F2 (hz (-19958400 * M ^ 8) F2 (hz (1663200 * M ^ 6) F2 (hz (-55440 * M ^ 4) F2 (hz (990 * M ^ 2) (-11) F2))))
def snN (M : ℤ) (F2 : ℕ) : ℕ :=
  hn (39916800 * M ^ 10) F2 (hn (-6652800 * M ^ 8) F2 (hn (332640 * M ^ 6) F2 (hn (-7920 * M ^ 4) F2 (hn (110 * M ^ 2) 1 F2))))
def csN (M : ℤ) (F2 : ℕ) : ℕ :=
  hn (39916800 * M ^ 10) F2 (hn (-19958400 * M ^ 8) F2 (hn (1663200 * M ^ 6) F2 (hn (-55440 * M ^ 4) F2 (hn (990 * M ^ 2) 11 F2))))

private theorem pk_one (m : ℕ) (c : ℤ) : pk m [c] = c := by rw [pk_cons, pk_nil]; ring

theorem snZ_eq (m : ℕ) (M : ℤ) (p F2 : List ℤ) : pk m (snH M p F2) = pk m p * snZ M (pk m F2) := by
  simp only [snH, snZ, hz_eq, pk_mul, pk_add, pk_smul, pk_one]
theorem csZ_eq (m : ℕ) (M : ℤ) (F2 : List ℤ) : pk m (csH M F2) = csZ M (pk m F2) := by
  simp only [csH, csZ, hz_eq, pk_mul, pk_add, pk_smul, pk_one]

private theorem l1_step (c : ℤ) {F r : List ℤ} {n : ℕ} (h : l1 r ≤ n) : l1 (add [c] (mul F r)) ≤ hn c (l1 F) n := by
  rw [hn_eq]
  refine (l1_add _ _).trans (Nat.add_le_add (le_of_eq (Nat.add_zero _)) ((l1_mul _ _).trans (Nat.mul_le_mul_left _ h)))

private theorem l1_base (c d : ℤ) (F : List ℤ) : l1 (add [c] (smul d F)) ≤ hn c d.natAbs (l1 F) := by
  rw [hn_eq]
  exact (l1_add _ _).trans (Nat.add_le_add (le_of_eq (Nat.add_zero _)) (le_of_eq (l1_smul _ _)))

theorem snN_ge (M : ℤ) (p F2 : List ℤ) : l1 (snH M p F2) ≤ l1 p * snN M (l1 F2) :=
  (l1_mul _ _).trans (Nat.mul_le_mul_left _ (l1_step _ (l1_step _ (l1_step _ (l1_step _ (l1_base _ _ _))))))
theorem csN_ge (M : ℤ) (F2 : List ℤ) : l1 (csH M F2) ≤ csN M (l1 F2) :=
  l1_step _ (l1_step _ (l1_step _ (l1_step _ (l1_base _ _ _))))

/-- The odd polynomial over `y` and the even one, at `m`. -/
def zV (M : ℤ) (p P2 Q2 : List ℤ) (m : ℕ) : ℤ :=
  forceZ (pk m p) fun F => forceZ (.ofNat m * (F * F)) fun F2 => pk m P2 * (F * snZ M F2) + M * (pk m Q2 * csZ M F2)
def zU (M κ : ℤ) (p P2 Q2 b : List ℤ) (m : ℕ) : ℤ :=
  forceZ (pk m p) fun F => forceZ (.ofNat m * (F * F)) fun F2 => M * (pk m P2 * csZ M F2) + (-1 * (.ofNat m * (pk m Q2 * (F * snZ M F2))) + κ * pk m b)
def nV (M : ℤ) (p P2 Q2 : List ℤ) : ℕ :=
  forceN (l1 p) fun F => forceN (F * F) fun F2 => l1 P2 * (F * snN M F2) + M.natAbs * (l1 Q2 * csN M F2)
def nU (M κ : ℤ) (p P2 Q2 b : List ℤ) : ℕ :=
  forceN (l1 p) fun F => forceN (F * F) fun F2 => M.natAbs * (l1 P2 * csN M F2) + (l1 Q2 * (F * snN M F2) + κ.natAbs * l1 b)

private theorem l1_zero (p : List ℤ) : l1 (0 :: p) = l1 p := by show (0 : ℤ).natAbs + l1 p = _; simp

theorem zV_eq (M : ℤ) (p P2 Q2 : List ℤ) (m : ℕ) :
    zV M p P2 Q2 m = pk m (add (mul P2 (snH M p (0 :: mul p p))) (smul M (mul Q2 (csH M (0 :: mul p p))))) := by
  simp only [zV, forceZ_eq, pk_add, pk_smul, pk_mul, snZ_eq, csZ_eq, pk_cons, zero_add, Int.ofNat_eq_natCast]

theorem zU_eq (M κ : ℤ) (p P2 Q2 b : List ℤ) (m : ℕ) :
    zU M κ p P2 Q2 b m = pk m (add (smul M (mul P2 (csH M (0 :: mul p p)))) (add (smul (-1) (0 :: mul Q2 (snH M p (0 :: mul p p)))) (smul κ b))) := by
  simp only [zU, forceZ_eq, pk_add, pk_smul, pk_mul, snZ_eq, csZ_eq, pk_cons, zero_add, Int.ofNat_eq_natCast]

private theorem hn_mono (c : ℤ) {F G r s : ℕ} (h1 : F ≤ G) (h2 : r ≤ s) : hn c F r ≤ hn c G s := by
  rw [hn_eq, hn_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul h1 h2) _
private theorem snN_mono (M : ℤ) {F G : ℕ} (h : F ≤ G) : snN M F ≤ snN M G :=
  hn_mono _ h (hn_mono _ h (hn_mono _ h (hn_mono _ h (hn_mono _ le_rfl h))))
private theorem csN_mono (M : ℤ) {F G : ℕ} (h : F ≤ G) : csN M F ≤ csN M G :=
  hn_mono _ h (hn_mono _ h (hn_mono _ h (hn_mono _ h (hn_mono _ le_rfl h))))

private theorem sq_le (p : List ℤ) : l1 (0 :: mul p p) ≤ l1 p * l1 p := by rw [l1_zero]; exact l1_mul p p

theorem nV_ge (M : ℤ) (p P2 Q2 : List ℤ) :
    l1 (add (mul P2 (snH M p (0 :: mul p p))) (smul M (mul Q2 (csH M (0 :: mul p p))))) ≤ nV M p P2 Q2 := by
  simp only [nV, forceN_eq]
  refine (l1_add _ _).trans (Nat.add_le_add ((l1_mul _ _).trans (Nat.mul_le_mul_left _ ((snN_ge _ _ _).trans (Nat.mul_le_mul_left _ (snN_mono _ (sq_le p)))))) ?_)
  rw [l1_smul]
  exact Nat.mul_le_mul_left _ ((l1_mul _ _).trans (Nat.mul_le_mul_left _ ((csN_ge _ _).trans (csN_mono _ (sq_le p)))))

theorem nU_ge (M κ : ℤ) (p P2 Q2 b : List ℤ) :
    l1 (add (smul M (mul P2 (csH M (0 :: mul p p)))) (add (smul (-1) (0 :: mul Q2 (snH M p (0 :: mul p p)))) (smul κ b))) ≤ nU M κ p P2 Q2 b := by
  simp only [nU, forceN_eq]
  refine (l1_add _ _).trans (Nat.add_le_add ?_ ((l1_add _ _).trans (Nat.add_le_add ?_ (le_of_eq (l1_smul _ _)))))
  · rw [l1_smul]
    exact Nat.mul_le_mul_left _ ((l1_mul _ _).trans (Nat.mul_le_mul_left _ ((csN_ge _ _).trans (csN_mono _ (sq_le p)))))
  · rw [l1_smul, l1_zero, show (-1 : ℤ).natAbs = 1 from rfl, Nat.one_mul]
    exact (l1_mul _ _).trans (Nat.mul_le_mul_left _ ((snN_ge _ _ _).trans (Nat.mul_le_mul_left _ (snN_mono _ (sq_le p)))))

/-- `Mathri.Special.BesselJ.asyOK` to higher degrees: the check of the phase `p/2^D` and the amplitude `b/2^Db` for `1/x ≤ Y = h/2^(s - 1)`, by `N` terms of the series in
`2^-S`, their polynomials to the degree `n - 1` by their values: `|φ| ≤ f`, `Ef` of the phase over `y`, `Ev`, `Eu` are the bounds of the two polynomials (the odd one over `y`), both in `y²`, `E1`, `E2` those of the
whole errors. -/
def asyD (n S N D Db ν : ℕ) (p b : List ℤ) (s h q Ef Ev Eu : ℕ) (f E1 E2 : ℚ) : Bool :=
  serOK S ν N && decide (1 ≤ N) && decide (Db ≤ S) && decide (2 * h * 2 ^ q ≤ 2 ^ s) &&
  force (serL S ν (fun k => (pq k).1) N 0) fun P => force (serL S ν (fun k => (pq k).2) N 0) fun Q =>
  force (evs P) fun P2 => force (ods Q) fun Q2 =>
    (supT n (2 * s) (2 * q) (2 * h ^ 2 : ℕ) p Ef && decide ((Ef * (2 * h / 2 ^ s) : ℚ) ≤ f * 2 ^ D)) && decide (ab q P ≤ 2 * 2 ^ S) &&
    ((ods P).all (· = 0) && (evs Q).all (· = 0)) &&
    dig (nV (2 ^ D) p P2 Q2) (N + 12 * p.length) (zV (2 ^ D) p P2 Q2) (fun u => supT n (2 * s) (2 * q) (2 * h ^ 2 : ℕ) u Ev) &&
    dig (nU (2 ^ D) (-(39916800 * 2 ^ (11 * D) * 2 ^ (S - Db))) p P2 Q2 b) (N + 12 * p.length)
      (zU (2 ^ D) (-(39916800 * 2 ^ (11 * D) * 2 ^ (S - Db))) p P2 Q2 b) (fun u => supT n (2 * s) (2 * q) (2 * h ^ 2 : ℕ) u Eu) &&
    decide ((Eu : ℚ) / (39916800 * 2 ^ (11 * D) * 2 ^ S) + 2 * f ^ 12 / 479001600 + ab q Q / 2 ^ S * f ^ 13 / 6227020800 ≤ E1) &&
    decide ((Ev * (2 * h / 2 ^ s) : ℚ) / (39916800 * 2 ^ (11 * D) * 2 ^ S) + 2 * f ^ 13 / 6227020800 +
      ab q Q / 2 ^ S * f ^ 12 / 479001600 + eQ ν N * (2 * h / 2 ^ s) ^ N ≤ E2)

/-- The errors of a product of sums. -/
private theorem comb {K M P Q sn cs s c es ec EP EQ : ℝ} (hM : 0 < M) (h1 : |sn - K * M * s| ≤ K * M * es)
    (h2 : |cs - K * c| ≤ K * ec) (hP : |P| ≤ EP) (hQ : |Q| ≤ EQ) :
    |P * sn + M * (Q * cs) - K * M * (P * s + Q * c)| ≤ K * M * (EP * es + EQ * ec) ∧
      |M * (P * cs) - Q * sn - K * M * (P * c - Q * s)| ≤ K * M * (EP * ec + EQ * es) := by
  have a1 : |P * (sn - K * M * s)| ≤ EP * (K * M * es) := by rw [abs_mul]; exact mul_le_mul hP h1 (abs_nonneg _) ((abs_nonneg _).trans hP)
  have a2 : |Q * (sn - K * M * s)| ≤ EQ * (K * M * es) := by rw [abs_mul]; exact mul_le_mul hQ h1 (abs_nonneg _) ((abs_nonneg _).trans hQ)
  have a3 : |M * (P * (cs - K * c))| ≤ M * (EP * (K * ec)) := by
    rw [abs_mul, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hP h2 (abs_nonneg _) ((abs_nonneg _).trans hP)) hM.le
  have a4 : |M * (Q * (cs - K * c))| ≤ M * (EQ * (K * ec)) := by
    rw [abs_mul, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hQ h2 (abs_nonneg _) ((abs_nonneg _).trans hQ)) hM.le
  constructor
  · rw [show P * sn + M * (Q * cs) - K * M * (P * s + Q * c) = P * (sn - K * M * s) + M * (Q * (cs - K * c)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add a1 a4).trans (le_of_eq (by ring)))
  · rw [show M * (P * cs) - Q * sn - K * M * (P * c - Q * s) = M * (P * (cs - K * c)) - Q * (sn - K * M * s) by ring]
    exact (abs_sub _ _).trans ((add_le_add a3 a2).trans (le_of_eq (by ring)))

/-- **The asymptotic form.** -/
theorem asyD_spec {n S N D Db ν : ℕ} {p b : List ℤ} {s h q Ef Ev Eu : ℕ} {f E1 E2 : ℚ}
    (hk : asyD n S N D Db ν p b s h q Ef Ev Eu f E1 E2 = true) (hν : ν ≤ 1) {x : ℝ} (hx0 : 0 < x) (hx : 1 / x ≤ 2 * h / 2 ^ s) :
    |jR ν x - √(2 / (Real.pi * x)) * (ev b ((1 / x) ^ 2) / 2 ^ Db * Real.cos (x + ph D p x - (2 * ν + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (E1 * |Real.cos (x + ph D p x - (2 * ν + 1) * Real.pi / 4)| + E2) ∧
      |yR ν x - √(2 / (Real.pi * x)) * (ev b ((1 / x) ^ 2) / 2 ^ Db * Real.sin (x + ph D p x - (2 * ν + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (E1 * |Real.sin (x + ph D p x - (2 * ν + 1) * Real.pi / 4)| + E2) := by
  simp only [asyD, force_eq, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, ⟨⟨⟨⟨⟨⟨k5, k5'⟩, k6⟩, k0, k0'⟩, k7⟩, k8⟩, k9⟩, k10⟩ := hk
  set y := 1 / x with hy
  have y0 : 0 < y := by positivity
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have yq : |y| ≤ 1 / 2 ^ q := by
    rw [abs_of_pos y0]; refine hx.trans ?_
    rw [div_le_div_iff₀ hs (by positivity), one_mul]; exact_mod_cast k4
  set F := od p
  set P := serL S ν (fun k => (pq k).1) N 0
  set Q := serL S ν (fun k => (pq k).2) N 0
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hD' : (0 : ℝ) < ((2 ^ D : ℤ) : ℝ) := by push_cast; exact hD
  have eφ : ph D p x = ev F y / ((2 ^ D : ℤ) : ℝ) := by rw [ev_od]; push_cast; rfl
  rw [eφ]
  set φ := ev F y / ((2 ^ D : ℤ) : ℝ) with hφ
  have hP : |ev P y / 2 ^ S| ≤ 2 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]; exact (ab_spec yq P).trans (by exact_mod_cast k6)
  have hQ : |ev Q y / 2 ^ S| ≤ ab q Q / 2 ^ S := by
    rw [abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right (ab_spec yq Q) hS.le
  have r0 : (((2 * h ^ 2 : ℕ) : ℤ) - ((2 * h ^ 2 : ℕ) : ℤ) : ℝ) / 2 ^ (2 * s) ≤ y ^ 2 := by rw [sub_self, zero_div]; positivity
  have r1 : y ^ 2 ≤ (((2 * h ^ 2 : ℕ) : ℤ) + ((2 * h ^ 2 : ℕ) : ℤ) : ℝ) / 2 ^ (2 * s) := by
    refine (pow_le_pow_left₀ y0.le hx 2).trans (le_of_eq ?_)
    rw [div_pow, ← pow_mul, mul_comm s 2]; push_cast; ring
  have r2 : |y ^ 2| ≤ 1 / 2 ^ (2 * q) := by
    rw [abs_pow]; refine (pow_le_pow_left₀ (abs_nonneg y) yq 2).trans (le_of_eq ?_)
    rw [div_pow, one_pow, ← pow_mul, mul_comm q 2]
  have fφ : |φ| ≤ f := by
    have h1 := supT_spec k5 r0 r1 r2
    have h2 := (Rat.cast_le (K := ℝ)).2 k5'
    push_cast at h2
    rw [hφ, ev_od, abs_div, abs_of_pos hD', div_le_iff₀ hD', abs_mul, abs_of_pos y0]; push_cast
    exact ((mul_le_mul hx h1 (abs_nonneg _) (by positivity)).trans (le_of_eq (mul_comm _ _))).trans h2
  obtain ⟨C1, g1, e1⟩ := dig_spec k7 (nV_ge _ _ _ _) (zV_eq _ _ _ _)
  obtain ⟨C2, g2, e2⟩ := dig_spec k8 (nU_ge _ _ _ _ _ _) (zU_eq _ _ _ _ _ _)
  have s1' := supT_spec g1 r0 r1 r2
  have s2' := supT_spec g2 r0 r1 r2
  rw [e1] at s1'
  rw [e2] at s2'
  clear g1 g2 e1 e2 k7 k8
  have eP : ev P y = ev (evs P) (y ^ 2) := by rw [ev_split y P, ev_zeros k0, mul_zero, add_zero]
  have eQ' : ev Q y = y * ev (ods Q) (y ^ 2) := by rw [ev_split y Q, ev_zeros k0', zero_add]
  have eF : ev F y = y * ev p (y ^ 2) := ev_od y p
  have eF2 : ev (mul F F) y = ev (0 :: mul p p) (y ^ 2) := by rw [ev_mul, eF, ev, ev_mul]; push_cast; ring
  have es : ev (snH (2 ^ D) F (mul F F)) y = y * ev (snH (2 ^ D) p (0 :: mul p p)) (y ^ 2) := by
    simp only [snH, ev_mul, ev_add, ev_smul, ev_one] at eF2 ⊢; rw [eF2, eF]; ring
  have ec : ev (csH (2 ^ D) (mul F F)) y = ev (csH (2 ^ D) (0 :: mul p p)) (y ^ 2) := by
    simp only [csH, ev_mul, ev_add, ev_smul, ev_one] at eF2 ⊢; rw [eF2]
  have s1 : |ev (add (mul P (snH (2 ^ D) F (mul F F))) (smul (2 ^ D) (mul Q (csH (2 ^ D) (mul F F))))) y| ≤ Ev * (2 * h / 2 ^ s) := by
    have e : ev (add (mul P (snH (2 ^ D) F (mul F F))) (smul (2 ^ D) (mul Q (csH (2 ^ D) (mul F F))))) y =
        ev (add (mul (evs P) (snH (2 ^ D) p (0 :: mul p p))) (smul (2 ^ D) (mul (ods Q) (csH (2 ^ D) (0 :: mul p p))))) (y ^ 2) * y := by
      rw [ev_add, ev_smul, ev_mul, ev_mul, eP, eQ', es, ec, ev_add, ev_smul, ev_mul, ev_mul]; ring
    rw [e, abs_mul, abs_of_pos y0]; exact mul_le_mul s1' hx y0.le (Nat.cast_nonneg _)
  have s2 : |ev (add (smul (2 ^ D) (mul P (csH (2 ^ D) (mul F F)))) (add (smul (-1) (mul Q (snH (2 ^ D) F (mul F F))))
      (smul (-(39916800 * 2 ^ (11 * D) * 2 ^ (S - Db))) (en b)))) y| ≤ Eu := by
    refine le_trans (le_of_eq (congrArg abs ?_)) s2'
    rw [ev_add, ev_add, ev_smul, ev_smul, ev_smul, ev_mul, ev_mul, ev_en, eP, eQ', es, ec, ev_add, ev_add, ev_smul, ev_smul, ev_smul,
      ev_mul, ev, ev_mul]; push_cast; ring
  have t1 := snH_ev hD' F y
  have t2 := csH_ev hD' F y
  rw [← hφ] at t1 t2
  set sn := ev (snH (2 ^ D) F (mul F F)) y
  set cs := ev (csH (2 ^ D) (mul F F)) y
  set M : ℝ := ((2 ^ D : ℤ) : ℝ) with hM
  have pw : ∀ k, |φ| ^ k ≤ f ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) fφ k
  have c0 := comb (K := 39916800 * M ^ 10) (M := M) (P := ev P y / 2 ^ S) (Q := ev Q y / 2 ^ S) (sn := sn) (cs := cs) (s := Real.sin φ)
    (c := Real.cos φ) (es := f ^ 13 / 6227020800) (ec := f ^ 12 / 479001600) hD'
    (by refine le_trans (le_of_eq (by ring_nf)) (t1.trans ?_)
        rw [show 39916800 * M ^ 10 * M = 39916800 * M ^ 11 by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pw 13) (by norm_num)) (by positivity))
    (t2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pw 12) (by norm_num)) (by positivity))) hP hQ
  obtain ⟨c1, c2⟩ := c0
  set K : ℝ := 39916800 * M ^ 10 * M with hK
  have hK0 : 0 < K := by positivity
  have eK : (39916800 : ℝ) * 2 ^ (11 * D) * 2 ^ S = K * 2 ^ S := by
    rw [hK, hM]; push_cast; rw [mul_comm 11 D, pow_mul]; ring
  have hKS : 0 < K * 2 ^ S := by positivity
  have k9' := (Rat.cast_le (K := ℝ)).2 k9
  have k10' := (Rat.cast_le (K := ℝ)).2 k10
  push_cast at k9' k10'
  rw [eK] at k9' k10'
  -- the two parts
  set u := ev P y / 2 ^ S * Real.cos φ - ev Q y / 2 ^ S * Real.sin φ with hu
  set v := -(ev P y / 2 ^ S * Real.sin φ + ev Q y / 2 ^ S * Real.cos φ) with hv
  have hv' : |v| ≤ Ev * (2 * h / 2 ^ s) / (K * 2 ^ S) + (2 * (f ^ 13 / 6227020800) + ab q Q / 2 ^ S * (f ^ 12 / 479001600)) := by
    have e : ev (add (mul P (snH (2 ^ D) F (mul F F))) (smul (2 ^ D) (mul Q (csH (2 ^ D) (mul F F))))) y =
        2 ^ S * (ev P y / 2 ^ S * sn + M * (ev Q y / 2 ^ S * cs)) := by
      have k : ∀ a b : ℝ, a * sn + M * (b * cs) = 2 ^ S * (a / 2 ^ S * sn + M * (b / 2 ^ S * cs)) := fun a b => by field_simp
      rw [ev_add, ev_smul, ev_mul, ev_mul]; exact k _ _
    rw [e, abs_mul, abs_of_pos hS] at s1
    refine le_of_mul_le_mul_left ?_ hK0
    rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, mul_add]
    have a := abs_sub_abs_le_abs_sub (K * (ev P y / 2 ^ S * Real.sin φ + ev Q y / 2 ^ S * Real.cos φ))
      (ev P y / 2 ^ S * sn + M * (ev Q y / 2 ^ S * cs))
    rw [abs_sub_comm] at a
    have a2 : |ev P y / 2 ^ S * sn + M * (ev Q y / 2 ^ S * cs)| ≤ K * (Ev * (2 * h / 2 ^ s) / (K * 2 ^ S)) := by
      rw [show K * (Ev * (2 * h / 2 ^ s) / (K * 2 ^ S)) = Ev * (2 * h / 2 ^ s) / 2 ^ S by field_simp, le_div_iff₀ hS]; linarith only [s1]
    rw [hv, mul_neg, abs_neg]; linarith only [a, a2, c1]
  have hu' : |u - ev b (y ^ 2) / 2 ^ Db| ≤ Eu / (K * 2 ^ S) + (2 * (f ^ 12 / 479001600) + ab q Q / 2 ^ S * (f ^ 13 / 6227020800)) := by
    have e : ev (add (smul (2 ^ D) (mul P (csH (2 ^ D) (mul F F)))) (add (smul (-1) (mul Q (snH (2 ^ D) F (mul F F))))
        (smul (-(39916800 * 2 ^ (11 * D) * 2 ^ (S - Db))) (en b)))) y =
        2 ^ S * (M * (ev P y / 2 ^ S * cs) - ev Q y / 2 ^ S * sn - K * (ev b (y ^ 2) / 2 ^ Db)) := by
      have e2 : (2 : ℝ) ^ S = 2 ^ (S - Db) * 2 ^ Db := by rw [← pow_add]; congr 1; omega
      have e3 : K = 39916800 * 2 ^ (11 * D) := by rw [hK, hM]; push_cast; rw [mul_comm 11 D, pow_mul]; ring
      rw [ev_add, ev_add, ev_smul, ev_smul, ev_smul, ev_mul, ev_mul, ev_en, e3]
      push_cast
      rw [show (2 : ℝ) ^ D = M by rw [hM]; push_cast; rfl]
      generalize ev P y = P'
      generalize ev Q y = Q'
      generalize ev b (y ^ 2) = b'
      have : (0 : ℝ) < 2 ^ Db := by positivity
      rw [mul_sub, mul_sub, show (2 : ℝ) ^ S * (M * (P' / 2 ^ S * cs)) = M * (P' * cs) by field_simp,
        show (2 : ℝ) ^ S * (Q' / 2 ^ S * sn) = Q' * sn by field_simp, e2]
      field_simp; ring
    rw [e, abs_mul, abs_of_pos hS] at s2
    refine le_of_mul_le_mul_left ?_ hK0
    rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, mul_add]
    have a := abs_sub_le (K * u) (M * (ev P y / 2 ^ S * cs) - ev Q y / 2 ^ S * sn) (K * (ev b (y ^ 2) / 2 ^ Db))
    rw [abs_sub_comm (K * u) (M * _ - _)] at a
    have a2 : |M * (ev P y / 2 ^ S * cs) - ev Q y / 2 ^ S * sn - K * (ev b (y ^ 2) / 2 ^ Db)| ≤ K * (Eu / (K * 2 ^ S)) := by
      rw [show K * (Eu / (K * 2 ^ S)) = Eu / 2 ^ S by field_simp, le_div_iff₀ hS]; linarith only [s2]
    rw [mul_sub]; linarith only [a, a2, c2]
  -- the rest of the series
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' k2
  have hr := hF_ser hν N hx0
  rw [ser_split k1] at hr
  have hm : ‖hF ν x - kap * ((u + v * I) * exp (φ * I))‖ ≤ kap * (eQ ν (N + 1) * y ^ (N + 1)) := by
    refine le_trans (le_of_eq (congrArg norm ?_)) hr
    congr 2
    have cc : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq φ
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp only [hu, hv, ofReal_sub, ofReal_neg, ofReal_add, ofReal_mul]
    linear_combination (((ev P y / 2 ^ S : ℝ) : ℂ) - ((ev Q y / 2 ^ S : ℝ) : ℂ) * I) * cc -
      (Real.sin φ : ℂ) * (((ev P y / 2 ^ S : ℝ) : ℂ) * Real.sin φ + ((ev Q y / 2 ^ S : ℝ) : ℂ) * Real.cos φ) * I_mul_I
  have hq0 : (0 : ℝ) ≤ eQ ν (N + 1) := by
    by_contra hc
    have := mul_neg_of_pos_of_neg kap_pos (mul_neg_of_neg_of_pos (not_le.1 hc) (pow_pos y0 (N + 1)))
    linarith only [this, (norm_nonneg _).trans hm]
  have hyN := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0.le hx (N + 1)) hq0
  obtain ⟨g1, g2⟩ := amp_phase hν hx0 hm hu' hv'
  have hA := Real.sqrt_nonneg (2 / (Real.pi * x))
  have fin : ∀ t : ℝ, √(2 / (Real.pi * x)) * ((Eu / (K * 2 ^ S) + (2 * (f ^ 12 / 479001600) + ab q Q / 2 ^ S * (f ^ 13 / 6227020800))) * |t| +
      (Ev * (2 * h / 2 ^ s) / (K * 2 ^ S) + (2 * (f ^ 13 / 6227020800) + ab q Q / 2 ^ S * (f ^ 12 / 479001600)) + eQ ν (N + 1) * y ^ (N + 1))) ≤
      √(2 / (Real.pi * x)) * (E1 * |t| + E2) := fun t => by
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) ?_) hA
    · linarith only [k9']
    · linarith only [k10', hyN]
  exact ⟨g1.trans (fin _), g2.trans (fin _)⟩

end Mathri.Special.BesselJ
