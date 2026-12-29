/-
`ζ` far below 0 without Euler–Maclaurin, whose formula there has hundreds of terms that cancel. With
`ζ(s) = χ(s)·ζ(1-s)`,

    χ(s-2) = -(1-s)(2-s)/(4π²)·χ(s)          (`chi_step`)

gives a model of `χ(-2n + x)/x` (`GOk`) for one `n` after the other, by two linear factors and a constant each
(`stepT`), from one model that `baseOK` checks against the formula; `ζ(1-s)` is 1 and a few small terms (`zW`).
`relI` then compares a cell of a program with the product, relatively.
-/
module

public import Mathri.Special.RiemannZeta.Kron
public import Mathri.Special.RiemannZeta.Reflect
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.Poly Finset

/-! ## The factor `χ` -/

/-- `ζ(s)/ζ(1-s)`, for `s < 0`. -/
noncomputable def chi (s : ℝ) : ℝ :=
  2 * (2 * Real.pi) ^ (-(1 - s)) * Real.Gamma (1 - s) * Real.sin (Real.pi * s / 2)

theorem chi_step {s : ℝ} (hs : s < 1) :
    chi (s - 2) = -(1 / (4 * Real.pi ^ 2)) * ((2 - s) * ((1 - s) * chi s)) := by
  have h1 : Real.Gamma (1 - (s - 2)) = (2 - s) * ((1 - s) * Real.Gamma (1 - s)) := by
    rw [show 1 - (s - 2) = (1 - s + 1) + 1 by ring, Real.Gamma_add_one (by linarith only [hs]),
      Real.Gamma_add_one (by linarith only [hs])]
    ring
  have h2 : (2 * Real.pi) ^ (-(1 - (s - 2))) = (2 * Real.pi) ^ (-(1 - s)) * (1 / (4 * Real.pi ^ 2)) := by
    rw [show -(1 - (s - 2)) = -(1 - s) + -((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add (by positivity),
      Real.rpow_neg (by positivity) ((2 : ℕ) : ℝ), Real.rpow_natCast]
    congr 1; rw [one_div]; congr 1; ring
  have h3 : Real.sin (Real.pi * (s - 2) / 2) = -Real.sin (Real.pi * s / 2) := by
    rw [show Real.pi * (s - 2) / 2 = Real.pi * s / 2 - Real.pi by ring, Real.sin_sub_pi]
  unfold chi
  rw [h1, h2, h3]; ring

/-- `T` is a model of `χ(-2n + x)/x`. -/
def GOk (K n : ℕ) (T : IMod) : Prop :=
  ∃ f : ℝ → ℝ, IOk K f T ∧ ∀ x : ℝ, |x| ≤ 1 → x * f x = chi (-(2 * n) + x)

/-- From `n` to `n + 1`, `A` the integer of `1/(4π²)`. -/
def stepT (K D : ℕ) (A : ℤ) (n : ℕ) (T : IMod) : IMod :=
  iforce (ilin (2 * n + 1 : ℕ) (-1) T) fun Q => iforce (ilin (2 * n + 2 : ℕ) (-1) Q) fun Q =>
    iforce (imul K ⟨[-A], 1⟩ Q) fun Q => itake D Q

theorem stepT_ok {K D n : ℕ} {A : ℤ} {T : IMod} (hA : |2 ^ K * (1 / (4 * Real.pi ^ 2)) - A| ≤ 1) (hn : 0 < n)
    (h : GOk K n T) : GOk K (n + 1) (stepT K D A n T) := by
  obtain ⟨f, h1, h2⟩ := h
  have hc : IOk K (fun _ => -(1 / (4 * Real.pi ^ 2))) ⟨[-A], 1⟩ := fun x _ => by
    simp only [ev, mul_zero, add_zero, Nat.cast_one]; push_cast
    rw [← abs_neg]; refine le_of_eq_of_le ?_ hA
    congr 1; ring
  simp only [stepT, iforce_eq]
  refine ⟨_, itake_ok D (imul_ok hc (ilin_ok (2 * n + 2 : ℕ) (-1) (ilin_ok (2 * n + 1 : ℕ) (-1) h1))), fun x hx => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e := chi_step (s := -(2 * n) + x) (by linarith only [hn1, (abs_le.1 hx).2])
  rw [← h2 x hx] at e
  rw [show -(2 * ((n + 1 : ℕ) : ℝ)) + x = -(2 * n) + x - 2 by push_cast; ring, e]
  push_cast; ring

/-- `r` steps. -/
def iterT (K D : ℕ) (A : ℤ) : ℕ → ℕ → IMod → IMod
  | 0, _, T => T
  | r + 1, n, T => iforce (stepT K D A n T) fun T => iterT K D A r (n + 1) T

theorem iterT_ok {K D : ℕ} {A : ℤ} (hA : |2 ^ K * (1 / (4 * Real.pi ^ 2)) - A| ≤ 1) :
    ∀ (r n : ℕ) (T : IMod), 0 < n → GOk K n T → GOk K (n + r) (iterT K D A r n T)
  | 0, _, _, _, h => h
  | r + 1, n, T, hn, h => by
    simp only [iterT, iforce_eq]
    rw [show n + (r + 1) = n + 1 + r by ring]
    exact iterT_ok hA r (n + 1) _ (by omega) (stepT_ok hA hn h)

/-- Whether what `A` is a model of has the model `B` too. -/
def leI (A B : IMod) : Bool := Nat.ble (l1 (add A.p (smul (-1) B.p)) + A.e) B.e

theorem leI_ok {K : ℕ} {f : ℝ → ℝ} {A B : IMod} (h : leI A B = true) (hA : IOk K f A) : IOk K f B := fun x hx => by
  have h1 : ((l1 (add A.p (smul (-1) B.p)) : ℕ) : ℝ) + A.e ≤ B.e := by exact_mod_cast Nat.le_of_ble_eq_true h
  have h2 := ev_le_l1 (add A.p (smul (-1) B.p)) hx
  rw [ev_add, ev_smul] at h2; push_cast at h2
  have h3 := abs_add_le (2 ^ K * f x - ev A.p x) (ev A.p x + -1 * ev B.p x)
  rw [show 2 ^ K * f x - ev A.p x + (ev A.p x + -1 * ev B.p x) = 2 ^ K * f x - ev B.p x by ring] at h3
  linarith only [h1, h2, h3, hA x hx]

theorem GOk.mono {K n : ℕ} {A B : IMod} (h : leI A B = true) : GOk K n A → GOk K n B :=
  fun ⟨f, h1, h2⟩ => ⟨f, leI_ok h h1, h2⟩

/-! ## `ζ(1 - s) - 1` -/

/-- `p(-x)`. -/
def flipP : List ℤ → List ℤ
  | [] => []
  | a :: p => a :: smul (-1) (flipP p)

theorem ev_flip : ∀ (p : List ℤ) (x : ℝ), ev (flipP p) x = ev p (-x)
  | [], x => by simp [flipP, ev]
  | a :: p, x => by simp only [flipP, ev, ev_smul, ev_flip p x]; push_cast; ring

private theorem dok_flip {K : ℕ} {f : ℝ → ℝ} {T : IMod} (h : DOk K f T) :
    IOk K (fun x => f (-x)) ⟨flipP T.p, 2 * T.e⟩ := fun x hx => by
  dsimp only; rw [ev_flip]; exact h.iok (-x) (by rwa [abs_neg])

/-- `ζ(u)` is above its first `J` terms by at most `(J+1)^(2-u)`. -/
theorem zetaR_tail {u : ℝ} (hu : 2 ≤ u) {J : ℕ} (hJ : 1 ≤ J) :
    0 ≤ zetaR u - ∑ i ∈ range J, ((i + 1 : ℕ) : ℝ) ^ (-u) ∧
      zetaR u - ∑ i ∈ range J, ((i + 1 : ℕ) : ℝ) ^ (-u) ≤ ((J + 1 : ℕ) : ℝ) ^ (2 - u) := by
  have h := FloatLib.Numerics.hasSum_zeta (by linarith only [hu] : 1 < u) one_pos
  have h2 := FloatLib.Numerics.hasSum_zeta (by norm_num : (1 : ℝ) < 2) one_pos
  rw [show FloatLib.Numerics.zeta u 1 = zetaR u from
    FloatLib.Numerics.zeta_one_eq_riemannZeta (by linarith only [hu])] at h
  rw [show FloatLib.Numerics.zeta 2 1 = zetaR 2 from FloatLib.Numerics.zeta_one_eq_riemannZeta (by norm_num)] at h2
  have z2 : zetaR 2 ≤ 2 := by
    have := zetaR_sub_one_le (s := 2) le_rfl
    norm_num at this; linarith only [this]
  have t := (hasSum_nat_add_iff' J).2 h
  have t2 := ((hasSum_nat_add_iff' J).2 h2).mul_left (((J + 1 : ℕ) : ℝ) ^ (2 - u))
  have p0 : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) ^ (2 - u) := by positivity
  push_cast at t t2 p0 ⊢
  refine ⟨t.nonneg fun n => by positivity, ?_⟩
  have le := hasSum_le (fun n => ?_) t t2
  · refine le.trans (mul_le_of_le_one_right p0.le ?_)
    have : (1 : ℝ) ≤ ∑ i ∈ range J, ((i : ℝ) + 1) ^ (-2 : ℝ) := by
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i : ℕ => ((i : ℝ) + 1) ^ (-2 : ℝ))
        (fun i _ => by positivity) (mem_range.2 hJ))
      norm_num
    linarith only [this, z2]
  · have hn : (J : ℝ) + 1 ≤ (n : ℝ) + J + 1 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have j0 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    generalize (n : ℝ) + J + 1 = m at hn ⊢
    have m0 : 0 < m := lt_of_lt_of_le j0 hn
    rw [show -u = (2 - u) + -2 by ring, Real.rpow_add m0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos j0 hn (by linarith only [hu])) (by positivity)

/-- The model of `ζ(2n + 1 - x)` by `J` terms of its series. -/
def zW (E : EmData) (K m J n : ℕ) : IMod :=
  let e := 2 ^ K * (J + 1) ^ 2 / (J + 1) ^ (2 * n) + 1
  if J = 1 then ⟨[2 ^ K], e⟩ else iforce (sumT E K m (2 * n + 1 : ℕ) J) fun S => ⟨flipP S.p, 2 * S.e + e⟩

theorem zW_ok {E : EmData} {M : ℕ} (hE : E.Ok M) {K m J n : ℕ} (hJ : 1 ≤ J) (hM : J ≤ M) (hK : K ≤ E.bits)
    (hm : 5 ≤ m + 1) (hn : 2 ≤ n) : IOk K (fun x => zetaR (2 * n + 1 - x)) (zW E K m J n) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pK : (0 : ℝ) < 2 ^ K := by positivity
  intro x hx
  have hu : (2 : ℝ) * n ≤ 2 * n + 1 - x := by linarith only [(abs_le.1 hx).2]
  obtain ⟨t1, t2⟩ := zetaR_tail (u := 2 * n + 1 - x) (by linarith only [hu, hnR]) hJ
  have t3 : ((J + 1 : ℕ) : ℝ) ^ (2 - (2 * n + 1 - x)) ≤ ((J + 1 : ℕ) : ℝ) ^ 2 / ((J + 1 : ℕ) : ℝ) ^ (2 * n) := by
    have j0 : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by positivity
    refine (Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith only [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
      (show 2 - (2 * n + 1 - x) ≤ (2 : ℕ) - ((2 * n : ℕ) : ℝ) by push_cast; linarith only [hu])).trans (le_of_eq ?_)
    rw [Real.rpow_sub j0, Real.rpow_natCast, Real.rpow_natCast]
  have t4 : 2 ^ K * ((J + 1 : ℕ) : ℝ) ^ (2 - (2 * n + 1 - x)) ≤
      ((2 ^ K * (J + 1) ^ 2 / (J + 1) ^ (2 * n) + 1 : ℕ) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left t3 pK.le).trans (le_trans (le_of_eq ?_)
      (nat_div_le (2 ^ K * (J + 1) ^ 2) ((J + 1) ^ (2 * n)) (by positivity)))
    push_cast; ring
  have t5 := mul_le_mul_of_nonneg_left t2 pK.le
  have t6 := mul_nonneg pK.le t1
  unfold zW
  dsimp only
  generalize (2 ^ K * (J + 1) ^ 2 / (J + 1) ^ (2 * n) + 1 : ℕ) = R at *
  split_ifs with h1
  · have e : ∑ i ∈ range J, ((i + 1 : ℕ) : ℝ) ^ (-(2 * (n : ℝ) + 1 - x)) = 1 := by rw [h1, sum_range_one]; simp
    rw [e] at t5 t6
    simp only [ev, mul_zero, add_zero]
    push_cast
    rw [show 2 ^ K * zetaR (2 * n + 1 - x) - 2 ^ K = 2 ^ K * (zetaR (2 * n + 1 - x) - 1) by ring, abs_of_nonneg t6]
    exact t5.trans t4
  · have a := dok_flip (sumT_ok hE hK hm (2 * n + 1 : ℕ) J hM) x hx
    simp only [iforce_eq]
    dsimp only at a
    rw [show -(((2 * n + 1 : ℕ) : ℤ) + -x : ℝ) = -(2 * n + 1 - x) by push_cast; ring] at a
    generalize ∑ i ∈ range J, ((i + 1 : ℕ) : ℝ) ^ (-(2 * (n : ℝ) + 1 - x)) = p at *
    push_cast at a ⊢
    have a' := abs_le.1 a
    rw [abs_le]
    constructor <;> linarith only [a'.1, a'.2, t4, t5, t6]

/-! ## The first model -/

theorem zetaR_chi {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : |x| ≤ 1) :
    zetaR (-(2 * n) + x) = chi (-(2 * n) + x) * zetaR (2 * n + 1 - x) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [zetaR_reflect (by linarith only [hn1, (abs_le.1 hx).2]), show 1 - (-(2 * (n : ℝ)) + x) = 2 * n + 1 - x by ring]
  unfold chi
  rw [show 1 - (-(2 * (n : ℝ)) + x) = 2 * n + 1 - x by ring]

/-- `T` against the Euler–Maclaurin formula about `-2n`, `B` a bound of the difference of the polynomials. -/
def baseOK (E : EmData) (M : ℕ) (Z : Sz) (m J n : ℕ) (T : IMod) (r B : ℕ) : Bool :=
  szOK E M Z (-(2 * (n : ℤ))) r && decide (2 ≤ n ∧ n < Z.k ∧ (1 ≤ J ∧ J ≤ M) ∧ 5 ≤ m + 1) &&
  iforce (emF E Z.K Z.N Z.k Z.m Z.D (-(2 * (n : ℤ)))) fun F =>
  iforce (zW E Z.K m J n) fun W => iforce (imulK Z.K ⟨T.p, 0⟩ W) fun U =>
    supLe (add (mulLin (-(2 * (n : ℤ)) - 1) 1 U.p) (smul (-1) F.p.tail)) B &&
    decide (B + (2 * n + 2) * U.e + F.e + r ≤ 2 * n * T.e)

theorem baseOK_ok {E : EmData} {M : ℕ} (hE : E.Ok M) {Z : Sz} {m J n : ℕ} {T : IMod} {r B : ℕ}
    (h : baseOK E M Z m J n T r B = true) : GOk Z.K n T := by
  simp only [baseOK, iforce_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, hn, hk, ⟨hJ, hM⟩, hm⟩, h2, h3⟩ := h
  have hK : Z.K ≤ E.bits := by simp only [szOK, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1.1.1.1.1.1
  have hN : 0 < Z.N := by simp only [szOK, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1.1.1.1.1.2
  obtain ⟨⟨g, g1, -, g3⟩, hR⟩ := szOK_spec hE h1
  have hW := zW_ok hE hJ hM hK hm hn
  have pK : (0 : ℝ) < 2 ^ Z.K := by positivity
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : ((-(2 * (n : ℤ)) : ℤ) : ℝ) = -(2 * n) := by push_cast; ring
  have hz : emMain Z.N Z.k ((-(2 * (n : ℤ)) : ℤ) : ℝ) 0 = 0 := by
    have := emMain_zero (N := Z.N) (k := Z.k) (m := n - 1) hN (by omega)
    rwa [show -(2 * (((n - 1 : ℕ) : ℤ) + 1)) = -(2 * (n : ℤ)) by omega] at this
  have hT : IOk Z.K (fun x => ev T.p x / 2 ^ Z.K) ⟨T.p, 0⟩ := fun x _ => by
    dsimp only; rw [mul_div_cancel₀ _ pK.ne', sub_self, abs_zero]; exact le_of_eq Nat.cast_zero.symm
  have hU := imulK_ok hT hW
  generalize imulK Z.K ⟨T.p, 0⟩ (zW E Z.K m J n) = U at *
  generalize emF E Z.K Z.N Z.k Z.m Z.D (-(2 * (n : ℤ))) = F at *
  have h3 : (B : ℝ) + (2 * n + 2) * U.e + F.e + r ≤ 2 * n * T.e := by exact_mod_cast h3
  classical
  refine ⟨fun x => if x = 0 then ev T.p 0 / 2 ^ Z.K else chi (-(2 * n) + x) / x, fun x hx => ?_, fun x hx => ?_⟩
  swap
  · dsimp only
    split_ifs with h0
    · have := zetaR_chi (n := n) (x := 0) (by omega) (by simp)
      have z1 := one_le_zetaR (s := 2 * n + 1 - 0) (by linarith only [hnR])
      have z0 := zetaR_trivial (n - 1)
      rw [show -(2 * (((n - 1 : ℕ) : ℝ) + 1)) = -(2 * n) + 0 by rw [Nat.cast_sub (by omega)]; push_cast; ring, this] at z0
      rw [h0, zero_mul]
      exact ((mul_eq_zero.1 z0).resolve_right (by linarith only [z1])).symm
    · rw [mul_div_cancel₀ _ h0]
  dsimp only
  split_ifs with h0
  · rw [h0, mul_div_cancel₀ _ pK.ne', sub_self, abs_zero]; exact Nat.cast_nonneg _
  have hx' := abs_le.1 hx
  have r1 := (hR x hx (by rw [hc]; intro h; linarith only [h, hnR, hx'.2]) |x| le_rfl
    (Or.inr ⟨by omega, 2 * n, mem_range.2 (by omega), by push_cast; ring⟩)).1
  rw [g1 x hx, hz, zero_add, hc, zetaR_chi (by omega) hx] at r1
  have z1 := one_le_zetaR (s := 2 * n + 1 - x) (by linarith only [hnR, hx'.2])
  have g4 := g3 x hx
  have s2 := supLe_spec h2 hx
  have u := hU x hx
  dsimp only at g4 u
  rw [ev_add, ev_mulLin, ev_smul] at s2
  push_cast at s2
  generalize zetaR (2 * n + 1 - x) = z at *
  obtain ⟨f, hf⟩ : ∃ f, f = chi (-(2 * n) + x) / x := ⟨_, rfl⟩
  have hf' : chi (-(2 * n) + x) = x * f := by rw [hf, mul_div_cancel₀ _ h0]
  rw [hf'] at r1
  rw [← hf]
  clear hf hf' hR hW hT hU g1 g3 h1 h2
  generalize ev T.p x = t at *
  generalize ev U.p x = u' at *
  generalize ev F.p.tail x = w at *
  generalize g x = gx at *
  -- divide by `x`
  have r2 : |2 ^ Z.K * ((-(2 * n) - 1 + x) * (f * z)) - 2 ^ Z.K * gx| ≤ r := by
    refine le_of_mul_le_mul_left ?_ (abs_pos.2 h0)
    rw [← abs_mul]; refine le_of_eq_of_le ?_ r1
    congr 1; ring
  have u1 : |2 ^ Z.K * (t / 2 ^ Z.K * z) - u'| = |t * z - u'| := by congr 1; field_simp
  rw [u1] at u
  have hs : |(-(2 * n) - 1 + x : ℝ)| = 2 * n + 1 - x := by
    rw [abs_of_neg (by linarith only [hnR, hx'.2])]; ring
  have v : |(-(2 * n) - 1 + x) * (t * z - u')| ≤ (2 * n + 2) * U.e := by
    rw [abs_mul, hs]
    exact mul_le_mul (by linarith only [hx'.1]) u (abs_nonneg _) (by linarith only [hnR])
  have key : |(-(2 * n) - 1 + x) * (z * (2 ^ Z.K * f - t))| ≤ 2 * n * T.e := by
    rw [show (-(2 * n) - 1 + x) * (z * (2 ^ Z.K * f - t)) =
      (2 ^ Z.K * ((-(2 * n) - 1 + x) * (f * z)) - 2 ^ Z.K * gx) + (2 ^ Z.K * gx - w) -
        (((-(2 * n) - 1) + 1 * x) * u' + -1 * w) - (-(2 * n) - 1 + x) * (t * z - u') by ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    linarith only [r2, g4, s2, v, h3]
  rw [abs_mul, abs_mul, hs, abs_of_pos (by linarith only [z1] : 0 < z)] at key
  have a0 := abs_nonneg (2 ^ Z.K * f - t)
  have k1 : |2 ^ Z.K * f - t| ≤ z * |2 ^ Z.K * f - t| := le_mul_of_one_le_left a0 z1
  have k2 : 2 * n * (z * |2 ^ Z.K * f - t|) ≤ (2 * n + 1 - x) * (z * |2 ^ Z.K * f - t|) :=
    mul_le_mul_of_nonneg_right (by linarith only [hx'.2]) (a0.trans k1)
  refine le_of_mul_le_mul_left ?_ (by linarith only [hnR] : (0 : ℝ) < 2 * n)
  have k3 := mul_le_mul_of_nonneg_left k1 (by linarith only [hnR] : (0 : ℝ) ≤ 2 * n)
  linarith only [k2, k3, key]

/-! ## A cell -/

/-- Whether `P` is within `εn/2^εd` relatively of `B`, with a polynomial `V` near `2^Q/B`. -/
def relI (P B : IMod) (V : List ℤ) (Q d1 d2 B1 B2 εn εd : ℕ) : Bool :=
  supT d1 (mulK V (add P.p (smul (-1) B.p))) B1 && supT d2 (add (mulK V B.p) [-2 ^ Q]) B2 &&
  decide (B2 + l1 V * B.e < 2 ^ Q) &&
  decide ((B1 + l1 V * (P.e + B.e)) * 2 ^ εd ≤ εn * (2 ^ Q - (B2 + l1 V * B.e)))

theorem relI_ok {K : ℕ} {y w : ℝ → ℝ} {P B : IMod} {V : List ℤ} {Q d1 d2 B1 B2 εn εd : ℕ}
    (h : relI P B V Q d1 d2 B1 B2 εn εd = true) (hP : IOk K y P) (hB : IOk K w B) {x : ℝ} (hx : |x| ≤ 1) :
    |y x - w x| ≤ εn / 2 ^ εd * |w x| := by
  simp only [relI, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have s1 := supT_spec h1 hx
  have s2 := supT_spec h2 hx
  have p := hP x hx
  have b := hB x hx
  have hV := ev_le_l1 V hx
  rw [ev_mulK, ev_add, ev_smul] at s1
  rw [ev_add, ev_mulK] at s2
  simp only [ev, mul_zero, add_zero] at s2
  push_cast at s1 s2
  have pK : (0 : ℝ) < 2 ^ K := by positivity
  have h4' : ((B1 : ℝ) + l1 V * (P.e + B.e)) * 2 ^ εd ≤ εn * (2 ^ Q - (B2 + l1 V * B.e)) := by
    have := h4
    zify [h3.le] at this
    exact_mod_cast this
  have h3' : (B2 : ℝ) + l1 V * B.e < 2 ^ Q := by exact_mod_cast h3
  generalize y x = y at *
  generalize w x = w at *
  generalize ev V x = v at *
  generalize ev P.p x = p' at *
  generalize ev B.p x = b' at *
  generalize ((l1 V : ℕ) : ℝ) = l at *
  have l0 : 0 ≤ l := (abs_nonneg _).trans hV
  have m1 : |v * (2 ^ K * y - p')| ≤ l * P.e := by
    rw [abs_mul]; exact mul_le_mul hV p (abs_nonneg _) l0
  have m2 : |v * (2 ^ K * w - b')| ≤ l * B.e := by
    rw [abs_mul]; exact mul_le_mul hV b (abs_nonneg _) l0
  have n1 : |v| * (2 ^ K * |y - w|) ≤ B1 + l * (P.e + B.e) := by
    rw [← abs_of_pos pK, ← abs_mul, ← abs_mul, show v * (2 ^ K * (y - w)) =
      v * (2 ^ K * y - p') - v * (2 ^ K * w - b') + v * (p' + -1 * b') by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith only [m1, m2, s1]
  have n2 : 2 ^ Q - (B2 + l * B.e) ≤ |v| * (2 ^ K * |w|) := by
    rw [← abs_of_pos pK, ← abs_mul, ← abs_mul]
    have e : (2 : ℝ) ^ Q = v * (2 ^ K * w) - v * (2 ^ K * w - b') - (v * b' + -2 ^ Q) := by ring
    have := le_abs_self (v * (2 ^ K * w))
    linarith only [e, this, (abs_le.1 m2).1, (abs_le.1 s2).1]
  have v0 : 0 < |v| := by
    rcases (abs_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at n2
      exact absurd h3' (not_lt.2 (by linarith only [n2]))
    · exact h0
  have pe : (0 : ℝ) < 2 ^ εd := by positivity
  have k : (|v| * 2 ^ K) * (2 ^ εd * |y - w|) ≤ (|v| * 2 ^ K) * (εn * |w|) := by
    have k1 := mul_le_mul_of_nonneg_right n1 pe.le
    have k2 := mul_le_mul_of_nonneg_left n2 (Nat.cast_nonneg εn : (0 : ℝ) ≤ εn)
    linarith only [k1, k2, h4']
  have k3 := le_of_mul_le_mul_left k (mul_pos v0 pK)
  rw [div_mul_eq_mul_div, le_div_iff₀ pe]
  linarith only [k3]

end Mathri.Special.RiemannZeta
