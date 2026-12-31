/-
`Ψ` at `η = 0`: `I·Ψ = -(λ-1) + (1-I)·log λ + I·log λ' - I·lnG(1/I)`, `λ` and `λ'` polynomials in `I`. Each logarithm is close to a polynomial (`LogP`):
the derivative of the difference is rational, and one value is computed. `lnG(a)` is taken at `a + N ≥ 8`, by Stirling's series (`lnG_shift`). So
`I·Ψ` is close to a rational function of `I`, which the kernel bounds (`Base.ok`).
-/
module

public import Mathri.Special.GammaIncInv.UReal
public import Mathri.Real.Log2
public import Mathri.Special.GammaInc.GStar
import Mathri.Real.StirlingK
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb Mathri.Real Set

/-! ## Logarithms -/

/-- `|log q - T| ≤ e`, `q` divided by `2^m` first. -/
def numLog (q : ℚ) (m : ℕ) (T e : ℚ) : Bool :=
  let A := FloatLib.Numerics.Enclosure.logSeries (q / 2 ^ m) 60
  let B := FloatLib.Numerics.Enclosure.logSeries 2 60
  decide (0 < q) && decide (A.hi + m * B.hi ≤ T + e) && decide (T - e ≤ A.lo + m * B.lo)

theorem numLog_ok {q : ℚ} {m : ℕ} {T e : ℚ} (h : numLog q m T e = true) : |Real.log q - T| ≤ e := by
  simp only [numLog, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have a := log_mem_logSeries (q / 2 ^ m) (by positivity) 60
  have b := log_mem_logSeries 2 (by norm_num) 60
  generalize FloatLib.Numerics.Enclosure.logSeries (q / 2 ^ m) 60 = A at a h1 h2
  generalize FloatLib.Numerics.Enclosure.logSeries 2 60 = B at b h1 h2
  have q0 : (0 : ℝ) < q := by exact_mod_cast h0
  have h1' : (A.hi + m * B.hi : ℝ) ≤ T + e := by exact_mod_cast h1
  have h2' : (T - e : ℝ) ≤ A.lo + m * B.lo := by exact_mod_cast h2
  push_cast at a b
  rw [Real.log_div q0.ne' (by positivity), Real.log_pow] at a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have b1 := mul_le_mul_of_nonneg_left b.1 m0
  have b2 := mul_le_mul_of_nonneg_left b.2 m0
  rw [abs_le]
  constructor <;> linarith only [a.1, a.2, b1, b2, h1', h2']

/-- `log(A(w)/D) ≈ T(w)/2^t`: slope of the difference at most `2^-s`, and at most `e` at `w0`. -/
structure LogP where
  T : Row
  t : ℕ
  s : ℕ
  w0 : Int
  m : ℕ
  e : ℚ

/-- `p(w + c)`. -/
def rsh (c : Int) : Row → Row
  | [] => []
  | a :: p => radd [a] (rprod [c, 1] (rsh c p))

theorem rv_rsh (c : Int) (w : ℝ) : ∀ p : Row, rv (rsh c p) w = rv p (w + c)
  | [] => rfl
  | a :: p => by simp only [rsh, rv_radd, rv_rprod, rv, rv_rsh c w p]; push_cast; ring

theorem rv_nonneg {w : ℝ} (hw : 0 ≤ w) : ∀ p : Row, p.all (fun a => decide (0 ≤ a)) = true → 0 ≤ rv p w
  | [], _ => le_rfl
  | a :: p, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0 : ℝ) ≤ a := by exact_mod_cast h.1
    exact add_nonneg h1 (mul_nonneg hw (rv_nonneg hw p h.2))

/-- A lower bound of a row on `[-2, 2]`: from the basis, or its value at `-2` if the powers of `w + 2` have no negative coefficient. -/
def rlo (A : Row) : Int :=
  let q := rsh (-2) A
  if q.all (fun a => decide (0 ≤ a)) then q.headI else (Ex.poly [A]).lo

theorem ev_row (r : Row) (v w : ℝ) : (Ex.poly [r]).ev v w = rv r w := by simp [Ex.ev, ev]

theorem rlo_le (A : Row) {w : ℝ} (hw : |w| ≤ 2) : (rlo A : ℝ) ≤ rv A w := by
  unfold rlo; dsimp only
  split_ifs with h
  · have e := rv_rsh (-2) (w + 2) A
    rw [show w + 2 + ((-2 : Int) : ℝ) = w by push_cast; ring] at e
    rw [← e]
    generalize rsh (-2) A = q at h
    cases q with
    | nil => simp [rv]
    | cons a p =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      have p0 : 0 ≤ w + 2 := by linarith only [(abs_le.1 hw).1]
      have := mul_nonneg p0 (rv_nonneg p0 p h.2)
      simp only [List.headI, rv]; linarith only [this]
  · have := Ex.lo_le (w := 0) (by norm_num) hw (Ex.poly [A]); rwa [ev_row] at this

open Ex in
def LogP.ok (L : LogP) (A : Row) (D : ℕ) : Bool :=
  let l := rlo A
  decide (0 < D) && decide (0 < l) && decide (|L.w0| ≤ 2) &&
  decide (2 ^ L.s * ((add (mul (cst (2 ^ L.t)) (poly [rder A])) (mul (cst (-1)) (mul (poly [rder L.T]) (poly [A])))).hi : Int) ≤ 2 ^ L.t * l) &&
  (decide (rat L.w0 A = D ∧ rat L.w0 L.T = 0 ∧ L.e = 0) || numLog (rat L.w0 A / D) L.m (rat L.w0 L.T / 2 ^ L.t) L.e)

theorem LogP.near {L : LogP} {A : Row} {D : ℕ} (h : L.ok A D = true) {w : ℝ} (hw : |w| ≤ 2) :
    0 < rv A w ∧ |Real.log (rv A w / D) - rv L.T w / 2 ^ L.t| ≤ L.e + 1 / 2 ^ L.s * |w - L.w0| := by
  simp only [ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hD, h0⟩, h1⟩, h2⟩, h3⟩ := h
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have l0 : (0 : ℝ) < rlo A := by exact_mod_cast h0
  have w1 : |(L.w0 : ℝ)| ≤ 2 := by exact_mod_cast h1
  have pos : ∀ {w : ℝ}, |w| ≤ 2 → (rlo A : ℝ) ≤ rv A w := fun {w} hw => rlo_le A hw
  refine ⟨l0.trans_le (pos hw), ?_⟩
  have d : ∀ x ∈ Icc (-2 : ℝ) 2, HasDerivWithinAt (fun w => Real.log (rv A w / D) - rv L.T w / 2 ^ L.t)
      (rv (rder A) x / rv A x - rv (rder L.T) x / 2 ^ L.t) (Icc (-2) 2) x := fun x hx => by
    have p := l0.trans_le (pos (abs_le.2 hx))
    have h1 := ((hasDerivAt_rv A x).div_const (D : ℝ)).log (div_pos p D0).ne'
    have h2 := (hasDerivAt_rv L.T x).div_const ((2 : ℝ) ^ L.t)
    exact ((h1.sub h2).congr_deriv (by field_simp)).hasDerivWithinAt
  have b : ∀ x ∈ Icc (-2 : ℝ) 2, ‖rv (rder A) x / rv A x - rv (rder L.T) x / 2 ^ L.t‖ ≤ 1 / 2 ^ L.s := fun x hx => by
    have p := l0.trans_le (pos (abs_le.2 hx))
    have k := Ex.abs_le (w := 0) (by norm_num) (abs_le.2 hx) (Ex.add (Ex.mul (Ex.cst (2 ^ L.t)) (Ex.poly [rder A])) (Ex.mul (Ex.cst (-1)) (Ex.mul (Ex.poly [rder L.T]) (Ex.poly [A]))))
    generalize Ex.hi _ = M at h2 k
    simp only [Ex.ev, ev, mul_zero, add_zero] at k
    push_cast at k
    have h2' : (2 ^ L.s * M : ℝ) ≤ 2 ^ L.t * rlo A := by exact_mod_cast h2
    have t0 : (0 : ℝ) < 2 ^ L.t := by positivity
    have s0 : (0 : ℝ) < 2 ^ L.s := by positivity
    rw [Real.norm_eq_abs, show rv (rder A) x / rv A x - rv (rder L.T) x / 2 ^ L.t =
      (2 ^ L.t * rv (rder A) x + -1 * (rv (rder L.T) x * rv A x)) / (2 ^ L.t * rv A x) by field_simp; ring, abs_div, abs_of_pos (mul_pos t0 p),
      div_le_div_iff₀ (mul_pos t0 p) s0]
    have k1 := mul_le_mul_of_nonneg_right k s0.le
    have k2 := mul_le_mul_of_nonneg_left (pos (abs_le.2 hx)) t0.le
    linarith only [k1, k2, h2']
  have g := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le d b (abs_le.1 w1) (abs_le.1 hw)
  have e0 : |Real.log (rv A L.w0 / D) - rv L.T L.w0 / 2 ^ L.t| ≤ L.e := by
    rcases h3 with ⟨c1, c2, c3⟩ | h3
    · rw [rv_rat, rv_rat, c1, c2, c3]; push_cast; rw [div_self D0.ne']; simp
    · have := numLog_ok h3
      push_cast at this
      rw [rv_rat, rv_rat]; exact this
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at g
  have := abs_add_le ((Real.log (rv A w / D) - rv L.T w / 2 ^ L.t) - (Real.log (rv A L.w0 / D) - rv L.T L.w0 / 2 ^ L.t))
    (Real.log (rv A L.w0 / D) - rv L.T L.w0 / 2 ^ L.t)
  rw [sub_add_cancel] at this
  linarith only [this, g, e0]

/-! ## Stirling's remainder -/

theorem lnG_step {b : ℝ} (hb : 0 < b) : lnG b = (b + 1 / 2) * Real.log (1 + 1 / b) - 1 + lnG (b + 1) := by
  have b1 : 0 < b + 1 := by linarith only [hb]
  have p := Real.pi_pos
  unfold lnG stirMain
  rw [Real.Gamma_add_one hb.ne', Real.log_mul hb.ne' (Real.Gamma_pos_of_pos hb).ne', show 1 + 1 / b = (b + 1) / b by field_simp,
    Real.log_div b1.ne' hb.ne']
  ring

/-- `Π_{k<N} (1 + k·I)`. -/
noncomputable def prodI (I : ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 => prodI I N * (1 + N * I)

theorem prodI_pos {I : ℝ} (hI : 0 ≤ I) : ∀ N, 0 < prodI I N
  | 0 => one_pos
  | N + 1 => mul_pos (prodI_pos hI N) (by positivity)

theorem lnG_shift {a : ℝ} (ha : 0 < a) : ∀ N : ℕ,
    lnG a = (a + N - 1 / 2) * Real.log (1 + N * (1 / a)) - N - Real.log (prodI (1 / a) N) + lnG (a + N)
  | 0 => by simp [prodI]
  | N + 1 => by
    have b0 : 0 < a + N := by positivity
    have I0 : 0 < 1 / a := by positivity
    have c0 : 0 < 1 + N * (1 / a) := by positivity
    have c1 : 0 < 1 + ((N + 1 : ℕ) : ℝ) * (1 / a) := by positivity
    have e : Real.log (1 + 1 / (a + N)) = Real.log (1 + ((N + 1 : ℕ) : ℝ) * (1 / a)) - Real.log (1 + N * (1 / a)) := by
      rw [← Real.log_div c1.ne' c0.ne']; congr 1; push_cast; field_simp; ring
    have s := lnG_step b0
    rw [e] at s
    rw [lnG_shift ha N, prodI, Real.log_mul (prodI_pos I0.le N).ne' c0.ne', s]
    push_cast
    rw [add_assoc a (N : ℝ) 1]
    ring

theorem lnG_eight {b : ℝ} (hb : 8 ≤ b) : |lnG b + pv stL (1 / b)| ≤ 13 / 10 ^ 12 := by
  have b0 : 0 < b := by linarith only [hb]
  have h := abs_stirEK_le (K := 5) (by norm_num) b0
  have e : stirEK 5 b = lnG b + pv stL (1 / b) := by unfold stirEK lnG; rw [corr5]; ring
  rw [e] at h
  refine h.trans ?_
  have hD : stirDK 5 ≤ 152 / 10 ^ 4 := by
    unfold stirDK
    rw [div_le_iff₀ (by have := Real.pi_pos; positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 10
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num [Nat.factorial]
  have h8 := pow_le_pow_left₀ (by norm_num) hb 9
  rw [div_le_iff₀ (by positivity)]
  norm_num at h8 ⊢
  linarith only [hD, h8]

end Mathri.Special.GammaIncInv
