/-
The binary32 modified Bessel functions from `a = 31` on: a polynomial of degree 5 in `t = 1/a` over `√a` (`farV`,
`farIR`). `farOK` checks its 6 coefficients against the asymptotic series (`Mathri.Special.BesselI.Asy`) and `farI`,
`farK` give the value within `2^-28` relatively.
-/
module

public import Mathri.Special.BesselI.F32.Row
public import Mathri.Special.BesselI.F32.Rel
public import Mathri.Special.BesselI.Asy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselI.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Poly Mathri.Special.RiemannZeta Mathri.Special.F64.LogRow Mathri.Special.BesselK
  Mathri.Special.SqrtSer FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The polynomial at `t`. -/
def farP (fma : Bool) (W : List ℕ) (t : Binary64) : Binary64 := est .nearest fma (pw3 t) 3 (fls W)

/-- `farP` at the variable 0. -/
def farPIR (fma : Bool) (W : List ℕ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  estIR fma pw3IR 3 (W.map fun w => .f64 w)

/-- `farP` in the mode `m`. -/
def farPM (m : Mode) (fma : Bool) (W : List ℕ) (t : Binary64) : Binary64 := est m fma (pw3M m t) 3 (fls W)

theorem farPM_nearest (fma : Bool) (W : List ℕ) (t : Binary64) : farPM .nearest fma W t = farP fma W t := by
  unfold farPM farP; rw [pw3M_nearest]

theorem farPIR_evalM (m : Mode) (fma : Bool) (W : List ℕ) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) :
    (farPIR fma W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons t ρ) = farPM m fma W t := by
  simp only [farPIR, Exp.evalM, Env.get, estIR_evalM, List.map_map]
  unfold farPM fls
  congr 1
  funext j
  rcases j with _ | _ | j <;> rfl

theorem farPIR_eval (fma : Bool) (W : List ℕ) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) :
    (farPIR fma W).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons t ρ) = farP fma W t :=
  (farPIR_evalM _ _ _ _ _).trans (farPM_nearest _ _ _)

/-! ## The check -/

/-- The integers of `p` in units of `2^-80`. -/
def zs (p : List ℚ) : List ℤ := p.map fun q => (q * 2 ^ 80).num

theorem zs_ev : ∀ {p : List ℚ}, p.all (fun q => (q * 2 ^ 80).den = 1) = true → ∀ t : ℝ, ev (zs p) t = 2 ^ 80 * pv p t
  | [], _, t => by simp [zs, ev]
  | q :: p, h, t => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := zs_ev h.2 t
    have e : (((q * 2 ^ 80).num : ℤ) : ℝ) = q * 2 ^ 80 := by
      have := congrArg (Rat.cast (K := ℝ)) (Rat.den_eq_one_iff _ |>.1 h.1)
      push_cast at this; exact this
    simp only [zs, List.map_cons, ev, pv_cons] at ih ⊢
    rw [ih, e]; ring

/-- The check: `m` times the polynomial of `W` against `kz/2^60` times that of `g`, for `0 ≤ t ≤ 1/31`. -/
def farOK (W : List ℕ) (m kz : ℕ) (g : List ℚ) (E : ℕ) : Bool :=
  force (W.map (wz 120)) fun P =>
    decide (W.length = 6) && wordsOK 120 W P && g.all (fun q => (q * 2 ^ 80).den = 1) && decide (l1 P ≤ 2 ^ 123) &&
    decide (((2 ^ 118 + ab 4 (0 :: P.tail) : ℕ) : ℤ) ≤ P.headD 0) && decide (1 ≤ m) && decide (2 ^ 58 ≤ kz) &&
    supIv 69 (2 ^ 63 + 2 ^ 59) (2 ^ 63 + 2 ^ 59) (add (smul (m * 2 ^ 20) P) (smul (-kz) (zs g))) E && decide (E ≤ 2 ^ 107)

/-- The errors together. -/
private theorem far_total {p V κ k g m e v : ℝ} (h1 : |v - p| ≤ 1 / 2 ^ 43) (h2 : |m * p - k * g| ≤ e) (he : e ≤ 1 / 2 ^ 33)
    (h3 : |κ - k| ≤ 1 / 2 ^ 58) (h4 : |m * V - κ * g| ≤ 1 / 2 ^ 32) (m1 : 1 ≤ m) (m3 : m ≤ 3) (k0 : 1 / 4 ≤ k)
    (p0 : 1 / 4 ≤ p) (p1 : p ≤ 8) : |v - V| ≤ 1 / 2 ^ 28 * V ∧ 1 / 8 ≤ V ∧ V ≤ 9 := by
  have hg : |g| ≤ 100 := by
    have a1 : k * |g| ≤ 25 := by
      have a2 : k * |g| = |k * g| := by rw [abs_mul, abs_of_pos (by linarith only [k0] : 0 < k)]
      have a3 := abs_sub_abs_le_abs_sub (k * g) (m * p)
      rw [abs_sub_comm (k * g), abs_mul m, abs_of_pos (by linarith only [m1] : 0 < m), abs_of_pos (by linarith only [p0] : 0 < p)] at a3
      have a4 : m * p ≤ 3 * 8 := mul_le_mul m3 p1 (by linarith only [p0]) (by norm_num)
      have : (1 : ℝ) / 2 ^ 33 ≤ 1 := by norm_num
      rw [a2]; linarith only [a3, a4, h2, he, this]
    have a5 := mul_le_mul_of_nonneg_right k0 (abs_nonneg g)
    linarith only [a1, a5]
  have h5 : |(κ - k) * g| ≤ 1 / 2 ^ 58 * 100 := by
    rw [abs_mul]; exact mul_le_mul h3 hg (abs_nonneg _) (by positivity)
  have h6 : |m * (p - V)| ≤ 1 / 2 ^ 31 := by
    rw [show m * (p - V) = (m * p - k * g) - (κ - k) * g - (m * V - κ * g) by ring]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    norm_num at he h5 h4 ⊢
    linarith only [h2, he, h5, h4]
  have h7 : |p - V| ≤ 1 / 2 ^ 31 := by
    rw [abs_mul, abs_of_pos (by linarith only [m1] : 0 < m)] at h6
    exact (le_mul_of_one_le_left (abs_nonneg _) m1).trans h6
  obtain ⟨b1, b2⟩ := abs_le.1 h7
  have t := abs_sub_le v p V
  norm_num at h1 h7 b1 b2 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h1, h7, b1, b2, t, p0, p1]

/-- What it gives. -/
theorem farOK_specM (md : Mode) {W : List ℕ} {m kz E : ℕ} {g : List ℚ} (h : farOK W m kz g E = true) (fma : Bool) {κ : ℝ}
    (hκ : |κ - kz / 2 ^ 60| ≤ 1 / 2 ^ 58) (hm : m ≤ 3) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 31) {x : Binary64}
    (hx : Rl x t (1 / 2 ^ 38)) (hx2 : |val x - t| ≤ 1 / 2 ^ 52) {V : ℝ}
    (hV : |m * V - κ * pv g t| ≤ 1 / 2 ^ 32) : Rl (farPM md fma W x) V (1 / 2 ^ 28) ∧ 1 / 8 ≤ V ∧ V ≤ 9 := by
  simp only [farOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, hW⟩, hg⟩, hP⟩, h0⟩, m1⟩, k0⟩, hS⟩, hE⟩ := h
  obtain ⟨w1, w2, w3⟩ := wordsOK_spec hW
  set P := W.map (wz 120)
  have hK : (0 : ℝ) < 2 ^ 120 := by positivity
  have ht1 : |t| ≤ 1 := by rw [abs_of_pos t0]; linarith only [t1]
  have hx1 : |val x| ≤ 1 := by
    have := abs_le_of_sub hx2
    rw [abs_of_pos t0] at this
    have h' : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 := by norm_num
    linarith only [this, t1, h']
  have hA : absF (fls W) ≤ 8 := by
    refine le_of_mul_le_mul_left ?_ hK
    rw [w3]
    have : (l1 P : ℝ) ≤ 2 ^ 123 := by exact_mod_cast hP
    exact this.trans (by norm_num)
  obtain ⟨fe, e⟩ := est_spec md fma ht1 3 (by norm_num)
    (pw3M_ok md hx.1 hx1 ht1 (hx2.trans (le_add_of_nonneg_right (by positivity)))) (fls W) w1 (by simp [fls, hl])
    (hA.trans (by norm_num))
  have k1 : |val (farPM md fma W x) - pvF (fls W) t| ≤ 1 / 2 ^ 43 := by
    refine e.trans ?_
    have : (4 : ℝ) ^ 3 * (1 / 2 ^ 998) ≤ 1 / 2 ^ 46 := by norm_num
    push_cast; linarith only [hA, this]
  have hp := w2 t
  have k2 := supIv_spec hS (t := t) (by norm_num; exact t0.le) (by norm_num; norm_num at t1; linarith only [t1])
  rw [ev_add, ev_smul, ev_smul, zs_ev hg, ← hp] at k2
  have hE' : (E : ℝ) ≤ 2 ^ 107 := by exact_mod_cast hE
  have k3 : |m * pvF (fls W) t - kz / 2 ^ 60 * pv g t| ≤ 1 / 2 ^ 33 := by
    have hK2 : (0 : ℝ) < 2 ^ 140 := by positivity
    refine le_of_mul_le_mul_left ?_ hK2
    rw [← abs_of_pos hK2, ← abs_mul, abs_of_pos hK2]
    refine le_trans (le_of_eq ?_) (k2.trans (hE'.trans (by norm_num)))
    refine congrArg abs ?_
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    ring
  have k4 : 1 / 4 ≤ pvF (fls W) t ∧ pvF (fls W) t ≤ 8 := by
    constructor
    · refine le_of_mul_le_mul_left ?_ hK
      rw [hp, ev_head]
      have a1 := (abs_le.1 (ab_spec (q := 4) (x := t) (by rw [abs_of_pos t0]; exact t1.trans (by norm_num)) (0 :: P.tail))).1
      have a2 := (Int.cast_le (R := ℝ)).2 h0
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at a2
      have : (2 : ℝ) ^ 120 * (1 / 4) = 2 ^ 118 := by norm_num
      rw [this]; linarith only [a1, a2]
    · exact (le_abs_self _).trans ((abs_pvF_le ht1 _).trans hA)
  have k0' : (2 : ℝ) ^ 58 ≤ kz := by exact_mod_cast k0
  obtain ⟨r1, r2, r3⟩ := far_total k1 k3 le_rfl hκ hV (by exact_mod_cast m1) (by exact_mod_cast hm)
    (by rw [le_div_iff₀ (by positivity)]; refine le_trans (by norm_num) k0') k4.1 k4.2
  exact ⟨⟨fe, r1⟩, r2, r3⟩

/-! ## The constants -/

/-- `(2π)^(-1/2)` and `(π/2)^(1/2)` in units of `2^-60`. -/
def kI : ℕ := 459949134171706403
def kK : ℕ := 1444972820938818966

private theorem sqrt_near {x : ℝ} {k : ℕ} (h1 : ((k : ℝ) / 2 ^ 60 - 1 / 2 ^ 58) ^ 2 ≤ x)
    (h2 : x ≤ ((k : ℝ) / 2 ^ 60 + 1 / 2 ^ 58) ^ 2) : |√x - k / 2 ^ 60| ≤ 1 / 2 ^ 58 := by
  have a := Real.le_sqrt_of_sq_le h1
  have b := (Real.sqrt_le_iff.2 ⟨by positivity, h2⟩)
  rw [abs_le]; constructor <;> linarith only [a, b]

theorem kI_ok : |(√(2 * Real.pi))⁻¹ - kI / 2 ^ 60| ≤ 1 / 2 ^ 58 := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have p0 := Real.pi_pos
  rw [← Real.sqrt_inv]
  refine sqrt_near ?_ ?_
  · rw [← one_div, le_div_iff₀ (by positivity)]; unfold kI; norm_num; linarith only [p2]
  · rw [← one_div, div_le_iff₀ (by positivity)]; unfold kI; norm_num; linarith only [p1]

theorem kK_ok : |√(Real.pi / 2) - kK / 2 ^ 60| ≤ 1 / 2 ^ 58 := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  refine sqrt_near ?_ ?_ <;> unfold kK <;> norm_num <;> linarith only [p1, p2]

/-! ## The series from `31` on -/

/-- The bounds of the rests of the 16 terms. -/
def eI (i : ℕ) : ℚ := 24 * (cq i 16 * (1 / 31) ^ 16 / binQ 16) + 2 ^ i * (31 ^ 5 / 2.7 ^ 54)
def eK (i : ℕ) : ℚ := 2 * (cq i 16 * (1 / 31) ^ 16)

theorem restOK : (eI 0 ≤ 1 / 2 ^ 32 ∧ 2 * eI 1 + 1 / 31 * eI 2 ≤ 1 / 2 ^ 32 ∧
    4 * eI 2 + 4 * (1 / 31 * eI 3) + 1 / 31 * (1 / 31 * eI 4) ≤ 1 / 2 ^ 32) ∧ eK 0 ≤ 1 / 2 ^ 32 ∧
    eK 0 + 1 / 31 * eK 1 ≤ 1 / 2 ^ 32 ∧ eK 0 + 4 * (1 / 31 * eK 1) + 2 * (1 / 31 * (1 / 31 * eK 2)) ≤ 1 / 2 ^ 32 := by
  decide +kernel

theorem serI {a : ℝ} (ha : 31 ≤ a) {n : ℕ} (hn : n ≤ 2) :
    |mI n * (√a * (a ^ n * lapI n 0 a)) - (√(2 * Real.pi))⁻¹ * pv (gI 16 n) (1 / a)| ≤ 1 / 2 ^ 32 := by
  have ha0 : 0 < a := by linarith only [ha]
  have hT : 1 / a ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) ha
  have hκ : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_); linarith only [Real.pi_gt_three]
  have hκ0 : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
  have h : ∀ i ≤ 4, |√a * (a ^ i * lapI 0 i a) - (√(2 * Real.pi))⁻¹ * pv (aL 1 i 16) (1 / a)| ≤ (eI i : ℝ) := by
    intro i hi
    refine (asyI ha0 i (by norm_num)).trans ?_
    rw [eI]; push_cast
    have hc : (0 : ℝ) ≤ cq i 16 := by
      rw [cq_cast]; have := bin_pos 16; have := dfac_pos (16 + i); positivity
    have hb : (0 : ℝ) < bin 16 := bin_pos 16
    refine add_le_add ?_ ?_
    · rw [binQ_cast]
      have a1 : (√(2 * Real.pi))⁻¹ * (cq i 16 * (1 / a) ^ 16) ≤ 1 * (cq i 16 * (1 / 31) ^ 16) :=
        mul_le_mul hκ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 16) hc) (by positivity) (by norm_num)
      rw [one_mul] at a1
      have a2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a1 hb.le) (by norm_num : (0 : ℝ) ≤ 24)
      refine le_trans (le_of_eq ?_) a2
      norm_num
    · have a1 : a ^ i * √a ≤ a ^ 5 := by
        have b1 : √a ≤ a := Real.sqrt_le_iff.2 ⟨ha0.le, by nlinarith only [ha]⟩
        have b2 : a ^ i * √a ≤ a ^ (i + 1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left b1 (by positivity)
        exact b2.trans (pow_le_pow_right₀ (by linarith only [ha]) (by omega))
      have a2 := (mul_le_mul_of_nonneg_right a1 (Real.exp_pos (-(7 / 4 * a))).le).trans (exp_tail (A := 31) (by norm_num) ha)
      have a3 : Real.exp (-(7 / 4 * 31)) ≤ 1 / 2.7 ^ 54 := by
        refine (Real.exp_le_exp.2 (by norm_num : -(7 / 4 * 31) ≤ -((54 : ℕ) : ℝ))).trans ?_
        have e1 := pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this] :
          (2.7 : ℝ) ≤ Real.exp 1) 54
        rw [← Real.exp_nat_mul, mul_one] at e1
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) e1
      have a4 := a2.trans (mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 31 ^ 5))
      have a5 := mul_le_mul_of_nonneg_left a4 (by positivity : (0 : ℝ) ≤ 2 ^ i)
      refine le_trans (le_of_eq (by ring)) (a5.trans (le_of_eq (by norm_num)))
  refine (combI ha0 hT h hn).trans ?_
  obtain ⟨⟨r0, r1, r2⟩, -⟩ := restOK
  have r0' := (Rat.cast_le (K := ℝ)).2 r0
  have r1' := (Rat.cast_le (K := ℝ)).2 r1
  have r2' := (Rat.cast_le (K := ℝ)).2 r2
  push_cast at r0' r1' r2'
  split_ifs <;> assumption

theorem serK {a : ℝ} (ha : 31 ≤ a) {n : ℕ} (hn : n ≤ 2) :
    |((1 : ℕ) : ℝ) * (√a * lapK n 0 a) - √(Real.pi / 2) * pv (gK' 16 n) (1 / a)| ≤ 1 / 2 ^ 32 := by
  have ha0 : 0 < a := by linarith only [ha]
  have hT : 1 / a ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) ha
  have hκ : √(Real.pi / 2) ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩; linarith only [Real.pi_le_four]
  have h : ∀ i ≤ 2, |√a * (a ^ i * lapK 0 i a) - √(Real.pi / 2) * pv (aL (-1) i 16) (1 / a)| ≤ (eK i : ℝ) := by
    intro i _
    refine (asyK ha0 i (by norm_num)).trans ?_
    rw [eK]; push_cast
    have hc : (0 : ℝ) ≤ cq i 16 := by
      rw [cq_cast]; have := bin_pos 16; have := dfac_pos (16 + i); positivity
    exact mul_le_mul hκ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 16) hc) (by positivity) (by norm_num)
  rw [Nat.cast_one, one_mul]
  refine (combK ha0 hT h hn).trans ?_
  obtain ⟨-, r0, r1, r2⟩ := restOK
  have r0' := (Rat.cast_le (K := ℝ)).2 r0
  have r1' := (Rat.cast_le (K := ℝ)).2 r1
  have r2' := (Rat.cast_le (K := ℝ)).2 r2
  push_cast at r0' r1' r2'
  split_ifs <;> assumption

/-! ## The quotients -/

/-- The word `1`. -/
def wOne : ℕ := 0x3ff0000000000000

theorem one_spec : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact_mod_cast this

/-- `1/a` for `a ≥ 31`. -/
theorem inv_okM (m : Mode) {a : Binary64} (fa : Fin64 a) (h : 31 ≤ val a) (h1 : val a ≤ 2 ^ 128) :
    Rl (div64M m (d64 wOne) a) (1 / val a) (1 / 2 ^ 38) ∧
      |val (div64M m (d64 wOne) a) - 1 / val a| ≤ 1 / 2 ^ 52 := by
  obtain ⟨fo, vo⟩ := one_spec
  have a0 : 0 < val a := by linarith only [h]
  have hi : 1 / val a ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) h
  have lo : 1 / 2 ^ 128 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  obtain ⟨f, e⟩ := divM_err m fo fa a0.ne' (by rw [vo, abs_of_pos (by positivity)]; exact hi.trans (by norm_num))
  have hu : u = 1 / 2 ^ 53 := u_val
  have he : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  rw [vo, hu, abs_of_pos (by positivity : 0 < 1 / val a)] at e
  change Fin64 (div64M m (d64 wOne) a) at f
  change |val (div64M m (d64 wOne) a) - 1 / val a| ≤ _ at e
  generalize 1 / val a = i at *
  refine ⟨⟨f, ?_⟩, ?_⟩
  · norm_num at e lo he ⊢; linarith only [e, lo, he]
  · norm_num at e hi he ⊢; linarith only [e, hi, he]

/-- `v/√a` for `a ≥ 31`. -/
theorem far_divM (m : Mode) {a y : Binary64} (fa : Fin64 a) (h : 31 ≤ val a) (h1 : val a ≤ 2 ^ 128) {V : ℝ}
    (hy : Rl y V (1 / 2 ^ 28)) (v0 : 1 / 8 ≤ V) (v1 : V ≤ 9) :
    Rl (div64M m y (sqrt64M m a)) (V / √(val a)) (1 / 2 ^ 28 + 1 / 2 ^ 37) ∧ 1 / 2 ^ 131 ≤ V / √(val a) ∧
      V / √(val a) ≤ 9 := by
  have s1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 (by linarith only [h])
  have s2 : √(val a) ≤ 2 ^ 128 := by
    refine (Real.sqrt_le_iff.2 ⟨by linarith only [h], ?_⟩).trans h1
    nlinarith only [h]
  have lo : 1 / 2 ^ 131 ≤ V / √(val a) := by
    rw [le_div_iff₀ (by linarith only [s1])]; norm_num at s2 ⊢; linarith only [s2, v0]
  have hi : V / √(val a) ≤ 9 := (div_le_self (by linarith only [v0]) s1).trans v1
  refine ⟨?_, lo, hi⟩
  refine (hy.divM m (Rl.sqrtM m fa (by linarith only [h])) (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by linarith only [v0]) (by linarith only [s1]) (le_trans (by norm_num) lo) (hi.trans (by norm_num))).mono
    (by linarith only [lo, (by positivity : (0 : ℝ) < 1 / 2 ^ 131)]) (by norm_num)

/-! ## In round-to-nearest -/

/-- What `farOK` gives in round-to-nearest. -/
theorem farOK_spec {W : List ℕ} {m kz E : ℕ} {g : List ℚ} (h : farOK W m kz g E = true) (fma : Bool) {κ : ℝ}
    (hκ : |κ - kz / 2 ^ 60| ≤ 1 / 2 ^ 58) (hm : m ≤ 3) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 31) {x : Binary64}
    (hx : Rl x t (1 / 2 ^ 38)) (hx2 : |val x - t| ≤ 1 / 2 ^ 52) {V : ℝ}
    (hV : |m * V - κ * pv g t| ≤ 1 / 2 ^ 32) : Rl (farP fma W x) V (1 / 2 ^ 28) ∧ 1 / 8 ≤ V ∧ V ≤ 9 := by
  rw [← farPM_nearest]
  exact farOK_specM .nearest h fma hκ hm t0 t1 hx hx2 hV

theorem inv_ok {a : Binary64} (fa : Fin64 a) (h : 31 ≤ val a) (h1 : val a ≤ 2 ^ 128) :
    Rl (d64 wOne / a) (1 / val a) (1 / 2 ^ 38) ∧ |val (d64 wOne / a) - 1 / val a| ≤ 1 / 2 ^ 52 :=
  inv_okM .nearest fa h h1

theorem far_div {a y : Binary64} (fa : Fin64 a) (h : 31 ≤ val a) (h1 : val a ≤ 2 ^ 128) {V : ℝ}
    (hy : Rl y V (1 / 2 ^ 28)) (v0 : 1 / 8 ≤ V) (v1 : V ≤ 9) :
    Rl (y / ExecFloat.Binary.sqrt a) (V / √(val a)) (1 / 2 ^ 28 + 1 / 2 ^ 37) ∧ 1 / 2 ^ 131 ≤ V / √(val a) ∧
      V / √(val a) ≤ 9 :=
  far_divM .nearest fa h h1 hy v0 v1

end Mathri.Special.BesselI.F32
