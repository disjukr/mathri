/-
`Π(ν, r)/sin r` at a reduced amplitude in binary64 (`redV`), and its error against `Π` and against
`G = sin r/(|1 - ν sin²r|·Δ)`, which is at most `|φ·∂Π/∂φ|` (`redV_le`, `redV_gt`, `redV_near`).
-/
module

public import Mathri.Special.Ellint3.F32.Par
public import Mathri.Special.Ellint3.F32.Value
import Mathri.Special.Ellint1.F32.Shell
import Mathri.Special.Ellint3.F32.TauAt
import Mathri.Special.Ellint3.F32.TauLg
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats _root_.Real

set_option exponentiation.threshold 2000

/-- `1 - N sin²r`. -/
def pP (c s2 v m : Binary64) : Binary64 := c * c + pO v m * s2

def redV (b : Bool) (c q s2 m m1 v : Binary64) : Binary64 :=
  let r := corP b c q s2 m m1 (pN v m) (pP c s2 v m) (pK v m s2)
  let X := pN v m * (s2 * r.2)
  if m < v * v then tauB c (ExecFloat.Binary.sqrt q) s2 (v - one) (pO v m) (pP c s2 v m) - X else r.1 + X

variable {ν m φ : ℝ} {v mf m1 c q s2 : Binary64}

/-- What `redV` is given. -/
structure RIn (ν m φ : ℝ) (c q s2 mf m1 v : Binary64) : Prop where
  pi : PI ν m v mf
  an : In0 m φ
  ci : CorIn m (sin φ ^ 2) c q s2 mf m1
  hs : Ap 2050 128 s2 (sin φ ^ 2)
  hc : Ap 1024 64 c (cos φ)
  low : 1 / 2 ^ 74 ≤ dl m φ * cos φ
  one : ν = 1 → 1 / 2 ^ 26 ≤ cos φ

theorem RIn.p (h : RIn ν m φ c q s2 mf m1 v) : Ap 8192 140 (pP c s2 v mf) (1 - nR ν m * sin φ ^ 2) := by
  obtain ⟨-, o, -⟩ := h.pi.par
  have cc := h.hc.mul h.hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have os := o.mul h.hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r := (cc.mono (by norm_num : _ ≤ (2060 : ℝ)) (by norm_num : 64 + 64 ≤ 154)).add (os.mono (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have e : cos φ * cos φ + (1 - nR ν m) * sin φ ^ 2 = 1 - nR ν m * sin φ ^ 2 := by linear_combination h.an.hC
  rw [e] at r
  have N1 := h.pi.N.1
  have o1 := o.lo.resolve_left (by linarith only [N1])
  have s1 := sin_sq_le_one φ
  have s0 := sq_nonneg (sin φ)
  refine (r.range ?_ ?_).mono (by norm_num) le_rfl
  · have : 1 - nR ν m ≤ 1 - nR ν m * sin φ ^ 2 ∨ 1 ≤ 1 - nR ν m * sin φ ^ 2 := by
      rcases le_total 0 (nR ν m) with t | t
      · left; linarith only [mul_le_mul_of_nonneg_left s1 t]
      · right; linarith only [mul_nonneg (neg_nonneg.2 t) s0]
    rcases this with t | t
    · exact (le_trans (by norm_num) o1).trans t
    · exact le_trans (by norm_num) t
  · rw [← e]
    have := mul_le_mul o.hi s1 s0 (by positivity)
    have c1 := h.an.hC
    norm_num at this ⊢; linarith only [this, c1, s0]

theorem RIn.core (h : RIn ν m φ c q s2 mf m1 v) : CorP m (sin φ ^ 2) (nR ν m) c q s2 mf m1 (pN v mf) (pP c s2 v mf) (pK v mf s2) := by
  obtain ⟨n, -, -⟩ := h.pi.par
  obtain ⟨N1, N2⟩ := h.pi.N
  have Na : |nR ν m| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by have := h.pi.m1; nlinarith only [N2, this])
  exact ⟨h.ci, N1, N2, n.fin, n.err.trans ((mul_le_mul_of_nonneg_left Na (by positivity)).trans (by norm_num)), h.p, h.pi.Ks h.hs (sin_sq_le_one φ)⟩

theorem RIn.tin (h : RIn ν m φ c q s2 mf m1 v) (hf : m < ν ^ 2) :
    TIn ν m (sin φ ^ 2) (cos φ) (dl m φ) c (ExecFloat.Binary.sqrt q) s2 (v - F32.one) (pO v mf) (pP c s2 v mf) := by
  obtain ⟨n0, a, b, -⟩ := h.pi.far hf
  have e : nR ν m = m / ν := ite_eq_left hf
  have o := h.pi.par.2.1
  have p := h.p
  rw [e] at o p
  have D := (h.ci.hq.mono le_rfl (by norm_num : 64 ≤ 2 * 32)).sqrt (by norm_num) (by norm_num)
  refine ⟨h.an.C0, h.an.hC, h.an.D0, h.an.hD, h.pi.m0, h.pi.m1, pow_pos h.an.S0 2, h.pi.νh, h.hc, D.mono (by norm_num) (by norm_num),
    h.hs.mono le_rfl (by norm_num), h.pi.n1.1, o.mono le_rfl (by norm_num), p, h.low, b, le_trans (by norm_num) a, ?_, h.one⟩
  refine or_iff_not_imp_left.2 fun t => ?_
  have : 1 / 2 ^ 25 ≤ |ν - 1| := by
    rcases lt_or_gt_of_ne t with t | t
    · rw [abs_sub_comm]; exact (h.pi.νa t).trans (le_abs_self _)
    · have := h.pi.νb t; refine le_trans ?_ (le_abs_self _); norm_num at this ⊢; linarith only [this]
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) a : 0 < 1 - m / ν)]
  exact le_trans (by norm_num) (mul_le_mul this a (by positivity) (abs_nonneg _))

/-- The last operation: a part `t` near `T` and the product `N·s2·B`. -/
private theorem last {t x : Binary64} {T Bv B N σ τ : ℝ} (ft : Fin64 t) (ht : |val t - T| ≤ τ) (t1 : |val t| ≤ 2 ^ 430)
    (hx : Rp 542069 900 x (N * (σ * Bv))) (hB : |Bv - B| ≤ 9 / 10 ^ 10) (σ0 : 0 ≤ σ) (N1 : |N| * σ ≤ 1) (B1 : |B| ≤ 2 ^ 301) :
    (Fin64 (t - x) ∧ |val (t - x)| ≤ 2 ^ 1001 ∧ |val (t - x) - (T - N * σ * B)| ≤ τ + (9 / 10 ^ 10 + 1 / 10 ^ 15) * (|N| * σ) + 1205 / 10 ^ 13 * |N * σ * B| + (|T| + τ) / 2 ^ 53 + 1 / 2 ^ 200) ∧
    (Fin64 (t + x) ∧ |val (t + x)| ≤ 2 ^ 1001 ∧ |val (t + x) - (T + N * σ * B)| ≤ τ + (9 / 10 ^ 10 + 1 / 10 ^ 15) * (|N| * σ) + 1205 / 10 ^ 13 * |N * σ * B| + (|T| + τ) / 2 ^ 53 + 1 / 2 ^ 200) := by
  have Y0 : 0 ≤ |N| * σ := mul_nonneg (abs_nonneg _) σ0
  have d : |N * (σ * Bv) - N * σ * B| ≤ 9 / 10 ^ 10 * (|N| * σ) := by
    rw [show N * (σ * Bv) - N * σ * B = N * σ * (Bv - B) by ring, abs_mul, abs_mul N, abs_of_nonneg σ0]
    have := mul_le_mul_of_nonneg_left hB Y0; linarith only [this]
  have xb : |N * σ * B| ≤ 2 ^ 301 := by
    rw [abs_mul, abs_mul N, abs_of_nonneg σ0]; exact (mul_le_mul N1 B1 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have a1 := abs_sub_abs_le_abs_sub (N * (σ * Bv)) (N * σ * B)
  have e1 : |val x - N * σ * B| ≤ 9 / 10 ^ 10 * (|N| * σ) + 12037 / 10 ^ 14 * (|N * σ * B| + 9 / 10 ^ 10 * (|N| * σ)) := by
    refine (abs_sub_le _ (N * (σ * Bv)) _).trans ?_
    have h1 := hx.err
    have h2 : (542069 : ℝ) / 2 ^ 52 ≤ 12037 / 10 ^ 14 := by norm_num
    have := mul_le_mul h2 (show |N * (σ * Bv)| ≤ |N * σ * B| + 9 / 10 ^ 10 * (|N| * σ) by linarith only [a1, d]) (abs_nonneg _) (by norm_num)
    linarith only [h1, this, d]
  have fx := hx.fin
  clear hx hB d a1
  generalize N * σ * B = X at *
  generalize |N| * σ = Y at *
  have e2 := abs_sub_abs_le_abs_sub (val x) X
  have e3 := abs_sub_abs_le_abs_sub (val t) T
  have big1 : |val t| + |val x| ≤ 2 ^ 1000 := by
    have t2 : (2 : ℝ) ^ 430 + 3 * 2 ^ 301 + 3 ≤ 2 ^ 1000 := by norm_num
    linarith only [e1, e2, xb, t1, N1, t2, show (0 : ℝ) ≤ 2 ^ 301 by positivity]
  have big : |val t| + |val x| ≤ 2 ^ (1023 : ℤ) := by
    refine big1.trans ?_
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have rb : ∀ z : ℝ, |z| ≤ |val t| + |val x| → |Formats.BinaryInterchange.Model.roundAt fmt z| ≤ 2 ^ 1001 := fun z hz => by
    refine (rn_abs z).trans ?_
    rw [pow_succ (2 : ℝ) 1000]
    have := hz.trans big1
    have t2 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    generalize (2 : ℝ) ^ 1000 = H at *
    norm_num
    linarith only [this, t2]
  constructor
  · have f := sub_fin ft fx ((abs_sub _ _).trans big)
    refine ⟨f, by rw [sub_val f]; exact rb _ (abs_sub _ _), ?_⟩
    have r := rn_err (val t - val x)
    rw [← sub_val f] at r
    have a := abs_sub (val t) (val x)
    have k : |val t - val x - (T - X)| ≤ |val t - T| + |val x - X| := by
      rw [show val t - val x - (T - X) = (val t - T) - (val x - X) by ring]; exact abs_sub _ _
    have := abs_sub_le (val (t - x)) (val t - val x) (T - X)
    have := abs_nonneg (X)
    norm_num at r ⊢
    linarith only [r, a, k, ‹|val (t - x) - (T - X)| ≤ _›, e1, e2, e3, ht, Y0, this]
  · have f := add_fin ft fx ((abs_add_le _ _).trans big)
    refine ⟨f, by rw [add_val f]; exact rb _ (abs_add_le _ _), ?_⟩
    have r := rn_err (val t + val x)
    rw [← add_val f] at r
    have a := abs_add_le (val t) (val x)
    have k : |val t + val x - (T + X)| ≤ |val t - T| + |val x - X| := by
      rw [show val t + val x - (T + X) = (val t - T) + (val x - X) by ring]; exact abs_add_le _ _
    have := abs_sub_le (val (t + x)) (val t + val x) (T + X)
    have := abs_nonneg (X)
    norm_num at r ⊢
    linarith only [r, a, k, ‹|val (t + x) - (T + X)| ≤ _›, e1, e2, e3, ht, Y0, this]

/-- `T̂` for every `ν`. -/
theorem tau_fin {σ C Δ : ℝ} {D n1 oN p : Binary64} (h : TIn ν m σ C Δ c D s2 n1 oN p) :
    Fin64 (tauB c D s2 n1 oN p) ∧ |val (tauB c D s2 n1 oN p)| ≤ 2 ^ 430 := by
  have k : ∀ {K A : ℝ}, K ≤ 2 ^ 30 → Ap K 420 (tauB c D s2 n1 oN p) A → Fin64 (tauB c D s2 n1 oN p) ∧ |val (tauB c D s2 n1 oN p)| ≤ 2 ^ 430 := fun hK a => by
    refine ⟨a.fin, (a.abs_le hK).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left a.hi zero_le_two).trans ?_
    rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two (by norm_num)
  rcases lt_trichotomy ν 1 with t | t | t
  · exact k (by norm_num) (tauB_at h t)
  · subst t; exact k (by norm_num) (tauB_one h)
  · obtain ⟨R, γ, -, -, -, -, -, a⟩ := tauB_R h t
    exact k (by norm_num) a

/-- What the core gives here. -/
private theorem core' (h : RIn ν m φ c q s2 mf m1 v) (b : Bool) : ∃ F B Bv, Bv ≤ 2 ^ 300 ∧ |B| ≤ 2 ^ 301 ∧
    |val (corP b c q s2 mf m1 (pN v mf) (pP c s2 v mf) (pK v mf s2)).1 - F| ≤ 4 / 10 ^ 10 * F ∧ F ≤ 21 ∧
    Fin64 (corP b c q s2 mf m1 (pN v mf) (pP c s2 v mf) (pK v mf s2)).1 ∧ incF m φ = sin φ * F ∧ incX (nR ν m) m φ = nR ν m * sin φ ^ 2 * sin φ * B ∧ |Bv - B| ≤ 9 / 10 ^ 10 ∧
    Rp 542069 900 (pN v mf * (s2 * (corP b c q s2 mf m1 (pN v mf) (pP c s2 v mf) (pK v mf s2)).2)) (nR ν m * (sin φ ^ 2 * Bv)) := by
  obtain ⟨F, B, V, o⟩ := corP_spec b h.core (pow_pos h.an.S0 2)
  have e1 := o.eF
  have e2 := o.eX
  rw [arcsin_sq_abs (abs_le.2 ⟨by linarith only [h.an.p0, pi_pos], h.an.p1⟩), abs_of_nonneg h.an.p0, Real.sqrt_sq h.an.S0.le] at e1 e2
  have p := h.hs.mul o.hV (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have x := h.pi.par.1.mul p.rp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨F, B, V, o.hV.hi, ?_, o.hF, o.F2, o.fF, e1, e2, o.hB, x.mono (by norm_num) (by norm_num)⟩
  have := abs_sub_abs_le_abs_sub B V
  rw [abs_sub_comm, abs_of_nonneg o.hV.nn] at this
  have t : (2 : ℝ) ^ 300 + 1 ≤ 2 ^ 301 := by norm_num
  linarith only [this, o.hB, o.hV.hi, t]

private theorem Nσ (h : RIn ν m φ c q s2 mf m1 v) : |nR ν m| ≤ 1 ∧ |nR ν m| * sin φ ^ 2 ≤ 1 := by
  obtain ⟨N1, N2⟩ := h.pi.N
  have Na : |nR ν m| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by have := h.pi.m1; nlinarith only [N2, this])
  exact ⟨Na, (mul_le_mul Na (sin_sq_le_one φ) (sq_nonneg _) zero_le_one).trans (one_mul 1).le⟩

/-- The error with a part `T` that is within `τ`. -/
private theorem far_err (h : RIn ν m φ c q s2 mf m1 v) (b : Bool) (hf : m < ν ^ 2) {T τ : ℝ}
    (ht : |val (tauB c (ExecFloat.Binary.sqrt q) s2 (v - F32.one) (pO v mf) (pP c s2 v mf)) - T| ≤ τ) :
    (Fin64 (redV b c q s2 mf m1 v) ∧ |val (redV b c q s2 mf m1 v)| ≤ 2 ^ 1001) ∧ sin φ * |val (redV b c q s2 mf m1 v) - (T - incX (m / ν) m φ / sin φ)| ≤
      sin φ * τ + (9 / 10 ^ 10 + 1 / 10 ^ 15) * (|m / ν| * sin φ ^ 2 * sin φ) + 1205 / 10 ^ 13 * |incX (m / ν) m φ| + sin φ * (|T| + τ) / 2 ^ 53 + sin φ / 2 ^ 200 := by
  obtain ⟨F, B, V, -, b1, -, -, -, -, eX, hB, x⟩ := core' h b
  obtain ⟨f, l⟩ := tau_fin (h.tin hf)
  obtain ⟨⟨g, g', e⟩, -⟩ := last f ht l x hB (sq_nonneg _) (Nσ h).2 b1
  have eN : nR ν m = m / ν := ite_eq_left hf
  rw [eN] at eX e
  have S0 := h.an.S0
  unfold redV
  simp only [ite_eq_left (h.pi.lt.2 hf)]
  refine ⟨⟨g, g'⟩, ?_⟩
  have e1 : incX (m / ν) m φ / sin φ = m / ν * sin φ ^ 2 * B := by rw [eX]; field_simp
  have e2 : |incX (m / ν) m φ| = sin φ * |m / ν * sin φ ^ 2 * B| := by
    rw [eX, show m / ν * sin φ ^ 2 * sin φ * B = sin φ * (m / ν * sin φ ^ 2 * B) by ring, abs_mul, abs_of_pos S0]
  rw [e1, e2]
  refine (mul_le_mul_of_nonneg_left e S0.le).trans (le_of_eq (by ring))

/-- **No infinity and no NaN**, `ν sin²r = 1` included. -/
theorem redV_fin (h : RIn ν m φ c q s2 mf m1 v) (b : Bool) : Fin64 (redV b c q s2 mf m1 v) ∧ |val (redV b c q s2 mf m1 v)| ≤ 2 ^ 1001 := by
  by_cases hf : m < ν ^ 2
  · exact (far_err h b hf le_rfl (T := 0)).1
  · obtain ⟨F, B, V, -, b1, hF, F2, fF, -, eX, hB, x⟩ := core' h b
    have := abs_sub_abs_le_abs_sub (val (corP b c q s2 mf m1 (pN v mf) (pP c s2 v mf) (pK v mf s2)).1) F
    have F0 : 0 ≤ F := by have := (abs_nonneg _).trans hF; linarith only [this]
    rw [abs_of_nonneg F0] at this
    have k : (100 : ℝ) ≤ 2 ^ 430 := by norm_num
    obtain ⟨-, g, g', e⟩ := last fF hF (by linarith only [this, hF, F2, k]) x hB (sq_nonneg _) (Nσ h).2 b1
    unfold redV
    simp only [ite_eq_right (mt h.pi.lt.1 hf)]
    exact ⟨g, g'⟩

private theorem hb1 (h : In0 m φ) (hν : ν ≤ 1) : ν * sin φ ^ 2 < 1 := by
  have a := mul_le_mul_of_nonneg_right hν (sq_nonneg (sin φ))
  have := pow_pos h.C0 2
  linarith only [a, this, h.hC]

/-- **`ν ≤ 1`.** -/
theorem redV_le (h : RIn ν m φ c q s2 mf m1 v) (b : Bool) (hν : ν ≤ 1) :
    ∃ V, incP ν m φ = sin φ * V ∧ sin φ * |val (redV b c q s2 mf m1 v) - V| ≤ 3 / 10 ^ 9 * incP ν m φ := by
  have S0 := h.an.S0
  have hb := hb1 h.an hν
  have P0 := incP_nn h.an.toAng hb
  by_cases hf : m < ν ^ 2
  · obtain ⟨n0, a, -, -⟩ := h.pi.far hf
    have hN : m / ν < 1 := by linarith only [a, show (0 : ℝ) < 1 / 2 ^ 25 by positivity]
    have e := piT h.an n0 hN (by linarith only [hb])
    have T0 := T_nn (ν := ν) h.an hN
    have t : |val (tauB c (ExecFloat.Binary.sqrt q) s2 (v - F32.one) (pO v mf) (pP c s2 v mf)) - tR ν m (sin φ ^ 2) (cos φ) (dl m φ)| ≤
        51104 / 2 ^ 52 * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) := by
      have hT := h.tin hf
      unfold tR
      rcases hν.lt_or_eq with t | t
      · rw [ite_eq_left t]
        have := tauB_at hT t
        exact (this.mono (by norm_num) le_rfl).err
      · rw [ite_eq_right t.not_lt, ite_eq_left t]; subst t; exact (tauB_one hT).err
    refine ⟨tR ν m (sin φ ^ 2) (cos φ) (dl m φ) - incX (m / ν) m φ / sin φ, by rw [e]; field_simp, (far_err h b hf t).2.trans ?_⟩
    have x := parts_X h.an.toAng hb n0 hN hf.le
    have y := parts_N h.an.toAng hb n0 hν hf.le
    have x' := abs_le.1 x
    have s : sin φ / 2 ^ 200 ≤ 1 / 2 ^ 60 * incP ν m φ := by
      have g := incP_ge h.an.toAng hb (abs_nonneg ν) (neg_le_abs ν)
      have d0 : 0 < 1 + |ν| * sin φ ^ 2 := by positivity
      have d : 1 + |ν| * sin φ ^ 2 ≤ 2 ^ 129 := by
        have := mul_le_mul h.pi.νh (sin_sq_le_one φ) (sq_nonneg _) (by positivity)
        norm_num at this ⊢; linarith only [this]
      rw [div_le_iff₀ d0] at g
      have := mul_le_mul_of_nonneg_left d P0
      norm_num at this ⊢; linarith only [this, g, P0]
    rw [abs_of_nonneg T0]
    generalize tR ν m (sin φ ^ 2) (cos φ) (dl m φ) = T at *
    have st : sin φ * T ≤ 2 * incP ν m φ := by linarith only [e, x'.2]
    generalize |m / ν| * sin φ ^ 2 * sin φ = Y at *
    norm_num at s ⊢
    linarith only [x, y, s, st, P0]
  · obtain ⟨N1, N2⟩ := h.pi.N
    have eN : nR ν m = ν := ite_eq_right hf
    obtain ⟨F, B, V, -, b1, hF, F2, fF, eF, eX, hB, x⟩ := core' h b
    have a := abs_sub_abs_le_abs_sub (val (corP b c q s2 mf m1 (pN v mf) (pP c s2 v mf) (pK v mf s2)).1) F
    have F0 : 0 ≤ F := by have := (abs_nonneg _).trans hF; linarith only [this]
    rw [abs_of_nonneg F0] at a
    have k : (100 : ℝ) ≤ 2 ^ 430 := by norm_num
    obtain ⟨-, -, -, g⟩ := last fF hF (by linarith only [a, hF, F2, k]) x hB (sq_nonneg _) (Nσ h).2 b1
    have Nb := (Nσ h).1
    rw [eN] at N1 N2 eX g Nb
    obtain ⟨p1, p2, p3⟩ := parts_dir h.an.toAng N1 N2
    have e := incP_F N1 h.an.toAng
    unfold redV
    simp only [ite_eq_right (mt h.pi.lt.1 hf)]
    refine ⟨F + ν * sin φ ^ 2 * B, by rw [e, eF, eX]; ring, (mul_le_mul_of_nonneg_left g S0.le).trans ?_⟩
    have l := incP_ge (a := 1) h.an.toAng hb zero_le_one (by linarith only [(abs_le.1 Nb).1])
    rw [div_le_iff₀ (by positivity)] at l
    have l2 := mul_le_mul_of_nonneg_left (sin_sq_le_one φ) P0
    have y : sin φ * (|ν| * sin φ ^ 2) ≤ sin φ := mul_le_of_le_one_right S0.le ((mul_le_mul Nb (sin_sq_le_one φ) (sq_nonneg _) zero_le_one).trans (one_mul 1).le)
    have z : sin φ * |ν * sin φ ^ 2 * B| = |incX ν m φ| := by
      rw [eX, show ν * sin φ ^ 2 * sin φ * B = sin φ * (ν * sin φ ^ 2 * B) by ring, abs_mul (sin φ), abs_of_pos S0]
    rw [eF] at p2
    rw [abs_of_nonneg F0]
    rw [← z] at p1
    generalize |ν * sin φ ^ 2 * B| = X at *
    generalize |ν| * sin φ ^ 2 = Y at *
    norm_num at y ⊢
    linarith only [p1, p2, y, l, l2, P0, S0]

/-- The error for `ν > 1`. -/
private theorem gt_err (h : RIn ν m φ c q s2 mf m1 v) (b : Bool) (hν : 1 < ν) (hw : 1 - ν * sin φ ^ 2 ≠ 0) :
    ∃ V, incP ν m φ = sin φ * V ∧ sin φ * |val (redV b c q s2 mf m1 v) - V| ≤
      57010 / 2 ^ 52 * (sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) + sin φ * (cos φ / (|1 - ν * sin φ ^ 2| * dl m φ))) +
        (9 / 10 ^ 10 + 1 / 10 ^ 15) * (m / ν * sin φ ^ 2 * sin φ) + 1205 / 10 ^ 13 * incX (m / ν) m φ + sin φ / 2 ^ 200 := by
  have S0 := h.an.S0
  have hf : m < ν ^ 2 := h.pi.m1.trans_lt (by nlinarith only [hν])
  obtain ⟨n0, a, -, -⟩ := h.pi.far hf
  have hN : m / ν < 1 := by linarith only [a, show (0 : ℝ) < 1 / 2 ^ 25 by positivity]
  have N0 : 0 ≤ m / ν := div_nonneg h.pi.m0 (by linarith only [hν])
  have e := piT h.an n0 hN hw
  have T0 := T_nn (ν := ν) h.an hN
  have t := tauB_lg (h.tin hf) hν hw
  rw [show tL (bR ν m (sin φ ^ 2)) (dl m φ * cos φ) = tR ν m (sin φ ^ 2) (cos φ) (dl m φ) by unfold tR; rw [ite_eq_right hν.not_gt, ite_eq_right hν.ne']] at t
  refine ⟨tR ν m (sin φ ^ 2) (cos φ) (dl m φ) - incX (m / ν) m φ / sin φ, by rw [e]; field_simp, (far_err h b hf t).2.trans ?_⟩
  rw [abs_of_nonneg T0, abs_of_nonneg N0, abs_of_nonneg (incX_mono N0 hN h.an.toAng h.an.p0 le_rfl).1]
  have k0 : 0 ≤ cos φ / (|1 - ν * sin φ ^ 2| * dl m φ) := by have := h.an.C0; have := h.an.D0; positivity
  generalize tR ν m (sin φ ^ 2) (cos φ) (dl m φ) = T at *
  generalize cos φ / (|1 - ν * sin φ ^ 2| * dl m φ) = K at *
  have t1 := mul_nonneg S0.le T0
  have t2 := mul_nonneg S0.le k0
  norm_num
  linarith only [t1, t2]

/-- **`ν > 1`**, on both sides of the pole. -/
theorem redV_gt (h : RIn ν m φ c q s2 mf m1 v) (b : Bool) (hν : 1 < ν) (hw : 1 - ν * sin φ ^ 2 ≠ 0) :
    ∃ V, incP ν m φ = sin φ * V ∧ sin φ * |val (redV b c q s2 mf m1 v) - V| ≤
      11 / 10 ^ 10 * (sin φ / (|1 - ν * sin φ ^ 2| * dl m φ)) + 122 / 10 ^ 12 * incX (m / ν) m φ := by
  obtain ⟨V, e, g⟩ := gt_err h b hν hw
  refine ⟨V, e, g.trans ?_⟩
  have S0 := h.an.S0
  have hN : m / ν < 1 := (div_lt_one (by linarith only [hν])).2 (h.pi.m1.trans_lt hν)
  have x := (incX_mono (div_nonneg h.pi.m0 (by linarith only [hν])) hN h.an.toAng h.an.p0 le_rfl).1
  have t := T_le h.an hν.le hN hw
  have y := parts_G h.an.toAng hν hw
  have w0 := abs_pos.2 hw
  have D0 := h.an.D0
  have C1 := cos_le_one φ
  have G0 : 0 ≤ sin φ / (|1 - ν * sin φ ^ 2| * dl m φ) := by positivity
  have s : sin φ / 2 ^ 200 ≤ 1 / 2 ^ 60 * (sin φ / (|1 - ν * sin φ ^ 2| * dl m φ)) := by
    have d : |1 - ν * sin φ ^ 2| * dl m φ ≤ 2 ^ 129 := by
      have d1 : dl m φ ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg h.pi.m0 (sq_nonneg (sin φ))])
      have d2 : |1 - ν * sin φ ^ 2| ≤ 2 ^ 129 := by
        have := mul_le_mul h.pi.νh (sin_sq_le_one φ) (sq_nonneg _) (by positivity)
        rw [abs_of_pos (by linarith only [hν] : 0 < ν)] at this
        have p := mul_nonneg (by linarith only [hν] : 0 ≤ ν) (sq_nonneg (sin φ))
        rw [abs_le]; norm_num at this ⊢; constructor <;> linarith only [this, p]
      exact (mul_le_mul d2 d1 D0.le (by positivity)).trans (mul_one _).le
    have := div_le_div_of_nonneg_left S0.le (by positivity) d
    norm_num at this ⊢; linarith only [this, S0]
  rw [show sin φ * cos φ / (|1 - ν * sin φ ^ 2| * dl m φ) = cos φ * (sin φ / (|1 - ν * sin φ ^ 2| * dl m φ)) by ring] at t
  rw [show sin φ * (cos φ / (|1 - ν * sin φ ^ 2| * dl m φ)) = cos φ * (sin φ / (|1 - ν * sin φ ^ 2| * dl m φ)) by ring]
  have c := mul_le_mul_of_nonneg_right C1 G0
  generalize sin φ / (|1 - ν * sin φ ^ 2| * dl m φ) = G at *
  generalize sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) = T at *
  generalize m / ν * sin φ ^ 2 * sin φ = Y at *
  norm_num at s ⊢
  linarith only [s, c, t, y, x, G0]

/-- **`ν > 1`, not too near the pole**: relative to `Π` alone. -/
theorem redV_near (h : RIn ν m φ c q s2 mf m1 v) (b : Bool) (hν : 1 < ν) (hw : cos φ ^ 2 ≤ 2 ^ 9 * (1 - ν * sin φ ^ 2)) :
    ∃ V, incP ν m φ = sin φ * V ∧ sin φ * |val (redV b c q s2 mf m1 v) - V| ≤ 142 / 10 ^ 10 * incP ν m φ := by
  have S0 := h.an.S0
  have C0 := h.an.C0
  have D0 := h.an.D0
  have w0 : 0 < 1 - ν * sin φ ^ 2 := by have := pow_pos C0 2; linarith only [this, hw]
  have hb : ν * sin φ ^ 2 < 1 := by linarith only [w0]
  obtain ⟨V, e, g⟩ := gt_err h b hν w0.ne'
  refine ⟨V, e, g.trans ?_⟩
  have n0 : ν ≠ 0 := by linarith only [hν]
  have hN : m / ν < 1 := (div_lt_one (by linarith only [hν])).2 (h.pi.m1.trans_lt hν)
  have hf : m ≤ ν ^ 2 := h.pi.m1.trans (by nlinarith only [hν])
  have N0 := div_nonneg h.pi.m0 (by linarith only [hν] : 0 ≤ ν)
  have x := (le_abs_self _).trans (parts_X h.an.toAng hb n0 hN hf)
  have t := T_ge h.an hν.le hN hb
  have p := piT h.an n0 hN w0.ne'
  have l := incP_ge (a := 0) h.an.toAng hb le_rfl (by linarith only [hν])
  rw [zero_mul, add_zero, div_one] at l
  have y : m / ν * sin φ ^ 2 * sin φ ≤ sin φ :=
    mul_le_of_le_one_left S0.le ((mul_le_mul hN.le (sin_sq_le_one φ) (sq_nonneg _) zero_le_one).trans (one_mul 1).le)
  have k : sin φ * (cos φ / (|1 - ν * sin φ ^ 2| * dl m φ)) ≤ 2 ^ 9 * (sin φ / (dl m φ * cos φ)) := by
    rw [abs_of_pos w0, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ sin φ * dl m φ)
    linarith only [this]
  generalize sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) = T at *
  generalize sin φ * (cos φ / (|1 - ν * sin φ ^ 2| * dl m φ)) = K at *
  generalize m / ν * sin φ ^ 2 * sin φ = Y at *
  norm_num at k ⊢
  linarith only [x, t, p, l, y, k, S0]

end Mathri.Special.Ellint3.F32
