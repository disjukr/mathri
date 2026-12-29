/-
The exponent `S` of the density (`Mathri.Special.BetaincReg.Dens`) on the regions of the fraction (`Reg`): where `S ≥ -N`, the number
`(a+b)·x - a` and the terms of `S` are of the order of `N` (`expo_size`); where `S ≤ -123`, `I_x(a, b) ≤ 2^-150` (`expo_tiny`); and where
`I_x(a, b) ≥ 1/2`, `S ≥ -25` (`expo_half`).
-/
module

public import Mathri.Special.BetaincReg.Cover
public import Mathri.Special.BetaincReg.Dens
import Mathri.Special.BetaincReg.GamLip
import Mathri.Special.BetaincReg.F32.HG
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg

open Set Mathri.Special.GammaInc FloatLib.Numerics

/-- Where the program runs the fraction for `I_x(a, b)`. -/
def Reg (a b x : ℝ) : Prop := (8 ≤ a ∧ 8 ≤ b ∧ 2 * b * x ≤ 1025 / 1024 * a * (1 - x)) ∨ (¬(8 ≤ a ∧ 8 ≤ b) ∧ Own a b x)

/-- The flags: large arguments, `e` for `a + b`. -/
structure Flg (c d e : Bool) (a b : ℝ) : Prop where
  c1 : c = true ↔ 8 ≤ a
  d1 : d = true ↔ 8 ≤ b
  ce : c = true → e = true
  de : d = true → e = true
  e1 : e = true → 8 ≤ a + b
  e0 : e = false → a + b ≤ 8 + 1 / 2 ^ 40

/-- The terms. -/
noncomputable def tA (c e : Bool) (a b x : ℝ) : ℝ := a * Real.log (hzz c e a (a + b) x)
noncomputable def tB (d e : Bool) (a b x : ℝ) : ℝ := b * Real.log (hzz d e b (a + b) (1 - x))
noncomputable def sE (c d e : Bool) (a b x : ℝ) : ℝ := tA c e a b x + tB d e a b x + ez c d e a b

section
variable {a b x : ℝ} {c d e : Bool}

/-- `(a+b)·x - a` is at most about 3. -/
theorem reg_d (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (h : Reg a b x) : (a + b) * x - a ≤ 301 / 100 := by
  rcases h with ⟨a8, b8, h⟩ | ⟨h8, h⟩
  · have := mul_pos ha (by linarith only [h1] : 0 < 1 - x)
    have := mul_pos hb h0
    linarith only [h, ‹0 < a * (1 - x)›, this]
  · cases h with
    | big a1 b1 h =>
      have m : min a b < 8 := by by_contra hh; exact h8 (le_min_iff.1 (not_lt.1 hh))
      linarith only [h, m, h0]
    | lo a1 hab h =>
      have := mul_le_mul_of_nonneg_left (le_max_left (a + b + 2) 6) h0.le
      linarith only [h, this, h0, ha]
    | hi b1 hab h =>
      have := mul_pos (by linarith only [ha, hb] : 0 < a + b) (by linarith only [h1] : 0 < 1 - x)
      linarith only [this, b1]

private theorem log_lin {z : ℝ} (h : 0 < z) : Real.log z ≤ z / 32 + 2.466 := by
  have k := Real.log_le_sub_one_of_pos (show 0 < z / 32 by positivity)
  rw [Real.log_div h.ne' (by norm_num), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow] at k
  have := Real.log_two_lt_d9
  push_cast at k; linarith only [k, this]

private theorem mul_log_lin {p z M : ℝ} (hp : 0 < p) (hp8 : p ≤ 8 + 1 / 2 ^ 40) (h : 0 < z) (hz : z ≤ M) (hM : 1 ≤ M) : p * Real.log z ≤ M / 3 + 19.8 := by
  have k : Real.log z ≤ M / 32 + 2.466 := (log_lin h).trans (by linarith only [hz])
  have : p * Real.log z ≤ (8 + 1 / 2 ^ 40) * (M / 32 + 2.466) :=
    (mul_le_mul_of_nonneg_left k hp.le).trans (mul_le_mul_of_nonneg_right hp8 (by linarith only [hM]))
  norm_num at this ⊢; linarith only [this, hM]

/-- `log(1 - u) ≤ -u - u²/2`, `log(1 + u) ≤ u - u²/(2(1+u))`. -/
private theorem log_neg {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : Real.log (1 - u) ≤ -u - u ^ 2 / 2 := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rwa [abs_of_nonneg h0])
  have := h.summable.sum_le_tsum (Finset.range 2) (fun i _ => by positivity)
  rw [h.tsum_eq] at this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num at this; linarith only [this]

private theorem log_pos2 {u : ℝ} (h0 : 0 ≤ u) : Real.log (1 + u) ≤ u - u ^ 2 / (2 * (1 + u)) := by
  have p : 0 < 1 + u := by linarith only [h0]
  -- `log(1 + u) = -log(1 - v)`... by `s·(1 - s²)`-free estimate: `log w ≤ (w - 1/w)/2`
  have k : Real.log (1 + u) ≤ ((1 + u) - 1 / (1 + u)) / 2 := by
    have s := Real.sqrt_pos.2 p
    have ss := Real.mul_self_sqrt p.le
    have := Real.self_le_sinh_iff.2 (Real.log_nonneg (by linarith only [h0] : 1 ≤ 1 + u))
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log p] at this
    rw [one_div]; exact this
  refine k.trans (le_of_eq ?_)
  field_simp; ring

/-- **The size of the terms.** -/
theorem expo_size (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hf : Flg c d e a b) (hR : Reg a b x) {N : ℝ} (N0 : 0 ≤ N)
    (hN : -N ≤ sE c d e a b x) :
    |(a + b) * x - a| ≤ 8 * N + 40 ∧ |tA c e a b x| ≤ 9 * N + 90 ∧ |tB d e a b x| ≤ 9 * N + 90 := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have r0 : 0 < a + b := by positivity
  have d3 := reg_d ha hb h0 h1 hR
  set δ := (a + b) * x - a with hδ
  have zx : (a + b) * x = a + δ := by rw [hδ]; ring
  have zy : (a + b) * (1 - x) = b - δ := by rw [hδ]; ring
  have px : 0 < a + δ := zx ▸ mul_pos r0 h0
  have py : 0 < b - δ := zy ▸ mul_pos r0 y0
  have tiny : (1 : ℝ) / 2 ^ 40 ≤ 1 / 100 := by norm_num
  unfold sE tA tB hzz oz ez at hN
  unfold tA tB hzz oz
  cases e with
  | false =>
    have hc : c = false := by cases c with | false => rfl | true => exact absurd (hf.ce rfl) (by decide)
    have hd : d = false := by cases d with | false => rfl | true => exact absurd (hf.de rfl) (by decide)
    subst hc hd
    have r8 := hf.e0 rfl
    simp only [Bool.false_eq_true, ite_false, mul_one, div_one, add_zero] at hN ⊢
    have l1 := mul_nonneg ha.le (neg_nonneg.2 (Real.log_nonpos h0.le h1.le))
    have l2 := mul_nonneg hb.le (neg_nonneg.2 (Real.log_nonpos y0.le (by linarith only [h0])))
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith only [l1, l2, hN, r8, tiny, ha, hb, px, py, N0, d3]
  | true =>
    simp only [ite_true] at hN ⊢
    have a8 : c = false → a < 8 := fun h => by by_contra hh; rw [hf.c1.2 (not_lt.1 hh)] at h; exact absurd h (by decide)
    have b8 : d = false → b < 8 := fun h => by by_contra hh; rw [hf.d1.2 (not_lt.1 hh)] at h; exact absurd h (by decide)
    rw [mul_comm x, mul_comm (1 - x), zx, zy] at hN ⊢
    -- a large parameter
    have u1 : a * Real.log ((a + δ) / a) ≤ δ := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos px ha)) ha.le
      rwa [show a * ((a + δ) / a - 1) = δ by field_simp; ring] at this
    have u2 : b * Real.log ((b - δ) / b) ≤ -δ := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos py hb)) hb.le
      rwa [show b * ((b - δ) / b - 1) = -δ by field_simp; ring] at this
    have D0 := abs_nonneg δ
    have D1 := le_abs_self δ
    have D2 := neg_abs_le δ
    cases c with
    | false =>
      have a8 := a8 rfl
      have k1 := mul_log_lin ha (by linarith only [a8, (by positivity : (0 : ℝ) < 1 / 2 ^ 40)]) px (M := 12) (by linarith only [a8, d3]) (by norm_num)
      have hδ' : |δ| ≤ 8 := by rw [abs_le]; constructor <;> linarith only [a8, d3, px]
      cases d with
      | false =>
        have b8 := b8 rfl
        have k2 := mul_log_lin hb (by linarith only [b8, (by positivity : (0 : ℝ) < 1 / 2 ^ 40)]) py (M := 16) (by linarith only [b8, a8, px]) (by norm_num)
        simp only [Bool.false_eq_true, ite_false, div_one] at hN ⊢
        refine ⟨by linarith only [hδ', N0], ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith only [k1, k2, hN, a8, b8, ha, hb, N0]
      | true =>
        simp only [Bool.false_eq_true, ite_false, ite_true, div_one] at hN ⊢
        refine ⟨by linarith only [hδ', N0], ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith only [k1, u2, hN, a8, ha, N0, hδ', D1, D2]
    | true =>
      cases d with
      | false =>
        have b8 := b8 rfl
        have k2 := mul_log_lin hb (by linarith only [b8, (by positivity : (0 : ℝ) < 1 / 2 ^ 40)]) py (M := 8 + |δ|) (by linarith only [b8, D2]) (by linarith only [D0])
        simp only [Bool.false_eq_true, ite_false, ite_true, div_one] at hN ⊢
        have hδ' : |δ| ≤ 2 * N + 45 := by
          rcases le_total 0 δ with h | h
          · rw [abs_of_nonneg h]; linarith only [d3, N0]
          · rw [abs_of_nonpos h] at k2 ⊢; linarith only [k2, u1, hN, hb, N0]
        refine ⟨?_, ?_, ?_⟩
        · rcases le_total 0 δ with h | h
          · rw [abs_of_nonneg h]; linarith only [d3, N0]
          · rw [abs_of_nonpos h] at k2 ⊢; linarith only [k2, u1, hN, hb, N0]
        all_goals rw [abs_le]; constructor <;> linarith only [k2, u1, hN, hb, b8, N0, hδ', D1, D2, d3]
      | true =>
        have ha8 : 8 ≤ a := hf.c1.1 rfl
        have hb8 : 8 ≤ b := hf.d1.1 rfl
        simp only [ite_true, add_zero] at hN ⊢
        obtain ⟨-, -, hx⟩ : 8 ≤ a ∧ 8 ≤ b ∧ 2 * b * x ≤ 1025 / 1024 * a * (1 - x) := by
          rcases hR with h | h
          · exact h
          · exact absurd ⟨ha8, hb8⟩ h.1
        -- `λ = a·y - b·x`
        set l := -δ with hl
        have el : l = a * (1 - x) - b * x := by rw [hl, hδ]; ring
        have ay := mul_pos ha y0
        have bx := mul_pos hb h0
        have l0 : 0 < l := by linarith only [el, hx, ay, bx]
        have la : l < a := by linarith only [px, hl]
        have q1 := mul_le_mul_of_nonneg_left (log_neg (u := l / a) (by positivity) (by rwa [div_lt_one ha])) ha.le
        have q2 := mul_le_mul_of_nonneg_left (log_pos2 (u := l / b) (by positivity)) hb.le
        rw [show 1 - l / a = (a + δ) / a by rw [hl]; field_simp; ring] at q1
        rw [show 1 + l / b = (b - δ) / b by rw [hl]; field_simp; ring] at q2
        have e1 : a * (-(l / a) - (l / a) ^ 2 / 2) = -l - l ^ 2 / (2 * a) := by field_simp
        have e2 : b * (l / b - (l / b) ^ 2 / (2 * ((b - δ) / b))) = l - l ^ 2 / (2 * (b + l)) := by
          rw [show (b - δ) / b = (b + l) / b by rw [hl]; ring_nf]; field_simp
        rw [e1] at q1
        have q2' : b * Real.log ((b - δ) / b) ≤ l - l ^ 2 / (2 * (b + l)) := by rw [← e2]; exact q2
        have n1 : 0 ≤ l ^ 2 / (2 * a) := by positivity
        have n2 : 0 ≤ l ^ 2 / (2 * (b + l)) := by positivity
        have hl8 : l ≤ 8 * N := by
          rcases le_total a (4 * l) with h | h
          · have : l / 8 ≤ l ^ 2 / (2 * a) := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              have := mul_le_mul_of_nonneg_left h l0.le; linarith only [this]
            linarith only [q1, q2', this, n2, hN]
          · have hy : 1 - x ≤ 51 / 100 := by
              by_contra hh
              rw [not_le] at hh
              have := mul_lt_mul_of_pos_left hh ha
              linarith only [this, hx, el, h, ay, l0]
            have hx2 : 49 / 100 * b ≤ b * x := by have := mul_le_mul_of_nonneg_left (by linarith only [hy] : 49 / 100 ≤ x) hb.le; linarith only [this]
            have hb3 : b ≤ 3 * l := by linarith only [hx2, hx, el, ay, l0]
            have : l / 8 ≤ l ^ 2 / (2 * (b + l)) := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              have := mul_le_mul_of_nonneg_left hb3 l0.le; linarith only [this]
            linarith only [q1, q2', this, n1, hN]
        have hδ' : |δ| = l := by rw [abs_of_neg (by linarith only [l0, hl])]
        rw [hδ']
        refine ⟨by linarith only [hl8], ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith only [q1, q2', n1, n2, hN, hl8, N0, l0]

/-- **`I ≤ D/λ`**, `λ = a - (a+b)·x`. -/
theorem inc_up (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hl : 0 < a - (a + b) * x) :
    betainc a b x ≤ dn a b x / (a - (a + b) * x) := by
  set l := a - (a + b) * x with hl'
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => dn a b t / l - betainc a b t) (dn a b t / (t * (1 - t)) * ((a + b) * (x - t)) / l) t := fun t ht => by
    have t1 : t < 1 := ht.2.trans h1
    refine (((dn_der ht.1 t1).div_const l).sub (inc_der (b := b) ha ht.1 t1)).congr_deriv ?_
    have := ht.1
    have : 0 < 1 - t := by linarith only [t1]
    rw [show a - (a + b) * t = l + (a + b) * (x - t) by rw [hl']; ring]
    field_simp; ring
  have cont : ContinuousOn (fun t => dn a b t / l - betainc a b t) (Icc 0 x) := ((dn_cont ha h1).div_const l).sub (inc_cont (b := b) ha h0.le h1)
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) cont
    (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      have t1 : t < 1 := ht.2.trans h1
      have := dn_pos ha hb ht.1 t1
      have := ht.1
      have z0 : 0 < 1 - t := by linarith only [t1]
      have : 0 ≤ x - t := by linarith only [ht.2]
      positivity)
  have m := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
  simp only [betainc_zero, dn_zero ha, zero_div, sub_zero] at m
  linarith only [m]

theorem gam_low {z : ℝ} (hz : 0 < z) : 1 / 4 ≤ Real.Gamma (1 + z) := by
  have key : ∀ w : ℝ, 1 ≤ w → w ≤ 2 → 1 / 4 ≤ Real.Gamma w := fun w h1 h2 => by
    have g := Real.Gamma_pos_of_pos (show 0 < w by linarith only [h1])
    have l := gam_lip (u := 1) (v := w) le_rfl (by norm_num) h1 (by linarith only [h2])
    have l' := gam_lip (u := 2) (v := w) (by norm_num) (by norm_num) h1 (by linarith only [h2])
    rw [Real.Gamma_one, Real.log_one, sub_zero] at l
    rw [Real.Gamma_two, Real.log_one, sub_zero] at l'
    have m : -(5 / 4) ≤ Real.log (Real.Gamma w) := by
      rcases le_total w (3 / 2) with h | h
      · rw [abs_of_nonneg (by linarith only [h1] : 0 ≤ w - 1)] at l; have := (abs_le.1 l).1; linarith only [this, h]
      · rw [abs_of_nonpos (by linarith only [h2] : w - 2 ≤ 0)] at l'; have := (abs_le.1 l').1; linarith only [this, h]
    have e := Real.exp_le_exp.2 m
    rw [Real.exp_log g] at e
    refine le_trans ?_ e
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have : Real.exp (5 / 4) ≤ Real.exp (Real.log 4) := Real.exp_le_exp.2 (by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_gt_d9])
    rwa [Real.exp_log (by norm_num)] at this
  rcases le_total z 1 with h | h
  · exact key _ (by linarith only [hz]) (by linarith only [h])
  · have := Real.Gamma_strictMonoOn_Ici.monotoneOn (show (2 : ℝ) ∈ Ici 2 by simp) (show 1 + z ∈ Ici 2 by simp; linarith only [h]) (by linarith only [h])
    rw [Real.Gamma_two] at this; linarith only [this]

theorem gam_up {z : ℝ} (hz : 0 < z) (h : z ≤ 8 + 1 / 2 ^ 40) : Real.Gamma (1 + z) ≤ 400000 := by
  have m : Real.Gamma 10 = 362880 := by
    rw [show (10 : ℝ) = ((9 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  rcases le_total z 1 with h1 | h1
  · have := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by simp) (show (2 : ℝ) ∈ Set.Ioi 0 by simp)
      (by linarith only [h1] : 0 ≤ 1 - z) hz.le (by ring)
    simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one] at this
    rw [show 1 - z + z * 2 = 1 + z by ring, show 1 - z + z = 1 by ring] at this
    linarith only [this]
  · have := Real.Gamma_strictMonoOn_Ici.monotoneOn (show 1 + z ∈ Ici 2 by simp; linarith only [h1]) (show (10 : ℝ) ∈ Ici 2 by simp; norm_num)
      (by norm_num at h; linarith only [h])
    rw [m] at this; linarith only [this]

/-- The factor of `e^S`. -/
noncomputable def kD (c d e : Bool) (a b : ℝ) : ℝ := nz c a * nz d b / nz e (a + b) * √(rz c a * rz d b / rz e (a + b))

theorem kD_pos (ha : 0 < a) (hb : 0 < b) : 0 < kD c d e a b := by
  have r0 : 0 < a + b := by positivity
  unfold kD
  exact mul_pos (div_pos (mul_pos (nz_pos ha) (nz_pos hb)) (nz_pos r0)) (Real.sqrt_pos.2 (div_pos (mul_pos (rz_pos ha) (rz_pos hb)) (rz_pos r0)))

theorem dn_kD (hf : Flg c d e a b) (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : dn a b x = kD c d e a b * Real.exp (sE c d e a b x) :=
  dn_fac hf.ce hf.de ha hb h0 h1

private theorem nz_up {z : ℝ} (hz : 0 < z) (h : c = true ↔ 8 ≤ z) : nz c z ≤ 4 * z ∧ nz c z ≤ 32 ∧ (c = true → nz c z ≤ 2) := by
  unfold nz
  cases c with
  | true =>
    have a := (abs_le.1 (F32.lnG_abs (h.1 rfl))).1
    have e : Real.exp (-lnG z) ≤ 2 := by
      have := Real.exp_le_exp.2 (show -lnG z ≤ Real.log 2 by linarith only [a, Real.log_two_gt_d9])
      rwa [Real.exp_log (by norm_num)] at this
    have := h.1 rfl
    simp only [ite_true]
    exact ⟨by linarith only [e, this], by linarith only [e], fun _ => e⟩
  | false =>
    have z8 : z < 8 := by by_contra hh; exact absurd (h.2 (not_lt.1 hh)) (by decide)
    have g := gam_low hz
    have gp : 0 < Real.Gamma (1 + z) := by linarith only [g]
    have : z / Real.Gamma (1 + z) ≤ 4 * z := by
      rw [div_le_iff₀ gp]; have := mul_le_mul_of_nonneg_left g hz.le; linarith only [this]
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨this, by linarith only [this, z8], fun h => absurd h (by decide)⟩

/-- **The factor over `a`.** -/
theorem kD_up (hf : Flg c d e a b) (ha : 0 < a) (hb : 0 < b) : kD c d e a b ≤ 2 ^ 23 * a := by
  have r0 : 0 < a + b := by positivity
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_le_four
  obtain ⟨a1, a2, a3⟩ := nz_up ha hf.c1
  obtain ⟨b1, b2, b3⟩ := nz_up hb hf.d1
  have pa := nz_pos (c := c) ha
  have pb := nz_pos (c := d) hb
  have pr := nz_pos (c := e) r0
  -- the root
  have ab : a * b / (a + b) ≤ a := by rw [div_le_iff₀ r0]; have := mul_pos ha ha; linarith only [this]
  have ba : a * b / (a + b) ≤ b := by rw [div_le_iff₀ r0]; have := mul_pos hb hb; linarith only [this]
  unfold kD
  cases e with
  | false =>
    have hc : c = false := by cases c with | false => rfl | true => exact absurd (hf.ce rfl) (by decide)
    have hd : d = false := by cases d with | false => rfl | true => exact absurd (hf.de rfl) (by decide)
    subst hc hd
    have r8 := hf.e0 rfl
    have gu := gam_up r0 r8
    have e1 : √(rz false a * rz false b / rz false (a + b)) = 1 := by simp [rz]
    have ga := gam_low ha
    have gb := gam_low hb
    rw [e1, mul_one]
    unfold nz
    simp only [Bool.false_eq_true, ite_false]
    have gap : 0 < Real.Gamma (1 + a) := by linarith only [ga]
    have gbp : 0 < Real.Gamma (1 + b) := by linarith only [gb]
    have grp : 0 < Real.Gamma (1 + (a + b)) := Real.Gamma_pos_of_pos (by linarith only [r0])
    have i1 : (Real.Gamma (1 + a))⁻¹ ≤ 4 := by rw [inv_le_comm₀ gap (by norm_num)]; linarith only [ga]
    have i2 : (Real.Gamma (1 + b))⁻¹ ≤ 4 := by rw [inv_le_comm₀ gbp (by norm_num)]; linarith only [gb]
    calc a / Real.Gamma (1 + a) * (b / Real.Gamma (1 + b)) / ((a + b) / Real.Gamma (1 + (a + b)))
        = (a * b / (a + b)) * (Real.Gamma (1 + a))⁻¹ * (Real.Gamma (1 + b))⁻¹ * Real.Gamma (1 + (a + b)) := by field_simp
      _ ≤ a * 4 * 4 * 400000 := by gcongr
      _ ≤ 2 ^ 23 * a := by linarith only [ha]
  | true =>
    have hr := hf.e1 rfl
    have nr : 1 / 2 ≤ nz true (a + b) := by
      have l := (abs_le.1 (F32.lnG_abs hr)).2
      have := Real.add_one_le_exp (-lnG (a + b))
      unfold nz; simp only [ite_true]; linarith only [this, l]
    have q : nz c a * nz d b / nz true (a + b) ≤ 2 * (nz c a * nz d b) := by
      rw [div_le_iff₀ pr]; have := mul_le_mul_of_nonneg_left nr (mul_pos pa pb).le; linarith only [this]
    have rt : ∀ {M w : ℝ}, 0 ≤ M → w ≤ M ^ 2 → √w ≤ M := fun hM h => by rw [← Real.sqrt_sq hM]; exact Real.sqrt_le_sqrt h
    have sq0 := Real.sqrt_nonneg (rz c a * rz d b / rz true (a + b))
    cases c with
    | false =>
      -- `rz ≤ 1` over `r/(2π) ≥ 1`
      have s1 : √(rz false a * rz d b / rz true (a + b)) ≤ 3 := by
        refine rt (by norm_num) ?_
        rw [div_le_iff₀ (rz_pos r0)]
        unfold rz
        cases d with
        | false => simp only [Bool.false_eq_true, ite_false, ite_true, one_mul]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith only [hr, pi4]
        | true =>
          simp only [Bool.false_eq_true, ite_false, ite_true, one_mul]
          rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]; linarith only [ha, hb]
      calc _ ≤ 2 * (nz false a * nz d b) * 3 := mul_le_mul q s1 sq0 (by positivity)
        _ ≤ 2 * (4 * a * 32) * 3 := by gcongr
        _ ≤ 2 ^ 23 * a := by linarith only [ha]
    | true =>
      have a8 := hf.c1.1 rfl
      have s1 : √(rz true a * rz d b / rz true (a + b)) ≤ a := by
        refine rt ha.le ?_
        rw [div_le_iff₀ (rz_pos r0)]
        unfold rz
        cases d with
        | false =>
          simp only [Bool.false_eq_true, ite_false, ite_true, mul_one]
          rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
          have := mul_le_mul_of_nonneg_left (by linarith only [hr] : 1 ≤ a + b) ha.le
          have := mul_le_mul_of_nonneg_right (by linarith only [a8] : (1 : ℝ) ≤ a) (by positivity : 0 ≤ a * (a + b))
          linarith only [this, ‹a * 1 ≤ a * (a + b)›]
        | true =>
          simp only [ite_true]
          rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : a * b ≤ a ^ 2 * (a + b) := by
            have := mul_le_mul_of_nonneg_right (by linarith only [a8] : (1 : ℝ) ≤ a) (by positivity : 0 ≤ a * b)
            have : 0 < a ^ 3 := by positivity
            linarith only [this, ‹1 * (a * b) ≤ a * (a * b)›]
          have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [pi3]
          have := mul_le_mul h1 h2 one_pos.le (by positivity)
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * Real.pi)
          linarith only [this]
      calc _ ≤ 2 * (2 * 32) * a := mul_le_mul (q.trans (by gcongr; exact a3 rfl)) s1 sq0 (by positivity)
        _ ≤ 2 ^ 23 * a := by linarith only [ha]

/-- `(a+b)(1-x)` is not far below `b`. -/
theorem own_y (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h : Own a b x) : 49 / 100 * b ≤ (a + b) * (1 - x) := by
  have r0 : 0 < a + b := by positivity
  cases h with
  | big a1 b1 h =>
    have := min_le_right a b
    have y : 1023 / 1024 * (b + 1) ≤ (1 - x) * (a + b + 2) := by linarith only [h, this]
    have y1 : 0 < 1 - x := by
      by_contra hh
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hh)) (by positivity : 0 ≤ a + b + 2); linarith only [this, y, hb]
    have := mul_le_mul_of_nonneg_left (by linarith only [a1, b1] : a + b + 2 ≤ 2 * (a + b)) y1.le
    linarith only [y, this, hb]
  | lo a1 hab h =>
    have := mul_le_mul_of_nonneg_left (le_max_right (a + b + 2) 6) h0.le
    have y : 49 / 100 ≤ 1 - x := by linarith only [this, h]
    have := mul_le_mul_of_nonneg_left y r0.le; linarith only [this, ha, hb]
  | hi b1 hab h =>
    rcases le_total (a + b + 2) 6 with m | m
    · rw [max_eq_right m] at h
      have := mul_le_mul_of_nonneg_left (by linarith only [h] : 49 / 100 ≤ 1 - x) r0.le; linarith only [this, ha, hb]
    · rw [max_eq_left m] at h
      have y1 : 0 < 1 - x := by
        by_contra hh
        have := mul_nonneg (neg_nonneg.2 (not_lt.1 hh)) (by positivity : 0 ≤ a + b + 2); linarith only [this, h]
      have := mul_le_mul_of_nonneg_left (by linarith only [m] : a + b + 2 ≤ 2 * (a + b)) y1.le
      linarith only [h, this, b1]

private theorem mul_log_low {z w k : ℝ} (hz : 0 < z) (hk : 0 < k) (h : k * z ≤ w) : -(1 / k) ≤ z * Real.log w := by
  have w0 : 0 < k * z := by positivity
  have a := mul_le_mul_of_nonneg_left (Real.log_le_log w0 h) hz.le
  have b := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos w0) hz.le
  have e : z * (1 - (k * z)⁻¹) = z - 1 / k := by field_simp
  rw [e] at b; linarith only [a, b, hz]

private theorem log_half {u : ℝ} (h : u ≤ 1 / 2) : -2 * max u 0 ≤ Real.log (1 - u) := by
  have p : 0 < 1 - u := by linarith only [h]
  have a := Real.one_sub_inv_le_log_of_pos p
  refine le_trans ?_ a
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ p]
  rcases le_total u 0 with g | g
  · rw [max_eq_right g]; linarith only [g]
  · rw [max_eq_left g]; have := mul_le_mul_of_nonneg_left h g; linarith only [this]

/-- Not both large, `λ ≤ a/2`: `S` from below. -/
private theorem sE_low (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hf : Flg c d e a b) (hR : Reg a b x) (h8 : ¬(8 ≤ a ∧ 8 ≤ b))
    (hl : a - (a + b) * x ≤ a / 2) :
    (c = false → -25 ≤ sE c d e a b x) ∧ (c = true → -2 * max (a - (a + b) * x) 0 - 15 ≤ sE c d e a b x) := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have r0 : 0 < a + b := by positivity
  have own : Own a b x := by rcases hR with h | h; exacts [absurd ⟨h.1, h.2.1⟩ h8, h.2]
  have d3 := reg_d ha hb h0 h1 hR
  have hy := own_y ha hb h0 own
  have hx : 1 / 2 * a ≤ (a + b) * x := by linarith only [hl]
  have a8 : c = false → a < 8 := fun h => by by_contra hh; rw [hf.c1.2 (not_lt.1 hh)] at h; exact absurd h (by decide)
  have b8 : d = false → b < 8 := fun h => by by_contra hh; rw [hf.d1.2 (not_lt.1 hh)] at h; exact absurd h (by decide)
  have k1 := mul_log_low ha (by norm_num) hx
  have k2 := mul_log_low hb (by norm_num) hy
  norm_num at k1 k2
  unfold sE tA tB hzz oz ez
  cases e with
  | false =>
    have hc : c = false := by cases c with | false => rfl | true => exact absurd (hf.ce rfl) (by decide)
    have hd : d = false := by cases d with | false => rfl | true => exact absurd (hf.de rfl) (by decide)
    subst hc hd
    have r8 := hf.e0 rfl
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    simp only [Bool.false_eq_true, ite_false, mul_one, div_one, add_zero]
    rw [Real.log_mul r0.ne' h0.ne'] at k1
    rw [Real.log_mul r0.ne' y0.ne'] at k2
    have lr : Real.log (a + b) ≤ 21 / 10 := by
      rw [Real.log_le_iff_le_exp r0]
      have a1 := Real.exp_one_gt_d9
      have a2 := Real.add_one_le_exp (1 / 10 : ℝ)
      rw [show (21 / 10 : ℝ) = 1 + (1 + 1 / 10) by norm_num, Real.exp_add, Real.exp_add]
      have := mul_le_mul a1.le (mul_le_mul a1.le a2 (by norm_num) (Real.exp_pos 1).le) (by norm_num) (Real.exp_pos 1).le
      norm_num at this r8; linarith only [this, r8]
    have := mul_le_mul_of_nonneg_left lr r0.le
    norm_num at r8
    linarith only [this, k1, k2, r8]
  | true =>
    simp only [ite_true]
    rw [mul_comm x, mul_comm (1 - x)]
    -- a large `b`
    have hb' : d = true → -7 ≤ b * Real.log ((a + b) * (1 - x) / b) := fun h => by
      have b8 := hf.d1.1 h
      have l := log_half (u := ((a + b) * x - a) / b) (by rw [div_le_iff₀ hb]; linarith only [d3, b8])
      rw [show 1 - ((a + b) * x - a) / b = (a + b) * (1 - x) / b by field_simp; ring] at l
      have := mul_le_mul_of_nonneg_left l hb.le
      refine le_trans ?_ this
      have m : max (((a + b) * x - a) / b) 0 ≤ (301 / 100) / b := max_le (div_le_div_of_nonneg_right d3 hb.le) (by positivity)
      have := mul_le_mul_of_nonneg_left m hb.le
      rw [mul_div_cancel₀ _ hb.ne'] at this
      linarith only [this]
    cases c with
    | false =>
      have a8 := a8 rfl
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      cases d with
      | false => have b8 := b8 rfl; simp only [Bool.false_eq_true, ite_false, div_one]; linarith only [k1, k2, a8, b8]
      | true => have := hb' rfl; simp only [Bool.false_eq_true, ite_false, ite_true, div_one]; linarith only [k1, this, a8]
    | true =>
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have a8 := hf.c1.1 rfl
      have l := log_half (u := (a - (a + b) * x) / a) (by rw [div_le_iff₀ ha]; linarith only [hl])
      rw [show 1 - (a - (a + b) * x) / a = (a + b) * x / a by field_simp; ring] at l
      have m := mul_le_mul_of_nonneg_left l ha.le
      have e : a * (-2 * max ((a - (a + b) * x) / a) 0) = -2 * max (a - (a + b) * x) 0 := by
        have : max ((a - (a + b) * x) / a) 0 = max (a - (a + b) * x) 0 / a := by rw [← max_div_div_right ha.le, zero_div]
        rw [this]; field_simp
      rw [e] at m
      cases d with
      | false => have b8 := b8 rfl; simp only [Bool.false_eq_true, ite_false, ite_true, div_one]; linarith only [m, k2, b8]
      | true => exact absurd ⟨a8, hf.d1.1 rfl⟩ h8

/-- Both large, `0 < λ ≤ a/2`: `S ≥ -λ²(1/a + 1/b)`, and `D ≤ 4·√(ab/(a+b))·e^S`. -/
private theorem both_low (ha : 8 ≤ a) (hb : 8 ≤ b) (h1 : x < 1) (hf : Flg c d e a b) (hl0 : 0 < a - (a + b) * x)
    (hl : a - (a + b) * x ≤ a / 2) :
    -((a - (a + b) * x) ^ 2 * ((a + b) / (a * b))) ≤ sE c d e a b x ∧ kD c d e a b ≤ 4 * √(a * b / (a + b)) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have r0 : 0 < a + b := by positivity
  have hc : c = true := hf.c1.2 ha
  have hd : d = true := hf.d1.2 hb
  have he : e = true := hf.ce hc
  subst hc hd he
  set l := a - (a + b) * x with hl'
  have py : 0 < 1 - x := by linarith only [h1]
  constructor
  · unfold sE tA tB hzz oz ez
    simp only [ite_true, add_zero]
    rw [mul_comm x, mul_comm (1 - x), show (a + b) * x / a = 1 - l / a by rw [hl']; field_simp; ring,
      show (a + b) * (1 - x) / b = 1 + l / b by rw [hl']; field_simp; ring]
    have u0 : 0 ≤ l / a := by positivity
    have u1 : l / a ≤ 1 / 2 := by rw [div_le_iff₀ a0]; linarith only [hl]
    have p : 0 < 1 - l / a := by linarith only [u1]
    have q : 0 < 1 + l / b := by positivity
    have k1 : -(l / a) - (l / a) ^ 2 ≤ Real.log (1 - l / a) := by
      -- by the series: the tail after `u` is at most `u²`
      have h := Real.abs_log_sub_add_sum_range_le (x := l / a) (by rw [abs_of_nonneg u0]; linarith only [u1]) 1
      simp only [Finset.sum_range_one] at h
      rw [abs_of_nonneg u0] at h
      have t : (l / a) ^ (1 + 1) / (1 - l / a) ≤ 2 * (l / a) ^ 2 := by
        rw [div_le_iff₀ p]; have := mul_le_mul_of_nonneg_left u1 (by positivity : 0 ≤ (l / a) ^ 2); linarith only [this]
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 p)
      -- a sharper bound: `log(1-u) + u + u² ≥ 0` for `u ≤ 1/2`
      have g : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 0 ≤ Real.log (1 - u) + u + u ^ 2 := fun u hu hu' => by
        have mono : MonotoneOn (fun u : ℝ => Real.log (1 - u) + u + u ^ 2) (Icc 0 (1 / 2)) := by
          have hd : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun u : ℝ => Real.log (1 - u) + u + u ^ 2) (t * (1 - 2 * t) / (1 - t)) t := fun t ht => by
            have z : 1 - t ≠ 0 := by have := ht.2; intro h; linarith only [h, this]
            refine ((((hasDerivAt_id t).const_sub 1).log (by simpa using z)).add (hasDerivAt_id t) |>.add ((hasDerivAt_id t).pow 2)).congr_deriv ?_
            simp only [id]; field_simp; push_cast; ring
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht; rw [(hd t ht).deriv]
              exact div_nonneg (mul_nonneg ht.1.le (by linarith only [ht.2])) (by linarith only [ht.2]))
          refine ((ContinuousOn.log (by fun_prop) fun t ht => ?_).add continuousOn_id).add (by fun_prop)
          intro h; linarith only [h, ht.2]
        have m := mono (left_mem_Icc.2 (by norm_num)) ⟨hu, hu'⟩ hu
        simpa using m
      linarith only [g (l / a) u0 u1]
    have k2 : l / b - (l / b) ^ 2 ≤ Real.log (1 + l / b) := by
      have := Real.one_sub_inv_le_log_of_pos q
      refine le_trans ?_ this
      rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ q]
      have : 0 ≤ (l / b) ^ 3 := by positivity
      linarith only [this]
    have m1 := mul_le_mul_of_nonneg_left k1 a0.le
    have m2 := mul_le_mul_of_nonneg_left k2 b0.le
    have e1 : a * (-(l / a) - (l / a) ^ 2) + b * (l / b - (l / b) ^ 2) = -(l ^ 2 * ((a + b) / (a * b))) := by field_simp; ring
    linarith only [m1, m2, e1]
  · have n := fun {z : ℝ} (h : 8 ≤ z) => abs_le.1 (F32.lnG_abs h)
    have hr : 8 ≤ a + b := by linarith only [ha, b0]
    have up : ∀ {z : ℝ}, 8 ≤ z → Real.exp (-lnG z) ≤ 5 / 4 := fun h => by
      have := Real.abs_exp_sub_one_le (x := -lnG _) (by rw [abs_neg]; exact (F32.lnG_abs h).trans (by norm_num))
      rw [abs_neg] at this; linarith only [(abs_le.1 this).2, F32.lnG_abs h]
    have lo : 4 / 5 ≤ Real.exp (-lnG (a + b)) := by
      have := Real.add_one_le_exp (-lnG (a + b)); linarith only [this, (n hr).2]
    have e1 : kD true true true a b = Real.exp (-lnG a) * Real.exp (-lnG b) / Real.exp (-lnG (a + b)) * √(a / (2 * Real.pi) * (b / (2 * Real.pi)) / ((a + b) / (2 * Real.pi))) := by
      unfold kD nz rz; simp only [ite_true]
    rw [e1]
    have s1 : √(a / (2 * Real.pi) * (b / (2 * Real.pi)) / ((a + b) / (2 * Real.pi))) ≤ √(a * b / (a + b)) := by
      refine Real.sqrt_le_sqrt ?_
      have pi3 := Real.pi_gt_three
      rw [show a / (2 * Real.pi) * (b / (2 * Real.pi)) / ((a + b) / (2 * Real.pi)) = a * b / (a + b) / (2 * Real.pi) by field_simp]
      exact div_le_self (by positivity) (by linarith only [pi3])
    have q1 : Real.exp (-lnG a) * Real.exp (-lnG b) / Real.exp (-lnG (a + b)) ≤ 4 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have := mul_le_mul (up ha) (up hb) (Real.exp_pos _).le (by norm_num); linarith only [this, lo]
    exact mul_le_mul q1 s1 (Real.sqrt_nonneg _) (by norm_num)

/-- One large: the factor is bounded. -/
private theorem kD_one (ha : 8 ≤ a) (hb : 0 < b) (hb8 : b < 8) (hf : Flg c d e a b) : kD c d e a b ≤ 256 := by
  have a0 : 0 < a := by linarith only [ha]
  have r0 : 0 < a + b := by positivity
  have hc : c = true := hf.c1.2 ha
  have hd : d = false := by cases d with | false => rfl | true => exact absurd (hf.d1.1 rfl) (not_le.2 hb8)
  have he : e = true := hf.ce hc
  subst hc hd he
  obtain ⟨a1, a2, a3⟩ := nz_up a0 hf.c1
  obtain ⟨b1, b2, b3⟩ := nz_up hb hf.d1
  have pa := nz_pos (c := true) a0
  have pb := nz_pos (c := false) hb
  have pr := nz_pos (c := true) r0
  have nr : 1 / 2 ≤ nz true (a + b) := by
    have l := (abs_le.1 (F32.lnG_abs (hf.e1 rfl))).2
    have := Real.add_one_le_exp (-lnG (a + b))
    unfold nz; simp only [ite_true]; linarith only [this, l]
  have q : nz true a * nz false b / nz true (a + b) ≤ 256 := by
    rw [div_le_iff₀ pr]
    have := mul_le_mul (a3 rfl) b2 pb.le (by norm_num); linarith only [this, nr]
  have s1 : √(rz true a * rz false b / rz true (a + b)) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨one_pos.le, ?_⟩
    rw [one_pow, div_le_one (rz_pos r0)]
    unfold rz
    simp only [Bool.false_eq_true, ite_false, ite_true, mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [hb]) (by positivity)
  unfold kD
  exact (mul_le_mul q s1 (Real.sqrt_nonneg _) (by norm_num)).trans (mul_one _).le

/-- `I ≤ 2^24·e^S`, or else `S ≥ -25`. -/
private theorem inc_or (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hf : Flg c d e a b) (hR : Reg a b x) :
    -25 ≤ sE c d e a b x ∨ betainc a b x ≤ 2 ^ 24 * Real.exp (sE c d e a b x) := by
  have r0 : 0 < a + b := by positivity
  have ep := Real.exp_pos (sE c d e a b x)
  have hdn := dn_kD hf ha hb h0 h1
  rcases le_or_gt (a - (a + b) * x) (a / 2) with hl | hl
  · by_cases h8 : 8 ≤ a ∧ 8 ≤ b
    · obtain ⟨ha8, hb8⟩ := h8
      have l0 : 0 < a - (a + b) * x := by
        rcases hR with h | h
        · have := mul_pos ha (by linarith only [h1] : 0 < 1 - x)
          have := mul_pos hb h0
          linarith only [h.2.2, ‹0 < a * (1 - x)›, this]
        · exact absurd ⟨ha8, hb8⟩ h.1
      obtain ⟨s1, s2⟩ := both_low ha8 hb8 h1 hf l0 hl
      have up := inc_up ha hb h0 h1 l0
      set l := a - (a + b) * x
      set w := √(a * b / (a + b)) with hw
      have wp : 0 < w := Real.sqrt_pos.2 (by positivity)
      have w2 : w ^ 2 = a * b / (a + b) := Real.sq_sqrt (by positivity)
      rcases le_or_gt l w with h | h
      · left
        have : l ^ 2 * ((a + b) / (a * b)) ≤ 1 := by
          have k := pow_le_pow_left₀ l0.le h 2
          rw [w2, le_div_iff₀ r0] at k
          rw [mul_div_assoc', div_le_one (by positivity)]; exact k
        linarith only [this, s1]
      · right
        refine up.trans ?_
        rw [div_le_iff₀ l0, hdn]
        have k : kD c d e a b ≤ 4 * l := s2.trans (by linarith only [h])
        have := mul_le_mul_of_nonneg_right k ep.le
        have := mul_pos l0 ep
        linarith only [this, ‹kD c d e a b * _ ≤ _›]
    · obtain ⟨g1, g2⟩ := sE_low ha hb h0 h1 hf hR h8 hl
      cases hc : c with
      | false => left; rw [hc] at g1 g2; exact g1 rfl
      | true =>
        rw [hc] at g1 g2 hf hdn
        have ha8 := hf.c1.1 rfl
        have hb8 : b < 8 := by by_contra hh; exact h8 ⟨ha8, not_lt.1 hh⟩
        have g := g2 rfl
        rcases le_or_gt (a - (a + b) * x) 1 with h | h
        · left
          have : max (a - (a + b) * x) 0 ≤ 1 := max_le h (by norm_num)
          linarith only [g, this]
        · right
          have l0 : 0 < a - (a + b) * x := by linarith only [h]
          refine (inc_up ha hb h0 h1 l0).trans ?_
          have ep := Real.exp_pos (sE true d e a b x)
          rw [div_le_iff₀ l0, hdn]
          have k := mul_le_mul_of_nonneg_right (kD_one ha8 hb hb8 hf) ep.le
          have := mul_le_mul_of_nonneg_right h.le ep.le
          linarith only [k, this, ep]
  · right
    have l0 : 0 < a - (a + b) * x := by linarith only [hl, ha]
    refine (inc_up ha hb h0 h1 l0).trans ?_
    rw [div_le_iff₀ l0, hdn]
    have k := mul_le_mul_of_nonneg_right (kD_up hf ha hb) ep.le
    have := mul_le_mul_of_nonneg_right hl.le ep.le
    linarith only [k, this]

/-- **Below the threshold.** -/
theorem expo_tiny (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hf : Flg c d e a b) (hR : Reg a b x) (hS : sE c d e a b x ≤ -123) :
    betainc a b x ≤ 1 / 2 ^ 150 := by
  rcases inc_or ha hb h0 h1 hf hR with h | h
  · linarith only [h, hS]
  · refine h.trans ?_
    have l : sE c d e a b x ≤ Real.log (1 / 2 ^ (174 : ℕ)) := by
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [hS, Real.log_two_lt_d9]
    have e := Real.exp_le_exp.2 l
    rw [Real.exp_log (by positivity)] at e
    refine (mul_le_mul_of_nonneg_left e (by positivity)).trans (le_of_eq ?_)
    norm_num

/-- **Where `I ≥ 1/2`.** -/
theorem expo_half (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hf : Flg c d e a b) (hR : Reg a b x) (hI : 1 / 2 ≤ betainc a b x) :
    -25 ≤ sE c d e a b x := by
  rcases inc_or ha hb h0 h1 hf hR with h | h
  · exact h
  · by_contra hh
    rw [not_le] at hh
    have l : sE c d e a b x ≤ Real.log (1 / 2 ^ (36 : ℕ)) := by
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [hh, Real.log_two_lt_d9]
    have e := Real.exp_le_exp.2 l
    rw [Real.exp_log (by positivity)] at e
    norm_num at e h; linarith only [e, h, hI]
end

end Mathri.Special.BetaincReg
