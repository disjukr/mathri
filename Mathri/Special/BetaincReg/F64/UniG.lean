/-
`G = Γ*(a+b)/(Γ*(a)·Γ*(b))` for `a, b ≥ 32` by the polynomial `gA` in `c = 1/a + 1/b` and `m = (b-a)/(a+b)`, within `2^-60` (`g_near`):
the derivative of `log G` in `c` is a polynomial after eight terms of Stirling's series, and `gA = 1` at `c = 0`.
-/
module

public import Mathri.Special.BetaincReg.F64.UniCheck
public import Mathri.Special.BetaincReg.F64.UniData
public import Mathri.Special.BetaincReg.UniG
import Mathri.Real.StirlingK
import FloatLib.Numerics.Enclosure.Special.Bernoulli
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.GammaInc Mathri.Real Finset

/-- `D·g ± 2^e·(D·g' - λ·g) ≥ 0`, `g ≥ 2^-100`: `λ/D` is the derivative of `log G`. -/
def gBox (G L : List (List ℤ)) (D : ℕ) (T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun c => forceD (dy b) fun m => forceD (t2 (Alg.du b) c m G) fun g =>
    forceH (t2 (Alg.hp b) c.v m.v L) fun l =>
      forceH ((Alg.hp b).sm (2 ^ 58 : ℕ) ((Alg.hp b).sub ((Alg.hp b).sm D g.d) ((Alg.hp b).mul l g.v))) fun r =>
        hnS b T ((Alg.hp b).add ((Alg.hp b).sm D g.v) r) && hnS b T ((Alg.hp b).sub ((Alg.hp b).sm D g.v) r) && hnS b T (hadd b g.v (hc (-1)))

theorem gBox_spec {G L : List (List ℤ)} {D T : ℕ} {b : Bx} (h : gBox G L D T b = true) (hB : 0 < b.B) (hD : 0 < D) {c m z : ℝ}
    (hc : b.X.In c) (hm : b.Y.In m) (hz : b.Z.In z) : ∃ g', HasDerivAt (fun c => yT G c m) g' c ∧
      |g' - t2 Alg.re c m L / D * yT G c m| ≤ yT G c m * (1 / 2 ^ 58) ∧ 0 < yT G c m := by
  obtain ⟨g', g1, g2, g3⟩ := t2_ok (dx_ok (b := b)) (dy_ok (b := b)) G
  have l1 := t2_hp (b := b) L
  simp only [gBox, forceD_eq, forceH_eq, Bool.and_eq_true] at h
  obtain ⟨⟨a1, a2⟩, a3⟩ := h
  have kd := hp_sm (2 ^ 58 : ℕ) (hp_add (hp_sm D g2) (hp_sm (-1) (hp_mul l1 g1)))
  have b1 := hnS_spec (hp_add (hp_sm D g1) kd) a1 hB hc hm hz
  have b2 := hnS_spec (hp_add (hp_sm D g1) (hp_sm (-1) kd)) a2 hB hc hm hz
  have b3 := hnS_spec (hadd_ok g1 (hc_ok (-1))) a3 hB hc hm hz
  simp only [re_add, re_sm, re_mul] at b1 b2
  push_cast at b1 b2 b3
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨g' c m z / 2 ^ 100, (g3 c m z).div_const _, ?_, div_pos (by linarith only [b3]) (by norm_num)⟩
  unfold yT
  generalize t2 Alg.re c m G = g at *
  generalize t2 Alg.re c m L = l at *
  generalize g' c m z = d at *
  have e : d / 2 ^ 100 - l / D * (g / 2 ^ 100) = (D * d - l * g) / (D * 2 ^ 100) := by field_simp
  have key : |D * d - l * g| ≤ D * g / 2 ^ 58 := by
    rw [le_div_iff₀ (by positivity), ← abs_of_pos (a := (2 : ℝ) ^ 58) (by positivity), ← abs_mul, abs_le]
    constructor <;> linarith only [b1, b2]
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < D * 2 ^ 100), div_le_iff₀ (by positivity)]
  refine key.trans (le_of_eq ?_)
  field_simp

/-- `(2i+1)·stirA i`. -/
private def bk : List ℚ := [1 / 12, -1 / 120, 1 / 252, -1 / 240, 1 / 132, -691 / 32760, 1 / 12, -3617 / 8160]

private theorem stirA_bk {i : ℕ} (hi : i < 8) : (2 * i + 1) * stirA i = (bk.getD i 0 : ℚ) := by
  have b : ∀ j, j < 17 → j ≠ 1 → (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 17).getD j 0 : ℚ) := fun j hj h1 => by
    rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]
  have k : ∀ i < 8, (FloatLib.Numerics.bernoulliTable 17).getD (2 * i + 2) 0 / (2 * i + 2) = bk.getD i 0 := by decide +kernel
  unfold stirA
  rw [b _ (by omega) (by omega), ← k i hi]
  push_cast
  field_simp

/-- `Σ_k l_k·c^(2k)·(r^(2k+1) - p^(2k+1) - q^(2k+1))` from `k = n`. -/
private noncomputable def ls (c r p q : ℝ) : ℕ → List ℚ → ℝ
  | _, [] => 0
  | n, a :: l => a * c ^ (2 * n) * (r ^ (2 * n + 1) - p ^ (2 * n + 1) - q ^ (2 * n + 1)) + ls c r p q (n + 1) l

private theorem lam_eq (c m : ℝ) : t2 Alg.re c m lamT / lamD = ls c ((1 - m * m) / 4) ((1 + m) / 2) ((1 - m) / 2) 0 bk := by
  rw [div_eq_iff (by norm_num [lamD])]
  simp only [t2, tab, t1, lamT, lamD, re_fo, re_add, re_mul, re_c, ls, bk]
  push_cast
  ring

/-- `log G` by Stirling's series, in `c`. -/
private noncomputable def lf (r p q c : ℝ) : ℝ := ∑ i ∈ range 8, stirA i * ((c * r) ^ (2 * i + 1) - (c * p) ^ (2 * i + 1) - (c * q) ^ (2 * i + 1))

private theorem lf_der (r p q c : ℝ) : HasDerivAt (lf r p q) (ls c r p q 0 bk) c := by
  have pw : ∀ (s : ℝ) (n : ℕ), HasDerivAt (fun c : ℝ => (c * s) ^ (n + 1)) ((n + 1 : ℝ) * c ^ n * s ^ (n + 1)) c := fun s n => by
    refine (((hasDerivAt_id c).mul_const s).pow (n + 1)).congr_deriv ?_
    simp only [id, Nat.add_sub_cancel]; push_cast; ring
  have h := HasDerivAt.fun_sum (u := range 8) (A := fun i c => stirA i * ((c * r) ^ (2 * i + 1) - (c * p) ^ (2 * i + 1) - (c * q) ^ (2 * i + 1)))
    fun i _ => (((pw r (2 * i)).sub (pw p (2 * i))).sub (pw q (2 * i))).const_mul (stirA i)
  refine h.congr_deriv ?_
  have e : ∀ i ∈ range 8, stirA i * (((2 * i : ℕ) + 1 : ℝ) * c ^ (2 * i) * r ^ (2 * i + 1) - ((2 * i : ℕ) + 1 : ℝ) * c ^ (2 * i) * p ^ (2 * i + 1) -
      ((2 * i : ℕ) + 1 : ℝ) * c ^ (2 * i) * q ^ (2 * i + 1)) = (bk.getD i 0 : ℚ) * c ^ (2 * i) * (r ^ (2 * i + 1) - p ^ (2 * i + 1) - q ^ (2 * i + 1)) :=
    fun i hi => by rw [← stirA_bk (mem_range.1 hi)]; push_cast; ring
  rw [sum_congr rfl e]
  simp only [sum_range_succ, sum_range_zero, ls, bk, List.getD_cons_succ, List.getD_cons_zero]
  ring

/-- The hypothesis of `g_near` that the kernel checks. -/
def GOK' : Prop := ∀ c m : ℝ, 0 ≤ c → c ≤ 1 / 16 → -1 < m → m < 1 → ∃ g', HasDerivAt (fun c => yT gA c m) g' c ∧
  |g' - t2 Alg.re c m lamT / lamD * yT gA c m| ≤ yT gA c m * (1 / 2 ^ 58) ∧ 0 < yT gA c m

private theorem stir8 {z : ℝ} (hz : 32 ≤ z) : |stirEK 8 z| ≤ 1 / 2 ^ 70 := by
  have z0 : 0 < z := by linarith only [hz]
  refine (abs_stirEK_le (K := 8) (by norm_num) z0).trans ?_
  have hD : stirDK 8 ≤ 1 := by
    unfold stirDK
    rw [div_le_iff₀ (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 (2 * 8)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num [Nat.factorial]
  have h9 := pow_le_pow_left₀ (by norm_num) hz 15
  norm_num at h9 ⊢
  rw [div_le_iff₀ (by positivity)]
  linarith only [hD, h9]

theorem g_near (H : GOK') {a b : ℝ} (ha : 32 ≤ a) (hb : 32 ≤ b) :
    |yT gA (1 / a + 1 / b) ((b - a) / (a + b)) - Real.exp (lg a b)| ≤ 1 / 2 ^ 60 * Real.exp (lg a b) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have r0 : 0 < a + b := by positivity
  set c := 1 / a + 1 / b with hc
  set m := (b - a) / (a + b) with hm
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 1 / 16 := by
    have h1 := one_div_le_one_div_of_le (by norm_num) ha
    have h2 := one_div_le_one_div_of_le (by norm_num) hb
    linarith only [h1, h2]
  have m0 : -1 < m := by rw [hm, lt_div_iff₀ r0]; linarith only [b0]
  have m1 : m < 1 := by rw [hm, div_lt_iff₀ r0]; linarith only [a0]
  have e1 : c * ((1 - m * m) / 4) = 1 / (a + b) := by rw [hc, hm]; field_simp; ring
  have e2 : c * ((1 + m) / 2) = 1 / a := by rw [hc, hm]; field_simp; ring
  have e3 : c * ((1 - m) / 2) = 1 / b := by rw [hc, hm]; field_simp; ring
  choose! g' h1 h2 h3 using fun t => H t m
  have k := (convex_Icc (0 : ℝ) c).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / 2 ^ 58)
    (f := fun t => Real.log (yT gA t m) - lf ((1 - m * m) / 4) ((1 + m) / 2) ((1 - m) / 2) t)
    (f' := fun t => g' t / yT gA t m - ls t ((1 - m * m) / 4) ((1 + m) / 2) ((1 - m) / 2) 0 bk)
    (fun t (ht : t ∈ Set.Icc 0 c) => (((h1 t ht.1 (ht.2.trans c1) m0 m1).log (h3 t ht.1 (ht.2.trans c1) m0 m1).ne').sub (lf_der _ _ _ t)).hasDerivWithinAt)
    (fun t (ht : t ∈ Set.Icc 0 c) => by
      have p := h3 t ht.1 (ht.2.trans c1) m0 m1
      have q := h2 t ht.1 (ht.2.trans c1) m0 m1
      rw [lam_eq] at q
      rw [Real.norm_eq_abs]
      refine le_of_mul_le_mul_right ?_ p
      rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, div_mul_cancel₀ _ p.ne']
      linarith only [q])
    (Set.left_mem_Icc.2 c0.le) (Set.right_mem_Icc.2 c0.le)
  have z1 : yT gA 0 m = 1 := by
    have : gA = [2 ^ 100] :: gA.tail := by decide +kernel
    rw [yT, this, t2]
    generalize gA.tail = l
    cases l with
    | nil => simp only [tab, t1, re_c]; norm_num
    | cons x l => simp only [tab, t1, re_c, re_fo, re_add, re_mul]; norm_num
  have z2 : lf ((1 - m * m) / 4) ((1 + m) / 2) ((1 - m) / 2) 0 = 0 := by
    unfold lf; exact sum_eq_zero fun i _ => by simp
  rw [z1, z2, Real.log_one, sub_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos c0] at k
  have el : lg a b = lf ((1 - m * m) / 4) ((1 + m) / 2) ((1 - m) / 2) c + (stirEK 8 (a + b) - stirEK 8 a - stirEK 8 b) := by
    have s : ∀ z : ℝ, lnG z = (∑ i ∈ range 8, stirA i * (1 / z) ^ (2 * i + 1)) + stirEK 8 z := fun z => by
      unfold stirEK lnG stirCorrK
      have : ∀ i ∈ range 8, stirA i * (1 / z) ^ (2 * i + 1) = stirA i / z ^ (2 * i + 1) := fun i _ => by rw [one_div, inv_pow]; rfl
      rw [sum_congr rfl this]; ring
    unfold lg lf
    rw [s, s a, s b, e1, e2, e3]
    simp only [mul_sub, sum_sub_distrib]; ring
  have s1 := abs_le.1 (stir8 (z := a + b) (by linarith only [ha, hb]))
  have s2 := abs_le.1 (stir8 ha)
  have s3 := abs_le.1 (stir8 hb)
  have k' := abs_le.1 (k.trans (mul_le_mul_of_nonneg_left c1 (by norm_num)))
  have gp := h3 c c0.le c1 m0 m1
  have d : |Real.log (yT gA c m) - lg a b| ≤ 1 / 2 ^ 61 := by
    rw [el, abs_le]
    norm_num at s1 s2 s3 k' ⊢
    constructor <;> linarith only [s1, s2, s3, k']
  have h := Real.abs_exp_sub_one_le (d.trans (by norm_num))
  have e : yT gA c m = Real.exp (lg a b) * Real.exp (Real.log (yT gA c m) - lg a b) := by
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log gp]
  have e' : yT gA c m - Real.exp (lg a b) = Real.exp (lg a b) * (Real.exp (Real.log (yT gA c m) - lg a b) - 1) := by
    rw [mul_sub, mul_one, ← e]
  rw [e', abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h.trans (by linarith only [d])) (Real.exp_pos _).le

theorem lnG_bd {z : ℝ} (hz : 32 ≤ z) : |lnG z| ≤ 1 / 300 := by
  have z0 : 0 < z := by linarith only [hz]
  have hD : stirDK 2 ≤ 1 := by
    unfold stirDK
    rw [div_le_iff₀ (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 (2 * 2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num [Nat.factorial]
  have h3 := pow_le_pow_left₀ (by norm_num) hz 3
  have e : |stirEK 2 z| ≤ 1 / 32768 := by
    refine (abs_stirEK_le (K := 2) (by norm_num) z0).trans ?_
    norm_num at h3 ⊢
    rw [div_le_iff₀ (by positivity)]
    linarith only [hD, h3]
  have s : lnG z = stirA 0 / z + stirA 1 / z ^ 3 + stirEK 2 z := by
    unfold stirEK lnG stirCorrK
    simp only [sum_range_succ, sum_range_zero]; ring
  have a0 : stirA 0 = 1 / 12 := by have := stirA_bk (i := 0) (by norm_num); norm_num [bk] at this; linarith only [this]
  have a1 : stirA 1 = -(1 / 360) := by have := stirA_bk (i := 1) (by norm_num); norm_num [bk] at this; linarith only [this]
  have i1 : 1 / z ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) hz
  have i3 : 1 / z ^ 3 ≤ 1 / 32768 := one_div_le_one_div_of_le (by norm_num) (by norm_num at h3; exact h3)
  have p1 : 0 < 1 / z := by positivity
  have p3 : 0 < 1 / z ^ 3 := by positivity
  rw [s, a0, a1, show 1 / 12 / z = 1 / 12 * (1 / z) by ring, show -(1 / 360) / z ^ 3 = -(1 / 360) * (1 / z ^ 3) by ring]
  obtain ⟨e1, e2⟩ := abs_le.1 e
  rw [abs_le]; constructor <;> linarith only [i1, i3, p1, p3, e1, e2]

theorem g_low {a b : ℝ} (ha : 32 ≤ a) (hb : 32 ≤ b) : 99 / 100 ≤ Real.exp (lg a b) := by
  have h1 := abs_le.1 (lnG_bd ha)
  have h2 := abs_le.1 (lnG_bd hb)
  have h3 := abs_le.1 (lnG_bd (z := a + b) (by linarith only [ha, hb]))
  have := Real.add_one_le_exp (lg a b)
  unfold lg at this ⊢
  linarith only [h1.2, h2.2, h3.1, this]

end Mathri.Special.BetaincReg.F64
