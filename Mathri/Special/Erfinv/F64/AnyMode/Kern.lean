/-
The kernels of `erfinv` and `erfcinv` in the caller's mode: the center with its heads apart, and
the tail from a `σ` in two words.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.F64.Mode
public import Mathri.F64.Split
import Mathri.F64.Word
import Mathri.Erf.F32.Poly

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.NoFma (hi)
open Mathri.Exp10m1 (hornerM hornerE hornerB hornerR hornerM_err hornerBE_le hornerR_le
  hornerE_nonneg)
open Mathri.Erf (dq isFinW decodes_dq forall₂_dq hornerR_eq_pv)

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- The center in the mode `m`. -/
noncomputable def cenM (m : Mode) (Z : List ℕ) (t : Binary64) : Binary64 :=
  let w := sub64M m (mul64M m t t) (f64w 0x3fc0000000000000)
  let p := hornerM m w (Z.drop 1)
  let th := hi t 27
  let z := f64w (Z.getD 0 0 / 2 ^ 27 * 2 ^ 27)
  add64M m (mul64M m th z)
    (add64M m (mul64M m (sub64M m t th) z)
      (add64M m (mul64M m t (sub64M m (f64w (Z.getD 0 0)) z)) (mul64M m t (mul64M m w p))))

/-- `c₀ + v·(c₁ + …)` in the mode `m`. -/
noncomputable def polyKm (m : Mode) (v : Binary64) (w0 : ℕ) (ws : List ℕ) : Binary64 :=
  add64M m (f64w w0) (mul64M m v (hornerM m v ws))

/-! ## The polynomial -/

private theorem hu2 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]

private theorem hη : 2 * η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num,
    show η = 2 ^ (-1075 : ℤ) from rfl, ← zpow_one_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big100 : (100000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num

theorem polyKm_spec (m : Mode) {v : Binary64} {r : ℚ} {w0 : ℕ} {ws : List ℕ}
    (h : wordsOK w0 ws = true) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (fv : Fin64 v) (hv : |val v| ≤ r) :
    Fin64 (polyKm m v w0 ws) ∧ ∀ y B : ℝ, |pv (dq w0 :: ws.map dq) (val v) - y| ≤ B →
      |val (polyKm m v w0 ws) - y| ≤ 1 / 2 ^ 52 * (|y| + (B + polyEm r (ws.map dq))) +
        1 / 2 ^ 1000 + (B + polyEm r (ws.map dq)) := by
  simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h0b⟩, hws⟩, hl⟩, h8⟩ := h
  obtain ⟨f0, v0⟩ := of_decodes (decodes_dq h0)
  have h8' : ∀ c ∈ ws.map dq, |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne : ws.map dq ≠ [] := by
    intro e; rw [List.map_eq_nil_iff] at e; rw [e] at hl; exact absurd hl (by simp)
  obtain ⟨fT, eT⟩ := hornerM_err m hr0 hr fv hv (forall₂_dq hws) h8' hne
  have hB := hornerR_le hr0 hv (ws.map dq)
  obtain ⟨hB16, hE1⟩ := hornerBE_le r hr0 hr _ h8'
  have hB16' : (hornerB r (ws.map dq) : ℝ) ≤ 16 := by exact_mod_cast hB16
  have hE1' : (hornerE r (ws.map dq) : ℝ) ≤ 1 := by exact_mod_cast hE1
  unfold polyKm
  set T := hornerM m v ws
  set cs := ws.map dq
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hr; push_cast at this; exact this
  have hT : |val T| ≤ hornerB r cs + hornerE r cs := by
    have := abs_sub_abs_le_abs_sub (val T) (hornerR (val v) cs); linarith only [this, eT, hB]
  have hvT : |val v * val T| ≤ r * (hornerB r cs + hornerE r cs) := by
    rw [abs_mul]; exact mul_le_mul hv hT (abs_nonneg _) hr0'
  have hvT' : |val v * val T| ≤ 9 := by
    refine hvT.trans ?_
    have := mul_le_mul hr' (show (hornerB r cs : ℝ) + hornerE r cs ≤ 17 by
      linarith only [hB16', hE1']) (le_trans (abs_nonneg _) hT) (by norm_num)
    linarith only [this]
  have big := big100
  obtain ⟨fm, em⟩ := mulM_err m fv fT (hvT'.trans (le_trans (by norm_num) big))
  change Fin64 (mul64M m v T) at fm
  change |val (mul64M m v T) - val v * val T| ≤ _ at em
  rw [hu2] at em
  set p := mul64M m v T
  have h0b' : |val (f64w w0)| ≤ 100 := by
    rw [show val (f64w w0) = dq w0 from v0]
    have := (Rat.cast_le (K := ℝ)).2 h0b; push_cast at this; exact this
  have hp' : |val p| ≤ 10 := by
    have := abs_sub_abs_le_abs_sub (val p) (val v * val T)
    have t := mul_le_mul_of_nonneg_left hvT' (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have e : 1 / 2 ^ 52 * (9 : ℝ) + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [this, em, t, e, hη, hvT']
  obtain ⟨fa, ea⟩ := addM_err m f0 fm (by
    have := abs_add_le (val (f64w w0)) (val p)
    linarith only [this, h0b', hp', big])
  change Fin64 (add64M m (f64w w0) p) at fa
  change |val (add64M m (f64w w0) p) - (val (f64w w0) + val p)| ≤ _ at ea
  rw [hu2] at ea
  refine ⟨fa, fun y B hy => ?_⟩
  have hsum : |val (f64w w0) + val p - y| ≤ B + (r * hornerE r cs +
      r * (hornerB r cs + hornerE r cs) / 2 ^ 52 + 1 / 2 ^ 1000) := by
    have e : val (f64w w0) + val p - y = (pv (dq w0 :: cs) (val v) - y) +
        (val p - val v * val T) + val v * (val T - hornerR (val v) cs) := by
      rw [show val (f64w w0) = dq w0 from v0, pv_cons, hornerR_eq_pv]; ring
    have h1 : |val v * (val T - hornerR (val v) cs)| ≤ r * hornerE r cs := by
      rw [abs_mul]; exact mul_le_mul hv eT (abs_nonneg _) hr0'
    have h2 := mul_le_mul_of_nonneg_left hvT (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    rw [e]
    have a1 := abs_add_le ((pv (dq w0 :: cs) (val v) - y) + (val p - val v * val T))
      (val v * (val T - hornerR (val v) cs))
    have a2 := abs_add_le (pv (dq w0 :: cs) (val v) - y) (val p - val v * val T)
    have e3 : (1 : ℝ) / 2 ^ 52 * (r * (hornerB r cs + hornerE r cs)) =
        r * (hornerB r cs + hornerE r cs) / 2 ^ 52 := by ring
    linarith only [a1, a2, h1, h2, hy, em, hη, e3]
  have hPm : (polyEm r cs : ℝ) = r * hornerE r cs +
      r * (hornerB r cs + hornerE r cs) / 2 ^ 52 + 1 / 2 ^ 900 := by
    unfold polyEm; push_cast; ring
  have hgap : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  have hs' : |val (f64w w0) + val p - y| + 1 / 2 ^ 1000 ≤ B + polyEm r cs := by
    linarith only [hsum, hPm, hgap]
  have t00 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  have hs : |val (f64w w0) + val p - y| ≤ B + polyEm r cs := by linarith only [hs', t00]
  have hz : |val (f64w w0) + val p| ≤ |y| + (B + polyEm r cs) := by
    have := abs_sub_abs_le_abs_sub (val (f64w w0) + val p) y
    linarith only [this, hs]
  have h4 := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
  have h5 := abs_sub_le (val (add64M m (f64w w0) p)) (val (f64w w0) + val p) y
  linarith only [h4, h5, ea, hη, hs]

/-! ## The tail -/

/-- `erfc⁻¹` from `σ ≈ sh + sl`, in the mode `m`. -/
noncomputable def tailRm (m : Mode) (T : List (BitVec 64)) (i : ℕ) (sh sl : Binary64) : Binary64 :=
  polyKm m (add64M m (sub64M m (mul64M m sh (f64w (tw T i 0))) (f64w (tw T i 1)))
    (mul64M m sl (f64w (tw T i 0)))) (tw T i 2) (rowW T i)

/-- **The tail** on a row checked by `rowOK` and `rowOKm`. -/
theorem tailRm_spec (m : Mode) {T : List (BitVec 64)} {i : ℕ} {e : TCell} (h : rowOK T i e = true)
    (hA : e.okA = true) {δ K : ℚ} (hm : rowOKm T i e δ K = true) (hK0 : 0 ≤ K) (hK : K ≤ 4)
    {sh sl : Binary64} (fs : Fin64 sh) (fl : Fin64 sl) (hs0 : 1 / 2 ≤ val sh) (hs1 : val sh < 1024)
    (hl : |val sl| ≤ val sh / 2 ^ 50) (hi : |val sh / rκ i - rC i| ≤ 1 / 8) {σ : ℝ}
    (hσ : |σ - (val sh + val sl)| / rκ i + 2 / 2 ^ 54 ≤ δ) (hδ : (δ : ℝ) ≤ 1 / 2 ^ 45) :
    Fin64 (tailRm m T i sh sl) ∧ 2 / 5 ≤ erfcInv (Real.exp (-σ)) ∧
      |val (tailRm m T i sh sl) - erfcInv (Real.exp (-σ))| ≤
        (2 + K * (1 + 1 / 2 ^ 40)) / 2 ^ 53 * erfcInv (Real.exp (-σ)) + 1 / 2 ^ 900 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hq⟩, hC⟩, hw⟩, hκi⟩, hCr⟩, hr4⟩, hC5⟩, hlo⟩, hE0⟩, -⟩ := h
  have hB := hm
  simp only [rowOKm, decide_eq_true_eq] at hB
  have hD' := hD
  simp only [TCell.okD, Bool.and_eq_true, decide_eq_true_eq] at hD'
  have hκ0 : 0 < e.κ := hD'.1.1.1.1.1.1.1
  have hr0 : 0 < e.r := hD'.1.1.1.1.1.1.2
  obtain ⟨fq, vq⟩ := of_decodes hq
  obtain ⟨fC, vC⟩ := of_decodes hC
  set cs := dq (tw T i 2) :: (rowW T i).map dq with hcs
  set E : ℚ := 4 * (e.a + (e.b + 5 * e.L)) with hEd
  have hκ : (0 : ℝ) < e.κ := by exact_mod_cast hκ0
  have hκ4 : (1 : ℝ) / 4 ≤ e.κ := by
    rw [hκi]; unfold rκ; push_cast
    have : (1 : ℝ) ≤ 2 ^ (i / 8) := one_le_pow₀ (by norm_num)
    linarith only [this]
  have hr0' : (0 : ℝ) < e.r := by exact_mod_cast hr0
  have hr4' : (e.r : ℝ) ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hr4; push_cast at this; exact this
  have hC5' : (e.C : ℝ) ≤ 5 := by exact_mod_cast hC5
  have hCr' : |(e.C : ℝ) - rC i| + 1 / 2 ^ 40 ≤ e.r - 1 / 8 := by
    have := (Rat.cast_le (K := ℝ)).2 hCr; push_cast at this; exact this
  have big := big100
  -- the exact scaling
  have vq' : val (f64w (tw T i 0)) = 2 ^ (2 - ((i / 8 : ℕ) : ℤ)) := by
    rw [vq, hκi]; unfold rκ
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; push_cast; field_simp; norm_num
  have hqv : val (f64w (tw T i 0)) = 1 / e.κ := by rw [vq]; push_cast; rfl
  have hq0 : 0 < val (f64w (tw T i 0)) := by rw [hqv]; positivity
  have hq4 : val (f64w (tw T i 0)) ≤ 4 := by
    rw [hqv, div_le_iff₀ hκ]; linarith only [hκ4]
  have hi8 : ((i / 8 : ℕ) : ℤ) ≤ 12 := by
    by_contra hge
    push Not at hge
    have h1 : (2 : ℝ) ^ 13 ≤ 2 ^ (i / 8) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : val sh / rκ i < 1 := by
      rw [div_lt_one (by rw [← hκi]; exact hκ)]
      unfold rκ; push_cast; norm_num at h1 ⊢; linarith only [h1, hs1]
    have h3 := (abs_le.1 hi).1
    have h4 : (2 : ℝ) ≤ rC i := by
      have : (0 : ℝ) ≤ ((i % 8 : ℕ) : ℝ) := Nat.cast_nonneg _
      unfold rC; push_cast; linarith only [this]
    linarith only [h2, h3, h4]
  have hsm : |val sh * val (f64w (tw T i 0))| ≤ 4096 := by
    rw [abs_mul, abs_of_pos (by linarith only [hs0]), abs_of_pos hq0]
    have := mul_le_mul hs1.le hq4 hq0.le (by norm_num)
    linarith only [this]
  have hg : OnGrid (val sh * val (f64w (tw T i 0))) := by
    rw [vq']
    exact onGrid_scale (onGrid_val fs) (by rw [abs_of_pos (by linarith only [hs0])]; exact hs0) _ (by omega)
  obtain ⟨fa, va⟩ := mulM_exact m fs fq (hsm.trans (le_trans (by norm_num) big)) hg
  change Fin64 (mul64M m sh (f64w (tw T i 0))) at fa
  change val (mul64M m sh (f64w (tw T i 0))) = _ at va
  set a := mul64M m sh (f64w (tw T i 0))
  have va' : val a = val sh / e.κ := by rw [va, hqv]; ring
  rw [← hκi] at hi hσ
  -- `b = a - C`
  have hm1 : |val sh / e.κ - e.C| ≤ e.r - 1 / 2 ^ 40 := by
    have := abs_sub_le (val sh / e.κ) (rC i) e.C
    have b := abs_sub_comm (rC i : ℝ) e.C
    linarith only [this, b, hi, hCr']
  have vC' : val (f64w (tw T i 1)) = e.C := vC
  have hr14 : (e.r : ℝ) - 1 / 2 ^ 40 ≤ 1 / 4 := by
    linarith only [hr4', show (0 : ℝ) ≤ 1 / 2 ^ 40 by positivity]
  have hab : |val a - val (f64w (tw T i 1))| ≤ 1 / 4 := by
    rw [va', vC']; exact hm1.trans hr14
  have big' : (1 : ℝ) / 4 ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) big
  obtain ⟨fb, eb⟩ := subM_err m fa fC (hab.trans big')
  change Fin64 (sub64M m a (f64w (tw T i 1))) at fb
  change |val (sub64M m a (f64w (tw T i 1))) - (val a - val (f64w (tw T i 1)))| ≤ _ at eb
  set b := sub64M m a (f64w (tw T i 1))
  rw [hu2, va', vC'] at eb
  have hη' : 2 * η ≤ 1 / 2 ^ 1000 := hη
  have eb' : |val b - (val sh / e.κ - e.C)| ≤ 1 / 2 ^ 52 * (e.r - 1 / 2 ^ 40) + 1 / 2 ^ 1000 :=
    eb.trans (add_le_add (mul_le_mul_of_nonneg_left hm1 (by positivity)) hη')
  -- `c = sl/κ`
  have hlq : |val sl * val (f64w (tw T i 0))| ≤ 1 / 2 ^ 47 := by
    rw [abs_mul, abs_of_pos hq0, hqv]
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
    have h1 : val sh / e.κ ≤ 6 := by
      have := (abs_le.1 hm1).2
      linarith only [this, hC5', hr4', show (0 : ℝ) ≤ 1 / 2 ^ 40 by positivity]
    have e1 : val sh / 2 ^ 50 * (1 / e.κ) = val sh / e.κ * (1 / 2 ^ 50) := by ring
    rw [e1]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by norm_num)
  obtain ⟨fc, ec⟩ := mulM_err m fl fq (hlq.trans (le_trans (by norm_num) big))
  change Fin64 (mul64M m sl (f64w (tw T i 0))) at fc
  change |val (mul64M m sl (f64w (tw T i 0))) - val sl * val (f64w (tw T i 0))| ≤ _ at ec
  set c := mul64M m sl (f64w (tw T i 0))
  have ec0 : val sl * val (f64w (tw T i 0)) = val sl / e.κ := by rw [hqv]; ring
  rw [hu2, ec0] at ec
  rw [ec0] at hlq
  have ec' : |val c - val sl / e.κ| ≤ 1 / 2 ^ 98 := by
    refine ec.trans ((add_le_add (mul_le_mul_of_nonneg_left hlq (by positivity)) hη').trans ?_)
    norm_num
  have hcb : |val c| ≤ 1 / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub (val c) (val sl / e.κ)
    have e1 : (1 : ℝ) / 2 ^ 98 + 1 / 2 ^ 47 ≤ 1 / 2 ^ 46 := by norm_num
    linarith only [this, ec', hlq, e1]
  -- `v = b + c`
  have hbb : |val b| ≤ 1 / 3 := by
    have h1 := abs_sub_abs_le_abs_sub (val b) (val sh / e.κ - e.C)
    have h2 := mul_le_mul_of_nonneg_left hr14 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have e1 : (1 : ℝ) / 2 ^ 52 * (1 / 4) + 1 / 2 ^ 1000 + 1 / 4 ≤ 1 / 3 := by norm_num
    linarith only [h1, h2, e1, eb', hm1, hr14]
  have hbc : |val b + val c| ≤ 1 / 2 := by
    have := abs_add_le (val b) (val c)
    have e1 : (1 : ℝ) / 3 + 1 / 2 ^ 46 ≤ 1 / 2 := by norm_num
    linarith only [this, hbb, hcb, e1]
  obtain ⟨fv, ev⟩ := addM_err m fb fc (hbc.trans (le_trans (by norm_num) big))
  change Fin64 (add64M m b c) at fv
  change |val (add64M m b c) - (val b + val c)| ≤ _ at ev
  set v := add64M m b c with hvd
  rw [hu2] at ev
  have hbc' : |val b + val c| ≤ e.r - 1 / 2 ^ 41 := by
    have h1 := abs_add_le (val b) (val c)
    have h2 := abs_sub_abs_le_abs_sub (val b) (val sh / e.κ - e.C)
    have h3 := mul_le_mul_of_nonneg_left hr14 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have e1 : (1 : ℝ) / 2 ^ 52 * (1 / 4) + 1 / 2 ^ 1000 + 1 / 2 ^ 46 + 1 / 2 ^ 41 ≤ 1 / 2 ^ 40 := by
      norm_num
    linarith only [h1, h2, h3, e1, hm1, eb', hcb]
  have hvb : |val v - (val b + val c)| ≤ 1 / 2 ^ 52 * (e.r - 1 / 2 ^ 41) + 1 / 2 ^ 1000 :=
    ev.trans (add_le_add (mul_le_mul_of_nonneg_left hbc' (by positivity)) hη')
  -- the exact point `v'` of `σ`
  set v' := σ / e.κ - e.C with hv'
  have hds : |v' - (val sh / e.κ + val sl / e.κ - e.C)| = |σ - (val sh + val sl)| / e.κ := by
    have e1 : v' - (val sh / e.κ + val sl / e.κ - e.C) = (σ - (val sh + val sl)) / e.κ := by
      rw [hv']; ring
    rw [e1, abs_div, abs_of_pos hκ]
  have hdv : |v' - val v| ≤ δ := by
    have a1 := abs_sub_le v' (val sh / e.κ + val sl / e.κ - e.C) (val v)
    have a2 : |val sh / e.κ + val sl / e.κ - e.C - val v| ≤ 2 / 2 ^ 54 := by
      rw [abs_sub_comm]
      have e1 : val v - (val sh / e.κ + val sl / e.κ - e.C) =
          (val v - (val b + val c)) + (val b - (val sh / e.κ - e.C)) + (val c - val sl / e.κ) := by
        ring
      rw [e1]
      refine (abs_add_three _ _ _).trans ?_
      -- the slack of `r - 2^-41` pays for the small terms
      have h5 : (1 : ℝ) / 2 ^ 52 * (e.r - 1 / 2 ^ 41) + 1 / 2 ^ 1000 +
          (1 / 2 ^ 52 * (e.r - 1 / 2 ^ 40) + 1 / 2 ^ 1000) + 1 / 2 ^ 98 ≤ 2 / 2 ^ 54 := by
        have e3 : (1 : ℝ) / 2 ^ 52 * (1 / 4 - 1 / 2 ^ 41) + 1 / 2 ^ 1000 +
            (1 / 2 ^ 52 * (1 / 4 - 1 / 2 ^ 40) + 1 / 2 ^ 1000) + 1 / 2 ^ 98 ≤ 2 / 2 ^ 54 := by
          norm_num
        have h6 := mul_le_mul_of_nonneg_left (sub_le_sub_right hr4' (1 / 2 ^ 41 : ℝ))
          (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
        have h7 := mul_le_mul_of_nonneg_left (sub_le_sub_right hr4' (1 / 2 ^ 40 : ℝ))
          (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
        linarith only [e3, h6, h7]
      linarith only [h5, hvb, eb', ec']
    linarith only [a1, a2, hds, hσ]
  have hvr : |val v| ≤ e.r := by
    have h1 := abs_sub_abs_le_abs_sub (val v) (val b + val c)
    have h2 := mul_le_mul_of_nonneg_left
      (show (e.r : ℝ) - 1 / 2 ^ 41 ≤ 1 / 4 by
        linarith only [hr4', show (0 : ℝ) ≤ 1 / 2 ^ 41 by positivity])
      (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have e1 : (1 : ℝ) / 2 ^ 52 * (1 / 4) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [h1, h2, e1, hvb, hbc']
  have hvr' : |v'| ≤ e.r := by
    have a1 := abs_sub_abs_le_abs_sub v' (val sh / e.κ + val sl / e.κ - e.C)
    have a2 := abs_add_le (val sh / e.κ - e.C) (val sl / e.κ)
    have a3 : val sh / e.κ + val sl / e.κ - e.C = val sh / e.κ - e.C + val sl / e.κ := by ring
    rw [a3] at a1 hds
    have a4 : |σ - (val sh + val sl)| / e.κ ≤ 1 / 2 ^ 45 := by
      linarith only [hσ, hδ, show (0 : ℝ) ≤ 2 / 2 ^ 54 by positivity]
    have e1 : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 45 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [a1, a2, a4, hds, hm1, hlq, e1]
  have hsv : (e.κ : ℝ) * (e.C + v') = σ := by rw [hv']; field_simp; ring
  have hcell := TCell.spec hD hA hvr'
  have hE4 : 4 * ((e.a + (e.b + 5 * e.L) : ℚ) : ℝ) = E := by rw [hEd]; push_cast; ring
  rw [hsv, hE4] at hcell
  set y := erfcInv (Real.exp (-σ)) with hy
  -- the polynomials
  have h1 : |pv e.P (val v) - pv cs (val v)| ≤ pabs (padd e.P (psmul (-1) cs)) e.r := by
    have := abs_pv_le hvr (padd e.P (psmul (-1) cs))
    rw [pv_padd, pv_psmul] at this
    rwa [show ((-1 : ℚ) : ℝ) * pv cs (val v) = -pv cs (val v) by push_cast; ring,
      ← sub_eq_add_neg] at this
  have hpl : (0 : ℝ) ≤ plip e.P e.r := by exact_mod_cast plip_nonneg hr0.le e.P
  have h2 := (abs_pv_sub_le hvr' hvr e.P).trans (mul_le_mul_of_nonneg_left hdv hpl)
  have h3 : |pv cs (val v) - y| ≤ E + pabs (padd e.P (psmul (-1) cs)) e.r + plip e.P e.r * δ := by
    have a := abs_sub_le (pv cs (val v)) (pv e.P (val v)) y
    have b := abs_sub_le (pv e.P (val v)) (pv e.P v') y
    have a1 := abs_sub_comm (pv cs (val v)) (pv e.P (val v))
    have b1 := abs_sub_comm (pv e.P (val v)) (pv e.P v')
    linarith only [a, b, a1, b1, h1, h2, hcell]
  have hwk : wordsOK (tw T i 2) (rowW T i) = true := hw
  obtain ⟨fp, ep⟩ := polyKm_spec m hwk hr0.le (hr4.trans (by norm_num)) fv hvr
  have h4 := ep y _ h3
  have hylo : (plow e.P e.r : ℝ) - E ≤ y := by
    have := plow_le hvr' e.P
    have a := (abs_le.1 hcell).2
    linarith only [this, a]
  have hlo' : (2 : ℝ) / 5 + E ≤ plow e.P e.r := by
    have := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at this; exact this
  have hy25 : 2 / 5 ≤ y := by linarith only [hylo, hlo']
  refine ⟨fp, hy25, ?_⟩
  have hBr := (Rat.cast_le (K := ℝ)).2 hB
  push_cast at hBr
  have htot : (E : ℝ) + pabs (padd e.P (psmul (-1) cs)) e.r + plip e.P e.r * δ +
      polyEm e.r ((rowW T i).map dq) ≤ K / 2 ^ 53 * y := by
    refine le_trans hBr (mul_le_mul_of_nonneg_left hylo ?_)
    have : (0 : ℝ) ≤ K := by exact_mod_cast hK0
    positivity
  have hK' : (K : ℝ) ≤ 4 := by exact_mod_cast hK
  have hK0' : (0 : ℝ) ≤ K := by exact_mod_cast hK0
  have hy0 : 0 ≤ y := by linarith only [hy25]
  rw [abs_of_nonneg hy0] at h4
  change |val (tailRm m T i sh sl) - y| ≤ _ at h4
  set X := (E : ℝ) + pabs (padd e.P (psmul (-1) cs)) e.r + plip e.P e.r * δ +
      polyEm e.r ((rowW T i).map dq) with hX
  have e0 : (E : ℝ) + pabs (padd e.P (psmul (-1) cs)) e.r + plip e.P e.r * δ +
      polyEm e.r ((rowW T i).map dq) = X := rfl
  have h5 : |val (tailRm m T i sh sl) - y| ≤ 1 / 2 ^ 52 * (y + X) + 1 / 2 ^ 1000 + X := by
    rw [hX]; convert h4 using 2
  have h6 : (1 + 1 / 2 ^ 52) * X ≤ (1 + 1 / 2 ^ 52) * (K / 2 ^ 53 * y) :=
    mul_le_mul_of_nonneg_left htot (by positivity)
  have h7 : (1 + 1 / 2 ^ 52) * (K / 2 ^ 53 * y) ≤ (1 + 1 / 2 ^ 40) * (K / 2 ^ 53 * y) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have e1 : (2 + K * (1 + 1 / 2 ^ 40)) / 2 ^ 53 * y =
      1 / 2 ^ 52 * y + (1 + 1 / 2 ^ 40) * (K / 2 ^ 53 * y) := by ring
  have e2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  rw [e1]
  linarith only [h5, h6, h7, e2]

end Mathri.Special.Erfinv.F64.AnyMode
