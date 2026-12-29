/-
`|n| - k²` with the sign and the scale of `n`, the numerator of `P² = 1 - k²/n` (`cNm_ok`).
-/
module

public import Mathri.Special.CompEllint3.F64.Word
public import Mathri.Special.CompEllint3.F64.Diff
import Mathri.Special.F64.EllInit
import Mathri.Special.F64.EllMain
import Mathri.Special.F64.RootScale
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.RootFaithful (onGrid_scale_down onGrid_scale_up)

set_option exponentiation.threshold 2000

variable {k l e X Y : ℝ} {n n' : ℕ} {p : Pair}

/-- A pair near another real. -/
theorem wp_to (h : Wp k l n p X) (Y0 : 0 < Y) (d : |X - Y| ≤ e / 2 ^ 100 * Y) (he : e ≤ 2 ^ 20) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 40) (hl : l ≤ 2 ^ 9) (l0 : 0 ≤ l)
    (y0 : 1 / 2 ^ n' ≤ Y) (y1 : Y ≤ 2 ^ n') : Wp (k + e + 1) (l + 1 / 2 ^ 10) n' p Y := by
  have aY := abs_of_pos Y0
  have d' := d.trans (mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; norm_num at he ⊢; exact he : e / 2 ^ 100 ≤ 1 / 2 ^ 80) Y0.le)
  have aX : |X| ≤ (1 + 1 / 2 ^ 80) * Y := by
    have := abs_sub_abs_le_abs_sub X Y; rw [aY] at this; linarith only [this, d']
  refine ⟨h.fh, h.fl, .inr (by rw [aY]; exact y0), by rw [aY]; exact y1, ?_, ?_⟩
  · refine h.ln.trans ?_
    have a := mul_le_mul_of_nonneg_left aX (by positivity : 0 ≤ l / 2 ^ 53)
    have b := mul_le_mul_of_nonneg_right hl Y0.le
    rw [aY]; norm_num at a b ⊢; linarith only [a, b, Y0]
  · rw [show val p.1 + val p.2 - Y = (val p.1 + val p.2 - X) + (X - Y) by ring, aY]
    refine (abs_add_le _ _).trans ?_
    have a := h.err.trans (mul_le_mul_of_nonneg_left aX (by positivity : 0 ≤ k / 2 ^ 100))
    have b := mul_le_mul_of_nonneg_right hk Y0.le
    norm_num at a b d ⊢; linarith only [a, b, d, Y0]

/-- `k²` in two doubles, exactly. -/
theorem msq_ok (b : Bool) {k : Binary64} (fk : Fin64 k) (hk : 1 / 2 ^ 90 ≤ val k) (k1 : val k < 1) :
    Fin64 (pSqD b k).1 ∧ Fin64 (pSqD b k).2 ∧ val (pSqD b k).1 + val (pSqD b k).2 = val k ^ 2 ∧ val (pSqD b k).1 ≤ val k ∧
      ∃ E : ℤ, -181 ≤ E ∧ (2 : ℝ) ^ E ≤ val (pSqD b k).1 ∧ (2 : ℝ) ^ E ≤ val k ^ 2 ∧ |val (pSqD b k).2| ≤ 2 ^ (E - 53) := by
  have k0 : 0 < val k := lt_of_lt_of_le (by positivity) hk
  have ak := abs_of_pos k0
  have z1 : (1 : ℝ) ≤ 2 ^ (400 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have z2 : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have z3 : (2 : ℝ) ^ (-480 : ℤ) ≤ 1 / 2 ^ 90 := by
    rw [show (1 : ℝ) / 2 ^ 90 = 2 ^ (-90 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f1, f2, e⟩ := mulE_exact b fk fk (by rw [ak]; exact z3.trans hk) (by rw [ak]; linarith only [k1, z2]) (by rw [ak]; exact z3.trans hk)
    (by rw [ak]; linarith only [k1, z1])
  have kk : 0 < val k * val k := mul_pos k0 k0
  have v1 := mul_val f1
  have g1 := Int.zpow_log_le_self (b := 2) (by norm_num) kk
  have g2 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (val k * val k)
  push_cast at g1 g2
  have E0 : -181 ≤ Int.log 2 (val k * val k) := by
    have : (2 : ℝ) ^ (-180 : ℤ) ≤ val k * val k := by
      have := mul_le_mul hk hk (by positivity) k0.le
      norm_num at this ⊢; linarith only [this]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (this.trans_lt g2)
    omega
  obtain ⟨n1, -⟩ := round_near (val k * val k) (Int.log 2 (val k * val k)) (by omega) (by rw [abs_of_pos kk]; exact g1) (by rw [abs_of_pos kk]; exact g2)
  rw [← v1] at n1
  refine ⟨f1, f2, by change val (k * k) + val (mulE b k k (k * k)) = _; rw [e]; ring, ?_, Int.log 2 (val k * val k), E0, ?_, by rw [sq]; exact g1, ?_⟩
  · change val (k * k) ≤ _
    rw [v1]
    have := Model.roundAt_mono fmt (show val k * val k ≤ val k by have := mul_le_mul_of_nonneg_left k1.le k0.le; linarith only [this])
    rwa [roundAt_of_onGrid (onGrid_val fk)] at this
  · change _ ≤ val (k * k)
    rw [v1]
    have g : OnGrid ((2 : ℝ) ^ Int.log 2 (val k * val k)) := ⟨1, Int.log 2 (val k * val k), by simp, by norm_num, by omega⟩
    have := Model.roundAt_mono fmt g1
    rwa [roundAt_of_onGrid g] at this
  · change |val (mulE b k k (k * k))| ≤ _
    rw [e, abs_sub_comm]; exact n1

/-- A product by a signed power of two, exactly. -/
theorem scale_sgn {x s : Binary64} {σ : ℝ} {m : ℤ} (fx : Fin64 x) (fs : Fin64 s) (hσ : σ = 1 ∨ σ = -1) (vs : val s = σ * 2 ^ m) (g : OnGrid (val x * 2 ^ m))
    (hb : |val x * 2 ^ m| ≤ 2 ^ 1000) : Fin64 (x * s) ∧ val (x * s) = σ * (val x * 2 ^ m) := by
  have e : val x * val s = σ * (val x * 2 ^ m) := by rw [vs]; ring
  have a : |σ * (val x * 2 ^ m)| = |val x * 2 ^ m| := by rcases hσ with h | h <;> rw [h] <;> simp
  obtain ⟨f, v, -⟩ := op_mul fx fs (by rw [e, a]; exact hb)
  refine ⟨f, ?_⟩
  rw [v, e]
  refine roundAt_of_onGrid ?_
  rcases hσ with h | h
  · rw [h, one_mul]; exact g
  · rw [h, neg_one_mul]; exact onGrid_neg g

/-- `k` where `k²` counts, else `0`. -/
def kcut (k : Binary64) : Binary64 := if decide (d64 0x3a50000000000000 < k) then k else d64 0

theorem kcut_ok {k : Binary64} (fk : Fin64 k) : (1 / 2 ^ 90 < val k ∧ kcut k = k ∧ d64 0x3a50000000000000 < k) ∨
    (val k ≤ 1 / 2 ^ 90 ∧ kcut k = d64 0 ∧ ¬ d64 0x3a50000000000000 < k) := by
  have c := of_decodes (w := 0x3a50000000000000) (q := 1 / 2 ^ 90) (by decide +kernel)
  have e : d64 0x3a50000000000000 < k ↔ 1 / 2 ^ 90 < val k := by rw [lt_iff c.1 fk, c.2]; push_cast; rfl
  unfold kcut
  by_cases h : d64 0x3a50000000000000 < k
  · exact .inl ⟨e.1 h, by simp [h], h⟩
  · exact .inr ⟨not_lt.1 fun g => h (e.2 g), by simp [h], h⟩

/-- `m = k²` as `cNm` takes it. -/
theorem kcut_sq (b : Bool) {k : Binary64} (fk : Fin64 k) (k1 : val k < 1) :
    Fin64 (pSqD b (kcut k)).1 ∧ Fin64 (pSqD b (kcut k)).2 ∧
      ((1 / 2 ^ 90 < val k ∧ val (pSqD b (kcut k)).1 + val (pSqD b (kcut k)).2 = val k ^ 2 ∧ val (pSqD b (kcut k)).1 ≤ val k ∧
        ∃ E : ℤ, -181 ≤ E ∧ (2 : ℝ) ^ E ≤ val (pSqD b (kcut k)).1 ∧ (2 : ℝ) ^ E ≤ val k ^ 2 ∧ |val (pSqD b (kcut k)).2| ≤ 2 ^ (E - 53)) ∨
      (val k ≤ 1 / 2 ^ 90 ∧ val (pSqD b (kcut k)).1 = 0 ∧ val (pSqD b (kcut k)).2 = 0)) := by
  rcases kcut_ok fk with ⟨h, e, -⟩ | ⟨h, e, -⟩ <;> rw [e]
  · obtain ⟨f1, f2, a, c, d⟩ := msq_ok b fk h.le k1
    exact ⟨f1, f2, .inl ⟨h, a, c, d⟩⟩
  · obtain ⟨f0, v0⟩ := zero64
    obtain ⟨f1, f2, e1, e2⟩ := mulE_near b f0 f0 (by rw [v0, abs_zero]; positivity) (by rw [v0, abs_zero]; positivity) (by rw [v0, mul_zero, abs_zero]; positivity)
    have z1 : val (d64 0 * d64 0) = 0 := by
      rw [mul_val f1, v0, mul_zero]; exact roundAt_of_onGrid onGrid_zero
    refine ⟨f1, f2, .inr ⟨h, z1, ?_⟩⟩
    change val (mulE b (d64 0) (d64 0) (d64 0 * d64 0)) = 0
    have : mulE b (d64 0) (d64 0) (d64 0 * d64 0) = d64 0 := by cases b <;> decide +kernel
    rw [this, v0]

/-- `h - m s` where nothing cancels. -/
theorem num_far {h a c : Binary64} {H T U M : ℝ} (fh : Fin64 h) (vh : val h = H) (H0 : 1 / 2 ^ 90 ≤ H) (H8 : H ≤ 8) (fa : Fin64 a) (fc : Fin64 c)
    (a1 : val a ≤ H / 2) (a0 : -H ≤ val a) (ha : |val a - T| ≤ 1 / 2 ^ 90 * H) (hc : |val c - U| ≤ 1 / 2 ^ 90 * H) (hU : |U| ≤ 1 / 2 ^ 53 * H) (hM : T + U = M) :
    Wp (2 ^ 15) (5 / 4) 143 (pAd2 (h, d64 0) (-a, -c)) (H - M) := by
  subst vh
  have h0 : 0 < val h := lt_of_lt_of_le (by positivity) H0
  have ha' := abs_le.1 ha
  have hc' := abs_le.1 hc
  have hU' := abs_le.1 hU
  have D := diff_far fh fa fc (n := 92) a1 a0 (abs_le.2 ⟨by linarith only [hc'.1, hU'.1, h0], by linarith only [hc'.2, hU'.2, h0]⟩)
    (by norm_num at H0 ⊢; linarith only [H0]) H8 (by norm_num) (by norm_num)
  have Y1 : val h / 4 ≤ val h - M := by linarith only [hM, a1, ha'.1, hU'.2, h0]
  have Y2 : val h - M ≤ 3 * val h := by linarith only [hM, a0, ha'.2, hU'.1, h0]
  refine (wp_to D (e := 2 ^ 13) (n' := 143) (by linarith only [Y1, h0]) (abs_le.2 ⟨?_, ?_⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_).mono
    (by norm_num) (by norm_num) le_rfl
  · norm_num at *; linarith only [hM, ha'.2, hc'.2, Y1, h0]
  · norm_num at *; linarith only [hM, ha'.1, hc'.1, Y1, h0]
  · refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right H0 (by norm_num)) Y1); norm_num
  · refine Y2.trans ((mul_le_mul_of_nonneg_left H8 (by norm_num)).trans (by norm_num))

/-- Sizes for `num_ok`. -/
theorem num_sizes {n : Binary64} {σ κ : ℝ} {j : ℤ} (S : ScOk n σ j) (h1 : κ < |val n|) (h2 : 1 / 2 ^ 90 < |val n|) :
    1 / 2 ^ 90 ≤ |val n| * 2 ^ (2 * j) ∧ |val n| * 2 ^ (2 * j) ≤ 8 ∧ κ * 2 ^ (2 * j) < |val n| * 2 ^ (2 * j) ∧
      (j < 0 → 2 ≤ |val n| * 2 ^ (2 * j) ∧ (2 : ℝ) ^ (2 * j) ≤ 1 / 4) := by
  have q0 : (0 : ℝ) < 2 ^ (2 * j) := by positivity
  refine ⟨?_, ?_, mul_lt_mul_of_pos_right h1 q0, fun hj => ⟨?_, ?_⟩⟩
  · rcases lt_or_ge |val n| 1 with t | t
    · rw [S.low t]; norm_num at h2 ⊢; exact h2.le
    · exact le_trans (by norm_num) (S.high t).1
  · rcases lt_or_ge |val n| 1 with t | t
    · rw [S.low t]; norm_num; linarith only [t]
    · exact (S.high t).2.le
  · rcases lt_or_ge |val n| 1 with t | t
    · exact absurd (S.low t) hj.ne
    · exact (S.high t).1
  · calc (2 : ℝ) ^ (2 * j) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num

/-- **`h - k² 4^j σ`**, by any sign and scale of `n`. -/
theorem cNm_ok (b : Bool) {k n : Binary64} (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1) {σ : ℝ} {j : ℤ} (S : ScOk n σ j)
    (h1 : val k < |val n|) (h2 : 1 / 2 ^ 90 < |val n|) :
    Wp (2 ^ 15) (5 / 4) 143 (cNm b (kcut k) (cSc n).sr (cSc n).h).2 (|val n| * 2 ^ (2 * j) - σ * (val k ^ 2 * 2 ^ (2 * j))) := by
  obtain ⟨H0, H8, kH, neg⟩ := num_sizes S h1 h2
  obtain ⟨fh, vh⟩ := S.h
  obtain ⟨fs, vs⟩ := S.sr
  have q0 : (0 : ℝ) < 2 ^ (2 * j) := by positivity
  have q4 : (2 : ℝ) ^ (2 * j) ≤ 4 := by
    calc (2 : ℝ) ^ (2 * j) ≤ 2 ^ (2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by have := S.j1; omega)
      _ = 4 := by norm_num
  have kk : val k ^ 2 ≤ val k := by have := mul_le_mul_of_nonneg_left k1.le k0; rw [sq]; linarith only [this]
  have aσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by rcases S.σ1 with h | h <;> rw [h] <;> simp
  show Wp _ _ _ (pAd2 ((cSc n).h, d64 0) (-((pSqD b (kcut k)).1 * (cSc n).sr), -((pSqD b (kcut k)).2 * (cSc n).sr))) _
  obtain ⟨f1, f2, C⟩ := kcut_sq b fk k1
  generalize pSqD b (kcut k) = m at f1 f2 C
  have Hp : 0 < |val n| * 2 ^ (2 * j) := lt_of_lt_of_le (by positivity) H0
  rcases C with ⟨hk, hm, m1k, E, E0, E1, E2, E3⟩ | ⟨hk, z1, z2⟩
  · have m0 : 0 < val m.1 := lt_of_lt_of_le (by positivity) E1
    have e53 : (2 : ℝ) ^ (E - 53) = 1 / 2 ^ 53 * 2 ^ E := by
      rw [zpow_sub₀ (by norm_num)]; norm_num; ring
    have m2b : |val m.2| ≤ 1 / 2 ^ 53 * val k := by rw [e53] at E3; norm_num at *; linarith only [E3, E2, kk]
    have mq : val m.1 * 2 ^ (2 * j) ≤ val k * 2 ^ (2 * j) := mul_le_mul_of_nonneg_right m1k q0.le
    have mq0 : 0 < val m.1 * 2 ^ (2 * j) := mul_pos m0 q0
    have cq : |val m.2 * 2 ^ (2 * j)| ≤ 1 / 2 ^ 53 * (|val n| * 2 ^ (2 * j)) := by
      rw [abs_mul, abs_of_pos q0]
      have := mul_le_mul_of_nonneg_right m2b q0.le
      norm_num at *; linarith only [this, kH]
    have ec : val m.2 * val (cSc n).sr = σ * (val m.2 * 2 ^ (2 * j)) := by rw [vs]; ring
    have ea : val m.1 * val (cSc n).sr = σ * (val m.1 * 2 ^ (2 * j)) := by rw [vs]; ring
    have b8 : (8 : ℝ) ≤ 2 ^ 1000 := by norm_num
    have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (|val n| * 2 ^ (2 * j)) := by
      have := mul_le_mul_of_nonneg_left H0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900)
      refine le_trans ?_ this; norm_num
    obtain ⟨fa, -, ha⟩ := op_mul f1 fs (by rw [ea, aσ, abs_of_pos mq0]; linarith only [mq, kH, H8, b8])
    obtain ⟨fc, -, hc⟩ := op_mul f2 fs (by rw [ec, aσ]; linarith only [cq, H8, b8, Hp])
    rw [ec, aσ] at hc
    rw [ea, aσ, abs_of_pos mq0] at ha
    have sm : σ * (val m.1 * 2 ^ (2 * j)) + σ * (val m.2 * 2 ^ (2 * j)) = σ * (val k ^ 2 * 2 ^ (2 * j)) := by rw [← hm]; ring
    have hc' : |val (m.2 * (cSc n).sr) - σ * (val m.2 * 2 ^ (2 * j))| ≤ 1 / 2 ^ 90 * (|val n| * 2 ^ (2 * j)) := by
      linarith only [hc, cq, t0, Hp]
    rcases le_or_gt (-420) j with hj | hj
    · -- the head is exact
      have g1 : OnGrid (val m.1 * 2 ^ (2 * j)) := onGrid_scale_down (onGrid_val f1) (E1.trans (le_abs_self _)) (by omega)
      obtain ⟨-, va⟩ := scale_sgn f1 fs S.σ1 vs g1 (by rw [abs_of_pos mq0]; linarith only [mq, kH, H8, b8])
      by_cases near : σ = 1 ∧ |val n| * 2 ^ (2 * j) / 2 < val m.1 * 2 ^ (2 * j)
      · obtain ⟨s1, near⟩ := near
        have hj0 : 0 ≤ j := by
          by_contra hh
          obtain ⟨u, v⟩ := neg (not_le.1 hh)
          have := mul_le_mul (m1k.trans k1.le) v q0.le zero_le_one
          linarith only [this, u, near]
        obtain ⟨-, vc⟩ := scale_sgn f2 fs S.σ1 vs (onGrid_scale_up (onGrid_val f2) (by omega)) (by linarith only [cq, H8, b8, Hp])
        rw [s1, one_mul] at va vc
        have eE : (2 : ℝ) ^ (E + 2 * j) = 2 ^ E * 2 ^ (2 * j) := zpow_add₀ (by norm_num) _ _
        have e5 : (2 : ℝ) ^ (E + 2 * j - 53) = 2 ^ (E - 53) * 2 ^ (2 * j) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
        have kg : val k ≤ 1 - 1 / 2 ^ 53 := by
          have := lt_one_le fk (by rwa [abs_of_nonneg k0])
          rwa [abs_of_nonneg k0] at this
        have Y : 1 / 2 ^ 143 ≤ |val n| * 2 ^ (2 * j) - (val m.1 * 2 ^ (2 * j) + val m.2 * 2 ^ (2 * j)) := by
          rw [← add_mul, hm]
          have a := mul_le_mul_of_nonneg_right (show val k ^ 2 ≤ val k * (1 - 1 / 2 ^ 53) by rw [sq]; exact mul_le_mul_of_nonneg_left kg k0) q0.le
          have b := mul_le_mul_of_nonneg_right kH.le (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 53)
          have c := mul_le_mul_of_nonneg_right H0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
          norm_num at a b c ⊢; linarith only [a, b, c]
        have D := diff_near (h := (cSc n).h) (n := 143) fh fa fc (E := E + 2 * j) (by rw [va, eE]; exact mul_le_mul_of_nonneg_right E1 q0.le)
          (by rw [vc, e5, abs_mul, abs_of_pos q0]; exact mul_le_mul_of_nonneg_right E3 q0.le) (by rw [va, vh]; linarith only [mq, kH])
          (by rw [va, vh]; linarith only [near]) (by rw [vh]; exact H8) (by rw [va, vc, vh]; exact Y) (by norm_num) (by norm_num)
        rw [va, vc, vh, ← add_mul, hm] at D
        rw [s1, one_mul]
        exact D.mono (by norm_num) (by norm_num) le_rfl
      · refine num_far fh vh H0 H8 fa fc ?_ ?_ (by rw [va, sub_self, abs_zero]; positivity) hc' (by rw [aσ]; exact cq) sm
        · rw [va]
          rcases S.σ1 with s1 | s1 <;> rw [s1]
          · rw [one_mul]; exact not_lt.1 fun g => near ⟨s1, g⟩
          · linarith only [mq0, Hp]
        · rw [va]
          rcases S.σ1 with s1 | s1 <;> rw [s1]
          · linarith only [mq0, Hp]
          · linarith only [mq, kH]
    · -- `n` is huge
      obtain ⟨u, -⟩ := neg (by omega)
      have v : (2 : ℝ) ^ (2 * j) ≤ 1 / 2 ^ 800 := by
        calc (2 : ℝ) ^ (2 * j) ≤ 2 ^ (-800 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 1 / 2 ^ 800 := by norm_num
      have w : val m.1 * 2 ^ (2 * j) ≤ 1 / 2 ^ 800 := by
        have := mul_le_mul (m1k.trans k1.le) v q0.le zero_le_one
        linarith only [this]
      have w2 : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have t0' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have A : |σ * (val m.1 * 2 ^ (2 * j))| ≤ 1 / 2 ^ 200 := by rw [aσ, abs_of_pos mq0]; exact w.trans w2
      have A' := abs_le.1 A
      have ha2 : |val (m.1 * (cSc n).sr) - σ * (val m.1 * 2 ^ (2 * j))| ≤ 1 / 2 ^ 199 := by linarith only [ha, w, w2, t0', mq0]
      have ha3 := abs_le.1 ha2
      exact num_far fh vh H0 H8 fa fc (by linarith only [ha3.2, A'.2, u]) (by linarith only [ha3.1, A'.1, u]) (by linarith only [ha2, u]) hc'
        (by rw [aσ]; exact cq) sm
  · -- `k²` does not count
    have z : ∀ x : Binary64, Fin64 x → val x = 0 → Fin64 (x * (cSc n).sr) ∧ val (x * (cSc n).sr) = 0 := fun x fx vx => by
      obtain ⟨f, v, -⟩ := op_mul fx fs (by rw [vx, zero_mul, abs_zero]; positivity)
      exact ⟨f, by rw [v, vx, zero_mul]; exact roundAt_of_onGrid onGrid_zero⟩
    obtain ⟨fa, va⟩ := z _ f1 z1
    obtain ⟨fc, vc⟩ := z _ f2 z2
    have M0 : 0 ≤ val k ^ 2 * 2 ^ (2 * j) := by positivity
    have M1 : val k ^ 2 * 2 ^ (2 * j) ≤ 1 / 2 ^ 90 * (|val n| * 2 ^ (2 * j)) := by
      have a := mul_le_mul_of_nonneg_right (mul_le_mul hk hk k0 (by positivity) : val k * val k ≤ 1 / 2 ^ 90 * (1 / 2 ^ 90)) q0.le
      have b := mul_le_mul_of_nonneg_right h2.le q0.le
      rw [sq]; linarith only [a, b]
    exact num_far (T := σ * (val k ^ 2 * 2 ^ (2 * j))) (U := 0) fh vh H0 H8 fa fc (by rw [va]; positivity) (by rw [va]; linarith only [Hp])
      (by rw [va, zero_sub, abs_neg, aσ, abs_of_nonneg M0]; exact M1) (by rw [vc, sub_zero, abs_zero]; positivity) (by rw [abs_zero]; positivity) (add_zero _)

end Mathri.Special.CompEllint3.F64
