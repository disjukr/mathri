/-
`p a - (1-p) b` for a `p` given with its complement, one of the two a binary32 value and the other rounded (`PIn`): the smaller of the two is
exact (`PIn.pick`), and both are if neither is small (`PIn.both`), so that the products in `nnF` are exact and its error is relative
(`nn_near`).
-/
module

public import Mathri.Special.BetaincInv.F32.SFn
import Mathri.Special.BetaincReg.F32.Side
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg.F32

/-- At most 24 bits, as a binary32 value. -/
def G24 (z : ℝ) : Prop := ∃ m e : ℤ, z = m * 2 ^ e ∧ |m| ≤ 2 ^ 24 ∧ -149 ≤ e

/-- `V = p` and `W = 1 - p`, one of them a binary32 value, the other the rounding of its complement. -/
structure PIn (V W : Binary64) (p : ℝ) : Prop where
  fV : Fin64 V
  fW : Fin64 W
  p0 : 0 < p
  p1 : p < 1
  h : val V = p ∧ G24 p ∧ val W = Model.roundAt fmt (1 - p) ∨ val W = 1 - p ∧ G24 (1 - p) ∧ val V = Model.roundAt fmt p

private theorem G24.int {z : ℝ} (h : G24 z) : ∃ n : ℤ, z = n * (1 / 2 ^ 149) := by
  obtain ⟨m, e, h1, -, h3⟩ := h
  refine ⟨m * 2 ^ (e + 149).toNat, ?_⟩
  rw [h1]; push_cast
  rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num), show (2 : ℝ) ^ (149 : ℤ) = 2 ^ 149 by norm_cast]
  field_simp

private theorem int_lo {n : ℤ} (h : 0 < (n : ℝ) * (1 / 2 ^ 149)) : 1 / 2 ^ 149 ≤ (n : ℝ) * (1 / 2 ^ 149) := by
  have t : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  have h1 : (0 : ℝ) < n := pos_of_mul_pos_left h t.le
  have : (1 : ℝ) ≤ n := by exact_mod_cast h1
  exact le_mul_of_one_le_left t.le this

theorem PIn.lo {V W : Binary64} {p : ℝ} (h : PIn V W p) : 1 / 2 ^ 149 ≤ p ∧ 1 / 2 ^ 149 ≤ 1 - p := by
  have k : ∀ {z : ℝ}, 0 < z → z < 1 → G24 z → 1 / 2 ^ 149 ≤ z ∧ 1 / 2 ^ 149 ≤ 1 - z := fun {z} h0 h1 g => by
    obtain ⟨n, hn⟩ := g.int
    have e : 1 - z = ((2 ^ 149 - n : ℤ) : ℝ) * (1 / 2 ^ 149) := by rw [hn]; push_cast; rw [sub_mul]; congr 1; norm_num
    refine ⟨by rw [hn]; exact int_lo (by rw [← hn]; exact h0), ?_⟩
    rw [e]; exact int_lo (by rw [← e]; linarith only [h1])
  rcases h.h with ⟨-, g, -⟩ | ⟨-, g, -⟩
  · exact k h.p0 h.p1 g
  · have := k (by linarith only [h.p1]) (by linarith only [h.p0]) g
    exact ⟨by linarith only [this.2], this.1⟩

private theorem G24.on {z : ℝ} (h : G24 z) : OnGrid z := by
  obtain ⟨m, e, rfl, h2, h3⟩ := h; exact onGrid_of_int m e (lt_of_le_of_lt h2 (by norm_num)) (by omega)

/-- `1 - z` in units of `2^-k`. -/
private theorem compl {z : ℝ} (g : G24 z) (k : ℕ) (hz : 1 / 2 ^ (k - 24) ≤ z) (hk : 24 ≤ k) (z1 : z ≤ 1) :
    ∃ n : ℤ, 1 - z = n * 2 ^ (-(k : ℤ)) ∧ 0 ≤ n ∧ (n : ℝ) = (1 - z) * 2 ^ k := by
  obtain ⟨m, e, h1, h2, h3⟩ := g
  have ek : 0 ≤ e + k := by
    by_contra c
    have m1 : (m : ℝ) ≤ 2 ^ 24 := by exact_mod_cast (le_abs_self m).trans h2
    have e1 : (2 : ℝ) ^ e ≤ 2 ^ (-(k : ℤ) - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul m1 e1 (by positivity) (by positivity)
    rw [← h1, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one] at this
    have e2 : (2 : ℝ) ^ k = 2 ^ (k - 24) * 2 ^ 24 := by rw [← pow_add]; congr 1; omega
    have p0 : (0 : ℝ) < 2 ^ (k - 24) := by positivity
    rw [e2] at this
    have e3 : (2 : ℝ) ^ 24 * ((2 ^ (k - 24) * 2 ^ 24)⁻¹ / 2) = 1 / 2 ^ (k - 24) / 2 := by field_simp
    rw [e3] at this
    have p1 : (0 : ℝ) < 1 / 2 ^ (k - 24) := by positivity
    linarith only [this, hz, p1]
  have E : ((2 ^ k - m * 2 ^ (e + k).toNat : ℤ) : ℝ) = (1 - z) * 2 ^ k := by
    push_cast
    rw [h1, ← zpow_natCast 2 (e + k).toNat, Int.toNat_of_nonneg ek, zpow_add₀ (by norm_num), zpow_natCast]; ring
  refine ⟨2 ^ k - m * 2 ^ (e + k).toNat, ?_, ?_, E⟩
  · rw [E, zpow_neg, zpow_natCast]; field_simp
  · have : (0 : ℝ) ≤ ((2 ^ k - m * 2 ^ (e + k).toNat : ℤ) : ℝ) := by rw [E]; exact mul_nonneg (by linarith only [z1]) (by positivity)
    exact_mod_cast this

private theorem half {z : ℝ} (g : G24 z) (hz : 1 / 2 ≤ z) (z1 : z ≤ 1) : G24 (1 - z) := by
  obtain ⟨n, e, n0, h⟩ := compl g 25 (by norm_num; linarith only [hz]) (by norm_num) z1
  refine ⟨n, -(25 : ℕ), e, ?_, by norm_num⟩
  rw [abs_of_nonneg n0]
  have : (n : ℝ) ≤ 2 ^ 24 := by rw [h]; norm_num; linarith only [hz]
  exact_mod_cast this

private theorem half_on : OnGrid (1 / 2) := by
  have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this

private theorem ge_half {z : ℝ} (h : 1 / 2 ≤ z) : 1 / 2 ≤ Model.roundAt fmt z := by
  have := Model.roundAt_mono fmt h; rwa [roundAt_of_onGrid half_on] at this

/-- The smaller one is exact. -/
theorem PIn.pick {V W : Binary64} {p : ℝ} (h : PIn V W p) :
    (val V < val W → val V = p ∧ G24 p) ∧ (¬ val V < val W → val W = 1 - p ∧ G24 (1 - p)) := by
  rcases h.h with ⟨v, g, w⟩ | ⟨w, g, v⟩
  · refine ⟨fun _ => ⟨v, g⟩, fun c => ?_⟩
    have p2 : 1 / 2 ≤ p := by
      by_contra d
      have := ge_half (z := 1 - p) (by linarith only [not_le.1 d])
      rw [← w] at this; exact c (by rw [v]; linarith only [this, not_le.1 d])
    have g2 := half g p2 h.p1.le
    exact ⟨by rw [w, roundAt_of_onGrid g2.on], g2⟩
  · refine ⟨fun c => ?_, fun _ => ⟨w, g⟩⟩
    have p2 : 1 / 2 ≤ 1 - p := by
      by_contra d
      have := ge_half (z := p) (by linarith only [not_le.1 d])
      rw [← v] at this; rw [w] at c; linarith only [this, c, not_le.1 d]
    have g2 := half g p2 (by linarith only [h.p0])
    rw [sub_sub_cancel] at g2
    exact ⟨by rw [v, roundAt_of_onGrid g2.on], g2⟩

/-- A product of integers of `M` and `N` units. -/
private theorem pr {y z : ℝ} {m e : ℤ} (hz : z = m * 2 ^ e) (hm : |m| < 2 ^ 29) (he : -149 ≤ e) (g : G24 y) : OnGrid (z * y) := by
  obtain ⟨n, d, h1, h2, h3⟩ := g
  rw [hz, h1, show (m : ℝ) * 2 ^ e * (n * 2 ^ d) = ((m * n : ℤ) : ℝ) * 2 ^ (e + d) by rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  refine onGrid_of_int _ _ ?_ (by omega)
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (abs_nonneg m)) (by omega)

private theorem G24.mul {y z : ℝ} (h : G24 z) (g : G24 y) : OnGrid (z * y) := by
  obtain ⟨m, e, h1, h2, h3⟩ := h; exact pr h1 (lt_of_le_of_lt h2 (by norm_num)) h3 g

/-- Both are if neither is small. -/
theorem PIn.both {V W : Binary64} {p a b : ℝ} (h : PIn V W p) (hv : 1 / 32 ≤ val V) (hw : 1 / 32 ≤ val W) (ga : G24 a) (gb : G24 b) :
    val V = p ∧ val W = 1 - p ∧ OnGrid (p * a) ∧ OnGrid ((1 - p) * b) := by
  have k : ∀ {z y : ℝ}, G24 z → G24 y → 1 / 32 ≤ z → z < 1 → OnGrid (1 - z) ∧ OnGrid ((1 - z) * y) := fun {z y} g gy h1 h2 => by
    obtain ⟨n, e, n0, hn⟩ := compl g 29 (by norm_num; linarith only [h1]) (by norm_num) h2.le
    have n1 : |n| < 2 ^ 29 := by
      rw [abs_of_nonneg n0]
      have : (n : ℝ) < 2 ^ 29 := by rw [hn]; norm_num; linarith only [h1]
      exact_mod_cast this
    exact ⟨by rw [e]; exact onGrid_of_int _ _ (n1.trans (by norm_num)) (by norm_num), pr e n1 (by norm_num) gy⟩
  rcases h.h with ⟨v, g, w⟩ | ⟨w, g, v⟩
  · obtain ⟨k1, k2⟩ := k g gb (by rwa [v] at hv) h.p1
    exact ⟨v, by rw [w, roundAt_of_onGrid k1], g.mul ga, k2⟩
  · obtain ⟨k1, k2⟩ := k g ga (by rwa [w] at hw) (by linarith only [h.p0])
    rw [sub_sub_cancel] at k1 k2
    exact ⟨by rw [v, roundAt_of_onGrid k1], w, k2, g.mul gb⟩

private theorem big {z : ℝ} (h : |z| ≤ 64) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact le_trans (by norm_num : (64 : ℝ) ≤ 2 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem roundAt_neg' (z : ℝ) : Model.roundAt fmt (-z) = -Model.roundAt fmt z := Model.roundAt_neg fmt z

/-- `(P - b) + Q` for `0 ≤ Q ≤ b/32`: the difference is exact, or the sum is not much less than it. -/
private theorem core {P Q b : ℝ} (gP : OnGrid P) (gb : OnGrid b) (P0 : 0 ≤ P) (P1 : P ≤ 8) (b1 : b ≤ 8) (Q0 : 0 ≤ Q) (Q1 : Q ≤ b / 32) :
    |Model.roundAt fmt (P - b)| ≤ 20 ∧
      |Model.roundAt fmt (Model.roundAt fmt (P - b) + Q) - (P - b + Q)| ≤ 2 / 2 ^ 52 * |P - b + Q| + 1 / 2 ^ 1000 := by
  have b0 : 0 ≤ b := by linarith only [Q0, Q1]
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have η1 : η ≤ 1 / 2 ^ 1010 := by norm_num [η]
  have hη : (1 : ℝ) / 2 ^ 1010 ≤ 1 / 2 ^ 5 * (1 / 2 ^ 1000) := by norm_num
  have hη2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have e1 := roundAt_err (P - b)
  have dd : |P - b| ≤ 8 := by rw [abs_le]; constructor <;> linarith only [P0, P1, b0, b1]
  set r := Model.roundAt fmt (P - b) with hr
  have e2 := roundAt_err (r + Q)
  rw [u0] at e1 e2
  have g0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  generalize η = g at *
  generalize (1 : ℝ) / 2 ^ 1010 = g1 at *
  generalize (1 : ℝ) / 2 ^ 1000 = g2 at *
  have rr := abs_sub_abs_le_abs_sub r (P - b)
  refine ⟨by norm_num at e1; linarith only [rr, e1, dd, η1, hη, hη2], ?_⟩
  have s0 := abs_nonneg (P - b + Q)
  have E : ∀ c : ℝ, |r - (P - b)| ≤ c → |Model.roundAt fmt (r + Q) - (P - b + Q)| ≤ 1 / 2 ^ 53 * (|P - b + Q| + c) + g + c := fun c h => by
    have a1 := abs_sub_le (Model.roundAt fmt (r + Q)) (r + Q) (P - b + Q)
    have a2 := abs_sub_abs_le_abs_sub (r + Q) (P - b + Q)
    rw [show r + Q - (P - b + Q) = r - (P - b) by ring] at a1 a2
    linarith only [a1, a2, e2, h]
  by_cases h1 : P ≤ 2 * b ∧ b ≤ 2 * P
  · have := E 0 (by rw [hr, sterbenz gP gb h1.1 h1.2, sub_self, abs_zero])
    norm_num at this ⊢; linarith only [this, s0, η1, hη, g0]
  · have k : |P - b| ≤ 16 / 15 * |P - b + Q| := by
      rw [not_and_or, not_le, not_le] at h1
      rcases h1 with h1 | h1
      · rw [abs_of_nonneg (by linarith only [h1, b0]), abs_of_nonneg (by linarith only [h1, b0, Q0])]; linarith only [h1, Q0, b0]
      · rw [abs_of_nonpos (by linarith only [h1, P0]), abs_of_nonpos (by linarith only [h1, P0, Q1])]; linarith only [h1, Q1, P0]
    have := E _ e1
    norm_num at this ⊢; linarith only [this, k, s0, η1, hη, g0]

/-- **`p a - (1-p) b`.** -/
theorem nn_near {A B V W : Binary64} {a b p : ℝ} (h : PIn V W p) (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (ga : G24 a) (gb : G24 b)
    (a0 : 0 < a) (a2 : a ≤ 8) (b0 : 0 < b) (b8 : b ≤ 8) :
    Fin64 (nnF A B V W) ∧ |val (nnF A B V W) - (p * a - (1 - p) * b)| ≤ 2 / 2 ^ 52 * |p * a - (1 - p) * b| + 1 / 2 ^ 1000 := by
  obtain ⟨fw, vw⟩ := of_decodes (w := w32nd) (q := 1 / 32) (by decide +kernel)
  push_cast at vw
  have p0 := h.p0
  have p1 := h.p1
  have q0 : 0 < 1 - p := by linarith only [p1]
  have pa : p * a ≤ a := mul_le_of_le_one_left a0.le p1.le
  have pb : p * b ≤ b := mul_le_of_le_one_left b0.le p1.le
  have qa : (1 - p) * a ≤ a := mul_le_of_le_one_left a0.le (by linarith only [p0])
  have qb : (1 - p) * b ≤ b := mul_le_of_le_one_left b0.le (by linarith only [p0])
  have pa0 := mul_pos p0 a0
  have pb0 := mul_pos p0 b0
  have qa0 := mul_pos q0 a0
  have qb0 := mul_pos q0 b0
  have gA := onGrid_val hA.1
  have gB := onGrid_val hB.1
  rw [hA.2] at gA
  rw [hB.2] at gB
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have M : ∀ {S T : Binary64} {s t : ℝ}, Fin64 S → val S = s → Fin64 T ∧ val T = t → OnGrid (s * t) → 0 < s * t → s * t ≤ t → t ≤ 8 →
      Fin64 (S * T) ∧ val (S * T) = s * t := fun {S T s t} fS vS hT g h0 h1 h2 => by
    have f := mul_fin fS hT.1 (big (by rw [vS, hT.2, abs_of_pos h0]; linarith only [h1, h2]))
    exact ⟨f, by rw [mul_exact f (by rw [vS, hT.2]; exact g), vS, hT.2]⟩
  have L := lt_iff h.fV h.fW
  obtain ⟨k1, k2⟩ := h.pick
  have sm := selp_val (c := V < W) h.fV h.fW
  have C := lt_iff sm.1 fw
  rw [sm.2, vw] at C
  have dl : ∀ {z : ℝ}, z ≤ 1 / 32 → ∀ {y : ℝ}, 0 < y → z * y ≤ y / 32 := fun {z} hz {y} hy => by linarith only [mul_le_mul_of_nonneg_right hz hy.le]
  unfold nnF
  by_cases c : (if V < W then V else W) < c64 w32nd
  · rw [ite_eq_left c]
    have cv := C.1 c
    by_cases d : V < W
    · rw [ite_eq_left d]
      rw [ite_eq_left d] at cv
      obtain ⟨v, g⟩ := k1 (L.1 d)
      obtain ⟨f1, v1⟩ := M h.fV v hA (g.mul ga) pa0 pa a2
      obtain ⟨f2, v2⟩ := M h.fV v hB (g.mul gb) pb0 pb b8
      obtain ⟨m1, m2⟩ := core (g.mul ga) gB pa0.le (pa.trans a2) b8 pb0.le (dl (by rw [← v]; exact cv.le) b0)
      have f3 := sub_fin f1 hB.1 (big (by rw [v1, hB.2, abs_le]; constructor <;> linarith only [pa0, pa, a2, b0, b8]))
      have v3 := sub_val f3
      rw [v1, hB.2] at v3
      have f4 := add_fin f3 f2 (big (by
        rw [v3, v2]; refine (abs_add_le _ _).trans ?_; rw [abs_of_pos pb0]; linarith only [m1, pb, b8]))
      refine ⟨f4, ?_⟩
      rw [add_val f4, v3, v2, show p * a - (1 - p) * b = p * a - b + p * b by ring]
      exact m2
    · rw [ite_eq_right d]
      rw [ite_eq_right d] at cv
      obtain ⟨v, g⟩ := k2 (fun h => d (L.2 h))
      obtain ⟨f1, v1⟩ := M h.fW v hB (g.mul gb) qb0 qb b8
      obtain ⟨f2, v2⟩ := M h.fW v hA (g.mul ga) qa0 qa a2
      obtain ⟨m1, m2⟩ := core (g.mul gb) gA qb0.le (qb.trans b8) a2 qa0.le (dl (by rw [← v]; exact cv.le) a0)
      have f3 := sub_fin hA.1 f1 (big (by rw [v1, hA.2, abs_le]; constructor <;> linarith only [qb0, qb, a2, b8, a0]))
      have v3 := sub_val f3
      rw [v1, hA.2, show a - (1 - p) * b = -((1 - p) * b - a) by ring, roundAt_neg'] at v3
      have f4 := sub_fin f3 f2 (big (by
        rw [v3, v2]; refine (abs_sub _ _).trans ?_; rw [abs_neg, abs_of_pos qa0]; linarith only [m1, qa, a2]))
      refine ⟨f4, ?_⟩
      rw [sub_val f4, v3, v2, show -Model.roundAt fmt ((1 - p) * b - a) - (1 - p) * a = -(Model.roundAt fmt ((1 - p) * b - a) + (1 - p) * a) by ring, roundAt_neg',
        show p * a - (1 - p) * b = -((1 - p) * b - a + (1 - p) * a) by ring, ← neg_sub', abs_neg, abs_neg]
      exact m2
  · rw [ite_eq_right c]
    have cv := not_lt.1 fun h => c (C.2 h)
    have cc : 1 / 32 ≤ val V ∧ 1 / 32 ≤ val W := by
      by_cases d : V < W
      · rw [ite_eq_left d] at cv; exact ⟨cv, cv.trans (L.1 d).le⟩
      · rw [ite_eq_right d] at cv; exact ⟨cv.trans (not_lt.1 fun h => d (L.2 h)), cv⟩
    obtain ⟨v, w, g1, g2⟩ := h.both cc.1 cc.2 ga gb
    obtain ⟨f1, v1⟩ := M h.fV v hA g1 pa0 pa a2
    obtain ⟨f2, v2⟩ := M h.fW w hB g2 qb0 qb b8
    have f3 := sub_fin f1 f2 (big (by rw [v1, v2, abs_le]; constructor <;> linarith only [pa0, pa, a2, qb0, qb, b8]))
    refine ⟨f3, ?_⟩
    rw [sub_val f3, v1, v2]
    have e := roundAt_err (p * a - (1 - p) * b)
    have η1 : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
    rw [show u = 1 / 2 ^ 53 by norm_num [u]] at e
    have := abs_nonneg (p * a - (1 - p) * b)
    generalize η = g at *
    norm_num at e
    have z0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num; linarith only [e, η1, this, z0]

end Mathri.Special.BetaincInv.F32
