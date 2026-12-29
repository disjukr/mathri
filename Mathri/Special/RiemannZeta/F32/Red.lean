/-
The row that the binary32 `riemann_zeta` finds on its main range (`red`), and its powers of `h`
(`pwF_spec`).
-/
module

public import Mathri.Special.RiemannZeta.F32.Fn
import Mathri.F64.Mode
import Mathri.F64.ModeNear
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F32.Grid
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem k1023 : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
private theorem z24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
private theorem big1 {z : ℝ} (h : |z| ≤ 2 ^ 30) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans ((pow_le_pow_right₀ (by norm_num) (by norm_num : 30 ≤ 1000)).trans k1023)
private theorem ku : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem kη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]

theorem wSh_val : Fin64 (c64 wSh) ∧ val (c64 wSh) = 1572945 := by
  have := of_decodes (w := wSh) (q := 1572945) (by decide +kernel)
  push_cast at this; exact this

theorem wOne_val : Fin64 (c64 wOne) ∧ val (c64 wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  push_cast at this; exact this

private theorem rowI_eq {s : Binary64} {j : ℕ} (h : ExecFloat.Binary.toNatBits s / 2 ^ 33 % 64 = j) :
    rowI s = BitVec.ofNat 32 (16 * j) := by
  have hb := toNatBits_lt64 s
  apply BitVec.eq_of_toNat_eq
  unfold rowI
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show 0x3f % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, ← h, BitVec.toNat_ofNat]
  generalize ExecFloat.Binary.toNatBits s / 2 ^ 33 = b
  omega

/-- A binary32 number of magnitude at least `1/2` is a multiple of `2^-24`. -/
theorem half_grid {x : Binary32} (hx : F32.Fin32 x) (h : 1 / 2 ≤ |F32.val x|) :
    ∃ n : ℤ, F32.val x = n * 2 ^ (-24 : ℤ) := by
  have := F32.exists_int_of_le (F32.onGrid_val hx) (-1) (by norm_num at h ⊢; exact h)
  rwa [show (-1 : ℤ) - 23 = -24 by norm_num] at this

/-- **The reduction**: the row `j` about the even integer `2j - 80` within 1 of `x`. -/
theorem red {x : Binary32} (hx : F32.Fin32 x) (h1 : -80 ≤ F32.val x) (h2 : F32.val x < 32) :
    ∃ j : ℕ, j < 57 ∧ rowI (extF x + c64 wSh) = BitVec.ofNat 32 (16 * j) ∧
      |F32.val x - (2 * j - 80)| ≤ 1 ∧ OnGrid (F32.val x - (2 * j - 80)) := by
  obtain ⟨fx, vx⟩ := ext_spec hx
  obtain ⟨fc, vc⟩ := wSh_val
  set X := F32.val x with hX
  obtain ⟨fs, vs⟩ := addM_spec .nearest fx fc (by
    rw [vx, vc]; refine big1 ?_; rw [abs_le]; constructor <;> norm_num <;> linarith only [h1, h2])
  rw [vx, vc] at vs
  change Fin64 (extF x + c64 wSh) at fs
  change val (extF x + c64 wSh) = _ at vs
  have hv0 : 0 < X + 1572945 := by linarith only [h1]
  obtain ⟨hd, n, hn⟩ := round_nearM .nearest (X + 1572945) 20 (by norm_num)
    (by rw [abs_of_pos hv0]; norm_num; linarith only [h1]) (by rw [abs_of_pos hv0]; norm_num; linarith only [h2])
  -- `X'`, the rounded `X`
  obtain ⟨X', hX'⟩ : ∃ X' : ℝ, val (extF x + c64 wSh) = X' + 1572945 := ⟨_, (sub_add_cancel _ _).symm⟩
  rw [← vs, hX'] at hd hn
  have hd' : |X' - X| ≤ 1 / 2 ^ 32 := by
    rw [show X' - X = X' + 1572945 - (X + 1572945) by ring]; exact hd.trans (by norm_num)
  have hsm : 1 / 2 ≤ |X| → X' = X := by
    intro h
    obtain ⟨k, hk⟩ := half_grid hx h
    have hg : OnGrid (X + 1572945) := by
      have e : X + 1572945 = ((k + 1572945 * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
        rw [hX, hk, z24]; push_cast; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have : |((k + 1572945 * 2 ^ 24 : ℤ) : ℝ)| < 2 ^ 53 := by
        have h3 : ((k + 1572945 * 2 ^ 24 : ℤ) : ℝ) = (X + 1572945) * 2 ^ 24 := by rw [e, z24]; ring
        rw [h3, abs_of_pos (by positivity)]; norm_num; linarith only [h2]
      exact_mod_cast this
    rw [roundAtM_of_onGrid _ hg] at vs
    linarith only [vs, hX']
  have hr := abs_le.1 hd'
  have n32 : (1 : ℝ) / 2 ^ 32 ≤ 1 / 4 := by norm_num
  have hnR : (n : ℝ) = (X' + 1572945) * 2 ^ 32 := by
    rw [hn, show (2 : ℝ) ^ ((20 : ℤ) - 52) = 1 / 2 ^ 32 by norm_num]; ring
  have hb1 : -80 ≤ X' ∧ X' ≤ 32 := by
    by_cases h : 1 / 2 ≤ |X|
    · rw [hsm h]; exact ⟨h1, h2.le⟩
    · have := abs_lt.1 (not_le.1 h); constructor <;> linarith only [this.1, this.2, hr.1, hr.2, n32]
  have n1 : 4503599627370496 ≤ n := by
    have : (4503599627370496 : ℝ) ≤ n := by rw [hnR]; norm_num; linarith only [hb1.1]
    exact_mod_cast this
  have n2 : n < 9007199254740992 := by
    have : (n : ℝ) < 9007199254740992 := by rw [hnR]; norm_num; linarith only [hb1.2]
    exact_mod_cast this
  have hw := toNatBits_mod_normal _ fs n (-32) (by rw [hX', hn]; norm_num) n1 n2 (by norm_num)
  -- the row
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℤ, 8589934592 * q ≤ n - 4503599627370496 ∧
      n - 4503599627370496 < 8589934592 * (q + 1) := ⟨(n - 4503599627370496) / 8589934592, by omega, by omega⟩
  have r1 : (2 : ℝ) * q ≤ X' + 524369 := by
    have : (8589934592 : ℝ) * q ≤ n - 4503599627370496 := by exact_mod_cast hq1
    rw [hnR] at this; norm_num at this; linarith only [this]
  have r2 : X' + 524369 < 2 * q + 2 := by
    have : (n : ℝ) - 4503599627370496 < 8589934592 * (q + 1) := by exact_mod_cast hq2
    rw [hnR] at this; norm_num at this; linarith only [this]
  have q1 : 262144 ≤ q := by
    have : (262143 : ℝ) < q := by linarith only [r2, hb1.1]
    have : (262143 : ℤ) < q := by exact_mod_cast this
    omega
  have q2 : q ≤ 262200 := by
    have : (q : ℝ) < 262201 := by linarith only [r1, hb1.2]
    have : q < 262201 := by exact_mod_cast this
    omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, q = 262144 + j := ⟨(q - 262144).toNat, by omega⟩
  have r1' : 2 * (j : ℝ) - 81 ≤ X' := by rw [hj] at r1; push_cast at r1; linarith only [r1]
  have r2' : X' < 2 * (j : ℝ) - 79 := by rw [hj] at r2; push_cast at r2; linarith only [r2]
  refine ⟨j, by omega, rowI_eq ?_, ?_⟩
  · clear * - hw hq1 hq2 hj q1 q2
    generalize ExecFloat.Binary.toNatBits (extF x + c64 wSh) = b at *
    omega
  by_cases h : 1 / 2 ≤ |X|
  · rw [hsm h] at r1' r2'
    have hB : |X - (2 * j - 80)| ≤ 1 := abs_le.2 ⟨by linarith only [r1'], by linarith only [r2']⟩
    refine ⟨hB, ?_⟩
    obtain ⟨k, hk⟩ := half_grid hx h
    have e : X - (2 * j - 80) = ((k - (2 * j - 80) * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
      rw [hX, hk, z24]; push_cast; ring
    have e2 : ((k - (2 * j - 80) * 2 ^ 24 : ℤ) : ℝ) = (X - (2 * j - 80)) * 2 ^ 24 := by rw [e, z24]; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |((k - (2 * j - 80) * 2 ^ 24 : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24)]
      refine (mul_le_mul_of_nonneg_right hB (by positivity)).trans_lt (by norm_num)
    exact_mod_cast this
  · have hx2 := abs_lt.1 (not_le.1 h)
    have j1 : j = 40 := by
      have a1 : (j : ℝ) < 41 := by linarith only [r1', hr.2, hx2.2, n32]
      have a2 : (39 : ℝ) < j := by linarith only [r2', hr.1, hx2.1, n32]
      have a1 : j < 41 := by exact_mod_cast a1
      have a2 : 39 < j := by exact_mod_cast a2
      omega
    have e : X - (2 * ((40 : ℕ) : ℝ) - 80) = X := by norm_num
    rw [j1, e]
    exact ⟨abs_le.2 ⟨by linarith only [hx2.1], by linarith only [hx2.2]⟩, by rw [← vx]; exact onGrid_val fx⟩

/-! ## The powers -/

/-- A product of two numbers at most 1 in magnitude. -/
theorem mul_one {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 1) (hb : |val b| ≤ 1) :
    Fin64 (a * b) ∧ |val (a * b)| ≤ 1 ∧ |val (a * b) - val a * val b| ≤ 9 / 2 ^ 55 := by
  have hz : |val a * val b| ≤ 1 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  have hz' := abs_le.1 hz
  obtain ⟨f, v⟩ := mulM_spec .nearest fa fb (big1 (hz.trans (by norm_num)))
  have e := roundAtM_err .nearest (val a * val b)
  rw [← v] at e
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
  have g2 : OnGrid (-1 : ℝ) := by simpa using onGrid_of_int (-1) 0 (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := roundAtM_between .nearest g2 g1 hz'.1 hz'.2
  rw [← v] at b1 b2
  refine ⟨f, abs_le.2 ⟨b1, b2⟩, e.trans ?_⟩
  have hh := kη
  have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 55 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [ku]
  generalize η = e0 at *
  linarith only [hz, hh, n]

theorem pwF_spec {h : Binary64} (fh : Fin64 h) (hh : |val h| ≤ 1) :
    ∀ j < 4, Fin64 (pwF h j) ∧ |val (pwF h j)| ≤ 1 ∧ |val (pwF h j) - val h ^ 2 ^ j| ≤ 1 / 2 ^ 49 := by
  obtain ⟨f2, b2, e2⟩ := mul_one fh fh hh hh
  obtain ⟨f4, b4, e4⟩ := mul_one f2 f2 b2 b2
  obtain ⟨f8, b8, e8⟩ := mul_one f4 f4 b4 b4
  have sq : ∀ {a b e : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a - b| ≤ e → |a * a - b * b| ≤ 2 * e := by
    intro a b e ha hb he
    rw [show a * a - b * b = a * (a - b) + b * (a - b) by ring]
    have h1 : |a * (a - b)| ≤ e := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans he
    have h2 : |b * (a - b)| ≤ e := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans he
    linarith only [abs_add_le (a * (a - b)) (b * (a - b)), h1, h2]
  have p2 : |val h * val h| ≤ 1 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans hh
  have p4 : |val h * val h * (val h * val h)| ≤ 1 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) p2).trans p2
  have q4 := sq b2 p2 e2
  have t4 := abs_sub_le (val (h * h * (h * h))) (val (h * h) * val (h * h)) (val h * val h * (val h * val h))
  have r4 : |val (h * h * (h * h)) - val h * val h * (val h * val h)| ≤ 27 / 2 ^ 55 := by linarith only [t4, q4, e4]
  have q8 := sq b4 p4 r4
  have t8 := abs_sub_le (val (h * h * (h * h) * (h * h * (h * h)))) (val (h * h * (h * h)) * val (h * h * (h * h)))
    (val h * val h * (val h * val h) * (val h * val h * (val h * val h)))
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact ⟨fh, hh, by simp [pwF, pw4]⟩
  · exact ⟨f2, b2, by rw [show val h ^ 2 ^ 1 = val h * val h by ring]; exact e2.trans (by norm_num)⟩
  · refine ⟨f4, b4, ?_⟩
    rw [show val h ^ 2 ^ 2 = val h * val h * (val h * val h) by ring]; exact r4.trans (by norm_num)
  · refine ⟨f8, b8, ?_⟩
    rw [show val h ^ 2 ^ 3 = val h * val h * (val h * val h) * (val h * val h * (val h * val h)) by ring]
    refine t8.trans ?_
    linarith only [q8, e8]

end Mathri.Special.RiemannZeta
