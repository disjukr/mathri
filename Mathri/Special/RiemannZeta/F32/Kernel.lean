/-
The binary32 `riemann_zeta` on its main range `-80 ≤ s < 32`, `s ≠ 1`: the binary64 value that the program
rounds is within `2^-30` relatively of `ζ(s)`, up to underflow (`main_spec`).
-/
module

public import Mathri.Special.RiemannZeta.F32.Fn
public import Mathri.Special.RiemannZeta.F32.Data
public import Mathri.Special.RiemannZeta.Check
public import Mathri.Special.RiemannZeta.F32.Row
import Mathri.Special.RiemannZeta.F32.Red
import Mathri.Special.RiemannZeta.F32.Cert
import Mathri.Special.RiemannZeta.Data
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.RiemannZeta.F32.Data (tab coefs rows)

set_option exponentiation.threshold 2000

private theorem m1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem mu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
private theorem mη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]

/-! ## The table -/

/-- The rows `a, …, a + 7` of the table. -/
private def tabOK (a : ℕ) : Bool := (List.range 8).all fun i =>
  57 ≤ a + i || (decodes ((tab.getD ((BitVec.ofNat 32 (16 * (a + i)) + BitVec.ofNat 32 0).toNat % tab.length) 0).toNat)
      (2 * (a + i : ℕ) - 80) &&
    decide (((List.range 15).map fun k =>
      (tab.getD ((BitVec.ofNat 32 (16 * (a + i)) + BitVec.ofNat 32 (k + 1)).toNat % tab.length) 0).toNat) = coefs (a + i)))

private theorem tab0 : tabOK 0 = true := by decide +kernel
private theorem tab1 : tabOK 8 = true := by decide +kernel
private theorem tab2 : tabOK 16 = true := by decide +kernel
private theorem tab3 : tabOK 24 = true := by decide +kernel
private theorem tab4 : tabOK 32 = true := by decide +kernel
private theorem tab5 : tabOK 40 = true := by decide +kernel
private theorem tab6 : tabOK 48 = true := by decide +kernel
private theorem tab7 : tabOK 56 = true := by decide +kernel

private theorem tab_ok {j : ℕ} (hj : j < 57) :
    (decodes ((tab.getD ((BitVec.ofNat 32 (16 * j) + BitVec.ofNat 32 0).toNat % tab.length) 0).toNat) (2 * j - 80) &&
    decide (((List.range 15).map fun k =>
      (tab.getD ((BitVec.ofNat 32 (16 * j) + BitVec.ofNat 32 (k + 1)).toNat % tab.length) 0).toNat) = coefs j)) = true := by
  have h : tabOK (8 * (j / 8)) = true := by
    have : j / 8 < 8 := by omega
    generalize j / 8 = m at *
    interval_cases m
    exacts [tab0, tab1, tab2, tab3, tab4, tab5, tab6, tab7]
  have t := List.all_eq_true.1 h (j % 8) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [Nat.div_add_mod, decide_eq_false (not_le.2 hj), Bool.false_or] at t
  exact t

theorem row_at {j : ℕ} (hj : j < 57) :
    Fin64 (rowF tab (BitVec.ofNat 32 (16 * j)) 0) ∧ val (rowF tab (BitVec.ofNat 32 (16 * j)) 0) = 2 * j - 80 ∧
    ∀ (fma : Bool) (h : Binary64), polF fma tab (BitVec.ofNat 32 (16 * j)) h =
      est .nearest fma (pwF h) 4 (fls (coefs j)) := by
  have t := tab_ok hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨f, v⟩ := of_decodes t.1
  refine ⟨f, by rw [rowF, v]; push_cast; ring, fun fma h => ?_⟩
  rw [polF, ← t.2, fls, List.map_map]; rfl

/-! ## The main range -/

/-- One rounding, coarsely. -/
private theorem rn_err {r z : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) :
    |r - z| ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 1000 := by
  have := mη
  rw [mu] at h
  generalize η = e at *
  linarith only [h, this]

private theorem small : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 201 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- About a trivial zero: `h·p`. -/
theorem neg_end {h p : Binary64} {Z : ℝ} (fh : Fin64 h) (fp : Fin64 p) (hh : |val h| ≤ 1) (hp : |val p| ≤ 2 ^ 1000)
    (e : |val h * val p - Z| ≤ 1400 / 2 ^ 41 * |Z|) :
    Fin64 (h * p) ∧ |val (h * p) - Z| ≤ 1 / 2 ^ 30 * |Z| + 1 / 2 ^ 200 ∧ (Z = 0 → val (h * p) = 0) := by
  have hz : |val h * val p| ≤ 2 ^ 1000 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans hp
  obtain ⟨f, e1⟩ := mulM_err .nearest fh fp (by
    rw [m1023]; exact hz.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have e1 := rn_err e1
  change |val (h * p) - _| ≤ _ at e1
  refine ⟨f, ?_, fun h0 => ?_⟩
  swap
  · rw [h0, abs_zero, mul_zero, sub_zero] at e
    have e0 : val h * val p = 0 := abs_eq_zero.1 (le_antisymm e (abs_nonneg _))
    have v := (mulM_spec .nearest fh fp (by rw [e0, abs_zero]; positivity)).2
    rw [e0, roundAtM_of_onGrid _ onGrid_zero] at v
    exact v
  have t := abs_sub_le (val (h * p)) (val h * val p) Z
  have b := abs_le_of_sub e
  have s := small
  have s2 : (1 : ℝ) / 2 ^ 201 ≤ 1 / 2 ^ 200 := by norm_num
  have z0 := abs_nonneg Z
  linarith only [t, b, e1, e, s, s2, z0]

/-- About `c ≥ 0`: `1/(x - 1) + p`, with `D = ζ - 1/(x - 1)`. -/
theorem pos_end {x p : Binary64} {Z : ℝ} (fx : Fin64 x) (fp : Fin64 p) (hx : |val x| ≤ 100)
    (hw : 1 / 2 ^ 30 ≤ |val x - 1|) (hp : |val p| ≤ 3) (hZ : 1 / 28 ≤ |Z|)
    (e : |val p - (Z - 1 / (val x - 1))| ≤ 1 / 2 ^ 36) :
    Fin64 (c64 wOne / (x - c64 wOne) + p) ∧
      |val (c64 wOne / (x - c64 wOne) + p) - Z| ≤ 1 / 2 ^ 30 * |Z| + 1 / 2 ^ 200 := by
  obtain ⟨f1, v1⟩ : Fin64 (c64 wOne) ∧ val (c64 wOne) = 1 := by
    have := of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at this; exact this
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 40 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => by
    rw [m1023]; exact h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have s1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set w := val x - 1 with hwd
  have w1 : |w| ≤ 101 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [hx])
  obtain ⟨fd, ed⟩ := subM_err .nearest fx f1 (big (by rw [v1]; exact w1.trans (by norm_num)))
  have ed := rn_err ed
  change Fin64 (x - c64 wOne) at fd
  change |val (x - c64 wOne) - _| ≤ _ at ed
  rw [v1, ← hwd] at ed
  generalize x - c64 wOne = D at *
  set d := val D
  have hw0 : 0 < |w| := lt_of_lt_of_le (by positivity) hw
  have ed' : |d - w| ≤ 1 / 2 ^ 51 * |w| := by linarith only [ed, s1, hw]
  have dlo : |w| * (1 - 1 / 2 ^ 51) ≤ |d| := by
    have := abs_sub_abs_le_abs_sub w d
    rw [abs_sub_comm w d] at this
    linarith only [this, ed']
  have hd0 : 0 < |d| := lt_of_lt_of_le (mul_pos hw0 (by norm_num)) dlo
  have hd1 : d ≠ 0 := abs_pos.1 hd0
  have hw1 : w ≠ 0 := abs_pos.1 hw0
  -- the reciprocals
  have iw : |1 / w| ≤ 2 ^ 30 := by
    rw [abs_div, abs_one, div_le_iff₀ hw0]
    have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ 2 ^ 30)
    linarith only [this]
  have ei : |1 / d - 1 / w| ≤ 1 / 2 ^ 50 * |1 / w| := by
    have e1 : 1 / d - 1 / w = (w - d) / d * (1 / w) := by field_simp
    rw [e1, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_div, div_le_iff₀ hd0, abs_sub_comm]
    linarith only [ed', dlo, hw0]
  have id : |1 / d| ≤ 2 * |1 / w| := by
    have := abs_le_of_sub ei
    linarith only [this, abs_nonneg (1 / w)]
  obtain ⟨fq, vq⟩ := divM_spec .nearest (a := c64 wOne) (b := D) f1 fd hd1
    (big (by rw [v1]; exact id.trans (by linarith only [iw])))
  have eq := roundAtM_err .nearest (val (c64 wOne) / val D)
  rw [← vq] at eq
  have eq := rn_err eq
  change Fin64 (c64 wOne / D) at fq
  change |val (c64 wOne / D) - _| ≤ _ at eq
  rw [v1] at eq
  change |_ - 1 / d| ≤ 1 / 2 ^ 52 * |1 / d| + _ at eq
  generalize c64 wOne / D = q at *
  have eq' : |val q - 1 / w| ≤ 1 / 2 ^ 49 * |1 / w| + 1 / 2 ^ 90 := by
    have := abs_sub_le (val q) (1 / d) (1 / w)
    linarith only [this, eq, ei, id, s1, abs_nonneg (1 / w)]
  have bq := abs_le_of_sub eq'
  obtain ⟨fy, ey⟩ := addM_err .nearest fq fp (big ((abs_add_le _ _).trans (by linarith only [bq, iw, hp])))
  have ey := rn_err ey
  change Fin64 (q + p) at fy
  change |val (q + p) - _| ≤ _ at ey
  refine ⟨fy, ?_⟩
  have iZ : |1 / w| ≤ |Z| + 4 := by
    have h1 : 1 / w = Z - val p + (val p - (Z - 1 / w)) := by ring
    have h2 := abs_add_le (Z - val p) (val p - (Z - 1 / w))
    have h3 := abs_sub Z (val p)
    rw [← h1] at h2
    linarith only [h2, h3, hp, e]
  have t1 := abs_sub_le (val (q + p)) (val q + val p) Z
  have t2 := abs_add_le (val q - 1 / w) (val p - (Z - 1 / w))
  rw [show val q - 1 / w + (val p - (Z - 1 / w)) = val q + val p - Z by ring] at t2
  have t3 := abs_add_le (val q) (val p)
  have p0 : (0 : ℝ) ≤ 1 / 2 ^ 200 := by positivity
  linarith only [t1, t2, t3, ey, bq, eq', iZ, e, hp, hZ, s1, p0]

/-- **The value that the program rounds.** -/
theorem main_spec (fma : Bool) {x : Binary32} (hx : F32.Fin32 x) (h1 : -80 ≤ F32.val x) (h2 : F32.val x < 32)
    (h3 : F32.val x ≠ 1) :
    Fin64 (mainF fma tab (extF x)) ∧
      |val (mainF fma tab (extF x)) - zetaR (F32.val x)| ≤ 1 / 2 ^ 30 * |zetaR (F32.val x)| + 1 / 2 ^ 200 ∧
      (zetaR (F32.val x) = 0 → val (mainF fma tab (extF x)) = 0) := by
  obtain ⟨fx, vx⟩ := ext_spec hx
  obtain ⟨j, hj, hr, hh, hg⟩ := red hx h1 h2
  obtain ⟨fc, vc, hpol⟩ := row_at hj
  have hx128 : |val (extF x)| ≤ 100 := by rw [vx, abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨fh, vh⟩ := subM_exact .nearest fx fc (by
    rw [vx, vc, m1023]; exact hh.trans (one_le_pow₀ (by norm_num))) (by rw [vx, vc]; exact hg)
  rw [vx, vc] at vh
  unfold mainF
  dsimp only
  rw [hr, hpol]
  change Fin64 (extF x - rowF tab (BitVec.ofNat 32 (16 * j)) 0) at fh
  change val (extF x - rowF tab (BitVec.ofNat 32 (16 * j)) 0) = _ at vh
  generalize extF x - rowF tab (BitVec.ofNat 32 (16 * j)) 0 = h at *
  have hh' : |val h| ≤ 1 := by rw [vh]; exact hh
  have hs : 2 * (j : ℝ) - 80 + val h = F32.val x := by rw [vh]; ring
  have hn : (BitVec.ofNat 32 (16 * j)).toNat = 16 * j := by rw [BitVec.toNat_ofNat]; omega
  rw [hn, show (640#32).toNat = 640 from rfl]
  by_cases hj40 : j < 40
  · rw [ite_eq_left (by omega)]
    obtain ⟨f, e, b⟩ := F32.neg_cells j hj40 .nearest fma hh' (pwF_spec fh hh')
    rw [hs] at e
    exact neg_end fh f hh' b e
  · rw [ite_eq_right (by omega)]
    obtain ⟨C, hC⟩ := F32.pos_cells (j - 40) (by omega)
    rw [show 40 + (j - 40) = j by omega] at hC
    obtain ⟨f, e, b⟩ := cell_pos emData_ok hC (not_lt.1 hj40) .nearest fma hh' (by rw [hs]; exact h3)
      (pwF_spec fh hh')
    rw [hs] at e
    have hZ : 1 / 28 ≤ |zetaR (F32.val x)| := by
      rcases lt_or_gt_of_ne h3 with h | h
      · have hj' : (40 : ℝ) ≤ j := by exact_mod_cast not_lt.1 hj40
        have := lowOK_spec emData_ok low_ok (s := F32.val x)
          (by linarith only [hs, (abs_le.1 hh').1, hj']) h
        rw [abs_of_neg (by linarith only [this])]; linarith only [this]
      · have := one_le_zetaR h
        rw [abs_of_pos (by linarith only [this])]; linarith only [this]
    have hw : 1 / 2 ^ 30 ≤ |val (extF x) - 1| := by
      rw [vx]
      by_cases hf : 1 / 2 ≤ |F32.val x|
      · obtain ⟨n, hn⟩ := half_grid hx hf
        have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
        have e1 : F32.val x - 1 = ((n - 2 ^ 24 : ℤ) : ℝ) * (1 / 2 ^ 24) := by rw [hn, e24]; push_cast; ring
        have n0 : n - 2 ^ 24 ≠ 0 := by
          intro h0; rw [h0, Int.cast_zero, zero_mul] at e1; exact h3 (by linarith only [e1])
        have n1 : (1 : ℝ) ≤ |((n - 2 ^ 24 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs n0
        rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 24)]
        have := mul_le_mul_of_nonneg_right n1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24)
        exact le_trans (by norm_num) this
      · have := (abs_lt.1 (not_le.1 hf)).2
        rw [abs_of_neg (by linarith only [this])]
        exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2) (by linarith only [this])
    obtain ⟨g1, g2⟩ := pos_end fx f hx128 hw b hZ (by rw [vx]; exact e)
    exact ⟨g1, g2, fun h0 => absurd hZ (by rw [h0, abs_zero]; norm_num)⟩

end Mathri.Special.RiemannZeta
