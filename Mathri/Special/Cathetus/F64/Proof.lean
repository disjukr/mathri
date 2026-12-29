/-
**`cathetus` in binary64 is within one ulp** (`cathF_spec`), with FMA and without, on every input.
-/
module

public import Mathri.Special.Cathetus.F64.Fn
import Mathri.Special.F64.RootScale
import Mathri.F64.FastSum
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Cathetus.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Hypot (IsInf64)
open Mathri.Hypot.F64 (wAbs)
open Mathri.Special.RootFaithful

set_option exponentiation.threshold 2000

/-- The errors of the two products and sums of the radicand, with FMA. -/
private theorem err_fma {s sl t tl x d1 d2 : ℝ} (hx : 0 ≤ x) (h1 : |sl * t| ≤ x / 2 ^ 52)
    (h2 : |s * tl| ≤ x / 2 ^ 52) (h3 : |sl * tl| ≤ x / 2 ^ 104)
    (hd1 : |d1| ≤ |sl * t| / 2 ^ 53 + x / 2 ^ 200)
    (hd2 : |d2| ≤ |s * tl + (sl * t + d1)| / 2 ^ 53 + x / 2 ^ 200) :
    |(s * t + (s * tl + (sl * t + d1) + d2)) - (s + sl) * (t + tl)| ≤ 2 * x / 2 ^ 103 := by
  have b1 : |d1| ≤ x / 2 ^ 105 + x / 2 ^ 200 := by linarith only [hd1, h1]
  have b2 : |s * tl + (sl * t + d1)| ≤ x / 2 ^ 51 + |d1| := by
    have := abs_add_le (s * tl) (sl * t + d1)
    have := abs_add_le (sl * t) d1
    linarith only [‹|s * tl + (sl * t + d1)| ≤ _›, this, h1, h2]
  have b3 : |d2| ≤ x / 2 ^ 104 + |d1| / 2 ^ 53 + x / 2 ^ 200 := by linarith only [hd2, b2]
  have e : (s * t + (s * tl + (sl * t + d1) + d2)) - (s + sl) * (t + tl) = d1 + d2 - sl * tl := by ring
  rw [e]
  have := abs_sub (d1 + d2) (sl * tl)
  have := abs_add_le d1 d2
  linarith only [‹|d1 + d2 - sl * tl| ≤ _›, this, h3, b1, b3, hx]

/-- The same without FMA: `e` the exact error of `p = st - e`. -/
private theorem err_nf {s sl t tl x e d1 d2 d3 d4 : ℝ} (hx : 0 ≤ x) (h1 : |sl * t| ≤ x / 2 ^ 52)
    (h2 : |s * tl| ≤ x / 2 ^ 52) (h3 : |sl * tl| ≤ x / 2 ^ 104)
    (he : |e| ≤ x / 2 ^ 53 + x / 2 ^ 200)
    (hd1 : |d1| ≤ |s * tl| / 2 ^ 53 + x / 2 ^ 200) (hd2 : |d2| ≤ |sl * t| / 2 ^ 53 + x / 2 ^ 200)
    (hd3 : |d3| ≤ |s * tl + d1 + (sl * t + d2)| / 2 ^ 53 + x / 2 ^ 200)
    (hd4 : |d4| ≤ |e + (s * tl + d1 + (sl * t + d2) + d3)| / 2 ^ 53 + x / 2 ^ 200) :
    |(s * t - e + (e + (s * tl + d1 + (sl * t + d2) + d3) + d4)) - (s + sl) * (t + tl)| ≤
      3 * x / 2 ^ 103 := by
  have b1 : |d1| ≤ x / 2 ^ 105 + x / 2 ^ 200 := by linarith only [hd1, h2]
  have b2 : |d2| ≤ x / 2 ^ 105 + x / 2 ^ 200 := by linarith only [hd2, h1]
  have b0 : |s * tl + d1 + (sl * t + d2)| ≤ x / 2 ^ 51 + x / 2 ^ 103 := by
    have := abs_add_le (s * tl + d1) (sl * t + d2)
    have := abs_add_le (s * tl) d1
    have := abs_add_le (sl * t) d2
    linarith only [‹|s * tl + d1 + (sl * t + d2)| ≤ _›, ‹|s * tl + d1| ≤ _›, this, h1, h2, b1, b2, hx]
  have b3 : |d3| ≤ x / 2 ^ 104 + x / 2 ^ 150 := by linarith only [hd3, b0, hx]
  have b4 : |e + (s * tl + d1 + (sl * t + d2) + d3)| ≤ x / 2 ^ 50 := by
    have := abs_add_le e (s * tl + d1 + (sl * t + d2) + d3)
    have := abs_add_le (s * tl + d1 + (sl * t + d2)) d3
    linarith only [‹|e + _| ≤ _›, this, b0, b3, he, hx]
  have b5 : |d4| ≤ x / 2 ^ 103 + x / 2 ^ 200 := by linarith only [hd4, b4]
  have e' : (s * t - e + (e + (s * tl + d1 + (sl * t + d2) + d3) + d4)) - (s + sl) * (t + tl) =
      d1 + d2 + d3 + d4 - sl * tl := by ring
  rw [e']
  have := abs_sub (d1 + d2 + d3 + d4) (sl * tl)
  have := abs_add_le (d1 + d2 + d3) d4
  have := abs_add_le (d1 + d2) d3
  have := abs_add_le d1 d2
  linarith only [‹|d1 + d2 + d3 + d4 - sl * tl| ≤ _›, ‹|d1 + d2 + d3 + d4| ≤ _›, ‹|d1 + d2 + d3| ≤ _›,
    this, h3, b1, b2, b3, b5, hx]

/-- A rounding error, with the absolute term below `x / 2^200`. -/
private theorem rnd_err {z x : ℝ} (hx : (2 : ℝ) ^ (-860 : ℤ) ≤ x) :
    ∃ d, Model.roundAt fmt z = z + d ∧ |d| ≤ |z| / 2 ^ 53 + x / 2 ^ 200 := by
  refine ⟨Model.roundAt fmt z - z, by ring, ?_⟩
  refine (round_err z).trans (add_le_add ?_ ?_)
  · rw [u, zpow_neg, ← div_eq_inv_mul]; norm_num
  · have : η ≤ 2 ^ (-860 : ℤ) / 2 ^ 200 := by norm_num [η]
    exact this.trans (by gcongr)

private theorem le_1023 {v : ℝ} (h : |v| ≤ 2 ^ (1000 : ℤ)) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem abs_le_1000 {v : ℝ} (h : |v| ≤ 2 ^ (900 : ℤ)) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

set_option maxRecDepth 8000 in
/-- **The core**, for `0 ≤ b < a` with `a` in `[2^-400, 2^400]`: the root of a radicand within
`2^-101` of `a² − b²`, exact when `b = 0`. -/
private theorem core_spec (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : (2 : ℝ) ^ (-400 : ℤ) ≤ val a) (ha1 : val a ≤ 2 ^ (400 : ℤ)) (hb0 : 0 ≤ val b)
    (hba : val b < val a) :
    ∃ v, Fin64 (coreW nf a b) ∧ val (coreW nf a b) = Model.roundAt fmt v ∧
      |v - (val a ^ 2 - val b ^ 2)| ≤ (val a ^ 2 - val b ^ 2) / 2 ^ 101 ∧
      (val b = 0 → v = val a ^ 2) ∧ (2 : ℝ) ^ (-860 : ℤ) ≤ val a ^ 2 - val b ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = val a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = val b := ⟨_, rfl⟩
  have gA : OnGrid A := hA ▸ onGrid_val fa
  have gB : OnGrid B := hB ▸ onGrid_val fb
  have A0 : 0 < A := hA ▸ (two_zpow_pos _).trans_le ha0
  have A1 : A ≤ 2 ^ (400 : ℤ) := hA ▸ ha1
  have B0 : 0 ≤ B := hB ▸ hb0
  have BA : B < A := by rw [hA, hB]; exact hba
  have p4 := two_zpow_pos (400 : ℤ)
  have e401 : (2 : ℝ) ^ (401 : ℤ) = 2 * 2 ^ (400 : ℤ) := by
    rw [show (401 : ℤ) = 400 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have p401 : (2 : ℝ) ^ (401 : ℤ) ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- `a - b` is at least `2^-453`
  have gap : (2 : ℝ) ^ (-453 : ℤ) ≤ A - B := by
    by_cases h : A ≤ 2 * B
    · have hBl : (2 : ℝ) ^ (-401 : ℤ) ≤ |B| := by
        rw [abs_of_nonneg B0]
        have : (2 : ℝ) ^ (-400 : ℤ) = 2 * 2 ^ (-401 : ℤ) := by
          rw [show (-400 : ℤ) = -401 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
        linarith only [this, h, hA ▸ ha0]
      obtain ⟨n, hn⟩ := grid_mult gB hBl
      obtain ⟨m, hm⟩ := grid_mult gA (k := -401) (by
        rw [abs_of_pos A0]
        exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (hA ▸ ha0))
      have pg := two_zpow_pos (-401 - 52)
      rw [show (-453 : ℤ) = -401 - 52 by norm_num, hm, hn, ← sub_mul, ← Int.cast_sub]
      refine le_mul_of_one_le_left pg.le ?_
      have : (0 : ℝ) < ((m - n : ℤ) : ℝ) := by
        refine pos_of_mul_pos_left (b := (2 : ℝ) ^ (-401 - 52 : ℤ)) ?_ pg.le
        rw [Int.cast_sub, sub_mul, ← hm, ← hn]; linarith only [BA]
      have : (0 : ℤ) < m - n := by exact_mod_cast this
      exact_mod_cast (show (1 : ℤ) ≤ m - n by omega)
    · have : (2 : ℝ) ^ (-453 : ℤ) ≤ 2 ^ (-401 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have e : (2 : ℝ) ^ (-400 : ℤ) = 2 * 2 ^ (-401 : ℤ) := by
        rw [show (-400 : ℤ) = -401 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
      linarith only [this, e, not_le.1 h, hA ▸ ha0]
  have g453 : OnGrid ((2 : ℝ) ^ (-453 : ℤ)) := by
    simpa using onGrid_of_int 1 (-453) (by norm_num) (by norm_num)
  -- the exact difference
  have gA2 : OnGrid (val a / 2) := by
    rw [← hA, div_eq_mul_inv, ← zpow_neg_one]
    exact onGrid_scale_down gA (k := -400) (by rw [abs_of_pos A0, hA]; exact ha0) (by norm_num)
  obtain ⟨fs, vs, fsl, vsl⟩ := diff_exact fa fb hb0 hba.le
    (ha1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) gA2
  rw [← hA, ← hB] at vs vsl
  have s0 : (2 : ℝ) ^ (-453 : ℤ) ≤ val (a - b) := by
    rw [vs, ← roundAt_of_onGrid g453]; exact Model.roundAt_mono fmt gap
  have s1 : val (a - b) ≤ A := by
    rw [vs]
    conv_rhs => rw [← roundAt_of_onGrid gA]
    exact Model.roundAt_mono fmt (by linarith only [B0])
  -- the sum and its error
  have ft : Fin64 (a + b) := add_fin fa fb (abs_le_1000 (by
    rw [← hA, ← hB, abs_of_nonneg (by linarith only [A0, B0])]
    linarith only [A1, BA, e401, p401]))
  have vt := add_val ft
  rw [← hA, ← hB] at vt
  have t0 : A ≤ val (a + b) := by
    rw [vt]
    conv_lhs => rw [← roundAt_of_onGrid gA]
    exact Model.roundAt_mono fmt (by linarith only [B0])
  have t1 : val (a + b) ≤ 2 ^ (401 : ℤ) := by
    have g : OnGrid ((2 : ℝ) ^ (401 : ℤ)) := by
      simpa using onGrid_of_int 1 401 (by norm_num) (by norm_num)
    rw [vt, ← roundAt_of_onGrid g]
    exact Model.roundAt_mono fmt (by linarith only [A1, BA, e401])
  obtain ⟨ftl, vtl⟩ := f2s fa fb ft (by rw [← hA, ← hB]; exact vt) hb0 (.inl hba.le)
    (ha1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    (hba.le.trans (ha1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  rw [← hA, ← hB] at vtl
  -- the four numbers
  obtain ⟨S, hS⟩ : ∃ S, S = val (a - b) := ⟨_, rfl⟩
  obtain ⟨SL, hSL⟩ : ∃ SL, SL = val ((a - (a - b)) - b) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = val (a + b) := ⟨_, rfl⟩
  obtain ⟨TL, hTL⟩ : ∃ TL, TL = val (b - ((a + b) - a)) := ⟨_, rfl⟩
  rw [← hSL, ← hS] at vsl
  rw [← hTL, ← hT] at vtl
  rw [← hS] at vs s0 s1
  rw [← hT] at vt t0 t1
  have S0 : 0 < S := (two_zpow_pos _).trans_le s0
  have T0 : 0 < T := A0.trans_le t0
  have T400 : (2 : ℝ) ^ (-400 : ℤ) ≤ T := (hA ▸ ha0).trans t0
  have esum : S + SL = A - B := by linarith only [vsl]
  have etum : T + TL = A + B := by linarith only [vtl]
  have eprod : (S + SL) * (T + TL) = A ^ 2 - B ^ 2 := by rw [esum, etum]; ring
  -- the errors are below the last place
  have half : ∀ z E : ℝ, |E| ≤ u * |z| + η → (2 : ℝ) ^ (-453 : ℤ) ≤ z →
      |E| ≤ z / 2 ^ 53 + z / 2 ^ 100 := by
    intro z E h hz
    have z0 : 0 < z := (two_zpow_pos _).trans_le hz
    have h1 : η ≤ 2 ^ (-453 : ℤ) / 2 ^ 100 := by norm_num [η]
    have h2 : u * |z| = z / 2 ^ 53 := by rw [u, abs_of_pos z0, zpow_neg, ← div_eq_inv_mul]; norm_num
    have h3 : η ≤ z / 2 ^ 100 := h1.trans (by gcongr)
    rw [h2] at h
    exact h.trans (by linarith only [h3])
  have hsl : |SL| ≤ S / 2 ^ 52 := by
    have h1 : |SL| ≤ (A - B) / 2 ^ 53 + (A - B) / 2 ^ 100 := by
      refine half _ _ ?_ gap
      have := round_err (A - B)
      rw [← vs, abs_sub_comm] at this
      rwa [show SL = A - B - S by linarith only [esum]]
    have h2 : A - B ≤ S + |SL| := by linarith only [esum, le_abs_self SL]
    linarith only [h1, h2, abs_nonneg SL]
  have htl : |TL| ≤ T / 2 ^ 52 := by
    have h1 : |TL| ≤ (A + B) / 2 ^ 53 + (A + B) / 2 ^ 100 := by
      refine half _ _ ?_ (by
        have : (2 : ℝ) ^ (-453 : ℤ) ≤ 2 ^ (-400 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        linarith only [this, hA ▸ ha0, B0])
      have := round_err (A + B)
      rw [← vt, abs_sub_comm] at this
      rwa [show TL = A + B - T by linarith only [etum]]
    have h2 : A + B ≤ T + |TL| := by linarith only [etum, le_abs_self TL]
    linarith only [h1, h2, abs_nonneg TL]
  obtain ⟨x, hx⟩ : ∃ x, x = S * T := ⟨_, rfl⟩
  have x0 : 0 < x := hx ▸ mul_pos S0 T0
  have x860 : (2 : ℝ) ^ (-860 : ℤ) ≤ x / 2 := by
    have : (2 : ℝ) ^ (-860 : ℤ) * 2 ≤ 2 ^ (-453 : ℤ) * 2 ^ (-400 : ℤ) := by
      rw [← zpow_add_one₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := this.trans (mul_le_mul s0 T400 (two_zpow_pos _).le S0.le)
    rw [← hx] at this
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 this
  have x860' : (2 : ℝ) ^ (-860 : ℤ) ≤ x := x860.trans (half_le_self x0.le)
  have x900 : x ≤ 2 ^ (900 : ℤ) := by
    have e : (2 : ℝ) ^ (400 : ℤ) * 2 ^ (401 : ℤ) = 2 ^ (801 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    rw [hx]
    exact (mul_le_mul (s1.trans A1) t1 T0.le p4.le).trans
      (e ▸ zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have h1 : |SL * T| ≤ x / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos T0, hx]
    exact (mul_le_mul_of_nonneg_right hsl T0.le).trans_eq (by ring)
  have h2 : |S * TL| ≤ x / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos S0, hx]
    exact (mul_le_mul_of_nonneg_left htl S0.le).trans_eq (by ring)
  have h3 : |SL * TL| ≤ x / 2 ^ 104 := by
    rw [abs_mul, hx]
    exact (mul_le_mul hsl htl (abs_nonneg _) (by positivity)).trans_eq (by ring)
  -- `a² - b²` is nearly `x`
  have low : x * (1 - 1 / 2 ^ 49) ≤ A ^ 2 - B ^ 2 := by
    have e : (S + SL) * (T + TL) = x + S * TL + SL * T + SL * TL := by rw [hx]; ring
    rw [← eprod, e]
    have b1 := (abs_le.1 h1).1
    have b2 := (abs_le.1 h2).1
    have b3 := (abs_le.1 h3).1
    linarith only [b1, b2, b3, x0]
  have N860 : (2 : ℝ) ^ (-860 : ℤ) ≤ A ^ 2 - B ^ 2 := by
    refine x860.trans (le_trans ?_ low); linarith only [x0]
  have bSL : |SL| ≤ 2 ^ (400 : ℤ) := by linarith only [hsl, s1, A1, S0]
  have bTL : |TL| ≤ 2 ^ (401 : ℤ) := by linarith only [htl, t1, T0]
  have fin : ∀ {w : ℝ}, |w| ≤ 8 * x → |w| ≤ 2 ^ (1023 : ℤ) := fun {w} h => by
    have e : (8 : ℝ) * 2 ^ (900 : ℤ) = 2 ^ (903 : ℤ) := by
      rw [show (903 : ℤ) = 900 + 3 by norm_num, zpow_add₀ (by norm_num), mul_comm]; norm_num
    exact h.trans ((mul_le_mul_of_nonneg_left x900 (by norm_num)).trans
      (e ▸ zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  -- the radicand
  have main : ∃ v, Fin64 (coreW nf a b) ∧ val (coreW nf a b) = Model.roundAt fmt v ∧
      |v - (A ^ 2 - B ^ 2)| ≤ 3 * x / 2 ^ 103 ∧ (B = 0 → v = A ^ 2) := by
    have zeroB : B = 0 → S = A ∧ SL = 0 ∧ T = A ∧ TL = 0 := fun h => by
      have es : S = A := by rw [vs, h, sub_zero, roundAt_of_onGrid gA]
      have et : T = A := by rw [vt, h, add_zero, roundAt_of_onGrid gA]
      exact ⟨es, by linarith only [esum, es, h], et, by linarith only [etum, et, h]⟩
    cases nf with
    | false =>
      -- `sl·t`
      have fm : Fin64 ((a - (a - b) - b) * (a + b)) := mul_fin fsl ft (by
        rw [← hSL, ← hT]; exact fin (by linarith only [h1, x0]))
      have vm := mul_val fm
      rw [← hSL, ← hT] at vm
      obtain ⟨d1, e1, hd1⟩ := rnd_err (z := SL * T) x860'
      rw [e1] at vm
      have hm : |SL * T + d1| ≤ x := by
        have := abs_add_le (SL * T) d1
        linarith only [this, hd1, h1, x0]
      have fc : Fin64 (ExecFloat.Binary.fma (a - b) (b - (a + b - a)) ((a - (a - b) - b) * (a + b))) :=
        fma_fin fs ftl fm (by
          rw [← hS, ← hTL, vm]
          refine fin ?_
          have := abs_add_le (S * TL) (SL * T + d1)
          linarith only [this, h2, hm, x0])
      have vc := fma_val fc
      rw [← hS, ← hTL, vm] at vc
      obtain ⟨d2, e2, hd2⟩ := rnd_err (z := S * TL + (SL * T + d1)) x860'
      rw [e2] at vc
      have hc : |S * TL + (SL * T + d1) + d2| ≤ 2 * x := by
        have := abs_add_le (S * TL + (SL * T + d1)) d2
        have := abs_add_le (S * TL) (SL * T + d1)
        linarith only [‹|S * TL + (SL * T + d1) + d2| ≤ _›, this, hd2, h2, hm, x0]
      have fw : Fin64 (coreW false a b) := fma_fin fs ft fc (by
        rw [← hS, ← hT, vc, ← hx]
        refine fin ?_
        have := abs_add_le x (S * TL + (SL * T + d1) + d2)
        rw [abs_of_pos x0] at this
        linarith only [this, hc, x0])
      have vw : val (coreW false a b) = Model.roundAt fmt (S * T + (S * TL + (SL * T + d1) + d2)) := by
        have := fma_val (show Fin64 (ExecFloat.Binary.fma (a - b) (a + b)
          (ExecFloat.Binary.fma (a - b) (b - (a + b - a)) ((a - (a - b) - b) * (a + b)))) from fw)
        rwa [← hS, ← hT, vc] at this
      refine ⟨_, fw, vw, ?_, fun h => ?_⟩
      · have := err_fma (s := S) (sl := SL) (t := T) (tl := TL) (x := x) (d1 := d1) (d2 := d2)
          x0.le h1 h2 h3 hd1 hd2
        rw [eprod] at this
        exact this.trans (by linarith only [x0])
      · obtain ⟨es, el, et, etl⟩ := zeroB h
        have d1z : d1 = 0 := by
          have : Model.roundAt fmt (SL * T) = 0 := by
            rw [el, zero_mul]; exact roundAt_of_onGrid onGrid_zero
          rw [this, el, zero_mul, zero_add] at e1; exact e1.symm
        have d2z : d2 = 0 := by
          have z : S * TL + (SL * T + d1) = 0 := by rw [el, etl, d1z]; ring
          rw [z, roundAt_of_onGrid onGrid_zero, zero_add] at e2; exact e2.symm
        rw [es, et, el, etl, d1z, d2z]; ring
    | true =>
      have gs : (2 : ℝ) ^ (-484 : ℤ) ≤ |val (a - b)| := by
        rw [← hS, abs_of_pos S0]
        exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans s0
      have gt : (2 : ℝ) ^ (-484 : ℤ) ≤ |val (a + b)| := by
        rw [← hT, abs_of_pos T0]
        exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans T400
      have s5 : |val (a - b)| ≤ 2 ^ (500 : ℤ) := by
        rw [← hS, abs_of_pos S0]
        exact (s1.trans A1).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      have t5 : |val (a + b)| ≤ 2 ^ (500 : ℤ) := by
        rw [← hT, abs_of_pos T0]
        exact t1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      obtain ⟨fp, fe, ve⟩ := dkP_spec fs ft gs s5 gt t5 (by
        rw [← hS, ← hT, ← hx, abs_of_pos x0]
        exact x900.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      have vp := mul_val fp
      rw [← hS, ← hT, ← hx] at vp
      rw [← hS, ← hT, ← hx] at ve
      obtain ⟨e, he⟩ : ∃ e, e = val (dkP (a - b) (a + b) ((a - b) * (a + b))) := ⟨_, rfl⟩
      rw [← he] at ve
      have heb : |e| ≤ x / 2 ^ 53 + x / 2 ^ 200 := by
        obtain ⟨d, ed, hd⟩ := rnd_err (z := x) x860'
        rw [vp, ed] at ve
        rw [show e = -d by linarith only [ve], abs_neg]
        rwa [abs_of_pos x0] at hd
      have f1 : Fin64 ((a - b) * (b - (a + b - a))) := mul_fin fs ftl (by
        rw [← hS, ← hTL]; exact fin (by linarith only [h2, x0]))
      have f2 : Fin64 ((a - (a - b) - b) * (a + b)) := mul_fin fsl ft (by
        rw [← hSL, ← hT]; exact fin (by linarith only [h1, x0]))
      have v1 := mul_val f1
      have v2 := mul_val f2
      rw [← hS, ← hTL] at v1
      rw [← hSL, ← hT] at v2
      obtain ⟨d1, e1, hd1⟩ := rnd_err (z := S * TL) x860'
      obtain ⟨d2, e2, hd2⟩ := rnd_err (z := SL * T) x860'
      rw [e1] at v1
      rw [e2] at v2
      have m1 : |S * TL + d1| ≤ x := by
        have := abs_add_le (S * TL) d1
        linarith only [this, hd1, h2, x0]
      have m2 : |SL * T + d2| ≤ x := by
        have := abs_add_le (SL * T) d2
        linarith only [this, hd2, h1, x0]
      have m12 : |S * TL + d1 + (SL * T + d2)| ≤ 2 * x := by
        have := abs_add_le (S * TL + d1) (SL * T + d2)
        linarith only [this, m1, m2]
      have f3 : Fin64 ((a - b) * (b - (a + b - a)) + (a - (a - b) - b) * (a + b)) := add_fin f1 f2 (by
        rw [v1, v2]; exact fin (by linarith only [m12, x0]))
      have v3 := add_val f3
      rw [v1, v2] at v3
      obtain ⟨d3, e3, hd3⟩ := rnd_err (z := S * TL + d1 + (SL * T + d2)) x860'
      rw [e3] at v3
      have m3 : |S * TL + d1 + (SL * T + d2) + d3| ≤ 3 * x := by
        have := abs_add_le (S * TL + d1 + (SL * T + d2)) d3
        linarith only [this, hd3, m12, x0]
      have me : |e + (S * TL + d1 + (SL * T + d2) + d3)| ≤ 4 * x := by
        have := abs_add_le e (S * TL + d1 + (SL * T + d2) + d3)
        linarith only [this, heb, m3, x0]
      have f4 : Fin64 (dkP (a - b) (a + b) ((a - b) * (a + b)) +
          ((a - b) * (b - (a + b - a)) + (a - (a - b) - b) * (a + b))) := add_fin fe f3 (by
        rw [← he, v3]; exact fin (by linarith only [me, x0]))
      have v4 := add_val f4
      rw [← he, v3] at v4
      obtain ⟨d4, e4, hd4⟩ := rnd_err (z := e + (S * TL + d1 + (SL * T + d2) + d3)) x860'
      rw [e4] at v4
      have m4 : |e + (S * TL + d1 + (SL * T + d2) + d3) + d4| ≤ 5 * x := by
        have := abs_add_le (e + (S * TL + d1 + (SL * T + d2) + d3)) d4
        linarith only [this, hd4, me, x0]
      have pe : val ((a - b) * (a + b)) = x - e := by linarith only [ve]
      have fw : Fin64 (coreW true a b) := add_fin fp f4 (by
        rw [v4, pe]
        refine fin ?_
        have := abs_add_le (x - e) (e + (S * TL + d1 + (SL * T + d2) + d3) + d4)
        have := abs_sub x e
        rw [abs_of_pos x0] at this
        linarith only [‹|x - e + _| ≤ _›, this, heb, m4, x0])
      have vw : val (coreW true a b) =
          Model.roundAt fmt (S * T - e + (e + (S * TL + d1 + (SL * T + d2) + d3) + d4)) := by
        have := add_val (show Fin64 ((a - b) * (a + b) + (dkP (a - b) (a + b) ((a - b) * (a + b)) +
          ((a - b) * (b - (a + b - a)) + (a - (a - b) - b) * (a + b)))) from fw)
        rwa [v4, pe, hx] at this
      refine ⟨_, fw, vw, ?_, fun h => ?_⟩
      · have := err_nf (s := S) (sl := SL) (t := T) (tl := TL) (x := x) (e := e) (d1 := d1)
          (d2 := d2) (d3 := d3) (d4 := d4) x0.le h1 h2 h3 heb hd1 hd2 hd3 hd4
        rw [eprod] at this
        exact this
      · obtain ⟨es, el, et, etl⟩ := zeroB h
        have z0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
        have d1z : d1 = 0 := by
          rw [etl, mul_zero, z0, zero_add] at e1; exact e1.symm
        have d2z : d2 = 0 := by
          rw [el, zero_mul, z0, zero_add] at e2; exact e2.symm
        have d3z : d3 = 0 := by
          have z : S * TL + d1 + (SL * T + d2) = 0 := by rw [el, etl, d1z, d2z]; ring
          rw [z, z0, zero_add] at e3; exact e3.symm
        have d4z : d4 = 0 := by
          have z : e + (S * TL + d1 + (SL * T + d2) + d3) = e := by rw [el, etl, d1z, d2z, d3z]; ring
          have ge : OnGrid e := he ▸ onGrid_val fe
          rw [z, roundAt_of_onGrid ge] at e4
          linarith only [e4]
        rw [es, et, el, etl, d1z, d2z, d3z, d4z]; ring
  obtain ⟨v, fw, vw, hv, hz⟩ := main
  rw [← hA, ← hB]
  refine ⟨v, fw, vw, hv.trans ?_, hz, N860⟩
  have := mul_le_mul_of_nonneg_right low (show (0 : ℝ) ≤ 1 / 2 ^ 101 by positivity)
  linarith only [this, x0]

/-- The word of `|x|` and its magnitude. -/
theorem wAbs_val {x : Binary64} (hx : Fin64 x) :
    |val x| = wordVal (wAbs x).toNat ∧
      Fin64 (ExecFloat.Binary.ofNatBits (wAbs x).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (wAbs x).toNat : Binary64) = |val x| := by
  have e : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x
  refine ⟨e ▸ abs_eq_wordVal hx, ?_⟩
  exact Mathri.Hypot.F64.absW_spec hx

theorem w300lo : wordVal 0x2d30000000000000 = 2 ^ (-300 : ℤ) := by
  have := wordVal_pow (j := 723) (by norm_num)
  norm_num at this ⊢
  exact this

theorem w300hi : wordVal 0x52b0000000000000 = 2 ^ (300 : ℤ) := by
  have := wordVal_pow (j := 1323) (by norm_num)
  norm_num at this ⊢
  exact this

/-- The scales. -/
theorem scale_word (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2046) :
    Fin64 (ExecFloat.Binary.ofNatBits (j * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (j * 2 ^ 52) : Binary64) = 2 ^ ((j : ℤ) - 1023) := by
  have t : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (j * 2 ^ 52) : Binary64) = j * 2 ^ 52 :=
    toNatBits_ofNatBits64 _ (by omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits (j * 2 ^ 52) : Binary64) := by
    unfold Fin64
    rw [fin_iff_word64, t]; omega
  exact ⟨f, by rw [val_eq_wordVal f (by rw [t]; omega), t, wordVal_pow hj]⟩

set_option maxRecDepth 8000 in
/-- The scale by the word of `a`: `2^m`, taking `a` into the range of the core. -/
theorem scale_choice (wx : BitVec 64) (h0 : 0 < wx.toNat) (hw : wx.toNat < 0x7ff0000000000000) :
    ∃ m : ℤ, (m = 700 ∨ m = 0 ∨ m = -700) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (kW wx).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (kW wx).toNat : Binary64) = 2 ^ m ∧
      Fin64 (ExecFloat.Binary.ofNatBits (kiW wx).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (kiW wx).toNat : Binary64) = 2 ^ (-m) ∧
      (2 : ℝ) ^ (-400 : ℤ) ≤ wordVal wx.toNat * 2 ^ m ∧ wordVal wx.toNat * 2 ^ m ≤ 2 ^ (400 : ℤ) ∧
      (m = -700 → (2 : ℝ) ^ (300 : ℤ) ≤ wordVal wx.toNat) := by
  have s0 := scale_word 1723 (by norm_num) (by norm_num)
  have s1 := scale_word 1023 (by norm_num) (by norm_num)
  have s2 := scale_word 323 (by norm_num) (by norm_num)
  have n0 : (0x6bb0000000000000#64).toNat = 1723 * 2 ^ 52 := rfl
  have n1 : (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 := rfl
  have n2 : (0x1430000000000000#64).toNat = 323 * 2 ^ 52 := rfl
  have low : (2 : ℝ) ^ (-1074 : ℤ) ≤ wordVal wx.toNat := by
    have e : wordVal 1 = 2 ^ (-1074 : ℤ) := by
      unfold wordVal; rw [ite_eq_left (by norm_num), Nat.cast_one, one_mul]
    rw [← e]; exact wordVal_le h0
  have high : wordVal wx.toNat ≤ 2 ^ (1024 : ℤ) := by
    have e : wordVal (2047 * 2 ^ 52) = 2 ^ (1024 : ℤ) := by
      rw [wordVal_pow (by norm_num)]; norm_num
    rw [← e]; exact wordVal_le (by omega)
  have pm : ∀ i j : ℤ, (2 : ℝ) ^ i * 2 ^ j = 2 ^ (i + j) := fun i j => (zpow_add₀ (by norm_num) i j).symm
  have mono : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun h => zpow_le_zpow_right₀ (by norm_num) h
  unfold kW kiW
  simp only [decide_eq_true_eq, show (0x2d30000000000000#64).toNat = 0x2d30000000000000 from rfl,
    show (0x52b0000000000000#64).toNat = 0x52b0000000000000 from rfl]
  by_cases h1 : wx.toNat < 0x2d30000000000000
  · rw [ite_eq_left h1, ite_eq_left h1, n0, n2]
    have hi : wordVal wx.toNat ≤ 2 ^ (-300 : ℤ) := w300lo ▸ wordVal_le h1.le
    refine ⟨700, .inl rfl, s0.1, s0.2.trans (by norm_num), s2.1, s2.2.trans (by norm_num), ?_, ?_, by omega⟩
    · exact (mono (show (-400 : ℤ) ≤ -1074 + 700 by norm_num)).trans ((pm (-1074) 700).symm ▸
        mul_le_mul_of_nonneg_right low (two_zpow_pos _).le)
    · exact (mul_le_mul_of_nonneg_right hi (two_zpow_pos _).le).trans ((pm (-300) 700).trans_le (mono (show (-300 : ℤ) + 700 ≤ 400 by norm_num)))
  rw [ite_eq_right h1, ite_eq_right h1]
  have lo : (2 : ℝ) ^ (-300 : ℤ) ≤ wordVal wx.toNat := w300lo ▸ wordVal_le (not_lt.1 h1)
  by_cases h2 : wx.toNat < 0x52b0000000000000
  · rw [ite_eq_left h2, ite_eq_left h2, n1]
    have hi : wordVal wx.toNat ≤ 2 ^ (300 : ℤ) := w300hi ▸ wordVal_le h2.le
    refine ⟨0, .inr (.inl rfl), s1.1, s1.2.trans (by norm_num), s1.1, s1.2.trans (by norm_num), ?_, ?_, by omega⟩
    · rw [zpow_zero, mul_one]; exact (mono (by norm_num)).trans lo
    · rw [zpow_zero, mul_one]; exact hi.trans (mono (by norm_num))
  rw [ite_eq_right h2, ite_eq_right h2, n2, n0]
  have big : (2 : ℝ) ^ (300 : ℤ) ≤ wordVal wx.toNat := w300hi ▸ wordVal_le (not_lt.1 h2)
  refine ⟨-700, .inr (.inr rfl), s2.1, s2.2.trans (by norm_num), s0.1, s0.2.trans (by norm_num), ?_, ?_, fun _ => big⟩
  · exact (mono (show (-400 : ℤ) ≤ 300 + -700 by norm_num)).trans ((pm 300 (-700)).symm ▸
      mul_le_mul_of_nonneg_right big (two_zpow_pos _).le)
  · exact (mul_le_mul_of_nonneg_right high (two_zpow_pos _).le).trans ((pm 1024 (-700)).trans_le (mono (show (1024 : ℤ) + -700 ≤ 400 by norm_num)))

set_option maxRecDepth 8000 in
/-- **The clamped `b` of the scaled path**: `b` itself, scaled exactly, or `+0` where it does not
count. -/
theorem clamp_spec {x y : Binary64} (hy : Fin64 y) (xf : (wAbs x).toNat < 0x7ff0000000000000)
    {m : ℤ} (hm : m = 700 ∨ m = 0 ∨ m = -700) {A B : ℝ}
    (Abig : m = -700 → (2 : ℝ) ^ (300 : ℤ) ≤ wordVal (wAbs x).toNat) (hB : |val y| = B) (hA : |val x| = A)
    (eA : |val x| = wordVal (wAbs x).toNat) (eB : |val y| = wordVal (wAbs y).toNat) :
    ∃ B' : ℝ, Fin64 (ExecFloat.Binary.ofNatBits (bW (wAbs x) (wAbs y)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (bW (wAbs x) (wAbs y)).toNat : Binary64) = B' ∧
      OnGrid (B' * 2 ^ m) ∧ 0 ≤ B' ∧ B' ≤ B ∧ (B' = B ∨ B' = 0 ∧ B ≤ A / 2 ^ 59) := by
  obtain ⟨-, fb, vb⟩ := wAbs_val hy
  rw [hB] at vb
  have gB : OnGrid B := vb ▸ onGrid_val fb
  have B0 : 0 ≤ B := hB ▸ abs_nonneg _
  have t : (wAbs y + 0x3c0000000000000#64).toNat = (wAbs y).toNat + 60 * 2 ^ 52 := by
    rw [BitVec.toNat_add]
    have : (0x3c0000000000000#64).toNat = 60 * 2 ^ 52 := rfl
    have := (Mathri.Hypot.F64.fin_iff_wAbs y).1 hy
    omega
  unfold bW
  rw [t]
  simp only [decide_eq_true_eq]
  split_ifs with h
  · have z := zero64_spec
    refine ⟨0, z.1, z.2, by rw [zero_mul]; exact onGrid_zero, le_rfl, B0, .inr ⟨rfl, ?_⟩⟩
    rw [← hA, ← hB, eA, eB]; exact wordVal_gap h
  refine ⟨B, fb, vb, ?_, B0, le_rfl, .inl rfl⟩
  rcases hm with rfl | rfl | rfl
  · exact onGrid_scale_up gB (by norm_num)
  · rwa [zpow_zero, mul_one]
  -- large `a`: `b` is at least `a/2^62`
  have big := Abig rfl
  have h' : (wAbs x).toNat ≤ (wAbs y).toNat + 60 * 2 ^ 52 := not_lt.1 h
  have wx : 1323 * 2 ^ 52 ≤ (wAbs x).toNat := by
    by_contra c
    have := wordVal_lt (not_le.1 c)
    rw [show (1323 : ℕ) * 2 ^ 52 = 0x52b0000000000000 from rfl, w300hi] at this
    exact absurd big (not_le.2 this)
  have low := wordVal_close h' (by omega)
  rw [← eB, hB] at low
  refine onGrid_scale_down gB (k := 238) ?_ (by norm_num)
  rw [abs_of_nonneg B0]
  have e : (2 : ℝ) ^ (300 : ℤ) = 2 ^ (238 : ℤ) * 2 ^ 62 := by
    rw [show (300 : ℤ) = 238 + 62 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have := (e ▸ big).trans low
  exact le_of_mul_le_mul_right this (by positivity)

set_option maxRecDepth 8000 in
/-- **The scaled path**: any finite `|y| < |x|`. -/
private theorem scaled_spec (nf : Bool) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (hw : (wAbs y).toNat < (wAbs x).toNat) :
    Fin64 (scaledF nf (wAbs x) (wAbs y)) ∧
      |val (scaledF nf (wAbs x) (wAbs y)) - cath (val x) (val y)| ≤ ulp (cath (val x) (val y)) := by
  obtain ⟨eA, fa, va⟩ := wAbs_val hx
  obtain ⟨eB, fb, vb⟩ := wAbs_val hy
  obtain ⟨A, hA⟩ : ∃ A, A = |val x| := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = |val y| := ⟨_, rfl⟩
  have BA : B < A := by rw [hA, hB, eA, eB]; exact wordVal_lt hw
  have B0 : 0 ≤ B := hB ▸ abs_nonneg _
  have A0 : 0 < A := B0.trans_lt BA
  have gA : OnGrid A := hA ▸ va ▸ onGrid_val fa
  have gB : OnGrid B := hB ▸ vb ▸ onGrid_val fb
  have Amax : A ≤ (Model.posMaxFinite fmt).toReal := hA ▸ abs_val_le_max hx
  have xf : (wAbs x).toNat < 0x7ff0000000000000 := (Mathri.Hypot.F64.fin_iff_wAbs x).1 hx
  obtain ⟨m, hm, fK, vK, fKi, vKi, A400, A400', Abig⟩ := scale_choice (wAbs x) (by omega) xf
  rw [← eA, ← hA] at A400 A400'
  have pm := two_zpow_pos m
  have mono : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun h => zpow_le_zpow_right₀ (by norm_num) h
  -- the clamped `b`
  have hbq := clamp_spec (x := x) (y := y) hy xf hm Abig hB.symm hA.symm eA eB
  obtain ⟨B', fbq, vbq, gB', B'0, B'B, hB'⟩ := hbq
  -- the scaled operands
  have gA' : OnGrid (A * 2 ^ m) := by
    rcases hm with rfl | rfl | rfl
    · exact onGrid_scale_up gA (by norm_num)
    · rwa [zpow_zero, mul_one]
    exact onGrid_scale_down gA (k := 300) (by rw [abs_of_pos A0, hA, eA]; exact Abig rfl) (by norm_num)
  have B'A : B' * 2 ^ m < A * 2 ^ m := mul_lt_mul_of_pos_right (B'B.trans_lt BA) pm
  have B'0m : 0 ≤ B' * 2 ^ m := mul_nonneg B'0 pm.le
  have A1000 : A * 2 ^ m ≤ 2 ^ (1000 : ℤ) := A400'.trans (mono (by norm_num))
  have va' : val (ExecFloat.Binary.ofNatBits (wAbs x).toNat : Binary64) = A := hA ▸ va
  obtain ⟨fas, vas⟩ := scale_exact fa fK vK (va' ▸ gA') (by
    rw [va', abs_of_nonneg (B'0m.trans B'A.le)]; exact A1000)
  obtain ⟨fbs, vbs⟩ := scale_exact fbq fK vK (vbq ▸ gB') (by
    rw [vbq, abs_of_nonneg B'0m]; exact B'A.le.trans A1000)
  rw [va'] at vas
  rw [vbq] at vbs
  obtain ⟨v, fw, vw, hv, hz, N⟩ := core_spec nf fas fbs (vas ▸ A400) (vas ▸ A400')
    (vbs ▸ B'0m) (by rw [vas, vbs]; exact B'A)
  rw [vas, vbs] at hv N
  rw [vas, vbs] at hz
  -- the true radicand, scaled
  obtain ⟨h, hh⟩ : ∃ h, h = cath (val x) (val y) := ⟨_, rfl⟩
  have eS : val x ^ 2 - val y ^ 2 = A ^ 2 - B ^ 2 := by rw [hA, hB, sq_abs, sq_abs]
  have S0 : 0 < A ^ 2 - B ^ 2 := by
    have := pow_lt_pow_left₀ BA B0 two_ne_zero
    linarith only [this]
  have eh : h = Real.sqrt (A ^ 2 - B ^ 2) := by rw [hh, cath, eS]
  have h0 : 0 < h := eh ▸ Real.sqrt_pos.2 S0
  have hA' : h ≤ A := by
    rw [eh]
    exact (Real.sqrt_le_sqrt (by linarith only [sq_nonneg B])).trans_eq (Real.sqrt_sq A0.le)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (A * 2 ^ m) ^ 2 - (B * 2 ^ m) ^ 2 := ⟨_, rfl⟩
  have eY : Y = (A ^ 2 - B ^ 2) * (2 ^ m) ^ 2 := by rw [hY]; ring
  have Y0 : 0 < Y := eY ▸ mul_pos S0 (pow_pos pm 2)
  have sY : Real.sqrt Y = h * 2 ^ m := by
    rw [eY, Real.sqrt_mul S0.le, Real.sqrt_sq pm.le, eh]
  have hvY : |v - Y| ≤ Y / 2 ^ 100 ∧ (2 : ℝ) ^ (-902 : ℤ) ≤ Y ∧ v ≤ (A * 2 ^ m) ^ 2 * (1 + 1 / 2 ^ 100) ∧
      0 < v := by
    have Ad := pow_pos (B'0m.trans_lt B'A) 2
    have main : |v - Y| ≤ Y / 2 ^ 100 ∧ (2 : ℝ) ^ (-902 : ℤ) ≤ Y := by
      rcases hB' with e | ⟨e, small⟩
      · rw [e, ← hY] at hv N
        refine ⟨hv.trans ?_, (mono (by norm_num)).trans N⟩
        linarith only [Y0]
      · have ev : v = (A * 2 ^ m) ^ 2 := hz (by rw [e, zero_mul])
        have bs : (B * 2 ^ m) ^ 2 ≤ (A * 2 ^ m) ^ 2 / 2 ^ 118 := by
          have := pow_le_pow_left₀ (mul_nonneg B0 pm.le)
            (mul_le_mul_of_nonneg_right small pm.le) 2
          exact this.trans_eq (by ring)
        refine ⟨?_, ?_⟩
        · rw [ev, hY, show (A * 2 ^ m) ^ 2 - ((A * 2 ^ m) ^ 2 - (B * 2 ^ m) ^ 2) = (B * 2 ^ m) ^ 2 by ring,
            abs_of_nonneg (sq_nonneg _)]
          linarith only [bs, Ad]
        · have N' : (2 : ℝ) ^ (-860 : ℤ) ≤ (A * 2 ^ m) ^ 2 := by
            rwa [e, zero_mul, zero_pow two_ne_zero, sub_zero] at N
          have e2 : (2 : ℝ) ^ (-860 : ℤ) = 2 * 2 ^ (-861 : ℤ) := by
            rw [show (-860 : ℤ) = -861 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
          have : (2 : ℝ) ^ (-902 : ℤ) ≤ 2 ^ (-861 : ℤ) := mono (by norm_num)
          rw [hY]; linarith only [this, e2, N', bs, Ad]
    have b := abs_le.1 main.1
    have YA : Y ≤ (A * 2 ^ m) ^ 2 := by
      rw [hY]; linarith only [sq_nonneg (B * 2 ^ m)]
    exact ⟨main.1, main.2, by linarith only [b.2, YA], by linarith only [b.1, Y0]⟩
  obtain ⟨hvS, Y902, vA, v0⟩ := hvY
  obtain ⟨-, vsq, -, hz1⟩ := faithful_sqrt fw vw hvS Y902
  have hZ0 : ∃ Z, Z = coreF nf (ExecFloat.Binary.ofNatBits (wAbs x).toNat *
      ExecFloat.Binary.ofNatBits (kW (wAbs x)).toNat)
    (ExecFloat.Binary.ofNatBits (bW (wAbs x) (wAbs y)).toNat *
      ExecFloat.Binary.ofNatBits (kW (wAbs x)).toNat) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ := hZ0
  have fZ : Fin64 Z := by rw [hZ]; exact (faithful_sqrt fw vw hvS Y902).1
  have hzY : |val Z - h * 2 ^ m| ≤ ulp (h * 2 ^ m) := by rw [← sY, hZ]; exact hz1
  have Zle : val Z ≤ A * 2 ^ m := by
    rw [hZ]; unfold coreF; rw [vsq, vw]
    exact sqrt_le_of_sq gA' A400 (A400'.trans (mono (by norm_num))) v0 vA
  have powle : ∀ e : ℤ, -511 ≤ e → e ≤ 1000 → (2 : ℝ) ^ e ≤ h * 2 ^ m → (2 : ℝ) ^ e ≤ val Z := by
    intro e he he' hle
    rw [hZ]
    exact pow_le_sqrt vw hvS vsq he he' (sY ▸ hle) Y0
  have hm470 : (2 : ℝ) ^ (-451 : ℤ) ≤ h * 2 ^ m := by
    rw [← sY]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ Y902)
    rw [← zpow_natCast, ← zpow_mul]; exact mono (by norm_num)
  have Z470 : (2 : ℝ) ^ (-470 : ℤ) ≤ val Z :=
    powle _ (by norm_num) (by norm_num) ((mono (by norm_num)).trans hm470)
  have res : scaledF nf (wAbs x) (wAbs y) = Z * ExecFloat.Binary.ofNatBits (kiW (wAbs x)).toNat := by
    rw [hZ]; rfl
  rw [res, ← hh]
  rcases scale_back fZ fKi vKi h0 Z470 (by omega) (by omega) ((mono (by norm_num)).trans hm470) hzY (by
    intro hp
    rcases hm with rfl | rfl | rfl
    · exact powle _ (by norm_num) (by norm_num) hp
    · exact (mono (by norm_num)).trans Z470
    · exact (mono (by norm_num)).trans Z470) with ⟨f, -, e⟩ | ⟨-, big, -⟩
  · exact ⟨f, e⟩
  · exfalso
    have : val Z * 2 ^ (-m) ≤ A := by
      have := mul_le_mul_of_nonneg_right Zle (two_zpow_pos (-m)).le
      rwa [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at this
    exact absurd (this.trans Amax) (not_le.2 big)

set_option maxRecDepth 8000 in
/-- **`cathetus` in binary64**, with FMA and without: within one ulp. -/
theorem cathF_spec (nf : Bool) : Spec64 (cathF nf) 0 := by
  have xlt : ∀ x : Binary64, (wAbs x).toNat < 2 ^ 63 := fun x => by
    rw [show (wAbs x).toNat = _ from word64_abs_toNat x]; exact Nat.mod_lt _ (by norm_num)
  -- the test of the main path
  have test : ∀ x y : Binary64, (0x7fffffffffffffff#64).toNat <
      (((wAbs y - wAbs x) &&& (0x2d2fffffffffffff#64 - wAbs x)) &&&
        (wAbs x - 0x52b0000000000000#64)).toNat ↔
      (wAbs y).toNat < (wAbs x).toNat ∧ 0x2d30000000000000 ≤ (wAbs x).toNat ∧
        (wAbs x).toNat < 0x52b0000000000000 := by
    intro x y
    have hx := xlt x
    have hy := xlt y
    have top : ∀ d : BitVec 64, (0x7fffffffffffffff#64).toNat < d.toNat ↔ d.msb = true := fun d => by
      rw [BitVec.msb_eq_decide, decide_eq_true_eq]
      have : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
      omega
    have sub : ∀ a b : BitVec 64, a.toNat < 2 ^ 63 → b.toNat < 2 ^ 63 →
        ((a - b).msb = true ↔ a.toNat < b.toNat) := fun a b ha hb => by
      rw [BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toNat_sub]
      omega
    rw [top, BitVec.msb_and, BitVec.msb_and, Bool.and_eq_true, Bool.and_eq_true,
      sub _ _ hy hx, sub _ _ (by decide) hx, sub _ _ hx (by decide),
      show (0x2d2fffffffffffff#64).toNat = 0x2d30000000000000 - 1 from rfl,
      show (0x52b0000000000000#64).toNat = 0x52b0000000000000 from rfl]
    omega
  have w7 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  have nanq : ExecFloat.Binary.isNaN
      (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true := by decide
  have edge : ∀ x y : Binary64, ¬ ((wAbs y).toNat < (wAbs x).toNat ∧ 0x2d30000000000000 ≤ (wAbs x).toNat ∧
      (wAbs x).toNat < 0x52b0000000000000) → cathF nf x y = edgeF nf (wAbs x) (wAbs y) := by
    intro x y h
    unfold cathF
    rw [ite_eq_right (fun h' => h ((test x y).1 (of_decide_eq_true h')))]
  have fin := Mathri.Hypot.F64.fin_iff_wAbs
  have nanw : ∀ x : Binary64, ExecFloat.Binary.isNaN x = true → 0x7ff0000000000000 < (wAbs x).toNat := by
    intro x h
    have hf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) h
      exact Bool.false_ne_true (this.symm.trans hf)
    rw [fin] at hf
    refine lt_of_le_of_ne (not_lt.1 hf) (fun e => ?_)
    have e' : wAbs x = 0x7ff0000000000000#64 := BitVec.eq_of_toNat_eq e.symm
    have := congrArg BitVec.toNat e'
    rw [show (wAbs x).toNat = _ from word64_abs_toNat x, w7] at this
    have hw := toNatBits_lt64 x
    have : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by omega
    rcases this with h1 | h1 <;> rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1] at h <;>
      exact absurd h (by decide)
  have infw : ∀ x : Binary64, IsInf64 x → (wAbs x).toNat = 0x7ff0000000000000 := by
    rintro x (rfl | rfl) <;> decide
  refine ⟨fun x y hx hy hle => ?_, fun x y hx hy => ?_, fun x y hy => ?_, fun x y hn => ?_,
    fun x y hx hy hlt => ?_, fun x y hx hy heq => ?_⟩
  · have fx := (fin x).1 hx
    obtain ⟨eA, fa, va⟩ := wAbs_val hx
    obtain ⟨eB, fb, vb⟩ := wAbs_val hy
    rw [zpow_zero, one_mul]
    rcases eq_or_lt_of_le hle with e | e
    · have w : (wAbs y).toNat = (wAbs x).toNat := by
        rcases lt_trichotomy (wAbs y).toNat (wAbs x).toNat with c | c | c
        · have := wordVal_lt c; rw [← eA, ← eB] at this; exact absurd e this.ne
        · exact c
        · have := wordVal_lt c; rw [← eA, ← eB] at this; exact absurd e this.ne'
      have w' : wAbs x = wAbs y := BitVec.eq_of_toNat_eq w.symm
      rw [edge x y (by omega)]
      unfold edgeF
      simp only [decide_eq_true_eq, w7]
      rw [ite_eq_right (by omega), ite_eq_left w', ite_eq_left fx]
      have hc : cath (val x) (val y) = 0 := by
        rw [cath, ← sq_abs (val y), e, sq_abs, sub_self, Real.sqrt_zero]
      have z := zero64_spec
      refine ⟨z.1, ?_⟩
      have z' : val (ExecFloat.Binary.ofNatBits (0#64).toNat : Binary64) = 0 := z.2
      rw [z', hc, sub_self, abs_zero]
      obtain ⟨c, -, huc, -, -⟩ := ulp_spec (0 : ℝ)
      rw [huc]; exact (two_zpow_pos c).le
    have w : (wAbs y).toNat < (wAbs x).toNat := by
      by_contra c
      have := wordVal_le (not_lt.1 c)
      rw [← eA, ← eB] at this
      exact absurd e (not_lt.2 this)
    by_cases hr : 0x2d30000000000000 ≤ (wAbs x).toNat ∧ (wAbs x).toNat < 0x52b0000000000000
    · have eq : cathF nf x y = coreF nf (ExecFloat.Binary.ofNatBits (wAbs x).toNat)
          (ExecFloat.Binary.ofNatBits (wAbs y).toNat) := by
        unfold cathF
        rw [ite_eq_left (decide_eq_true ((test x y).2 ⟨w, hr⟩))]
      have lo : (2 : ℝ) ^ (-300 : ℤ) ≤ |val x| := by rw [eA, ← w300lo]; exact wordVal_le hr.1
      have hi : |val x| ≤ 2 ^ (300 : ℤ) := by rw [eA, ← w300hi]; exact wordVal_le hr.2.le
      have mono : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun h => zpow_le_zpow_right₀ (by norm_num) h
      obtain ⟨v, fw, vw, hv, -, N⟩ := core_spec nf fa fb (va ▸ (mono (by norm_num)).trans lo)
        (va ▸ hi.trans (mono (by norm_num))) (vb ▸ abs_nonneg _) (va ▸ vb ▸ e)
      rw [va, vb, sq_abs, sq_abs] at hv N
      have N0 : 0 < val x ^ 2 - val y ^ 2 := (two_zpow_pos _).trans_le N
      have hv' : |v - (val x ^ 2 - val y ^ 2)| ≤ (val x ^ 2 - val y ^ 2) / 2 ^ 100 :=
        hv.trans (by linarith only [N0])
      obtain ⟨f, -, -, b⟩ := faithful_sqrt fw vw hv' ((mono (by norm_num)).trans N)
      rw [eq]; exact ⟨f, b⟩
    · rw [edge x y (fun h => hr h.2)]
      have : edgeF nf (wAbs x) (wAbs y) = scaledF nf (wAbs x) (wAbs y) := by
        unfold edgeF
        simp only [decide_eq_true_eq, w7]
        rw [ite_eq_left w, ite_eq_left fx]
      rw [this]; exact scaled_spec nf hx hy w
  · have ix := infw x hx
    have fy := (fin y).1 hy
    rw [edge x y (by omega)]
    have ix' : wAbs x = 0x7ff0000000000000#64 := BitVec.eq_of_toNat_eq ix
    unfold edgeF
    simp only [decide_eq_true_eq, w7]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left ix']; rfl
  · have iy := infw y hy
    have hx' := xlt x
    rw [edge x y (by omega)]
    unfold edgeF
    simp only [decide_eq_true_eq, w7]
    split_ifs with a b c d e <;> first
      | exact nanq
      | omega
      | (have := congrArg BitVec.toNat ‹wAbs x = 0x7ff0000000000000#64›; rw [w7] at this; omega)
      | (have := congrArg BitVec.toNat ‹wAbs x = wAbs y›; omega)
  · have hn' : 0x7ff0000000000000 < (wAbs x).toNat ∨ 0x7ff0000000000000 < (wAbs y).toNat :=
      hn.imp (nanw x) (nanw y)
    rw [edge x y (by omega)]
    unfold edgeF
    simp only [decide_eq_true_eq, w7]
    split_ifs with a b c d e
    · omega
    · have := congrArg BitVec.toNat c; rw [w7] at this; omega
    · exact nanq
    · have := congrArg BitVec.toNat d; omega
    all_goals exact nanq
  · have fx := (fin x).1 hx
    have w : (wAbs x).toNat < (wAbs y).toNat := by
      by_contra c
      have := wordVal_le (not_lt.1 c)
      rw [← (wAbs_val hx).1, ← (wAbs_val hy).1] at this
      exact absurd hlt (not_lt.2 this)
    have ne : wAbs x ≠ wAbs y := fun h => by rw [h] at w; exact lt_irrefl _ w
    rw [edge x y (by omega)]
    unfold edgeF
    simp only [decide_eq_true_eq, w7]
    rw [ite_eq_right (by omega), ite_eq_right ne]; exact nanq
  · have fx := (fin x).1 hx
    have w : (wAbs x).toNat = (wAbs y).toNat := by
      rw [(wAbs_val hx).1, (wAbs_val hy).1] at heq
      rcases lt_trichotomy (wAbs x).toNat (wAbs y).toNat with c | c | c
      · exact absurd heq (wordVal_lt c).ne
      · exact c
      · exact absurd heq (wordVal_lt c).ne'
    have w' : wAbs x = wAbs y := BitVec.eq_of_toNat_eq w
    rw [edge x y (by omega)]
    unfold edgeF
    simp only [decide_eq_true_eq, w7]
    rw [ite_eq_right (by omega), ite_eq_left w', ite_eq_left fx]
    rfl

end Mathri.Special.Cathetus.F64
