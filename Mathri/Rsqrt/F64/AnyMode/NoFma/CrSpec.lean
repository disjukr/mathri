/-
`Mathri.Rsqrt.F64.AnyMode.NoFma.crFn` in the directed modes: NaN, or `1/√x` rounded in the mode (`crF_spec`),
and the entry of `Mathri.AltDir64` (`altDir`). On `y` in `[1/2, 2)` the product `p` and its correction are
within `2^-65` of `1/√y`, relative (`nearDD`), in every mode.
-/
module

public import Mathri.Rsqrt.F64.AnyMode.NoFma.CrFn
public import Mathri.Promise.AltDir64
public import Mathri.Rsqrt.Spec
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeZiv
import Mathri.F64.ModeOut
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Rsqrt.F64.AnyMode.NoFma

open Mathri Mathri.F64 Mathri.Rsqrt.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The relative error `2^-52` of a rounding in any mode, of a value of at most `B`, `B` not tiny. -/
private theorem rnd (m : Mode) {z B : ℝ} (hz : |z| ≤ B) (hB : (2 : ℝ) ^ (-600 : ℤ) ≤ B) :
    |Model.roundAt fmt z m - z| ≤ B / 2 ^ 51 := by
  refine (roundAtM_err m z).trans ?_
  have e1 : 2 * u * |z| ≤ B / 2 ^ 52 := by
    rw [show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num]; linarith only [hz]
  have e2 : 2 * η ≤ B / 2 ^ 52 := by
    have : 2 * η ≤ (2 : ℝ) ^ (-600 : ℤ) / 2 ^ 52 := by unfold η; norm_num
    exact this.trans (div_le_div_of_nonneg_right hB (by positivity))
  linarith only [e1, e2]

private theorem cap {z : ℝ} (hz : |z| ≤ 1000) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine hz.trans ((show (1000 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num).trans ?_)
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem const {w : ℕ} {q : ℚ} (h : decodes w q = true) {r : ℝ} (hr : (q : ℝ) = r) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary64) = r := by
  rw [← hr]; exact of_decodes h

/-- The product of two high halves is exact. -/
private theorem onGrid_hi_mul {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha : (2 : ℝ) ^ (-20 : ℤ) ≤ val a) (ha' : val a ≤ 2)
    (hb : (2 : ℝ) ^ (-20 : ℤ) ≤ val b) (hb' : val b ≤ 2) : OnGrid (val (hi26 a) * val (hi26 b)) := by
  have big : ∀ {c : Binary64}, Fin64 c → (2 : ℝ) ^ (-20 : ℤ) ≤ val c → val c ≤ 2 →
      ∃ (n : ℕ) (E : ℤ), val (hi26 c) = (n : ℝ) * 2 ^ E ∧ n < 2 ^ 26 ∧ -500 ≤ E := by
    intro c fc h0 h1
    obtain ⟨M, E, vx, m0, m1, -, -, -, vh⟩ := hi26_spec fc
      (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
    refine ⟨M / 2 ^ 27, E + 27, vh, by omega, ?_⟩
    by_contra h
    have h2 : (M : ℝ) < 2 ^ (53 : ℤ) := by
      rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℕ) : ℝ) by norm_num]; exact_mod_cast m1
    have h3 : val c < 2 ^ (53 : ℤ) * 2 ^ E := by
      rw [vx]; exact mul_lt_mul_of_pos_right h2 (two_zpow_pos _)
    rw [← zpow_add₀ (by norm_num)] at h3
    have h4 : (2 : ℝ) ^ (53 + E) ≤ 2 ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [h0, h3, h4]
  obtain ⟨n, E, e1, n1, E1⟩ := big fa ha ha'
  obtain ⟨n', E', e2, n2, E2⟩ := big fb hb hb'
  rw [e1, e2, show (n : ℝ) * 2 ^ E * ((n' : ℝ) * 2 ^ E') = (((n * n' : ℕ) : ℤ) : ℝ) * 2 ^ (E + E') by
    rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  refine onGrid_of_int _ _ ?_ (by omega)
  have : n * n' < 2 ^ 53 :=
    (Nat.mul_lt_mul'' n1 n2).trans_le (by norm_num)
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast this

private theorem two_pow_le (k : ℕ) (hk : k ≤ 500) : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 2 ^ k := by
  rw [show (1 : ℝ) / 2 ^ k = 2 ^ (-(k : ℤ)) by rw [zpow_neg, one_div, zpow_natCast]]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `sg = (sh² - y) + sl·(s + sh)` is `s² - y`, in every mode. -/
private theorem sg_err (m : Mode) {s sh sL y : Binary64} (fs : Fin64 s) (fsh : Fin64 sh)
    (fsl : Fin64 sL) (fy : Fin64 y) (vsl : val sL = val s - val sh)
    (gss : OnGrid (val sh * val sh)) (bsh : |val sh| ≤ 16 / 10) (bsl : |val sL| ≤ 1 / 2 ^ 24)
    (sumS : |val s + val sh| ≤ 32 / 10) (ssy : |val s * val s - val y| ≤ 1 / 2 ^ 46) :
    let sg := ExecFloat.Binary.add
      (ExecFloat.Binary.sub (ExecFloat.Binary.mul sh sh m) y m)
      (ExecFloat.Binary.mul sL (ExecFloat.Binary.add s sh m) m) m
    Fin64 sg ∧ |val sg - (val s * val s - val y)| ≤ 1 / 2 ^ 69 ∧ |val sg| ≤ 1 / 2 ^ 45 := by
  dsimp only
  have big : ∀ k : ℕ, k ≤ 500 → (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 2 ^ k := two_pow_le
  have shsh : |val sh * val sh| ≤ 3 := by
    rw [abs_mul]; exact (mul_le_mul bsh bsh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fg1, vg1⟩ := mulM_spec m fsh fsh (cap (shsh.trans (by norm_num)))
  rw [roundAtM_of_onGrid m gss] at vg1
  have slt : |val sL * (val s + val sh)| ≤ 1 / 2 ^ 22 := by
    have q : |val s + val sh| ≤ 32 / 10 := sumS
    rw [abs_mul]; exact (mul_le_mul bsl q (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have sq : val sh * val sh - val y = val s * val s - val y - val sL * (val s + val sh) := by
    rw [vsl]; ring
  have d1 : |val sh * val sh - val y| ≤ 1 / 2 ^ 21 := by
    rw [sq]; exact (abs_sub _ _).trans (by linarith only [ssy, slt])
  obtain ⟨fg2, vg2⟩ := subM_spec m fg1 fy (by
    rw [vg1]; exact cap (d1.trans (by norm_num)))
  rw [vg1] at vg2
  have eg2 := rnd m d1 (big 21 (by norm_num))
  rw [← vg2] at eg2
  obtain ⟨fg3, vg3⟩ := addM_spec m fs fsh (cap (sumS.trans (by norm_num)))
  have eg3 := rnd m sumS (B := 32 / 10) ((zpow_le_zpow_right₀ (by norm_num)
    (by norm_num : (-600 : ℤ) ≤ 1)).trans (by norm_num))
  rw [← vg3] at eg3
  set g1 := ExecFloat.Binary.mul sh sh m with hg1
  set g2 := ExecFloat.Binary.sub g1 y m with hg2
  set g3 := ExecFloat.Binary.add s sh m with hg3
  clear_value g1 g2 g3
  have bg3 : |val g3| ≤ 33 / 10 := by
    have h := abs_sub_abs_le_abs_sub (val g3) (val s + val sh)
    linarith only [h, eg3, sumS]
  have q4 : |val sL * val g3| ≤ 1 / 2 ^ 22 := by
    rw [abs_mul]; exact (mul_le_mul bsl bg3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fg4, vg4⟩ := mulM_spec m fsl fg3 (cap (q4.trans (by norm_num)))
  have eg4 := rnd m q4 (big 22 (by norm_num))
  rw [← vg4] at eg4
  set g4 := ExecFloat.Binary.mul sL g3 m with hg4
  clear_value g4
  have eg4' : |val g4 - val sL * (val s + val sh)| ≤ 1 / 2 ^ 71 := by
    have e : val g4 - val sL * (val s + val sh) =
        (val g4 - val sL * val g3) + val sL * (val g3 - (val s + val sh)) := by ring
    have q : |val sL * (val g3 - (val s + val sh))| ≤ 1 / 2 ^ 72 := by
      rw [abs_mul]; exact (mul_le_mul bsl eg3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [eg4, q])
  have esg0 : |val g2 + val g4 - (val s * val s - val y)| ≤ 1 / 2 ^ 70 := by
    have e : val g2 + val g4 - (val s * val s - val y) =
        (val g2 - (val sh * val sh - val y)) + (val g4 - val sL * (val s + val sh)) := by
      rw [sq]; ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [eg2, eg4'])
  have bg24 : |val g2 + val g4| ≤ 1 / 2 ^ 45 := by
    have h := abs_sub_abs_le_abs_sub (val g2 + val g4) (val s * val s - val y)
    linarith only [h, esg0, ssy]
  obtain ⟨fsg, vsg⟩ := addM_spec m fg2 fg4 (cap (bg24.trans (by norm_num)))
  have esg1 := rnd m bg24 (big 45 (by norm_num))
  rw [← vsg] at esg1
  show Fin64 (ExecFloat.Binary.add g2 g4 m) ∧ _
  set sg := ExecFloat.Binary.add g2 g4 m with hsg
  clear_value sg
  have esg : |val sg - (val s * val s - val y)| ≤ 1 / 2 ^ 69 := by
    have := abs_sub_le (val sg) (val g2 + val g4) (val s * val s - val y)
    linarith only [this, esg1, esg0]
  have bsg : |val sg| ≤ 1 / 2 ^ 45 := by
    have h := abs_sub_abs_le_abs_sub (val sg) (val s * val s - val y)
    linarith only [h, esg, ssy]
  exact ⟨fsg, esg, bsg⟩

/-- `dl = (sh·ph - 1) + (sh·pl + sl·p)` is `s·p - 1`, in every mode. -/
private theorem dl_err (m : Mode) {s p sh sL ph pL : Binary64} (fsh : Fin64 sh) (fph : Fin64 ph)
    (fsl : Fin64 sL) (fpl : Fin64 pL) (fp : Fin64 p) (vsl : val sL = val s - val sh)
    (vpl : val pL = val p - val ph) (gsp : OnGrid (val sh * val ph))
    (bsh : |val sh| ≤ 16 / 10) (bph : |val ph| ≤ 16 / 10) (bsl : |val sL| ≤ 1 / 2 ^ 24)
    (bpl : |val pL| ≤ 1 / 2 ^ 24) (bp : |val p| ≤ 16 / 10)
    (sp1 : |val s * val p - 1| ≤ 1 / 2 ^ 45) :
    let dl := ExecFloat.Binary.add
      (ExecFloat.Binary.sub (ExecFloat.Binary.mul sh ph m)
        (ExecFloat.Binary.ofNatBits wOne64 : Binary64) m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul sh pL m) (ExecFloat.Binary.mul sL p m) m) m
    Fin64 dl ∧ |val dl - (val s * val p - 1)| ≤ 1 / 2 ^ 68 ∧ |val dl| ≤ 1 / 2 ^ 44 := by
  dsimp only
  have big : ∀ k : ℕ, k ≤ 500 → (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 2 ^ k := two_pow_le
  have one := const (w := wOne64) (q := 1) (by decide +kernel) (r := 1) (by norm_num)
  have shph : |val sh * val ph| ≤ 3 := by
    rw [abs_mul]; exact (mul_le_mul bsh bph (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fk1, vk1⟩ := mulM_spec m fsh fph (cap (shph.trans (by norm_num)))
  rw [roundAtM_of_onGrid m gsp] at vk1
  have c1 : |val sh * val pL| ≤ 1 / 2 ^ 23 := by
    rw [abs_mul]; exact (mul_le_mul bsh bpl (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have c2 : |val sL * val p| ≤ 1 / 2 ^ 23 := by
    rw [abs_mul]; exact (mul_le_mul bsl bp (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have dq : val sh * val ph - 1 = val s * val p - 1 - (val sh * val pL + val sL * val p) := by
    rw [vsl, vpl]; ring
  have d2 : |val sh * val ph - 1| ≤ 1 / 2 ^ 21 := by
    rw [dq]; refine (abs_sub _ _).trans ?_
    linarith only [sp1, (abs_add_le _ _).trans (add_le_add c1 c2)]
  obtain ⟨fk2, vk2⟩ := subM_spec m fk1 one.1 (by
    rw [vk1, one.2]; exact cap (d2.trans (by norm_num)))
  rw [vk1, one.2] at vk2
  have ek2 := rnd m d2 (big 21 (by norm_num))
  rw [← vk2] at ek2
  obtain ⟨fk3, vk3⟩ := mulM_spec m fsh fpl (cap (c1.trans (by norm_num)))
  have ek3 := rnd m c1 (big 23 (by norm_num))
  rw [← vk3] at ek3
  obtain ⟨fk4, vk4⟩ := mulM_spec m fsl fp (cap (c2.trans (by norm_num)))
  have ek4 := rnd m c2 (big 23 (by norm_num))
  rw [← vk4] at ek4
  set k1 := ExecFloat.Binary.mul sh ph m with hk1
  set k2 := ExecFloat.Binary.sub k1 (ExecFloat.Binary.ofNatBits wOne64) m with hk2
  set k3 := ExecFloat.Binary.mul sh pL m with hk3
  set k4 := ExecFloat.Binary.mul sL p m with hk4
  clear_value k1 k2 k3 k4
  have b34 : |val k3 + val k4| ≤ 1 / 2 ^ 21 := by
    have h3 := abs_sub_abs_le_abs_sub (val k3) (val sh * val pL)
    have h4 := abs_sub_abs_le_abs_sub (val k4) (val sL * val p)
    exact (abs_add_le _ _).trans (by linarith only [h3, h4, c1, c2, ek3, ek4])
  obtain ⟨fk5, vk5⟩ := addM_spec m fk3 fk4 (cap (b34.trans (by norm_num)))
  have ek5 := rnd m b34 (big 21 (by norm_num))
  rw [← vk5] at ek5
  set k5 := ExecFloat.Binary.add k3 k4 m with hk5
  clear_value k5
  have edl0 : |val k2 + val k5 - (val s * val p - 1)| ≤ 1 / 2 ^ 69 := by
    have e : val k2 + val k5 - (val s * val p - 1) = (val k2 - (val sh * val ph - 1)) +
        (val k5 - (val k3 + val k4)) + (val k3 - val sh * val pL) + (val k4 - val sL * val p) := by
      rw [dq]; ring
    rw [e]
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_three _ _ _) le_rfl) ?_)
    linarith only [ek2, ek3, ek4, ek5]
  have bk : |val k2 + val k5| ≤ 1 / 2 ^ 44 := by
    have h := abs_sub_abs_le_abs_sub (val k2 + val k5) (val s * val p - 1)
    linarith only [h, edl0, sp1]
  obtain ⟨fdl, vdl⟩ := addM_spec m fk2 fk5 (cap (bk.trans (by norm_num)))
  have edl1 := rnd m bk (big 44 (by norm_num))
  rw [← vdl] at edl1
  show Fin64 (ExecFloat.Binary.add k2 k5 m) ∧ _
  set dl := ExecFloat.Binary.add k2 k5 m with hdl
  clear_value dl
  have edl : |val dl - (val s * val p - 1)| ≤ 1 / 2 ^ 68 := by
    have := abs_sub_le (val dl) (val k2 + val k5) (val s * val p - 1)
    linarith only [this, edl1, edl0]
  have bdl : |val dl| ≤ 1 / 2 ^ 44 := by
    have h := abs_sub_abs_le_abs_sub (val dl) (val s * val p - 1)
    linarith only [h, edl, sp1]
  exact ⟨fdl, edl, bdl⟩

/-- The kernel's value, over the reals: `p + tl` is `1/a`. -/
private theorem key_real {a σ τ π Y S T P SG H M1 DL M2 TL : ℝ} (a0 : 0 < a) (a1 : 7 / 10 ≤ a)
    (aa : a * a = Y) (hs' : S = a * (1 + σ)) (ht'' : T = (1 + τ) / Y) (hp' : P = (1 + π) / a)
    (bσ : |σ| ≤ 4 / 2 ^ 51) (bτ : |τ| ≤ 5 / 2 ^ 51) (bπ : |π| ≤ 16 / 2 ^ 51)
    (ht' : |1 / 2 * T| ≤ 11 / 10) (bsg : |SG| ≤ 1 / 2 ^ 45) (eh : |H - 1 / 2 * T| ≤ 11 / 10 / 2 ^ 51)
    (esg : |SG - (S * S - Y)| ≤ 1 / 2 ^ 69) (em1 : |M1 - SG * H| ≤ 1 / 2 ^ 44 / 2 ^ 51)
    (em2 : |M2 - (M1 - DL)| ≤ 1 / 2 ^ 42 / 2 ^ 51) (edl : |DL - (S * P - 1)| ≤ 1 / 2 ^ 68)
    (etl : |TL - P * M2| ≤ 1 / 2 ^ 40 / 2 ^ 51) (bp : |P| ≤ 16 / 10) :
    |P + TL - a⁻¹| ≤ 5 / 2 ^ 68 := by
  have y0 : 0 < Y := aa ▸ mul_pos a0 a0
  -- the value of `sg·(t/2) - dl`
  have esgh : |SG * H - σ| ≤ 1 / 2 ^ 68 := by
    have e : SG * H - σ = SG * (H - 1 / 2 * T) +
        (SG - (S * S - Y)) * (1 / 2 * T) +
        ((S * S - Y) * (1 / 2 * T) - σ) := by ring
    have q1 : |SG * (H - 1 / 2 * T)| ≤ 1 / 2 ^ 90 := by
      rw [abs_mul]; exact (mul_le_mul bsg eh (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q2 : |(SG - (S * S - Y)) * (1 / 2 * T)| ≤ 11 / 10 / 2 ^ 69 := by
      rw [abs_mul]
      refine (mul_le_mul esg (show |1 / 2 * T| ≤ 11 / 10 from ht')
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q3 : |(S * S - Y) * (1 / 2 * T) - σ| ≤ 1 / 2 ^ 90 := by
      have e3 : (S * S - Y) * (1 / 2 * T) - σ =
          σ * σ / 2 + (σ * τ + σ * σ * τ / 2) := by
        rw [hs', ht'', ← aa]; field_simp; ring
      have s2 : |σ * σ| ≤ 16 / 2 ^ 102 := by
        rw [abs_mul]; exact (mul_le_mul bσ bσ (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have st' : |σ * τ| ≤ 20 / 2 ^ 102 := by
        rw [abs_mul]; exact (mul_le_mul bσ bτ (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have sst : |σ * σ * τ| ≤ 1 / 2 ^ 102 := by
        rw [abs_mul]; exact (mul_le_mul s2 bτ (abs_nonneg _) (by norm_num)).trans (by norm_num)
      rw [e3]
      refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl (abs_add_le _ _)) ?_)
      rw [abs_div, abs_div, abs_two]
      linarith only [s2, st', sst]
    rw [e]; exact (abs_add_three _ _ _).trans (by linarith only [q1, q2, q3])
  have em : |M2 - (σ - (σ + π + σ * π))| ≤ 3 / 2 ^ 68 := by
    have e1 : S * P - 1 = σ + π + σ * π := by rw [hs', hp']; field_simp; ring
    have e : M2 - (σ - (σ + π + σ * π)) = (M2 - (M1 - DL)) +
        (M1 - SG * H) + (SG * H - σ) - (DL - (S * P - 1)) := by
      rw [e1]; ring
    rw [e]
    refine (abs_sub _ _).trans (le_trans (add_le_add (abs_add_three _ _ _) le_rfl) ?_)
    linarith only [em2, em1, esgh, edl]
  have key : |P + TL - a⁻¹| ≤ 5 / 2 ^ 68 := by
    have sm : |σ * π| ≤ 64 / 2 ^ 102 := by
      rw [abs_mul]; exact (mul_le_mul bσ bπ (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have e : P + TL - a⁻¹ = (TL - P * M2) +
        P * (M2 - (σ - (σ + π + σ * π))) - (P * (σ * π) + π * π / a) := by
      rw [hp']; field_simp; ring
    have q1 : |P * (M2 - (σ - (σ + π + σ * π)))| ≤ 24 / 5 / 2 ^ 68 := by
      rw [abs_mul]; exact (mul_le_mul bp em (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q2 : |P * (σ * π)| ≤ 1 / 2 ^ 90 := by
      rw [abs_mul]; exact (mul_le_mul bp sm (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q3 : |π * π / a| ≤ 1 / 2 ^ 90 := by
      rw [abs_div, abs_of_pos a0, div_le_iff₀ a0, abs_mul]
      refine (mul_le_mul bπ bπ (abs_nonneg _) (by norm_num)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left a1 (by norm_num))
      norm_num
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith only [(abs_add_le _ _).trans (add_le_add etl q1), (abs_add_le _ _).trans (add_le_add q2 q3)]
  exact key

/-- **`p` and its correction are `1/√y` to `2^-65`**, in every mode, on `y` in `[1/2, 2]`. -/
theorem nearDD (m : Mode) {y : Binary64} (fy : Fin64 y) (h1 : 1 / 2 ≤ val y) (h2 : val y ≤ 2) :
    NearDD (ExecFloat.Binary.ofNatBits wE63) (pM m y) (tlM m y) (rsqrtR (val y)) (1 / 2 ^ 63)
      (1 / 2 ^ 65) ∧ |val (tlM m y)| ≤ 1 / 2 ^ 39 := by
  have y0 : 0 < val y := by linarith only [h1]
  obtain ⟨v1, v2⟩ := rsqrtR_unit h1 h2
  have one := const (w := wOne64) (q := 1) (by decide +kernel) (r := 1) (by norm_num)
  have half := const (w := wHalf) (q := 1 / 2) (by decide +kernel) (r := 1 / 2) (by norm_num)
  have eE := const (w := wE63) (q := 1 / 2 ^ 63) (by decide +kernel) (r := 1 / 2 ^ 63)
    (by push_cast; rfl)
  set a := Real.sqrt (val y) with had
  have aa : a * a = val y := Real.mul_self_sqrt y0.le
  have a0 : 0 < a := Real.sqrt_pos.2 y0
  have a1 : 7 / 10 ≤ a := by
    rw [had, Real.le_sqrt (by norm_num) y0.le]; linarith only [h1]
  have a2 : a ≤ 3 / 2 := by rw [had, Real.sqrt_le_left (by norm_num)]; linarith only [h2]
  have ev : rsqrtR (val y) = a⁻¹ := rfl
  rw [ev] at v1 v2 ⊢
  have big : ∀ k : ℕ, k ≤ 500 → (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 2 ^ k := two_pow_le
  have unit : (2 : ℝ) ^ (-600 : ℤ) ≤ 2 := (zpow_le_zpow_right₀ (by norm_num)
    (by norm_num : (-600 : ℤ) ≤ 1)).trans (le_of_eq (zpow_one _))
  -- `s`
  obtain ⟨fs, vs⟩ := sqrtM_spec m fy y0.le
  have es : |val (ExecFloat.Binary.sqrt y m) - a| ≤ 2 / 2 ^ 51 := by
    rw [vs, ← had]; exact rnd m (by rw [abs_of_pos a0]; linarith only [a2]) unit
  -- `t`
  have yinv : |1 / val y| ≤ 2 := by
    rw [abs_of_pos (one_div_pos.2 y0), div_le_iff₀ y0]; linarith only [h1]
  obtain ⟨ft, vt⟩ := divM_spec m one.1 fy y0.ne' (by
    rw [one.2]; exact cap (yinv.trans (by norm_num)))
  rw [one.2] at vt
  have et : |val (ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits wOne64) y m) - 1 / val y| ≤
      2 / 2 ^ 51 := by
    rw [vt]; exact rnd m yinv unit
  unfold pM tlM
  dsimp only
  set s := ExecFloat.Binary.sqrt y m with hsd
  set t := ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits wOne64 : Binary64) y m with htd
  clear_value s t
  have sl : 6 / 10 ≤ val s := by linarith only [(abs_le.1 es).1, a1]
  have sh2 : val s ≤ 16 / 10 := by linarith only [(abs_le.1 es).2, a2]
  have yi0 : 1 / 2 ≤ 1 / val y := by
    rw [le_div_iff₀ y0]; linarith only [h2]
  have yi1 : 1 / val y ≤ 2 := (le_abs_self _).trans yinv
  have tl0 : 4 / 10 ≤ val t := by linarith only [(abs_le.1 et).1, yi0]
  have th : val t ≤ 21 / 10 := by linarith only [(abs_le.1 et).2, yi1]
  -- `p`
  have st : |val s * val t| ≤ 4 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [sl]) (by linarith only [tl0]))]
    exact (mul_le_mul sh2 th (by linarith only [tl0]) (by norm_num)).trans (by norm_num)
  obtain ⟨fp, vp⟩ := mulM_spec m fs ft (cap (st.trans (by norm_num)))
  have ep : |val (ExecFloat.Binary.mul s t m) - val s * val t| ≤ 4 / 2 ^ 51 := by
    rw [vp]; exact rnd m st ((zpow_le_zpow_right₀ (by norm_num)
      (by norm_num : (-600 : ℤ) ≤ 2)).trans (by norm_num))
  set p := ExecFloat.Binary.mul s t m with hpd
  clear_value p
  -- `s = a(1+σ)`, `t = (1 + τ)/y`, `p = (1 + π)/a`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = val s / a - 1 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = val t * val y - 1 := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π, π = val p * a - 1 := ⟨_, rfl⟩
  have vs' : val s = a * (1 + σ) := by rw [hσ]; field_simp; ring
  have vt' : val t = (1 + τ) / val y := by rw [hτ]; field_simp; ring
  have vp' : val p = (1 + π) / a := by rw [hπ]; field_simp; ring
  have bσ : |σ| ≤ 4 / 2 ^ 51 := by
    have e : σ = (val s - a) / a := by rw [hσ]; field_simp
    rw [e, abs_div, abs_of_pos a0, div_le_iff₀ a0]
    refine es.trans ?_
    linarith only [a1]
  have bτ : |τ| ≤ 5 / 2 ^ 51 := by
    have e : τ = (val t - 1 / val y) * val y := by rw [hτ, sub_mul, one_div_mul_cancel y0.ne']
    rw [e, abs_mul, abs_of_pos y0]
    exact (mul_le_mul et h2 y0.le (by norm_num)).trans (by norm_num)
  have bπ : |π| ≤ 16 / 2 ^ 51 := by
    have e : π = (val p - val s * val t) * a + ((1 + σ) * (1 + τ) - 1) := by
      rw [hπ, vs', vt', ← aa]; field_simp; ring
    have q1 : |(val p - val s * val t) * a| ≤ 6 / 2 ^ 51 := by
      rw [abs_mul, abs_of_pos a0]
      exact (mul_le_mul ep a2 a0.le (by norm_num)).trans (by norm_num)
    have q2 : |(1 + σ) * (1 + τ) - 1| ≤ 10 / 2 ^ 51 := by
      rw [show (1 + σ) * (1 + τ) - 1 = σ + τ + σ * τ by ring]
      have m1 : |σ * τ| ≤ 1 / 2 ^ 51 := by
        rw [abs_mul]; exact (mul_le_mul bσ bτ (abs_nonneg _) (by norm_num)).trans (by norm_num)
      exact (abs_add_three _ _ _).trans (by linarith only [bσ, bτ, m1])
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [q1, q2])
  have pl0 : 6 / 10 ≤ val p := by
    have h := (abs_le.1 bπ).1
    rw [vp', le_div_iff₀ a0]
    linarith only [h, a2]
  have ph2 : val p ≤ 16 / 10 := by
    have h := (abs_le.1 bπ).2
    rw [vp', div_le_iff₀ a0]
    linarith only [h, a1]
  -- the halves
  have low : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 2 := by norm_num
  have low' : (2 : ℝ) ^ (-460 : ℤ) ≤ 1 / 2 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-460 : ℤ) ≤ -20)).trans low
  have two : (2 : ℝ) ≤ 2 ^ (510 : ℤ) := (zpow_one (2 : ℝ)).symm.le.trans
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fsh, sh0, shle, sl_le, gsl, gss⟩ := hi26_split fs (low'.trans (by linarith only [sl]))
    (by linarith only [sh2, two])
  obtain ⟨fph, ph0, phle, pl_le, gpl, -⟩ := hi26_split fp (low'.trans (by linarith only [pl0]))
    (by linarith only [ph2, two])
  have gsp := onGrid_hi_mul fs fp (low.trans (by linarith only [sl])) (by linarith only [sh2])
    (low.trans (by linarith only [pl0])) (by linarith only [ph2])
  set sh := hi26 s with hshd
  set ph := hi26 p with hphd
  clear_value sh ph
  obtain ⟨fsl, vsl⟩ := subM_spec m fs fsh (cap (by
    rw [abs_of_nonneg (by linarith only [shle])]; linarith only [sh0, sh2]))
  rw [roundAtM_of_onGrid m gsl] at vsl
  obtain ⟨fpl, vpl⟩ := subM_spec m fp fph (cap (by
    rw [abs_of_nonneg (by linarith only [phle])]; linarith only [ph0, ph2]))
  rw [roundAtM_of_onGrid m gpl] at vpl
  set sL := ExecFloat.Binary.sub s sh m with hsLd
  set pL := ExecFloat.Binary.sub p ph m with hpLd
  clear_value sL pL
  have bsl : |val sL| ≤ 1 / 2 ^ 24 := by
    rw [vsl, abs_of_nonneg (by linarith only [shle])]
    exact sl_le.trans (by linarith only [sh2])
  have bpl : |val pL| ≤ 1 / 2 ^ 24 := by
    rw [vpl, abs_of_nonneg (by linarith only [phle])]
    exact pl_le.trans (by linarith only [ph2])
  -- `sg`
  have bsh : |val sh| ≤ 16 / 10 := by rw [abs_of_nonneg sh0]; exact shle.trans sh2
  have bph : |val ph| ≤ 16 / 10 := by rw [abs_of_nonneg ph0]; exact phle.trans ph2
  have ssy : |val s * val s - val y| ≤ 1 / 2 ^ 46 := by
    have e : val s * val s - val y = val y * (2 * σ + σ * σ) := by rw [vs', ← aa]; ring
    have m1 : |σ * σ| ≤ 1 / 2 ^ 51 := by
      rw [abs_mul]; exact (mul_le_mul bσ bσ (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q : |2 * σ + σ * σ| ≤ 9 / 2 ^ 51 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul 2, abs_two]
      linarith only [bσ, m1]
    rw [e, abs_mul, abs_of_pos y0]
    exact (mul_le_mul h2 q (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have sumS : |val s + val sh| ≤ 32 / 10 := by
    rw [abs_of_nonneg (by linarith only [sl, sh0])]; linarith only [sh2, shle]
  obtain ⟨fsg, esg, bsg⟩ := sg_err m fs fsh fsl fy vsl gss bsh bsl sumS ssy
  set sg := ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.mul sh sh m) y m)
    (ExecFloat.Binary.mul sL (ExecFloat.Binary.add s sh m) m) m with hsg
  clear_value sg
  -- `dl`
  have sp1 : |val s * val p - 1| ≤ 1 / 2 ^ 45 := by
    have e : val s * val p - 1 = σ + π + σ * π := by
      rw [vs', vp']; field_simp; ring
    have m1 : |σ * π| ≤ 1 / 2 ^ 51 := by
      rw [abs_mul]; exact (mul_le_mul bσ bπ (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [e]; exact (abs_add_three _ _ _).trans (by linarith only [bσ, bπ, m1])
  have bp : |val p| ≤ 16 / 10 := by rw [abs_of_nonneg (by linarith only [pl0])]; exact ph2
  obtain ⟨fdl, edl, bdl⟩ := dl_err m fsh fph fsl fpl fp vsl vpl gsp bsh bph bsl bpl bp sp1
  set dl := ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.mul sh ph m)
      (ExecFloat.Binary.ofNatBits wOne64 : Binary64) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul sh pL m) (ExecFloat.Binary.mul sL p m) m) m with hdl
  clear_value dl
  -- `sg·(t/2) - dl`
  have ht : |val (ExecFloat.Binary.ofNatBits wHalf : Binary64) * val t| ≤ 11 / 10 := by
    rw [half.2, abs_of_nonneg (by linarith only [tl0])]; linarith only [th]
  obtain ⟨fh, vh⟩ := mulM_spec m half.1 ft (cap (ht.trans (by norm_num)))
  have eh := rnd m ht (B := 11 / 10) ((zpow_le_zpow_right₀ (by norm_num)
    (by norm_num : (-600 : ℤ) ≤ 0)).trans (by norm_num))
  rw [← vh, half.2] at eh
  set hh := ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wHalf : Binary64) t m with hhd
  clear_value hh
  have bh : |val hh| ≤ 12 / 10 := by
    have h := abs_sub_abs_le_abs_sub (val hh) (1 / 2 * val t)
    have q : |1 / 2 * val t| ≤ 11 / 10 := by rw [← half.2]; exact ht
    linarith only [h, eh, q]
  have q5 : |val sg * val hh| ≤ 1 / 2 ^ 44 := by
    rw [abs_mul]; exact (mul_le_mul bsg bh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fm1, vm1⟩ := mulM_spec m fsg fh (cap (q5.trans (by norm_num)))
  have em1 := rnd m q5 (big 44 (by norm_num))
  rw [← vm1] at em1
  set m1 := ExecFloat.Binary.mul sg hh m with hm1
  clear_value m1
  have bm1 : |val m1| ≤ 1 / 2 ^ 43 := by
    have h := abs_sub_abs_le_abs_sub (val m1) (val sg * val hh)
    linarith only [h, em1, q5]
  have d6 : |val m1 - val dl| ≤ 1 / 2 ^ 42 := by
    exact (abs_sub _ _).trans (by linarith only [bm1, bdl])
  obtain ⟨fm2, vm2⟩ := subM_spec m fm1 fdl (cap (d6.trans (by norm_num)))
  have em2 := rnd m d6 (big 42 (by norm_num))
  rw [← vm2] at em2
  set m2 := ExecFloat.Binary.sub m1 dl m with hm2
  clear_value m2
  have bm2 : |val m2| ≤ 1 / 2 ^ 41 := by
    have h := abs_sub_abs_le_abs_sub (val m2) (val m1 - val dl)
    linarith only [h, em2, d6]
  have q7 : |val p * val m2| ≤ 1 / 2 ^ 40 := by
    rw [abs_mul]; exact (mul_le_mul bp bm2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨ftl, vtl⟩ := mulM_spec m fp fm2 (cap (q7.trans (by norm_num)))
  have etl := rnd m q7 (big 40 (by norm_num))
  rw [← vtl] at etl
  set tl := ExecFloat.Binary.mul p m2 m with htl
  clear_value tl
  have bp : |val p| ≤ 16 / 10 := by rw [abs_of_nonneg (by linarith only [pl0])]; exact ph2
  have ht' : |1 / 2 * val t| ≤ 11 / 10 := by rw [← half.2]; exact ht
  have key := key_real a0 a1 aa vs' vt' vp' bσ bτ bπ ht' bsg eh esg em1 em2 edl etl bp
  have vpos : 0 < a⁻¹ := inv_pos.2 a0
  have btl : |val tl| ≤ 1 / 2 ^ 39 := by
    have h := abs_sub_abs_le_abs_sub (val tl) (val p * val m2)
    linarith only [h, etl, q7]
  refine ⟨?_, btl⟩
  refine ⟨fp, ftl, eE.1, eE.2, by norm_num, by positivity, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos vpos]
    refine key.trans (le_trans ?_ (mul_le_mul_of_nonneg_left v1
      (show (0 : ℝ) ≤ 1 / 2 ^ 65 by positivity)))
    norm_num
  · rw [abs_of_pos vpos]
    refine btl.trans ?_
    have := mul_le_mul_of_nonneg_left v1 (show (0 : ℝ) ≤ 1 / 4000 by norm_num)
    exact le_trans (by norm_num) this
  · rw [abs_of_pos vpos]
    exact (show (2 : ℝ) ^ (-900 : ℤ) ≤ 2 / 3 by
      exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-900 : ℤ) ≤ -1)).trans
        (by norm_num)).trans v1
  · rw [abs_of_pos vpos]
    exact v2.trans ((show (3 : ℝ) / 2 ≤ 2 ^ (1 : ℤ) by norm_num).trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- `z` in `[1/2, 2]` with the exponent added. -/
private theorem addExp_val {z : Binary64} {k : BitVec 64} {j : ℕ} (hj : j ≤ 1023)
    (hk : k.toNat = (2 ^ 64 + 511 * 2 ^ 52 - j * 2 ^ 52) % 2 ^ 64) (fz : Fin64 z)
    (z1 : 1 / 2 ≤ val z) (z2 : val z ≤ 2) :
    Fin64 (addExp z k) ∧ val (addExp z k) = val z * 2 ^ (511 - (j : ℤ)) := by
  obtain ⟨-, w1⟩ := word_pos fz (by linarith only [z1])
  have vz := val_eq_wordVal fz (by omega)
  have hzt := toNatBits_lt64 z
  have e1 : addExp z k = ExecFloat.Binary.ofNatBits (bits64 z + k).toNat := rfl
  rw [e1, BitVec.toNat_add, bits64, BitVec.toNat_ofNat, hk]
  generalize ExecFloat.Binary.toNatBits z = n at *
  have n1 : 1022 * 2 ^ 52 ≤ n := by
    by_contra hc
    have := wordVal_lt (not_le.1 hc)
    rw [← vz, wordVal, ite_eq_right (by norm_num), show wordAbs (1022 * 2 ^ 52) = 1 / 2 by
      unfold wordAbs; norm_num] at this
    linarith only [this, z1]
  have n2 : n ≤ 1024 * 2 ^ 52 := by
    by_contra hc
    have := wordVal_lt (not_le.1 hc)
    rw [← vz, wordVal, ite_eq_right (by norm_num), show wordAbs (1024 * 2 ^ 52) = 2 by
      unfold wordAbs; norm_num] at this
    linarith only [this, z2]
  rw [show (n % 2 ^ 64 + (2 ^ 64 + 511 * 2 ^ 52 - j * 2 ^ 52) % 2 ^ 64) % 2 ^ 64 =
      n + 511 * 2 ^ 52 - j * 2 ^ 52 by omega]
  obtain ⟨f, e⟩ := val_nw (n := n + 511 * 2 ^ 52 - j * 2 ^ 52) (by omega) (by omega)
  refine ⟨f, ?_⟩
  rw [wordVal, ite_eq_right (by omega)] at vz
  have t1 : n + 511 * 2 ^ 52 - j * 2 ^ 52 < 2 ^ 63 := by omega
  rw [e, vz]
  exact wordAbs_shift (by omega) (by omega)

theorem crFn_runM (m : Mode) (x : Binary64) : crFn.runM m x = crF m x := by
  unfold crFn Mathri.IR.Fn1D.runM crF
  simp only [Mathri.IR.Exp.evalM, Mathri.IR.Env.get, zivDDNIR_evalM, hi26IR, nanIR, decide_eq_true_eq]
  rw [ite_and, ite_not]
  rfl

/-- **`crF`**: NaN, or `1/√x` rounded in the mode. -/
theorem crF_spec (m : Mode) (x : Binary64) :
    crF m x = altNaN64 ∨ IsRound m (rsqrtR (val x)) (crF m x) := by
  unfold crF
  dsimp only
  split_ifs with h
  swap
  · exact .inl rfl
  right
  obtain ⟨hr, hz⟩ := h
  obtain ⟨-, -, j, hj, hk, fy, y1, y2, ev⟩ := range_spec hr
  have H := (nearDD m fy y1 y2.le).1
  obtain ⟨v1, v2⟩ := rsqrtR_unit y1 y2.le
  set w := bits64 x
  set y := yW w
  set v := rsqrtR (val y) with hv
  have v0 : 0 < v := by linarith only [v1]
  set z := zivDDN m (ExecFloat.Binary.ofNatBits wE63) (pM m y) (tlM m y) with hzd
  have r : IsRound m v z := by
    rcases zivDDN_spec m H with c | c
    · rw [← hzd] at c
      refine absurd ?_ hz
      rw [c, bits64, toNatBits_ofNatBits64 _ (0x7ff8000000000000#64).isLt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    · exact c
  have g1 : OnGrid (2 / 1 : ℝ) := by
    simpa using onGrid_of_int 2 0 (by norm_num) (by norm_num)
  have r1 : Model.roundAt fmt v m ≤ 2 := by
    refine (Model.roundAt_mono fmt (v2.trans (by norm_num : (3 : ℝ) / 2 ≤ 2 / 1)) m).trans
      (le_of_eq ?_)
    rw [roundAtM_of_onGrid m g1, div_one]
  have r2 : 1 / 2 ≤ Model.roundAt fmt v m := by
    have g : OnGrid ((2 : ℝ) ^ (-1 : ℤ)) := by
      simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
    have := Model.roundAt_mono fmt (show (2 : ℝ) ^ (-1 : ℤ) ≤ v from
      (show (2 : ℝ) ^ (-1 : ℤ) ≤ 2 / 3 by norm_num).trans v1) m
    rw [roundAtM_of_onGrid m g] at this
    exact (show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num).le.trans this
  have hmax : |Model.roundAt fmt v m| ≤ maxR := by
    rw [abs_of_nonneg (by linarith only [r2]), maxR, posMax_eq]
    exact r1.trans (by norm_num)
  unfold IsRound at r
  rw [ite_eq_left hmax] at r
  obtain ⟨fz, vz, -⟩ := r
  obtain ⟨fa, va⟩ := addExp_val hj hk fz (by rw [vz]; exact r2) (by rw [vz]; exact r1)
  have p := two_zpow_pos (511 - (j : ℤ))
  have low : (2 : ℝ) ^ (-600 : ℤ) ≤ v * 2 ^ (511 - (j : ℤ)) := by
    have e1 : (2 : ℝ) ^ (-512 : ℤ) ≤ 2 ^ (511 - (j : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e2 : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 2 * 2 ^ (-512 : ℤ) := by norm_num
    exact e2.trans (mul_le_mul (by linarith only [v1]) e1 (two_zpow_pos _).le v0.le)
  have high : v * 2 ^ (511 - (j : ℤ)) ≤ 2 ^ (600 : ℤ) := by
    have e1 : (2 : ℝ) ^ (511 - (j : ℤ)) ≤ 2 ^ (511 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e2 : 2 * (2 : ℝ) ^ (511 : ℤ) ≤ 2 ^ (600 : ℤ) := by norm_num
    exact (mul_le_mul (by linarith only [v2]) e1 p.le (by norm_num)).trans e2
  have av : |v| = v := abs_of_pos v0
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := by
    rw [av]; exact (show (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 / 3 by norm_num).trans v1
  have big' : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (511 - (j : ℤ))| := by
    rw [abs_of_pos (mul_pos v0 p)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans low
  rw [ev]
  refine isRound_mid fa ?_ ?_ ?_
  · rw [va, vz, roundAtM_mul_two_zpow m _ big big']
  · rw [abs_of_pos (mul_pos v0 p)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans low
  · rw [abs_of_pos (mul_pos v0 p)]
    exact high.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- `mathri_rsqrt_cr` in the directed modes, without FMA. -/
def altDir : AltDir64 where
  func := "rsqrt"
  F := .mk rsqrtR
  alt := crFn
  lo := 0x0010000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m _ x _ _ _ => by
    rw [Erased.out_mk, crFn_runM]
    exact crF_spec m x
  theorem_ := "Mathri.Rsqrt.F64.AnyMode.NoFma.altDir"

end Mathri.Rsqrt.F64.AnyMode.NoFma
