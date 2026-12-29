/-
The core of the binary64 `atand` (`Mathri.Special.ArcDeg.F64.atanD`) as a binary64 program, with FMA and without:
within one ulp on `2^-60 ≤ a < 2^54` (`atanD_ok`). Before its last rounding the sum is within `2^-55` relatively:

* `atD_near`: the sum against `u·c + e·c + z·k + κ·(arctan(z) - z)`, `κ = 180/π`;
* `big_realD`: on the table and from `255` on, where `|z|` is at most a hundredth of `arctan(a)`;
* `small_realD`: below the table, where `k` is below `2^-21`.
-/
module

public import Mathri.Atanpi.F64.QuickShell
public import Mathri.Atanpi.F64.CR.ZData
public import Mathri.Special.ArcDeg.F64.AtanFn
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.CR.ZRed
import Mathri.Atan.F64.CoreW
import Mathri.Atan.F64.P0.SqPoly
import Mathri.Atan.F64.PnEst
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.XTab
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.MulReal
import Mathri.Atanpi.F64.P0.NoFma.ArcKer
import Mathri.Atanpi.F64.P0.ZKerF
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.Real.Atan
import Mathri.Special.ArcDeg.F64.MaErr

@[expose] public section

namespace Mathri.Special.ArcDeg.F64

open Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `arctan` in degrees, as the kernels have it. -/
noncomputable def atandR (x : ℝ) : ℝ := 180 * atanpiR x

/-! ## The constants -/

/-- `180/π`. -/
private theorem kap : |180 * (piQ : ℝ) - 180 * (1 / Real.pi)| ≤ 1 / 2 ^ 112 ∧
    5729 / 100 ≤ 180 * (1 / Real.pi) ∧ 180 * (1 / Real.pi) ≤ 573 / 10 := by
  have h := piQ_near
  have k : |180 * (piQ : ℝ) - 180 * (1 / Real.pi)| ≤ 1 / 2 ^ 112 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 180)]; linarith only [h]
  have hv : (piQ : ℝ) = 108315241484954818046902227470560947936 / 2 ^ 128 := by unfold piQ; push_cast; ring
  have k' := abs_le.1 k
  rw [hv] at k'
  refine ⟨k, ?_, ?_⟩ <;> linarith only [k'.1, k'.2]

/-- A constant of the polynomial or of the reduction near `κ·r`. -/
private theorem cst {w : Nat} {q r : ℚ} {E : ℝ} (hd : decodes w q = true) {E' : ℚ}
    (h : |q - 180 * piQ * r| ≤ E') (hr : |r| ≤ 1) (hE : (E' : ℝ) + 1 / 2 ^ 112 ≤ E) :
    Fin64 (d64 w) ∧ |val (d64 w) - 180 * (1 / Real.pi) * r| ≤ E := by
  obtain ⟨f, v⟩ := of_decodes hd
  refine ⟨f, ?_⟩
  rw [show val (d64 w) = _ from v]
  have h' : |(q : ℝ) - 180 * piQ * r| ≤ E' := by exact_mod_cast h
  have hr' : |(r : ℝ)| ≤ 1 := by exact_mod_cast hr
  have k := pm kap.1 hr'
  have t := abs_sub_le (q : ℝ) (180 * piQ * r) (180 * (1 / Real.pi) * r)
  rw [← sub_mul] at t
  linarith only [t, k, h', hE]

private theorem coefs :
    (Fin64 (d64 wA3) ∧ |val (d64 wA3) - 180 * (1 / Real.pi) * (-1 / 3)| ≤ 1 / 2 ^ 48) ∧
    (Fin64 (d64 wA5) ∧ |val (d64 wA5) - 180 * (1 / Real.pi) * (1 / 5)| ≤ 1 / 2 ^ 48) ∧
    (Fin64 (d64 wA7) ∧ |val (d64 wA7) - 180 * (1 / Real.pi) * (-1 / 7)| ≤ 1 / 2 ^ 48) := by
  have h3 := cst (w := wA3) (q := -2687888034010621 / 2 ^ 47) (r := -1 / 3) (E' := 1 / 2 ^ 49) (E := 1 / 2 ^ 48)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
  have h5 := cst (w := wA5) (q := 6450931281625491 / 2 ^ 49) (r := 1 / 5) (E' := 1 / 2 ^ 49) (E := 1 / 2 ^ 48)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
  have h7 := cst (w := wA7) (q := -2303904029151961 / 2 ^ 48) (r := -1 / 7) (E' := 1 / 2 ^ 49) (E := 1 / 2 ^ 48)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h3 h5 h7
  exact ⟨h3, h5, h7⟩

private theorem k180 : Fin64 (d64 wK180) ∧ |val (d64 wK180) - 180 * (1 / Real.pi)| ≤ 1 / 2 ^ 47 := by
  have h := cst (w := wK180) (q := 1007958012753983 / 2 ^ 44) (r := 1) (E' := 1 / 2 ^ 48) (E := 1 / 2 ^ 47)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
  rwa [Rat.cast_one, mul_one] at h

private theorem k180n : Fin64 (d64 wK180n) ∧ val (d64 wK180n) = ((120157959 : ℤ) : ℝ) * 2 ^ (-21 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := wK180n) (q := 120157959 / 2 ^ 21) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wK180n) = _ from v]; norm_num⟩

private theorem k180d : Fin64 (d64 wK180d) ∧ |val (d64 wK180d)| ≤ 1 / 2 ^ 22 ∧
    |val (d64 wK180n) + val (d64 wK180d) - 180 * (1 / Real.pi)| ≤ 1 / 2 ^ 75 := by
  obtain ⟨f, v⟩ := of_decodes (w := wK180d) (q := -7252243480439505 / 2 ^ 75) (by decide +kernel)
  refine ⟨f, by rw [show val (d64 wK180d) = _ from v, abs_le]; constructor <;> norm_num, ?_⟩
  have h : |(120157959 / 2 ^ 21 : ℚ) + -7252243480439505 / 2 ^ 75 - 180 * piQ| ≤ 1 / 2 ^ 76 := by decide +kernel
  have h' : |((120157959 / 2 ^ 21 : ℚ) : ℝ) + ((-7252243480439505 / 2 ^ 75 : ℚ) : ℝ) - 180 * piQ| ≤ 1 / 2 ^ 76 := by
    have h := (Rat.cast_le (K := ℝ)).2 h
    rw [Rat.cast_abs] at h
    push_cast at h ⊢
    exact h
  have e : val (d64 wK180n) = ((120157959 / 2 ^ 21 : ℚ) : ℝ) := by rw [k180n.2]; norm_num
  rw [e, show val (d64 wK180d) = _ from v]
  have t := abs_sub_le (((120157959 / 2 ^ 21 : ℚ) : ℝ) + ((-7252243480439505 / 2 ^ 75 : ℚ) : ℝ)) (180 * piQ)
    (180 * (1 / Real.pi))
  linarith only [t, h', kap.1]

private theorem c180 : Fin64 (d64 wA180) ∧ val (d64 wA180) = ((180 : ℤ) : ℝ) * 2 ^ (0 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := wA180) (q := 180) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wA180) = _ from v]; norm_num⟩

/-! ## The polynomial -/

/-- `arctan z` to the seventh power. -/
private theorem ser7 {z : ℝ} (hz : |z| ≤ 1 / 127) :
    |Real.arctan z - z - z * (z * z * (-1 / 3 + z * z * (1 / 5) + z * z * (z * z) * (-1 / 7)))| ≤
      |z| * (1001 / 1000 * (z * z) ^ 4) := by
  have e := Mathri.Real.atan_series_err (show |z| < 1 by linarith only [hz]) 4
  have hsum : ∑ i ∈ Finset.range 4, (-1 : ℝ) ^ i * z ^ (2 * i + 1) / (2 * i + 1) =
      z + z * (z * z * (-1 / 3 + z * z * (1 / 5) + z * z * (z * z) * (-1 / 7))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  rw [hsum] at e
  have hs1 : z ^ 2 ≤ 1 / 16129 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans (by norm_num)
  rw [show ∀ s : ℝ, Real.arctan z - z - s = Real.arctan z - (z + s) by intro s; ring]
  refine e.trans ?_
  have h0 : 0 ≤ |z| * (z ^ 2) ^ 4 := by positivity
  rw [div_le_iff₀ (by linarith only [hs1]), ← sq]
  have k := mul_le_mul_of_nonneg_left hs1 h0
  linarith only [k, h0]

/-- `W(s) = s·Q(s)`, exact. -/
private noncomputable def wQ (κ s : ℝ) : ℝ := s * (s * s * (κ * (-1 / 7)) + (s * (κ * (1 / 5)) + κ * (-1 / 3)))

/-- **`k + z²·Q(z²)`**. -/
private theorem kaD_near (b : Bool) {z k : Binary64} (gz : Fin64 z) (hz : |val z| ≤ 1 / 127) (fk : Fin64 k)
    (hk : |val k| ≤ 58) : Fin64 (kaD b z k) ∧ |val (kaD b z k)| ≤ 1001 / 1000 * |val k| + 1 / 500 ∧
      |val (kaD b z k) - (val k + wQ (180 * (1 / Real.pi)) (val z * val z))| ≤ |val k| / 2 ^ 53 + 1 / 2 ^ 59 := by
  obtain ⟨-, i0, i1⟩ := kap
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, ⟨f7, h7⟩⟩ := coefs
  unfold wQ
  generalize 180 * (1 / Real.pi) = κ at *
  have hκ : |κ| ≤ 573 / 10 := by rw [abs_of_nonneg (by linarith only [i0])]; exact i1
  have b3 : |κ * (-1 / 3)| ≤ 191 / 10 := (pm hκ (le_refl |(-1 / 3 : ℝ)|)).trans (by norm_num [abs_of_neg])
  have b5 : |κ * (1 / 5)| ≤ 115 / 10 := (pm hκ (le_refl |(1 / 5 : ℝ)|)).trans (by norm_num [abs_of_pos])
  have b7 : |κ * (-1 / 7)| ≤ 82 / 10 := (pm hκ (le_refl |(-1 / 7 : ℝ)|)).trans (by norm_num [abs_of_neg])
  unfold kaD
  obtain ⟨fS, eS, bS⟩ := sq_mulB gz gz (sq_self _) (sq_self _) hz hz (M := 1 / 16129) (E := 1 / 2 ^ 66)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fa, ea, ba⟩ := ad_maB b fS f5 f3 eS h5 h3 bS b5 b3 (M := 192 / 10) (E := 1 / 2 ^ 47)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fS2, eS2, bS2⟩ := sq_mulB fS fS eS eS bS bS (M := 1 / 2 ^ 27) (E := 1 / 2 ^ 78)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fq, eq, bq⟩ := ad_maB b fS2 f7 fa eS2 h7 ea bS2 b7 ba (M := 193 / 10) (E := 1 / 2 ^ 46)
    (by norm_num) (by norm_num) (by norm_num)
  generalize ma b (z * z * (z * z)) (d64 wA7) (ma b (z * z) (d64 wA5) (d64 wA3)) = q at *
  generalize val z * val z * (val z * val z) * (κ * (-1 / 7)) + (val z * val z * (κ * (1 / 5)) + κ * (-1 / 3)) = Q at *
  have bs : |val (z * z)| ≤ 1 / 16000 := by have := abs_le_of_sub eS; linarith only [this, bS]
  have bq' : |val q| ≤ 194 / 10 := by have := abs_le_of_sub eq; linarith only [this, bq]
  obtain ⟨fy, ey, -⟩ := ad_ma b fS fq fk bs bq' hk (by norm_num)
  have p := pm bs bq'
  have m := err_mul eS eq bS bq'
  have key : |val (ma b (z * z) q k) - (val k + val z * val z * Q)| ≤ |val k| / 2 ^ 53 + 1 / 2 ^ 59 := by
    rw [show val (ma b (z * z) q k) - (val k + val z * val z * Q) =
      (val (ma b (z * z) q k) - (val (z * z) * val q + val k)) + (val (z * z) * val q - val z * val z * Q) by ring]
    have t := abs_add_le (val (ma b (z * z) q k) - (val (z * z) * val q + val k))
      (val (z * z) * val q - val z * val z * Q)
    linarith only [t, ey, p, m]
  refine ⟨fy, ?_, key⟩
  have e1 := abs_le_of_sub key
  have e2 := abs_add_le (val k) (val z * val z * Q)
  have e3 := pm bS bq
  linarith only [e1, e2, e3, abs_nonneg (val k)]

/-! ## The sum -/

/-- The sum on real numbers. -/
private theorem sum_real {κ z k k2 u uh e c g l r : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 573 / 10) (hz : |z| ≤ 1 / 127)
    (hk2 : |k2| ≤ 1001 / 1000 * |k| + 1 / 500) (ek : |k2 - (k + wQ κ (z * z))| ≤ |k| / 2 ^ 53 + 1 / 2 ^ 59)
    (hd : |u - uh| ≤ 1 / 2 ^ 25 * |u|) (he : |e| ≤ 1 / 2 ^ 25 * |u|)
    (eg : |g - (u - uh + e)| ≤ F64.u * |u - uh + e| + η) (el : |l - g * c| ≤ F64.u * |g * c| + η) (hc : |c| ≤ 200)
    (er : |r - (z * k2 + l)| ≤ (2001 / 1000 * |z * k2| + |l|) / 2 ^ 53 + 4 / 2 ^ 200) :
    |uh * c + r - (u * c + e * c + z * k + κ * (Real.arctan z - z))| ≤
      |z| * (|k| * (31 / 10) / 2 ^ 53 + 1 / 2 ^ 58 + 574 / 10 * (z * z) ^ 4) + |u| * |c| / 2 ^ 74 + 1 / 2 ^ 190 := by
  replace eg := weaken_η eg; replace el := weaken_η el
  have h0 := abs_nonneg z
  have hu := abs_nonneg u
  have hc0 := abs_nonneg c
  have huc : 0 ≤ |u| * |c| := mul_nonneg hu hc0
  have a1 : |u - uh + e| ≤ 1 / 2 ^ 24 * |u| := by
    have := abs_add_le (u - uh) e; linarith only [this, hd, he]
  have a2 : |g| ≤ 1001 / 1000 / 2 ^ 24 * |u| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eg; linarith only [this, a1, hu]
  have a3 : |g * c| ≤ 1001 / 1000 / 2 ^ 24 * (|u| * |c|) + 1 / 2 ^ 192 := by
    have := pm a2 (le_refl |c|); linarith only [this, hc]
  have a4 : |l| ≤ 1002 / 1000 / 2 ^ 24 * (|u| * |c|) + 1 / 2 ^ 191 := by
    have := abs_le_of_sub el; linarith only [this, a3, huc]
  have a5 : |(g - (u - uh + e)) * c| ≤ 1 / 2 ^ 77 * (|u| * |c|) + 1 / 2 ^ 192 := by
    have k1 : |g - (u - uh + e)| ≤ 1 / 2 ^ 77 * |u| + 1 / 2 ^ 200 := by linarith only [eg, a1]
    have := pm k1 (le_refl |c|); linarith only [this, hc]
  have b1 : |z * k2| ≤ |z| * (1001 / 1000 * |k| + 1 / 500) := pm le_rfl hk2
  have b2 : |z * (k2 - (k + wQ κ (z * z)))| ≤ |z| * (|k| / 2 ^ 53 + 1 / 2 ^ 59) := pm le_rfl ek
  have b3 := pm (show |κ| ≤ 573 / 10 by rw [abs_of_nonneg hκ0]; exact hκ1) (ser7 hz)
  have e' : uh * c + r - (u * c + e * c + z * k + κ * (Real.arctan z - z)) =
      ((r - (z * k2 + l)) + (l - g * c) + (g - (u - uh + e)) * c + z * (k2 - (k + wQ κ (z * z)))) -
        κ * (Real.arctan z - z - z * (z * z * (-1 / 3 + z * z * (1 / 5) + z * z * (z * z) * (-1 / 7)))) := by
    unfold wQ; ring
  rw [e']
  have t1 := abs_sub ((r - (z * k2 + l)) + (l - g * c) + (g - (u - uh + e)) * c + z * (k2 - (k + wQ κ (z * z))))
    (κ * (Real.arctan z - z - z * (z * z * (-1 / 3 + z * z * (1 / 5) + z * z * (z * z) * (-1 / 7)))))
  have t2 := abs_add4 (r - (z * k2 + l)) (l - g * c) ((g - (u - uh + e)) * c) (z * (k2 - (k + wQ κ (z * z))))
  have hzk : 0 ≤ |z| * |k| := mul_nonneg h0 (abs_nonneg _)
  have hq : 0 ≤ |z| * (z * z) ^ 4 := by positivity
  linarith only [t1, t2, er, el, a3, a4, a5, b1, b2, b3, hzk, hq, h0, huc]

/-- **The sum**: a binary64 value, the rounding of one near `u·c + e·c + z·k + κ·(arctan(z) - z)`. -/
private theorem atD_near (b : Bool) {z k u e c : Binary64} {M E : ℤ} (gz : Fin64 z) (hz : |val z| ≤ 1 / 127)
    (fk : Fin64 k) (hk : |val k| ≤ 58) (fu : Fin64 u) (hu0 : 1 / 2 ^ 60 ≤ |val u|) (hu1 : |val u| ≤ 1)
    (fe : Fin64 e) (he : |val e| ≤ 1 / 2 ^ 25 * |val u|) (fc : Fin64 c) (vc : val c = M * 2 ^ E)
    (hM : |M| < 2 ^ 27) (hc0 : 1 ≤ |val c|) (hc : |val c| ≤ 200) :
    Fin64 (atD b z k u e c) ∧ ∃ V : ℝ, val (atD b z k u e c) = Model.roundAt fmt V ∧
      |V - (val u * val c + val e * val c + val z * val k +
        180 * (1 / Real.pi) * (Real.arctan (val z) - val z))| ≤
        |val z| * (|val k| * (31 / 10) / 2 ^ 53 + 1 / 2 ^ 58 + 574 / 10 * (val z * val z) ^ 4) +
          |val u| * |val c| / 2 ^ 74 + 1 / 2 ^ 190 := by
  obtain ⟨-, i0, i1⟩ := kap
  obtain ⟨f2, b2, e2⟩ := kaD_near b gz hz fk hk
  obtain ⟨fh, ⟨H, e', hH, hHb⟩, gd, hdl, hb, hl⟩ := hi26_spec fu hu0
  unfold atD
  generalize hi26 u = uh at *
  generalize kaD b z k = k2 at *
  have bh : |val uh| ≤ 1 := hb.trans hu1
  have hex : OnGrid (val uh * val c) := by
    rw [mul_comm]
    refine NoFma.onGrid_mul_split vc hH hM hHb ?_ ?_
    · exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ 0)).trans (by simpa using hc0)
    · refine le_trans ?_ hl
      refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -61)).trans ?_
      norm_num
  obtain ⟨fp, -, bp⟩ := rn_mul fh fc bh hc (by norm_num)
  have vp : val (uh * c) = val uh * val c := mul_exact fp hex
  obtain ⟨fd, vd⟩ := sub_ex fu fh gd (hdl.trans (by linarith only [hu1]))
  have bd : |val (u - uh)| ≤ 1 := by rw [vd]; exact hdl.trans (by linarith only [hu1])
  obtain ⟨fg, eg, bg⟩ := rn_add fd fe bd (he.trans (show _ ≤ 1 by linarith only [hu1])) (by norm_num)
  obtain ⟨fl, el, bl⟩ := rn_mul fg fc bg hc (by norm_num)
  obtain ⟨fr, er, br⟩ := ad_ma b gz f2 fl hz (b2.trans (show _ ≤ 60 by linarith only [hk])) bl (by norm_num)
  obtain ⟨fy, -, -⟩ := rn_add fp fr bp br (by norm_num)
  rw [vd] at eg
  refine ⟨fy, _, add_val fy, ?_⟩
  rw [vp]
  exact sum_real (by linarith only [i0]) i1 hz b2 e2 hdl he eg el hc er

/-! ## The quotient -/

/-- `n/d` for `n ≈ N` and `d ≈ D`. -/
private theorem quot_near {N D n d z : ℝ} (hD : 1 ≤ D) (en : |n - N| ≤ |N| / 2 ^ 52)
    (ed : |d - D| ≤ D / 2 ^ 51) (ez : |z - n / d| ≤ F64.u * |n / d| + η) :
    |z - N / D| ≤ |N / D| / 2 ^ 50 + 1 / 2 ^ 200 := by
  replace ez := weaken_η ez
  have hD0 : 0 < D := by linarith only [hD]
  obtain ⟨d1, d2⟩ := abs_le.1 ed
  have hd0 : D * (999 / 1000) ≤ d := by linarith only [d1, hD0]
  have hdp : 0 < d := by linarith only [hd0, hD0]
  have eH : |N| = |N / D| * D := by rw [abs_div, abs_of_pos hD0]; field_simp
  have hH := abs_nonneg (N / D)
  have k : |n / d - N / D| ≤ |N / D| * (76 / 100 / 2 ^ 50) := by
    rw [show n / d - N / D = ((n - N) - N / D * (d - D)) / d by field_simp; ring, abs_div, abs_of_pos hdp,
      div_le_iff₀ hdp]
    have t := abs_sub (n - N) (N / D * (d - D))
    have t2 := pm (le_refl |N / D|) ed
    have t3 := mul_le_mul_of_nonneg_left hd0 (show 0 ≤ |N / D| * (76 / 100 / 2 ^ 50) by positivity)
    rw [eH] at en
    have t4 : 0 ≤ |N / D| * D := mul_nonneg hH hD0.le
    linarith only [t, t2, t3, t4, en]
  have k' := abs_le_of_sub k
  have := abs_sub_le z (n / d) (N / D)
  linarith only [this, k, k', ez, hH]

/-- `a·t + 1`, with FMA or without. -/
private theorem den_near (b : Bool) {a t : Binary64} (fa : Fin64 a) (ft : Fin64 t) (a0 : 0 ≤ val a)
    (hA : val a ≤ 2 ^ 54) (t0 : 0 ≤ val t) (ht : val t ≤ 2 ^ 8) :
    Fin64 (ma b a t (d64 wOne64)) ∧ 1 / 2 ≤ val (ma b a t (d64 wOne64)) ∧
      |val (ma b a t (d64 wOne64)) - (1 + val a * val t)| ≤ (1 + val a * val t) / 2 ^ 51 := by
  obtain ⟨fo, vo⟩ := F64.wOne64_spec
  have h0 : 0 ≤ val a * val t := mul_nonneg a0 t0
  have bA : |val a| ≤ 2 ^ 54 := by rw [abs_of_nonneg a0]; exact hA
  have bT : |val t| ≤ 2 ^ 8 := by rw [abs_of_nonneg t0]; exact ht
  have bO : |val (d64 wOne64)| ≤ 1 := by rw [vo]; norm_num
  suffices h : Fin64 (ma b a t (d64 wOne64)) ∧
      |val (ma b a t (d64 wOne64)) - (1 + val a * val t)| ≤ (1 + val a * val t) / 2 ^ 51 by
    refine ⟨h.1, ?_, h.2⟩
    have := (abs_le.1 h.2).1
    linarith only [this, h0]
  cases b with
  | true =>
    obtain ⟨f, e, -⟩ := rn_fma fa ft fo bA bT bO (by norm_num)
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma a t (d64 wOne64)) - _| ≤ _
    replace e := weaken_η e
    rw [vo, abs_of_nonneg (by linarith only [h0] : 0 ≤ val a * val t + 1)] at e
    rw [add_comm (1 : ℝ)]
    linarith only [e, h0]
  | false =>
    obtain ⟨fp, ep, bp⟩ := rn_mul fa ft bA bT (by norm_num)
    obtain ⟨fd, ed, -⟩ := rn_add fp fo bp bO (by norm_num)
    rw [vo] at ed
    replace ep := weaken_η ep; replace ed := weaken_η ed
    rw [abs_of_nonneg h0] at ep
    have k : |val (a * t) + 1| ≤ (1 + val a * val t) * (1001 / 1000) := by
      have e := abs_add_le (val (a * t) - val a * val t) (val a * val t + 1)
      rw [show val (a * t) - val a * val t + (val a * val t + 1) = val (a * t) + 1 by ring,
        abs_of_nonneg (show 0 ≤ val a * val t + 1 by linarith only [h0])] at e
      linarith only [e, ep, h0]
    have tr := abs_sub_le (val (a * t + d64 wOne64)) (val (a * t) + 1) (1 + val a * val t)
    rw [show val (a * t) + 1 - (1 + val a * val t) = val (a * t) - val a * val t by ring] at tr
    exact ⟨fd, by change |val (a * t + d64 wOne64) - _| ≤ _; linarith only [tr, ed, k, ep, h0]⟩

/-! ## The three ranges -/

/-- `arctan a` in degrees. -/
private theorem atR (a : ℝ) : atandR a = 180 * (1 / Real.pi) * Real.arctan a := by
  unfold atandR atanpiR; ring

/-- The table and beyond, on real numbers: `H = (a - t)/(1 + a·t)`. -/
private theorem big_realD {κ A T H z K Th Tl V : ℝ} (hκ0 : 5729 / 100 ≤ κ) (hκ1 : κ ≤ 573 / 10)
    (hA0 : 1 / 2 ^ 9 ≤ A) (hAT : Real.arctan H = A - T)
    (hH : |H| ≤ A / 100) (hH' : |H| ≤ 1 / 250) (hz : |z - H| ≤ |H| / 2 ^ 50 + 1 / 2 ^ 200)
    (hz1 : |z| ≤ 1 / 127) (hK : |K - κ| ≤ 1 / 2 ^ 47) (hTab : |180 * (Th + Tl) - κ * T| ≤ 1 / 2 ^ 90)
    (hTh : |Th| ≤ 1)
    (hV : |V - (Th * 180 + Tl * 180 + z * K + κ * (Real.arctan z - z))| ≤
      |z| * (|K| * (31 / 10) / 2 ^ 53 + 1 / 2 ^ 58 + 574 / 10 * (z * z) ^ 4) + |Th| * 180 / 2 ^ 74 + 1 / 2 ^ 190) :
    |V - κ * A| ≤ |κ * A| / 2 ^ 55 := by
  have hκa : |κ| ≤ 573 / 10 := by rw [abs_of_nonneg (by linarith only [hκ0])]; exact hκ1
  have h0 := abs_nonneg z
  have hz2 : |z| ≤ |H| * (1001 / 1000) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hz; linarith only [this, abs_nonneg H]
  have kz : |z| ≤ A * (10011 / 1000000) := by linarith only [hz2, hH, hA0]
  have p := kx_atan_pert hz1 hH' (hz.trans (by linarith only [hH']))
  rw [hAT] at p
  have p' := abs_le_of_sub p
  have p2 := pm hκa p'
  have hK' : |K| ≤ 574 / 10 := by have := abs_le_of_sub hK; linarith only [this, hκa]
  have q := pm (le_refl |z|) hK
  have hs : z * z ≤ 1 / 16129 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hz1 hz1 h0 (by norm_num)).trans (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_self_nonneg z) hs 4) h0
  have h5 := mul_le_mul_of_nonneg_left hK' h0
  have f0 : A * (5729 / 100) ≤ κ * A := by
    have := mul_le_mul_of_nonneg_left hκ0 (show 0 ≤ A by linarith only [hA0]); linarith only [this]
  rw [abs_of_nonneg (a := κ * A) (by linarith only [f0, hA0])]
  rw [show V - κ * A = (V - (Th * 180 + Tl * 180 + z * K + κ * (Real.arctan z - z))) +
    (180 * (Th + Tl) - κ * T) + z * (K - κ) + κ * (Real.arctan z - (A - T)) by ring]
  have t := abs_add4 (V - (Th * 180 + Tl * 180 + z * K + κ * (Real.arctan z - z))) (180 * (Th + Tl) - κ * T)
    (z * (K - κ)) (κ * (Real.arctan z - (A - T)))
  linarith only [t, hV, hTab, q, p2, hz, hH, kz, h4, h5, hTh, f0, hA0]

/-- Below the table, on real numbers. -/
private theorem small_realD {κ Kn D a V : ℝ} (hκ0 : 5729 / 100 ≤ κ)
    (hKn : |Kn| ≤ 574 / 10) (hKD : |Kn + D - κ| ≤ 1 / 2 ^ 75) (hD : |D| ≤ 1 / 2 ^ 22)
    (h0 : 1 / 2 ^ 60 ≤ a) (h1 : a ≤ 1 / 252)
    (hV : |V - (a * Kn + 0 * Kn + a * D + κ * (Real.arctan a - a))| ≤
      |a| * (|D| * (31 / 10) / 2 ^ 53 + 1 / 2 ^ 58 + 574 / 10 * (a * a) ^ 4) + |a| * |Kn| / 2 ^ 74 + 1 / 2 ^ 190) :
    |V - κ * Real.arctan a| ≤ |κ * Real.arctan a| / 2 ^ 55 := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h0
  rw [abs_of_pos a0] at hV
  have hs : a * a ≤ 1 / 63504 := (mul_le_mul h1 h1 a0.le (by norm_num)).trans (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_self_nonneg a) hs 4) a0.le
  have hlo : a * (63503 / 63504) ≤ Real.arctan a := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan a0.le)
    rw [le_div_iff₀ (by positivity), sq]
    have := mul_le_mul_of_nonneg_left hs a0.le
    linarith only [this, a0]
  have hf : a * 57 ≤ κ * Real.arctan a := by
    have := mul_le_mul hκ0 hlo (by positivity) (by linarith only [hκ0]); linarith only [this, a0]
  rw [abs_of_nonneg (a := κ * Real.arctan a) (by linarith only [hf, a0])]
  have b1 := mul_le_mul_of_nonneg_left hD a0.le
  have b2 := mul_le_mul_of_nonneg_left hKn a0.le
  have b3 : |a * (Kn + D - κ)| ≤ a * (1 / 2 ^ 75) := pm (abs_of_pos a0).le hKD
  rw [show V - κ * Real.arctan a = (V - (a * Kn + 0 * Kn + a * D + κ * (Real.arctan a - a))) +
    a * (Kn + D - κ) by ring]
  have t := abs_add_le (V - (a * Kn + 0 * Kn + a * D + κ * (Real.arctan a - a))) (a * (Kn + D - κ))
  linarith only [t, hV, h4, b1, b2, b3, hf, h0]

/-- The bounds of a slot of the table. -/
private theorem slot_D {k : ℕ} (hk : k < 1024) (ht0 : 1 / 256 < (a64T2 k : ℝ)) :
    let Th := d64 (F64.CR.ZData.Th.getD k 0).toNat
    let Tl := d64 (F64.CR.ZData.Tl.getD k 0).toNat
    Fin64 Th ∧ Fin64 Tl ∧ 1 / 2 ^ 60 ≤ |val Th| ∧ |val Th| ≤ 1 ∧ |val Tl| ≤ 1 / 2 ^ 25 * |val Th| ∧
      |180 * (val Th + val Tl) - 180 * (1 / Real.pi) * Real.arctan (a64T2 k)| ≤ 1 / 2 ^ 90 := by
  obtain ⟨fTh, fTl, hTh0, hTl, hTab⟩ := piSlot_spec hk (F64.CR.ZData.slots hk)
  obtain ⟨-, i0, i1⟩ := ip_close
  dsimp only
  generalize d64 (F64.CR.ZData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.CR.ZData.Tl.getD k 0).toNat = Tl at *
  have hA2 : Real.arctan (a64T2 k) ≤ 8 / 5 := by
    have := (Real.arctan_lt_pi_div_two (a64T2 k)).le; linarith only [this, Real.pi_lt_d2]
  have hA0 : 1 / 512 ≤ Real.arctan (a64T2 k) := by
    refine le_trans ?_ (Real.arctan_mono ht0.le)
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by norm_num))
    norm_num
  generalize Real.arctan (a64T2 k) = T at *
  have l1 := mul_le_mul hA0 i0 (by norm_num) (by linarith only [hA0])
  have l2 := mul_le_mul hA2 i1 (by linarith only [i0]) (by norm_num)
  obtain ⟨t1, t2⟩ := abs_le.1 hTab
  obtain ⟨t3, t4⟩ := abs_le.1 hTl
  rw [abs_of_pos hTh0]
  refine ⟨fTh, fTl, ?_, ?_, ?_, ?_⟩
  · linarith only [t1, t2, t3, t4, l1, hA0, hA2, hTh0]
  · linarith only [t1, t2, t3, t4, l2, hA0, hA2, hTh0]
  · linarith only [hTl, hTh0]
  · rw [show 180 * (val Th + val Tl) - 180 * (1 / Real.pi) * T = 180 * (val Th + val Tl - T * (1 / Real.pi)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 180)]
    linarith only [hTab, hA2]

/-- **From the start of the table on**, at the point `t` of slot `k`. -/
private theorem big_specD (b : Bool) {a t : Binary64} {k : ℕ} (hk : k < 1024) (fa : Fin64 a) (ft : Fin64 t)
    (vt : val t = (a64T2 k : ℝ)) (ht0 : 1 / 256 < val t) (ht1 : val t ≤ 2 ^ 8) (ha0 : 129 / 32768 ≤ val a)
    (ha1 : val a ≤ 2 ^ 54) (en : Fin64 (a - t) ∧ |val (a - t) - (val a - val t)| ≤ |val a - val t| / 2 ^ 52)
    (hH : |(val a - val t) / (1 + val a * val t)| ≤ Real.arctan (val a) / 100)
    (hH' : |(val a - val t) / (1 + val a * val t)| ≤ 1 / 250) :
    let y := atD b ((a - t) / ma b a t (d64 wOne64)) (d64 wK180) (d64 (F64.CR.ZData.Th.getD k 0).toNat)
      (d64 (F64.CR.ZData.Tl.getD k 0).toNat) (d64 wA180)
    Fin64 y ∧ |val y - atandR (val a)| ≤ ulp (atandR (val a)) := by
  obtain ⟨-, i0, i1⟩ := kap
  have a0 : 0 < val a := by linarith only [ha0]
  have t0 : 0 < val t := by linarith only [ht0]
  obtain ⟨fd, hd, ed⟩ := den_near b fa ft a0.le ha1 t0.le ht1
  have bn : |val (a - t)| ≤ 2 ^ 55 := by
    have k1 := abs_le_of_sub en.2
    have k2 : |val a - val t| ≤ 2 ^ 54 + 2 ^ 8 := by
      rw [abs_le]; constructor <;> linarith only [a0, t0, ha1, ht1]
    linarith only [k1, k2]
  obtain ⟨gz, ez, -⟩ := rn_div en.1 fd bn hd (by norm_num)
  have hz := quot_near (by linarith only [mul_pos a0 t0]) en.2 ed ez
  generalize (a - t) / ma b a t (d64 wOne64) = z at *
  have hz1 : |val z| ≤ 1 / 127 := by have := abs_le_of_sub hz; linarith only [this, hH']
  have hAT := (Mathri.Real.arctan_sub_eq (q := val a) (t := val t) (by linarith only [mul_pos a0 t0])).symm
  have hA0 : 1 / 2 ^ 9 ≤ Real.arctan (val a) := by
    refine le_trans ?_ (Real.arctan_mono ha0)
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by norm_num))
    norm_num
  rw [vt] at ht0
  obtain ⟨fTh, fTl, u0, u1, hTl, hTab⟩ := slot_D hk ht0
  obtain ⟨fK, hK⟩ := k180
  obtain ⟨fc, vc⟩ := c180
  have vc' : val (d64 wA180) = 180 := by rw [vc]; norm_num
  have bK : |val (d64 wK180)| ≤ 58 := by
    have := abs_le_of_sub hK
    rw [abs_of_nonneg (a := 180 * (1 / Real.pi)) (by linarith only [i0])] at this; linarith only [this, i1]
  obtain ⟨fy, V, vV, hV⟩ := atD_near b gz hz1 fK bK fTh u0 u1 fTl hTl fc vc (by norm_num) (by rw [vc']; norm_num)
    (by rw [vc']; norm_num)
  refine ⟨fy, ?_⟩
  rw [vV, atR]
  apply faithful_rel55
  rw [vc', abs_of_pos (by norm_num : (0 : ℝ) < 180)] at hV
  rw [← vt] at hTab
  exact big_realD i0 i1 hA0 hAT hH hH' hz hz1 hK hTab u1 hV

/-- **Below the table**. -/
private theorem small_specD (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 60 ≤ val a)
    (h1 : val a ≤ 1 / 252) :
    let y := atD b (a / d64 wOne64) (d64 wK180d) a (d64 wZero64) (d64 wK180n)
    Fin64 y ∧ |val y - atandR (val a)| ≤ ulp (atandR (val a)) := by
  obtain ⟨-, i0, i1⟩ := kap
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have haa : |val a| = val a := abs_of_pos a0
  have hz1 : |val a| ≤ 1 / 127 := by rw [haa]; linarith only [h1]
  obtain ⟨fo, vo⟩ := F64.wOne64_spec
  obtain ⟨gz, vz⟩ := div_ok fa fo (by rw [vo]; norm_num) (by
    rw [vo, div_one]; exact hz1.trans (by norm_num))
  rw [vo, div_one, roundAt_of_onGrid (onGrid_val fa)] at vz
  generalize a / d64 wOne64 = z at *
  obtain ⟨fz, vz0⟩ := sp64_zero64
  obtain ⟨fD, hD, hKD⟩ := k180d
  obtain ⟨fc, vc⟩ := k180n
  have bc : 57 ≤ val (d64 wK180n) ∧ val (d64 wK180n) ≤ 574 / 10 := by rw [vc]; constructor <;> norm_num
  have bc' : |val (d64 wK180n)| ≤ 574 / 10 := by rw [abs_of_nonneg (by linarith only [bc.1])]; exact bc.2
  obtain ⟨fy, V, vV, hV⟩ := atD_near b gz (by rw [vz]; exact hz1) fD (hD.trans (by norm_num)) fa
    (by rw [haa]; exact h0) (hz1.trans (by norm_num)) fz (by rw [vz0, abs_zero]; positivity) fc vc (by norm_num)
    (by rw [abs_of_nonneg (by linarith only [bc.1])]; linarith only [bc.1]) (bc'.trans (by norm_num))
  refine ⟨fy, ?_⟩
  rw [vV, atR]
  apply faithful_rel55
  rw [vz, vz0] at hV
  exact small_realD i0 bc' hKD hD h0 h1 hV

/-- `t = 254`, the last point of the table. -/
private theorem last_t : Fin64 (d64 (0x406fc00000000000#64).toNat) ∧
    val (d64 (0x406fc00000000000#64).toNat) = 254 ∧ ((a64T2 1023 : ℚ) : ℝ) = 254 ∧
      ∀ T : List (BitVec 64), T.length = 1024 →
        a64Tab T ((0x406fc00000000000#64 - BitVec.ofNat 64 wT02) >>> 46) = d64 (T.getD 1023 0).toNat := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x406fc00000000000) (q := 254) (by decide +kernel)
  refine ⟨f, by rw [show val (d64 (0x406fc00000000000#64).toNat) = _ from v]; norm_num,
    by unfold a64T2; norm_num, fun T hT => ?_⟩
  unfold a64Tab
  rw [hT, show (((0x406fc00000000000#64 - BitVec.ofNat 64 wT02) >>> 46).setWidth 32).toNat % 1024 = 1023 by decide]

/-- **The core** is within one ulp on `2^-60 ≤ a < 2^54`. -/
theorem atanD_ok (b : Bool) : QuickCoreOK atandR 0x3c30000000000000#64 0x0720000000000000#64
    (atanD b F64.CR.ZData.Th F64.CR.ZData.Tl) 0 := by
  intro a w fa ta hw0 hw1 va
  rw [zpow_zero, one_mul]
  have h0' : 0x3c30000000000000 ≤ w := hw0
  have h1' : w < 0x4350000000000000 := hw1
  have l1 : (0x3f70200000000000#64).toNat = 0x3f70200000000000 := rfl
  have l2 : (0x406fe00000000000#64).toNat = 0x406fe00000000000 := rfl
  unfold atanD
  dsimp only
  by_cases h : (bits64 a).toNat < (0x3f70200000000000#64).toNat
  · rw [ite_eq_left h]
    rw [l1, sp64_bits, ta] at h
    refine small_specD b fa ?_ ?_ <;> rw [va]
    · refine le_trans (by unfold wordAbs; norm_num) (sp64_le (a := 0x3c30000000000000) (by norm_num) h0')
    · refine (wordAbs_lt (c := 0x3f70200000000000) (by omega) h).le.trans ?_
      unfold wordAbs; norm_num
  rw [ite_eq_right h]
  have h2 : 1 / 2 ^ 56 ≤ val a := by
    have h := h
    rw [l1, sp64_bits, ta] at h
    rw [va]
    refine le_trans ?_ (sp64_le (a := 0x3f70200000000000) (by norm_num) (not_lt.1 h))
    unfold wordAbs; norm_num
  unfold atanNW
  by_cases h1 : (bits64 a).toNat < (0x406fe00000000000#64).toNat
  · rw [ite_eq_left h1]
    obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h2 h h1
    rw [show a64Tab F64.CR.ZData.Th _ = _ from hidx _ F64.CR.ZData.lenH,
      show a64Tab F64.CR.ZData.Tl _ = _ from hidx _ F64.CR.ZData.lenL]
    rw [← htv] at hQt hg ht0 ht1
    have hQp : 0 < val a := by linarith only [hQ0]
    obtain ⟨fn, vn⟩ := sub_ex fa ft hg (hQt.trans (by linarith only [hq1]))
    obtain ⟨hHA, hH1⟩ := kx_Hb hQp hQt
    have hA : 0 ≤ Real.arctan (val a) := Real.arctan_nonneg.2 hQp.le
    exact big_specD b hk fa ft htv ht0 (ht1.trans (by norm_num)) hQ0 (hq1.le.trans (by norm_num))
      ⟨fn, by rw [vn, sub_self, abs_zero]; positivity⟩ (hHA.trans (by linarith only [hA]))
      (hH1.trans (by norm_num))
  · rw [ite_eq_right h1]
    rw [l2, sp64_bits, ta] at h1
    have ha0 : 255 ≤ val a := by
      rw [va]
      refine le_trans (by unfold wordAbs; norm_num) (sp64_le (a := 0x406fe00000000000) (by norm_num) (not_lt.1 h1))
    have ha1 : val a ≤ 2 ^ 54 := by
      rw [va]
      refine (sp64_lt (by omega) h1').le.trans ?_
      unfold wordAbs; norm_num
    obtain ⟨ft, vt, eT, idx⟩ := last_t
    rw [idx _ F64.CR.ZData.lenH, idx _ F64.CR.ZData.lenL]
    obtain ⟨fn, en, -⟩ := rn_sub fa ft (A := 2 ^ 54) (B := 2 ^ 8)
      (by rw [abs_of_pos (by linarith only [ha0])]; exact ha1) (by rw [vt]; norm_num) (by norm_num)
    have hH : |(val a - 254) / (1 + val a * 254)| ≤ 1 / 254 := by
      rw [abs_of_pos (div_pos (by linarith only [ha0]) (by linarith only [ha0])),
        div_le_iff₀ (by linarith only [ha0])]
      linarith only [ha0]
    have hA0 : 1 / 2 ≤ Real.arctan (val a) := by
      refine le_trans ?_ (Real.arctan_mono (show 1 ≤ val a by linarith only [ha0]))
      rw [Real.arctan_one]; linarith only [Real.pi_gt_three]
    refine big_specD b (k := 1023) (by norm_num) fa ft (vt.trans eT.symm) (by rw [vt]; norm_num)
      (by rw [vt]; norm_num) (le_trans (by norm_num) ha0) ha1 ⟨fn, ?_⟩ (by rw [vt]; linarith only [hH, hA0])
      (by rw [vt]; linarith only [hH])
    replace en := weaken_η en
    rw [vt] at en ⊢
    rw [abs_of_pos (by linarith only [ha0] : 0 < val a - 254)] at en ⊢
    linarith only [en, ha0]

end Mathri.Special.ArcDeg.F64
