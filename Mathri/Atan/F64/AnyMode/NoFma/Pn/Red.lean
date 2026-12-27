/-
The reduction of the programs on `x·S(x²)` (`Mathri.Atan.Geo.kerNIR`, `asin` and `acos`) when each
operation rounds in the mode `m`: the row read is still that of a cell of `x²` (`red_specM`), and `t`,
from the halves of `x`, and the halves of `x·c` are within their bounds (`t_splitM`), or `t` from `x·x`
(`t_plainM`).
-/
module

public import Mathri.Atan.F64.NoFma.GeoRed
public import Mathri.Atan.F64.NoFma.GeoSpec
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan.F64.AnyMode.NoFma.Pn

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Atan.Geo Mathri.ArcGeo FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `1 - 2^-53 - x²`, each operation rounded in `m`. -/
noncomputable def uM (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (SL.word 0x3fefffffffffffff) (ExecFloat.Binary.mul x x m) m

private theorem big20 : (2 : ℝ) ^ 20 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big {v : ℝ} (h : |v| ≤ 2 ^ 20) : |v| ≤ 2 ^ (1023 : ℤ) := h.trans big20

private theorem u2 : 2 * u = 1 / 4503599627370496 := by rw [u_eq]; norm_num

private theorem eta2 : 2 * η ≤ 1 / 2 ^ 200 := by unfold η; norm_num

/-- One rounding in any mode, as an error bound. -/
theorem rndM200 (m : Mode) (z : ℝ) :
    |Model.roundAt fmt z m - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
  have h := roundAtM_err m z
  rw [u2] at h
  exact h.trans (by linarith only [eta2])

theorem w_pred : Fin64 (SL.word 0x3fefffffffffffff) ∧
    val (SL.word 0x3fefffffffffffff) = 1 - 1 / 2 ^ 53 := by
  have := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  exact ⟨this.1, by rw [show SL.word _ = _ from rfl, this.2]; norm_num⟩

/-- `x·x` in the mode `m`. -/
private theorem sqM (m : Mode) {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ 65536) :
    Fin64 (ExecFloat.Binary.mul x x m) ∧
      |val (ExecFloat.Binary.mul x x m) - val x ^ 2| ≤
        1 / 4503599627370496 * val x ^ 2 + 1 / 2 ^ 200 ∧
      0 ≤ val (ExecFloat.Binary.mul x x m) := by
  have e : val x * val x = val x ^ 2 := by ring
  have h0 := sq_nonneg (val x)
  obtain ⟨f, v⟩ := mulM_spec m fx fx (big (by
    rw [e, abs_of_nonneg h0]; exact hx.trans (by norm_num)))
  rw [e] at v
  refine ⟨f, ?_, ?_⟩
  · have := rndM200 m (val x ^ 2)
    rwa [← v, abs_of_nonneg h0] at this
  · rw [v]
    refine (roundAtM_between m (g1 := ((2 ^ 16 : ℤ) : ℝ) * 2 ^ (0 : ℤ)) onGrid_zero
      (onGrid_of_int _ _ (by norm_num) (by norm_num)) h0 (le_trans hx ?_)).1
    norm_num

/-- **The reduction**: the row read is that of a cell of `x²`, in every mode. -/
theorem red_specM (m : Mode) {A : Anch} (hA : Std A) (has : A.asn = true) {x : Binary64}
    (fx : Fin64 x) (hx : val x ^ 2 ≤ xMax true) :
    ∃ p < A.N, A.In p (val x ^ 2) ∧ (rowJ true (uM m x)).toNat = rowOf true p := by
  have hsq := sq_nonneg (val x)
  simp only [xMax, ↓reduceIte] at hx
  have hx6 : val x ^ 2 ≤ 65536 := hx.trans (by norm_num)
  obtain ⟨fm, em, m0⟩ := sqM m fx hx6
  obtain ⟨m1, m2⟩ := abs_le.1 em
  obtain ⟨f1, v1⟩ := w_pred
  have h0 : 0 ≤ 1 - 1 / 2 ^ 53 - val (ExecFloat.Binary.mul x x m) := by
    linarith only [m2, hx, hsq]
  obtain ⟨fu, vu⟩ := subM_spec m f1 fm (big (by
    rw [v1, abs_of_nonneg h0]; linarith only [m0]))
  rw [v1] at vu
  have eu := rndM200 m (1 - 1 / 2 ^ 53 - val (ExecFloat.Binary.mul x x m))
  rw [← vu, abs_of_nonneg h0] at eu
  have hy1 : val (uM m x) < 1 := by
    have g1 : OnGrid (1 - 1 / 2 ^ 53 : ℝ) := v1 ▸ onGrid_val f1
    have h2 : val (uM m x) ≤ 1 - 1 / 2 ^ 53 := by
      unfold uM; rw [vu]
      exact (roundAtM_between m onGrid_zero g1 h0 (by linarith only [m0])).2
    exact h2.trans_lt (by norm_num)
  obtain ⟨e1, e2⟩ := abs_le.1 eu
  unfold uM at hy1 ⊢
  have k := cell_asin hA has hx fu hy1 (by linarith only [e1, m1, m2, hsq, hx, m0])
    (by linarith only [e2, m1, m2, hsq, hx, m0])
  rwa [has] at k

/-- **`t` from `x·x`**, in every mode. -/
theorem t_plainM (m : Mode) {x w : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ 1) (fw : Fin64 w)
    (hw : |val w| ≤ 65536) :
    let t := ExecFloat.Binary.sub (ExecFloat.Binary.mul x x m) w m
    Fin64 t ∧ |val t - (val x ^ 2 - val w)| ≤
      1 / 4503599627370496 * (val x ^ 2 + 11 / 10 * |val x ^ 2 - val w|) + 1 / 2 ^ 80 := by
  intro t
  obtain ⟨fm, em, m0⟩ := sqM m fx (hx.trans (by norm_num))
  have hsq := sq_nonneg (val x)
  have k := abs_add_le (val (ExecFloat.Binary.mul x x m) - val x ^ 2) (val x ^ 2 - val w)
  rw [sub_add_sub_cancel] at k
  have k2 := abs_sub (val x ^ 2) (val w)
  rw [abs_of_nonneg hsq] at k2
  obtain ⟨f, v⟩ := subM_spec m fm fw (big (by linarith only [k, k2, em, hx, hw]))
  refine ⟨f, ?_⟩
  have e := rndM200 m (val (ExecFloat.Binary.mul x x m) - val w)
  rw [← v] at e
  have t' := abs_add_le (val t - (val (ExecFloat.Binary.mul x x m) - val w))
    (val (ExecFloat.Binary.mul x x m) - val x ^ 2)
  rw [show val t - (val (ExecFloat.Binary.mul x x m) - val w) +
    (val (ExecFloat.Binary.mul x x m) - val x ^ 2) = val t - (val x ^ 2 - val w) by ring] at t'
  linarith only [t', e, em, k, hx, hsq, abs_nonneg (val x ^ 2 - val w)]

/-- **`t` from the halves of `x`**, and the halves of `x·c`, for a `c` of 26 bits, in every mode. -/
theorem t_splitM (m : Mode) {x w c : Binary64} (fx : Fin64 x) (hx1 : |val x| ≤ 1)
    (hx0 : 1 / 2 ^ 60 ≤ |val x|) (fw : Fin64 w) (hw : |val w| ≤ 65536) (fc : Fin64 c)
    (hc : hi c 27 = c) (hc0 : 1 / 2 ≤ val c) (hc1 : val c ≤ 2) :
    let xh := hi x 27
    let xl := ExecFloat.Binary.sub x xh m
    let t := ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.mul xh xh m) w m)
      (ExecFloat.Binary.mul xl (ExecFloat.Binary.add x xh m) m) m
    let p := ExecFloat.Binary.mul xh c m
    let pl := ExecFloat.Binary.mul xl c m
    (Fin64 t ∧ |val t - (val x ^ 2 - val w)| ≤
      5 / 9007199254740992 * |val x ^ 2 - val w| + 1 / 2 ^ 72) ∧
    (Fin64 p ∧ |val p| ≤ val c * |val x|) ∧
    (Fin64 pl ∧ |val x * val c - val p| ≤ 1 / 2 ^ 25 * (val c * |val x|) ∧
      |val pl - (val x * val c - val p)| ≤ 1 / 2 ^ 76 * (val c * |val x|)) := by
  intro xh xl t p pl
  have n1022 : ∀ {v : ℝ}, 1 / 2 ^ 60 ≤ |v| → (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := fun h => by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans ?_
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact h
  have p500 : ∀ {v : ℝ}, 1 / 2 ^ 62 ≤ |v| → (2 : ℝ) ^ (-500 : ℤ) ≤ |v| := fun h => by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -62)).trans ?_
    rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]; exact h
  have hca : |val c| = val c := abs_of_pos (by linarith only [hc0])
  obtain ⟨fh, ⟨M1, e1, hM1e, hM1, -⟩, gl, hl, hh⟩ :=
    hi_spec fx (.inr (n1022 hx0)) 27 ⟨by norm_num, by norm_num⟩
  obtain ⟨-, ⟨M2, e2, hM2e, hM2, -⟩, -, -, -⟩ :=
    hi_spec fc (.inr (n1022 (by rw [hca]; linarith only [hc0]))) 27 ⟨by norm_num, by norm_num⟩
  rw [hc] at hM2e
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hl
  change Fin64 xh at fh
  change val xh = _ at hM1e
  change OnGrid (val x - val xh) at gl
  change |val x - val xh| ≤ _ at hl
  change |val xh| ≤ _ at hh
  have ha := abs_nonneg (val x)
  have hh0 : 1 / 2 ^ 62 ≤ |val xh| := by
    have := abs_add_le (val xh) (val x - val xh)
    rw [add_sub_cancel] at this
    linarith only [this, hl, hx0]
  have M27 : ∀ {M : ℤ}, |M| < 2 ^ (53 - 27) → |M| < 2 ^ 27 := fun h => h.trans (by norm_num)
  have hsq : val x ^ 2 = |val x| * |val x| := by rw [← sq_abs]; ring
  have hsq1 : |val x| * |val x| ≤ 1 * |val x| := mul_le_mul_of_nonneg_right hx1 ha
  have hsq0 : 1 / 2 ^ 60 * (1 / 2 ^ 60) ≤ |val x| * |val x| := mul_le_mul hx0 hx0 (by norm_num) ha
  have bhh : |val xh * val xh| ≤ |val x| * |val x| := by
    rw [abs_mul]; exact mul_le_mul hh hh (abs_nonneg _) ha
  -- the exact products
  obtain ⟨fhh, vhh⟩ := mulM_exact m fh fh (big (by linarith only [bhh, hsq1, hx1]))
    (onGrid_mul_split hM1e hM1e (M27 hM1) (by simpa using hM1) (p500 hh0) (p500 hh0))
  have bhc : |val xh * val c| ≤ val c * |val x| := by
    rw [abs_mul, hca, mul_comm]; exact mul_le_mul_of_nonneg_left hh (by linarith only [hc0])
  have hcx : val c * |val x| ≤ 2 * 1 := mul_le_mul hc1 hx1 ha (by norm_num)
  obtain ⟨fhc, vhc⟩ := mulM_exact m fh fc (big (by linarith only [bhc, hcx]))
    (onGrid_mul_split hM1e hM2e (M27 hM1) (by simpa using hM2) (p500 hh0)
      (p500 (by rw [hca]; linarith only [hc0])))
  obtain ⟨fl, vl⟩ := subM_exact m fx fh (big (by linarith only [hl, hx1])) gl
  change Fin64 xl at fl
  change val xl = _ at vl
  have hcx0 : 1 / 2 * (1 / 2 ^ 60) ≤ val c * |val x| :=
    mul_le_mul hc0 hx0 (by norm_num) (by linarith only [hc0])
  have blc : |val xl * val c| ≤ 1 / 2 ^ 25 * (val c * |val x|) := by
    rw [vl, abs_mul, hca]
    have := mul_le_mul_of_nonneg_right hl (by linarith only [hc0] : 0 ≤ val c)
    linarith only [this]
  obtain ⟨flc, vlc⟩ := mulM_spec m fl fc (big (by linarith only [blc, hcx]))
  have elc := rndM200 m (val xl * val c)
  rw [← vlc] at elc
  have hid : val x * val c - val p = val xl * val c := by
    change val x * val c - val (ExecFloat.Binary.mul xh c m) = _
    rw [vhc, vl]; ring
  refine ⟨?_, ⟨fhc, ?_⟩, ⟨flc, by rw [hid]; exact blc, ?_⟩⟩
  swap
  · change |val (ExecFloat.Binary.mul xh c m)| ≤ _
    rw [vhc]; exact bhc
  swap
  · rw [hid]
    change |val (ExecFloat.Binary.mul xl c m) - _| ≤ _
    linarith only [elc, blc, hcx0]
  -- `t`
  have bw := abs_sub (val xh * val xh) (val w)
  obtain ⟨fb, vb⟩ := subM_spec m fhh fw (big (by rw [vhh]; linarith only [bw, bhh, hsq1, hx1, hw]))
  have eb := rndM200 m (val (ExecFloat.Binary.mul xh xh m) - val w)
  rw [← vb, vhh] at eb
  have bs := abs_add_le (val x) (val xh)
  obtain ⟨fs, vs⟩ := addM_spec m fx fh (big (by linarith only [bs, hh, hx1]))
  have es := rndM200 m (val x + val xh)
  rw [← vs] at es
  have bs2 : |val (ExecFloat.Binary.add x xh m)| ≤ 3 * |val x| := by
    have := abs_le_of_sub es; linarith only [this, bs, hh, hx0]
  have bp : |val xl * val (ExecFloat.Binary.add x xh m)| ≤ 1 / 2 ^ 25 * |val x| * (3 * |val x|) :=
    pm (by rw [vl]; exact hl) bs2
  obtain ⟨fp, vp⟩ := mulM_spec m fl fs (big (by linarith only [bp, hsq1, hx1]))
  have ep := rndM200 m (val xl * val (ExecFloat.Binary.add x xh m))
  rw [← vp] at ep
  have ep2 : |val xl * (val (ExecFloat.Binary.add x xh m) - (val x + val xh))| ≤
      1 / 2 ^ 25 * |val x| * (3 / 4503599627370496 * |val x| + 1 / 2 ^ 200) :=
    pm (by rw [vl]; exact hl) (es.trans (by linarith only [bs, hh, ha]))
  set q := ExecFloat.Binary.mul xl (ExecFloat.Binary.add x xh m) m
  have ec : |val q - (val x ^ 2 - val xh * val xh)| ≤ 1 / 2 ^ 74 * (|val x| * |val x|) := by
    have e : val q - (val x ^ 2 - val xh * val xh) =
        (val q - val xl * val (ExecFloat.Binary.add x xh m)) +
          val xl * (val (ExecFloat.Binary.add x xh m) - (val x + val xh)) := by rw [vl]; ring
    rw [e]
    have := abs_add_le (val q - val xl * val (ExecFloat.Binary.add x xh m))
      (val xl * (val (ExecFloat.Binary.add x xh m) - (val x + val xh)))
    linarith only [this, ep, ep2, bp, hsq0, hx0, hsq1, hx1, ha]
  set b := ExecFloat.Binary.sub (ExecFloat.Binary.mul xh xh m) w m
  have hT0 := abs_nonneg (val x ^ 2 - val w)
  have bhw : |val xh * val xh - val w| ≤
      |val x ^ 2 - val w| + 1 / 2 ^ 23 * (|val x| * |val x|) := by
    have k := abs_sub (val x ^ 2 - val w) (val x ^ 2 - val xh * val xh)
    rw [show val x ^ 2 - val w - (val x ^ 2 - val xh * val xh) = val xh * val xh - val w by ring] at k
    have k2 : |val x ^ 2 - val xh * val xh| ≤ 1 / 2 ^ 25 * |val x| * (2 * |val x|) := by
      rw [show val x ^ 2 - val xh * val xh = (val x - val xh) * (val x + val xh) by ring]
      exact pm hl (by linarith only [bs, hh])
    linarith only [k, k2, hsq0]
  have es2 : |val b + val q - (val x ^ 2 - val w)| ≤
      1 / 4503599627370496 * |val x ^ 2 - val w| + 1 / 2 ^ 73 * (|val x| * |val x|) +
        1 / 2 ^ 200 := by
    have k := abs_add_le (val b - (val xh * val xh - val w))
      (val q - (val x ^ 2 - val xh * val xh))
    rw [show val b - (val xh * val xh - val w) + (val q - (val x ^ 2 - val xh * val xh)) =
        val b + val q - (val x ^ 2 - val w) by ring] at k
    linarith only [k, eb, ec, bhw, hsq0]
  have bT : |val x ^ 2 - val w| ≤ 131072 := by
    have := abs_sub (val x ^ 2) (val w)
    rw [abs_of_nonneg (sq_nonneg (val x)), hsq] at this
    rw [hsq]; linarith only [this, hsq1, hx1, hw]
  have bt := abs_le_of_sub es2
  obtain ⟨ft, vt⟩ := addM_spec m fb fp (big (by linarith only [bt, bT, hsq1, hx1]))
  change Fin64 t at ft
  change val t = _ at vt
  refine ⟨ft, ?_⟩
  have et := rndM200 m (val b + val q)
  rw [← vt] at et
  have k := abs_add_le (val t - (val b + val q)) (val b + val q - (val x ^ 2 - val w))
  rw [sub_add_sub_cancel] at k
  have hsq2 : |val x| * |val x| ≤ 1 := hsq1.trans (by linarith only [hx1])
  linarith only [k, et, es2, bt, hT0, hsq2, hsq0]

end Mathri.Atan.F64.AnyMode.NoFma.Pn
