/-
The kernel of `Mathri.Hypot.F64.AnyMode.NoFma.Fn` in any rounding mode: `h + l` is within `2^-70` of
`√(a² + b²)` relatively (`anKerNf_near`), for `2^-400 ≤ a ≤ 2^500` and `a·2^-29 ≤ b ≤ a`.
-/
module

public import Mathri.Hypot.F64.AnyMode.NoFma.Fn
import Mathri.F64.Hi26
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Interval
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

private theorem err_le (m : Mode) {z B : ℝ} (hz : |z| ≤ B) :
    |Model.roundAt fmt z m - z| ≤ 2 * u * B + 2 * η :=
  (roundAtM_err m z).trans (by
    have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 * u)
    linarith only [this])

/-- `L·RM(v + H) ≈ v² - H²`, for `L = v - H` small: what the kernel does with the halves. -/
private theorem half_err (m : Mode) : ∀ {X H L : Binary64} {v : ℝ}, Fin64 X → Fin64 H → Fin64 L → val X = v →
    1 / 2 ^ 429 ≤ v → v ≤ 2 ^ 502 → 0 ≤ val H → val H ≤ v → val L = v - val H →
    v - val H ≤ v / 2 ^ 25 →
    Fin64 (ExecFloat.Binary.mul L (ExecFloat.Binary.add X H m) m) ∧
      |val (ExecFloat.Binary.mul L (ExecFloat.Binary.add X H m) m) - (v * v - val H * val H)| ≤
        v * v / 2 ^ 74 ∧ |v * v - val H * val H| ≤ v * v / 2 ^ 24 := by
  intro X H L v fX fH fL vX v0 va H0 Hv vL Lv
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have v00 : 0 < v := lt_of_lt_of_le (by positivity) v0
  have e1020 : (2 : ℝ) ^ 1010 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have s1 : |val X + val H| ≤ 2 * v := by
    rw [vX, abs_of_nonneg (by linarith only [v00, H0])]; linarith only [Hv]
  have v2 : 2 * v ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ e1020
    refine (mul_le_mul_of_nonneg_left va (by norm_num)).trans ?_
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fu, vu⟩ := addM_spec m fX fH (s1.trans v2)
  have eu := err_le m s1
  rw [← vu, hu, vX] at eu
  set U := val (ExecFloat.Binary.add X H m) with hU
  have L0 : 0 ≤ val L := by rw [vL]; linarith only [Hv]
  have L1 : val L ≤ v / 2 ^ 25 := by rw [vL]; exact Lv
  have ηv : 2 * η ≤ 1 / 2 ^ 200 * v := by
    have h1 : 2 * η ≤ 1 / 2 ^ 200 * (1 / 2 ^ 429) := by unfold η; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left v0 (by positivity))
  have ηvv : 2 * η ≤ 1 / 2 ^ 200 * (v * v) := by
    have h1 : 2 * η ≤ 1 / 2 ^ 200 * (1 / 2 ^ 429 * (1 / 2 ^ 429)) := by unfold η; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul v0 v0 (by positivity) v00.le)
      (by positivity))
  have eu' : |U - (v + val H)| ≤ 5 / 2 ^ 53 * v := by linarith only [eu, ηv, v00]
  obtain ⟨u1, u2⟩ := abs_le.1 eu'
  have U0 : 0 ≤ U := by linarith only [u1, v00, H0]
  have U1 : U ≤ 201 / 100 * v := by linarith only [u2, Hv, v00]
  have pLU : val L * U ≤ 201 / 100 / 2 ^ 25 * (v * v) := by
    have := mul_le_mul L1 U1 U0 (by positivity)
    linarith only [this]
  have pLU0 : 0 ≤ val L * U := mul_nonneg L0 U0
  have vv0 : 0 ≤ v * v := mul_self_nonneg v
  have hz : |val L * val (ExecFloat.Binary.add X H m)| ≤ 201 / 100 / 2 ^ 25 * (v * v) := by
    rw [← hU, abs_of_nonneg pLU0]; exact pLU
  obtain ⟨f, w⟩ := mulM_spec m fL fu (hz.trans (by
    have h2 : v * v ≤ 2 ^ 502 * 2 ^ 502 := mul_le_mul va va v00.le (by positivity)
    rw [← pow_add] at h2
    refine le_trans ?_ e1020
    have h3 : (2 : ℝ) ^ (502 + 502) ≤ 2 ^ 1010 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [h2, h3, vv0]))
  have er := err_le m hz
  rw [← w, hu, ← hU] at er
  have d : |val L * U - (v * v - val H * val H)| ≤ 5 / 2 ^ 78 * (v * v) := by
    have e : val L * U - (v * v - val H * val H) = val L * (U - (v + val H)) := by
      rw [vL]; ring
    rw [e, abs_mul, abs_of_nonneg L0]
    have := mul_le_mul L1 eu' (abs_nonneg _) (by positivity)
    linarith only [this]
  refine ⟨f, ?_, ?_⟩
  · have := abs_sub_le (val (ExecFloat.Binary.mul L (ExecFloat.Binary.add X H m) m)) (val L * U)
      (v * v - val H * val H)
    linarith only [this, d, er, ηvv, vv0]
  · have e : v * v - val H * val H = val L * (v + val H) := by rw [vL]; ring
    rw [e, abs_mul, abs_of_nonneg L0, abs_of_nonneg (by linarith only [v00, H0])]
    have := mul_le_mul L1 (show v + val H ≤ 2 * v by linarith only [Hv])
      (by linarith only [v00, H0]) (by positivity)
    linarith only [this]

/-- The end of the kernel: `s + se + t ≈ S`, `s + se` from the high halves. -/
private theorem tail_near (m : Mode) {s se t : Binary64} {S T : ℝ} (fs : Fin64 s) (fse : Fin64 se)
    (ft : Fin64 t) (hS0 : 1 / 2 ^ 800 ≤ S) (hS1 : S ≤ 2 ^ 1001)
    (es : |val s - (S - T)| ≤ 3 / 2 ^ 52 * S) (hTa : |T| ≤ 1 / 2 ^ 24 * S)
    (htT : |val t - T| ≤ 3 / 2 ^ 74 * S) (hta : |val t| ≤ 2 / 2 ^ 24 * S)
    (hse : |val se| ≤ 4 / 2 ^ 52 * S) (ese : |val s + val se - (S - T)| ≤ 1 / 2 ^ 100 * S) :
    Fin64 (anTail m s se t).1 ∧ Fin64 (anTail m s se t).2 ∧
      |val (anTail m s se t).1 + val (anTail m s se t).2 - Real.sqrt S| ≤ 1 / 2 ^ 70 * Real.sqrt S ∧
      |val (anTail m s se t).2| ≤ 1 / 2 ^ 40 * Real.sqrt S := by
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) hS0
  have big : (2 : ℝ) ^ 1001 * 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add,
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have cap : ∀ z : ℝ, |z| ≤ 8 * S → |z| ≤ 2 ^ (1023 : ℤ) := fun z hz =>
    hz.trans (by linarith only [hS1, big])
  have hη : 2 * η ≤ S / 2 ^ 200 := by
    have : 2 * η ≤ 1 / 2 ^ 800 / 2 ^ 200 := by unfold η; norm_num
    exact this.trans (div_le_div_of_nonneg_right hS0 (by positivity))
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have rnd : ∀ {z c d : ℝ}, |z| ≤ c * S → (c / 2 ^ 52 + 1 / 2 ^ 200) * S ≤ d →
      |Model.roundAt fmt z m - z| ≤ d := fun {z c d} hz h => by
    refine (err_le m hz).trans (le_trans ?_ h)
    rw [hu]; linarith only [hη]
  have low : (2 : ℝ) ^ (-460 : ℤ) ≤ 1 / 2 ^ 429 := by
    rw [show (1 : ℝ) / 2 ^ 429 = 2 ^ (-429 : ℤ) by rw [zpow_neg, one_div]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold anTail
  dsimp only
  -- the root
  have hsS : |val s + val t - S| ≤ 4 / 2 ^ 52 * S := by
    have e : val s + val t - S = (val s - (S - T)) + (val t - T) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [es, htT, Sp])
  have hst : |val s + val t| ≤ 2 * S := by
    have h := abs_sub_abs_le_abs_sub (val s + val t) S
    rw [abs_of_pos Sp] at h
    linarith only [h, hsS, Sp]
  obtain ⟨fw, vw⟩ := addM_spec m fs ft (cap _ (hst.trans (by linarith only [Sp])))
  have ew := rnd (c := 2) (d := 3 / 2 ^ 52 * S) hst (by linarith only [Sp])
  rw [← vw] at ew
  set w := ExecFloat.Binary.add s t m with hwd
  clear_value w
  have hwS : |val w - S| ≤ 8 / 2 ^ 52 * S := by
    have := abs_sub_le (val w) (val s + val t) S
    linarith only [this, ew, hsS, Sp]
  have w0 : 0 ≤ val w := by
    have := (abs_le.1 hwS).1
    linarith only [this, Sp]
  set y := Real.sqrt S with hyd
  have y0 : 0 < y := Real.sqrt_pos.2 Sp
  have yy : y ^ 2 = S := Real.sq_sqrt Sp.le
  have hy400 : 1 / 2 ^ 400 ≤ y := by
    have : (1 / 2 ^ 400 : ℝ) ^ 2 ≤ S := by
      rw [div_pow, one_pow, ← pow_mul]; exact hS0
    exact Real.le_sqrt_of_sq_le this
  have hy501 : y ≤ 2 ^ 501 := by
    rw [hyd, Real.sqrt_le_left (by positivity), ← pow_mul]
    exact hS1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hηy : 2 * η ≤ y / 2 ^ 200 := by
    have : 2 * η ≤ 1 / 2 ^ 400 / 2 ^ 200 := by unfold η; norm_num
    exact this.trans (div_le_div_of_nonneg_right hy400 (by positivity))
  have hrs : |Real.sqrt (val w) - y| ≤ 8 / 2 ^ 52 * y := by
    have h1 : (Real.sqrt (val w) - y) * (Real.sqrt (val w) + y) = val w - S := by
      linear_combination Real.sq_sqrt w0 - yy
    have h2 : |Real.sqrt (val w) - y| * y ≤ |val w - S| := by
      rw [← h1, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) y0.le)]
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    refine le_of_mul_le_mul_right (h2.trans (hwS.trans (le_of_eq ?_))) y0
    rw [← yy]; ring
  have hrsabs : |Real.sqrt (val w)| ≤ 2 * y := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [(abs_le.1 hrs).2, y0]
  obtain ⟨fh, vh⟩ := sqrtM_spec m fw w0
  have eh0 : |Model.roundAt fmt (Real.sqrt (val w)) m - Real.sqrt (val w)| ≤ 3 / 2 ^ 52 * y :=
    (err_le m hrsabs).trans (by rw [hu]; linarith only [hηy, y0])
  rw [← vh] at eh0
  set h := ExecFloat.Binary.sqrt w m with hhd
  clear_value h y
  have hhy : |val h - y| ≤ 11 / 2 ^ 52 * y := by
    have := abs_sub_le (val h) (Real.sqrt (val w)) y
    linarith only [this, eh0, hrs]
  obtain ⟨hh1, hh2⟩ := abs_le.1 hhy
  have hh0 : 99 / 100 * y ≤ val h := by linarith only [hh1, y0]
  have hh3 : val h ≤ 101 / 100 * y := by linarith only [hh2, y0]
  have hhp : 0 < val h := lt_of_lt_of_le (by positivity) hh0
  have hhS : |val h * val h - S| ≤ 24 / 2 ^ 52 * S := by
    have e : val h * val h - S = (val h - y) * (val h + y) := by rw [← yy]; ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg hhp.le y0.le), ← yy]
    have := mul_le_mul hhy (show val h + y ≤ 201 / 100 * y by linarith only [hh3])
      (add_nonneg hhp.le y0.le) (by positivity)
    linarith only [this, mul_nonneg y0.le y0.le]
  -- the halves of `h`
  have h429 : 1 / 2 ^ 429 ≤ val h := by
    have h1 : (1 : ℝ) / 2 ^ 429 ≤ 99 / 100 * (1 / 2 ^ 400) := by norm_num
    linarith only [h1, hh0, hy400]
  have h502 : val h ≤ 2 ^ 502 := by
    have h1 : (2 : ℝ) ^ 502 = 2 * 2 ^ 501 := by rw [← pow_succ']
    rw [h1]; linarith only [hh3, hy501, y0]
  obtain ⟨fhh, hh00, hhle, hl_le, ghl, ghh⟩ := hi26_split fh (low.trans h429) (h502.trans (by
    rw [show (2 : ℝ) ^ (510 : ℤ) = 2 ^ 510 from zpow_natCast 2 510]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  set hh := hi26 h with hhhd
  set z := val hh with hzd
  clear_value hh z
  subst hzd
  have hl0 : 0 ≤ val h - val hh := sub_nonneg.2 hhle
  obtain ⟨fhl, val_hl⟩ := subM_exact m fh fhh (by
    rw [abs_of_nonneg hl0]
    refine le_trans (b := (2 : ℝ) ^ 502) (by linarith only [h502, hh00]) ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)) ghl
  set hl := ExecFloat.Binary.sub h hh m with hhld
  clear_value hl
  obtain ⟨fpr, epr, mpr⟩ := half_err m fh fhh fhl rfl h429 h502 hh00 hhle val_hl hl_le
  set pr := ExecFloat.Binary.mul hl (ExecFloat.Binary.add h hh m) m with hprd
  clear_value pr
  have hhS2 : val h * val h ≤ 2 * S := by
    have := (abs_le.1 hhS).2
    linarith only [this, Sp]
  have zlo : 49 / 50 * S ≤ val hh * val hh := by
    have e1 := (abs_le.1 mpr).2
    have e2 := (abs_le.1 hhS).1
    have := mul_self_nonneg (val h)
    linarith only [e1, e2, this, hhS2, Sp]
  have zhi : val hh * val hh ≤ val h * val h := mul_le_mul hhle hhle hh00 hhp.le
  obtain ⟨fzz, vzz⟩ := mulM_exact m fhh fhh (by
    rw [abs_of_nonneg (mul_self_nonneg _)]
    exact cap _ (by rw [abs_of_nonneg (mul_self_nonneg _)]; linarith only [zhi, hhS2, Sp])
      |> (le_abs_self _).trans) ghh
  set zz := ExecFloat.Binary.mul hh hh m with hzzd
  clear_value zz
  have hsT := es
  obtain ⟨sT1, sT2⟩ := abs_le.1 hsT
  obtain ⟨T1, T2⟩ := abs_le.1 hTa
  obtain ⟨H1, H2⟩ := abs_le.1 hhS
  have sA : val s ≤ 2 * val zz := by rw [vzz]; linarith only [sT2, T1, zlo, Sp]
  have sB : val zz ≤ 2 * val s := by rw [vzz]; linarith only [sT1, T2, zhi, H2, Sp]
  have gsz : Model.roundAt fmt (val s - val zz) = val s - val zz :=
    sterbenz (onGrid_val fs) (onGrid_val fzz) sA sB
  have gsz' : OnGrid (val s - val zz) := gsz ▸ onGrid_roundAt _
  have hsz : |val s - val zz| ≤ 1 / 2 ^ 22 * S := by
    have e1 := (abs_le.1 mpr).2
    have e2 := (abs_le.1 mpr).1
    have vv := mul_self_nonneg (val h)
    rw [vzz, abs_le]
    constructor <;> linarith only [sT1, sT2, T1, T2, H1, H2, e1, e2, hhS2, Sp, vv]
  obtain ⟨fsz, vsz⟩ := subM_exact m fs fzz (cap _ (hsz.trans (by linarith only [Sp]))) gsz'
  set sz := ExecFloat.Binary.sub s zz m with hszd
  clear_value sz
  -- `r`
  have hd1 : |val sz - val pr - (val s - val h * val h)| ≤ 1 / 2 ^ 73 * S := by
    have e : val sz - val pr - (val s - val h * val h) =
        -(val pr - (val h * val h - val hh * val hh)) := by rw [vsz, vzz]; ring
    rw [e, abs_neg]; exact epr.trans (by linarith only [hhS2, Sp])
  have hsh : |val s - val h * val h| ≤ 1 / 2 ^ 22 * S := by
    rw [abs_le]
    constructor <;> linarith only [sT1, sT2, T1, T2, H1, H2, Sp]
  have hd1a : |val sz - val pr| ≤ 2 / 2 ^ 22 * S := by
    have h := abs_sub_abs_le_abs_sub (val sz - val pr) (val s - val h * val h)
    linarith only [h, hd1, hsh, Sp]
  obtain ⟨fd, vd⟩ := subM_spec m fsz fpr (cap _ (hd1a.trans (by linarith only [Sp])))
  have ed := rnd (c := 2 / 2 ^ 22) (d := 1 / 2 ^ 72 * S) hd1a (by linarith only [Sp])
  rw [← vd] at ed
  set d := ExecFloat.Binary.sub sz pr m with hdd
  clear_value d
  have hsew : |val se + val t| ≤ 3 / 2 ^ 24 * S :=
    (abs_add_le _ _).trans (by linarith only [hse, hta, Sp])
  obtain ⟨fv, vv⟩ := addM_spec m fse ft (cap _ (hsew.trans (by linarith only [Sp])))
  have ev := rnd (c := 3 / 2 ^ 24) (d := 1 / 2 ^ 73 * S) hsew (by linarith only [Sp])
  rw [← vv] at ev
  set v := ExecFloat.Binary.add se t m with hvd
  clear_value v
  -- `ρ = S - h²`
  set ρ := S - val h * val h with hρd
  clear_value ρ
  have hρ : |ρ| ≤ 24 / 2 ^ 52 * S := by rw [hρd, abs_sub_comm]; exact hhS
  have hex : |val d + val v - ρ| ≤ 7 / 2 ^ 73 * S := by
    have e : val d + val v - ρ = (val d - (val sz - val pr)) +
        (val sz - val pr - (val s - val h * val h)) + (val v - (val se + val t)) +
        (val s + val se - (S - T)) + (val t - T) := by
      rw [hρd]; ring
    have k : ∀ v1 v2 v3 v4 v5 : ℝ, |v1 + v2 + v3 + v4 + v5| ≤ |v1| + |v2| + |v3| + |v4| + |v5| :=
      fun v1 v2 v3 v4 v5 => by
        linarith only [abs_add_le (v1 + v2 + v3 + v4) v5, abs_add_le (v1 + v2 + v3) v4,
          abs_add_le (v1 + v2) v3, abs_add_le v1 v2]
    rw [e]
    exact (k _ _ _ _ _).trans (by linarith only [ed, hd1, ev, ese, htT, Sp])
  have hdv : |val d + val v| ≤ 25 / 2 ^ 52 * S := by
    have h := abs_sub_abs_le_abs_sub (val d + val v) ρ
    linarith only [h, hex, hρ, Sp]
  obtain ⟨fr, vr⟩ := addM_spec m fd fv (cap _ (hdv.trans (by linarith only [Sp])))
  have er := rnd (c := 25 / 2 ^ 52) (d := 1 / 2 ^ 95 * S) hdv (by linarith only [Sp])
  rw [← vr] at er
  set lo := ExecFloat.Binary.add d v m with hlod
  clear_value lo
  have hloρ : |val lo - ρ| ≤ 1 / 2 ^ 70 * S := by
    have := abs_sub_le (val lo) (val d + val v) ρ
    linarith only [this, er, hex, Sp]
  have hlo : |val lo| ≤ 25 / 2 ^ 52 * S := by
    have h := abs_sub_abs_le_abs_sub (val lo) ρ
    linarith only [h, hloρ, hρ, Sp]
  -- the division
  obtain ⟨f2h, v2h⟩ := addM_spec m fh fh (by
    rw [abs_of_nonneg (add_nonneg hhp.le hhp.le)]
    have h1 : (2 : ℝ) * 2 ^ 502 ≤ 2 ^ (1023 : ℤ) := by
      rw [← pow_succ', show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h502])
  rw [← two_mul, roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fh))] at v2h
  set h2 := ExecFloat.Binary.add h h m with h2d
  clear_value h2
  have h2p : 0 < val h2 := by rw [v2h]; exact mul_pos two_pos hhp
  have hquo : |val lo / val h2| ≤ 13 / 2 ^ 52 * y := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p, v2h]
    refine hlo.trans ?_
    have := mul_le_mul_of_nonneg_left hh0 (show (0 : ℝ) ≤ 26 / 2 ^ 52 * y by positivity)
    rw [← yy]
    linarith only [this, mul_nonneg y0.le y0.le]
  obtain ⟨fll, vll⟩ := divM_spec m fr f2h h2p.ne' (by
    refine hquo.trans (le_trans (b := y) (by linarith only [y0]) (hy501.trans ?_))
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have ell : |Model.roundAt fmt (val lo / val h2) m - val lo / val h2| ≤ 1 / 2 ^ 95 * y :=
    (err_le m hquo).trans (by rw [hu]; linarith only [hηy, y0])
  rw [← vll] at ell
  set l := ExecFloat.Binary.div lo h2 m with hld
  clear_value l
  refine ⟨fh, fll, ?_, ?_⟩
  swap
  · have h := abs_sub_abs_le_abs_sub (val l) (val lo / val h2)
    linarith only [h, ell, hquo, y0]
  have e : val h + val l - y = (y - val h) ^ 2 / val h2 + (val lo - ρ) / val h2 +
      (val l - val lo / val h2) := by
    have hy2 : y ^ 2 = ρ + val h * val h := by rw [yy, hρd]; ring
    have hn : val h ≠ 0 := hhp.ne'
    rw [v2h]; field_simp; linear_combination -hy2
  have t1 : |(y - val h) ^ 2 / val h2| ≤ 1 / 2 ^ 90 * y := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p, abs_of_nonneg (sq_nonneg _)]
    have h1 : |y - val h| ≤ 11 / 2 ^ 52 * y := by rw [abs_sub_comm]; exact hhy
    have h3 := mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
    rw [abs_mul_abs_self] at h3
    rw [sq, v2h]
    have h4 := mul_le_mul_of_nonneg_left hh0 (show (0 : ℝ) ≤ 2 / 2 ^ 90 * y by positivity)
    linarith only [h3, h4, mul_nonneg y0.le y0.le]
  have t2 : |(val lo - ρ) / val h2| ≤ 6 / 10 / 2 ^ 70 * y := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p, v2h]
    refine hloρ.trans ?_
    have h4 := mul_le_mul_of_nonneg_left hh0 (show (0 : ℝ) ≤ 12 / 10 / 2 ^ 70 * y by positivity)
    rw [← yy]
    linarith only [h4, mul_nonneg y0.le y0.le]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le ((y - val h) ^ 2 / val h2) ((val lo - ρ) / val h2)
  linarith only [this, t1, t2, ell, y0]

/-- **`h + l` in any mode**: within `2^-70` of `√(a² + b²)`. -/
theorem anKerNf_near (m : Mode) {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (ha0 : 1 / 2 ^ 400 ≤ val A) (ha1 : val A ≤ 2 ^ 500) (hb0 : val A / 2 ^ 29 ≤ val B)
    (hb1 : val B ≤ val A) :
    Fin64 (anKerNf m A B).1 ∧ Fin64 (anKerNf m A B).2 ∧
      |val (anKerNf m A B).1 + val (anKerNf m A B).2 - Real.sqrt (val A ^ 2 + val B ^ 2)| ≤
        1 / 2 ^ 70 * Real.sqrt (val A ^ 2 + val B ^ 2) ∧
      |val (anKerNf m A B).2| ≤ 1 / 2 ^ 40 * Real.sqrt (val A ^ 2 + val B ^ 2) := by
  set a := val A with haA
  set b := val B with hbB
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha0
  have b0' : 1 / 2 ^ 429 ≤ b := by
    refine le_trans ?_ hb0
    rw [show (1 : ℝ) / 2 ^ 429 = 1 / 2 ^ 400 / 2 ^ 29 by rw [div_div, ← pow_add]]
    exact div_le_div_of_nonneg_right ha0 (by positivity)
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) b0'
  set S := a ^ 2 + b ^ 2 with hSd
  have haS : a * a ≤ S := by rw [hSd, ← sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hbb : b * b ≤ a * a := mul_le_mul hb1 hb1 b0.le a0.le
  have hS0 : 1 / 2 ^ 800 ≤ S := by
    have := mul_le_mul ha0 ha0 (by positivity) a0.le
    rw [show (1 : ℝ) / 2 ^ 400 * (1 / 2 ^ 400) = 1 / 2 ^ 800 by rw [div_mul_div_comm, ← pow_add, one_mul]] at this
    exact this.trans haS
  have hS1 : S ≤ 2 ^ 1001 := by
    have h1 := mul_le_mul ha1 ha1 a0.le (by positivity)
    have h2 : S ≤ 2 * (a * a) := by rw [hSd, sq, sq]; linarith only [hbb]
    have e : (2 : ℝ) ^ 1001 = 2 * (2 ^ 500 * 2 ^ 500) := by rw [← pow_add, ← pow_succ']
    rw [e]; exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) hS0
  have big : (2 : ℝ) ^ 1001 * 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add,
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have cap : ∀ z : ℝ, |z| ≤ 8 * S → |z| ≤ 2 ^ (1023 : ℤ) := fun z hz =>
    hz.trans (by linarith only [hS1, big])
  have hη : 2 * η ≤ S / 2 ^ 200 := by
    have : 2 * η ≤ 1 / 2 ^ 800 / 2 ^ 200 := by unfold η; norm_num
    exact this.trans (div_le_div_of_nonneg_right hS0 (by positivity))
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  -- one rounding of a value within `c·S`
  have rnd : ∀ {z c d : ℝ}, |z| ≤ c * S → (c / 2 ^ 52 + 1 / 2 ^ 200) * S ≤ d →
      |Model.roundAt fmt z m - z| ≤ d := fun {z c d} hz h => by
    refine (err_le m hz).trans (le_trans ?_ h)
    rw [hu]; linarith only [hη]
  -- the halves
  have low : (2 : ℝ) ^ (-460 : ℤ) ≤ 1 / 2 ^ 429 := by
    rw [show (1 : ℝ) / 2 ^ 429 = 2 ^ (-429 : ℤ) by rw [zpow_neg, one_div]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have high : (2 : ℝ) ^ 500 ≤ 2 ^ (510 : ℤ) := by
    rw [show (2 : ℝ) ^ (510 : ℤ) = 2 ^ 510 from zpow_natCast 2 510]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ab : 1 / 2 ^ 429 ≤ a := le_trans b0' hb1
  obtain ⟨fah, ah0, ahle, al_le, gal, gaa⟩ := hi26_split fA (low.trans ab) (ha1.trans high)
  obtain ⟨fbh, bh0, bhle, bl_le, gbl, gbb⟩ :=
    hi26_split fB (low.trans b0') ((hb1.trans ha1).trans high)
  have hmono : val (hi26 B) ≤ val (hi26 A) := hi26_mono fA fB
    (le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) low) b0') hb1
  rw [← haA] at ahle al_le gal
  rw [← hbB] at bhle bl_le gbl
  unfold anKerNf
  dsimp only
  set ah := hi26 A with had
  set bh := hi26 B with hbd
  set x := val ah with hxd
  set y := val bh with hyd'
  clear_value ah bh x y
  subst hxd hyd'
  have small : ∀ z : ℝ, |z| ≤ a → |z| ≤ 2 ^ (1023 : ℤ) := fun z hz => hz.trans (ha1.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have hal0 : 0 ≤ a - val ah := sub_nonneg.2 ahle
  have hbl0 : 0 ≤ b - val bh := sub_nonneg.2 bhle
  obtain ⟨fal, val_al⟩ := subM_exact m fA fah (by
    rw [← haA]; exact small _ (by rw [abs_of_nonneg hal0]; linarith only [ah0])) (by rw [← haA]; exact gal)
  obtain ⟨fbl, val_bl⟩ := subM_exact m fB fbh (by
    rw [← hbB]; exact small _ (by rw [abs_of_nonneg hbl0]; linarith only [bh0, hb1])) (by
      rw [← hbB]; exact gbl)
  rw [← haA] at val_al
  rw [← hbB] at val_bl
  set al := ExecFloat.Binary.sub A ah m with hald
  set bl := ExecFloat.Binary.sub B bh m with hbld
  clear_value al bl
  -- the squares of the high halves
  have hxx : val ah * val ah ≤ a * a := mul_le_mul ahle ahle ah0 a0.le
  have hyy : val bh * val bh ≤ b * b := mul_le_mul bhle bhle bh0 b0.le
  have hxxS : |val ah * val ah| ≤ 1 * S := by
    rw [abs_of_nonneg (mul_self_nonneg _), one_mul]; exact hxx.trans haS
  have hyyS : |val bh * val bh| ≤ 1 * S := by
    rw [abs_of_nonneg (mul_self_nonneg _), one_mul]; exact (hyy.trans hbb).trans haS
  obtain ⟨fp, vp⟩ := mulM_exact m fah fah (cap _ (hxxS.trans (by linarith only [Sp]))) gaa
  obtain ⟨fq, vq⟩ := mulM_exact m fbh fbh (cap _ (hyyS.trans (by linarith only [Sp]))) gbb
  set p := ExecFloat.Binary.mul ah ah m with hpd
  set q := ExecFloat.Binary.mul bh bh m with hqd
  clear_value p q
  have p0 : 0 ≤ val p := by rw [vp]; exact mul_self_nonneg _
  have q0 : 0 ≤ val q := by rw [vq]; exact mul_self_nonneg _
  have hqp : val q ≤ val p := by
    rw [vp, vq]; exact mul_le_mul hmono hmono bh0 ah0
  have hpq : |val p + val q| ≤ 2 * S := by
    rw [abs_of_nonneg (add_nonneg p0 q0), vp, vq]
    have := (abs_le.1 hxxS).2
    have := (abs_le.1 hyyS).2
    linarith only [‹val ah * val ah ≤ 1 * S›, ‹val bh * val bh ≤ 1 * S›]
  obtain ⟨fs, vs⟩ := addM_spec m fp fq (cap _ (hpq.trans (by linarith only [Sp])))
  have es := rnd (d := 3 / 2 ^ 52 * S) hpq (by linarith only [Sp])
  rw [← vs] at es
  set s := ExecFloat.Binary.add p q m with hsd
  clear_value s
  have hsabs : |val s| ≤ 3 * S := by
    have h := abs_sub_abs_le_abs_sub (val s) (val p + val q)
    linarith only [h, es, hpq, Sp]
  -- `s - p` is exact
  have hp1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val p| := by
    have hx0 : (2 : ℝ) ^ (-401 : ℤ) ≤ val ah := by
      have h1 : 1 / 2 ^ 400 / 2 ≤ val ah := by linarith only [al_le, ha0]
      rwa [show (1 : ℝ) / 2 ^ 400 / 2 = 2 ^ (-401 : ℤ) by
        rw [div_div, ← pow_succ, zpow_neg, one_div]; norm_num] at h1
    have h2 := mul_le_mul hx0 hx0 (two_zpow_pos _).le ah0
    rw [← zpow_add₀ (by norm_num), ← vp] at h2
    rw [abs_of_nonneg p0]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h2
  have gsp : OnGrid (val s - val p) := by
    have := onGrid_neg (f2s_first_onGrid m (onGrid_val fp) (onGrid_val fq)
      (by rw [abs_of_nonneg p0, abs_of_nonneg q0]; exact hqp) hp1000)
    rwa [neg_sub, ← vs] at this
  have hsp : |val s - val p| ≤ 5 * S := by
    have h := abs_sub (val s) (val p)
    have h' : |val p| ≤ |val p + val q| := by
      rw [abs_of_nonneg p0, abs_of_nonneg (add_nonneg p0 q0)]; linarith only [q0]
    linarith only [h, h', hsabs, hpq, Sp]
  obtain ⟨fsp, vsp⟩ := subM_exact m fs fp (cap _ (hsp.trans (by linarith only [Sp]))) gsp
  set sp := ExecFloat.Binary.sub s p m with hspd
  clear_value sp
  have hqsp : |val q - val sp| ≤ 3 / 2 ^ 52 * S := by
    rw [vsp, show val q - (val s - val p) = -(val s - (val p + val q)) by ring, abs_neg]; exact es
  obtain ⟨fse, vse⟩ := subM_spec m fq fsp (cap _ (hqsp.trans (by linarith only [Sp])))
  have ese := rnd (c := 3 / 2 ^ 52) (d := 1 / 2 ^ 100 * S) hqsp (by linarith only [Sp])
  rw [← vse] at ese
  set se := ExecFloat.Binary.sub q sp m with hsed
  clear_value se
  -- the rest `t`, and `hl·(h + hh)`: `L·RM(v + H) ≈ v² - H²`
  have a502 : a ≤ 2 ^ 502 := ha1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fta, eta, mta⟩ := half_err m fA fah fal haA.symm ab a502 ah0 ahle val_al al_le
  obtain ⟨ftb, etb, mtb⟩ := half_err m fB fbh fbl hbB.symm b0' (hb1.trans a502) bh0 bhle val_bl bl_le
  set ta := ExecFloat.Binary.mul al (ExecFloat.Binary.add A ah m) m with htad
  set tb := ExecFloat.Binary.mul bl (ExecFloat.Binary.add B bh m) m with htbd
  clear_value ta tb
  set T := S - val p - val q with hTd
  have hT : T = (a * a - val ah * val ah) + (b * b - val bh * val bh) := by
    rw [hTd, vp, vq, hSd]; ring
  have hsq : a * a + b * b = S := by rw [hSd]; ring
  have hsum : |val ta + val tb - T| ≤ 1 / 2 ^ 74 * S := by
    have e : val ta + val tb - T = (val ta - (a * a - val ah * val ah)) +
        (val tb - (b * b - val bh * val bh)) := by rw [hT]; ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [eta, etb, hsq])
  have hTa : |T| ≤ 1 / 2 ^ 24 * S := by
    rw [hT]; exact (abs_add_le _ _).trans (by linarith only [mta, mtb, hsq])
  have hsumabs : |val ta + val tb| ≤ 2 / 2 ^ 24 * S := by
    have h := abs_sub_abs_le_abs_sub (val ta + val tb) T
    linarith only [h, hsum, hTa, Sp]
  obtain ⟨ft, vt⟩ := addM_spec m fta ftb (cap _ (hsumabs.trans (by linarith only [Sp])))
  have et := rnd (c := 2 / 2 ^ 24) (d := 1 / 2 ^ 73 * S) hsumabs (by linarith only [Sp])
  rw [← vt] at et
  set t := ExecFloat.Binary.add ta tb m with htd
  clear_value t
  have htT : |val t - T| ≤ 3 / 2 ^ 74 * S := by
    have := abs_sub_le (val t) (val ta + val tb) T
    linarith only [this, et, hsum]
  have hta : |val t| ≤ 2 / 2 ^ 24 * S := by
    have h := abs_sub_abs_le_abs_sub (val t) T
    linarith only [h, htT, hTa, Sp]
  have es' : |val s - (S - T)| ≤ 3 / 2 ^ 52 * S := by
    rw [hTd, show S - (S - val p - val q) = val p + val q by ring]; exact es
  have hse : |val se| ≤ 4 / 2 ^ 52 * S := by
    have h := abs_sub_abs_le_abs_sub (val se) (val q - val sp)
    linarith only [h, ese, hqsp, Sp]
  have ese' : |val s + val se - (S - T)| ≤ 1 / 2 ^ 100 * S := by
    rw [show val s + val se - (S - T) = val se - (val q - val sp) by rw [hTd, vsp]; ring]
    exact ese
  exact tail_near m fs fse ft hS0 hS1 es' hTa htT hta hse ese'

end Mathri.Hypot.F64.AnyMode.NoFma
