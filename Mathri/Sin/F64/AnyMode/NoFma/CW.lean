/-
The Cody–Waite reduction without FMA in any rounding mode `m`, for `2^-27 ≤ |x| < 64`:

    s  = x·128/π + 1.5·2^36      in two operations; k from the word of s (`Mathri.F64.near36K`)
    r1 = x - k·C1                exact
    w  = k·C2                    exact
    rh = r1 - w
    rl = ((r1 - rh) - w) - k·C3

`C1 + C2 + C3 = π/128` to `2^-147`, the constants of `Mathri.NoFma.nfCWF`. `r1 - rh` is exact in
every mode. The absolute error is at most `2^-128` since `rh = r1 - w` exactly where `r` is below
`2^-59`: then `rl = -RM(k·C3)`, one rounding only.
-/
module

public import Mathri.Sin.F64.NoFma.CW
public import Mathri.F64.Mode
public import Mathri.F64.ModeNear
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.PiBounds
import Mathri.Sin.F64.AnyMode.Kernel

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.NoFma (wCW1 wCW2 wCW3 qCW1 qCW2 qCW3 nfCW_consts nfCW_P123)

set_option exponentiation.threshold 2000

/-- `s = x·128/π + 1.5·2^36`, in two operations. -/
def nfCWMs (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wMK : Binary64) m)
    (ExecFloat.Binary.ofNatBits wSh36 : Binary64) m

/-- The reduction: the index, `rh` and `rl`. -/
noncomputable def nfCWM (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  let s := nfCWMs m x
  let kf := near36K m s
  let r1 := ExecFloat.Binary.sub x
    (ExecFloat.Binary.mul kf (ExecFloat.Binary.ofNatBits wCW1 : Binary64) m) m
  let w := ExecFloat.Binary.mul kf (ExecFloat.Binary.ofNatBits wCW2 : Binary64) m
  let rh := ExecFloat.Binary.sub r1 w m
  ((near36B s >>> 16).setWidth 32, rh,
    ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub r1 rh m) w m)
      (ExecFloat.Binary.mul kf (ExecFloat.Binary.ofNatBits wCW3 : Binary64) m) m)

private theorem an_rnd (m : Mode) {x z : ℝ} (h : x = Model.roundAt fmt z m) :
    |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
  rw [h]; exact weakenM (roundAtM_err m z)

/-- The integer `k`, within `1/2 + 2^-15` of `x·128/π`. -/
private theorem nfCWM_index (m : Mode) {x : Binary64} (hx : Fin64 x) (hhi : |val x| < 64) :
    ∃ K : ℤ, (((near36B (nfCWMs m x) >>> 16).setWidth 32).toNat : ℤ) % 256 = K % 256 ∧
      Fin64 (near36K m (nfCWMs m x)) ∧ val (near36K m (nfCWMs m x)) = K ∧
      |(K : ℝ) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 15 ∧
      |(K : ℝ)| ≤ 2609 := by
  obtain ⟨-, -, ⟨hMKf, hMKv⟩, -⟩ := crRed_consts
  obtain ⟨fC, vC⟩ := wSh36_val
  push_cast at hMKv
  have hXMK : |val x * (5734161139222659 / 140737488355328)| ≤ 2608 := by
    refine (abs_mul_le_const (by norm_num) hhi.le).trans ?_; norm_num
  obtain ⟨fp, vp⟩ := mulM_spec m hx hMKf (by rw [hMKv]; exact fin_le (by linarith only [hXMK]))
  rw [hMKv] at vp
  have ep := an_rnd m vp
  have ep' : |val (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wMK : Binary64) m) -
      val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 40 := by
    linarith only [ep, hXMK]
  have bp : |val (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wMK : Binary64) m)|
      ≤ 2609 := by
    have := abs_le_of_sub ep'; linarith only [this, hXMK]
  obtain ⟨fs, vs⟩ := addM_spec m fp fC (by
    rw [vC]; refine fin_le ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 103079215104)]; linarith only [bp])
  rw [vC] at vs
  obtain ⟨K, hidx, fk, vk, hK, -⟩ := near36_spec m (s := nfCWMs m x) fs
    (p := val (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wMK : Binary64) m))
    (bp.trans (by norm_num)) vs
  have hKp : |(K : ℝ) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 15 := by
    have := abs_sub_le (K : ℝ)
      (val (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wMK : Binary64) m))
      (val x * (5734161139222659 / 140737488355328))
    linarith only [this, hK, ep']
  have hKb : |(K : ℝ)| ≤ 2609 := by
    have := abs_le_of_sub hKp; linarith only [this, hXMK]
  refine ⟨K, ?_, fk, vk, hKp, hKb⟩
  rw [BitVec.toNat_setWidth]
  omega

/-- The reduced argument, from `k` within `1/2 + 2^-15` of `x·128/π`. -/
private theorem nfCWM_r_bounds {X : ℝ} {K : ℤ} (hhi : |X| < 64)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 15) :
    |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |X - K * Real.pi / 128| ≤ 12274 / 1000000 := by
  have hpi4 := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  obtain ⟨hip1, hip2⟩ := ip_bounds
  have hd : |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 1 / 2 ^ 48 := by
    rw [abs_le]; unfold ipLo ipHi at *; push_cast at *
    constructor <;> linarith only [hip1, hip2]
  have h1 := pm hhi.le hd
  have hT : |X * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 14 := by
    have e : X * (128 / Real.pi) - K = X * (128 / Real.pi - 5734161139222659 / 140737488355328) -
        ((K : ℝ) - X * (5734161139222659 / 140737488355328)) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_; linarith only [h1, hKp]
  have hre : X - K * Real.pi / 128 = (X * (128 / Real.pi) - K) * (Real.pi / 128) := by field_simp
  have hrb : |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 13) := by
    rw [hre, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
    refine (mul_le_mul_of_nonneg_right hT (by positivity)).trans (le_of_eq ?_); ring
  exact ⟨hrb.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)),
    by linarith only [hrb, hpi4]⟩

/-- `r1 = x - k·C1` is a grid point, and a multiple of `2^-59` unless `k = 0`. -/
private theorem nfCWM_r1_grid {X : ℝ} {K : ℤ} (hX : OnGrid X) (hKb : |(K : ℝ)| ≤ 2609)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 15)
    (hr0 : |X - K * Real.pi / 128| ≤ 12274 / 1000000) :
    |X - K * qCW1| ≤ 12275 / 1000000 ∧ OnGrid (X - K * qCW1) ∧
      (K ≠ 0 → ∃ j : ℤ, X - K * qCW1 = j * 2 ^ (-59 : ℤ)) := by
  have hq1 : (qCW1 : ℝ) = 863554413089 / 2 ^ 45 := by unfold qCW1; push_cast; ring
  have hKP1 := pm hKb nfCW_P123.2.2
  have hz1 : |X - K * qCW1| ≤ 12275 / 1000000 := by
    rw [show X - K * qCW1 = (X - K * Real.pi / 128) + K * (Real.pi / 128 - qCW1) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [hr0, hKP1]
  have hj : K ≠ 0 → ∃ j : ℤ, X - K * qCW1 = j * 2 ^ (-59 : ℤ) := by
    intro hK0
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
    have hX7 : (2 : ℝ) ^ (-7 : ℤ) ≤ |X| := by
      have h1 := abs_sub_abs_le_abs_sub (K : ℝ) (X * (5734161139222659 / 140737488355328))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h1
      rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]
      linarith only [h1, hKp, hK1]
    obtain ⟨n, hn⟩ := exists_int_of_le hX (-7) hX7
    refine ⟨n - K * 863554413089 * 2 ^ 14, ?_⟩
    rw [hn, hq1]; push_cast
    rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]
    ring
  refine ⟨hz1, ?_, hj⟩
  by_cases hK0 : K = 0
  · rw [hK0]; simp only [Int.cast_zero, zero_mul, sub_zero]; exact hX
  obtain ⟨j, h⟩ := hj hK0
  rw [h]
  refine onGrid_of_int j (-59) ?_ (by norm_num)
  have : |(j : ℝ)| < 2 ^ 53 := by
    have e : (j : ℝ) = (X - K * qCW1) * 2 ^ 59 := by
      rw [h, show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]; field_simp
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 59)]
    linarith only [hz1]
  exact_mod_cast this

/-- `k·C` is a grid point for a constant `C = c·2^-e` of 40 bits and `|k| ≤ 2609`. -/
private theorem nfCWM_kc_grid {K : ℤ} (hKb : |(K : ℝ)| ≤ 2609) (c : ℤ) (e : ℕ) (hc : |c| < 2 ^ 40)
    (he : e ≤ 1074) : OnGrid ((K : ℝ) * (c / 2 ^ e)) := by
  have h : (K : ℝ) * (c / 2 ^ e) = ((K * c : ℤ) : ℝ) * 2 ^ (-(e : ℤ)) := by
    push_cast; rw [zpow_neg, zpow_natCast]; ring
  rw [h]
  refine onGrid_of_int _ _ ?_ (by omega)
  have hK : |K| ≤ 2609 := by exact_mod_cast hKb
  rw [abs_mul]
  calc |K| * |c| ≤ 2609 * (2 ^ 40) := mul_le_mul hK hc.le (abs_nonneg _) (by norm_num)
    _ < 2 ^ 53 := by norm_num

/-- `r1 - RM(r1 - w)` is exact, `r1` a multiple of `2^-59` and `w = k·C2`. -/
private theorem nfCWM_sub_grid (m : Mode) {K j1 : ℤ} {a w : ℝ} (hK0 : K ≠ 0)
    (hKb : |(K : ℝ)| ≤ 2609) (hj : a = j1 * 2 ^ (-59 : ℤ)) (hwg : OnGrid w) (hw : w = K * qCW2)
    (hz : |a - w| ≤ 12276 / 1000000) : OnGrid (a - Model.roundAt fmt (a - w) m) := by
  have hq : (qCW2 : ℝ) = 899869673869 / 2 ^ 86 := by unfold qCW2; push_cast; ring
  have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
  have hwa : |w| = |(K : ℝ)| * (899869673869 / 2 ^ 86) := by
    rw [hw, hq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 899869673869 / 2 ^ 86)]
  have hw1 : 1 / 2 ^ 47 ≤ |w| := by rw [hwa]; linarith only [hK1]
  have hwb : |w| ≤ 1 / 2 ^ 22 := by rw [hwa]; linarith only [hKb]
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hw1; norm_num at hw1
  obtain ⟨E, hE1, hE2⟩ := exists_binade hw0
  have hEle : E ≤ -7 := by
    have : (2 : ℝ) ^ E ≤ 2 ^ (-22 : ℤ) := by
      rw [show (2 : ℝ) ^ (-22 : ℤ) = 1 / 2 ^ 22 by norm_num]; linarith only [hE1, hwb]
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hEge : -1022 ≤ E := by
    have : (2 : ℝ) ^ (-47 : ℤ) < 2 ^ (E + 1) := by
      rw [show (2 : ℝ) ^ (-47 : ℤ) = 1 / 2 ^ 47 by norm_num]; exact lt_of_le_of_lt hw1 hE2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  exact sub_round_onGridM m (a := a) (b := w) (-59) E ⟨j1, hj⟩ hwg hE1 hE2 (by omega) (by
    rw [show (-59 : ℤ) + 53 = -6 by norm_num, show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]
    linarith only [hz]) (by omega)

/-- The bounds on `rl` and on the error, on real numbers, for `rh = RM(z)` with `z` near `r` and
`f = RM(k·C3)`: `e` is `RM(z - rh)` and `rl = RM(e - f)`. -/
private theorem nfCWM_real {z r rh e f rl q : ℝ} (hz : |z - r| ≤ 1 / 2 ^ 76)
    (hq : |q| ≤ 5865 / 10000 / 2 ^ 76) (hP : |z - q - r| ≤ 1 / 2 ^ 135)
    (hrh : |rh - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200)
    (he : |e - (z - rh)| ≤ 1 / 4503599627370496 * |z - rh| + 1 / 2 ^ 200)
    (hf : |f - q| ≤ 1 / 4503599627370496 * |q| + 1 / 2 ^ 200)
    (hrl : |rl - (e - f)| ≤ 1 / 4503599627370496 * |e - f| + 1 / 2 ^ 200)
    (hsmall : |r| < 1 / 2 ^ 59 → rh = z ∧ e = 0 ∧ rl = -f) :
    |rl| ≤ 1 / 2 ^ 50 * |r| + 3 / 5 / 2 ^ 76 ∧
      |rh + rl - r| ≤ 1 / 2 ^ 68 * |r| + 1 / 2 ^ 128 := by
  have hr0 := abs_nonneg r
  have bz : |z| ≤ |r| + 1 / 2 ^ 76 := by have := abs_le_of_sub hz; linarith only [this]
  have d1 : |z - rh| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
    rw [abs_sub_comm]; exact hrh
  have be : |e| ≤ (1 + 1 / 2 ^ 52) * |z - rh| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub he; linarith only [this]
  have bf : |f| ≤ (1 + 1 / 2 ^ 52) * |q| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hf; linarith only [this]
  have t := abs_sub e f
  have brl : |rl| ≤ (1 + 1 / 2 ^ 52) * |e - f| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hrl; linarith only [this]
  refine ⟨by linarith only [brl, t, be, bf, d1, bz, hq, hr0], ?_⟩
  have hf' : |q - f| ≤ 1 / 4503599627370496 * |q| + 1 / 2 ^ 200 := by rw [abs_sub_comm]; exact hf
  rcases lt_or_ge |r| (1 / 2 ^ 59) with h | h
  · obtain ⟨h1, -, h3⟩ := hsmall h
    rw [show rh + rl - r = (q - f) + (z - q - r) by rw [h1, h3]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hf', hq, hP, hr0]
  · have id : rh + rl - r = (rl - (e - f)) + (e - (z - rh)) + (q - f) + (z - q - r) := by ring
    rw [id]
    refine (abs_add4 _ _ _ _).trans ?_
    linarith only [hrl, he, hf', hP, t, be, bf, d1, bz, hq, h]

set_option maxRecDepth 20000 in
/-- **The Cody–Waite reduction without FMA in any mode**, for `2^-27 ≤ |x| < 64`. -/
theorem nfCWM_ok (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hhi : |val x| < 64) :
    ∃ K : ℤ, ((nfCWM m x).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (nfCWM m x).2.1 ∧
      Fin64 (nfCWM m x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (nfCWM m x).2.1| ≤ 1 / 80 ∧
      |val (nfCWM m x).2.2| ≤ 1 / 2 ^ 50 * |val x - K * Real.pi / 128| + 3 / 5 / 2 ^ 76 ∧
      (val (nfCWM m x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (nfCWM m x).2.1|) ∧
      |val (nfCWM m x).2.1 + val (nfCWM m x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 68 * |val x - K * Real.pi / 128| + 1 / 2 ^ 128 := by
  obtain ⟨K, hidx, fk, vk, hKp, hKb⟩ := nfCWM_index m hx hhi
  obtain ⟨⟨hC1f, hC1v⟩, ⟨hC2f, hC2v⟩, ⟨hC3f, hC3v⟩⟩ := nfCW_consts
  obtain ⟨hP123, hP12, -⟩ := nfCW_P123
  obtain ⟨hrb, hr0⟩ := nfCWM_r_bounds hhi hKp
  obtain ⟨hz1, hr1g, hj1⟩ := nfCWM_r1_grid (onGrid_val hx) hKb hKp hr0
  have big : (1000 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) two64_le
  have hq1 : (qCW1 : ℝ) = (863554413089 : ℤ) / 2 ^ 45 := by unfold qCW1; push_cast; ring
  have hq2 : (qCW2 : ℝ) = (899869673869 : ℤ) / 2 ^ 86 := by unfold qCW2; push_cast; ring
  unfold nfCWM
  dsimp only
  refine ⟨K, hidx, ?_⟩
  generalize near36K m (nfCWMs m x) = kf at fk vk ⊢
  generalize (ExecFloat.Binary.ofNatBits wCW1 : Binary64) = C1 at hC1f hC1v ⊢
  generalize (ExecFloat.Binary.ofNatBits wCW2 : Binary64) = C2 at hC2f hC2v ⊢
  generalize (ExecFloat.Binary.ofNatBits wCW3 : Binary64) = C3 at hC3f hC3v ⊢
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = val x - K * Real.pi / 128 := ⟨_, rfl⟩
  rw [← hr] at hrb hr0 ⊢
  -- `k·C1`, `r1` and `w`, exactly
  have hKq1 : |(K : ℝ) * qCW1| ≤ 100 := by
    have := pm hKb (show |(qCW1 : ℝ)| ≤ 3 / 100 by rw [hq1]; norm_num [abs_le])
    linarith only [this]
  obtain ⟨haf, hav⟩ := mulM_exact m fk hC1f
    (by rw [vk, hC1v]; exact hKq1.trans (le_trans (by norm_num) big))
    (by rw [vk, hC1v, hq1]; exact nfCWM_kc_grid hKb _ _ (by norm_num) (by norm_num))
  rw [vk, hC1v] at hav
  generalize ExecFloat.Binary.mul kf C1 m = a at haf hav ⊢
  obtain ⟨hr1f, hr1v⟩ := subM_exact m hx haf
    (by rw [hav]; exact hz1.trans (le_trans (by norm_num) big)) (by rw [hav]; exact hr1g)
  rw [hav] at hr1v
  generalize ExecFloat.Binary.sub x a m = r1 at hr1f hr1v ⊢
  have hKq2 : |(K : ℝ) * qCW2| ≤ 1 / 2 ^ 33 := by
    have := pm hKb (show |(qCW2 : ℝ)| ≤ 1 / 2 ^ 46 by rw [hq2]; norm_num [abs_le])
    linarith only [this]
  have hwg : OnGrid ((K : ℝ) * qCW2) := by
    rw [hq2]; exact nfCWM_kc_grid hKb _ _ (by norm_num) (by norm_num)
  obtain ⟨hwf, hwv⟩ := mulM_exact m fk hC2f
    (by rw [vk, hC2v]; exact hKq2.trans (le_trans (by norm_num) big))
    (by rw [vk, hC2v]; exact hwg)
  rw [vk, hC2v] at hwv
  generalize ExecFloat.Binary.mul kf C2 m = w at hwf hwv ⊢
  -- `rh = RM(z)`, `z = r1 - w` near `r`
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = val r1 - val w := ⟨_, rfl⟩
  have hzr : |z - r| ≤ 1 / 2 ^ 76 := by
    rw [show z - r = K * (Real.pi / 128 - (qCW1 + qCW2)) by rw [hz, hr1v, hwv, hr]; ring]
    have := pm (le_trans hKb (by norm_num : (2609 : ℝ) ≤ 2 ^ 12)) hP12
    linarith only [this]
  have hzb : |z| ≤ 12275 / 1000000 := by
    have := abs_le_of_sub hzr; linarith only [this, hr0]
  obtain ⟨hrhf, hrhv⟩ := subM_spec m hr1f hwf
    (by rw [← hz]; exact hzb.trans (le_trans (by norm_num) big))
  rw [← hz] at hrhv
  have hrhe := an_rnd m hrhv
  have hrhb : |val (ExecFloat.Binary.sub r1 w m)| ≤ 12276 / 1000000 := by
    have := abs_le_of_sub hrhe; linarith only [this, hzb]
  generalize ExecFloat.Binary.sub r1 w m = rh at hrhf hrhv hrhe hrhb ⊢
  -- `r1 - rh`, exactly
  have hdg : OnGrid (val r1 - val rh) := by
    by_cases hK0 : K = 0
    · have hw0 : val w = 0 := by rw [hwv, hK0]; simp
      rw [hrhv, hz, hw0, sub_zero, roundAtM_of_onGrid m (onGrid_val hr1f), sub_self]
      exact onGrid_zero
    · obtain ⟨j, hj⟩ := hj1 hK0
      rw [hrhv, hz]
      exact nfCWM_sub_grid m hK0 hKb (hr1v.trans hj) (onGrid_val hwf) hwv
        (by rw [← hz]; linarith only [hzb])
  have br1 : |val r1| ≤ 1 := by rw [hr1v]; linarith only [hz1]
  obtain ⟨hdf, hdv⟩ := subM_exact m hr1f hrhf (by
    refine le_trans ?_ big
    have := abs_sub (val r1) (val rh)
    linarith only [this, br1, hrhb]) hdg
  generalize ExecFloat.Binary.sub r1 rh m = d at hdf hdv ⊢
  -- `e = RM(z - rh)`
  have hdw : val d - val w = z - val rh := by rw [hdv, hz]; ring
  have bzr : |z - val rh| ≤ 1 := by
    have := abs_sub z (val rh); linarith only [this, hzb, hrhb]
  obtain ⟨hef, hev⟩ := subM_spec m hdf hwf
    (by rw [hdw]; exact bzr.trans (le_trans (by norm_num) big))
  rw [hdw] at hev
  have hee := an_rnd m hev
  have heb : |val (ExecFloat.Binary.sub d w m)| ≤ 3 := by
    have := abs_le_of_sub hee; linarith only [this, bzr]
  generalize ExecFloat.Binary.sub d w m = e at hef hev hee heb ⊢
  -- `f = RM(k·C3)`
  have hq3 : |(qCW3 : ℝ)| = 8290863736368855 / 2 ^ 141 := by
    unfold qCW3; push_cast; norm_num [abs_div]
  have hKq3 : |(K : ℝ) * qCW3| ≤ 5865 / 10000 / 2 ^ 76 := by
    rw [abs_mul, hq3]
    refine (mul_le_mul_of_nonneg_right hKb (by norm_num)).trans ?_
    norm_num
  obtain ⟨hff, hfv⟩ := mulM_spec m fk hC3f (by
    rw [vk, hC3v]; exact hKq3.trans (le_trans (by norm_num) big))
  rw [vk, hC3v] at hfv
  have hfe := an_rnd m hfv
  have hfb : |val (ExecFloat.Binary.mul kf C3 m)| ≤ 1 := by
    have := abs_le_of_sub hfe; linarith only [this, hKq3]
  generalize ExecFloat.Binary.mul kf C3 m = f at hff hfv hfe hfb ⊢
  -- `rl = RM(e - f)`
  obtain ⟨hlf, hlv⟩ := subM_spec m hef hff (by
    refine le_trans ?_ big
    have := abs_sub (val e) (val f)
    linarith only [this, heb, hfb])
  have hle := an_rnd m hlv
  generalize ExecFloat.Binary.sub e f m = rl at hlf hlv hle ⊢
  -- `z` in the grid of `2^-86`
  have hzn : K ≠ 0 → ∃ n : ℤ, z = n * (1 / 2 ^ 86) := by
    intro hK0
    obtain ⟨j, hj⟩ := hj1 hK0
    refine ⟨j * 2 ^ 27 - K * 899869673869, ?_⟩
    rw [hz, hr1v, hj, hwv, hq2, show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]
    push_cast; ring
  have hsmall : |r| < 1 / 2 ^ 59 → val rh = z ∧ val e = 0 ∧ val rl = -val f := by
    intro h
    have hzg : OnGrid z := by
      by_cases hK0 : K = 0
      · have hw0 : val w = 0 := by rw [hwv, hK0]; simp
        rw [hz, hw0, sub_zero]; exact onGrid_val hr1f
      obtain ⟨n, hn⟩ := hzn hK0
      have e86 : (2 : ℝ) ^ (-86 : ℤ) = 1 / 2 ^ 86 := by norm_num
      rw [hn, ← e86]
      refine onGrid_of_int n (-86) ?_ (by norm_num)
      have : |(n : ℝ)| < 2 ^ 53 := by
        have e' : (n : ℝ) = z * 2 ^ 86 := by rw [hn]; field_simp
        have := abs_le_of_sub hzr
        rw [e', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 86)]
        linarith only [this, h]
      exact_mod_cast this
    have h1 : val rh = z := by rw [hrhv, roundAtM_of_onGrid m hzg]
    have h2 : val e = 0 := by rw [hev, h1, sub_self, roundAtM_of_onGrid m onGrid_zero]
    refine ⟨h1, h2, ?_⟩
    rw [hlv, h2, zero_sub, roundAtM_of_onGrid m (onGrid_neg (onGrid_val hff))]
  have hP : |z - K * qCW3 - r| ≤ 1 / 2 ^ 135 := by
    rw [show z - K * qCW3 - r = K * (Real.pi / 128 - (qCW1 + qCW2 + qCW3)) by
      rw [hz, hr1v, hwv, hr]; ring]
    have := pm (le_trans hKb (by norm_num : (2609 : ℝ) ≤ 2 ^ 12)) hP123
    linarith only [this]
  obtain ⟨hA, hB⟩ := nfCWM_real hzr hKq3 hP hrhe hee hfe hle hsmall
  refine ⟨hrhf, hlf, hrb, by linarith only [hrhb], hA, ?_, hB⟩
  -- `rh` is zero or not tiny
  by_cases hK0 : K = 0
  · right
    have hw0 : val w = 0 := by rw [hwv, hK0]; simp
    rw [hrhv, hz, hw0, sub_zero, roundAtM_of_onGrid m (onGrid_val hr1f), hr1v, hK0]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    exact le_trans (by norm_num) hlo
  obtain ⟨n, hn⟩ := hzn hK0
  by_cases hn0 : n = 0
  · left
    rw [hrhv, hn, hn0, Int.cast_zero, zero_mul, roundAtM_of_onGrid m onGrid_zero]
  · right
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h2 : (1 : ℝ) / 2 ^ 86 ≤ |z| := by
      rw [hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 86)]
      exact le_mul_of_one_le_left (by norm_num) h1
    rw [abs_sub_comm] at hrhe
    have := abs_le_of_sub hrhe
    linarith only [this, h2]

end Mathri.Sin
