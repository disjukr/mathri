/-
The reduction of `sinpi`, `cospi` and `tanpi` in any rounding mode, for `2^-60 ≤ |x| ≤ 2^28 - 1`:
`x = K/128 + r`, `K` from `x·128 + 1.5·2^36` (`Mathri.F64.near36_spec`), `r0 = RM(r)`, the rest
`rlo` of `r` below it, and `π·r` as `rh + rl`; with FMA
(`f`) or without (`Mathri.F64.maM`, `Mathri.F64.peM`).
-/
module

public import Mathri.F64.ModeNear
public import Mathri.F64.ModeDD
public import Mathri.F64.ProdM
import Mathri.Pi.F64.CR.Tiny
import Mathri.Sin.F64.AnyMode.Kernel
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `128`. -/
def wAn128 : Nat := 0x4060000000000000

/-- `-1/128`. -/
def wAnN128th : Nat := 0xbf80000000000000

/-- `1/128`. -/
def wAn128th : Nat := 0x3f80000000000000

/-- `π` to the nearest binary64. -/
def wAnPIh : Nat := 0x400921fb54442d18

/-- `π - wAnPIh` to the nearest binary64. -/
def wAnPIl : Nat := 0x3ca1a62633145c07

/-- `s = x·128 + 1.5·2^36`. -/
noncomputable def piS (m : Mode) (f : Bool) (x : Binary64) : Binary64 :=
  maM m f x (ExecFloat.Binary.ofNatBits wAn128) (ExecFloat.Binary.ofNatBits wSh36)

/-- `RM(x - kf/128)`. -/
noncomputable def piR0 (m : Mode) (f : Bool) (kf x : Binary64) : Binary64 :=
  maM m f kf (ExecFloat.Binary.ofNatBits wAnN128th) x

/-- `x - kf/128` less `r0`. -/
noncomputable def piRlo (m : Mode) (f : Bool) (kf x r0 : Binary64) : Binary64 :=
  ExecFloat.Binary.sub x (maM m f kf (ExecFloat.Binary.ofNatBits wAn128th) r0) m

/-- The high part of `π·r`. -/
noncomputable def piRh (m : Mode) (r0 : Binary64) : Binary64 :=
  ExecFloat.Binary.mul r0 (ExecFloat.Binary.ofNatBits wAnPIh) m

/-- The low part of `π·r`, from `r0`, `rlo` and `rh`. -/
noncomputable def piRl (m : Mode) (f : Bool) (r0 rlo rh : Binary64) : Binary64 :=
  maM m f rlo (ExecFloat.Binary.ofNatBits wAnPIh)
    (maM m f r0 (ExecFloat.Binary.ofNatBits wAnPIl) (peM m f r0 (ExecFloat.Binary.ofNatBits wAnPIh) rh))

private theorem w_vals :
    (Fin64 (ExecFloat.Binary.ofNatBits wAn128 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAn128 : Binary64) = 128) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wAnN128th : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAnN128th : Binary64) = -(1 / 128)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wAn128th : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAn128th : Binary64) = 1 / 128) := by
  refine ⟨?_, ?_, ?_⟩
  · have := of_decodes (w := wAn128) (q := 128) (by decide +kernel)
    push_cast at this; exact this
  · have := of_decodes (w := wAnN128th) (q := -(1 / 128)) (by decide +kernel)
    push_cast at this; exact this
  · have := of_decodes (w := wAn128th) (q := 1 / 128) (by decide +kernel)
    push_cast at this; exact this

private theorem pi_vals :
    (Fin64 (ExecFloat.Binary.ofNatBits wAnPIh : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAnPIh : Binary64) = 884279719003555 / 2 ^ 48) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wAnPIl : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAnPIl : Binary64) = 4967757600021511 / 2 ^ 105) := by
  refine ⟨?_, ?_⟩
  · have := of_decodes (w := wAnPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
    push_cast at this; exact this
  · have := of_decodes (w := wAnPIl) (q := 4967757600021511 / 2 ^ 105) (by decide +kernel)
    push_cast at this; exact this

theorem pi_split :
    |Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105)| ≤ 1 / 2 ^ 100 := by
  have h1 := piC_bounds
  obtain ⟨hlo, hhi⟩ := h1
  have a : (piC : ℝ) / 2 ^ 126 ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]; exact hlo
  have b : Real.pi ≤ ((piC : ℝ) + 1) / 2 ^ 126 := by
    rw [le_div_iff₀ (by positivity)]; exact hhi.le
  have c : -(1 / 2 ^ 100 : ℝ) ≤ (piC : ℝ) / 2 ^ 126 -
      (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105) := by
    unfold piC; norm_num
  have d : ((piC : ℝ) + 1) / 2 ^ 126 -
      (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105) ≤ 1 / 2 ^ 100 := by
    unfold piC; norm_num
  rw [abs_le]; constructor <;> linarith only [a, b, c, d]

/-- `x·y + z` rounded once, where `x·y` is a binary64, with FMA or without. -/
private theorem pi_maM (m : Mode) (f : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (hg : OnGrid (val a * val b)) (h1 : |val a * val b| ≤ 2 ^ 64)
    (h2 : |val a * val b + val c| ≤ 2 ^ 64) :
    Fin64 (maM m f a b c) ∧ val (maM m f a b c) = Model.roundAt fmt (val a * val b + val c) m := by
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  cases f with
  | true => exact fmaM_val m fa fb fc (h2.trans big)
  | false =>
    obtain ⟨g, v⟩ := mulM_spec m fa fb (h1.trans big)
    rw [roundAtM_of_onGrid m hg] at v
    obtain ⟨g2, v2⟩ := addM_spec m g fc (by rw [v]; exact h2.trans big)
    rw [v] at v2
    exact ⟨g2, v2⟩

/-- `K/128 + RM(x - K/128)` is a binary64. -/
private theorem pi_t_grid (m : Mode) {X : ℝ} {K : ℤ} (hX : OnGrid X)
    (hhi : |X| ≤ 2 ^ 28) (hr : |X - K / 128| ≤ 1 / 256 + 1 / 2 ^ 22) :
    OnGrid ((K : ℝ) / 128 + Model.roundAt fmt (X - K / 128) m) := by
  by_cases hK : K = 0
  · subst hK
    rw [Int.cast_zero, zero_div, zero_add, sub_zero, roundAtM_of_onGrid m hX]; exact hX
  have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK
  have hX9 : 1 / 2 ^ 9 ≤ |X| := by
    have h1 := abs_sub_abs_le_abs_sub ((K : ℝ) / 128) X
    rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at h1
    linarith only [h1, hr, hK1]
  have hX0 : X ≠ 0 := by
    intro h; rw [h, abs_zero] at hX9; norm_num at hX9
  obtain ⟨E, hE1, hE2⟩ := exists_binade hX0
  have e1 : -10 < E := by
    have h : (2 : ℝ) ^ (-9 : ℤ) < 2 ^ (E + 1) := by
      refine lt_of_le_of_lt ?_ hE2
      rw [show (2 : ℝ) ^ (-9 : ℤ) = 1 / 2 ^ 9 by norm_num]; exact hX9
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
    omega
  have e2 : E < 29 := by
    have h : (2 : ℝ) ^ E < 2 ^ (29 : ℤ) := by
      refine (hE1.trans hhi).trans_lt ?_
      norm_num
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  have h := sub_round_onGridM m (a := -((K : ℝ) / 128)) (b := -X) (-7) E
    ⟨-K, by rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]; push_cast; ring⟩
    (onGrid_neg hX) (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega) (by
      rw [show -((K : ℝ) / 128) - -X = X - K / 128 by ring,
        show (2 : ℝ) ^ ((-7 : ℤ) + 53) = 2 ^ 46 by norm_num]
      refine hr.trans_lt ?_
      norm_num) (by omega)
  rw [show -((K : ℝ) / 128) - -X = X - K / 128 by ring] at h
  have := onGrid_neg h
  rwa [neg_sub, sub_neg_eq_add, add_comm] at this

/-- A grid point of magnitude `≥ 2^-60` is a multiple of `2^-112`, so `X - K/128` is too. -/
private theorem pi_r_low {X : ℝ} {K : ℤ} (hX : OnGrid X) (hlo : X = 0 ∨ 1 / 2 ^ 60 ≤ |X|) :
    X - K / 128 = 0 ∨ 1 / 2 ^ 112 ≤ |X - K / 128| := by
  rcases hlo with h | hlo
  · rcases eq_or_ne K 0 with hK | hK
    · left; rw [h, hK]; simp
    right
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK
    rw [h, zero_sub, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    linarith only [hK1]
  obtain ⟨n, hn⟩ := exists_int_of_le hX (-60)
    (by rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hlo)
  have e : X - K / 128 = ((n - K * 2 ^ 105 : ℤ) : ℝ) * (1 / 2 ^ 112) := by
    rw [hn, show (2 : ℝ) ^ ((-60 : ℤ) - 52) = 1 / 2 ^ 112 by norm_num]; push_cast; ring
  rw [e]
  by_cases h0 : n - K * 2 ^ 105 = 0
  · left; rw [h0, Int.cast_zero, zero_mul]
  right
  have h1 : (1 : ℝ) ≤ |((n - K * 2 ^ 105 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 112)]
  exact le_mul_of_one_le_left (by positivity) h1

/-- **The two parts of the reduced argument**, in any mode: `r0 = RM(r)` and `rlo` the rest, for an
integer `K` near `x·128`. -/
private theorem pi_r_spec (m : Mode) (f : Bool) {x kf : Binary64} {K : ℤ} (hx : Fin64 x)
    (hhi : |val x| ≤ 2 ^ 28) (fk : Fin64 kf) (vk : val kf = K)
    (hr : |val x - K / 128| ≤ 1 / 256 + 1 / 2 ^ 22) :
    Fin64 (piR0 m f kf x) ∧ val (piR0 m f kf x) = Model.roundAt fmt (val x - K / 128) m ∧
      Fin64 (piRlo m f kf x (piR0 m f kf x)) ∧
      |val (piRlo m f kf x (piR0 m f kf x))| ≤
        1 / 2 ^ 50 * |val x - K / 128| + 1 / 2 ^ 198 ∧
      |val (piR0 m f kf x) + val (piRlo m f kf x (piR0 m f kf x)) - (val x - K / 128)| ≤
        1 / 2 ^ 100 * |val x - K / 128| + 1 / 2 ^ 198 := by
  obtain ⟨-, ⟨f1, v1⟩, ⟨f2, v2⟩⟩ := w_vals
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hr1 : |val x - K / 128| ≤ 1 := hr.trans (by norm_num)
  have e1 : val kf * val (ExecFloat.Binary.ofNatBits wAnN128th : Binary64) + val x =
      val x - K / 128 := by rw [vk, v1]; ring
  have hKb : |(K : ℝ)| ≤ 2 ^ 36 := by
    have h := abs_sub_abs_le_abs_sub ((K : ℝ) / 128) (val x)
    rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at h
    linarith only [h, hr1, hhi]
  have gk : ∀ s : ℤ, |s| ≤ 1 → OnGrid (val kf * ((s : ℝ) / 128)) := by
    intro s hs
    have hKi : |K| ≤ 2 ^ 36 := by exact_mod_cast hKb
    have := onGrid_of_int (K * s) (-7) (by
      rw [abs_mul]
      exact (mul_le_mul hKi hs (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 2 ^ 36)).trans_lt (by norm_num : (2 : ℤ) ^ 36 * 1 < 2 ^ 53)) (by norm_num)
    rwa [show ((K * s : ℤ) : ℝ) * 2 ^ (-7 : ℤ) = val kf * ((s : ℝ) / 128) by
      rw [vk, show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]; push_cast; ring] at this
  have gk1 : OnGrid (val kf * val (ExecFloat.Binary.ofNatBits wAnN128th : Binary64)) := by
    have := gk (-1) (by norm_num)
    rwa [v1, show -(1 / 128 : ℝ) = ((-1 : ℤ) : ℝ) / 128 by push_cast; ring]
  have gk2 : OnGrid (val kf * val (ExecFloat.Binary.ofNatBits wAn128th : Binary64)) := by
    have := gk 1 (by norm_num)
    rwa [v2, show (1 / 128 : ℝ) = ((1 : ℤ) : ℝ) / 128 by push_cast; ring]
  have kb : |val kf * (1 / 128)| ≤ 2 ^ 30 := by
    rw [vk, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)]; linarith only [hKb]
  obtain ⟨fr0, vr0⟩ := pi_maM m f fk f1 hx gk1 (by
    rw [v1, mul_neg, abs_neg]; exact kb.trans (by norm_num)) (by rw [e1]; linarith only [hr1])
  rw [e1] at vr0
  have er := Mathri.Sin.weakenM (roundAtM_err m (val x - K / 128))
  rw [← vr0] at er
  unfold piRlo piR0
  set r0 := maM m f kf (ExecFloat.Binary.ofNatBits wAnN128th) x with hr0d
  set r := val x - (K : ℝ) / 128 with hrd
  have ar := abs_nonneg r
  have e2 : val kf * val (ExecFloat.Binary.ofNatBits wAn128th : Binary64) + val r0 =
      (K : ℝ) / 128 + val r0 := by rw [vk, v2]; ring
  have gt : OnGrid ((K : ℝ) / 128 + val r0) := by
    rw [vr0]; exact pi_t_grid m (onGrid_val hx) hhi hr
  have r0b := abs_le_of_sub er
  have tb : |(K : ℝ) / 128 + val r0| ≤ 2 ^ 29 := by
    have e : (K : ℝ) / 128 + val r0 = val x + (val r0 - r) := by rw [hrd]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [hhi, er, hr1]
  obtain ⟨ft, vt⟩ := pi_maM m f fk f2 fr0 gk2 (by rw [v2]; exact kb.trans (by norm_num))
    (by rw [e2]; linarith only [tb])
  rw [e2, roundAtM_of_onGrid m gt] at vt
  set t := maM m f kf (ExecFloat.Binary.ofNatBits wAn128th) r0 with htd
  have e3 : val x - val t = r - val r0 := by rw [vt, hrd]; ring
  have d1 : |r - val r0| ≤ 1 / 4503599627370496 * |r| + 1 / 2 ^ 200 := by
    rw [abs_sub_comm]; exact er
  obtain ⟨fl, vl⟩ := subM_spec m hx ft (by rw [e3]; linarith only [d1, hr1, big])
  rw [e3] at vl
  have el := Mathri.Sin.weakenM (roundAtM_err m (r - val r0))
  rw [← vl] at el
  refine ⟨fr0, vr0, fl, ?_, ?_⟩
  · have := abs_le_of_sub el
    linarith only [this, d1, ar]
  · set l := val (ExecFloat.Binary.sub x t m) with hld
    rw [show val r0 + l - r = l - (r - val r0) by ring]
    linarith only [el, d1, ar]

/-- The sum of the errors of `rh + rl` against `π·r`, in reals: `H + G ≈ π`. -/
private theorem pi_sum_real {r a l h e g f : ℝ}
    (hsum : |a + l - r| ≤ 1 / 2 ^ 100 * |r| + 1 / 2 ^ 198)
    (hl : |l| ≤ 1 / 2 ^ 50 * |r| + 1 / 2 ^ 198)
    (lG : |l * (4967757600021511 / 2 ^ 105)| ≤ |l| * (1 / 2 ^ 52))
    (e2 : |e - (a * (884279719003555 / 2 ^ 48) - h)| ≤ 1 / 2 ^ 100 * |r| + 1 / 2 ^ 198)
    (e3 : |g - (a * (4967757600021511 / 2 ^ 105) + e)| ≤ 1 / 2 ^ 99 * |r| + 1 / 2 ^ 198)
    (e4 : |f - (l * (884279719003555 / 2 ^ 48) + g)| ≤ 1 / 2 ^ 97 * |r| + 1 / 2 ^ 198) :
    |h + f - Real.pi * r| ≤ 1 / 2 ^ 95 * |r| + 1 / 2 ^ 190 := by
  have ar := abs_nonneg r
  have t1 : |(a + l) * (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105) -
      Real.pi * r| ≤ 1 / 2 ^ 97 * |r| + 1 / 2 ^ 196 := by
    have ps := pi_split
    set c : ℝ := 884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105 with hc
    have c4 : |c| ≤ 4 := by rw [hc, abs_of_pos (by positivity)]; norm_num
    have p1 : |(a + l - r) * c| ≤ (1 / 2 ^ 100 * |r| + 1 / 2 ^ 198) * 4 := by
      rw [abs_mul]; exact mul_le_mul hsum c4 (abs_nonneg _) (by positivity)
    have p2 : |r * (c - Real.pi)| ≤ |r| * (1 / 2 ^ 100) := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left ps ar
    rw [show (a + l) * c - Real.pi * r = (a + l - r) * c + r * (c - Real.pi) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [p1, p2, ar]
  have t2 : |l * (4967757600021511 / 2 ^ 105)| ≤ 1 / 2 ^ 100 * |r| + 1 / 2 ^ 199 := by
    linarith only [lG, hl, ar]
  have id : h + f - Real.pi * r =
      (f - (l * (884279719003555 / 2 ^ 48) + g)) +
      (g - (a * (4967757600021511 / 2 ^ 105) + e)) +
      (e - (a * (884279719003555 / 2 ^ 48) - h)) +
      ((a + l) * (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105) - Real.pi * r) -
      l * (4967757600021511 / 2 ^ 105) := by ring
  rw [id]
  refine (abs_sub _ _).trans ?_
  have s1 := abs_add_le (f - (l * (884279719003555 / 2 ^ 48) + g))
    (g - (a * (4967757600021511 / 2 ^ 105) + e))
  have s2 := abs_add_le (f - (l * (884279719003555 / 2 ^ 48) + g) +
    (g - (a * (4967757600021511 / 2 ^ 105) + e))) (e - (a * (884279719003555 / 2 ^ 48) - h))
  have s3 := abs_add_le (f - (l * (884279719003555 / 2 ^ 48) + g) +
    (g - (a * (4967757600021511 / 2 ^ 105) + e)) + (e - (a * (884279719003555 / 2 ^ 48) - h)))
    ((a + l) * (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105) - Real.pi * r)
  linarith only [s1, s2, s3, e4, e3, e2, t1, t2, ar]

/-- **`rh + rl` against `π·r`**, from `r0 + rlo ≈ r`. -/
private theorem pi_h_spec (m : Mode) (f : Bool) {r0 rlo : Binary64} {r : ℝ} (f0 : Fin64 r0) (fl : Fin64 rlo)
    (h00 : val r0 = 0 ∨ 1 / 2 ^ 200 ≤ |val r0|) (hr : |r| ≤ 1 / 256 + 1 / 2 ^ 22) (hr0 : |val r0| ≤ (1 + 1 / 2 ^ 50) * |r| + 1 / 2 ^ 200)
    (hl : |val rlo| ≤ 1 / 2 ^ 50 * |r| + 1 / 2 ^ 198)
    (hsum : |val r0 + val rlo - r| ≤ 1 / 2 ^ 100 * |r| + 1 / 2 ^ 198) :
    Fin64 (piRh m r0) ∧ Fin64 (piRl m f r0 rlo (piRh m r0)) ∧
      val (piRh m r0) = Model.roundAt fmt (val r0 * (884279719003555 / 2 ^ 48)) m ∧
      |val (piRl m f r0 rlo (piRh m r0))| ≤ 1 / 2 ^ 46 * |r| + 1 / 2 ^ 190 ∧
      |val (piRh m r0) + val (piRl m f r0 rlo (piRh m r0)) - Real.pi * r| ≤
        1 / 2 ^ 95 * |r| + 1 / 2 ^ 190 := by
  obtain ⟨⟨fh, vh⟩, ⟨fg, vg⟩⟩ := pi_vals
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have ar := abs_nonneg r
  have a0 := abs_nonneg (val r0)
  have hr1 : |r| ≤ 1 := hr.trans (by norm_num)
  have H : |(884279719003555 / 2 ^ 48 : ℝ)| ≤ 4 := by rw [abs_of_pos (by positivity)]; norm_num
  have G : |(4967757600021511 / 2 ^ 105 : ℝ)| ≤ 1 / 2 ^ 52 := by
    rw [abs_of_pos (by positivity)]; norm_num
  have r02 : |val r0| ≤ 2 * |r| + 1 / 2 ^ 200 := by linarith only [hr0, ar]
  have pH : |val r0 * (884279719003555 / 2 ^ 48)| ≤ |val r0| * 4 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left H a0
  have pG : |val r0 * (4967757600021511 / 2 ^ 105)| ≤ |val r0| * (1 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left G a0
  have al := abs_nonneg (val rlo)
  have lH : |val rlo * (884279719003555 / 2 ^ 48)| ≤ |val rlo| * 4 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left H al
  have lG : |val rlo * (4967757600021511 / 2 ^ 105)| ≤ |val rlo| * (1 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left G al
  obtain ⟨f1, v1⟩ := mulM_spec m f0 fh (by rw [vh]; linarith only [pH, r02, hr1, big])
  rw [vh] at v1
  have e1 := Mathri.Sin.weakenM (roundAtM_err m (val r0 * (884279719003555 / 2 ^ 48)))
  rw [← v1] at e1
  unfold piRl piRh
  set rh := ExecFloat.Binary.mul r0 (ExecFloat.Binary.ofNatBits wAnPIh) m with hrh
  have d2 : |val r0 * (884279719003555 / 2 ^ 48) - val rh| ≤
      1 / 2 ^ 49 * |r| + 1 / 2 ^ 198 := by
    rw [abs_sub_comm]; refine e1.trans ?_; linarith only [pH, r02, ar]
  have r03 : |val r0| ≤ 3 := by linarith only [r02, hr1]
  have p500 : (4 : ℝ) ≤ 2 ^ (500 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have low : ∀ {y : ℝ}, 1 / 2 ^ 200 ≤ |y| → (2 : ℝ) ^ (-484 : ℤ) ≤ |y| := fun h =>
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-484 : ℤ) ≤ -200)).trans
      (le_trans (by norm_num) h)
  obtain ⟨-, f2, v2⟩ := peM_spec m f f0 fh (h00.imp_right low) (r03.trans (le_trans (by norm_num) p500))
    (.inr (low (by rw [vh, abs_of_pos (by positivity)]; norm_num)))
    (by rw [vh]; exact H.trans p500)
  change Fin64 (peM m f r0 (ExecFloat.Binary.ofNatBits wAnPIh) rh) at f2
  change val (peM m f r0 (ExecFloat.Binary.ofNatBits wAnPIh) rh) =
    val r0 * val (ExecFloat.Binary.ofNatBits wAnPIh : Binary64) - val rh at v2
  rw [vh] at v2
  set e := peM m f r0 (ExecFloat.Binary.ofNatBits wAnPIh) rh with hed
  have e2' : |val e - (val r0 * (884279719003555 / 2 ^ 48) - val rh)| ≤
      1 / 2 ^ 100 * |r| + 1 / 2 ^ 198 := by
    rw [v2, sub_self, abs_zero]; positivity
  have eb := abs_le_of_sub e2'
  have d3 : |val r0 * (4967757600021511 / 2 ^ 105) + val e| ≤
      1 / 2 ^ 48 * |r| + 1 / 2 ^ 196 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [pG, r02, eb, d2, ar]
  have G4 : |val (ExecFloat.Binary.ofNatBits wAnPIl : Binary64)| ≤ 4 := by
    rw [vg]; exact G.trans (by norm_num)
  have e4b : |val e| ≤ 4 := by
    have := eb; linarith only [this, d2, hr1, ar]
  obtain ⟨f3, e3, -⟩ := maM_err m f f0 fg f2 r03 G4 e4b (by norm_num)
  rw [vg] at e3
  set g := maM m f r0 (ExecFloat.Binary.ofNatBits wAnPIl) e with hgd
  have pG1 : |val r0 * (4967757600021511 / 2 ^ 105)| ≤ 1 / 2 ^ 51 * |r| + 1 / 2 ^ 250 := by
    have := mul_le_mul_of_nonneg_right r02 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [pG, this]
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 250 := by norm_num
  have e3' : |val g - (val r0 * (4967757600021511 / 2 ^ 105) + val e)| ≤
      1 / 2 ^ 99 * |r| + 1 / 2 ^ 198 := by
    generalize (1 : ℝ) / 2 ^ 1000 = n at e3 t1000
    linarith only [e3, t1000, d3, pG1, ar]
  have gb := abs_le_of_sub e3'
  have d4 : |val rlo * (884279719003555 / 2 ^ 48) + val g| ≤ 1 / 2 ^ 46 * |r| * (3 / 4) +
      1 / 2 ^ 193 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [lH, hl, gb, d3, ar]
  have rlo1 : |val rlo| ≤ 1 := by linarith only [hl, hr1]
  have g4 : |val g| ≤ 4 := by linarith only [gb, d3, hr1, ar]
  have H4 : |val (ExecFloat.Binary.ofNatBits wAnPIh : Binary64)| ≤ 4 := by rw [vh]; exact H
  obtain ⟨f4, e4, -⟩ := maM_err m f fl fh f3 rlo1 H4 g4 (by norm_num)
  rw [vh] at e4
  set rl := maM m f rlo (ExecFloat.Binary.ofNatBits wAnPIh) g with hrld
  have e4' : |val rl - (val rlo * (884279719003555 / 2 ^ 48) + val g)| ≤
      1 / 2 ^ 97 * |r| + 1 / 2 ^ 198 := by
    have lH1 : |val rlo * (884279719003555 / 2 ^ 48)| ≤ 1 / 2 ^ 48 * |r| + 1 / 2 ^ 196 := by
      linarith only [lH, hl]
    generalize (1 : ℝ) / 2 ^ 1000 = n at e4 t1000
    linarith only [e4, t1000, d4, lH1, ar]
  refine ⟨f1, f4, v1, ?_, ?_⟩
  · have := abs_le_of_sub e4'
    linarith only [this, d4, ar]
  · exact pi_sum_real hsum hl lG e2' e3' e4'

/-- **The reduction in any mode**: `x = K/128 + r` with the low bits of `K` in `near36B`, `r0 = 0`
just when `r = 0`, and `rh + rl ≈ π·r`. -/
theorem piRed_spec (m : Mode) (f : Bool) {x : Binary64} (hx : Fin64 x)
    (hlo : val x = 0 ∨ 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| ≤ 2 ^ 28 - 1) :
    ∃ (K : ℤ) (r : ℝ), ((near36B (piS m f x) >>> 16).toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32 ∧
      r = val x - K / 128 ∧ |r| ≤ 1 / 256 + 1 / 2 ^ 22 ∧
      (let kf := near36K m (piS m f x)
       let r0 := piR0 m f kf x
       let rh := piRh m r0
       let rl := piRl m f r0 (piRlo m f kf x r0) rh
       Fin64 r0 ∧ (val r0 = 0 ↔ r = 0) ∧ Fin64 rh ∧ Fin64 rl ∧
        (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) ∧
        |val rl| ≤ 1 / 2 ^ 46 * |r| + 1 / 2 ^ 190 ∧
        |val rh + val rl - Real.pi * r| ≤ 1 / 2 ^ 95 * |r| + 1 / 2 ^ 190) := by
  obtain ⟨⟨f1, v1⟩, -⟩ := w_vals
  obtain ⟨fsh, vsh⟩ := wSh36_val
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hp : |val x * 128| ≤ 2 ^ 35 - 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]; linarith only [hhi]
  have es : val x * val (ExecFloat.Binary.ofNatBits wAn128 : Binary64) +
      val (ExecFloat.Binary.ofNatBits wSh36 : Binary64) = val x * 128 + 103079215104 := by
    rw [v1, vsh]
  have g128 : OnGrid (val x * val (ExecFloat.Binary.ofNatBits wAn128 : Binary64)) := by
    obtain ⟨M, e, hM, hMb, he⟩ := onGrid_val hx
    exact ⟨M, e + 7, by
      rw [v1, hM, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num]; ring,
      hMb, by omega⟩
  have big' : (2 : ℝ) ^ 37 ≤ 2 ^ 64 := by norm_num
  obtain ⟨fs, vs⟩ := pi_maM m f hx f1 fsh g128 (by rw [v1]; linarith only [hp, big']) (by
    rw [es]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 103079215104)]; linarith only [hp, big'])
  rw [es] at vs
  obtain ⟨K, hK, fk, vk, hKp, -⟩ := near36_spec m fs hp vs
  change Fin64 (near36K m (piS m f x)) at fk
  change val (near36K m (piS m f x)) = K at vk
  have hr : |val x - K / 128| ≤ 1 / 256 + 1 / 2 ^ 22 := by
    have h := abs_le.1 hKp
    rw [abs_le]; constructor <;> linarith only [h.1, h.2]
  have hhi' : |val x| ≤ 2 ^ 28 := hhi.trans (by norm_num)
  obtain ⟨f0, v0, fl, lb, ls⟩ := pi_r_spec m f hx hhi' fk vk hr
  refine ⟨K, val x - K / 128, hK, rfl, hr, ?_⟩
  intro kf r0 rh rl
  change Fin64 r0 at f0
  change val r0 = _ at v0
  change Fin64 (piRlo m f kf x r0) at fl
  change |val (piRlo m f kf x r0)| ≤ _ at lb
  change |val r0 + val (piRlo m f kf x r0) - _| ≤ _ at ls
  set r := val x - (K : ℝ) / 128 with hrd
  have ar := abs_nonneg r
  have er := Mathri.Sin.weakenM (roundAtM_err m r)
  rw [← v0] at er
  have r0b : |val r0| ≤ (1 + 1 / 2 ^ 50) * |r| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub er
    linarith only [this, ar]
  have rlow : r = 0 ∨ 1 / 2 ^ 112 ≤ |r| := pi_r_low (onGrid_val hx) hlo
  have r0low : r ≠ 0 → 1 / 2 ^ 113 ≤ |val r0| := by
    intro h
    have h1 := rlow.resolve_left h
    have := abs_sub_abs_le_abs_sub r (val r0)
    rw [abs_sub_comm r (val r0)] at this
    linarith only [this, er, h1]
  have r00 : r = 0 → val r0 = 0 := by
    intro h; rw [v0, h, roundAtM_of_onGrid m onGrid_zero]
  have h00 : val r0 = 0 ∨ 1 / 2 ^ 200 ≤ |val r0| := by
    by_cases h : r = 0
    · exact .inl (r00 h)
    · exact .inr (le_trans (by norm_num) (r0low h))
  obtain ⟨fh, fr, vh, rb, hs⟩ := pi_h_spec m f f0 fl h00 hr r0b lb ls
  refine ⟨f0, ⟨fun h => ?_, r00⟩, fh, fr, ?_, rb, hs⟩
  · by_contra h0
    have := r0low h0
    rw [h, abs_zero] at this; norm_num at this
  · by_cases h : r = 0
    · left
      change val (piRh m r0) = 0
      rw [vh, r00 h, zero_mul, roundAtM_of_onGrid m onGrid_zero]
    right
    have h1 := r0low h
    have p : 1 / 2 ^ 113 * 3 ≤ |val r0 * (884279719003555 / 2 ^ 48)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 884279719003555 / 2 ^ 48)]
      exact mul_le_mul h1 (by norm_num) (by norm_num) (abs_nonneg _)
    have e := Mathri.Sin.weakenM (roundAtM_err m (val r0 * (884279719003555 / 2 ^ 48)))
    rw [← vh] at e
    have := abs_sub_abs_le_abs_sub (val r0 * (884279719003555 / 2 ^ 48)) (val (piRh m r0))
    rw [abs_sub_comm (val r0 * (884279719003555 / 2 ^ 48)) (val (piRh m r0))] at this
    change 1 / 2 ^ 200 ≤ |val (piRh m r0)|
    linarith only [this, e, p]

end Mathri.Pi
