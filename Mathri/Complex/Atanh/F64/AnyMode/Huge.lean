/-
The parts of the directed modes' `catanh` from `2^500` up: `X / |z|²`, scaled by `max X Y`, and `π/2`.
-/
module

public import Mathri.Complex.Atanh.F64.AnyMode.Kernel
import Mathri.Complex.Asin.F64.Core
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Ziv
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Complex.Atanh.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val ulp OnGrid)
open Mathri.Real (atan2R)
open Hypot (norm)
open Mathri.Complex.Asin.F64.AnyMode (ud_val ud_pos one half pool0)

/-- `2^-52`, the unit of the bounds. -/
local notation "υ" => Mathri.Complex.Asin.F64.AnyMode.ud

variable {m : Mode} {X Y : Binary64}

theorem halfPi_spec : Fin64 halfPi ∧ |val halfPi - Real.pi / 2| ≤ 1 / 2 * υ := by
  have h := F64.of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312)
    (by decide +kernel)
  refine ⟨h.1, ?_⟩
  have e : val halfPi = 884279719003555 / 562949953421312 := h.2.trans (by norm_num)
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  rw [e, ud_val, abs_le]
  constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]

/-- A subnormal spacing is far below a unit. -/
theorem eta_le : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 1000000 * υ := by
  rw [ud_pow, one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact le_trans (mul_le_mul_of_nonneg_right (show (1000000 : ℝ) ≤ 2 ^ 20 by norm_num)
    (by positivity)) (by rw [← pow_add]; exact pl (by norm_num))

/-- The imaginary part from `2^500` up: `π/2`. -/
theorem hugeIm_spec (py : 0 < val Y) (hn : 2 ^ 500 ≤ norm (val X) (val Y)) :
    F64.Close64 halfPi (ang ((1 - val X) * (1 + val X) - val Y ^ 2) (2 * val Y) / 2) 4 := by
  have u0 := ud_pos
  have a := ang_huge py hn
  have p := halfPi_spec
  have θ0 := ang_pos ((1 - val X) * (1 + val X) - val Y ^ 2) (2 * val Y)
  generalize ang ((1 - val X) * (1 + val X) - val Y ^ 2) (2 * val Y) / 2 = v at *
  have s : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 * υ := by
    rw [ud_pow, one_div_mul_one_div, mul_comm, ← pow_succ]
    exact ipl (by norm_num)
  have s2 : υ ≤ 1 / 100 := by rw [ud_val]; norm_num
  have v1 : 1 ≤ v := by
    have c := (abs_le.1 a).2
    have d := Real.pi_gt_three
    linarith only [c, d, s, s2]
  refine done2 p.1 ?_ (le_trans (by norm_num) v1)
  have t := abs_sub_le (val halfPi) (Real.pi / 2) v
  have w := mul_le_mul_of_nonneg_left v1 u0.le
  have eta0 : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  linarith only [t, p.2, a, s, w, eta0, u0]

/-- The square of a quotient in `[0, 1]`. -/
theorem hgSq_spec {C : Binary64} {c : ℝ} (fC : Fin64 C) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (eC : |val C - c| ≤ υ * c + 1 / 2 ^ 1074) :
    Fin64 (ExecFloat.Binary.mul C C m) ∧ |val (ExecFloat.Binary.mul C C m) - c ^ 2| ≤
      3002 / 1000 * (υ * c ^ 2) + 5 * (1 / 2 ^ 1074) := by
  have u0 := ud_pos
  have us : υ ≤ 1 / 1000000 := by rw [ud_val]; norm_num
  have uu : ∀ t : ℝ, 0 ≤ t → υ * t ≤ 1 / 1000000 * t := fun t t0 =>
    mul_le_mul_of_nonneg_right us t0
  have eta0 : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  have etau : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 1000000 * υ := eta_le
  have uc : υ * c ≤ 1 / 1000000 * c := uu c c0
  have eta1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 1000000 := etau.trans (by rw [ud_val]; norm_num)
  have Cb : |val C| ≤ 2 := by
    have t := abs_sub_abs_le_abs_sub (val C) c
    rw [abs_of_nonneg c0] at t
    linarith only [t, eC, uc, c1, eta1]
  have C2 : |val C * val C| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul Cb Cb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f, e⟩ := F64.mulM_err m fC fC (top (C2.trans
    (le_trans (show (4 : ℝ) ≤ 2 ^ 2 by norm_num) (pl (by norm_num)))))
  rw [two_u, eta2] at e
  refine ⟨f, ?_⟩
  generalize val (ExecFloat.Binary.mul C C m) = M at *
  generalize val C = C' at *
  generalize (1 : ℝ) / 2 ^ 1074 = η at *
  have d : |C' * C' - c ^ 2| ≤ 2001 / 1000 * (υ * c ^ 2) + 3 * η := by
    have e1 : C' * C' - c ^ 2 = (C' - c) * ((C' - c) + 2 * c) := by ring
    have t : |(C' - c) + 2 * c| ≤ c * (2 + υ) + η := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ 2 * c by linarith only [c0])]
      have : c * (2 + υ) = υ * c + 2 * c := by ring
      linarith only [eC, this]
    rw [e1, abs_mul]
    have z : 0 ≤ υ * c + η := by
      have := mul_nonneg u0.le c0
      linarith only [this, eta0]
    refine (mul_le_mul eC t (abs_nonneg _) z).trans ?_
    have e2 : (υ * c + η) * (c * (2 + υ) + η) =
        (2 + υ) * (υ * c ^ 2) + η * (c * (2 + υ) + υ * c + η) := by ring
    rw [e2]
    have p : (2 + υ) * (υ * c ^ 2) ≤ 2001 / 1000 * (υ * c ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [us]) (mul_nonneg u0.le (sq_nonneg _))
    have q : c * (2 + υ) + υ * c + η ≤ 3 := by
      have : c * (2 + υ) = 2 * c + υ * c := by ring
      linarith only [this, uc, c1, eta1]
    have r := mul_le_mul_of_nonneg_left q eta0
    linarith only [p, r]
  have c2 : 0 ≤ υ * c ^ 2 := mul_nonneg u0.le (sq_nonneg _)
  have Mb : |C' * C'| ≤ c ^ 2 * (1 + 3 * υ) + 3 * η := by
    have t := abs_sub_abs_le_abs_sub (C' * C') (c ^ 2)
    rw [abs_of_nonneg (sq_nonneg c)] at t
    have e2 : c ^ 2 * (1 + 3 * υ) = c ^ 2 + 3 * (υ * c ^ 2) := by ring
    linarith only [t, d, e2, c2]
  have g := mul_le_mul_of_nonneg_left Mb u0.le
  have g' : υ * (c ^ 2 * (1 + 3 * υ) + 3 * η) =
      υ * c ^ 2 + 3 * (υ * (υ * c ^ 2)) + 3 * (υ * η) := by ring
  have g1 := uu _ c2
  have g2 := uu η eta0
  have t := abs_sub_le M (C' * C') (c ^ 2)
  linarith only [t, e, d, g, g', g1, g2, c2, eta0]

/-- The parts from `2^500` up. -/
theorem huge_spec (hX : Fin64 X) (px : 0 ≤ val X) (hY : Fin64 Y) (ly : 1 / 2 ^ 990 ≤ val Y)
    (big : 2 ^ 500 ≤ max (val X) (val Y)) :
    Fin64 (hgRe m X Y) ∧ F64.Close64 (hgRe m X Y) (reA (val X) (val Y)) 4 ∧
      F64.Close64 halfPi (ang ((1 - val X) * (1 + val X) - val Y ^ 2) (2 * val Y) / 2) 4 := by
  have u0 := ud_pos
  have py : 0 < val Y := lt_of_lt_of_le (by positivity) ly
  have ax : |val X| = val X := abs_of_nonneg px
  have ay : |val Y| = val Y := abs_of_pos py
  have nx := Mathri.Complex.abs_le_norm (val X) (val Y)
  have ny := Mathri.Complex.abs_le_norm' (val X) (val Y)
  rw [ax] at nx
  rw [ay] at ny
  have hn : 2 ^ 500 ≤ norm (val X) (val Y) := big.trans (max_le nx ny)
  have us : υ ≤ 1 / 1000000 := by rw [ud_val]; norm_num
  have uu : ∀ t : ℝ, 0 ≤ t → υ * t ≤ 1 / 1000000 * t := fun t t0 =>
    mul_le_mul_of_nonneg_right us t0
  -- the real part
  obtain ⟨h, hh⟩ : ∃ h, h = hgH X Y := ⟨_, rfl⟩
  have fh : Fin64 h := by rw [hh]; unfold hgH; split_ifs <;> assumption
  have vh : val h = max (val X) (val Y) := by
    rw [hh]; unfold hgH
    split_ifs with c
    · rw [F64.lt_iff hX hY] at c; rw [max_eq_right c.le]
    · rw [F64.lt_iff hX hY] at c; rw [max_eq_left (not_lt.1 c)]
  have H500 : 2 ^ 500 ≤ val h := vh ▸ big
  have h1 : 1 ≤ val h := le_trans (one_le_pow₀ (by norm_num)) H500
  have H0 : 0 < val h := lt_of_lt_of_le one_pos h1
  have Xh : val X ≤ val h := vh ▸ le_max_left _ _
  have Yh : val Y ≤ val h := vh ▸ le_max_right _ _
  obtain ⟨a, ha⟩ : ∃ a, a = val X / val h := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = val Y / val h := ⟨_, rfl⟩
  have a0 : 0 ≤ a := ha ▸ div_nonneg px H0.le
  have b0 : 0 ≤ b := hb ▸ div_nonneg py.le H0.le
  have a1 : a ≤ 1 := ha ▸ (div_le_one H0).2 Xh
  have b1 : b ≤ 1 := hb ▸ (div_le_one H0).2 Yh
  have eta0 : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  have etau : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 1000000 * υ := eta_le
  have two : (2 : ℝ) ≤ 2 ^ 1010 := le_self_pow₀ (by norm_num) (by norm_num)
  obtain ⟨fa, ea⟩ := F64.divM_err m hX fh H0.ne' (top (by
    rw [← ha, abs_of_nonneg a0]; linarith only [a1, two]))
  obtain ⟨fb, eb⟩ := F64.divM_err m hY fh H0.ne' (top (by
    rw [← hb, abs_of_nonneg b0]; linarith only [b1, two]))
  rw [two_u, eta2, ← ha, abs_of_nonneg a0] at ea
  rw [two_u, eta2, ← hb, abs_of_nonneg b0] at eb
  have hre : hgRe m X Y = ExecFloat.Binary.div
      (ExecFloat.Binary.div (ExecFloat.Binary.div X h m)
        (ExecFloat.Binary.add
          (ExecFloat.Binary.mul (ExecFloat.Binary.div X h m) (ExecFloat.Binary.div X h m) m)
          (ExecFloat.Binary.mul (ExecFloat.Binary.div Y h m) (ExecFloat.Binary.div Y h m) m) m) m)
      h m := by rw [hh]; rfl
  generalize ExecFloat.Binary.div X h m = A at fa ea hre
  generalize ExecFloat.Binary.div Y h m = B at fb eb hre
  obtain ⟨fsa, ea2⟩ := hgSq_spec (m := m) fa a0 a1 ea
  obtain ⟨fsb, eb2⟩ := hgSq_spec (m := m) fb b0 b1 eb
  generalize ExecFloat.Binary.mul A A m = SA at fsa ea2 hre
  generalize ExecFloat.Binary.mul B B m = SB at fsb eb2 hre
  obtain ⟨G, hG⟩ : ∃ G, G = a ^ 2 + b ^ 2 := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by
    rcases le_total (val X) (val Y) with c | c
    · have : b = 1 := by rw [hb, vh, max_eq_right c, div_self py.ne']
      rw [hG, this, one_pow]; exact le_add_of_nonneg_left (sq_nonneg _)
    · have X0 : 0 < val X := py.trans_le c
      have : a = 1 := by rw [ha, vh, max_eq_left c, div_self X0.ne']
      rw [hG, this, one_pow]; exact le_add_of_nonneg_right (sq_nonneg _)
  have G2 : G ≤ 2 := by
    have c := add_le_add (pow_le_one₀ (n := 2) a0 a1) (pow_le_one₀ (n := 2) b0 b1)
    rw [hG]; exact c.trans (by norm_num)
  have eta1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 1000000 := etau.trans (by rw [ud_val]; norm_num)
  have uG : 0 ≤ υ * G := mul_nonneg u0.le (le_trans zero_le_one G1)
  have uGs := uu G (le_trans zero_le_one G1)
  have etaG : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 1000000 * (υ * G) :=
    etau.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right u0.le G1) (by norm_num))
  have sum : |val SA + val SB - G| ≤ 3003 / 1000 * (υ * G) := by
    have e1 : val SA + val SB - G = (val SA - a ^ 2) + (val SB - b ^ 2) := by rw [hG]; ring
    have e2 : υ * G = υ * a ^ 2 + υ * b ^ 2 := by rw [hG]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith only [ea2, eb2, e2, etaG, uG]
  have sb : |val SA + val SB| ≤ G * (1 + 4 * υ) := by
    have t := abs_sub_abs_le_abs_sub (val SA + val SB) G
    rw [abs_of_nonneg (le_trans zero_le_one G1)] at t
    have e2 : G * (1 + 4 * υ) = G + 4 * (υ * G) := by ring
    linarith only [t, sum, e2, uG]
  obtain ⟨fd, ed⟩ := F64.addM_err m fsa fsb (top (sb.trans (le_trans
    (mul_le_mul G2 (show 1 + 4 * υ ≤ 2 by rw [ud_val]; norm_num)
      (by rw [ud_val]; norm_num) (by norm_num))
    (le_trans (show (2 : ℝ) * 2 ≤ 2 ^ 2 by norm_num) (pl (by norm_num))))))
  rw [two_u, eta2] at ed
  generalize ExecFloat.Binary.add SA SB m = D at fd ed hre
  have eD : |val D - G| ≤ 4005 / 1000 * (υ * G) := by
    have t := abs_sub_le (val D) (val SA + val SB) G
    have c := mul_le_mul_of_nonneg_left sb u0.le
    have d' : υ * (G * (1 + 4 * υ)) = υ * G + 4 * (υ * (υ * G)) := by ring
    have f := uu _ uG
    linarith only [t, ed, c, d', f, sum, etaG, uG]
  have Dl : G * (1 - 5 * υ) ≤ val D := by
    have c := (abs_le.1 eD).1
    have e2 : G * (1 - 5 * υ) = G - 5 * (υ * G) := by ring
    linarith only [c, e2, uG]
  have D99 : 999 / 1000 ≤ val D := by
    have e2 : G * (1 - 5 * υ) = G - 5 * (υ * G) := by ring
    linarith only [Dl, e2, G1, uGs, G2]
  have D0 : 0 < val D := lt_of_lt_of_le (by norm_num) D99
  -- the quotient by the sum of squares
  obtain ⟨r, hr⟩ : ∃ r, r = a / G := ⟨_, rfl⟩
  have G0 : 0 < G := lt_of_lt_of_le one_pos G1
  have r0 : 0 ≤ r := hr ▸ div_nonneg a0 G0.le
  have ar : a = r * G := by rw [hr, div_mul_cancel₀ _ G0.ne']
  have r1 : r ≤ 1 := by
    rw [hr, div_le_one G0]; exact a1.trans G1
  have ur : 0 ≤ υ * r := mul_nonneg u0.le r0
  have q1 : |val A / val D - r| ≤ 5006 / 1000 * (υ * r) + 2 * (1 / 2 ^ 1074) := by
    have e1 : val A / val D - r = (val A - r * val D) / val D := by
      rw [sub_div, mul_div_cancel_right₀ _ D0.ne']
    rw [e1, abs_div, abs_of_pos D0, div_le_iff₀ D0]
    have e2 : val A - r * val D = (val A - a) + r * (G - val D) := by rw [ar]; ring
    have t : |val A - r * val D| ≤ υ * a + 1 / 2 ^ 1074 + r * (4005 / 1000 * (υ * G)) := by
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add ea ?_)
      rw [abs_mul, abs_of_nonneg r0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left eD r0
    have e3 : υ * a + 1 / 2 ^ 1074 + r * (4005 / 1000 * (υ * G)) =
        5005 / 1000 * (υ * r) * G + 1 / 2 ^ 1074 := by rw [ar]; ring
    rw [e3] at t
    refine t.trans ?_
    have c : (5006 / 1000 * (υ * r) + 2 * (1 / 2 ^ 1074)) * (G * (1 - 5 * υ)) ≤
        (5006 / 1000 * (υ * r) + 2 * (1 / 2 ^ 1074)) * val D :=
      mul_le_mul_of_nonneg_left Dl (by linarith only [ur, eta0])
    refine le_trans ?_ c
    have s1 : 5005 / 1000 ≤ 5006 / 1000 * (1 - 5 * υ) := by rw [ud_val]; norm_num
    have s2 : 1 / 2 ≤ G * (1 - 5 * υ) := by
      have : (1 : ℝ) / 2 ≤ 1 - 5 * υ := by rw [ud_val]; norm_num
      exact this.trans (le_mul_of_one_le_left (le_trans (by norm_num) this) G1)
    have m1 := mul_le_mul_of_nonneg_right s1 (mul_nonneg ur G0.le)
    have m2 := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ 2 * (1 / 2 ^ 1074) by linarith only [eta0])
    have e4 : (5006 / 1000 * (υ * r) + 2 * (1 / 2 ^ 1074)) * (G * (1 - 5 * υ)) =
        5006 / 1000 * (1 - 5 * υ) * (υ * r * G) +
          2 * (1 / 2 ^ 1074) * (G * (1 - 5 * υ)) := by ring
    have e5 : 5005 / 1000 * (υ * r) * G = 5005 / 1000 * (υ * r * G) := by ring
    linarith only [e4, e5, m1, m2]
  have urs := uu r r0
  have qb : |val A / val D| ≤ r * (1 + 6 * υ) + 2 * (1 / 2 ^ 1074) := by
    have t := abs_sub_abs_le_abs_sub (val A / val D) r
    rw [abs_of_nonneg r0] at t
    have e2 : r * (1 + 6 * υ) = r + 6 * (υ * r) := by ring
    linarith only [t, q1, e2, ur]
  have s6 : 1 + 6 * υ ≤ 2 := by rw [ud_val]; norm_num
  have qb3 : |val A / val D| ≤ 3 := by
    have c := mul_le_mul r1 s6 (by rw [ud_val]; norm_num) zero_le_one
    linarith only [qb, c, eta1]
  have three : (3 : ℝ) ≤ 2 ^ 1010 :=
    le_trans (show (3 : ℝ) ≤ 2 ^ 2 by norm_num) (pl (by norm_num))
  obtain ⟨fq, eq⟩ := F64.divM_err m fa fd D0.ne' (top (qb3.trans three))
  rw [two_u, eta2] at eq
  generalize ExecFloat.Binary.div A D m = q at fq eq hre
  have qr : |val q - r| ≤ 6008 / 1000 * (υ * r) + 4 * (1 / 2 ^ 1074) := by
    have t := abs_sub_le (val q) (val A / val D) r
    have c := mul_le_mul_of_nonneg_left qb u0.le
    have d' : υ * (r * (1 + 6 * υ) + 2 * (1 / 2 ^ 1074)) =
        υ * r + 6 * (υ * (υ * r)) + 2 * (υ * (1 / 2 ^ 1074)) := by ring
    have f := uu _ ur
    have g := uu _ eta0
    linarith only [t, eq, c, d', f, g, q1, ur, eta0]
  have qrb : |val q| ≤ 3 := by
    have t := abs_sub_abs_le_abs_sub (val q) r
    rw [abs_of_nonneg r0] at t
    linarith only [t, qr, r1, urs, eta1]
  -- the last quotient, by `h`
  obtain ⟨w, hw⟩ : ∃ w, w = r / val h := ⟨_, rfl⟩
  have w0 : 0 ≤ w := hw ▸ div_nonneg r0 H0.le
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one H0]; exact r1.trans h1
  have uw : 0 ≤ υ * w := mul_nonneg u0.le w0
  have big : (1000 : ℝ) * 4 ≤ val h := le_trans (le_trans (show (1000 : ℝ) * 4 ≤ 2 ^ 12 by norm_num)
    (pl (by norm_num))) H500
  have z1 : |val q / val h - w| ≤ 6008 / 1000 * (υ * w) + 1 / 1000 * (1 / 2 ^ 1074) := by
    rw [hw, ← sub_div, abs_div, abs_of_pos H0, div_le_iff₀ H0]
    refine qr.trans ?_
    have e2 : (6008 / 1000 * (υ * (r / val h)) + 1 / 1000 * (1 / 2 ^ 1074)) * val h =
        6008 / 1000 * (υ * (r / val h * val h)) + 1 / 1000 * (1 / 2 ^ 1074) * val h := by ring
    rw [e2, div_mul_cancel₀ _ H0.ne']
    have c := mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ 1 / 1000 * (1 / 2 ^ 1074) by
      linarith only [eta0])
    linarith only [c]
  have z2 : |val q / val h| ≤ w * (1 + 7 * υ) + 1 / 1000 * (1 / 2 ^ 1074) := by
    have t := abs_sub_abs_le_abs_sub (val q / val h) w
    rw [abs_of_nonneg w0] at t
    have e2 : w * (1 + 7 * υ) = w + 7 * (υ * w) := by ring
    linarith only [t, z1, e2, uw]
  have z3 : |val q / val h| ≤ 3 := by
    rw [abs_div, abs_of_pos H0]
    exact (div_le_self (abs_nonneg _) h1).trans qrb
  obtain ⟨fr, er⟩ := F64.divM_err m fq fh H0.ne' (top (z3.trans three))
  rw [two_u, eta2, ← hre] at er
  rw [← hre] at fr
  have re1 : |val (hgRe m X Y) - w| ≤ 704 / 100 * (υ * w) + 11 / 10 * (1 / 2 ^ 1074) := by
    have t := abs_sub_le (val (hgRe m X Y)) (val q / val h) w
    have c := mul_le_mul_of_nonneg_left z2 u0.le
    have d' : υ * (w * (1 + 7 * υ) + 1 / 1000 * (1 / 2 ^ 1074)) =
        υ * w + 7 * (υ * (υ * w)) + 1 / 1000 * (υ * (1 / 2 ^ 1074)) := by ring
    have f := uu _ uw
    have g := uu _ eta0
    linarith only [t, er, c, d', f, g, z1, uw, eta0]
  -- `w` is `X / |z|²`
  have ew : w = val X / norm (val X) (val Y) ^ 2 := by
    have e1 : val X = a * val h := by rw [ha, div_mul_cancel₀ _ H0.ne']
    have e2 : val Y = b * val h := by rw [hb, div_mul_cancel₀ _ H0.ne']
    have n2 : norm (val X) (val Y) ^ 2 = val h ^ 2 * G := by
      rw [Mathri.Complex.norm_sq, hG, e1, e2]; ring
    have X' : val X = r * G * val h := by rw [← ar]; exact e1
    have d0 : val h ^ 2 * G ≠ 0 := mul_ne_zero (pow_ne_zero 2 H0.ne') G0.ne'
    rw [hw, n2, eq_div_iff d0, X', show r / val h * (val h ^ 2 * G) =
      r / val h * val h * (val h * G) by ring, div_mul_cancel₀ _ H0.ne']
    ring
  have rh := reA_huge px hn
  rw [← ew] at rh
  have s400 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 1000 * υ := by
    rw [ud_pow, one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact le_trans (mul_le_mul_of_nonneg_right (show (1000 : ℝ) ≤ 2 ^ 10 by norm_num)
      (by positivity)) (by rw [← pow_add]; exact pl (by norm_num))
  have rh' : |reA (val X) (val Y) - w| ≤ 1 / 1000 * (υ * w) := by
    refine rh.trans ?_
    have := mul_le_mul_of_nonneg_right s400 w0
    exact this.trans (le_of_eq (by ring))
  have vr : 0 ≤ reA (val X) (val Y) := by
    unfold reA
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (qA_nonneg _ _))) (by norm_num)
  refine ⟨fr, done2 fr ?_ vr, hugeIm_spec py hn⟩
  generalize reA (val X) (val Y) = v at *
  have wv : w ≤ v * (1001 / 1000) := by
    have c := (abs_le.1 rh').1
    have d' := uu w w0
    linarith only [c, d', w0]
  have t := abs_sub_le (val (hgRe m X Y)) w v
  have c := mul_le_mul_of_nonneg_left (show w ≤ v + 1 / 1000 * (υ * w) by
    have := (abs_le.1 rh').1
    linarith only [this]) u0.le
  have d' : υ * (v + 1 / 1000 * (υ * w)) = υ * v + 1 / 1000 * (υ * (υ * w)) := by ring
  have f := uu _ uw
  rw [abs_sub_comm w v] at t
  linarith only [t, re1, rh', c, d', f, uw, eta0]

end Mathri.Complex.Atanh.F64.AnyMode
