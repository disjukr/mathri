/-
The values of the kernel of the directed modes: `nearE` gives `N` and `arsinh S` with `N` and `S`
within `6.6` units of `asN` and `asS`, for `0 ≤ X ≤ 2^500`, `X ≠ 1` and `2^-990 ≤ Y ≤ 2^500`
(`near_spec`).
-/
module

public import Mathri.Complex.Asin.F64.AnyMode.Fn
public import Mathri.Complex.Asin.F64.AnyMode.Err
public import Mathri.Complex.Asin.Real
public import Mathri.Complex.Asin.Bounds
public import Mathri.Complex.Sqrt.Scale
import Mathri.Complex.Asin.F64.Core
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Asin.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Hypot (norm)
open Mathri.Complex (asN asS)
open Mathri.Complex.Asin (rt mR tR parts_rt)

/-! ## The values the near kernel computes -/

/-- The pool `runM` reads. -/
abbrev pool0 : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

noncomputable abbrev one : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000
noncomputable abbrev half : Binary64 := ExecFloat.Binary.ofNatBits 0x3fe0000000000000

section
variable (m : Mode) (X Y : Binary64)

noncomputable def pF : Binary64 := abs64F (ExecFloat.Binary.sub one X m)
noncomputable def qF : Binary64 := ExecFloat.Binary.add one X m
noncomputable def hF (p : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.add (ExecFloat.Binary.mul p p m)
    (ExecFloat.Binary.mul Y Y m) m) m
noncomputable def aF : Binary64 := ExecFloat.Binary.add (pF m X) (hF m Y (pF m X)) m
noncomputable def cF : Binary64 := ExecFloat.Binary.add (qF m X) (hF m Y (qF m X)) m
noncomputable def prF : Binary64 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (aF m X Y) (cF m X Y) m) m
noncomputable def tF : Binary64 :=
  ExecFloat.Binary.mul Y (ExecFloat.Binary.mul (ExecFloat.Binary.add
    (ExecFloat.Binary.sqrt (ExecFloat.Binary.div (aF m X Y) (cF m X Y) m) m)
    (ExecFloat.Binary.sqrt (ExecFloat.Binary.div (cF m X Y) (aF m X Y) m) m) m) half m) m
noncomputable def mmF : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.add (prF m X Y)
    (ExecFloat.Binary.mul Y (ExecFloat.Binary.div Y (prF m X Y) m) m) m) half m
noncomputable def nearN : Binary64 := if one < X then tF m X Y else mmF m X Y
noncomputable def nearS : Binary64 := if one < X then mmF m X Y else tF m X Y

theorem call1_evalM {Γ : List Ty} (f : Fn1D) (a : Exp Γ .f64) (ρ : Env Γ) :
    (call1 f a).evalM m pool0 ρ = f.runM m (a.evalM m pool0 ρ) := rfl

theorem nearE_evalM :
    nearE.evalM m pool0 (.cons Y (.cons X .nil)) =
      (nearN m X Y, asinhFn.runM m (nearS m X Y), ()) := by
  simp only [nearE, pairE, Exp.evalM, Env.get, decide_eq_true_eq, call1_evalM]
  rfl

end

/-! ## The errors -/

private theorem one_spec : Fin64 one ∧ val one = 1 := F64.wOne64_spec

private theorem half_spec : Fin64 half ∧ val half = 1 / 2 := by
  have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

variable {m : Mode} {X Y : Binary64}

private theorem le_top {z : ℝ} (h : |z| ≤ 2 ^ 1010) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans (le_trans ?_ big_le)
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

private theorem inv_pow_le {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le h)

private theorem eta2 : 2 * F64.η = 1 / 2 ^ 1074 := by
  unfold F64.η
  rw [show (-1075 : ℤ) = -(1075 : ℕ) by norm_num, zpow_neg, zpow_natCast,
    show (2 : ℝ) ^ 1075 = 2 * 2 ^ 1074 from pow_succ' 2 1074, mul_inv, one_div, ← mul_assoc,
    mul_inv_cancel₀ (two_ne_zero), one_mul]

private theorem two_u : 2 * F64.u = ud := by unfold F64.u ud; norm_num

/-- The magnitude of a rounded result, from that of its exact value. -/
private theorem rnd_abs {w : Binary64} {z : ℝ} (hf : Fin64 w)
    (hw : |val w - z| ≤ 2 * F64.u * |z| + 2 * F64.η) (hz : 1 / 2 ^ 990 ≤ |z|) :
    K (abs64F w) |z| (1001 / 1000) := by
  obtain ⟨a1, a2⟩ := abs64F_spec hf
  have h : |val (abs64F w) - (|z|)| ≤ 2 * F64.u * |(|z|)| + 2 * F64.η := by
    rw [a2, abs_abs]; exact (abs_abs_sub_abs_le _ _).trans hw
  have r := rnd a1 h (v := |z|) (k := 0) (by simp) (by norm_num) hz
  exact r.mono (by norm_num)

/-- `p = |1 - X|`. -/
theorem p_spec (hX : Fin64 X) (px : 0 ≤ val X) (bx : val X ≤ 2 ^ 500)
    (h1 : 1 / 2 ^ 53 ≤ |1 - val X|) : K (pF m X) |1 - val X| (1001 / 1000) := by
  have o := one_spec
  have p500 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  have h500 : (2 : ℝ) ^ 500 * 2 ≤ 2 ^ 1010 := by
    rw [← pow_succ]; exact pow_le (by norm_num)
  have le2 : |1 - val X| ≤ 2 ^ 1010 := by
    refine le_trans ?_ h500
    generalize (2 : ℝ) ^ 500 = q at bx p500 ⊢
    rw [abs_le]; constructor <;> linarith only [px, bx, p500]
  obtain ⟨f, e⟩ := F64.subM_err m o.1 hX (by rw [o.2]; exact le_top le2)
  rw [o.2] at e
  exact rnd_abs f e ((inv_pow_le (by norm_num)).trans h1)

theorem q_spec (hX : Fin64 X) (px : 0 ≤ val X) (bx : val X ≤ 2 ^ 500) :
    K (qF m X) (1 + val X) (1001 / 1000) := by
  have o := one_spec
  have p500 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  have h500 : (2 : ℝ) ^ 500 * 2 ≤ 2 ^ 1010 := by
    rw [← pow_succ]; exact pow_le (by norm_num)
  have le2 : |1 + val X| ≤ 2 ^ 1010 := by
    refine le_trans ?_ h500
    generalize (2 : ℝ) ^ 500 = q at bx p500 ⊢
    rw [abs_le]; constructor <;> linarith only [px, bx, p500]
  obtain ⟨f, e⟩ := F64.addM_err m o.1 hX (by rw [o.2]; exact le_top le2)
  rw [o.2] at e
  have v1 : (1 : ℝ) / 2 ^ 990 ≤ 1 + val X := by
    have : (1 : ℝ) / 2 ^ 990 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith only [this, px]
  have r := rnd (w := ExecFloat.Binary.add one X m) f e (v := 1 + val X) (k := 0) (by simp)
    (by norm_num) v1
  exact r.mono (by norm_num)

/-- `p + |p + iY|`, the square under the root. -/
theorem sum_spec {p : Binary64} {P : ℝ} (hp : K p P (1001 / 1000)) (lo : 1 / 2 ^ 53 ≤ P)
    (hi : P ≤ 2 ^ 501) (hY : Fin64 Y) (py : 0 < val Y) (by' : val Y ≤ 2 ^ 500) :
    K (ExecFloat.Binary.add p (hF m Y p) m) (P + norm P (val Y)) (302 / 100) := by
  have u0 := ud_pos
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) lo
  have hh1 : P ≤ norm P (val Y) := by
    have := abs_le_norm P (val Y)
    rwa [abs_of_pos P0] at this
  have hh2 : norm P (val Y) ≤ 2 ^ 502 := by
    have h := norm_le_add P (val Y)
    rw [abs_of_pos P0, abs_of_pos py] at h
    have e : (2 : ℝ) ^ 502 = 2 ^ 501 * 2 := pow_succ 2 501
    have e2 := pow_le (show 500 ≤ 501 by norm_num)
    rw [e]
    generalize (2 : ℝ) ^ 501 = q at *
    generalize (2 : ℝ) ^ 500 = q' at *
    linarith only [h, hi, by', e2]
  have nsq : norm P (val Y) ^ 2 = P ^ 2 + val Y ^ 2 := norm_sq _ _
  have h0 : 0 < norm P (val Y) := lt_of_lt_of_le P0 hh1
  generalize hn : norm P (val Y) = h at *
  obtain ⟨H, hH⟩ : ∃ H, H = h ^ 2 := ⟨_, rfl⟩
  rw [← hH] at nsq
  have P2 : P ^ 2 ≤ H := by rw [hH]; exact pow_le_pow_left₀ P0.le hh1 2
  have Hlo : 1 / 2 ^ 106 ≤ H := by
    rw [hH]
    have := pow_le_pow_left₀ (by positivity) (lo.trans hh1) 2
    refine le_trans (le_of_eq ?_) this
    rw [div_pow, one_pow, ← pow_mul]
  have Hhi : H ≤ 2 ^ 1004 := by
    rw [hH]
    have := pow_le_pow_left₀ h0.le hh2 2
    refine this.trans (le_of_eq ?_)
    rw [← pow_mul]
  -- the squares
  have pp := K.mul m hp hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (show Mid (P * P) by
      rw [← sq]
      refine ⟨?_, P2.trans (Hhi.trans (pow_le (by norm_num)))⟩
      have := pow_le_pow_left₀ (by positivity) lo 2
      refine (inv_pow_le (show 106 ≤ 990 by norm_num)).trans (le_trans (le_of_eq ?_) this)
      rw [div_pow, one_pow, ← pow_mul])
  have Y2 : val Y * val Y ≤ H := by rw [← sq, nsq]; nlinarith only [sq_nonneg P]
  have eta : 2 * F64.η ≤ 1 / 2 ^ 20 * (ud * H) := by
    rw [eta2]
    have h1 := mul_le_mul_of_nonneg_left Hlo
      (show (0 : ℝ) ≤ 1 / 2 ^ 20 * ud from mul_nonneg (by positivity) u0.le)
    refine le_trans ?_ (le_of_le_of_eq h1 (by ring))
    have : ud = 1 / 2 ^ 52 := by
      unfold ud
      rw [show (-52 : ℤ) = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
    rw [this, one_div_mul_one_div, one_div_mul_one_div, ← pow_add, ← pow_add]
    exact inv_pow_le (by norm_num)
  have H1010 : H ≤ 2 ^ 1010 := Hhi.trans (pow_le (by norm_num))
  obtain ⟨fy, ey⟩ := F64.mulM_err m hY hY (le_top (by
    rw [abs_of_nonneg (mul_nonneg py.le py.le)]; exact Y2.trans H1010))
  rw [two_u, abs_of_nonneg (mul_nonneg py.le py.le)] at ey
  -- their sum
  have s1 : |val (ExecFloat.Binary.mul p p m) + val (ExecFloat.Binary.mul Y Y m) - H| ≤
      ud * (301 / 100 * P ^ 2 + val Y * val Y) + 1 / 2 ^ 20 * (ud * H) := by
    have e : val (ExecFloat.Binary.mul p p m) + val (ExecFloat.Binary.mul Y Y m) - H =
        (val (ExecFloat.Binary.mul p p m) - P * P) +
          (val (ExecFloat.Binary.mul Y Y m) - val Y * val Y) := by rw [nsq]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a := pp.err
    have c : (1001 / 1000 + 1001 / 1000 + 1 + 1 / 2 ^ 19 : ℝ) * (ud * (P * P)) ≤
        301 / 100 * (ud * (P * P)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg u0.le (mul_nonneg P0.le P0.le))
    have e2 : ud * (301 / 100 * P ^ 2 + val Y * val Y) =
        301 / 100 * (ud * (P * P)) + ud * (val Y * val Y) := by ring
    rw [e2]
    exact le_trans (add_le_add (a.trans c) (ey.trans (add_le_add le_rfl eta))) (le_of_eq (by ring))
  have H0 : 0 ≤ H := by positivity
  have s1' : |val (ExecFloat.Binary.mul p p m) + val (ExecFloat.Binary.mul Y Y m) - H| ≤
      ud * (201 / 100 * P ^ 2 + H) + 1 / 2 ^ 20 * (ud * H) := by
    refine s1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ u0.le) le_rfl)
    rw [nsq]; nlinarith only [sq_nonneg P]
  have sz : |val (ExecFloat.Binary.mul p p m) + val (ExecFloat.Binary.mul Y Y m)| ≤
      H * (1 + 4 * ud) := by
    have h2 := abs_sub_abs_le_abs_sub
      (val (ExecFloat.Binary.mul p p m) + val (ExecFloat.Binary.mul Y Y m)) H
    rw [abs_of_nonneg H0] at h2
    have h3 : ud * (201 / 100 * P ^ 2 + H) + 1 / 2 ^ 20 * (ud * H) ≤ 4 * ud * H := by
      have h4 := mul_le_mul_of_nonneg_left P2 (show (0 : ℝ) ≤ 201 / 100 * ud from
        mul_nonneg (by norm_num) u0.le)
      have h5 : (0 : ℝ) ≤ ud * H := mul_nonneg u0.le H0
      have e1 : ud * (201 / 100 * P ^ 2 + H) = 201 / 100 * ud * P ^ 2 + ud * H := by ring
      have e2 : 4 * ud * H = 4 * (ud * H) := by ring
      have e3 : 201 / 100 * ud * H = 201 / 100 * (ud * H) := by ring
      rw [e1, e2]; rw [e3] at h4
      linarith only [h4, h5]
    have e : H * (1 + 4 * ud) = H + 4 * ud * H := by ring
    rw [e]
    linarith only [h2, s1', h3]
  have sfit : |val (ExecFloat.Binary.mul p p m) + val (ExecFloat.Binary.mul Y Y m)| ≤ 2 ^ 1010 := by
    have u4 : 1 + 4 * ud ≤ 2 := by rw [ud_val]; norm_num
    refine sz.trans ((mul_le_mul Hhi u4 (by rw [ud_val]; norm_num) (by positivity)).trans ?_)
    rw [← pow_succ]; exact pow_le (by norm_num)
  obtain ⟨fs, es⟩ := F64.addM_err m pp.fin fy (le_top sfit)
  rw [two_u] at es
  set S := val (ExecFloat.Binary.add (ExecFloat.Binary.mul p p m)
    (ExecFloat.Binary.mul Y Y m) m) with hS
  have hs : |S - H| ≤ ud * (201 / 100 * P ^ 2 + 2002 / 1000 * H) := by
    have t := abs_sub_le S (val (ExecFloat.Binary.mul p p m) + val (ExecFloat.Binary.mul Y Y m)) H
    have a := mul_le_mul_of_nonneg_left sz u0.le
    have b : ud * (H * (1 + 4 * ud)) ≤ ud * H + 1 / 2 ^ 20 * (ud * H) := by
      have c : 4 * ud ≤ 1 / 2 ^ 20 := by rw [ud_val]; norm_num
      have d := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ ud * H from mul_nonneg u0.le H0)
      have e : ud * (H * (1 + 4 * ud)) = ud * H + 4 * ud * (ud * H) := by ring
      rw [e]; linarith only [d]
    have c : 3 * (1 / 2 ^ 20 * (ud * H)) ≤ 2 / 1000 * (ud * H) := by
      have d : (3 : ℝ) * (1 / 2 ^ 20) ≤ 2 / 1000 := by norm_num
      have := mul_le_mul_of_nonneg_right d (show (0 : ℝ) ≤ ud * H from mul_nonneg u0.le H0)
      linarith only [this]
    have e : ud * (201 / 100 * P ^ 2 + 2002 / 1000 * H) =
        ud * (201 / 100 * P ^ 2 + H) + ud * H + 2 / 1000 * (ud * H) := by ring
    rw [e]
    have k1 := es.trans (add_le_add (a.trans b) eta)
    have k2 := t.trans (add_le_add k1 s1')
    refine k2.trans (le_trans (le_of_eq ?_) (add_le_add le_rfl c))
    ring
  -- the root
  have he : ud * (201 / 100 * P ^ 2 + 2002 / 1000 * H) ≤ 40 * (ud * H) := by
    have := mul_le_mul_of_nonneg_left P2 (show (0 : ℝ) ≤ ud from u0.le)
    have h5 : (0 : ℝ) ≤ ud * H := mul_nonneg u0.le H0
    have e : ud * (201 / 100 * P ^ 2 + 2002 / 1000 * H) =
        201 / 100 * (ud * P ^ 2) + 2002 / 1000 * (ud * H) := by ring
    rw [e]; linarith only [this, h5]
  have H00 : 0 < H := lt_of_lt_of_le (by positivity) Hlo
  obtain ⟨S0, hr⟩ := root_err hs he H00
  have sH : √H = h := by rw [hH]; exact Real.sqrt_sq h0.le
  rw [sH] at hr
  obtain ⟨fh, eh⟩ := F64.sqrtM_err m fs S0
  rw [two_u, abs_of_nonneg (Real.sqrt_nonneg _)] at eh
  have hdef : hF m Y p = ExecFloat.Binary.sqrt (ExecFloat.Binary.add
      (ExecFloat.Binary.mul p p m) (ExecFloat.Binary.mul Y Y m) m) m := rfl
  rw [← hdef] at eh fh
  have q0 : 0 ≤ P ^ 2 / h := div_nonneg (sq_nonneg _) h0.le
  have qP : P ^ 2 / h ≤ P := by
    rw [div_le_iff₀ h0, sq]; exact mul_le_mul_of_nonneg_left hh1 P0.le
  have e1 : ud * (201 / 100 * P ^ 2 + 2002 / 1000 * H) / (2 * h) =
      ud * (1005 / 1000 * (P ^ 2 / h) + 1001 / 1000 * h) := by
    rw [hH]; field_simp; ring
  rw [e1] at hr
  have r1 : |√S - h| ≤ ud * (101 / 100 * (P ^ 2 / h) + 1002 / 1000 * h) := by
    refine hr.trans ?_
    have c : (1 + 1 / 2 ^ 30) * (ud * (1005 / 1000 * (P ^ 2 / h) + 1001 / 1000 * h)) =
        ud * ((1 + 1 / 2 ^ 30) * (1005 / 1000) * (P ^ 2 / h) +
          (1 + 1 / 2 ^ 30) * (1001 / 1000) * h) := by ring
    rw [c]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (by norm_num) q0)
      (mul_le_mul_of_nonneg_right (by norm_num) h0.le)) u0.le
  have sr : √S ≤ h * (1 + 4 * ud) := by
    have h2 := (abs_le.1 r1).2
    have h3 : ud * (101 / 100 * (P ^ 2 / h) + 1002 / 1000 * h) ≤ 4 * ud * h := by
      have h4 : 101 / 100 * (P ^ 2 / h) + 1002 / 1000 * h ≤ 4 * h := by
        linarith only [qP, hh1, h0, q0]
      have := mul_le_mul_of_nonneg_left h4 u0.le
      linarith only [this]
    linarith only [h2, h3]
  have r2 : |val (hF m Y p) - h| ≤ ud * (101 / 100 * (P ^ 2 / h) + 2005 / 1000 * h) := by
    have t := abs_sub_le (val (hF m Y p)) (√S) h
    have a := mul_le_mul_of_nonneg_left sr u0.le
    have b : ud * (h * (1 + 4 * ud)) ≤ ud * h + 1 / 2 ^ 20 * (ud * h) := by
      have c : 4 * ud ≤ 1 / 2 ^ 20 := by rw [ud_val]; norm_num
      have d := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ ud * h from mul_nonneg u0.le h0.le)
      have e : ud * (h * (1 + 4 * ud)) = ud * h + 4 * ud * (ud * h) := by ring
      rw [e]; linarith only [d]
    have eta' : 2 * F64.η ≤ 1 / 2 ^ 20 * (ud * h) := by
      rw [eta2]
      have h1 := mul_le_mul_of_nonneg_left (lo.trans hh1)
        (show (0 : ℝ) ≤ 1 / 2 ^ 20 * ud from mul_nonneg (by positivity) u0.le)
      refine le_trans ?_ (le_of_le_of_eq h1 (by ring))
      have : ud = 1 / 2 ^ 52 := by
        unfold ud
        rw [show (-52 : ℤ) = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
      rw [this, one_div_mul_one_div, one_div_mul_one_div, ← pow_add, ← pow_add]
      exact inv_pow_le (by norm_num)
    have c : 2 * (1 / 2 ^ 20 * (ud * h)) ≤ 1 / 1000 * (ud * h) := by
      have d : (2 : ℝ) * (1 / 2 ^ 20) ≤ 1 / 1000 := by norm_num
      have := mul_le_mul_of_nonneg_right d (show (0 : ℝ) ≤ ud * h from mul_nonneg u0.le h0.le)
      linarith only [this]
    have e : ud * (101 / 100 * (P ^ 2 / h) + 2005 / 1000 * h) =
        ud * (101 / 100 * (P ^ 2 / h) + 1002 / 1000 * h) + ud * h + 3 / 1000 * (ud * h) := by ring
    have h5 : (0 : ℝ) ≤ ud * h := mul_nonneg u0.le h0.le
    rw [e]
    have k1 := eh.trans (add_le_add (a.trans b) eta')
    have k2 := t.trans (add_le_add k1 r1)
    refine k2.trans ?_
    have h6 : 1 / 1000 * (ud * h) ≤ 3 / 1000 * (ud * h) :=
      mul_le_mul_of_nonneg_right (by norm_num) h5
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl (c.trans h6))
    ring
  -- the sum
  have hb : val (hF m Y p) ≤ h * (1 + 8 * ud) := by
    have h2 := (abs_le.1 r2).2
    have h3 : ud * (101 / 100 * (P ^ 2 / h) + 2005 / 1000 * h) ≤ 8 * ud * h := by
      have h4 : 101 / 100 * (P ^ 2 / h) + 2005 / 1000 * h ≤ 8 * h := by
        linarith only [qP, hh1, h0, q0]
      have := mul_le_mul_of_nonneg_left h4 u0.le
      linarith only [this]
    linarith only [h2, h3]
  have z2 : |val p + val (hF m Y p) - (P + h)| ≤ 2011 / 1000 * (ud * (P + h)) := by
    have e : val p + val (hF m Y p) - (P + h) = (val p - P) + (val (hF m Y p) - h) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a := hp.err
    have c := mul_le_mul_of_nonneg_left qP u0.le
    have h5 : (0 : ℝ) ≤ ud * h := mul_nonneg u0.le h0.le
    have h6 : (0 : ℝ) ≤ ud * P := mul_nonneg u0.le P0.le
    have e1 : ud * (101 / 100 * (P ^ 2 / h) + 2005 / 1000 * h) =
        101 / 100 * (ud * (P ^ 2 / h)) + 2005 / 1000 * (ud * h) := by ring
    have e2 : 2011 / 1000 * (ud * (P + h)) = 2011 / 1000 * (ud * P) + 2011 / 1000 * (ud * h) := by
      ring
    rw [e1] at r2
    rw [e2]
    linarith only [a, r2, c, h5, h6]
  have v0 : 0 ≤ P + h := add_nonneg P0.le h0.le
  have v1 : P + h ≤ 2 ^ 1010 := by
    have e : (2 : ℝ) ^ 503 = 2 ^ 502 * 2 := pow_succ 2 502
    have e2 := pow_le (show 501 ≤ 502 by norm_num)
    have e3 := pow_le (show 503 ≤ 1010 by norm_num)
    refine le_trans ?_ e3
    rw [e]
    generalize (2 : ℝ) ^ 502 = q at *
    generalize (2 : ℝ) ^ 501 = q' at *
    linarith only [hi, hh2, e2]
  have low : 1 / 2 ^ 990 ≤ P + h :=
    (inv_pow_le (show 53 ≤ 990 by norm_num)).trans (lo.trans (le_add_of_nonneg_right h0.le))
  have k1 : (2011 / 1000 : ℝ) ≤ 20 := by norm_num
  obtain ⟨fa, ea⟩ := F64.addM_err m hp.fin fh (fits z2 k1 v0 v1)
  have r := rnd fa ea z2 k1 low
  exact r.mono (by norm_num)

/-- The parts of `1 - X` and `1 + X` under the roots. -/
private theorem roots_spec (hX : Fin64 X) (px : 0 ≤ val X) (bx : val X ≤ 2 ^ 500) (h1 : val X ≠ 1)
    (hY : Fin64 Y) (py : 0 < val Y) (by' : val Y ≤ 2 ^ 500) :
    K (aF m X Y) (|1 - val X| + norm (1 - val X) (val Y)) (302 / 100) ∧
      K (cF m X Y) (|1 + val X| + norm (1 + val X) (val Y)) (302 / 100) ∧
      1 / 2 ^ 53 ≤ |1 - val X| + norm (1 - val X) (val Y) ∧
      1 ≤ |1 + val X| + norm (1 + val X) (val Y) ∧
      |1 - val X| + norm (1 - val X) (val Y) ≤ 2 ^ 503 ∧
      |1 + val X| + norm (1 + val X) (val Y) ≤ 2 ^ 503 := by
  have n_abs : ∀ u v : ℝ, norm |u| v = norm u v := fun u v => by unfold Hypot.norm; rw [sq_abs]
  have p500 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  have e1 : (2 : ℝ) ^ 501 = 2 ^ 500 * 2 := pow_succ 2 500
  have e2 : (2 : ℝ) ^ 503 = 2 ^ 501 * 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  have lo := Mathri.Complex.Asin.one_sub_ge hX h1
  have pi : |1 - val X| ≤ 2 ^ 501 := by
    rw [e1, abs_le]
    generalize (2 : ℝ) ^ 500 = q at *
    constructor <;> linarith only [px, bx, p500]
  have qa : |1 + val X| = 1 + val X := abs_of_nonneg (by linarith only [px])
  have qi : 1 + val X ≤ 2 ^ 501 := by
    rw [e1]
    generalize (2 : ℝ) ^ 500 = q at *
    linarith only [bx, p500]
  have q1 : 1 ≤ 1 + val X := by linarith only [px]
  have ql : (1 : ℝ) / 2 ^ 53 ≤ 1 + val X := by
    refine le_trans ?_ q1
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have a := sum_spec (m := m) (p_spec (m := m) hX px bx lo) lo pi hY py by'
  have c := sum_spec (m := m) (q_spec (m := m) hX px bx) ql qi hY py by'
  have top : ∀ u : ℝ, |u| ≤ 2 ^ 501 → |u| + norm u (val Y) ≤ 2 ^ 503 := fun u hu => by
    have h := norm_le_add u (val Y)
    rw [abs_of_pos py] at h
    have e3 := pow_le (show 500 ≤ 501 by norm_num)
    rw [e2]
    generalize (2 : ℝ) ^ 501 = q at *
    generalize (2 : ℝ) ^ 500 = q' at *
    linarith only [h, hu, by', e3, abs_nonneg u]
  rw [n_abs] at a
  rw [← qa, n_abs] at c
  refine ⟨a, ?_, lo.trans (le_add_of_nonneg_right (norm_nonneg' _ _)), ?_, top _ pi,
    top _ (by rw [qa]; exact qi)⟩
  · exact c
  · rw [qa]; exact q1.trans (le_add_of_nonneg_right (norm_nonneg' _ _))

/-- `M` from `P`. -/
private theorem mm_spec {P : ℝ} (hY : Fin64 Y) (ly : 1 / 2 ^ 990 ≤ val Y) (by' : val Y ≤ 2 ^ 500)
    (pr' : K (prF m X Y) P (453 / 100)) (yP : val Y ≤ P) (Pl : 1 / 2 ^ 27 ≤ P)
    (Ph : P ≤ 2 ^ 503) : K (mmF m X Y) ((P + val Y * (val Y / P)) * (1 / 2)) (66 / 10) := by
  have u0 := ud_pos
  have py : 0 < val Y := lt_of_lt_of_le (by positivity) ly
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) Pl
  have low : ∀ {n : ℕ}, n ≤ 990 → ∀ {z : ℝ}, 1 / 2 ^ n ≤ z → 1 / 2 ^ 990 ≤ z :=
    fun h _ hz => (inv_pow_le h).trans hz
  have high : ∀ {n : ℕ}, n ≤ 1010 → ∀ {z : ℝ}, z ≤ 2 ^ n → z ≤ 2 ^ 1010 :=
    fun h _ hz => hz.trans (pow_le h)
  unfold mmF
  obtain ⟨r0, rz⟩ := quot_err (p := val Y) (x := val Y) (j := 0) (by simp) pr'.err le_rfl
    (by norm_num) (by norm_num) (by norm_num) py.le P0
  have Q1 : val Y / P ≤ 1 := by rw [div_le_one P0]; exact yP
  have Q0 : 0 ≤ val Y / P := div_nonneg py.le P0.le
  have rfit := fits rz (by norm_num) Q0 (Q1.trans (one_le_pow₀ (by norm_num)))
  obtain ⟨fq, eq⟩ := F64.divM_err m hY pr'.fin r0 rfit
  rw [two_u] at eq
  generalize hq : ExecFloat.Binary.div Y (prF m X Y) m = q at *
  generalize hz : val Y / val (prF m X Y) = z at *
  have zs : |z| ≤ val Y / P * (1 + 20 * ud) := by
    have h := abs_sub_abs_le_abs_sub z (val Y / P)
    rw [abs_of_nonneg Q0] at h
    have c : (0 + 453 / 100 + 1 / 2 ^ 20 : ℝ) * (ud * (val Y / P)) ≤
        20 * (ud * (val Y / P)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg u0.le Q0)
    have e1 : val Y / P * (1 + 20 * ud) = val Y / P + 20 * (ud * (val Y / P)) := by ring
    rw [e1]
    linarith only [h, rz, c]
  set Q := val Y / P with hQ
  have small : 20 * ud ≤ 1 / 2 ^ 30 := by rw [ud_val]; norm_num
  have qQ : |val q - Q| ≤ 5541 / 1000 * (ud * Q) + 2 * F64.η := by
    have h := abs_sub_le (val q) z Q
    have c := mul_le_mul_of_nonneg_left
      (zs.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl small) Q0)) u0.le
    have d : ud * (Q * (1 + 1 / 2 ^ 30)) + (0 + 453 / 100 + 1 / 2 ^ 20) * (ud * Q) ≤
        5541 / 1000 * (ud * Q) := by
      have d2 : (1 + 1 / 2 ^ 30 : ℝ) + (0 + 453 / 100 + 1 / 2 ^ 20) ≤ 5541 / 1000 := by norm_num
      have := mul_le_mul_of_nonneg_right d2 (show 0 ≤ ud * Q from mul_nonneg u0.le Q0)
      refine le_of_eq_of_le (by ring) this
    have k1 := eq.trans (add_le_add c (le_refl (2 * F64.η)))
    refine (h.trans (add_le_add k1 rz)).trans (le_trans (le_of_eq ?_) (add_le_add d le_rfl))
    ring
  have Yq : |val Y * val q| ≤ 2 ^ 501 := by
    have h := abs_sub_abs_le_abs_sub (val q) Q
    rw [abs_of_nonneg Q0] at h
    have e3 : 5541 / 1000 * (ud * Q) + 2 * F64.η ≤ 1 := by
      have a1 := mul_le_mul_of_nonneg_left Q1 u0.le
      have a2 : 2 * F64.η ≤ 1 / 2 := by
        rw [eta2]; exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num)
          (by norm_num))
      have a3 : ud ≤ 1 / 100 := by rw [ud_val]; norm_num
      linarith only [a1, a2, a3]
    have q2 : |val q| ≤ 2 := by linarith only [h, qQ, e3, Q1]
    rw [abs_mul, abs_of_pos py, pow_succ]
    exact mul_le_mul by' q2 (abs_nonneg _) (by positivity)
  obtain ⟨fe, ee⟩ := F64.mulM_err m hY fq (le_top (Yq.trans (pow_le (by norm_num))))
  rw [two_u] at ee
  generalize ExecFloat.Binary.mul Y q m = w at *
  have yQ : val Y * Q ≤ P := (mul_le_of_le_one_right py.le Q1).trans yP
  have T0 : 0 ≤ val Y * Q := mul_nonneg py.le Q0
  have eY : 2 * F64.η * (val Y + 1) * 2 ≤ 1 / 2 ^ 20 * (ud * P) := by
    have h1 : val Y + 1 ≤ 2 ^ 501 := by
      have : (2 : ℝ) ^ 501 = 2 ^ 500 * 2 := pow_succ 2 500
      have p5 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
      rw [this]
      generalize (2 : ℝ) ^ 500 = k at *
      linarith only [by', p5]
    have h2 : 2 * F64.η * (val Y + 1) * 2 ≤ 1 / 2 ^ 572 := by
      rw [eta2]
      have h3 : 1 / 2 ^ 1074 * (val Y + 1) * 2 ≤ 1 / 2 ^ 1074 * 2 ^ 501 * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
      refine h3.trans (le_of_eq ?_)
      rw [show (1074 : ℕ) = 572 + 501 + 1 by norm_num, pow_add, pow_add, pow_one]
      field_simp
    have h4 : (1 : ℝ) / 2 ^ 99 ≤ 1 / 2 ^ 20 * (ud * P) := by
      have h5 := mul_le_mul_of_nonneg_left Pl
        (show (0 : ℝ) ≤ 1 / 2 ^ 20 * ud from mul_nonneg (by positivity) u0.le)
      refine le_trans ?_ (le_of_le_of_eq h5 (by ring))
      have : ud = 1 / 2 ^ 52 := by
        unfold ud
        rw [show (-52 : ℤ) = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
      rw [this, one_div_mul_one_div, one_div_mul_one_div, ← pow_add, ← pow_add]
    exact h2.trans ((inv_pow_le (by norm_num)).trans h4)
  have wT : |val w - val Y * Q| ≤ 656 / 100 * (ud * (val Y * Q)) + 1 / 2 ^ 20 * (ud * P) := by
    have h := abs_sub_le (val w) (val Y * val q) (val Y * Q)
    have yq : |val Y * val q - val Y * Q| ≤
        5541 / 1000 * (ud * (val Y * Q)) + 2 * F64.η * val Y := by
      rw [← mul_sub, abs_mul, abs_of_pos py]
      refine (mul_le_mul_of_nonneg_left qQ py.le).trans (le_of_eq (by ring))
    have sz : |val Y * val q| ≤ val Y * Q * (1 + 1 / 2 ^ 30) + 2 * F64.η * val Y := by
      have h6 := abs_sub_abs_le_abs_sub (val Y * val q) (val Y * Q)
      rw [abs_of_nonneg T0] at h6
      have c : 5541 / 1000 * (ud * (val Y * Q)) ≤ 1 / 2 ^ 30 * (val Y * Q) := by
        have c2 : 5541 / 1000 * ud ≤ 1 / 2 ^ 30 := by rw [ud_val]; norm_num
        have := mul_le_mul_of_nonneg_right c2 T0
        exact le_of_eq_of_le (by ring) this
      have e1 : val Y * Q * (1 + 1 / 2 ^ 30) = val Y * Q + 1 / 2 ^ 30 * (val Y * Q) := by ring
      rw [e1]
      linarith only [h6, yq, c]
    have c := mul_le_mul_of_nonneg_left sz u0.le
    have u1 : ud ≤ 1 / 2 ^ 30 := by rw [ud_val]; norm_num
    have eta0 : 0 ≤ 2 * F64.η := by rw [eta2]; positivity
    have eY0 : 0 ≤ 2 * F64.η * val Y := mul_nonneg eta0 py.le
    have c2 := mul_le_mul_of_nonneg_right u1 eY0
    have d : ud * (val Y * Q * (1 + 1 / 2 ^ 30)) + 5541 / 1000 * (ud * (val Y * Q)) ≤
        656 / 100 * (ud * (val Y * Q)) := by
      have d2 : (1 + 1 / 2 ^ 30 : ℝ) + 5541 / 1000 ≤ 656 / 100 := by norm_num
      have := mul_le_mul_of_nonneg_right d2 (show 0 ≤ ud * (val Y * Q) from mul_nonneg u0.le T0)
      exact le_of_eq_of_le (by ring) this
    have e2 : ud * (val Y * Q * (1 + 1 / 2 ^ 30) + 2 * F64.η * val Y) =
        ud * (val Y * Q * (1 + 1 / 2 ^ 30)) + ud * (2 * F64.η * val Y) := by ring
    have small1 : (1 : ℝ) / 2 ^ 30 * (2 * F64.η * val Y) ≤ 2 * F64.η * val Y := by
      refine mul_le_of_le_one_left eY0 ?_
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have e3 : 2 * F64.η * (val Y + 1) * 2 =
        2 * (2 * F64.η * val Y) + 2 * (2 * F64.η) := by ring
    rw [e2] at c
    have k1 := ee.trans (add_le_add (c.trans (add_le_add le_rfl (c2.trans small1)))
      (le_refl (2 * F64.η)))
    have k2 := h.trans (add_le_add k1 yq)
    have k3 : 2 * F64.η * val Y + 2 * F64.η + 2 * F64.η * val Y ≤ 1 / 2 ^ 20 * (ud * P) := by
      refine le_trans ?_ eY
      rw [e3]
      linarith only [eta0, eY0]
    refine k2.trans (le_trans (le_of_eq ?_) (add_le_add d k3))
    ring
  have zs2 : |val (prF m X Y) + val w - (P + val Y * Q)| ≤
      556 / 100 * (ud * (P + val Y * Q)) := by
    have e4 : val (prF m X Y) + val w - (P + val Y * Q) =
        (val (prF m X Y) - P) + (val w - val Y * Q) := by ring
    rw [e4]
    refine (abs_add_le _ _).trans ?_
    have h7 := pr'.err
    have TP : val Y * Q ≤ P := yQ
    have g := mul_le_mul_of_nonneg_left TP u0.le
    have g0 : 0 ≤ ud * P := mul_nonneg u0.le P0.le
    have g1 : (1 : ℝ) / 2 ^ 20 * (ud * P) ≤ 1 / 1000 * (ud * P) :=
      mul_le_mul_of_nonneg_right (by norm_num) g0
    have e5 : 556 / 100 * (ud * (P + val Y * Q)) =
        556 / 100 * (ud * P) + 556 / 100 * (ud * (val Y * Q)) := by ring
    rw [e5]
    linarith only [h7, wT, g, g0, g1]
  have v0 : 0 ≤ P + val Y * Q := add_nonneg P0.le T0
  have Ph1 : P + val Y * Q ≤ 2 ^ 504 := by
    rw [show (504 : ℕ) = 503 + 1 by norm_num, pow_succ, mul_two]
    exact add_le_add Ph (yQ.trans Ph)
  have vl : 1 / 2 ^ 27 ≤ P + val Y * Q := Pl.trans (le_add_of_nonneg_right T0)
  have k1 : (556 / 100 : ℝ) ≤ 20 := by norm_num
  obtain ⟨fs, es⟩ := F64.addM_err m pr'.fin fe (fits zs2 k1 v0 (Ph1.trans (pow_le (by norm_num))))
  have r := rnd fs es zs2 k1 (low (by norm_num) vl)
  have r' : K _ (P + val Y * Q) (66 / 10) := r.mono (by norm_num)
  exact K.half m r' (by norm_num) half_spec.1 half_spec.2 (low (by norm_num) vl)
    (high (by norm_num) Ph1)

private theorem lt_one (hX : Fin64 X) : one < X ↔ 1 < val X := by
  rw [F64.lt_iff one_spec.1 hX, one_spec.2]

/-- **The near kernel.** `N` and `S` within `6.6` units. -/
theorem near_spec (hX : Fin64 X) (px : 0 ≤ val X) (bx : val X ≤ 2 ^ 500) (h1 : val X ≠ 1)
    (hY : Fin64 Y) (ly : 1 / 2 ^ 990 ≤ val Y) (by' : val Y ≤ 2 ^ 500) :
    K (nearN m X Y) (asN (val X) (val Y)) (66 / 10) ∧
      K (nearS m X Y) (asS (val X) (val Y)) (66 / 10) := by
  have u0 := ud_pos
  have py : 0 < val Y := lt_of_lt_of_le (by positivity) ly
  obtain ⟨a, c, al, cl, ah, ch⟩ := roots_spec (m := m) hX px bx h1 hY py by'
  have ya : val Y ≤ |1 - val X| + norm (1 - val X) (val Y) := by
    have := abs_le_norm' (1 - val X) (val Y)
    rw [abs_of_pos py] at this
    exact this.trans (le_add_of_nonneg_left (abs_nonneg _))
  have yc : val Y ≤ |1 + val X| + norm (1 + val X) (val Y) := by
    have := abs_le_norm' (1 + val X) (val Y)
    rw [abs_of_pos py] at this
    exact this.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hrt : ∀ u v : ℝ, rt u v = √(|u| + norm u v) := fun _ _ => rfl
  generalize hA : |1 - val X| + norm (1 - val X) (val Y) = A2 at *
  generalize hC : |1 + val X| + norm (1 + val X) (val Y) = C2 at *
  have A0 : 0 < A2 := lt_of_lt_of_le (by positivity) al
  have C0 : 0 < C2 := lt_of_lt_of_le one_pos cl
  have low : ∀ {n : ℕ}, n ≤ 990 → ∀ {z : ℝ}, 1 / 2 ^ n ≤ z → 1 / 2 ^ 990 ≤ z :=
    fun h _ hz => (inv_pow_le h).trans hz
  have high : ∀ {n : ℕ}, n ≤ 1010 → ∀ {z : ℝ}, z ≤ 2 ^ n → z ≤ 2 ^ 1010 :=
    fun h _ hz => hz.trans (pow_le h)
  -- `P = sqrt(a c)`
  have acl : 1 / 2 ^ 53 ≤ A2 * C2 := al.trans (le_mul_of_one_le_right A0.le cl)
  have ach : A2 * C2 ≤ 2 ^ 1006 := by
    refine (mul_le_mul ah ch C0.le (by positivity)).trans (le_of_eq ?_)
    rw [← pow_add]
  have ac := K.mul m a c (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨low (by norm_num) acl, high (by norm_num) ach⟩
  have Pl : 1 / 2 ^ 27 ≤ √(A2 * C2) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ acl)
    rw [div_pow, one_pow, ← pow_mul]
    exact inv_pow_le (by norm_num)
  have Ph : √(A2 * C2) ≤ 2 ^ 503 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ach.trans ?_⟩
    rw [← pow_mul]
  have pr := K.sqrt m (ac.mono (show (_ : ℝ) ≤ 705 / 100 by norm_num)) (by norm_num)
    (mul_pos A0 C0) ⟨low (by norm_num) Pl, high (by norm_num) Ph⟩
  have pr' : K (prF m X Y) (√(A2 * C2)) (453 / 100) := pr.mono (by norm_num)
  -- the quotients under the two other roots
  have quot : ∀ {w z : Binary64} {u v : ℝ}, K w u (302 / 100) → K z v (302 / 100) →
      1 / 2 ^ 53 ≤ u → u ≤ 2 ^ 503 → 1 / 2 ^ 53 ≤ v → v ≤ 2 ^ 503 →
      K (ExecFloat.Binary.sqrt (ExecFloat.Binary.div w z m) m) (√(u / v)) (453 / 100) ∧
        √(u / v) ≤ 2 ^ 280 := by
    intro w z u v hw hz ul uh vl vh
    have u0' : 0 < u := lt_of_lt_of_le (by positivity) ul
    have v0 : 0 < v := lt_of_lt_of_le (by positivity) vl
    have dl : 1 / 2 ^ 556 ≤ u / v := by
      rw [le_div_iff₀ v0]
      refine le_trans ?_ ul
      refine (mul_le_mul_of_nonneg_left vh (by positivity)).trans (le_of_eq ?_)
      rw [show (556 : ℕ) = 53 + 503 by norm_num, pow_add]
      field_simp
    have dh : u / v ≤ 2 ^ 556 := by
      rw [div_le_iff₀ v0]
      refine uh.trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left vl (by positivity))
      rw [show (556 : ℕ) = 503 + 53 by norm_num, pow_add]
      field_simp
    have d := K.div m hw hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) v0
      ⟨low (by norm_num) dl, high (by norm_num) dh⟩
    have sl : 1 / 2 ^ 278 ≤ √(u / v) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ dl)
      rw [div_pow, one_pow, ← pow_mul]
    have sh : √(u / v) ≤ 2 ^ 280 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, dh.trans ?_⟩
      rw [← pow_mul]
      exact pow_le (by norm_num)
    have r := K.sqrt m (d.mono (show (_ : ℝ) ≤ 705 / 100 by norm_num)) (by norm_num)
      (div_pos u0' v0) ⟨low (by norm_num) sl, high (by norm_num) sh⟩
    exact ⟨r.mono (by norm_num), sh⟩
  obtain ⟨q1, b1⟩ := quot a c al ah (le_trans (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) cl) ch
  obtain ⟨q2, b2⟩ := quot c a (le_trans (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) cl) ch al ah
  -- the parts of `parts_rt`
  have eA : rt (1 - val X) (val Y) = √A2 := by rw [hrt, hA]
  have eC : rt (1 + val X) (val Y) = √C2 := by rw [hrt, hC]
  have eP : √A2 * √C2 = √(A2 * C2) := (Real.sqrt_mul A0.le _).symm
  have eq1 : √A2 / √C2 = √(A2 / C2) := (Real.sqrt_div A0.le _).symm
  have eq2 : √C2 / √A2 = √(C2 / A2) := (Real.sqrt_div C0.le _).symm
  have parts := parts_rt (x := val X) (y := val Y) px py.le
    (by rw [eA]; exact Real.sqrt_pos.2 A0) (by rw [eC]; exact Real.sqrt_pos.2 C0)
  -- `T`
  have two : 2 ≤ √(A2 / C2) + √(C2 / A2) := by
    rw [← eq1, ← eq2]
    have x0 := Real.sqrt_pos.2 A0
    have y0 := Real.sqrt_pos.2 C0
    rw [div_add_div _ _ y0.ne' x0.ne', le_div_iff₀ (mul_pos y0 x0)]
    nlinarith only [sq_nonneg (√A2 - √C2)]
  have sum280 : √(A2 / C2) + √(C2 / A2) ≤ 2 ^ 281 := by
    rw [show (281 : ℕ) = 280 + 1 by norm_num, pow_succ, mul_two]
    exact add_le_add b1 b2
  have sm := K.add m q1 q2 (by norm_num)
    ⟨low (show 0 ≤ 990 by norm_num) (by rw [pow_zero, div_one]; linarith only [two]),
      high (by norm_num) sum280⟩
  have sm' : K _ (√(A2 / C2) + √(C2 / A2)) (554 / 100) := sm.mono (by norm_num)
  have hf := K.half m sm' (by norm_num) half_spec.1 half_spec.2
    (low (show 0 ≤ 990 by norm_num) (by rw [pow_zero, div_one]; linarith only [two]))
    (high (by norm_num) sum280)
  have half1 : 1 ≤ (√(A2 / C2) + √(C2 / A2)) * (1 / 2) := by linarith only [two]
  have half2 : (√(A2 / C2) + √(C2 / A2)) * (1 / 2) ≤ 2 ^ 281 := by
    linarith only [sum280, two]
  have t := K.mul m (K.of_val hY py.le) hf le_rfl (by norm_num) (by norm_num) (by norm_num)
    ⟨ly.trans (le_mul_of_one_le_right py.le half1), by
      refine (mul_le_mul by' half2 (le_trans zero_le_one half1) (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le (by norm_num)⟩
  have T : K (tF m X Y) (tR (√A2) (√C2) (val Y)) (66 / 10) := by
    have e : tR (√A2) (√C2) (val Y) = val Y * ((√(A2 / C2) + √(C2 / A2)) * (1 / 2)) := by
      unfold tR; rw [eq1, eq2]; ring
    rw [e]
    exact t.mono (by norm_num)
  -- `M`
  have M : K (mmF m X Y) (mR (√A2) (√C2) (val Y)) (66 / 10) := by
    have yP : val Y ≤ √(A2 * C2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]; exact mul_le_mul ya yc py.le A0.le
    have e : mR (√A2) (√C2) (val Y) =
        (√(A2 * C2) + val Y * (val Y / √(A2 * C2))) * (1 / 2) := by
      unfold mR; rw [eP]; ring
    rw [e]
    have P0 : 0 < √(A2 * C2) := Real.sqrt_pos.2 (mul_pos A0 C0)
    exact mm_spec hY ly by' pr' yP Pl Ph
  unfold nearN nearS
  rw [parts.1, parts.2, eA, eC]
  by_cases h : 1 < val X
  · rw [ite_eq_left ((lt_one hX).2 h), ite_eq_left ((lt_one hX).2 h), ite_eq_left h, ite_eq_left h]
    exact ⟨T, M⟩
  · have h' : ¬ one < X := fun c => h ((lt_one hX).1 c)
    rw [ite_eq_right h', ite_eq_right h', ite_eq_right h, ite_eq_right h]
    exact ⟨M, T⟩

end Mathri.Complex.Asin.F64.AnyMode
