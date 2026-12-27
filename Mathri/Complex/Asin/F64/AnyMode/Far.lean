/-
The far kernel of the directed modes: from `2^500` up, `N = Y` and
`arsinh S = 601 log 2 + log(|z|^2 2^-1200)/2`, both within 4 units (`far_spec`).
-/
module

public import Mathri.Complex.Asin.F64.AnyMode.Red
import Mathri.Log.F64.AnyMode.NoFma.Inst
import Mathri.Real.Exp2
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Exact
import Mathri.F64.Ziv
import Mathri.F64.EFT
import Mathri.Complex.Asin.F64.Core
import Mathri.Complex.Sqrt.Real

@[expose] public section

namespace Mathri.Complex.Asin.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val ulp)
open Hypot (norm)
open Mathri.Complex (asN asS)

noncomputable abbrev sc : Binary64 := ExecFloat.Binary.ofNatBits 0x1a70000000000000
noncomputable abbrev l2 : Binary64 := ExecFloat.Binary.ofNatBits 0x407a094da44cb901

section
variable (m : Mode) (X Y : Binary64)

noncomputable def rF : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul X sc m) (ExecFloat.Binary.mul X sc m) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul Y sc m) (ExecFloat.Binary.mul Y sc m) m) m
noncomputable def farS : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (logFn.runM m (rF m X Y)) half m) l2 m

theorem farE_evalM : farE.evalM m pool0 (.cons Y (.cons X .nil)) = (Y, farS m X Y, ()) := by
  simp only [farE, pairE, Exp.evalM, Env.get, call1_evalM]
  rfl

end

private theorem sc_spec : Fin64 sc ∧ val sc = 1 / 2 ^ 600 := by
  have := F64.of_decodes (w := 0x1a70000000000000) (q := 1 / 2 ^ 600) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by push_cast; norm_num)⟩

private theorem l2_spec : Fin64 l2 ∧ |val l2 - 601 * Real.log 2| ≤ 1 / 2 ^ 45 ∧
    val l2 ≤ 417 := by
  have := F64.of_decodes (w := 0x407a094da44cb901) (q := 7328578468100353 / 2 ^ 44)
    (by decide +kernel)
  have h := Mathri.Real.ln2_mem
  refine ⟨this.1, ?_, ?_⟩
  · rw [this.2]
    unfold Mathri.Real.ln2Lo Mathri.Real.ln2Hi at h
    push_cast at h ⊢
    rw [abs_le]
    constructor <;> linarith only [h.1, h.2]
  · rw [this.2]; push_cast; norm_num

variable {m : Mode} {X Y : Binary64}

private theorem pl {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

private theorem ipl {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pl h)

private theorem top {z : ℝ} (h : |z| ≤ 2 ^ 1010) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_trans (pl (by norm_num)) big_le)

private theorem ud_eq : ud = 1 / 2 ^ 52 := by
  unfold ud
  rw [show (-52 : ℤ) = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]

private theorem u2 : 2 * F64.u = 1 / 2 ^ 52 := by
  unfold F64.u
  rw [show (-53 : ℤ) = -(53 : ℕ) by norm_num, zpow_neg, zpow_natCast,
    show (2 : ℝ) ^ 53 = 2 * 2 ^ 52 from pow_succ' 2 52, mul_inv, one_div, ← mul_assoc,
    mul_inv_cancel₀ (two_ne_zero), one_mul]

private theorem eta2 : 2 * F64.η = 1 / 2 ^ 1074 := by
  unfold F64.η
  rw [show (-1075 : ℤ) = -(1075 : ℕ) by norm_num, zpow_neg, zpow_natCast,
    show (2 : ℝ) ^ 1075 = 2 * 2 ^ 1074 from pow_succ' 2 1074, mul_inv, one_div, ← mul_assoc,
    mul_inv_cancel₀ (two_ne_zero), one_mul]

/-- A part scaled by `2^-600` and squared. -/
private theorem sq_spec (hX : Fin64 X) (px : 0 ≤ val X) (bx : val X ≤ 2 ^ 1024) :
    ∃ s, s = ExecFloat.Binary.mul (ExecFloat.Binary.mul X sc m)
        (ExecFloat.Binary.mul X sc m) m ∧ Fin64 s ∧ |val s| ≤ 2 ^ 1000 ∧
      |val s - (val X / 2 ^ 600) ^ 2| ≤
        (val X / 2 ^ 600) ^ 2 / 2 ^ 48 + 1 / 2 ^ 500 := by
  have o := sc_spec
  have e1 : val X * val sc = val X / 2 ^ 600 := by rw [o.2, mul_one_div]
  have z0 : 0 ≤ val X / 2 ^ 600 := div_nonneg px (by positivity)
  have zh : val X / 2 ^ 600 ≤ 2 ^ 424 := by
    rw [div_le_iff₀ (by positivity), ← pow_add]; exact bx
  obtain ⟨f, e⟩ := F64.mulM_err m hX o.1 (top (by
    rw [e1, abs_of_nonneg z0]; exact zh.trans (pl (by norm_num))))
  rw [e1, abs_of_nonneg z0, u2, eta2] at e
  generalize hz : val X / 2 ^ 600 = z at *
  generalize ExecFloat.Binary.mul X sc m = w at *
  have d : |val w - z| ≤ z / 2 ^ 52 + 1 / 2 ^ 1074 := by
    refine e.trans (le_of_eq (by ring))
  have wb : |val w| ≤ z * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 := by
    have h := abs_sub_abs_le_abs_sub (val w) z
    rw [abs_of_nonneg z0] at h
    have : z * (1 + 1 / 2 ^ 52) = z + z / 2 ^ 52 := by ring
    linarith only [h, d, this]
  have tiny : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have wb2 : |val w| ≤ 2 ^ 425 := by
    refine wb.trans ?_
    have a : z * (1 + 1 / 2 ^ 52) ≤ 2 ^ 424 * (3 / 2) :=
      mul_le_mul zh (by norm_num) (by positivity) (by positivity)
    have b : (1 : ℝ) ≤ 2 ^ 423 := one_le_pow₀ (by norm_num)
    have c : (2 : ℝ) ^ 425 = 2 ^ 423 * 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    have c' : (2 : ℝ) ^ 424 = 2 ^ 423 * 2 := pow_succ 2 423
    rw [c]; rw [c'] at a
    generalize (2 : ℝ) ^ 423 = k at *
    linarith only [a, b, tiny]
  have ww : |val w * val w| ≤ 2 ^ 850 := by
    rw [abs_mul, show (850 : ℕ) = 425 + 425 by norm_num, pow_add]
    exact mul_le_mul wb2 wb2 (abs_nonneg _) (by positivity)
  obtain ⟨fs, es⟩ := F64.mulM_err m f f (top (ww.trans (pl (by norm_num))))
  rw [u2, eta2] at es
  refine ⟨_, rfl, fs, ?_, ?_⟩
  all_goals generalize ExecFloat.Binary.mul w w m = s at *
  · have h := abs_sub_abs_le_abs_sub (val s) (val w * val w)
    have a : 1 / 2 ^ 52 * |val w * val w| ≤ |val w * val w| :=
      mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
    have d : (2 : ℝ) ^ 850 * 2 ≤ 2 ^ 1000 := by
      rw [← pow_succ]; exact pl (by norm_num)
    have d0 : (1 : ℝ) / 2 ^ 1074 ≤ 2 ^ 850 := tiny.trans (one_le_pow₀ (by norm_num))
    linarith only [h, es, a, ww, d0, d]
  · -- the error
    have z2 : (0 : ℝ) ≤ z ^ 2 := sq_nonneg _
    have dz : |val w - z| * |val w + z| ≤ (z / 2 ^ 52 + 1 / 2 ^ 1074) * (z * 3 + 1 / 2 ^ 1074) := by
      refine mul_le_mul d ?_ (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg z0]
      have : z * (1 + 1 / 2 ^ 52) + z ≤ z * 3 := by
        have : z * (1 + 1 / 2 ^ 52) ≤ z * 2 := mul_le_mul_of_nonneg_left (by norm_num) z0
        linarith only [this]
      linarith only [this, wb]
    have small : (z / 2 ^ 52 + 1 / 2 ^ 1074) * (z * 3 + 1 / 2 ^ 1074) ≤
        z ^ 2 / 2 ^ 50 + 1 / 2 ^ 600 := by
      have e : (z / 2 ^ 52 + 1 / 2 ^ 1074) * (z * 3 + 1 / 2 ^ 1074) =
          3 / 4 * (z ^ 2 / 2 ^ 50) + (z * (1 / 2 ^ 1074) * (3 + 1 / 2 ^ 52) +
            1 / 2 ^ 1074 * (1 / 2 ^ 1074)) := by ring
      have t1 : z * (1 / 2 ^ 1074) * (3 + 1 / 2 ^ 52) ≤ 2 ^ 424 * (1 / 2 ^ 1074) * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_right zh (by positivity)) (by norm_num)
          (by positivity) (by positivity)
      have t2 : (1 : ℝ) / 2 ^ 1074 * (1 / 2 ^ 1074) ≤ 1 / 2 ^ 601 :=
        (mul_le_of_le_one_left (by positivity) tiny).trans (ipl (by norm_num))
      have t3 : (2 : ℝ) ^ 424 * (1 / 2 ^ 1074) * 4 ≤ 1 / 2 ^ 601 := by
        have : (2 : ℝ) ^ 424 * (1 / 2 ^ 1074) * 4 = 1 / 2 ^ 648 := by
          rw [show (1074 : ℕ) = 424 + 2 + 648 by norm_num, pow_add, pow_add,
            show (4 : ℝ) = 2 ^ 2 by norm_num]
          field_simp
        rw [this]; exact ipl (by norm_num)
      have t4 : (1 : ℝ) / 2 ^ 601 + 1 / 2 ^ 601 = 1 / 2 ^ 600 := by
        rw [pow_succ (2 : ℝ) 600]; ring
      have q : 0 ≤ z ^ 2 / 2 ^ 50 := by positivity
      rw [e]
      linarith only [t1, t2, t3, t4, q]
    have a : |val w * val w - z ^ 2| ≤ z ^ 2 / 2 ^ 50 + 1 / 2 ^ 600 := by
      rw [show val w * val w - z ^ 2 = (val w - z) * (val w + z) by ring, abs_mul]
      exact dz.trans small
    have b : |val s - val w * val w| ≤ z ^ 2 / 2 ^ 50 + 1 / 2 ^ 600 := by
      refine es.trans ?_
      have h1 : |val w * val w| ≤ z ^ 2 * 2 + 1 / 2 ^ 600 * 2 := by
        have h2 := abs_sub_abs_le_abs_sub (val w * val w) (z ^ 2)
        rw [abs_of_nonneg z2] at h2
        have h3 : z ^ 2 / 2 ^ 50 ≤ z ^ 2 := div_le_self z2 (one_le_pow₀ (by norm_num))
        have h4 : (0 : ℝ) ≤ 1 / 2 ^ 600 := by positivity
        linarith only [h2, a, h3, h4]
      have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
      have e1 : 1 / 2 ^ 52 * (z ^ 2 * 2 + 1 / 2 ^ 600 * 2) =
          1 / 2 * (z ^ 2 / 2 ^ 50) + 1 / 2 ^ 600 * (1 / 2 ^ 51) := by ring
      have h6 : (1 : ℝ) / 2 ^ 600 * (1 / 2 ^ 51) ≤ 1 / 2 ^ 601 := by
        rw [one_div_mul_one_div, ← pow_add]; exact ipl (by norm_num)
      have h7 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 601 := ipl (by norm_num)
      have t4 : (1 : ℝ) / 2 ^ 601 + 1 / 2 ^ 601 = 1 / 2 ^ 600 := by
        rw [pow_succ (2 : ℝ) 600]; ring
      have q : 0 ≤ z ^ 2 / 2 ^ 50 := by positivity
      rw [e1] at h5
      linarith only [h5, h6, h7, t4, q]
    have h := abs_sub_le (val s) (val w * val w) (z ^ 2)
    have c : z ^ 2 / 2 ^ 50 + z ^ 2 / 2 ^ 50 ≤ z ^ 2 / 2 ^ 48 := by
      have : (0 : ℝ) ≤ z ^ 2 := sq_nonneg _
      linarith only [this]
    have d : (1 : ℝ) / 2 ^ 600 + 1 / 2 ^ 600 ≤ 1 / 2 ^ 500 := by
      have h1 := ipl (show 501 ≤ 600 by norm_num)
      have h2 : (1 : ℝ) / 2 ^ 501 + 1 / 2 ^ 501 = 1 / 2 ^ 500 := by
        rw [pow_succ (2 : ℝ) 500]; ring
      exact (add_le_add h1 h1).trans_eq h2
    linarith only [h, a, b, c, d]

/-- A faithful logarithm below 600 is within `2^-43`. -/
private theorem ulp_600 {v : ℝ} (h : |v| ≤ 600) : ulp v ≤ 1 / 2 ^ 43 := by
  by_cases hv : v = 0
  · subst hv
    have : ulp (0 : ℝ) = 1 / 2 ^ 1074 := by
      unfold F64.ulp
      rw [Formats.BinaryInterchange.Model.ulpAt_zero, F64.fmt_minSub, F64.bpow_two]
      norm_num
    rw [this]
    exact ipl (by norm_num)
  · have := F64.ulp_le_of_lt hv (E := 10) (by norm_num) (h.trans_lt (by norm_num))
    exact this.trans (le_of_eq (by norm_num))

/-- `log(1 + e)` for a tiny `e`. -/
private theorem log_near {r h : ℝ} (h0 : 0 < h) (d : |r - h| ≤ h / 2 ^ 46) :
    0 < r ∧ |Real.log r - Real.log h| ≤ 1 / 2 ^ 45 := by
  have q : h / 2 ^ 46 ≤ h / 2 := div_le_div_of_nonneg_left h0.le (by norm_num) (by norm_num)
  have d' := abs_le.1 d
  have r0 : 0 < r := by linarith only [d'.1, q, h0]
  refine ⟨r0, ?_⟩
  have lo : h / 2 ≤ r := by linarith only [d'.1, q]
  have up := Real.log_le_sub_one_of_pos (div_pos r0 h0)
  have dn := Real.log_le_sub_one_of_pos (div_pos h0 r0)
  rw [Real.log_div r0.ne' h0.ne'] at up
  rw [Real.log_div h0.ne' r0.ne'] at dn
  have a : r / h - 1 ≤ 1 / 2 ^ 45 := by
    rw [div_sub_one h0.ne', div_le_iff₀ h0]
    have e : 1 / 2 ^ 45 * h = 2 * (h / 2 ^ 46) := by ring
    have : 0 ≤ h / 2 ^ 46 := by positivity
    linarith only [d'.2, e, this]
  have b : h / r - 1 ≤ 1 / 2 ^ 45 := by
    rw [div_sub_one r0.ne', div_le_iff₀ r0]
    have e : 1 / 2 ^ 45 * (h / 2) = h / 2 ^ 46 := by ring
    have : 1 / 2 ^ 45 * (h / 2) ≤ 1 / 2 ^ 45 * r := mul_le_mul_of_nonneg_left lo (by positivity)
    linarith only [d'.1, e, this]
  rw [abs_le]
  constructor <;> linarith only [up, dn, a, b]

/-- **The far kernel.** -/
theorem far_spec (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hX : Fin64 X) (px : 0 ≤ val X)
    (hY : Fin64 Y) (ly : 1 / 2 ^ 990 ≤ val Y) (far : 2 ^ 500 ≤ val X ∨ 2 ^ 500 ≤ val Y) :
    K Y (asN (val X) (val Y)) (66 / 10) ∧
      K (farS m X Y) (Real.arsinh (asS (val X) (val Y))) 4 := by
  have u0 := ud_pos
  have py : 0 < val Y := lt_of_lt_of_le (by positivity) ly
  have fm : F64.fmax ≤ 2 ^ 1024 := by
    unfold F64.fmax
    rw [show (971 : ℤ) = (971 : ℕ) by norm_num, zpow_natCast,
      show (1024 : ℕ) = 53 + 971 by norm_num, pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have bx : val X ≤ 2 ^ 1024 := (le_abs_self _).trans ((F64.abs_val_le_fmax hX).trans fm)
  have by' : val Y ≤ 2 ^ 1024 := (le_abs_self _).trans ((F64.abs_val_le_fmax hY).trans fm)
  have hh : 2 ^ 500 ≤ norm (val X) (val Y) := by
    rcases far with c | c
    · exact c.trans ((le_abs_self _).trans (abs_le_norm _ _))
    · exact c.trans ((le_abs_self _).trans (abs_le_norm' _ _))
  have h0 : 0 < norm (val X) (val Y) := lt_of_lt_of_le (by positivity) hh
  have four : (4 : ℝ) ≤ norm (val X) (val Y) := by
    refine le_trans ?_ hh
    exact le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pl (by norm_num))
  -- `N = Y`
  have kN : K Y (asN (val X) (val Y)) (66 / 10) := by
    have lo := Mathri.Complex.Asin.le_asN (x := val X) py.le
    have hi := Mathri.Complex.Asin.asN_far (x := val X) py.le four
    have N0 : 0 ≤ asN (val X) (val Y) := py.le.trans lo
    refine ⟨hY, ?_, N0⟩
    have q : 4 / norm (val X) (val Y) ≤ ud := by
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hh).trans ?_
      rw [ud_eq, show (4 : ℝ) = 2 ^ 2 by norm_num,
        show (500 : ℕ) = 2 + 498 by norm_num, pow_add, div_mul_eq_div_div,
        div_self (by positivity)]
      exact ipl (by norm_num)
    have d : val Y * (4 / norm (val X) (val Y)) ≤ ud * asN (val X) (val Y) := by
      rw [mul_comm ud]
      exact mul_le_mul lo q (div_nonneg (by norm_num) h0.le) N0
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 lo)]
    have e : val Y * (1 + 4 / norm (val X) (val Y)) =
        val Y + val Y * (4 / norm (val X) (val Y)) := by ring
    have c : ud * asN (val X) (val Y) ≤ 66 / 10 * (ud * asN (val X) (val Y)) :=
      le_mul_of_one_le_left (mul_nonneg u0.le N0) (by norm_num)
    linarith only [hi, e, d, c]
  refine ⟨kN, ?_⟩
  -- the squares
  obtain ⟨s1, e1, f1, b1, a1⟩ := sq_spec (m := m) hX px bx
  obtain ⟨s2, e2, f2, b2, a2⟩ := sq_spec (m := m) hY py.le by'
  obtain ⟨H, hH⟩ : ∃ H, H = (val X / 2 ^ 600) ^ 2 + (val Y / 2 ^ 600) ^ 2 := ⟨_, rfl⟩
  have nsq : norm (val X) (val Y) ^ 2 = val X ^ 2 + val Y ^ 2 := norm_sq _ _
  have eH : norm (val X) (val Y) ^ 2 = H * 2 ^ 1200 := by
    rw [nsq, hH, div_pow, div_pow, ← pow_mul,
      show 600 * 2 = 1200 by norm_num]
    field_simp
  have Hlo : 1 / 2 ^ 200 ≤ H := by
    have a := pow_le_pow_left₀ (by positivity) hh 2
    rw [eH, ← pow_mul, show 500 * 2 = 1000 by norm_num] at a
    rw [div_le_iff₀ (by positivity)]
    have c : (2 : ℝ) ^ 1200 = 2 ^ 1000 * 2 ^ 200 := by rw [← pow_add]
    rw [c, show H * (2 ^ 1000 * 2 ^ 200) = 2 ^ 1000 * (H * 2 ^ 200) by ring] at a
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (by positivity)
  have Hhi : H ≤ 2 ^ 849 := by
    have sq : ∀ z : ℝ, 0 ≤ z → z ≤ 2 ^ 1024 → (z / 2 ^ 600) ^ 2 ≤ 2 ^ 848 := fun z z0 zh => by
      have a : z / 2 ^ 600 ≤ 2 ^ 424 := by
        rw [div_le_iff₀ (by positivity), ← pow_add]; exact zh
      refine (pow_le_pow_left₀ (div_nonneg z0 (by positivity)) a 2).trans (le_of_eq ?_)
      rw [← pow_mul]
    rw [hH]
    refine (add_le_add (sq _ px bx) (sq _ py.le by')).trans (le_of_eq ?_)
    rw [show (849 : ℕ) = 848 + 1 by norm_num, pow_succ (2 : ℝ) 848]; ring
  have H0 : 0 < H := lt_of_lt_of_le (by positivity) Hlo
  obtain ⟨fr, er⟩ := F64.addM_err m f1 f2 (top ((abs_add_le _ _).trans
    ((add_le_add b1 b2).trans (by
      rw [← mul_two, ← pow_succ]; exact pl (by norm_num)))))
  rw [u2, eta2] at er
  have dr : |val (rF m X Y) - H| ≤ H / 2 ^ 46 := by
    have hr : rF m X Y = ExecFloat.Binary.add s1 s2 m := by rw [e1, e2]; rfl
    rw [hr]
    generalize val s1 = v1 at *
    generalize val s2 = v2 at *
    generalize val (ExecFloat.Binary.add s1 s2 m) = r at *
    have tiny : (1 : ℝ) / 2 ^ 500 ≤ H / 2 ^ 300 := by
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right Hlo (by positivity))
      rw [div_div, ← pow_add]
    have d : |v1 + v2 - H| ≤ H / 2 ^ 48 + 2 * (H / 2 ^ 300) := by
      have e : v1 + v2 - H =
          (v1 - (val X / 2 ^ 600) ^ 2) + (v2 - (val Y / 2 ^ 600) ^ 2) := by rw [hH]; ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
      have e3 : H / 2 ^ 48 = (val X / 2 ^ 600) ^ 2 / 2 ^ 48 + (val Y / 2 ^ 600) ^ 2 / 2 ^ 48 := by
        rw [hH, add_div]
      linarith only [e3, tiny]
    have s0 : H / 2 ^ 300 ≤ H / 2 ^ 60 :=
      div_le_div_of_nonneg_left H0.le (by positivity) (pl (by norm_num))
    have sb : |v1 + v2| ≤ H * 2 := by
      have h1 := abs_sub_abs_le_abs_sub (v1 + v2) H
      rw [abs_of_pos H0] at h1
      have a : H / 2 ^ 48 ≤ H / 2 := div_le_div_of_nonneg_left H0.le (by norm_num) (by norm_num)
      have b : H / 2 ^ 60 ≤ H / 4 := div_le_div_of_nonneg_left H0.le (by norm_num) (by norm_num)
      linarith only [h1, d, s0, a, b]
    have re : |r - (v1 + v2)| ≤ H / 2 ^ 51 + H / 2 ^ 300 := by
      refine er.trans (add_le_add ?_ ((ipl (show 500 ≤ 1074 by norm_num)).trans tiny))
      refine (mul_le_mul_of_nonneg_left sb (by positivity)).trans (le_of_eq (by ring))
    have t := abs_sub_le r (v1 + v2) H
    have e48 : H / 2 ^ 48 = 4 * (H / 2 ^ 50) := by ring
    have e51 : H / 2 ^ 51 = H / 2 ^ 50 / 2 := by ring
    have e46 : H / 2 ^ 46 = 16 * (H / 2 ^ 50) := by ring
    have s1' : H / 2 ^ 60 ≤ H / 2 ^ 50 :=
      div_le_div_of_nonneg_left H0.le (by positivity) (pl (by norm_num))
    have q : 0 ≤ H / 2 ^ 50 := by positivity
    linarith only [t, re, d, s0, s1', q, e48, e51, e46]
  have fr' : Fin64 (rF m X Y) := by
    have hr : rF m X Y = ExecFloat.Binary.add s1 s2 m := by rw [e1, e2]; rfl
    rw [hr]; exact fr
  obtain ⟨r0, dl⟩ := log_near H0 dr
  have any := Mathri.Log.F64.AnyMode.NoFma.Inst.any_spec "mathri_casin_log" hm
  obtain ⟨fL, eL⟩ := any.1 _ fr' r0
  rw [zpow_zero, one_mul] at eL
  have eF : (Mathri.Log.F64.AnyMode.NoFma.Inst.any "mathri_casin_log").runM m (rF m X Y) =
      logFn.runM m (rF m X Y) := rfl
  rw [eF] at eL fL
  -- the sizes of the logarithms
  have l2n := Real.log_two_gt_d9
  have l2m := Real.log_two_lt_d9
  have lH1 : -139 ≤ Real.log H := by
    have a := Real.log_le_log (by positivity) Hlo
    rw [one_div, Real.log_inv, Real.log_pow] at a
    push_cast at a
    linarith only [a, l2m]
  have lH2 : Real.log H ≤ 589 := by
    have a := Real.log_le_log H0 Hhi
    rw [Real.log_pow] at a
    push_cast at a
    linarith only [a, l2m]
  have dl1 : |Real.log (val (rF m X Y)) - Real.log H| ≤ 1 := by
    refine dl.trans ?_
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have lr : |Real.log (val (rF m X Y))| ≤ 600 := by
    have a := abs_le.1 dl1
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, lH1, lH2]
  have eL' := eL.trans (ulp_600 lr)
  generalize Real.log (val (rF m X Y)) = lg at *
  have hS : farS m X Y = ExecFloat.Binary.add
      (ExecFloat.Binary.mul (logFn.runM m (rF m X Y)) half m) l2 m := rfl
  rw [hS]
  generalize logFn.runM m (rF m X Y) = L at *
  have hf : Fin64 half ∧ val half = 1 / 2 := by
    have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have l2s := l2_spec
  have Lb : |val L| ≤ 601 := by
    have a := abs_sub_abs_le_abs_sub (val L) lg
    have b : (1 : ℝ) / 2 ^ 43 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith only [a, eL', lr, b]
  have eLf : val L * val half = val L / 2 := by rw [hf.2]; ring
  have Lh : |val L / 2| ≤ 301 := by
    rw [abs_div, abs_two]; linarith only [Lb]
  obtain ⟨ft, et⟩ := F64.mulM_err m fL hf.1 (top (by
    rw [eLf]; exact Lh.trans (le_trans (by norm_num : (301 : ℝ) ≤ 2 ^ 9) (pl (by norm_num)))))
  rw [eLf, u2, eta2] at et
  generalize ExecFloat.Binary.mul L half m = t at *
  have et' : |val t - val L / 2| ≤ ud * 301 + 1 / 2 ^ 1074 := by
    rw [ud_eq]
    exact et.trans (add_le_add (mul_le_mul_of_nonneg_left Lh (by positivity)) le_rfl)
  -- the value
  obtain ⟨v, hv⟩ : ∃ v, v = Real.arsinh (asS (val X) (val Y)) := ⟨_, rfl⟩
  rw [← hv]
  have vl : |v - (601 * Real.log 2 + Real.log H / 2)| ≤ 1 / 2 ^ 498 ∧ 346 ≤ v := by
    have S := Mathri.Complex.Asin.asS_far (x := val X) py.le
    have S0 := Mathri.Complex.asS_nonneg (val X) (val Y)
    generalize asS (val X) (val Y) = S' at *
    generalize hn : norm (val X) (val Y) = h at *
    have h1 : (1 : ℝ) ≤ h := le_trans (by norm_num) four
    have h2 : h ^ 2 / 2 ≤ S' ^ 2 := by
      have : 16 ≤ h ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) four 2
        linarith only [this]
      linarith only [S.1, this]
    have Sh : h / 2 ≤ S' := by
      refine le_of_sq_le_sq ?_ S0
      have e : (h / 2) ^ 2 = h ^ 2 / 4 := by ring
      have : 0 ≤ h ^ 2 := sq_nonneg _
      linarith only [e, h2, this]
    have S499 : 2 ^ 499 ≤ S' := by
      refine le_trans ?_ Sh
      rw [le_div_iff₀ (by norm_num), ← pow_succ]
      exact hh
    have S1 : 1 ≤ S' := le_trans (one_le_pow₀ (by norm_num)) S499
    have Sp : 0 < S' := lt_of_lt_of_le one_pos S1
    obtain ⟨a1, a2⟩ := Mathri.Complex.Asin.arsinh_far S1
    have i1 : 1 / S' ≤ 1 / 2 ^ 499 := one_div_le_one_div_of_le (by positivity) S499
    have lS : |Real.log (S' ^ 2) - Real.log (h ^ 2)| ≤ 1 / 2 ^ 900 := by
      have h2p : 0 < h ^ 2 := pow_pos h0 2
      have S2p : 0 < S' ^ 2 := pow_pos Sp 2
      have up := Real.log_le_log S2p S.2
      have dn := Real.log_le_sub_one_of_pos (div_pos h2p S2p)
      rw [Real.log_div h2p.ne' S2p.ne'] at dn
      have b : h ^ 2 / S' ^ 2 - 1 ≤ 1 / 2 ^ 900 := by
        rw [div_sub_one S2p.ne', div_le_iff₀ S2p]
        have c : (1 : ℝ) ≤ 1 / 2 ^ 900 * S' ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) S499 2
          rw [← pow_mul] at this
          rw [one_div_mul_eq_div, one_le_div (by positivity)]
          exact (pl (show 900 ≤ 499 * 2 by norm_num)).trans this
        linarith only [S.1, c]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 up)]
      exact dn.trans b
    have e2 : Real.log (S' ^ 2) = 2 * Real.log S' := by rw [Real.log_pow]; norm_num
    have eh : Real.log (h ^ 2) = Real.log H + 1200 * Real.log 2 := by
      rw [eH, Real.log_mul H0.ne' (by positivity), Real.log_pow]; norm_num
    have e2S : Real.log (2 * S') = Real.log 2 + Real.log S' :=
      Real.log_mul two_ne_zero Sp.ne'
    rw [e2, eh] at lS
    rw [e2S, ← hv] at a1 a2
    have lS' := abs_le.1 lS
    have small : 1 / 2 ^ 900 + 1 / 2 ^ 499 ≤ (1 : ℝ) / 2 ^ 498 := by
      have a := ipl (show 499 ≤ 900 by norm_num)
      have b : (1 : ℝ) / 2 ^ 499 + 1 / 2 ^ 499 = 1 / 2 ^ 498 := by
        rw [pow_succ (2 : ℝ) 498]; ring
      exact (add_le_add a le_rfl).trans_eq b
    have q9 : (0 : ℝ) ≤ 1 / 2 ^ 900 := by positivity
    have q4 : (0 : ℝ) ≤ 1 / 2 ^ 499 := by positivity
    constructor
    · rw [abs_le]
      constructor <;> linarith only [lS'.1, lS'.2, a1, a2, i1, small, q9, q4]
    · have a := Real.log_le_log (by positivity) S499
      rw [Real.log_pow] at a
      push_cast at a
      linarith only [a, a1, l2n]
  obtain ⟨vl, v346⟩ := vl
  have v0 : 0 ≤ v := le_trans (by norm_num) v346
  have c5 : (1 : ℝ) / 2 ^ 498 ≤ 1 / 2 ^ 60 := ipl (by norm_num)
  have l2b := abs_le.1 l2s.2.1
  have vlb := abs_le.1 (vl.trans c5)
  have dlb := abs_le.1 dl
  have eLb := abs_le.1 eL'
  have etb := abs_le.1 et'
  have tiny : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 60 := ipl (by norm_num)
  have udv : ud = 1 / 2 ^ 52 := ud_eq
  have z : |val t + val l2 - v| ≤ ud * 301 + 1 / 2 ^ 43 + 1 / 2 ^ 58 := by
    have k : (1 : ℝ) / 2 ^ 43 / 2 + 1 / 2 ^ 45 / 2 + 1 / 2 ^ 45 + 1 / 2 ^ 60 + 1 / 2 ^ 60 ≤
        1 / 2 ^ 43 + 1 / 2 ^ 58 := by norm_num
    rw [abs_le]
    constructor <;> linarith only [l2b.1, l2b.2, vlb.1, vlb.2, dlb.1, dlb.2, eLb.1, eLb.2,
      etb.1, etb.2, tiny, k]
  have vub : v ≤ 720 := by
    have a : Real.log H / 2 ≤ 295 := by linarith only [lH2]
    have b : (1 : ℝ) / 2 ^ 60 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith only [vlb.2, a, b, l2m]
  have z1 : ud * 301 + 1 / 2 ^ 43 + 1 / 2 ^ 58 ≤ 1 := by rw [udv]; norm_num
  have sb : |val t + val l2| ≤ v + 1 := by
    have a := abs_le.1 (z.trans z1)
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, v0]
  obtain ⟨fS, eS⟩ := F64.addM_err m ft l2s.1 (top (sb.trans
    (le_trans (by linarith only [vub] : v + 1 ≤ 2 ^ 10) (pl (by norm_num)))))
  rw [u2, eta2, ← udv] at eS
  refine ⟨fS, ?_, v0⟩
  generalize val (ExecFloat.Binary.add t l2 m) = w at *
  have h1 := abs_sub_le w (val t + val l2) v
  have h2 := eS.trans (add_le_add (mul_le_mul_of_nonneg_left sb u0.le) le_rfl)
  refine h1.trans ((add_le_add h2 z).trans ?_)
  have k : ud * 302 + 1 / 2 ^ 43 + 1 / 2 ^ 58 + 1 / 2 ^ 1074 ≤ ud * 1038 := by
    have k2 : (1 : ℝ) / 2 ^ 52 * 302 + 1 / 2 ^ 43 + 1 / 2 ^ 58 + 1 / 2 ^ 60 ≤
        1 / 2 ^ 52 * 1038 := by norm_num
    rw [udv]
    linarith only [k2, tiny]
  have a := mul_le_mul_of_nonneg_left v346 u0.le
  have b : 0 ≤ ud * v := mul_nonneg u0.le v0
  have e1 : ud * (v + 1) + 1 / 2 ^ 1074 + (ud * 301 + 1 / 2 ^ 43 + 1 / 2 ^ 58) =
      ud * v + (ud * 302 + 1 / 2 ^ 43 + 1 / 2 ^ 58 + 1 / 2 ^ 1074) := by ring
  rw [e1]
  linarith only [k, a, b, u0]

end Mathri.Complex.Asin.F64.AnyMode
