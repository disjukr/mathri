/-
The doubles `c`, `m`, `w` of the S row against the real numbers (`ldC_ok`, `ldM_ok`, `ldW_ok`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowD
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {a c as cs : Binary64} {x y r ds : Pair} {X D D1 s : ℝ}

/-- `1/a`. -/
theorem inv_ok (fa : Fin64 a) (a0 : 8 ≤ val a) :
    Fin64 (d64 0x3ff0000000000000 / a) ∧ Re 1 (1 / 2 ^ 1075) (val (d64 0x3ff0000000000000 / a)) (1 / val a) := by
  have ap : 0 < val a := by linarith only [a0]
  have h : |1 / val a| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact (div_le_one ap).2 (by linarith only [a0])
  have q := op_quo d64_one.1 fa ap.ne' (by rw [d64_one.2]; exact h.trans (by norm_num))
  rw [d64_one.2] at q
  exact q

theorem ldC_ok (fa : Fin64 a) (fc : Fin64 c) (a0 : 8 ≤ val a) (c0 : 8 ≤ val c) :
    Fin64 (ldC a c) ∧ Re (2 + 1 / 2 ^ 48) (1 / 2 ^ 1072) (val (ldC a c)) (uc (val a) (val c)) := by
  obtain ⟨f1, e1⟩ := inv_ok fa a0
  obtain ⟨f2, e2⟩ := inv_ok fc c0
  have ap : 0 < val a := by linarith only [a0]
  have cp : 0 < val c := by linarith only [c0]
  have h := Re.add e1 e2 (by positivity) (by positivity)
  have u1 : |1 / val a + 1 / val c| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    have := one_div_le_one_div_of_le (by norm_num) a0
    have := one_div_le_one_div_of_le (by norm_num) c0
    linarith
  have t := Re.fin h (by norm_num) u1 (by norm_num) (by norm_num)
  obtain ⟨f, v, -⟩ := op_add f1 f2 t
  refine ⟨f, ?_⟩
  have er := u_eta (val (d64 0x3ff0000000000000 / a) + val (d64 0x3ff0000000000000 / c))
  rw [← v] at er
  exact (Re.rnd h er (by norm_num) (by positivity)).mono (by norm_num) (by norm_num)

theorem ldM_ok (fas : Fin64 as) (fcs : Fin64 cs) (vas : val as = val a * s) (vcs : val cs = val c * s) (s0 : 1 / 2 ^ 400 ≤ s) (a0 : 8 ≤ val a)
    (c0 : 8 ≤ val c) (a1 : val a * s ≤ 2 ^ 624) (c1 : val c * s ≤ 2 ^ 624) (hr : Dw 0 r ((val a + val c) * s)) (nr : Nm r) :
    Fin64 (ldM as cs r) ∧ |val (ldM as cs r) - um (val a) (val c)| ≤ 3015 / 1000 / 2 ^ 53 := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have ap : 0 < val a := by linarith only [a0]
  have cp : 0 < val c := by linarith only [c0]
  have as0 : 0 < val a * s := mul_pos ap sp
  have cs0 : 0 < val c * s := mul_pos cp sp
  have big : (2 : ℝ) ^ 624 ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big2 : (2 : ℝ) ^ 999 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have d0 : |val cs - val as| ≤ 2 ^ 624 := by rw [vas, vcs, abs_le]; constructor <;> linarith only [as0, cs0, a1, c1]
  obtain ⟨f1, v1, -⟩ := op_sub fcs fas (d0.trans (big.trans big2))
  have e1 := u_eta (val cs - val as)
  rw [← v1] at e1
  have h1 : Re 1 (1 / 2 ^ 1075) (val (cs - as)) (val cs - val as) := e1
  have y0 : 0 < (val a + val c) * s := by positivity
  have h2 := Re.hd hr nr
  have q := Re.div h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) y0
  have r0 := (Re.inv h2 (by norm_num) (by norm_num) y0).1
  have e : (val cs - val as) / ((val a + val c) * s) = um (val a) (val c) := by rw [vas, vcs]; unfold um; field_simp
  rw [e] at q
  obtain ⟨m0, m1⟩ := m_bd ap cp
  have um1 : |um (val a) (val c)| ≤ 1 := abs_le.2 ⟨m0.le, m1.le⟩
  have y1 : 1 / 2 ^ 400 ≤ (val a + val c) * s := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ val a + val c by linarith only [a0, c0]) sp.le
    linarith only [this, s0]
  have t1 : 2 * (1 / 2 ^ 1075) / ((val a + val c) * s) ≤ 1 / 2 ^ 600 := by
    rw [div_le_iff₀ y0]
    have := mul_le_mul_of_nonneg_left y1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 600)
    exact le_trans (by norm_num) this
  have q' := q.mono le_rfl t1
  obtain ⟨f, e2⟩ := op_quo f1 hr.fh r0.ne' (Re.fin q' (by norm_num) um1 (by norm_num) (by norm_num))
  refine ⟨f, ?_⟩
  have w := Re.rnd q' e2 (by norm_num) (by positivity)
  refine le_trans w ?_
  norm_num at um1 ⊢; linarith only [um1]

/-- The error of `w` keeps what is relative to `w` and to `c` apart: the test is on `2w² ≤ 13.9c`. -/
theorem ldW_ok (fas : Fin64 as) (fcs : Fin64 cs) (vas : val as = val a * s) (vcs : val cs = val c * s) (s0 : 1 / 2 ^ 400 ≤ s) (a0 : 8 ≤ val a)
    (c0 : 8 ≤ val c) (a1 : val a * s ≤ 2 ^ 624) (c1 : val c * s ≤ 2 ^ 624) (hx : Dw 0 x X) (nx : Nm x) (hy : Dw 0 y (1 - X)) (ny : Nm y)
    (x0 : 0 < X) (x1 : X < 1) (hds : Dw 0 ds D1) (nds : |val ds.2| ≤ |val ds.1| / 2 ^ 53 + 1 / 2 ^ 900)
        (e1 : |D1 - D * s| ≤ (1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) * s + 1 / 2 ^ 1000)
    (hD : |D| ≤ 2 ^ 601) :
    0 < val c * X + val a * (1 - X) ∧ Fin64 (ldW as cs x y ds) ∧
      |val (ldW as cs x y ds) - D / (val c * X + val a * (1 - X))| ≤
        5001 / 1000 / 2 ^ 53 * |D / (val c * X + val a * (1 - X))| + 1 / 2 ^ 100 * uc (val a) (val c) + 1 / 2 ^ 1075 := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have ap : 0 < val a := by linarith only [a0]
  have cp : 0 < val c := by linarith only [c0]
  have y0 : 0 < 1 - X := by linarith only [x1]
  have cX : 0 < val c * X := mul_pos cp x0
  have aY : 0 < val a * (1 - X) := mul_pos ap y0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = val c * X + val a * (1 - X) := ⟨_, rfl⟩
  have Y8 : 8 ≤ Y := by
    have h1 := mul_le_mul_of_nonneg_right c0 x0.le
    have h2 := mul_le_mul_of_nonneg_right a0 y0.le
    rw [hY]; linarith only [h1, h2]
  have Yp : 0 < Y := by linarith only [Y8]
  have iY : 1 / Y ≤ uc (val a) (val c) := by
    have ia : 0 < 1 / val a := by positivity
    have ic : 0 < 1 / val c := by positivity
    unfold uc
    rw [div_le_iff₀ Yp, hY, show (1 / val a + 1 / val c) * (val c * X + val a * (1 - X)) = X + (1 - X) + 1 / val a * (val c * X) + 1 / val c * (val a * (1 - X)) by
      field_simp; ring]
    have := mul_pos ia cX
    have := mul_pos ic aY
    linarith
  rw [← hY]
  refine ⟨Yp, ?_⟩
  have big1 : (2 : ℝ) ^ 624 ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big2 : (2 : ℝ) ^ 625 ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  -- one product
  have pr : ∀ {w : Binary64} {p : Pair} {A Z : ℝ}, Fin64 w → val w = A * s → 0 < A → A * s ≤ 2 ^ 624 → Dw 0 p Z → Nm p → 0 < Z → Z < 1 →
      Fin64 (w * p.1) ∧ Re (2 + 1 / 2 ^ 30) (1 / 2 ^ 1075) (val (w * p.1)) (A * s * Z) := fun {w p A Z} fw vw Ap A1 hp np Z0 Z1 => by
    have r0 : Re 0 0 (val w) (A * s) := by unfold Re; rw [vw, sub_self, abs_zero]; positivity
    have m := Re.mul r0 (Re.hd hp np) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
    rw [mul_zero, zero_mul] at m
    have As : 0 < A * s := mul_pos Ap sp
    have sz : |A * s * Z| ≤ 2 ^ 624 := by
      rw [abs_of_pos (mul_pos As Z0)]
      exact (mul_le_of_le_one_right As.le Z1.le).trans A1
    obtain ⟨f, v, -⟩ := op_mul fw hp.fh (Re.fin m (by norm_num) sz (by norm_num) big1)
    have er := u_eta (val w * val p.1)
    rw [← v] at er
    exact ⟨f, (Re.rnd m er (by norm_num) le_rfl).mono (by norm_num) (by norm_num)⟩
  obtain ⟨f1, p1⟩ := pr fcs vcs cp c1 hx nx x0 x1
  obtain ⟨f2, p2⟩ := pr fas vas ap a1 hy ny y0 (by linarith only [x0])
  have eZ : val c * s * X + val a * s * (1 - X) = Y * s := by rw [hY]; ring
  have b1 := Re.add p1 p2 (by positivity) (by positivity)
  rw [eZ] at b1
  have Zp : 0 < Y * s := mul_pos Yp sp
  have sz : |Y * s| ≤ 2 ^ 625 := by
    rw [abs_of_pos Zp, ← eZ]
    have h1 := mul_le_of_le_one_right (mul_pos cp sp).le x1.le
    have h2 := mul_le_of_le_one_right (mul_pos ap sp).le (show 1 - X ≤ 1 by linarith only [x0])
    rw [show (2 : ℝ) ^ 625 = 2 ^ 624 + 2 ^ 624 by norm_num]
    linarith only [h1, h2, a1, c1]
  obtain ⟨f3, v3, -⟩ := op_add f1 f2 (Re.fin b1 (by norm_num) sz (by norm_num) big2)
  have er := u_eta (val (cs * x.1) + val (as * y.1))
  rw [← v3] at er
  have b2 := Re.rnd b1 er (by norm_num) (by positivity)
  have Z1 : 1 / 2 ^ 397 ≤ Y * s := le_trans (by norm_num) (mul_le_mul Y8 s0 (by positivity) Yp.le)
  have b3 : Re (3 + 1 / 2 ^ 20) 0 (val (cs * x.1 + as * y.1)) (Y * s) := by
    refine le_trans b2 ?_
    rw [abs_of_pos Zp, add_zero]
    have := mul_le_mul_of_nonneg_left Z1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 90)
    have e : 2 * (1 / 2 ^ 1075 + 1 / 2 ^ 1075) + 1 / 2 ^ 1075 ≤ (1 : ℝ) / 2 ^ 90 * (1 / 2 ^ 397) := by norm_num
    have := e.trans this
    generalize 2 * (1 / 2 ^ 1075 + 1 / 2 ^ 1075) + (1 : ℝ) / 2 ^ 1075 = g at this ⊢
    norm_num at this ⊢; linarith only [this, Zp]
  -- the numerator
  have n1 : Re (1 + 1 / 2 ^ 40) (2 / 2 ^ 900) (val ds.1) D1 := by
    have e := hds.err
    rw [zero_div, zero_mul] at e
    have e' : val ds.1 + val ds.2 = D1 := by have := abs_nonpos_iff.1 e; linarith only [this]
    unfold Re
    rw [show val ds.1 - D1 = -val ds.2 by rw [← e']; ring, abs_neg, show (2 : ℝ) / 2 ^ 900 = 2 * (1 / 2 ^ 900) by ring]
    have t := abs_sub_abs_le_abs_sub (val ds.1) (val ds.1 + val ds.2)
    rw [show val ds.1 - (val ds.1 + val ds.2) = -val ds.2 by ring, abs_neg, e'] at t
    have x0 := abs_nonneg D1
    have g0 : (0 : ℝ) ≤ 1 / 2 ^ 900 := by positivity
    generalize (1 : ℝ) / 2 ^ 900 = g at *
    norm_num at nds ⊢; linarith only [nds, t, x0, g0]
  have aD : |D * s| = |D| * s := by rw [abs_mul, abs_of_pos sp]
  have n2 : Re (1 + 1 / 2 ^ 20) (9 / 8 / 2 ^ 108 * s + 3 / 2 ^ 899) (val ds.1) (D * s) := by
    have t := abs_sub_abs_le_abs_sub D1 (D * s)
    have q := (abs_sub_le (val ds.1) D1 (D * s)).trans (add_le_add n1 e1)
    refine q.trans ?_
    rw [aD] at t ⊢
    have Ds : 0 ≤ |D| * s := by positivity
    rw [show (1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) * s = 1 / 2 ^ 100 * (|D| * s) + 1 / 2 ^ 108 * s by ring] at e1 ⊢
    have t' := t.trans e1
    have z : (0 : ℝ) ≤ 1 / 2 ^ 899 := by positivity
    have zz : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 899 := by norm_num
    rw [show (3 : ℝ) / 2 ^ 899 = 3 * (1 / 2 ^ 899) by ring, show (2 : ℝ) / 2 ^ 900 = 1 / 2 ^ 899 by norm_num]
    generalize (1 : ℝ) / 2 ^ 899 = g' at *
    generalize (1 : ℝ) / 2 ^ 1000 = g at *
    norm_num at t' ⊢; linarith only [t', Ds, sp, z, zz]
  have q := Re.div n2 b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) Zp
  have r0 := (Re.inv b3 (by norm_num) (by norm_num) Zp).1
  rw [show D * s / (Y * s) = D / Y by field_simp] at q
  have s2 : 2 * (9 / 8 / 2 ^ 108 * s + 3 / 2 ^ 899) / (Y * s) ≤ 5 / 2 ^ 108 * (1 / Y) := by
    rw [div_le_iff₀ Zp, show 5 / 2 ^ 108 * (1 / Y) * (Y * s) = 5 / 2 ^ 108 * s by field_simp]
    have e : (6 : ℝ) / 2 ^ 899 ≤ 1 / 2 ^ 108 * (1 / 2 ^ 400) := by norm_num
    have := mul_le_mul_of_nonneg_left s0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 108)
    have := e.trans this
    rw [show 2 * (9 / 8 / 2 ^ 108 * s + 3 / 2 ^ 899) = 9 / 4 / 2 ^ 108 * s + 6 / 2 ^ 899 by ring]
    generalize (6 : ℝ) / 2 ^ 899 = g at *
    norm_num at this ⊢; linarith only [this, sp]
  have iY1 : 1 / Y ≤ 1 := (div_le_one Yp).2 (by linarith only [Y8])
  have iY0 : 0 < 1 / Y := by positivity
  have q' := q.mono le_rfl s2
  have sD : |D / Y| ≤ 2 ^ 601 := by
    rw [abs_div, abs_of_pos Yp]; exact (div_le_self (abs_nonneg _) (by linarith only [Y8])).trans hD
  obtain ⟨f, e2⟩ := op_quo hds.fh f3 r0.ne' (Re.fin q' (by norm_num) sD (by generalize 1 / Y = i at iY1 ⊢; norm_num; linarith only [iY1])
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  refine le_trans (Re.rnd q' e2 (by norm_num) (by positivity)) ?_
  have D0 := abs_nonneg (D / Y)
  rw [← add_assoc]
  refine add_le_add_left ?_ _
  generalize |D / Y| = z at *
  generalize 1 / Y = i at *
  norm_num; linarith only [iY, iY0, D0]

end Mathri.Special.BetaincReg.F64
