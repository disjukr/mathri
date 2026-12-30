/-
Two factors of fraction 2's row on the low side: the rest of Stirling's formula in a double (`lfDl_ok`), and `√(ac/(a+c))` in a pair (`lfG_ok`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowIn
public import Mathri.Special.BetaincReg.F64.Sdl
public import Mathri.Special.BetaincReg.F64.Low0
public import Mathri.Special.BetaincReg.F64.DWDiv
public import Mathri.Special.BetaincReg.F64.UniG
public import Mathri.Special.BetaincReg.F64.Frac2F
import Mathri.Special.BetaincReg.F64.ScaleP
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- `lg(a, c)`. -/
def lfDl (b : Bool) (a c e : Binary64) (r : Pair) : Binary64 := sdl b (e / r.1) - sdl b (dK 1 / a) - sdl b (dK 1 / c)

/-- `√(ac/(a+c))`. -/
def lfG (b : Bool) (a c e f1 : Binary64) (r : Pair) : Pair :=
  pSc (pSqrtN b (pMulD b (pDivN b (if a < c then c * e else a * e, d64 0) r) (if a < c then a * e else c * e))) f1

variable {a c e f1 : Binary64} {x y d : Pair} {s X D : ℝ} {m : ℕ}

private theorem inv_re {z : Binary64} (fz : Fin64 z) (z0 : 8 ≤ val z) : Fin64 (dK 1 / z) ∧ Re 3 (1 / 2 ^ 1074) (val (dK 1 / z)) (1 / val z) := by
  obtain ⟨fo, vo⟩ := dK1
  have zp : 0 < val z := by linarith only [z0]
  obtain ⟨f, e⟩ := op_quo fo fz zp.ne' (by
    rw [vo, abs_of_pos (by positivity)]
    exact ((div_le_one zp).2 (by linarith only [z0])).trans (one_le_pow₀ (by norm_num)))
  rw [vo] at e
  refine ⟨f, le_trans e (add_le_add ?_ (by norm_num))⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

theorem lfDl_ok (b : Bool) (h : LowPre a c e f1 x y d s X D m) : Fin64 (lfDl b a c e (t2s (a * e) (c * e))) ∧
    |val (lfDl b a c e (t2s (a * e) (c * e))) - lg (val a) (val c)| ≤ 34 / 100 / 2 ^ 53 ∧ |lg (val a) (val c)| ≤ 1 / 28 := by
  obtain ⟨s0, s1, -, -, r0, r1, -⟩ := h.sz
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have a0 := h.a0
  have c0 := h.c0
  obtain ⟨hr, nr⟩ := h.rs
  have Rp : 0 < (val a + val c) * s := by linarith only [r0]
  have hi : Fin64 (e / (t2s (a * e) (c * e)).1) ∧ Re 3 (1 / 2 ^ 1074) (val (e / (t2s (a * e) (c * e)).1)) (1 / (val a + val c)) := by
    have e0 : Re 0 0 (val e) s := by unfold Re; rw [h.ve, sub_self, abs_zero]; positivity
    have g := Re.hd hr nr
    have q := Re.div e0 g le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl Rp
    have n0 := (Re.inv g (by norm_num) (by norm_num) Rp).1
    rw [show s / ((val a + val c) * s) = 1 / (val a + val c) by field_simp, mul_zero, zero_div] at q
    have i1 : |1 / (val a + val c)| ≤ 1 := by
      rw [abs_of_pos (by linarith [one_div_pos.2 (by linarith only [a0, c0] : 0 < val a + val c)]), div_le_one (by linarith only [a0, c0])]; linarith only [a0, c0]
    obtain ⟨f, er⟩ := op_quo h.fe hr.fh n0.ne' (Re.fin q (by norm_num) i1 (by norm_num) (one_le_pow₀ (by norm_num)))
    exact ⟨f, (Re.rnd q er (by norm_num) le_rfl).mono (by norm_num) (by norm_num)⟩
  obtain ⟨f1, i1⟩ := hi
  obtain ⟨f2, i2⟩ := inv_re h.fa a0
  obtain ⟨f3, i3⟩ := inv_re h.fc c0
  obtain ⟨g1, e1, l1⟩ := sdl_ok b (by linarith only [a0, c0] : 8 ≤ val a + val c) f1 i1
  obtain ⟨g2, e2, l2⟩ := sdl_ok b a0 f2 i2
  obtain ⟨g3, e3, l3⟩ := sdl_ok b c0 f3 i3
  unfold lfDl
  generalize sdl b (e / _) = u at *
  generalize sdl b (dK 1 / a) = v at *
  generalize sdl b (dK 1 / c) = w at *
  have big : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have T : ∀ {p q A C : ℝ}, |p - q| ≤ A → |q| ≤ C → |p| ≤ A + C := fun {p q A C} h1 h2 => by
    have := abs_add_le (p - q) q; rw [sub_add_cancel] at this; linarith only [this, h1, h2]
  have b1 := T e1 l1
  have b2 := T e2 l2
  have b3 := T e3 l3
  have b4 : |val u - val v| ≤ 2 / 86 := (abs_sub _ _).trans ((add_le_add b1 b2).trans (by norm_num))
  obtain ⟨k1, v1, -⟩ := op_sub g1 g2 (b4.trans (le_trans (by norm_num) big))
  have r1 := u_eta (val u - val v)
  rw [← v1] at r1
  have r1' : |val (u - v) - (val u - val v)| ≤ 2 / 85 / 2 ^ 53 :=
    r1.trans ((add_le_add_left (mul_le_mul_of_nonneg_left b4 (by positivity)) _).trans (by norm_num))
  have b5 : |val (u - v)| ≤ 2 / 85 := (T r1' b4).trans (by norm_num)
  have b6 : |val (u - v) - val w| ≤ 3 / 84 := (abs_sub _ _).trans ((add_le_add b5 b3).trans (by norm_num))
  obtain ⟨k2, v2, -⟩ := op_sub k1 g3 (b6.trans (le_trans (by norm_num) big))
  have r2 := u_eta (val (u - v) - val w)
  rw [← v2] at r2
  have r2' : |val (u - v - w) - (val (u - v) - val w)| ≤ 3 / 83 / 2 ^ 53 :=
    r2.trans ((add_le_add_left (mul_le_mul_of_nonneg_left b6 (by positivity)) _).trans (by norm_num))
  have a1 := abs_le.1 r1'
  have a2 := abs_le.1 r2'
  have a3 := abs_le.1 e1
  have a4 := abs_le.1 e2
  have a5 := abs_le.1 e3
  have a6 := abs_le.1 l1
  have a7 := abs_le.1 l2
  have a8 := abs_le.1 l3
  refine ⟨k2, ?_, ?_⟩
  · unfold lg; rw [abs_le]; norm_num at a1 a2 a3 a4 a5 ⊢; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]
  · unfold lg; rw [abs_le]; constructor <;> linarith only [a6.1, a6.2, a7.1, a7.2, a8.1, a8.2]

theorem lfG_ok (b : Bool) (h : LowPre a c e f1 x y d s X D m) : Dw 16 (lfG b a c e f1 (t2s (a * e) (c * e))) √(1 / uc (val a) (val c)) := by
  obtain ⟨s0, s1, a1, c1, r0, r1, m2⟩ := h.sz
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have ap : 0 < val a := by linarith only [h.a0]
  have cp : 0 < val c := by linarith only [h.c0]
  obtain ⟨hr, -⟩ := h.rs
  obtain ⟨⟨fa, va⟩, ⟨fc, vc⟩, -⟩ := h.as
  have Cp := c_pos ap cp
  have rg : ∀ {z : ℝ}, 1 / 2 ^ 890 ≤ z → z ≤ 2 ^ 890 → Rg z := fun {z} h1 h2 => by
    have : 0 < z := lt_of_lt_of_le (by positivity) h1
    exact ⟨by rwa [abs_of_pos this], by rwa [abs_of_pos this]⟩
  -- the smaller and the larger
  have key : ∀ {p q : Binary64} {P Q : ℝ}, Fin64 p → Fin64 q → val p = P * s → val q = Q * s → 8 ≤ Q → Q ≤ P → P * s ≤ 2 ^ 624 → P + Q = val a + val c →
      P * Q = val a * val c →
      Dw 16 (pSc (pSqrtN b (pMulD b (pDivN b (p, d64 0) (t2s (a * e) (c * e))) q)) f1) √(1 / uc (val a) (val c)) := fun {p q P Q} fp fq vp vq Q8 QP P1 sm pr => by
    have hp := (Dw.single fp d64_zero.1 d64_zero.2).1
    have Pp : 0 < P := by linarith only [Q8, QP]
    have Qp : 0 < Q := by linarith only [Q8]
    have Ps : 0 < P * s := mul_pos Pp sp
    have PQ : 0 < P + Q := by linarith only [Pp, Qp]
    rw [← sm] at hr r0 r1
    have t1 : val p / ((P + Q) * s) = P / (P + Q) := by rw [vp]; field_simp
    have t2 : 1 / 2 ≤ P / (P + Q) := by rw [le_div_iff₀ PQ]; linarith only [QP]
    have t3 : P / (P + Q) ≤ 1 := by rw [div_le_one PQ]; linarith only [Qp]
    have q0 : 1 / 2 ^ 397 ≤ Q * s := le_trans (by norm_num) (mul_le_mul Q8 s0 (by positivity) Qp.le)
    have q1 : Q * s ≤ 2 ^ 624 := (mul_le_mul_of_nonneg_right QP sp.le).trans P1
    have d1 := (Dw.div b hp hr (by norm_num) (by norm_num) le_rfl le_rfl
      (rg (by rw [vp]; exact le_trans (by norm_num) (q0.trans (mul_le_mul_of_nonneg_right QP sp.le))) (by rw [vp]; exact P1.trans (by norm_num)))
      (rg (le_trans (by norm_num) r0) (r1.trans (by norm_num))) (by rw [t1]; exact rg (le_trans (by norm_num) t2) (t3.trans (one_le_pow₀ (by norm_num))))).1
    rw [t1] at d1
    have w0 : 1 / 2 ^ 398 ≤ P / (P + Q) * (Q * s) := le_trans (by norm_num) (mul_le_mul t2 q0 (by positivity) (by linarith only [t2]))
    have w1 : P / (P + Q) * (Q * s) ≤ 2 ^ 624 := by
      have := mul_le_mul t3 q1 (by positivity) zero_le_one
      rwa [one_mul] at this
    have d2 := (Dw.mulD b d1 fq (by norm_num) (rg (le_trans (by norm_num) t2) (t3.trans (one_le_pow₀ (by norm_num))))
      (by rw [vq]; exact rg (le_trans (by norm_num) q0) (q1.trans (by norm_num))) (by rw [vq]; exact rg (le_trans (by norm_num) w0) (w1.trans (by norm_num)))).1
    rw [vq] at d2
    have W0 : 0 < P / (P + Q) * (Q * s) := by positivity
    have d3 := (Dw.sqrt b d2 (by norm_num) (rg (le_trans (by norm_num) w0) (w1.trans (by norm_num))) W0).1
    have M0 : (0 : ℝ) < 2 ^ m := by positivity
    have e1 : P / (P + Q) * (Q * s) = 1 / uc (val a) (val c) * (1 / 2 ^ m) ^ 2 := by
      have : uc (val a) (val c) = (P + Q) / (P * Q) := by rw [sm, pr]; unfold uc; field_simp; ring
      rw [this, h.hs, two_mul, pow_add]; field_simp
    have e2 : √(P / (P + Q) * (Q * s)) * 2 ^ m = √(1 / uc (val a) (val c)) := by
      rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; field_simp
    have hd := (Dw.head d3 (by norm_num)).1
    have R1 : √(P / (P + Q) * (Q * s)) ≤ 2 ^ 312 := by
      rw [Real.sqrt_le_left (by positivity)]; exact w1.trans (by norm_num)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hd
    have hb : |val (pSqrtN b (pMulD b (pDivN b (p, d64 0) (t2s (a * e) (c * e))) q)).1| * 2 ^ m ≤ 2 ^ 1000 := by
      have h1 := hd.trans (mul_le_mul_of_nonneg_left R1 (by norm_num))
      exact (mul_le_mul h1 (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) m2) M0.le (by positivity)).trans (by norm_num)
    have d4 := (Da.up d3 h.ff h.vf hb).1
    rw [e2] at d4
    refine Da.mono d4 ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc, e2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  unfold lfG
  split_ifs with t <;> rw [lt_iff h.fa h.fc] at t
  · exact key fc fa vc va h.a0 t.le c1 (add_comm _ _) (mul_comm _ _)
  · exact key fa fc va vc h.c0 (not_lt.1 t) a1 rfl rfl

end Mathri.Special.BetaincReg.F64
