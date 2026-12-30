/-
Fraction 1, ended in pairs (`fr1P`): numerator and denominator of `bPhi` within `4·2^-53` (`fr1P_ok`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac1E
public import Mathri.Special.BetaincReg.F64.MidStart
public import Mathri.Special.BetaincReg.F64.DWDiv
import Mathri.Special.BetaincReg.F64.Frac1L
import Mathri.Special.BetaincReg.F64.Frac1T
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Fraction 1: `a`, `x` and `yA` near `A`, `x` and `(1-x)·A`; the numerator and the denominator. -/
def fr1P (b : Bool) (B : Binary64) (a x yA : Pair) : Pair × Pair :=
  let s := fr1D (dK 1 - B) (dK 1 / a.1) (x.1 / yA.1)
  let T := s.1 / s.2
  let o : Pair := (dK 1, dK 0)
  let X1 := pDivN b x yA
  let al := pDivN b o a
  let n := pAd2 (pMulD b (pAd2 o al) T) (pMul b X1 (pAd2 o (pMulD b al B)))
  (n, pAd2 n (pMulD b (pMul b X1 (t2s (dK 1) (-B))) T))

variable {A V X : ℝ} {B : Binary64} {a x yA : Pair}

/-- The high part of a pair with a relative error. -/
private theorem hdk {p : Pair} {Z k : ℝ} (h : Dw k p Z) (n : Nm p) (hk : k ≤ 2 ^ 8) : Re (1 + 1 / 2 ^ 30) 0 (val p.1) Z := by
  have r := Re.hd h.self n
  have e := h.err
  have k' : k / 2 ^ 100 * |Z| ≤ 1 / 2 ^ 92 * |Z| := mul_le_mul_of_nonneg_right (by norm_num at hk ⊢; linarith) (abs_nonneg Z)
  have s := (abs_add_le (val p.1 + val p.2 - Z) Z)
  rw [sub_add_cancel] at s
  unfold Re at r ⊢
  rw [add_zero] at r ⊢
  rw [show val p.1 - Z = (val p.1 - (val p.1 + val p.2)) + (val p.1 + val p.2 - Z) by ring]
  refine (abs_add_le _ _).trans ?_
  have z0 := abs_nonneg Z
  norm_num at r k' ⊢; linarith

/-- The inputs of the steps. -/
theorem fr1In (A8 : 8 ≤ A) (A1 : A ≤ 2 ^ 834) (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) (ha : Dw 0 a A) (na : Nm a) (hx : Dw 8 x X) (nx : Nm x)
    (hw : Dw (2 ^ 8) yA ((1 - X) * A)) (nw : Nm yA) (X0 : 0 < X) (V1 : X / ((1 - X) * A) ≤ 1) (W0 : 1 ≤ (1 - X) * A) :
    F1In A (val B) (X / ((1 - X) * A)) (dK 1 - B) (dK 1 / a.1) (x.1 / yA.1) := by
  have A0 : 0 < A := by linarith
  have W : 0 < (1 - X) * A := by linarith
  have V0 : 0 ≤ X / ((1 - X) * A) := (div_pos X0 W).le
  obtain ⟨fo, vo⟩ := dK_ok (k := 1) (by norm_num)
  rw [Nat.cast_one] at vo
  have ra := hdk ha na (by norm_num)
  have rx := hdk hx nx (by norm_num)
  have rw' := hdk hw nw le_rfl
  have one : Re 0 0 (val (dK 1)) 1 := by rw [vo]; exact Re.ex 1
  have i0 : 1 / 2 ^ 834 ≤ 1 / A := one_div_le_one_div_of_le A0 A1
  have i1 : 1 / A ≤ 1 := by rw [div_le_iff₀ A0]; linarith
  have d1 := Re.div one ra le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl A0
  have d2 := Re.div rx rw' (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl W
  have pa := (Re.inv ra (by norm_num) (by norm_num) A0).1
  have pw := (Re.inv rw' (by norm_num) (by norm_num) W).1
  have big : (4 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have b1 := Re.abs d1 (by norm_num)
  have b2 := Re.abs d2 (by norm_num)
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 / A)] at b1
  rw [abs_of_nonneg V0] at b2
  obtain ⟨f1, e1⟩ := op_quo fo ha.fh pa.ne' (b1.trans (by norm_num at i1 ⊢; linarith))
  obtain ⟨f2, e2⟩ := op_quo hx.fh hw.fh pw.ne' (b2.trans (by norm_num; linarith))
  have r1 := Re.rnd d1 e1 (by norm_num) (by norm_num)
  have r2 := Re.rnd d2 e2 (by norm_num) (by norm_num)
  obtain ⟨f3, v3, -⟩ := op_sub fo fB (by rw [vo, abs_le]; constructor <;> linarith)
  refine ⟨A8, B0, B1, V0, V1, f3, ?_, f1, ?_, f2, r2.mono (by norm_num) (by norm_num)⟩
  · have g := sum_rel (onGrid_val fo) (onGrid_val (neg_fin fB))
    rw [val_neg fB, ← sub_eq_add_neg, ← v3, vo] at g
    rw [vo] at v3
    have m := u_eta (1 - val B)
    rw [← v3, abs_of_nonneg (by linarith : 0 ≤ 1 - val B)] at m
    have m2 := abs_add_le (val (dK 1 - B) - (1 - val B)) (1 - val B)
    rw [sub_add_cancel, abs_of_nonneg (by linarith : 0 ≤ 1 - val B)] at m2
    refine g.trans ?_
    norm_num at m ⊢; linarith
  · refine le_trans r1 ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / A)]
    have e : 2 * (2 * 0 / A) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 80 * ((1 : ℝ) / 2 ^ 834) := by rw [mul_zero, zero_div, mul_zero, zero_add]; norm_num
    have m := mul_le_mul_of_nonneg_left i0 (show (0 : ℝ) ≤ 1 / 2 ^ 80 by positivity)
    have e' := e.trans m
    generalize 2 * (2 * 0 / A) + 1 / 2 ^ 1075 = η at e' ⊢
    norm_num at e' i1 ⊢
    have : 0 ≤ A⁻¹ := by positivity
    linarith

/-- `T_1`, and what the truncated fraction is to `bPhi`. -/
private theorem trunc (A8 : 8 ≤ A) {b : ℝ} (B0 : 0 < b) (B1 : b ≤ 1) (X0 : 0 < X) (X1 : X < 1) (hR : 34 / 5 * (1 + X) ≤ 2 * lm A b * (1 - X)) :
    0 < bPhi A b X ∧ |bPhi A b X - 1 / f1T A b (X / ((1 - X) * A)) 20| ≤ 1 / 2 ^ 53 * bPhi A b X := by
  have A0 : 0 < A := by linarith
  have y0 : 0 < 1 - X := by linarith
  have W : 0 < (1 - X) * A := mul_pos y0 A0
  obtain ⟨q0, h⟩ := fr1_trunc A8 B0 B1 X0 X1 hR
  have e := fr1T_eq A8 B0 B1 X0 X1
  have T1 := f1T_ge A0 B0 B1 (div_pos X0 W).le 20 le_rfl
  generalize f1T A b (X / ((1 - X) * A)) 20 = t at *
  have t0 : 0 < t := by linarith
  have c0 : 0 < A * (1 - X) * t := by positivity
  have p0 : 0 < pn A b X 21 := by
    rw [e] at q0
    exact (mul_pos_iff_of_pos_left c0).1 q0
  have dp := dn_pos (a := A) (b := b) A0 B0 X0 X1
  have r : pn A b X 21 / qn A b X 21 = 1 / (A * (1 - X) * t) := by rw [e]; field_simp
  rw [r] at h
  have k0 : 0 < A * (1 - X) / dn A b X := by positivity
  have m := mul_le_mul_of_nonneg_right h k0.le
  rw [← abs_of_pos k0, ← abs_mul, abs_of_pos k0] at m
  have e1 : (betainc A b X - dn A b X * (1 / (A * (1 - X) * t))) * (A * (1 - X) / dn A b X) = bPhi A b X - 1 / t := by unfold bPhi; field_simp
  have e2 : 1 / 2 ^ 53 * betainc A b X * (A * (1 - X) / dn A b X) = 1 / 2 ^ 53 * bPhi A b X := by unfold bPhi; ring
  rw [e1, e2] at m
  refine ⟨?_, m⟩
  have i0 : 0 < 1 / t := by positivity
  have := (abs_le.1 m).1
  generalize 1 / t = c at this i0
  norm_num at this; linarith

/-- `T_2` is at most 9. -/
private theorem T2_le {b : ℝ} (A8 : 8 ≤ A) (B0 : 0 < b) (B1 : b ≤ 1) (V0 : 0 ≤ V) (w7 : ∀ k : ℕ, 2 ≤ k → k ≤ 21 → f1w A b V k ≤ 7) : f1T A b V 19 ≤ 9 := by
  have A0 : 0 < A := by linarith only [A8]
  rw [f1T]
  obtain ⟨v0, vw⟩ := f1v_nn A0 B0 B1 V0 (k := 20 - 18) (by norm_num)
  have d1 := f1d_ge A0 (k := 20 - 18) (by norm_num)
  have t0 := f1T_ge A0 B0 B1 V0 18 (by norm_num)
  have := div_le_self v0 (show 1 ≤ f1d A (20 - 18) + f1w A b V (20 - 18) / f1T A b V 18 by
    have := div_nonneg (v0.trans vw) (zero_le_one.trans t0); linarith)
  have w := w7 (20 - 18) (by norm_num) (by norm_num)
  have c : f1c A (20 - 18) ≤ 5 / 4 := by
    have i1 : 2 / A ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) A8
    unfold f1c; norm_num at i1 ⊢; linarith
  linarith

/-- The double `T`. -/
private theorem T_ok {s : Pair} {b t : ℝ} (st : F1St A b V 19 s) (ht : f1T A b V 19 = t) (T1 : 1 ≤ t) (T8 : t ≤ 9) :
    Fin64 (s.1 / s.2) ∧ |val (s.1 / s.2) - t| ≤ 72 / 2 ^ 53 * t ∧ 7 / 8 ≤ val (s.1 / s.2) ∧ val (s.1 / s.2) ≤ 10 := by
  have l2 := st.l2
  have q0 : 0 < val s.2 := by norm_num at l2; linarith
  have er := st.err
  rw [ht] at er
  have rT := (abs_le.1 er)
  have sq : |val s.1 / val s.2| ≤ 10 := by rw [abs_le]; constructor <;> norm_num at rT ⊢ <;> linarith
  obtain ⟨fT, eT⟩ := op_quo st.f1 st.f2 q0.ne' (sq.trans (by norm_num))
  have eT' : |val (s.1 / s.2) - t| ≤ 72 / 2 ^ 53 * t := by
    have p0 : 0 < val s.1 / val s.2 := by norm_num at rT ⊢; linarith
    rw [abs_of_pos p0] at eT
    have := (abs_sub_le (val (s.1 / s.2)) (val s.1 / val s.2) t).trans (add_le_add eT er)
    norm_num at this rT ⊢; linarith
  have rt := abs_le.1 eT'
  exact ⟨fT, eT', by norm_num at rt; linarith only [rt.1, T1], by norm_num at rt; linarith only [rt.2, T8]⟩

/-- The last step in reals. -/
private theorem fin {F : Pair × Pair} {T t d w v β : ℝ} (d1 : 1 ≤ d) (d2 : d ≤ 9 / 8) (v0 : 0 ≤ v) (v1 : v ≤ 5 / 34) (w0 : 0 ≤ w) (w1 : w ≤ 45 / 272) (t0 : 0 < t)
    (T0 : 7 / 8 ≤ T) (T9 : T ≤ 10) (eT' : |T - t| ≤ 72 / 2 ^ 53 * t) (β0 : 0 < β) (hβ : |β - 1 / (1 + v / (d + w / t))| ≤ 1 / 2 ^ 53 * β)
    (n1 : Da (1 / 2 ^ 68) F.1 (T * d + w)) (n2 : Da (1 / 2 ^ 68) F.2 (T * d + w + v * T)) :
    3 / 4 ≤ β ∧ β ≤ 2 ∧ ∃ Q, Dw 0 F.2 Q ∧ 1 / 2 ≤ Q ∧ Q ≤ 32 ∧ 3 / 4 ≤ β * Q ∧ Da (4 / 2 ^ 53 * (β * Q)) F.1 (β * Q) := by
  have la := fr1_last d1 v0 v1 w0 w1 t0 (by positivity) eT'
  obtain ⟨N, hN⟩ : ∃ N, N = T * d + w := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = N + v * T := ⟨_, rfl⟩
  rw [← hN] at n1 n2 la
  rw [← hM] at n2 la
  have Td : 7 / 8 * 1 ≤ T * d := mul_le_mul T0 d1 (by norm_num) (by linarith)
  have Td' : T * d ≤ 10 * (9 / 8) := mul_le_mul T9 d2 (by linarith) (by norm_num)
  have vT0 : 0 ≤ v * T := mul_nonneg v0 (by linarith)
  have vT1 : v * T ≤ 5 / 34 * 10 := mul_le_mul v1 T9 (by linarith) (by norm_num)
  have K0 : 0 ≤ v / (d + w / t) := div_nonneg v0 (by have := div_nonneg w0 t0.le; linarith)
  have K1 : v / (d + w / t) ≤ 5 / 34 := (div_le_self v0 (by have := div_nonneg w0 t0.le; linarith)).trans v1
  have i1 : 1 / (1 + v / (d + w / t)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have i2 : 34 / 39 ≤ 1 / (1 + v / (d + w / t)) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hβ' := abs_le.1 hβ
  have β1 : 3 / 4 ≤ β := by norm_num at hβ' i2 ⊢; linarith
  have β2 : β ≤ 2 := by norm_num at hβ' i1 ⊢; linarith
  refine ⟨β1, β2, val F.2.1 + val F.2.2, n2.self, ?_⟩
  have e1 := n1.err
  have e2 := n2.err
  have hK : |N - M * (1 / (1 + v / (d + w / t)))| ≤ 1 / 40 * (72 / 2 ^ 53) := by rw [mul_one_div]; exact la
  have e2' := abs_le.1 e2
  have Q0 : 1 / 2 ≤ val F.2.1 + val F.2.2 := by norm_num at e2'; linarith
  have Q1 : val F.2.1 + val F.2.2 ≤ 32 := by norm_num at e2'; linarith
  obtain ⟨j1, j2⟩ := fr1_join hK hβ e1 e2 (by linarith) β0 β2 (by norm_num) (by positivity) (by norm_num) (by linarith)
  refine ⟨Q0, Q1, j2, n1.fh, n1.fl, n1.sh, j1.trans ?_⟩
  norm_num at j2 ⊢; linarith

/-- **Fraction 1**, for `R ≥ 34/5`. -/
theorem fr1P_ok (b : Bool) (A8 : 8 ≤ A) (A1 : A ≤ 2 ^ 834) (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) (ha : Dw 0 a A) (na : Nm a) (hx : Dw 8 x X) (nx : Nm x)
    (hw : Dw (2 ^ 8) yA ((1 - X) * A)) (nw : Nm yA) (X0 : 0 < X) (X1 : X < 1) (hR : 34 / 5 * (1 + X) ≤ 2 * lm A (val B) * (1 - X)) (W1 : (1 - X) * A ≤ 2 ^ 11) :
    3 / 4 ≤ bPhi A (val B) X ∧ bPhi A (val B) X ≤ 2 ∧ ∃ Q, Dw 0 (fr1P b B a x yA).2 Q ∧ 1 / 2 ≤ Q ∧ Q ≤ 32 ∧ 3 / 4 ≤ bPhi A (val B) X * Q ∧
      Da (4 / 2 ^ 53 * (bPhi A (val B) X * Q)) (fr1P b B a x yA).1 (bPhi A (val B) X * Q) := by
  have A0 : 0 < A := by linarith
  obtain ⟨V0, V1, w7⟩ := f1w_le A8 B0 B1 X0 X1 hR
  have W0 : 1 ≤ (1 - X) * A := by
    unfold lm at hR
    have := mul_nonneg (show 0 ≤ 1 - X by linarith) (show 0 ≤ (1 - val B) / 2 by linarith)
    linarith
  have hin := fr1In A8 A1 fB B0 B1 ha na hx nx hw nw X0 (V1.trans (by norm_num)) W0
  have st := fr1D_ok hin w7
  obtain ⟨β0, hβ⟩ := trunc A8 B0 B1 X0 X1 hR
  -- `T_2`
  have T1 := f1T_ge A0 B0 B1 V0.le 19 (by norm_num)
  have T8 := T2_le A8 B0 B1 V0.le w7
  -- the double `T`
  obtain ⟨s, hs⟩ : ∃ s, s = fr1D (dK 1 - B) (dK 1 / a.1) (x.1 / yA.1) := ⟨_, rfl⟩
  rw [← hs] at st
  have e20 : f1T A (val B) (X / ((1 - X) * A)) 20 = 1 + f1v A (val B) (X / ((1 - X) * A)) 1 /
      (f1d A 1 + f1w A (val B) (X / ((1 - X) * A)) 1 / f1T A (val B) (X / ((1 - X) * A)) 19) := by
    rw [f1T, show 20 - 19 = 1 by norm_num, show f1c A 1 = 1 by unfold f1c; norm_num]
  rw [e20] at hβ
  generalize ht : f1T A (val B) (X / ((1 - X) * A)) 19 = t at *
  have t0 : 0 < t := by linarith
  obtain ⟨fT, eT', T0, T9⟩ := T_ok st ht T1 T8
  obtain ⟨T, hT⟩ : ∃ T, T = s.1 / s.2 := ⟨_, rfl⟩
  rw [← hT] at eT' fT T0 T9
  obtain ⟨n1, n2⟩ := fr1P_last b A8 A1 fB B0 B1 ha hx hw X0 X1 V1 W0 W1 fT rfl (by linarith) T9 rfl rfl
  have d1 := f1d_ge A0 (k := 1) le_rfl
  obtain ⟨v0, vw⟩ := f1v_nn A0 B0 B1 V0.le (k := 1) le_rfl
  have ia : 1 / A ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) A8
  have ia0 : 0 ≤ 1 / A := by positivity
  have aB : 1 / A * val B ≤ 1 / 8 * 1 := mul_le_mul ia B1 B0.le (by norm_num)
  have aB0 : 0 ≤ 1 / A * val B := mul_nonneg ia0 B0.le
  have ev : f1v A (val B) (X / ((1 - X) * A)) 1 = X / ((1 - X) * A) * (1 - val B) := by unfold f1v; push_cast; ring
  have ew : f1w A (val B) (X / ((1 - X) * A)) 1 = X / ((1 - X) * A) * (1 + 1 / A * val B) := by unfold f1w; push_cast; ring
  have ed : f1d A 1 = 1 + 1 / A := by unfold f1d; norm_num
  have v1 : f1v A (val B) (X / ((1 - X) * A)) 1 ≤ 5 / 34 := by
    rw [ev]; exact (mul_le_mul V1 (show 1 - val B ≤ 1 by linarith) (by linarith) (by norm_num)).trans (by norm_num)
  have w1 : f1w A (val B) (X / ((1 - X) * A)) 1 ≤ 45 / 272 := by
    rw [ew]; exact (mul_le_mul V1 (show 1 + 1 / A * val B ≤ 9 / 8 by linarith) (by linarith) (by norm_num)).trans (by norm_num)
  have w0 := v0.trans vw
  have d2 : f1d A 1 ≤ 9 / 8 := by rw [ed]; linarith
  have hF1 : (fr1P b B a x yA).1 = pAd2 (pMulD b (pAd2 (dK 1, dK 0) (pDivN b (dK 1, dK 0) a)) T) (pMul b (pDivN b x yA) (pAd2 (dK 1, dK 0)
      (pMulD b (pDivN b (dK 1, dK 0) a) B))) := by
    rw [hT, hs]; rfl
  have hF2 : (fr1P b B a x yA).2 = pAd2 (fr1P b B a x yA).1 (pMulD b (pMul b (pDivN b x yA) (t2s (dK 1) (-B))) T) := by rw [hT, hs]; rfl
  rw [← hF1] at n1 n2
  rw [← hF2] at n2
  generalize fr1P b B a x yA = F at *
  generalize f1v A (val B) (X / ((1 - X) * A)) 1 = v at *
  generalize f1w A (val B) (X / ((1 - X) * A)) 1 = w at *
  generalize f1d A 1 = d at *
  generalize bPhi A (val B) X = β at *
  exact fin d1 d2 v0 v1 w0 w1 t0 T0 T9 eT' β0 hβ n1 n2

end Mathri.Special.BetaincReg.F64
