/-
`mrF A C` is within `2^-42·log c + 2^-41` of an `m` with `a·m = log Γ(a+c) - log Γ(c) - log Γ(1+a)` up to `0.9·2^-32·a` and Stirling's `2^-36·a`, for
`0 < a < 2` and `c ≥ 8` (`mr_near`): `m = log c + (λ - 1) + (a - 1/2)·λ/c + C(1/(a+c), 1/c) - L(a)`, `λ = log(1+h)/h`, `h = a/c`.
-/
module

public import Mathri.Special.BetaincInv.F32.SFn
import Mathri.Special.BetaincReg.GamRatio
import Mathri.Special.GammaIncInv.LGCert
import Mathri.Special.GammaInc.Words
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32
open Mathri.Special.GammaIncInv (lgW0 lgW1 lg_row0 lg_row1)
open Mathri.Erf (dq)

private theorem wB_ok : wsOK 1 wB = true ∧ pabs (wB.map dq) (1 / 13) ≤ 2 / 5 := by decide +kernel
private theorem lg_ok : (wsOK 1 lgW0 = true ∧ pabs (lgW0.map dq) 1 ≤ 1) ∧ wsOK 1 lgW1 = true ∧ pabs (lgW1.map dq) 1 ≤ 1 := by decide +kernel
private theorem half_ok : decodes wHalf (1 / 2) = true := by decide +kernel

private theorem cn {n : ℕ} (h : n < 40) : Nr 0 (cN n) n := cN_nr h 0
private theorem n1 : Nr 0 (cN 1) 1 := by have := cn (n := 1) (by norm_num); rwa [Nat.cast_one] at this
private theorem n2 : Nr 0 (cN 2) 2 := by have := cn (n := 2) (by norm_num); exact_mod_cast this
private theorem n3 : Nr 0 (cN 3) 3 := by have := cn (n := 3) (by norm_num); exact_mod_cast this
private theorem m1 {c : ℝ} (h1 : 1 / 2 ^ 20 ≤ c) (h2 : c ≤ 16) : Mid c := mid_of (n := 20) (by norm_num) h1 (h2.trans (by norm_num))

/-- An error against another bound. -/
private theorem re {n m : ℕ} {X : Binary64} {x b c : ℝ} (h : Ab n X x b) (h1 : n * b ≤ m * c) (h2 : |x| ≤ c) : Ab m X x c :=
  ⟨h.1, h2, h.2.2.trans (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 (by positivity))⟩

/-- `laF_near` of the forward function up to `h = 1/4`. -/
theorem la_near {H : Binary64} {h : ℝ} (hH : Nr 3 H h) (h0 : 1 / 2 ^ 280 ≤ h) (h1 : h ≤ 1 / 4) :
    Ab 30 (laF H) (Real.log (1 + h) / h) 2 ∧ 0 ≤ Real.log (1 + h) / h ∧ Real.log (1 + h) / h ≤ 1 := by
  have hp : 0 < h := lt_of_lt_of_le (by positivity) h0
  have p2 : 0 < 2 + h := by linarith only [hp]
  have b0 : Bd 280 0 h := ⟨h0, by norm_num; linarith only [h1]⟩
  have s1 := Nr.add (n2.mono (m := 3) (by norm_num) le_rfl) hH (m1 (le_trans (by norm_num) (by linarith only [hp] : (2 : ℝ) ≤ 2 + h)) (by linarith only [h1])) (by norm_num)
  have bW : Bd 2 0 (1 / (2 + h)) := ⟨one_div_le_one_div_of_le p2 (by norm_num; linarith only [h1]), by rw [pow_zero, div_le_one p2]; linarith only [hp]⟩
  have W := n1.div s1 p2 (bW.mid (by norm_num) (by norm_num)) (by norm_num)
  have bS := b0.mul bW
  have S := hH.mul W (bS.mid (by norm_num) (by norm_num)) (by norm_num)
  have bZ := bS.mul bS
  have Z := S.mul S (bZ.mid (by norm_num) (by norm_num)) (by norm_num)
  obtain ⟨o1, o2⟩ := wB_ok
  have o2' : ((pabs (wB.map dq) (1 / 13) : ℚ) : ℝ) ≤ 2 / 5 := ((Rat.cast_le (K := ℝ)).2 o2).trans (by norm_num)
  have w8 : h * (1 / (2 + h)) ≤ 1 / 9 := by rw [mul_one_div, div_le_iff₀ p2]; linarith only [h1, hp]
  have zb : h * (1 / (2 + h)) * (h * (1 / (2 + h))) ≤ ((1 / 13 : ℚ) : ℝ) := by
    push_cast; have := mul_le_mul w8 w8 bS.pos.le (by norm_num); norm_num at this ⊢; linarith only [this]
  have P := est_words (l := 4) (W := 1 / 13) o1 (by decide) (by decide) (Z.mono le_rfl zb) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  have P2 := P.mono (m := 500) (by decide) o2'
  have b25 : Bd 2 0 (2 / 5 : ℝ) := ⟨by norm_num, by norm_num⟩
  have ZP := Z.mul P2 ((bZ.mul b25).mid (by norm_num) (by norm_num)) (by norm_num)
  have zb' : h * (1 / (2 + h)) * (h * (1 / (2 + h))) * (2 / 5) ≤ 2 / 405 := by
    have := mul_le_mul w8 w8 bS.pos.le (by norm_num); linarith only [this]
  have ZP2 := re (m := 6) (c := 1 / 2) ZP (by push_cast; norm_num at zb' ⊢; linarith only [zb']) (ZP.2.1.trans (zb'.trans (by norm_num)))
  have T := (n1.mono (m := 6) (by norm_num) le_rfl).addK (K := 1) (e := 3 / 2) ZP2 (m1 (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans (by rw [abs_one]; linarith only [ZP2.2.1])) (by norm_num) (by norm_num)
  have bWW : Bd 2 1 (1 / (2 + h) + 1 / (2 + h)) := ⟨by linarith only [bW.1, bW.pos], by norm_num at bW ⊢; have := bW.2; norm_num at this; linarith only [this]⟩
  have WW := Nr.add W W (bWW.mid (by norm_num) (by norm_num)) (by norm_num)
  have bt : Bd 0 1 (3 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have R := WW.mul T ((bWW.mul bt).mid (by norm_num) (by norm_num)) (by norm_num)
  have ww1 : (1 / (2 + h) + 1 / (2 + h)) * (3 / 2) ≤ 3 / 2 := by
    rw [← add_div, div_mul_eq_mul_div, div_le_iff₀ p2]; linarith only [hp]
  have R2 := R.mono (m := 16) (by norm_num) ww1
  -- the real function
  have hm : (1 + h - 1) / (1 + h + 1) = h * (1 / (2 + h)) := by rw [mul_one_div]; congr 1 <;> ring
  obtain ⟨-, -, l3, -⟩ := lm_real (m := 1 + h) (by linarith only [hp]) (by linarith only [h1]) (by linarith only [hp])
  rw [hm] at l3
  set w := h * (1 / (2 + h)) with hw
  have wp : 0 < w := bS.pos
  have lp0 : 0 ≤ Real.log (1 + h) / h := div_nonneg (Real.log_nonneg (by linarith only [hp] : 1 ≤ 1 + h)) hp.le
  have lp : Real.log (1 + h) / h ≤ 1 := by
    rw [div_le_one hp]
    have := Real.log_le_sub_one_of_pos (by linarith only [hp] : 0 < 1 + h); linarith only [this]
  have near : |(1 / (2 + h) + 1 / (2 + h)) * (1 + w * w * pv (wB.map dq) (w * w)) - Real.log (1 + h) / h| ≤ 1 / 2 ^ 47 := by
    have e : (1 / (2 + h) + 1 / (2 + h)) * (1 + w * w * pv (wB.map dq) (w * w)) - Real.log (1 + h) / h =
        ((w + w) * (1 + w * w * pv (wB.map dq) (w * w)) - Real.log (1 + h)) / h := by
      rw [eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne', hw]; ring
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine l3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_pos wp, hw]
    exact mul_le_of_le_one_right hp.le (by rw [div_le_one p2]; linarith only [hp])
  refine ⟨⟨R2.1, by rw [abs_of_nonneg lp0]; linarith only [lp], ?_⟩, lp0, lp⟩
  have s := abs_sub_le (val (laF H)) ((1 / (2 + h) + 1 / (2 + h)) * (1 + w * w * pv (wB.map dq) (w * w))) (Real.log (1 + h) / h)
  have r := R2.2.2
  change |val (laF H) - _| ≤ _ at r
  norm_num at r near s ⊢; linarith only [r, near, s]

/-- `log(Γ(1+a))/a`. -/
theorem lga_near {A : Binary64} {a : ℝ} (hA : Fin64 A ∧ val A = a) (a0 : 0 < a) (a2 : a ≤ 2) :
    ∃ l : ℝ, Ab 300 (lgaF A) l 1 ∧ |l - Real.log (Real.Gamma (a + 1)) / a| ≤ 9 / 10 / 2 ^ 32 := by
  have aA : Ab 0 A a 2 := by have := Ab.exact hA.1 (b := 2) (by rw [hA.2, abs_of_pos a0]; exact a2) 0; rwa [hA.2] at this
  have D := n2.mul aA (m1 (by norm_num) (by norm_num)) (by norm_num)
  obtain ⟨f1, v1⟩ := cN_spec (n := 1) (by norm_num)
  have c := lt_iff hA.1 f1
  rw [hA.2, v1, Nat.cast_one] at c
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := lg_ok
  have q2 := ((Rat.cast_le (K := ℝ)).2 o2)
  have q4 := ((Rat.cast_le (K := ℝ)).2 o4)
  rw [Rat.cast_one] at q2 q4
  by_cases h : A < cN 1
  · have a1 : a < 1 := c.1 h
    have E := D.subK (K := 5) (e := ((1 : ℚ) : ℝ)) (n1.mono (m := 0 + 0 + 1) (by norm_num) le_rfl) (by rw [Rat.cast_one]; exact m1 (by norm_num) (by norm_num))
      (by rw [Rat.cast_one, abs_le]; constructor <;> linarith only [a0, a1]) (by norm_num) (by norm_num)
    have P := est_words (l := 4) o1 (by decide) (by decide) E (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    exact ⟨_, by rw [lgaF, ite_eq_left h]; exact P.mono (by decide) q2, lg_row0 a0 a1.le⟩
  · have a1 : 1 ≤ a := not_lt.1 fun g => h (c.2 g)
    have E := D.subK (K := 7) (e := ((1 : ℚ) : ℝ)) (n3.mono (m := 0 + 0 + 1) (by norm_num) le_rfl) (by rw [Rat.cast_one]; exact m1 (by norm_num) (by norm_num))
      (by rw [Rat.cast_one, abs_le]; constructor <;> linarith only [a1, a2]) (by norm_num) (by norm_num)
    have P := est_words (l := 4) o3 (by decide) (by decide) E (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    exact ⟨_, by rw [lgaF, ite_eq_right h]; exact P.mono (by decide) q4, (lg_row1 a1 a2).trans (by norm_num)⟩

/-- `log c` at a rounded `c`. -/
private theorem lgc_near {CC : Binary64} {c : ℝ} (hC : Nr 1 CC c) (c0 : 8 ≤ c) (c1 : c ≤ 2 ^ 129) :
    Fin64 (lg0F CC) ∧ |val (lg0F CC) - Real.log c| ≤ 1 / 2 ^ 43 * Real.log c + 1 / 2 ^ 48 ∧ 0 ≤ Real.log c ∧ Real.log c ≤ 90 := by
  have cp : 0 < c := by linarith only [c0]
  have q := abs_le.1 hC.2.2
  norm_num at q
  have qp : 1 ≤ val CC := by linarith only [q.1, c0]
  obtain ⟨F, e, -⟩ := lg0F_near hC.1 (le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) qp)
  have l0 : 0 ≤ Real.log c := Real.log_nonneg (by linarith only [c0])
  have l1 : Real.log c ≤ 90 := by
    have := Real.log_le_log cp c1
    rw [Real.log_pow] at this
    have := Real.log_two_lt_d9
    push_cast at *; linarith only [this, ‹Real.log c ≤ 129 * Real.log 2›]
  have vp : 0 < val CC := by linarith only [qp]
  have dl : |Real.log (val CC) - Real.log c| ≤ 1 / 2 ^ 50 := by
    have g1 := Real.log_le_sub_one_of_pos (div_pos vp cp)
    have g2 := Real.log_le_sub_one_of_pos (div_pos cp vp)
    rw [Real.log_div vp.ne' cp.ne'] at g1
    rw [Real.log_div cp.ne' vp.ne'] at g2
    have r1 : val CC / c ≤ 1 + 1 / 2 ^ 50 := by rw [div_le_iff₀ cp]; norm_num at q ⊢; linarith only [q.2, cp]
    have r2 : c / val CC ≤ 1 + 1 / 2 ^ 50 := by rw [div_le_iff₀ vp]; norm_num at q ⊢; linarith only [q.1, cp]
    rw [abs_le]; constructor <;> linarith only [g1, g2, r1, r2]
  refine ⟨F, ?_, l0, l1⟩
  have t1 : (21 / 10 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 := by norm_num
  have s1 := abs_sub_le (val (lg0F CC)) (Real.log (val CC)) (Real.log c)
  have s2 := abs_sub_abs_le_abs_sub (Real.log (val CC)) (Real.log c)
  rw [abs_of_nonneg l0] at s2
  generalize (21 / 10 : ℝ) / 2 ^ 1070 = t at *
  norm_num at t1 dl e ⊢; linarith only [t1, dl, e, s1, s2, l0]

/-- **The rest of the exponent over `a`.** -/
theorem mr_near {A CC : Binary64} {a c : ℝ} (hA : Fin64 A ∧ val A = a) (hC : Nr 1 CC c) (a0 : 1 / 2 ^ 149 ≤ a) (a2 : a ≤ 2)
    (c0 : 8 ≤ c) (c1 : c ≤ 2 ^ 129) :
    ∃ m : ℝ, Fin64 (mrF A CC) ∧ |val (mrF A CC) - m| ≤ 1 / 2 ^ 42 * Real.log c + 1 / 2 ^ 41 ∧ |m - Real.log c| ≤ 3 ∧
      |a * m - (Real.log (Real.Gamma (a + c)) - Real.log (Real.Gamma c) - Real.log (Real.Gamma (1 + a)))| ≤ (9 / 10 / 2 ^ 32 + 1 / 2 ^ 36) * a := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have cp : 0 < c := by linarith only [c0]
  have aA : Ab 0 A a a := by have := Ab.exact hA.1 (b := a) (by rw [hA.2, abs_of_pos ap]) 0; rwa [hA.2] at this
  have bB : Bd 0 129 c := ⟨by norm_num; linarith only [c0], c1⟩
  have baB : Bd 0 130 (a + c) := ⟨by norm_num; linarith only [c0, ap], by norm_num at c1 ⊢; linarith only [c1, a2]⟩
  have bO : Bd 0 0 (1 : ℝ) := ⟨by norm_num, by norm_num⟩
  have bV : Bd 129 0 (1 / c) := (bO.div bB).mono (by norm_num) (by norm_num)
  have bU : Bd 130 0 (1 / (a + c)) := (bO.div baB).mono (by norm_num) (by norm_num)
  have V := n1.div hC cp (bV.mid (by norm_num) (by norm_num)) (by norm_num)
  have AB := Nr.add (aA.mono (m := 1) (by norm_num) le_rfl) hC (baB.mid (by norm_num) (by norm_num)) (by norm_num)
  have U := n1.div AB baB.pos (bU.mid (by norm_num) (by norm_num)) (by norm_num)
  have ba : Bd 149 1 a := ⟨a0, by rw [pow_one]; exact a2⟩
  have H := aA.mul V ((ba.mul bV).mid (by norm_num) (by norm_num)) (by norm_num)
  have v8 : 1 / c ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) c0
  have u8 : 1 / (a + c) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith only [c0, ap])
  have h8 : a * (1 / c) ≤ 1 / 4 := (mul_le_mul a2 v8 bV.pos.le (by norm_num)).trans (by norm_num)
  obtain ⟨LA, la0, la1⟩ := la_near (H.mono (by norm_num) le_rfl) (le_trans (by norm_num) (ba.mul bV).1) h8
  have C := csF_near U (V.mono (by norm_num) le_rfl) bU.1 u8 (bV.mono (k := 130) (by norm_num) le_rfl).1 v8
  set lam := Real.log (1 + a * (1 / c)) / (a * (1 / c)) with hlam
  have h12 : Ab 0 (c64 wHalf) (1 / 2) (1 / 2) := by
    obtain ⟨f, v⟩ := of_decodes half_ok
    exact ⟨f, by rw [abs_of_pos (by norm_num)], by rw [v]; norm_num⟩
  have R1 := LA.subK (K := 3) (e := 1) (n1.mono (m := 30) (by norm_num) le_rfl) (m1 (by norm_num) (by norm_num))
    (by rw [abs_le]; constructor <;> linarith only [la0, la1]) (by norm_num) (by norm_num)
  have R2 := (aA.mono le_rfl a2).subK (K := 2) (e := 3 / 2) h12 (m1 (by norm_num) (by norm_num))
    (by rw [abs_le]; constructor <;> linarith only [a2, ap]) (by norm_num) (by norm_num)
  have R3 := R2.mul LA (m1 (by norm_num) (by norm_num)) (by norm_num)
  have R4 := R3.mul (V.mono le_rfl v8) (m1 (by norm_num) (by norm_num)) (by norm_num)
  have R5 := (R4.mono (m := 100) (by norm_num) le_rfl).addK (K := 1) (e := 1) C (m1 (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans ((add_le_add R4.2.1 C.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have R6 := (R1.mono (m := 101) (by norm_num) le_rfl).addK (K := 1) (e := 2) R5 (m1 (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans ((add_le_add R1.2.1 R5.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  obtain ⟨l, L1, L2⟩ := lga_near hA ap a2
  have R7 := (R6.mono (m := 300) (by norm_num) le_rfl).subK (K := 1) (e := 3) L1 (m1 (by norm_num) (by norm_num))
    ((abs_sub _ _).trans ((add_le_add R6.2.1 L1.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  obtain ⟨fL, eL, l0, l9⟩ := lgc_near hC c0 c1
  set rr := lam - 1 + ((a - 1 / 2) * lam * (1 / c) + csR (1 / (a + c)) (1 / c)) - l with hrr
  have mm : |Real.log c + rr| ≤ 93 := by
    refine (abs_add_le _ _).trans ?_
    have := R7.2.1
    rw [abs_of_nonneg l0]; linarith only [l9, this]
  set Q := (((laF (A * (cN 1 / CC)) - cN 1) + ((A - c64 wHalf) * laF (A * (cN 1 / CC)) * (cN 1 / CC) + csF (cN 1 / (A + CC)) (cN 1 / CC))) - lgaF A) with hQ
  have k7 := R7.2.2
  have k : |val (lg0F CC) + val Q - (Real.log c + rr)| ≤ 1 / 2 ^ 43 * Real.log c + 5 / 4 / 2 ^ 42 := by
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add eL k7).trans ?_)
    norm_num; linarith only
  have fR := add_fin fL R7.1 (by
    have := abs_sub_abs_le_abs_sub (val (lg0F CC) + val Q) (Real.log c + rr)
    refine le_trans (b := (2 : ℝ) ^ 20) ?_ (by
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at k ⊢; linarith only [this, k, mm, l9])
  refine ⟨Real.log c + rr, fR, ?_, by rw [add_sub_cancel_left]; exact R7.2.1, ?_⟩
  · have kR := roff k
    rw [← add_val fR] at kR
    refine kR.trans ?_
    have t1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 := by norm_num
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    norm_num at t1 ⊢
    linarith only [t1, mm, l0]
  · have hl : Real.log (1 + a / c) = a / c * lam := by
      rw [hlam, ← mul_one_div a c, mul_div_cancel₀ _ (ba.mul bV).pos.ne']
    have g1 := ratio_near c0 ap hl
    have g2 := mul_le_mul_of_nonneg_left L2 ap.le
    rw [← abs_of_pos ap, ← abs_mul, abs_of_pos ap, mul_sub, mul_div_cancel₀ _ ap.ne', add_comm a 1] at g2
    rw [hrr, show a * (Real.log c + (lam - 1 + ((a - 1 / 2) * lam * (1 / c) + csR (1 / (a + c)) (1 / c)) - l)) -
        (Real.log (Real.Gamma (a + c)) - Real.log (Real.Gamma c) - Real.log (Real.Gamma (1 + a))) =
      -((a * l - Real.log (Real.Gamma (1 + a))) + (Real.log (Real.Gamma (a + c)) - Real.log (Real.Gamma c) -
        a * (Real.log c + (lam - 1) + (a - 1 / 2) * lam * (1 / c) + csR (1 / (a + c)) (1 / c)))) by ring, abs_neg]
    exact (abs_add_le _ _).trans ((add_le_add g2 g1).trans (le_of_eq (by ring)))

end Mathri.Special.BetaincInv.F32
