/-
`J_n` and `Y_n` by Lommel's formula, `2 ≤ n ≤ 15`: `lom_spec`, the promise for `lomB` from `XJ n/16` (`XY n/16`) to `55/2`.
-/
module

public import Mathri.Special.BesselN.F64.LomSum
public import Mathri.Special.BesselN.F64.LomAmp
public import Mathri.Special.BesselN.F64.RowPair
public import Mathri.Special.BesselN.Order
public import Mathri.Promise.Cond
import Mathri.Special.BesselN.F64.Rnd
import Mathri.Special.BesselN.F64.Cert.PairJ0
import Mathri.Special.BesselN.F64.Cert.PairJ1
import Mathri.Special.BesselN.F64.Cert.PairY0
import Mathri.Special.BesselN.F64.Cert.PairY1
import Mathri.Special.BesselJ.F64.Idx
import Mathri.F64.Ops
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Poly Mathri.Special.BesselJ Mathri.Special.BesselJ.F64 Mathri.Special.Ball
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)
open Mathri.Special.Expint.F64 (bw)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-! ## The orders 0 and 1 are at most 1 -/

private theorem en_le {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) (h : f₀ (14 / 2 ^ 4) ^ 2 + f₁ (14 / 2 ^ 4) ^ 2 ≤ 1) {x : ℝ} (hx : 7 / 8 ≤ x) : |f₀ x| ≤ 1 ∧ |f₁ x| ≤ 1 := by
  have a : AntitoneOn (fun x => f₀ x ^ 2 + f₁ x ^ 2) (Set.Ici (7 / 8)) := by
    have d : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => f₀ x ^ 2 + f₁ x ^ 2) (-(2 * f₁ x ^ 2 / x)) x := fun x hx => by
      refine (((hs.d0 x hx).pow 2).add ((hs.d1 x hx).pow 2)).congr_deriv ?_
      norm_num; field_simp; ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x hx => (d x (by have : 7 / 8 ≤ x := hx; linarith only [this])).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ici] at hx
      exact (d x (by have : 7 / 8 < x := hx; linarith only [this])).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      have x0 : 0 < x := by have : 7 / 8 < x := hx; linarith only [this]
      rw [(d x x0).deriv, neg_nonpos]; positivity
  have g : f₀ x ^ 2 + f₁ x ^ 2 ≤ _ := a (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  have g : f₀ x ^ 2 + f₁ x ^ 2 ≤ 1 := g.trans (by rw [show (7 : ℝ) / 8 = 14 / 2 ^ 4 by norm_num]; exact h)
  exact ⟨abs_le_one_iff_mul_self_le_one.2 (by linarith only [g, sq_nonneg (f₁ x), pow_two (f₀ x)]),
    abs_le_one_iff_mul_self_le_one.2 (by linarith only [g, sq_nonneg (f₀ x), pow_two (f₁ x)])⟩

private def smB (F : Ball.B × Ball.B) : Bool :=
  decide ((F.1.m.natAbs + F.1.r) ^ 2 + (F.2.m.natAbs + F.2.r) ^ 2 ≤ (2 ^ 80) ^ 2)

private theorem smB_ok {F : Ball.B × Ball.B} {u v : ℝ} (h : smB F = true) (h0 : In 80 F.1 u) (h1 : In 80 F.2 v) : u ^ 2 + v ^ 2 ≤ 1 := by
  rw [smB, decide_eq_true_eq] at h
  have k : ∀ {b : Ball.B} {u : ℝ}, In 80 b u → (2 ^ 80 * u) ^ 2 ≤ ((b.m.natAbs : ℝ) + b.r) ^ 2 := fun {b u} h => by
    have := (abs_sub_abs_le_abs_sub _ _).trans h
    refine sq_le_sq' ?_ ?_ <;> [have q := neg_abs_le (2 ^ 80 * u); have q := le_abs_self (2 ^ 80 * u)] <;>
      (rw [Nat.cast_natAbs, Int.cast_abs]; linarith only [this, q])
  have h' : ((F.1.m.natAbs : ℝ) + F.1.r) ^ 2 + ((F.2.m.natAbs : ℝ) + F.2.r) ^ 2 ≤ (2 ^ 80) ^ 2 := by exact_mod_cast h
  have a := k h0; have c := k h1
  rw [mul_pow] at a c
  refine le_of_mul_le_mul_left (a := ((2 : ℝ) ^ 80) ^ 2) ?_ (by positivity)
  linarith only [a, c, h']

theorem jR_le {x : ℝ} (hx : 7 / 8 ≤ x) : |jR 0 x| ≤ 1 ∧ |jR 1 x| ≤ 1 := by
  obtain ⟨a, c⟩ := cenJ_ok (P := 80) (N := 50) (a := 14) (j := 4) (by decide +kernel)
  exact en_le sol_j (smB_ok (F := cenJ 80 50 4 14) (by decide +kernel) a c) hx

theorem yR_le {x : ℝ} (hx : 7 / 8 ≤ x) : |yR 0 x| ≤ 1 ∧ |yR 1 x| ≤ 1 := by
  obtain ⟨a, c⟩ := cenY_ok (P := 80) (N := 50) (Nl := 50) (a := 14) (j := 4) (e := 3) (F32.gB_ok (by norm_num)) (piOK_spec (T := t2B) (by decide +kernel))
    (by decide +kernel) (by norm_num) (by norm_num)
  exact en_le sol_y (smB_ok (F := cenY 80 50 50 3 4 14 (F32.gB 80) t2B) (by decide +kernel) a c) hx

/-! ## The rows -/

/-- What the rows of `f₀` and `f₁` give at `x`. -/
def Two (b : Bool) (T0 T1 : List (BitVec 64)) (f₀ f₁ : ℝ → ℝ) (i : ℕ) (x : Binary64) : Prop :=
  ∃ E M : ℝ, 0 ≤ E ∧ E ≤ 1 / 2 ^ 57 ∧ 0 ≤ M ∧ M ≤ 1 / 64 ∧ E + 641 / 128 * M / 2 ^ 53 ≤ (ampX (val x) : ℝ) / 2 ^ 12 / 2 ^ 53 ∧
    (Fin64 (rowV b T0 i x).1 ∧ Fin64 (rowV b T0 i x).2 ∧ |val (rowV b T0 i x).1 + val (rowV b T0 i x).2 - f₀ (val x)| ≤ E ∧ |val (rowV b T0 i x).2| ≤ M) ∧
    (Fin64 (rowV b T1 i x).1 ∧ Fin64 (rowV b T1 i x).2 ∧ |val (rowV b T1 i x).1 + val (rowV b T1 i x).2 - f₁ (val x)| ≤ E ∧ |val (rowV b T1 i x).2| ≤ M)

private theorem two_of {b : Bool} {T0 T1 : List (BitVec 64)} {f₀ f₁ : ℝ → ℝ} {i : ℕ} {x : Binary64} {B : ℚ × ℚ} (fx : Fin64 x) (h0 : (B.1 : ℝ) ≤ val x) (h1 : val x ≤ B.2)
    {e m : ℕ} (H0 : PairOK e m f₀ T0 i B) (H1 : PairOK e m f₁ T1 i B) (he : e ≤ 100) (hm : m ≤ 10000)
    (h : ((2 ^ 9 * e + 641 * m / 128 + 1 : ℕ) : ℝ) ≤ ampX (val x) * 2 ^ 8) : Two b T0 T1 f₀ f₁ i x := by
  have e1 : (e : ℝ) ≤ 100 := by exact_mod_cast he
  have m1 : (m : ℝ) ≤ 10000 := by exact_mod_cast hm
  have k := (Nat.lt_floor_add_one ((641 * m : ℕ) / (128 : ℕ) : ℝ)).le
  rw [Nat.floor_div_eq_div] at k
  push_cast at k h
  exact ⟨e / 2 ^ 64, m / 2 ^ 20, by positivity, by linarith only [e1], by positivity, by linarith only [m1], by linarith only [h, k], H0 b fx h0 h1, H1 b fx h0 h1⟩

theorem rows_j (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 19 / 16 ≤ val x) (h1 : val x ≤ 55 / 2) :
    Two b Data.J0T Data.J1T (jR 0) (jR 1) ((ixJ b x).toNat % 128) x := by
  obtain ⟨i, i1, e, l, u⟩ := ixJ_spec b fx (by linarith only [h0]) (by linarith only [h1])
  rw [e, Nat.mod_eq_of_lt (by omega)]
  have q : ∀ k : ℕ, ((bJ k).2 : ℝ) = (2 * k + 1) * piQ / 16 + 1 / 2 ^ 20 := fun k => by unfold bJ; push_cast; ring
  have q' : ∀ k : ℕ, ((bJ k).1 : ℝ) = (2 * k - 1) * piQ / 16 - 1 / 2 ^ 20 := fun k => by unfold bJ; push_cast; ring
  have pq : (piQ : ℝ) = 884279719003555 / 2 ^ 48 := by unfold piQ; push_cast; ring
  have u' := u; have l' := l
  rw [q, pq] at u'
  rw [q', pq] at l'
  have i2 : 2 < i := by have : (2 : ℝ) < i := by linarith only [u', h0]
                        exact_mod_cast this
  have i3 : i < 71 := by have : (i : ℝ) < 71 := by linarith only [l', h1]
                         exact_mod_cast this
  rcases lt_or_ge i 17 with c | c
  · refine two_of fx l u (Cert.PairJ0.near i i2 c) (Cert.PairJ1.near i i2 c) (by norm_num) (by norm_num) ?_
    have : (i : ℝ) ≤ 16 := by exact_mod_cast Nat.lt_succ_iff.1 c
    rw [ampX, ite_eq_left (by linarith only [u', this])]; norm_num
  rcases lt_or_ge i 31 with d | d
  · refine two_of fx l u (Cert.PairJ0.mid i c d) (Cert.PairJ1.mid i c d) (by norm_num) (by norm_num) ?_
    have : (i : ℝ) ≤ 30 := by exact_mod_cast Nat.lt_succ_iff.1 d
    rw [ampX]
    split_ifs with g g'
    · norm_num
    · norm_num
    · exact absurd (by linarith only [u', this]) g'
  · refine two_of fx l u (Cert.PairJ0.far i d i3) (Cert.PairJ1.far i d i3) (by norm_num) (by norm_num) ?_
    rw [ampX]; split_ifs <;> norm_num

theorem rows_y (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 7 / 8 < val x) (h1 : val x ≤ 55 / 2) :
    Two b Data.Y0T Data.Y1T (yR 0) (yR 1) ((ixY b (bw x) x).toNat % 128) x := by
  obtain ⟨i, i1, e, l, u⟩ := ixY_spec b fx (by linarith only [h0]) (by linarith only [h1])
  rw [e, Nat.mod_eq_of_lt (by omega)]
  have pq : (piQ : ℝ) = 884279719003555 / 2 ^ 48 := by unfold piQ; push_cast; ring
  have q : ∀ k : ℕ, 24 ≤ k → ((bY k).2 : ℝ) = (2 * (k - 14 : ℕ) + 1) * piQ / 16 + 1 / 2 ^ 20 := fun k hk => by
    unfold bY
    rw [ite_eq_right (by omega)]
    split_ifs with g
    · subst g; unfold bJ; push_cast; ring
    · unfold bJ; push_cast; ring
  have q' : ∀ k : ℕ, 25 ≤ k → ((bY k).1 : ℝ) = (2 * (k - 14 : ℕ) - 1) * piQ / 16 - 1 / 2 ^ 20 := fun k hk => by
    unfold bY
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold bJ; push_cast; ring
  have i2 : 6 ≤ i := by
    by_contra c
    have c' : i ≤ 5 := by omega
    have : ((bY i).2 : ℝ) ≤ 7 / 8 := by
      have : (bY i).2 ≤ 7 / 8 := by interval_cases i <;> decide +kernel
      exact ((Rat.cast_le (K := ℝ)).2 this).trans_eq (by norm_num)
    linarith only [this, u, h0]
  have small : i < 31 → val x < 13 / 2 := fun c => by
    refine lt_of_le_of_lt u ?_
    have : (bY i).2 < 13 / 2 := by interval_cases i <;> decide +kernel
    exact ((Rat.cast_lt (K := ℝ)).2 this).trans_eq (by norm_num)
  rcases lt_or_ge i 31 with c | c
  · refine two_of fx l u (Cert.PairY0.near i i2 c) (Cert.PairY1.near i i2 c) (by norm_num) (by norm_num) ?_
    rw [ampX, ite_eq_left (small c)]; norm_num
  have u' := u; have l' := l
  rw [q i (by omega), pq] at u'
  rw [q' i (by omega), pq] at l'
  have i3 : i < 85 := by
    have : ((i - 14 : ℕ) : ℝ) < 71 := by linarith only [l', h1]
    have : i - 14 < 71 := by exact_mod_cast this
    omega
  rcases lt_or_ge i 45 with d | d
  · refine two_of fx l u (Cert.PairY0.mid i c d) (Cert.PairY1.mid i c d) (by norm_num) (by norm_num) ?_
    have : ((i - 14 : ℕ) : ℝ) ≤ 30 := by exact_mod_cast (by omega : i - 14 ≤ 30)
    rw [ampX]
    split_ifs with g g'
    · norm_num
    · norm_num
    · exact absurd (by linarith only [u', this]) g'
  · refine two_of fx l u (Cert.PairY0.far i d i3) (Cert.PairY1.far i d i3) (by norm_num) (by norm_num) ?_
    rw [ampX]; split_ifs <;> norm_num

/-! ## The error of the formula -/

theorem lomV_ok (b : Bool) {f₀ f₁ : ℝ → ℝ} {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : (XY n : ℝ) / 16 ≤ val x) (h1 : val x ≤ 28)
    (hA : Amp (ampX (val x)) f₀ f₁ n (val x)) (F0 : |f₀ (val x)| ≤ 1) (F1 : |f₁ (val x)| ≤ 1) {T0 T1 : List (BitVec 64)} {i : ℕ} (hT : Two b T0 T1 f₀ f₁ i x)
    {o : Prop} [Decidable o] (ho : o ↔ loO n = 0) :
    let s := lomV b (rowV b T1 i x) (rowV b T0 i x) (polD b (List.ofFn fun k : Fin 8 => word (lomWd n k)) (nrmD (pmul b (recD b x) (recD b x))))
      (polD b (List.ofFn fun k : Fin 8 => word (lomWd n (8 + k))) (nrmD (pmul b (recD b x) (recD b x)))) (recD b x) o
    Fin64 (s.1 + s.2) ∧ |val (s.1 + s.2) - sN f₀ f₁ n (val x)| ≤ ulp (sN f₀ f₁ n (val x)) + 1 / 2 ^ 53 * |dN f₀ f₁ n (val x)| := by
  intro s
  have x14 : 14 ≤ XY n := by unfold XY; omega
  have X14 : (14 : ℝ) ≤ XY n := by exact_mod_cast x14
  have x0 : 7 / 8 ≤ val x := by linarith only [X14, h0]
  have xp : 0 < val x := by linarith only [x0]
  obtain ⟨E, M, E0, E1, M0, M1, EM, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hT
  have I := recD_ok b fx x0 (by linarith only [h1])
  rw [Amp, sN_lom] at hA
  rw [sN_lom]
  set r := 1 / val x with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 8 / 7 := by rw [hr, div_le_iff₀ xp]; linarith only [x0]
  have r2 : 1 / 32 ≤ r := by rw [hr]; exact one_div_le_one_div_of_le xp (by linarith only [h1])
  have r3 : r ≤ 16 / (XY n : ℝ) := by
    rw [hr, div_le_div_iff₀ xp (by linarith only [X14])]; linarith only [h0]
  obtain ⟨P, Q, eP, eQ, P1, Q1, p, q⟩ := pol_ok b h2 h15 r0 r3 (sqr_ok b r2 r1 I)
  have one : Pb (word 0x3ff0000000000000, word 0) 1 (1 * (1 + 1 / 2 ^ 50)) (1 / 2 ^ 51) (1 / 2 ^ 101) := by
    have h := Pb.single one_ok.1 w0_ok.1 w0_ok.2 (A := 1) (by rw [one_ok.2, abs_one])
    rw [one_ok.2] at h
    exact h.mono (by norm_num) (by positivity) (by positivity)
  have l2 : loO n < 2 := Nat.mod_lt _ (by norm_num)
  -- the products with `1/x`
  have P' := mulIv_ok (r := if o then 1 else r) (i := if o then (word 0x3ff0000000000000, word 0) else recD b x) b P1 p
    (by split_ifs; exacts [zero_le_one, r0.le]) (by split_ifs; exacts [by norm_num, r1]) (by split_ifs; exacts [one, I])
  have Q' := mulIv_ok (r := if o then r else 1) (i := if o then recD b x else (word 0x3ff0000000000000, word 0)) b Q1 q
    (by split_ifs; exacts [r0.le, zero_le_one]) (by split_ifs; exacts [r1, by norm_num]) (by split_ifs; exacts [I, one])
  have eP' : P * (if o then 1 else r) = ev (lomP n) r := by
    rw [eP]; by_cases h : o
    · rw [ite_eq_left h, ho.1 h]; ring
    · rw [ite_eq_right h, show loO n = 1 by have := mt ho.2 h; omega]; ring
  have eQ' : Q * (if o then r else 1) = ev (lomQ n) r := by
    rw [eQ]; by_cases h : o
    · rw [ite_eq_left h, ho.1 h]; ring
    · rw [ite_eq_right h, show loO n = 1 by have := mt ho.2 h; omega]; ring
  rw [eP'] at P'
  rw [eQ'] at Q'
  set p1 := ev (lomP n) r
  set q1 := ev (lomQ n) r
  have U := mulF_ok b P'.2 P'.1 (F := f₁ (val x)) (by linarith only [F1]) E0 E1 M0 M1 b1 b2 b3 b4
  have V := mulF_ok b Q'.2 Q'.1 (F := f₀ (val x)) (by linarith only [F0]) E0 E1 M0 M1 a1 a2 a3 a4
  have p0 := abs_nonneg p1; have q0 := abs_nonneg q1
  have p24 := P'.2; have q24 := Q'.2
  have big : (2 : ℝ) ^ 30 ≤ 2 ^ 900 := by norm_num
  have S := U.addP V (S := (|p1| + |q1|) * (13 / 8) + 1 / 2 ^ 59) (by linarith only [p24, big]) (by linarith only [q24, big]) (by linarith only [p24, big]) (by linarith only [q24, big])
    ((tri2 U.h V.h).trans (by linarith only)) (by linarith only [p24, q24, big])
  change Pb s _ _ _ _ at S
  have T : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 90 := by norm_num
  have e := S.e
  have K0 : 0 ≤ 1 / 2 ^ 53 * |dN f₀ f₁ n (val x)| := by positivity
  have EM' := mul_le_mul_of_nonneg_left EM (add_nonneg p0 q0)
  have e' : |val s.1 + val s.2 - (p1 * f₁ (val x) + q1 * f₀ (val x))| ≤ (ampX (val x) / 2 ^ 12 * (|p1| + |q1|) + 1 / 2 ^ 9) / 2 ^ 53 :=
    e.trans (by linarith only [EM', p24, q24, p0, q0, T])
  have sz : |val s.1 + val s.2| ≤ 2 ^ 1000 := by
    refine (tri2 S.h S.l).trans ?_
    have T' : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [p24, q24, p0, q0, T, T', show (2 : ℝ) ^ 30 ≤ 2 ^ 1000 by norm_num]
  obtain ⟨f, v, -⟩ := op_add S.fh S.fl sz
  refine ⟨f, ?_⟩
  rw [v]
  refine rnd_lim (e'.trans ?_) K0
  have lim : max ((|p1 * f₁ (val x) + q1 * f₀ (val x)| + |dN f₀ f₁ n (val x)|) / 2) |dN f₀ f₁ n (val x)| / 2 ^ 53 =
      rlim (p1 * f₁ (val x) + q1 * f₀ (val x)) (1 / 2 ^ 53 * |dN f₀ f₁ n (val x)|) := by
    rw [rlim, ← max_div_div_right (show (0 : ℝ) ≤ 2 ^ 53 by positivity)]
    congr 1 <;> ring
  rw [← lim]
  have m0 : 0 ≤ max ((|p1 * f₁ (val x) + q1 * f₀ (val x)| + |dN f₀ f₁ n (val x)|) / 2) |dN f₀ f₁ n (val x)| := le_max_of_le_right (abs_nonneg _)
  linarith only [hA, m0]

end Mathri.Special.BesselN.F64
