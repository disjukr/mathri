/-
The rounding errors of the kernels for small `x` (`powK`, `pjK`, `pyK` of `SmallFn`), with and without FMA: their values, and `pow_ok`,
`pj_ok`, `py_ok`, where the tail of each polynomial (`horD`) comes with a bound of its error.
-/
module

public import Mathri.Special.BesselN.F64.Run
public import Mathri.Special.BesselN.F64.PairErr
public import Mathri.Special.BesselN.F64.PairDiv
public import Mathri.Special.BesselN.F64.SmallFn
public import Mathri.Special.BesselN.F64.LomErr
import Mathri.F64.Err
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-! ## Sums -/

/-- A sum of pairs whose first heads need no order. -/
def addS (p q : Binary64 × Binary64) : Binary64 × Binary64 := ((t2s p.1 q.1).1, (t2s p.1 q.1).2 + (q.2 + p.2))

/-- A double and a pair. -/
def add1 (x : Binary64) (q : Binary64 × Binary64) : Binary64 × Binary64 := ((t2s x q.1).1, (t2s x q.1).2 + q.2)

variable {p q : Binary64 × Binary64} {x : Binary64} {X Y H L e H' L' e' S : ℝ} {b : Bool}

theorem Pb.addS (hp : Pb p X H L e) (hq : Pb q Y H' L' e') (hH : H ≤ 2 ^ 60) (hH' : H' ≤ 2 ^ 60) (hL : L ≤ 2 ^ 60) (hL' : L' ≤ 2 ^ 60)
    (hS : |val p.1 + val q.1| ≤ S) (hS' : S ≤ 2 ^ 62) :
    Pb (addS p q) (X + Y) (S + S / 2 ^ 53 + 1 / 2 ^ 1000) ((S / 2 ^ 53 + (L + L')) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 990)
      (e + e' + (S / 2 ^ 53 + 3 * (L + L')) / 2 ^ 53 + 1 / 2 ^ 990) := by
  have big : (2 : ℝ) ^ 62 * 8 ≤ 2 ^ 900 := by norm_num
  have big2 : (2 : ℝ) ^ 900 * 8 ≤ 2 ^ 1000 := by norm_num
  have one : (1 : ℝ) ≤ 2 ^ 60 := one_le_pow₀ (by norm_num)
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have S0 := (abs_nonneg _).trans hS
  have a := hp.addP hq (by linarith only [hH, big, one]) (by linarith only [hH', big, one]) (by linarith only [hL, big, one]) (by linarith only [hL', big, one]) hS
    (by linarith only [hS', big])
  have w := two_err hp.fh hq.fh (hp.h.trans (by linarith only [hH, big, one])) (hq.h.trans (by linarith only [hH', big, one])) hS
  have s := tri2 hp.l hq.l
  have s' := tri2 hq.l hp.l
  obtain ⟨f1, v1, e1⟩ := op_add hp.fl hq.fl (s.trans (by linarith only [hL, hL', big, big2]))
  obtain ⟨f2, v2, -⟩ := op_add hq.fl hp.fl (s'.trans (by linarith only [hL, hL', big, big2]))
  have v : val (q.2 + p.2) = val (p.2 + q.2) := by rw [v1, v2, add_comm]
  have t := tri2 e1 s
  rw [sub_add_cancel] at t
  have t' := (tri2 w.l t).trans (show _ ≤ (2 : ℝ) ^ 1000 by linarith only [hL, hL', hS', S0, big, big2, one, sm, s])
  obtain ⟨-, v3, -⟩ := op_add w.fl f1 t'
  obtain ⟨f4, v4, -⟩ := op_add w.fl f2 (by rw [v]; exact t')
  have z : val (F64.addS p q).2 = val (padd p q).2 := v4.trans (by rw [v]; exact v3.symm)
  exact ⟨a.fh, f4, a.h, by rw [z]; exact a.l, by rw [z]; exact a.e⟩

theorem Pb.add1 (fx : Fin64 x) (hq : Pb q Y H' L' e') (hx : |val x| ≤ 2 ^ 60) (hH' : H' ≤ 2 ^ 60) (hL' : L' ≤ 2 ^ 60)
    (hS : |val x + val q.1| ≤ S) (hS' : S ≤ 2 ^ 62) :
    Pb (add1 x q) (val x + Y) (S + S / 2 ^ 53 + 1 / 2 ^ 1000) ((S / 2 ^ 53 + L') * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 990)
      (e' + (S / 2 ^ 53 + L') / 2 ^ 53 + 1 / 2 ^ 990) := by
  have big : (2 : ℝ) ^ 62 * 8 ≤ 2 ^ 900 := by norm_num
  have big2 : (2 : ℝ) ^ 900 * 8 ≤ 2 ^ 1000 := by norm_num
  have one : (1 : ℝ) ≤ 2 ^ 60 := one_le_pow₀ (by norm_num)
  have sm : (1 : ℝ) / 2 ^ 1000 * 16 ≤ 1 / 2 ^ 990 ∧ (0 : ℝ) < 1 / 2 ^ 1000 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨sm, sm0, sm1⟩ := sm
  have S0 := (abs_nonneg _).trans hS
  have w := two_err fx hq.fh (hx.trans (by linarith only [big, one])) (hq.h.trans (by linarith only [hH', big, one])) hS
  have t := tri2 w.l hq.l
  obtain ⟨f, -, e1⟩ := op_add w.fl hq.fl (t.trans (by linarith only [hL', hS', S0, big, big2, one, sm1]))
  have L0 := (abs_nonneg _).trans hq.l
  refine ⟨w.fh, f, w.h, ?_, ?_⟩
  · have := tri2 e1 t
    rw [sub_add_cancel] at this
    exact this.trans (by linarith only [t, sm, sm0, S0, L0])
  · have := tri3 e1 w.e hq.e
    change |val (t2s x q.1).1 + val ((t2s x q.1).2 + q.2) - _| ≤ _
    rw [show val ((t2s x q.1).2 + q.2) - (val (t2s x q.1).2 + val q.2) + (val (t2s x q.1).1 + val (t2s x q.1).2 - (val x + val q.1)) + (val q.1 + val q.2 - Y) =
      val (t2s x q.1).1 + val ((t2s x q.1).2 + q.2) - (val x + Y) by ring] at this
    exact this.trans (by linarith only [t, sm, sm0, S0, L0])

/-! ## The power -/

/-- A pair within `k/2^100` of `X`, in relation to `X`. -/
def RelP (p : Binary64 × Binary64) (X k : ℝ) : Prop := 1 ≤ X ∧ Pb p X (X * (1 + 1 / 2 ^ 50)) (X / 2 ^ 51) (X * k / 2 ^ 100)

theorem RelP.one : RelP (word 0x3ff0000000000000, word 0) 1 0 := by
  have h := Pb.single one_ok.1 w0_ok.1 w0_ok.2 (A := 1) (by rw [one_ok.2, abs_one])
  rw [one_ok.2] at h
  exact ⟨le_rfl, h.mono (by norm_num) (by positivity) (by positivity)⟩

theorem RelP.dbl {m : Binary64} (fm : Fin64 m) (h : 1 ≤ val m) : RelP (m, word 0) (val m) 0 := by
  have h' := Pb.single fm w0_ok.1 w0_ok.2 (A := val m) (by rw [abs_of_nonneg (by linarith only [h])])
  exact ⟨h, h'.mono (by linarith only [h]) (by positivity) (by simp)⟩

theorem RelP.mul (b : Bool) {k k' : ℝ} (hp : RelP p X k) (hq : RelP q Y k') (hX : X ≤ 2 ^ 16) (hY : Y ≤ 2 ^ 16) (k0 : 0 ≤ k) (k0' : 0 ≤ k') (k1 : k ≤ 64) (k1' : k' ≤ 64) :
    RelP (nrmD (pmul b p q)) (X * Y) (k + k' + 2) := by
  obtain ⟨X1, hp⟩ := hp
  obtain ⟨Y1, hq⟩ := hq
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 64 := by norm_num
  have m := hp.mdd b hq (by linarith only [hX, big]) (by linarith only [hX, big]) (by linarith only [hY, big]) (by linarith only [hY, big])
  have Z1 : 1 ≤ X * Y := one_le_mul_of_one_le_of_one_le X1 Y1
  have Z2 : X * Y ≤ 2 ^ 32 := (mul_le_mul hX hY (by linarith only [Y1]) (by norm_num)).trans (by norm_num)
  have Zk : X * Y * k ≤ X * Y * 64 := mul_le_mul_of_nonneg_left k1 (by linarith only [Z1])
  have Zk' : X * Y * k' ≤ X * Y * 64 := mul_le_mul_of_nonneg_left k1' (by linarith only [Z1])
  have Z0 := mul_nonneg (by linarith only [Z1] : 0 ≤ X * Y) k0
  have Z0' := mul_nonneg (by linarith only [Z1] : 0 ≤ X * Y) k0'
  have Zkk : X * Y * k * k' ≤ X * Y * 64 * 64 := mul_le_mul Zk k1' k0' (by linarith only [Z1])
  have T : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 150 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3⟩ := T
  have m := m.mono (H' := 2 ^ 33) (L' := X * Y * (10 / 2 ^ 53)) (e' := X * Y * (k + k' + 7 / 8) / 2 ^ 100) (by linarith only [Z1, Z2, T2]) (by linarith only [Z1, T1])
    (by linarith only [Z1, Zk, Zk', Z0, Z0', Zkk, T1])
  have n := m.nrm2 (S := X * Y * (1 + 1 / 2 ^ 90)) (by norm_num) (by linarith only [Z2, show (2 : ℝ) ^ 40 ≤ 2 ^ 900 by norm_num])
    (by rw [abs_of_nonneg (by linarith only [Z1])]; linarith only [Z1, Zk, Zk'])
  exact ⟨Z1, n.mono (by linarith only [Z1, T2]) (by linarith only [Z1, T3]) (by linarith only [Z1, T3])⟩

theorem RelP.mds (b : Bool) {k : ℝ} (hp : RelP p X k) (fx : Fin64 x) (h1 : 1 ≤ val x) (hx : val x ≤ 2) (hX : X ≤ 2 ^ 16) (k0 : 0 ≤ k) (k1 : k ≤ 64) :
    RelP (nrmD (mdsD b p x)) (X * val x) (k + 2) := by
  obtain ⟨X1, hp⟩ := hp
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 64 := by norm_num
  have m := hp.mds b fx (B := val x) (by rw [abs_of_nonneg (by linarith only [h1])]) (by linarith only [hX, big]) (by linarith only [hX, big]) (by linarith only [hx, big])
  have Z1 : 1 ≤ X * val x := one_le_mul_of_one_le_of_one_le X1 h1
  have Z2 : X * val x ≤ 2 ^ 32 := (mul_le_mul hX hx (by linarith only [h1]) (by norm_num)).trans (by norm_num)
  have Zk : X * val x * k ≤ X * val x * 64 := mul_le_mul_of_nonneg_left k1 (by linarith only [Z1])
  have Z0 := mul_nonneg (by linarith only [Z1] : 0 ≤ X * val x) k0
  have T : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 150 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3⟩ := T
  have m := m.mono (H' := 2 ^ 33) (L' := X * val x * (10 / 2 ^ 53)) (e' := X * val x * (k + 7 / 8) / 2 ^ 100) (by linarith only [Z1, Z2, T2]) (by linarith only [Z1, T1])
    (by linarith only [Z1, Zk, Z0, T1])
  have n := m.nrm2 (S := X * val x * (1 + 1 / 2 ^ 90)) (by norm_num) (by linarith only [Z2, show (2 : ℝ) ^ 40 ≤ 2 ^ 900 by norm_num])
    (by rw [abs_of_nonneg (by linarith only [Z1])]; linarith only [Z1, Zk])
  exact ⟨Z1, n.mono (by linarith only [Z1, T2]) (by linarith only [Z1, T3]) (by linarith only [Z1, T3])⟩

/-- The value of `powK`, the bits of `n` as propositions. -/
def powV (b : Bool) (m : Binary64) (c1 c2 c4 c8 : Prop) [Decidable c1] [Decidable c2] [Decidable c4] [Decidable c8] : Binary64 × Binary64 :=
  let one : Binary64 × Binary64 := (word 0x3ff0000000000000, word 0)
  let m2 := nrmD (prdD b m m)
  let m4 := nrmD (pmul b m2 m2)
  let m8 := nrmD (pmul b m4 m4)
  nrmD (pmul b (nrmD (mdsD b (if c2 then m2 else one) (if c1 then m else word 0x3ff0000000000000)))
    (nrmD (pmul b (if c4 then m4 else one) (if c8 then m8 else one))))

theorem powV_ok (b : Bool) {m : Binary64} (fm : Fin64 m) (h1 : 1 ≤ val m) (h2 : val m ≤ 2) {c1 c2 c4 c8 : Prop} [Decidable c1] [Decidable c2] [Decidable c4] [Decidable c8]
    {n : ℕ} (hn : n = (if c1 then 1 else 0) + (if c2 then 2 else 0) + (if c4 then 4 else 0) + (if c8 then 8 else 0)) :
    RelP (powV b m c1 c2 c4 c8) (val m ^ n) 40 := by
  have b16 : ∀ k : ℕ, k ≤ 16 → val m ^ k ≤ 2 ^ 16 := fun k hk => (pow_le_pow_left₀ (by linarith only [h1]) h2 k).trans (pow_le_pow_right₀ (by norm_num) hk)
  have one := RelP.one
  have z : RelP (nrmD (prdD b m m)) (val m ^ 2) 2 := by
    have Z1 : 1 ≤ val m ^ 2 := one_le_pow₀ h1
    have Z2 : val m ^ 2 ≤ 4 := (pow_le_pow_left₀ (by linarith only [h1]) h2 2).trans (by norm_num)
    have a : |val m| = val m := abs_of_nonneg (by linarith only [h1])
    have p := prd_err b fm fm a.le a.le (by linarith only [h2, show (2 : ℝ) ≤ 2 ^ 64 by norm_num]) (by linarith only [h2, show (2 : ℝ) ≤ 2 ^ 64 by norm_num])
    rw [← pow_two] at p
    have T : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 150 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
    obtain ⟨T1, T2, T3, T4⟩ := T
    have pm := p.mono (H' := 2 ^ 3) (L' := val m ^ 2 * (2 / 2 ^ 53)) (e' := val m ^ 2 / 2 ^ 101) (by linarith only [Z1, Z2, T2]) (by linarith only [Z1, T1]) (by linarith only [Z1, T4])
    have n := pm.nrm2 (S := val m ^ 2 * (1 + 1 / 2 ^ 90)) (by norm_num) (by linarith only [Z2, show (2 : ℝ) ^ 40 ≤ 2 ^ 900 by norm_num])
      (by rw [abs_of_nonneg (by linarith only [Z1])]; linarith only [Z1])
    exact ⟨Z1, n.mono (by linarith only [Z1, T2]) (by linarith only [Z1, T3]) (by linarith only [Z1, T3])⟩
  have m4 := z.mul b z (b16 2 (by norm_num)) (b16 2 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← pow_add] at m4
  have m8 := m4.mul b m4 (b16 4 (by norm_num)) (b16 4 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← pow_add] at m8
  norm_num at m4 m8
  have w : ∀ {p : Binary64 × Binary64} {k k' : ℝ} {i : ℕ}, RelP p (val m ^ i) k → k ≤ k' → RelP p (val m ^ i) k' := fun {p k k' i} h hk =>
    ⟨h.1, h.2.mono le_rfl le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by linarith only [h.1])) (by positivity))⟩
  have g2 : RelP (if c2 then nrmD (prdD b m m) else (word 0x3ff0000000000000, word 0)) (val m ^ (if c2 then 2 else 0)) 2 := by
    split_ifs
    · exact z
    · exact w (i := 0) (by rw [pow_zero]; exact one) (by norm_num)
  have g1 : Fin64 (if c1 then m else word 0x3ff0000000000000) ∧ val (if c1 then m else word 0x3ff0000000000000) = val m ^ (if c1 then 1 else 0) := by
    split_ifs
    · exact ⟨fm, (pow_one _).symm⟩
    · exact ⟨one_ok.1, by rw [pow_zero]; exact one_ok.2⟩
  have u := g2.mds b g1.1 (by rw [g1.2]; exact one_le_pow₀ h1) (by
    rw [g1.2]; split_ifs
    · rwa [pow_one]
    · norm_num) (b16 _ (by split_ifs <;> norm_num)) (by norm_num) (by norm_num)
  rw [g1.2, ← pow_add] at u
  have g4 : RelP (if c4 then nrmD (pmul b (nrmD (prdD b m m)) (nrmD (prdD b m m))) else (word 0x3ff0000000000000, word 0)) (val m ^ (if c4 then 4 else 0)) 6 := by
    split_ifs
    · exact m4
    · exact w (i := 0) (by rw [pow_zero]; exact one) (by norm_num)
  have g8 : RelP (if c8 then nrmD (pmul b (nrmD (pmul b (nrmD (prdD b m m)) (nrmD (prdD b m m)))) (nrmD (pmul b (nrmD (prdD b m m)) (nrmD (prdD b m m)))))
      else (word 0x3ff0000000000000, word 0)) (val m ^ (if c8 then 8 else 0)) 14 := by
    split_ifs
    · exact m8
    · exact w (i := 0) (by rw [pow_zero]; exact one) (by norm_num)
  have v := g4.mul b g8 (b16 _ (by split_ifs <;> norm_num)) (b16 _ (by split_ifs <;> norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← pow_add] at v
  have r := u.mul b v (b16 _ (by split_ifs <;> norm_num)) (b16 _ (by split_ifs <;> norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← pow_add, show (if c2 then 2 else 0) + (if c1 then 1 else 0) + ((if c4 then 4 else 0) + (if c8 then 8 else 0)) = n by rw [hn]; ring] at r
  exact w r (by norm_num)

end Mathri.Special.BesselN.F64
