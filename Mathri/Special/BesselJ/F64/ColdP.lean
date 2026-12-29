/-
The sum `x·(128/π)·(π/128) + Y·C(Y²)` of the cold path of the binary64 Bessel functions, on pairs: `cProg`, and the check `coldOK` of
its error against the distance to a zero.
-/
module

public import Mathri.Special.BesselJ.F64.FarCold
public import Mathri.Special.BesselI.F64.Root
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathri.F64.TwoProd
import Mathri.F64.Err
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Special.BesselI.F64

set_option exponentiation.threshold 2000

/-- `1 - xy`, for `xy` near `1`. -/
theorem rsE_near (b : Bool) {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c) (vc : val c = 1) (hx : |val x| ≤ 4) (hy : |val y| ≤ 4)
    (h : |1 - val x * val y| ≤ 9 / 16 / 2 ^ 52) :
    Fin64 (rsE b x y c) ∧ |val (rsE b x y c) - (1 - val x * val y)| ≤ 19 / 32 / 2 ^ 105 := by
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have T : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hxy : |val x * val y| ≤ 2 := by
    have := abs_sub (1 : ℝ) (1 - val x * val y)
    rw [sub_sub_cancel, abs_one] at this
    linarith only [this, h]
  cases b
  · have fp := mul_fin fx fy (hxy.trans (by linarith only [T]))
    have ep := roundAt_err (val x * val y)
    rw [← mul_val fp, u_val] at ep
    obtain ⟨f2, e2⟩ := mulE_err300 false fx fy (hx.trans (by norm_num)) (hy.trans (by norm_num)) (hxy.trans (by norm_num))
    generalize 1 / 2 ^ 1000 = z1 at hη z
    obtain ⟨p1, p2⟩ := abs_le.1 ep
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have q1 : |1 - val (x * y)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith only [p1, p2, h1, h2, hxy, hη, z]
    obtain ⟨q2, q3⟩ := abs_le.1 q1
    have g1 := onGrid_val fc
    rw [vc] at g1
    have g : OnGrid (val c - val (x * y)) := by
      rw [vc, ← sterbenz g1 (onGrid_val fp) (by linarith only [q3]) (by linarith only [q2])]; exact onGrid_roundAt _
    have f3 := sub_fin fc fp (by rw [vc]; linarith only [q1, T])
    have v3 := sub_exact f3 g
    rw [vc] at v3
    have k : |val (c - x * y) - val (mulE false x y (x * y)) - (1 - val x * val y)| ≤ 1 / 2 ^ 300 := by
      rw [v3, abs_sub_comm, show 1 - val x * val y - (1 - val (x * y) - val (mulE false x y (x * y))) =
        val (mulE false x y (x * y)) - (val x * val y - val (x * y)) by ring]; exact e2
    have k2 := abs_le_of_sub k
    have f4 := sub_fin f3 f2 (by linarith only [k2, h, T])
    have r := roundAt_err (val (c - x * y) - val (mulE false x y (x * y)))
    rw [← sub_val f4, u_val] at r
    simp only [rsE, Bool.false_eq_true, ite_false]
    refine ⟨f4, ?_⟩
    have a := abs_sub_le (val (c - x * y - mulE false x y (x * y))) (val (c - x * y) - val (mulE false x y (x * y))) (1 - val x * val y)
    linarith only [a, r, k, k2, h, hη, z]
  · have e : val (-x) * val y + val c = 1 - val x * val y := by rw [val_neg fx, vc]; ring
    have f := fma_fin (neg_fin fx) fy fc (by rw [e]; linarith only [h, T])
    have r := roundAt_err (val (-x) * val y + val c)
    rw [← fma_val f, e, u_val] at r
    simp only [rsE, ite_true, ma]
    exact ⟨f, by linarith only [r, h, hη, z]⟩

/-- The pair `(Y, Y·e)` for `t`: `Y = t·By`, with `y` the rounded `1/B` and `e` its residual. -/
theorem yP_spec {Y e : Binary64} {t r : ℝ} (fY : Fin64 Y) (fe : Fin64 e) (t0 : 0 < t) (t1 : t ≤ 8 / 11) (vY : val Y = t * (1 - r))
    (hr : |r| ≤ 9 / 16 / 2 ^ 52) (he : |val e - r| ≤ 19 / 32 / 2 ^ 105) :
    Fin64 (Y * e) ∧ |val (Y * e)| ≤ t * (38 / 2 ^ 58) + 1 / 2 ^ 300 ∧ |val Y + val (Y * e) - t| ≤ t * (1 / 2 ^ 104) + 1 / 2 ^ 300 := by
  have T : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hη' : η ≤ 1 / 2 ^ 300 := by norm_num [η]
  have ea := abs_le_of_sub he
  have p1 : |val Y * val e| ≤ t * (37 / 64 / 2 ^ 52) := by
    have k : |1 - r| ≤ 1 + 1 / 2 ^ 52 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [hr])
    have := mul_le_mul k (ea.trans (add_le_add hr (le_refl _))) (abs_nonneg _) (by positivity)
    rw [vY, mul_assoc, abs_mul, abs_of_pos t0, abs_mul]
    refine mul_le_mul_of_nonneg_left (this.trans (by norm_num)) t0.le
  have f := mul_fin fY fe (p1.trans (by linarith only [t1, T]))
  have q := roundAt_err (val Y * val e)
  rw [← mul_val f, u_val] at q
  refine ⟨f, ?_, ?_⟩
  · have := abs_le_of_sub q
    linarith only [this, p1, hη', t0]
  · have rr := mul_le_mul hr hr (abs_nonneg _) (by norm_num)
    have k : |(val e - r) * (1 - r) - r * r| ≤ 7 / 6 * (19 / 32) / 2 ^ 105 + 1 / 3 / 2 ^ 104 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have k : |1 - r| ≤ 7 / 6 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [hr])
      have := mul_le_mul he k (abs_nonneg _) (by positivity)
      linarith only [this, rr]
    have k' := mul_le_mul_of_nonneg_left k t0.le
    rw [← abs_of_pos t0, ← abs_mul, abs_of_pos t0] at k'
    rw [show val Y + val (Y * e) - t = (val (Y * e) - val Y * val e) + t * ((val e - r) * (1 - r) - r * r) by rw [vY]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [q, p1, k', hη', t0]

/-! ## The program -/

/-- `C(T)`, with `T` the last variable. -/
def horn : List (ℕ × ℕ) → PE
  | [] => .c 0 0
  | [c] => .c c.1 c.2
  | c :: d :: cs => .add (.c c.1 c.2) (.mul (.v 0) (horn (d :: cs)))

/-- What it stands for. -/
noncomputable def hornR : List (ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => val (SL.word c.1) + val (SL.word c.2) + t * hornR cs t

theorem horn_real : ∀ (c : ℕ × ℕ) (cs : List (ℕ × ℕ)) (Xs : List ℝ), (horn (c :: cs)).real Xs = hornR (c :: cs) (Xs.getD 0 0)
  | c, [], Xs => by simp [horn, hornR, PE.real]
  | c, d :: cs, Xs => by rw [horn, PE.real, PE.real, PE.real, horn_real d cs Xs]; rfl

/-- `V·π/128 + Y·C(Y²)`, on the pairs of `V` and of `Y`. -/
def cProg (cs : List (ℕ × ℕ)) : PE :=
  .lt (.mul (.v 1) (.v 1)) (.add (.mul (.v 1) (.c 0x3f9921fb54442d18 0x3c31a62633145c07)) (.mul (.v 2) (horn cs)))

/-- The bounds of `V` (`svP_spec`) and of `Y` (`yP_spec`), from those of `|V|` and `t` in units of `2^-256`. -/
def pvX (m : ℕ) : PV := ⟨m, 129 * m / 2 ^ 60 + 2 ^ 153 + 1, 33 * m / 2 ^ 111 + 2 ^ 100 + 1⟩
def pvY (m : ℕ) : PV := ⟨m, 38 * m / 2 ^ 58 + 2, m / 2 ^ 104 + 2⟩

/-- With `|V| ≤ mX` and `t ≤ mY`: the error of the sum, with those of `π/128` and of the reduction, is at most `18/2^59·H` and its low word at most `H/16`. -/
def coldOK (cs : List (ℕ × ℕ)) (mX mY H : ℕ) : Bool :=
  match (cProg cs).iv [pvX mX, pvY mY] with
  | some r => Nat.ble ((r.e + mX / 2 ^ 113 + 2 ^ 121 + 1) * 2 ^ 59) (18 * H) && Nat.ble (r.l * 16) H
  | none => false

private theorem cd {a : ℝ} {m n : ℕ} (hn : 0 < n) (h : a * 2 ^ 256 * n ≤ m) : a * 2 ^ 256 ≤ ((m / n + 1 : ℕ) : ℝ) := by
  have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := m) hn).le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast at k ⊢
  refine le_of_mul_le_mul_right ?_ hn'
  linarith only [k, h]

/-- The pair of `π/128`. -/
private theorem pi_pair : |val (SL.word 0x3f9921fb54442d18) + val (SL.word 0x3c31a62633145c07) - Real.pi / 128| ≤ 1 / 2 ^ 113 := by
  obtain ⟨-, v1⟩ := of_decodes (w := 0x3f9921fb54442d18) (q := 0x1921fb54442d18 / 2 ^ 58) (by decide +kernel)
  obtain ⟨-, v2⟩ := of_decodes (w := 0x3c31a62633145c07) (q := 0x11a62633145c07 / 2 ^ 112) (by decide +kernel)
  have a := Mathri.Real.piLo1300_lt
  have b := Mathri.Real.lt_piHi1300
  have a' : 128 * ((0x1921fb54442d18 / 2 ^ 58 : ℚ) + 0x11a62633145c07 / 2 ^ 112 - 1 / 2 ^ 113) ≤ Mathri.Real.piLo1300 := by decide +kernel
  have b' : Mathri.Real.piHi1300 ≤ 128 * ((0x1921fb54442d18 / 2 ^ 58 : ℚ) + 0x11a62633145c07 / 2 ^ 112 + 1 / 2 ^ 113) := by decide +kernel
  have a' := (Rat.cast_le (K := ℝ)).2 a'
  have b' := (Rat.cast_le (K := ℝ)).2 b'
  show |val (ExecFloat.Binary.ofNatBits _) + val (ExecFloat.Binary.ofNatBits _) - _| ≤ _
  rw [v1, v2, abs_le]
  push_cast at a' b' ⊢
  constructor <;> linarith only [a, b, a', b']

theorem coldOK_spec (b : Bool) {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} {mX mY H : ℕ} (h : coldOK (c :: cs) mX mY H = true) {X Y : Binary64 × Binary64} {V t : ℝ}
    (f1 : Fin64 X.1) (f2 : Fin64 X.2) (x1 : |val X.2| ≤ 129 / 2 ^ 60 * |V| + 1 / 2 ^ 103) (x2 : |val X.1 + val X.2 - V| ≤ 33 / 2 ^ 111 * |V| + 1 / 2 ^ 156)
    (g1 : Fin64 Y.1) (g2 : Fin64 Y.2) (t0 : 0 < t) (y1 : |val Y.2| ≤ t * (38 / 2 ^ 58) + 1 / 2 ^ 300) (y2 : |val Y.1 + val Y.2 - t| ≤ t * (1 / 2 ^ 104) + 1 / 2 ^ 300)
    (hV : |V| * 2 ^ 256 ≤ mX) (ht : t * 2 ^ 256 ≤ mY)
    {ε : ℝ} (hε : |ε| ≤ 1 / 2 ^ 130) :
    let w := (cProg (c :: cs)).run b [X, Y]
    Fin64 w.1 ∧ Fin64 w.2 ∧ |val w.2| * 2 ^ 256 ≤ H / 16 ∧
      |val w.1 + val w.2 - ((V + ε) * (Real.pi / 128) + t * hornR (c :: cs) (t * t))| * 2 ^ 256 ≤ 18 / 2 ^ 59 * H := by
  intro w
  unfold coldOK at h
  split at h
  swap
  · exact absurd h Bool.false_ne_true
  rename_i r hr
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have gX : (pvX mX).Good X V := by
    refine ⟨f1, f2, hV, ?_, ?_⟩
    · have := cd (a := 129 / 2 ^ 60 * |V|) (m := 129 * mX) (n := 2 ^ 60) (by positivity) (by push_cast; linarith only [hV])
      have k := mul_le_mul_of_nonneg_right x1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      simp only [pvX]; push_cast at this ⊢; linarith only [this, k]
    · have := cd (a := 33 / 2 ^ 111 * |V|) (m := 33 * mX) (n := 2 ^ 111) (by positivity) (by push_cast; linarith only [hV])
      have k := mul_le_mul_of_nonneg_right x2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      simp only [pvX]; push_cast at this ⊢; linarith only [this, k]
  have gY : (pvY mY).Good Y t := by
    refine ⟨g1, g2, by rw [abs_of_pos t0]; exact ht, ?_, ?_⟩
    · have := cd (a := t * (38 / 2 ^ 58)) (m := 38 * mY) (n := 2 ^ 58) (by positivity) (by push_cast; linarith only [ht])
      have k := mul_le_mul_of_nonneg_right y1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      simp only [pvY]; push_cast at this ⊢; linarith only [this, k]
    · have := cd (a := t * (1 / 2 ^ 104)) (m := mY) (n := 2 ^ 104) (by positivity) (by push_cast; linarith only [ht])
      have k := mul_le_mul_of_nonneg_right y2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      simp only [pvY]; push_cast at this ⊢; linarith only [this, k]
  have G := PE.sound b (cProg (c :: cs)) (as := [pvX mX, pvY mY]) (xs := [X, Y]) (Xs := [V, t]) ⟨gX, gY, trivial⟩ hr
  have e : (cProg (c :: cs)).real [V, t] = V * (val (SL.word 0x3f9921fb54442d18) + val (SL.word 0x3c31a62633145c07)) + t * hornR (c :: cs) (t * t) := by
    simp only [cProg, PE.real, horn_real]; rfl
  have h1 : ((r.e : ℝ) + (mX / 2 ^ 113 : ℕ) + 2 ^ 121 + 1) * 2 ^ 59 ≤ 18 * H := by exact_mod_cast h.1
  have h2 : (r.l : ℝ) * 16 ≤ H := by exact_mod_cast h.2
  refine ⟨G.f1, G.f2, G.l.trans (by linarith only [h2]), ?_⟩
  have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := mX) (b := 2 ^ 113) (by positivity)).le
  push_cast at k
  have d1 : |V * (Real.pi / 128 - (val (SL.word 0x3f9921fb54442d18) + val (SL.word 0x3c31a62633145c07)))| ≤ |V| * (1 / 2 ^ 113) := by
    rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left pi_pair (abs_nonneg V)
  have d2 : |ε * (Real.pi / 128)| ≤ 1 / 2 ^ 130 * (1 / 32) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 128)]
    exact mul_le_mul hε (by linarith only [Real.pi_le_four]) (by positivity) (by positivity)
  have g := G.e
  rw [e] at g
  generalize val (SL.word 0x3f9921fb54442d18) + val (SL.word 0x3c31a62633145c07) = P at *
  have q := (abs_sub (val w.1 + val w.2 - (V * P + t * hornR (c :: cs) (t * t))) (V * (Real.pi / 128 - P) + ε * (Real.pi / 128))).trans
    (add_le_add (le_refl _) (abs_add_le (V * (Real.pi / 128 - P)) (ε * (Real.pi / 128))))
  rw [show val w.1 + val w.2 - (V * P + t * hornR (c :: cs) (t * t)) - (V * (Real.pi / 128 - P) + ε * (Real.pi / 128)) =
    val w.1 + val w.2 - ((V + ε) * (Real.pi / 128) + t * hornR (c :: cs) (t * t)) by ring] at q
  have q := mul_le_mul_of_nonneg_right q (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  linarith only [q, g, d1, d2, hV, k, h1]

/-- `1/2`, a little more, and `2^-20`, in units of `2^-256`. -/
@[irreducible] def mHalf : ℕ := 2 ^ 255 + 2 ^ 152
@[irreducible] def h20 : ℕ := 2 ^ 236

theorem mHalf_eq : (mHalf : ℝ) = (1 / 2 + 1 / 2 ^ 104) * 2 ^ 256 := by unfold mHalf; push_cast; norm_num
theorem h20_eq : (h20 : ℝ) = 1 / 2 ^ 20 * 2 ^ 256 := by unfold h20; push_cast; norm_num

/-- The bounds of the cold path, in units of `2^-256`: `32/x ≤ mY`, `|φ| ≤ mF`, the distance `H` to a zero. Away from a zero (`2^-20`)
any of them will do. -/
def coldB (cs : List (ℕ × ℕ)) (mX mY mF H : ℕ) : Bool :=
  coldOK cs mX mY H && coldOK cs mHalf mY h20 && decide ((mF + h20) * 163 ≤ 4 * mX) && decide (2 ^ 186 ≤ H) &&
    decide (100000 * mF ≤ 853 * 2 ^ 256)

end Mathri.Special.BesselJ.F64
