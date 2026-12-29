/-
The shift of the angle for `k ≤ 57/64`, `2·arctan t` with `|t| ≤ 1/8` (`Mathri.Special.Real.EllGaussAng`): `t` in a pair (`fastT`), and
`2·arctan` of a pair `(h, l)` as `2h + (h·z·p(z) + 2l(1 - z))`, `z = h²` (`atPair`).
-/
module

public import Mathri.Special.F64.EllArcStep
public import Mathri.Special.F64.DqS
public import Mathri.Special.F64.Plain
public import Mathri.Special.F64.EllPoly
public import Mathri.Special.Real.EllGaussAng
import Mathri.F64.Exact
import Mathri.Real.Atan
import Mathri.Real.ArcTiny
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real _root_.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {s c a U C K : ℝ}

/-- **`2·arctan`.** -/
theorem atPair_near (b : Bool) {t : Pair} {T S : ℝ} (fh : Fin64 t.1) (fl : Fin64 t.2) (S0 : 1 / 2 ^ 70 ≤ S) (S1 : S ≤ 2) (h1 : |val t.1| ≤ 126 / 1000)
    (h2 : |val t.1| ≤ 326 / 1000 * S) (l1 : |val t.2| ≤ 2 / 2 ^ 53 * S) (hT : |val t.1 + val t.2 - T| ≤ 1 / 2 ^ 66 * S) :
    Fin64 (atPair b t).1 ∧ Fin64 (atPair b t).2 ∧ |val (atPair b t).1| ≤ 66 / 100 * S ∧ |val (atPair b t).2| ≤ 1 / 2 ^ 52 * S ∧
      |val (atPair b t).1 + val (atPair b t).2 - 2 * arctan T| ≤ 5 / 100 / 2 ^ 53 * S := by
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) S0
  have big : (1024 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have tS : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * S := by linarith only [S0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 70))]
  have t58 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  set h := val t.1 with hh
  set l := val t.2 with hl
  have h0 := abs_nonneg h
  have l0 := abs_nonneg l
  have h20 : 0 ≤ h ^ 2 := sq_nonneg h
  have h2' : h ^ 2 ≤ 15876 / 1000000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ h0 h1 2).trans (by norm_num)
  have ah2 : |h * h| = h ^ 2 := by rw [← sq, abs_of_nonneg h20]
  -- `z`
  obtain ⟨fz, -, ez⟩ := op_mul fh fh (by rw [ah2]; linarith only [h2', big])
  rw [ah2, ← sq] at ez
  obtain ⟨fP, bP, eP⟩ := at_near b fz (h := h) (by linarith only [h1]) (by linarith only [ez, h2', t58, (by norm_num : (1 : ℝ) / 2 ^ 53 * (15876 / 1000000) ≤ 1 / 2 ^ 58 - 1 / 2 ^ 60)])
  set z := t.1 * t.1 with hz
  set P := atF b z with hP
  -- `|h|³` against `S`
  have c0 : 0 ≤ |h| * h ^ 2 := by positivity
  have c1 : |h| * h ^ 2 ≤ 5176 / 1000000 * S := by
    have := mul_le_mul h2 h2' h20 (by positivity); linarith only [this, Sp]
  -- `h·z`
  obtain ⟨fc, ec⟩ := mulN fh fz (X := h) (ex := 0) (A := |h|) (by rw [sub_self, abs_zero]) ez le_rfl (le_of_eq (abs_of_nonneg h20)) (by
    have := mul_le_mul h1 (show h ^ 2 + (1 / 2 ^ 53 * h ^ 2 + 1 / 2 ^ 1000) ≤ 1 by linarith only [h2', t58, (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 4)]) (by positivity) (by norm_num)
    linarith only [this, big])
  have tr : |h| * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 1000 := mul_le_of_le_one_left (by positivity) (by linarith only [h1])
  have ec' : |val (t.1 * z) - h * h ^ 2| ≤ 201 / 100 / 2 ^ 53 * (|h| * h ^ 2) + 3 / 2 ^ 1000 := by linarith only [ec, c0, tr]
  -- `2l`
  have v2 : ∀ {x : Binary64}, Fin64 x → |val x| ≤ 2 → Fin64 (x + x) ∧ val (x + x) = 2 * val x := by
    intro x fx hx
    have a : |val x + val x| ≤ 4 := by rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hx]
    obtain ⟨f, v, -⟩ := op_add fx fx (a.trans (by linarith only [big]))
    exact ⟨f, by rw [v, ← two_mul, roundAt_of_onGrid (onGrid_two_mul (onGrid_val fx))]⟩
  obtain ⟨fL, vL⟩ := v2 fl (by linarith only [l1, S1, (by norm_num : (2 : ℝ) / 2 ^ 53 ≤ 1)])
  obtain ⟨fH, vH⟩ := v2 fh (by linarith only [h1])
  -- `2l(1 - z)`
  have zb : |val z| ≤ 16 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val z) (h ^ 2)
    rw [abs_of_nonneg h20] at this; linarith only [this, ez, h2', t58, (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 100000)]
  have a2 : |2 * l| ≤ 4 / 2 ^ 53 * S := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [l1]
  have zl : |val z * (2 * l)| ≤ 16 / 1000 * (4 / 2 ^ 53 * S) := by rw [abs_mul]; exact mul_le_mul zb a2 (abs_nonneg _) (by norm_num)
  obtain ⟨fi, ei⟩ := pFm_spec b (neg_fin fz) fL fL (M := 4 / 2 ^ 53 * S) (by
    rw [val_neg fz, vL, neg_mul, abs_neg]; linarith only [zl, Sp]) (by rw [vL]; exact a2) (by linarith only [S1, (by norm_num : (64 : ℝ) ≤ 2 ^ 100)])
  rw [val_neg fz, vL] at ei
  set I := val (pFm b (-z) (t.2 + t.2) (t.2 + t.2)) with hI
  have ei' := abs_le.1 ei
  have zl' := abs_le.1 zl
  have a2' := abs_le.1 a2
  have Ib : |I| ≤ 41 / 10 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;> linarith only [ei'.1, ei'.2, zl'.1, zl'.2, a2'.1, a2'.2, tS, Sp]
  have zd : |(val z - h ^ 2) * (2 * l)| ≤ 1 / 2 ^ 58 * (4 / 2 ^ 53 * S) := by
    rw [abs_mul]; refine mul_le_mul ?_ a2 (abs_nonneg _) (by positivity)
    linarith only [ez, h2', t58, (by norm_num : (1 : ℝ) / 2 ^ 53 * (15876 / 1000000) ≤ 1 / 2 ^ 58 - 1 / 2 ^ 60)]
  have zd' := abs_le.1 zd
  have eI : |I - 2 * l * (1 - h ^ 2)| ≤ 1 / 2 ^ 70 * S := by
    rw [abs_le]; constructor <;> linarith only [ei'.1, ei'.2, zd'.1, zd'.2, tS, Sp]
  -- the correction
  have cP : |val (t.1 * z) * val P| ≤ 3625 / 1000000 * S := by
    have k := abs_sub_abs_le_abs_sub (val (t.1 * z)) (h * h ^ 2)
    rw [show |h * h ^ 2| = |h| * h ^ 2 by rw [abs_mul, abs_of_nonneg h20]] at k
    rw [abs_mul]
    refine (mul_le_mul (show |val (t.1 * z)| ≤ 5178 / 1000000 * S by linarith only [k, ec', c1, tS, Sp]) bP (abs_nonneg _) (by positivity)).trans ?_
    linarith only [Sp]
  obtain ⟨fo, eo⟩ := pFm_spec b fc fP fi (M := 3625 / 1000000 * S) cP (by linarith only [Ib, Sp]) (by linarith only [S1, (by norm_num : (64 : ℝ) ≤ 2 ^ 100)])
  have cd : |(val (t.1 * z) - h * h ^ 2) * val P| ≤ 141 / 100 / 2 ^ 53 * (|h| * h ^ 2) + 3 / 2 ^ 1000 := by
    rw [abs_mul]
    refine (mul_le_mul ec' bP (abs_nonneg _) (by positivity)).trans ?_
    linarith only [c0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
  set O := val (pFm b (t.1 * z) P (pFm b (-z) (t.2 + t.2) (t.2 + t.2))) with hO
  -- `arctan`
  have xb : |T - h| ≤ 201 / 100 / 2 ^ 53 * S := by
    have a := abs_le.1 hT; have b := abs_le.1 l1
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, Sp]
  have A := arctan_step (h := h) (x := T - h) h1 (by linarith only [xb, S1, (by norm_num : (201 : ℝ) / 100 / 2 ^ 53 * 2 ≤ 1 / 2 ^ 40)])
  rw [add_sub_cancel] at A
  have A2 : |T - h| * (26 / 100000 + 2 * |T - h|) ≤ 53 / 100000 / 2 ^ 53 * S := by
    refine (mul_le_mul xb (show 26 / 100000 + 2 * |T - h| ≤ 261 / 1000000 by linarith only [xb, S1, (by norm_num : (201 : ℝ) / 100 / 2 ^ 53 * 2 * 2 ≤ 1 / 1000000)]) (by positivity) (by positivity)).trans ?_
    linarith only [Sp]
  have A3 : |(h + l - T) * (1 - h ^ 2)| ≤ 1 / 2 ^ 66 * S := by
    rw [abs_mul, abs_of_nonneg (by linarith only [h2'] : 0 ≤ 1 - h ^ 2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [h20])).trans hT
  have eo' := abs_le.1 eo
  have cd' := abs_le.1 cd
  have eP' := abs_le.1 eP
  have eI' := abs_le.1 eI
  have A' := abs_le.1 (A.trans A2)
  have A3' := abs_le.1 A3
  have sum : |2 * h + O - 2 * arctan T| ≤ 49 / 1000 / 2 ^ 53 * S := by
    rw [abs_le]
    constructor <;> linarith only [eo'.1, eo'.2, cd'.1, cd'.2, eP'.1, eP'.2, eI'.1, eI'.2, A'.1, A'.2, A3'.1, A3'.2, c1, c0, tS, Sp]
  have cP' := abs_le.1 cP
  have Ib' := abs_le.1 Ib
  have Ob : |O| ≤ 3626 / 1000000 * S := by
    rw [abs_le]; constructor <;> linarith only [eo'.1, eo'.2, cP'.1, cP'.2, Ib'.1, Ib'.2, tS, Sp]
  have H2 : |2 * h| = 2 * |h| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := f2_any fH fo (by rw [vH, H2]; linarith only [h1]) (by linarith only [Ob, S1])
  rw [vH] at g3 g4 g5
  -- the sum of the pair
  have ex : |val (atPair b t).1 + val (atPair b t).2 - (2 * h + O)| ≤ 1 / 2 ^ 90 * S := by
    change |val (pF2 _ _).1 + val (pF2 _ _).2 - _| ≤ _
    rcases le_total |O| |2 * h| with q | q
    · rw [g4 q, sub_self, abs_zero]; positivity
    · refine (g5 q).trans ?_
      -- then both are tiny
      have c2 : |val (t.1 * z) * val P| ≤ 12 / 1000 * |h| + 3 / 2 ^ 1000 := by
        have k := abs_sub_abs_le_abs_sub (val (t.1 * z)) (h * h ^ 2)
        rw [show |h * h ^ 2| = |h| * h ^ 2 by rw [abs_mul, abs_of_nonneg h20]] at k
        have k2 := mul_le_mul_of_nonneg_left h2' h0
        rw [abs_mul]
        refine (mul_le_mul (show |val (t.1 * z)| ≤ 16 / 1000 * |h| + 3 / 2 ^ 1000 by linarith only [k, ec', k2, h0]) bP (abs_nonneg _) (by positivity)).trans ?_
        linarith only [h0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
      have c2' := abs_le.1 c2
      rw [H2] at q
      have O2 : |O| ≤ 12 / 1000 * |h| + 43 / 10 / 2 ^ 53 * S := by
        rw [abs_le]; constructor <;> linarith only [eo'.1, eo'.2, c2'.1, c2'.2, Ib'.1, Ib'.2, tS, Sp]
      linarith only [O2, q, tS, Sp, h0]
  refine ⟨g1, g2, ?_, ?_, ?_⟩
  · change |val (pF2 _ _).1| ≤ _
    have k := abs_sub_abs_le_abs_sub (val (pF2 (t.1 + t.1) (pFm b (t.1 * z) P (pFm b (-z) (t.2 + t.2) (t.2 + t.2)))).1) (2 * h + O)
    have k2 := abs_add_le (2 * h) O
    linarith only [k, k2, g3, Ob, H2, h2, tS, Sp]
  · have a := abs_le.1 ex
    have k2 := abs_add_le (2 * h) O
    have g3' := abs_le.1 g3
    have e1 : val (atPair b t).1 = val (pF2 (t.1 + t.1) (pFm b (t.1 * z) P (pFm b (-z) (t.2 + t.2) (t.2 + t.2)))).1 := rfl
    rw [← e1] at g3'
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, g3'.1, g3'.2, k2, Ob, H2, h2, tS, Sp]
  · have := abs_add_le (val (atPair b t).1 + val (atPair b t).2 - (2 * h + O)) (2 * h + O - 2 * arctan T)
    rw [sub_add_sub_cancel] at this
    linarith only [this, ex, sum, Sp]

end Mathri.Special.F64
