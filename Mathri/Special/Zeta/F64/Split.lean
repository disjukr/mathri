/-
`q = qh + ql` for the arguments `q + n` of `zeta(s, q)`: `qh + n` is exact for `n ≤ 7` (`split`), and the logarithm
of `q + n` is that of `qh + n` plus `ql/((qh + n) ln 2)` to about `2^-96` (`dl_term`, `dl_tail`).
-/
module

public import Mathri.Special.Zeta.F64.Data
public import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.Pow.F64.CR.FastPoly
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `q` to a multiple of the last place of `q + 7`. -/
def qhF (q : Binary64) : Binary64 :=
  let A := q + d64 (wN 7)
  (q + A) - A

theorem vN : ∀ n, 1 ≤ n → n ≤ 7 → Fin64 (d64 (wN n)) ∧ val (d64 (wN n)) = n := by
  have h : ∀ n, 1 ≤ n → n ≤ 7 → decodes (wN n) n = true := by decide +kernel
  intro n h1 h2
  have := of_decodes (h n h1 h2)
  exact ⟨this.1, by rw [show val (d64 (wN n)) = ((n : ℚ) : ℝ) from this.2]; push_cast; rfl⟩

/-- **The split.** -/
theorem split {q : Binary64} (fq : Fin64 q) (q0 : 0 < val q) (q1 : val q ≤ 2 ^ 13) :
    Fin64 (qhF q) ∧ 0 ≤ val (qhF q) ∧ Fin64 (q - qhF q) ∧ val (q - qhF q) = val q - val (qhF q) ∧
      |val (q - qhF q)| ≤ 101 / 100 / 2 ^ 52 * (val q + 7) ∧ (val q < 1 / 256 → |val (q - qhF q)| ≤ 1 / 2 ^ 51) ∧
      ∀ n, 1 ≤ n → n ≤ 7 → Fin64 (qhF q + d64 (wN n)) ∧ val (qhF q + d64 (wN n)) = val (qhF q) + n := by
  obtain ⟨f7, v7⟩ := vN 7 (by norm_num) le_rfl
  push_cast at v7
  unfold qhF
  dsimp only
  have b : ∀ x : ℝ, |x| ≤ 2 ^ 20 → |x| ≤ 2 ^ 1000 := fun x h => h.trans (by norm_num)
  have e0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by
    rw [one_div, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fA, vA, eA⟩ := op_add fq f7 (b _ (by rw [v7, abs_of_pos (by linarith only [q0])]; linarith only [q1]))
  rw [v7, abs_of_pos (by linarith only [q0] : (0 : ℝ) < val q + 7)] at eA
  rw [v7] at vA
  generalize q + d64 (wN 7) = A at *
  obtain ⟨eA1, eA2⟩ := abs_le.1 eA
  have A7 : 7 ≤ val A := by
    have := Model.roundAt_mono fmt (show (7 : ℝ) ≤ val q + 7 by linarith only [q0])
    rwa [roundAt_of_onGrid (v7 ▸ onGrid_val f7), ← vA] at this
  obtain ⟨e, he⟩ := exists_mem_Ico_zpow (show 0 < val A by linarith only [A7]) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨p1, p2⟩ := he
  have g0 := two_zpow_pos (e - 52)
  have g1 : (2 : ℝ) ^ e = 2 ^ 52 * 2 ^ (e - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have g2 : (2 : ℝ) ^ (e + 1) = 2 ^ 53 * 2 ^ (e - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have g3 : (2 : ℝ) ^ (e + 2) = 2 ^ 54 * 2 ^ (e - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e2 : 2 ≤ e := by
    by_contra h
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show e + 1 ≤ 2 by omega)
    norm_num at this; linarith only [this, p2, A7]
  have e14 : e ≤ 14 := by
    by_contra h
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 15 ≤ e by omega)
    norm_num at this; linarith only [this, p1, eA2, q1, e0, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1)]
  -- `q + 7 < 2^(e+1)`
  have q7 : val q + 7 < 2 ^ (e + 1) := by
    by_contra h
    have := Model.roundAt_mono fmt (not_lt.1 h)
    rw [← vA, roundAt_of_onGrid (by simpa using onGrid_of_int 1 (e + 1) (by norm_num) (by omega))] at this
    linarith only [this, p2]
  have sum0 : 0 < val q + val A := by linarith only [q0, A7]
  obtain ⟨ft, vt, -⟩ := op_add fq fA (b _ (by
    rw [abs_of_pos sum0]; linarith only [q1, eA2, e0, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1)]))
  have ert := Model.abs_roundAt_sub_le fmt (val q + val A)
  have ult : ulp (val q + val A) ≤ 2 ^ (e + 2 - 53) := ulp_le_of_lt sum0.ne' (by omega) (by
    rw [abs_of_pos sum0, g3]; rw [g2] at p2 q7; linarith only [p2, q7, g0])
  rw [show (2 : ℝ) ^ (e + 2 - 53) = 2 * 2 ^ (e - 52) by
    rw [show e + 2 - 53 = 1 + (e - 52) by ring, zpow_add₀ (by norm_num), zpow_one]] at ult
  change |_ - _| ≤ ulp _ / 2 at ert
  rw [← vt] at ert
  have t1 : val A ≤ val (q + A) := by
    have := Model.roundAt_mono fmt (show val A ≤ val q + val A by linarith only [q0])
    rwa [roundAt_of_onGrid (onGrid_val fA), ← vt] at this
  have tiny : |val (q + A) - (val q + val A)| ≤ 2 ^ (e - 52) := ert.trans (by linarith only [ult])
  have small : val q < 1 / 256 → |val (q + A) - (val q + val A)| ≤ 1 / 2 ^ 51 := fun hq => by
    have := ulp_le_of_lt (E := 3) sum0.ne' (by norm_num) (by
      rw [abs_of_pos sum0]; norm_num; linarith only [hq, eA2, e0, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 4)])
    refine ert.trans ?_
    norm_num at this ⊢; linarith only [this]
  obtain ⟨a, ha⟩ := exists_int_of_le (onGrid_val fA) e (by rw [abs_of_pos (by linarith only [A7])]; exact p1)
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val ft) e (by
    rw [abs_of_pos (by linarith only [A7, t1])]; exact p1.trans t1)
  obtain ⟨r1, r2⟩ := abs_le.1 tiny
  generalize q + A = t at *
  have d0 : 0 ≤ val t - val A := sub_nonneg.2 t1
  have ed : val t - val A = ((m - a : ℤ) : ℝ) * 2 ^ (e - 52) := by rw [hm, ha]; push_cast; ring
  have d7 : val t - val A + 7 < 2 ^ (e + 1) + 2 ^ (e - 52) := by linarith only [r2, q7]
  have two : (2 : ℝ) ^ (e + 1) ≤ 2 ^ (15 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have sm : (2 : ℝ) ^ (e - 52) ≤ 1 := by
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  norm_num at two
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = m - a := ⟨_, rfl⟩
  rw [← hM] at ed
  have M0 : 0 ≤ M := by
    rw [ed] at d0
    exact_mod_cast nonneg_of_mul_nonneg_left d0 g0
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 52 - e = c := ⟨(52 - e).toNat, by omega⟩
  have hn : ∀ n : ℕ, (n : ℝ) = ((n * 2 ^ c : ℤ) : ℝ) * 2 ^ (e - 52) := fun n => by
    push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) c, ← hc, ← zpow_add₀ (by norm_num), show 52 - e + (e - 52) = 0 by ring, zpow_zero, mul_one]
  have grid : ∀ n : ℕ, n ≤ 7 → OnGrid (val t - val A + n) := fun n hn7 => by
    have n7 : (n : ℝ) ≤ 7 := by exact_mod_cast hn7
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : val t - val A + n = ((M + n * 2 ^ c : ℤ) : ℝ) * 2 ^ (e - 52) := by
      rw [ed]; nth_rewrite 1 [hn n]; push_cast; ring
    rw [e1]
    refine onGrid_of_int_le _ _ ?_ (by omega)
    rw [abs_of_nonneg (add_nonneg M0 (by positivity))]
    have : ((M + n * 2 ^ c : ℤ) : ℝ) * 2 ^ (e - 52) < ((2 ^ 53 + 1 : ℤ) : ℝ) * 2 ^ (e - 52) := by
      rw [← e1]; push_cast; rw [g2] at d7; linarith only [d7, n7]
    have := lt_of_mul_lt_mul_right this g0.le
    have : M + n * 2 ^ c < 2 ^ 53 + 1 := by exact_mod_cast this
    omega
  have dB : val t - val A ≤ 2 ^ 16 := by linarith only [d7, two, sm]
  obtain ⟨fd, vd, -⟩ := op_sub ft fA (b _ (by rw [abs_of_nonneg d0]; exact dB.trans (by norm_num)))
  rw [roundAt_of_onGrid (by simpa using grid 0 (by norm_num))] at vd
  generalize t - A = d at *
  rw [← vd] at d0 dB grid d7 ed
  have es : val q - val d = -(val t - (val q + val A)) := by rw [vd]; ring
  have err0 : |val q - val d| ≤ 2 ^ (e - 52) := by rw [es, abs_neg]; exact tiny
  obtain ⟨fl, vl, -⟩ := op_sub fq fd (b _ (err0.trans (sm.trans (by norm_num))))
  rw [roundAt_of_onGrid (by
    rw [show val q - val d = val q + val A - Model.roundAt fmt (val q + val A) by rw [vd, vt]; ring]
    exact add_err_onGrid (onGrid_val fq) (onGrid_val fA))] at vl
  refine ⟨fd, d0, fl, vl, ?_, ?_, ?_⟩
  · rw [vl]
    refine err0.trans ?_
    rw [g1] at p1
    linarith only [p1, eA2, e0, q0, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 20)]
  · intro h
    rw [vl, es, abs_neg]; exact small h
  · intro n n1 n7
    obtain ⟨fn, vn⟩ := vN n n1 n7
    have n7' : (n : ℝ) ≤ 7 := by exact_mod_cast n7
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨f, v, -⟩ := op_add fd fn (b _ (by
      rw [vn, abs_of_nonneg (add_nonneg d0 n0)]; exact (add_le_add dB n7').trans (by norm_num)))
    rw [vn, roundAt_of_onGrid (grid n n7)] at v
    exact ⟨f, v⟩

/-! ## The logarithm of `q + n` -/

/-- `1/ln 2`. -/
private theorem vC : Fin64 (d64 wC) ∧ |val (d64 wC) - 1 / Real.log 2| ≤ 1 / 2 ^ 55 := by
  have := of_decodes (w := wC) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [show val (d64 wC) = ((3248660424278399 / 2251799813685248 : ℚ) : ℝ) from this.2]
  push_cast
  have := abs_sub ((3248660424278399 / 2251799813685248 +
    1651415998432073 / 81129638414606681695789005144064 : ℝ) - 1 / Real.log 2)
    (1651415998432073 / 81129638414606681695789005144064)
  rw [show (3248660424278399 / 2251799813685248 + 1651415998432073 / 81129638414606681695789005144064 : ℝ) -
    1 / Real.log 2 - 1651415998432073 / 81129638414606681695789005144064 =
    3248660424278399 / 2251799813685248 - 1 / Real.log 2 by ring,
    abs_of_pos (by norm_num : (0 : ℝ) < 1651415998432073 / 81129638414606681695789005144064)] at this
  linarith only [this, Mathri.Pow.F64.Fs.C1_spec]

/-- The logarithm of `X + d`. -/
private theorem log_ratio {X d : ℝ} (X0 : 0 < X) (h : |d / X| ≤ 1 / 2 ^ 49) :
    |Real.logb 2 (X + d) - Real.logb 2 X - d / X * (1 / Real.log 2)| ≤ 1 / 2 ^ 96 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = d / X := ⟨_, rfl⟩
  rw [← hρ] at h ⊢
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have p : 0 < 1 + ρ := by linarith only [h1]
  have e : X + d = X * (1 + ρ) := by rw [hρ]; field_simp
  have l1 := Real.log_two_gt_d9
  have l0 : (0 : ℝ) < Real.log 2 := by linarith only [l1]
  rw [e, Real.logb_mul X0.ne' p.ne', add_sub_cancel_left, Real.logb, div_eq_mul_one_div, ← sub_mul, abs_mul,
    abs_of_pos (one_div_pos.2 l0)]
  have s : ρ ^ 2 ≤ (1 / 2 ^ 49) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have u1 := Real.log_le_sub_one_of_pos p
  have u2 := Real.one_sub_inv_le_log_of_pos p
  have u3 : ρ - ρ ^ 2 * 2 ≤ 1 - (1 + ρ)⁻¹ := by
    rw [show 1 - (1 + ρ)⁻¹ = ρ / (1 + ρ) by field_simp; ring, le_div_iff₀ p]
    have := mul_nonneg (sq_nonneg ρ) (show 0 ≤ 1 + 2 * ρ by linarith only [h1])
    linarith only [this]
  have b : |Real.log (1 + ρ) - ρ| ≤ 2 * (1 / 2 ^ 49) ^ 2 := by
    rw [abs_le]; constructor <;> linarith only [u1, u2, u3, s]
  have c : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ l0]; linarith only [l1]
  exact (mul_le_mul b c (one_div_pos.2 l0).le (by positivity)).trans (by norm_num)

private theorem rn (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 :=
  weaken_η (roundAt_err z)

/-- **The correction of the logarithm**, by a division or by a product with a reciprocal. -/
theorem dl {q : Binary64} (fq : Fin64 q) (q0 : 0 < val q) (q1 : val q ≤ 2 ^ 13) {n : ℕ} (n1 : 1 ≤ n) (n7 : n ≤ 7) {o : Binary64}
    (fo : Fin64 o) (vo : val o = 1) :
    let X := qhF q + d64 (wN n)
    let c := (q - qhF q) * d64 wC
    let G := fun d : Binary64 => Fin64 d ∧ |val d| ≤ 1 / 2 ^ 42 ∧
      |Real.logb 2 (val q + n) - Real.logb 2 (val X) - val d| ≤ 1 / 2 ^ 93
    G (c / X) ∧ G (c * (o / X)) := by
  intro X c G
  obtain ⟨-, h0, fl, vl, l1, -, gr⟩ := split fq q0 q1
  obtain ⟨fX, vX⟩ := gr n n1 n7
  change Fin64 X at fX
  change val X = _ at vX
  obtain ⟨fC, eC⟩ := vC
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have X1 : (val q + 7) * (10 / 75) ≤ val X := by
    rw [vX]
    have := (abs_le.1 l1).2
    rw [vl] at this
    linarith only [this, n1', q0]
  have X0 : 0 < val X := by linarith only [X1, q0]
  obtain ⟨d, hd⟩ : ∃ d, d = val (q - qhF q) := ⟨_, rfl⟩
  have ex : val q + n = val X + d := by rw [vX, hd, vl]; ring
  rw [← hd] at l1
  have ρ1 : |d / val X| ≤ 1 / 2 ^ 49 := by
    rw [abs_div, abs_of_pos X0, div_le_iff₀ X0]; linarith only [l1, X1, q0]
  have L := log_ratio X0 ρ1
  rw [← ex] at L
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = d / val X := ⟨_, rfl⟩
  rw [← hρ] at ρ1 L
  have X2 : 9 / 10 ≤ val X := by linarith only [X1, q0]
  have XB : val X ≤ 2 ^ 14 := by
    have := (abs_le.1 l1).1
    have n7' : (n : ℝ) ≤ 7 := by exact_mod_cast n7
    linarith only [this, ex, n7', q1]
  have iX : 1 / val X ≤ 10 / 9 := by rw [div_le_iff₀ X0]; linarith only [X2]
  have iX0 : 0 < 1 / val X := one_div_pos.2 X0
  have l0 : (0 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have iL : 1 / Real.log 2 ≤ 1443 / 1000 := by
    rw [div_le_iff₀ l0]; have := Real.log_two_gt_d9; linarith only [this]
  have iL0 : 0 < 1 / Real.log 2 := one_div_pos.2 l0
  generalize 1 / Real.log 2 = ℓ at *
  have aC : |val (d64 wC)| ≤ 145 / 100 := by
    have := abs_le_of_sub eC; rw [abs_of_pos iL0] at this; linarith only [this, iL]
  have dρ : d = ρ * val X := by rw [hρ]; field_simp
  have ad : |d| ≤ 1 := by
    rw [dρ, abs_mul, abs_of_pos X0]
    exact (mul_le_mul ρ1 XB X0.le (by positivity)).trans (by norm_num)
  have b1 : |d * val (d64 wC)| ≤ 145 / 100 := by
    have := pm ad aC; linarith only [this]
  have fc : Fin64 c := mul_fin fl fC (by rw [← hd]; exact b1.trans (by norm_num))
  have ec := rn (val (q - qhF q) * val (d64 wC))
  rw [← mul_val fc, ← hd] at ec
  change |val c - _| ≤ _ at ec
  have bc : |val c| ≤ 2 := by
    have := abs_le_of_sub ec; linarith only [this, b1, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 10)]
  -- `c/X` before its rounding
  have q3 : |val c / val X - ρ * ℓ| ≤ 1 / 2 ^ 100 := by
    rw [show val c / val X - ρ * ℓ = (val c - d * val (d64 wC)) * (1 / val X) + ρ * (val (d64 wC) - ℓ) by
      rw [dρ]; field_simp; ring]
    have a1 : |(val c - d * val (d64 wC)) * (1 / val X)| ≤
        (1 / 9007199254740992 * |d * val (d64 wC)| + 1 / 2 ^ 200) * (1 / val X) := by
      rw [abs_mul, abs_of_pos iX0]; exact mul_le_mul_of_nonneg_right ec iX0.le
    have a2 : |d * val (d64 wC)| * (1 / val X) = |ρ| * |val (d64 wC)| := by
      rw [abs_mul, dρ, abs_mul, abs_of_pos X0]; field_simp
    have a3 := pm ρ1 aC
    rw [abs_mul] at a3
    have a4 := pm ρ1 eC
    have a5 := abs_add_le ((val c - d * val (d64 wC)) * (1 / val X)) (ρ * (val (d64 wC) - ℓ))
    have a6 := mul_le_mul_of_nonneg_left iX (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
    linarith only [a1, a2, a3, a4, a5, a6]
  have ρℓ : |ρ * ℓ| ≤ 1 / 2 ^ 48 := by
    have := pm ρ1 ((abs_of_pos iL0).le.trans iL)
    exact this.trans (by norm_num)
  have bq := abs_le_of_sub q3
  have fin : ∀ (e : Binary64) (z : ℝ), Fin64 e → val e = Model.roundAt fmt z → |z - ρ * ℓ| ≤ 1 / 2 ^ 98 → G e := by
    intro e z fe ve hz
    have r := rn z
    rw [← ve] at r
    have t := abs_le_of_sub hz
    have t1 := abs_sub_le (val e) z (ρ * ℓ)
    have t2 : |val e - ρ * ℓ| ≤ 1 / 2 ^ 97 := by
      linarith only [r, t, t1, hz, ρℓ]
    refine ⟨fe, ?_, ?_⟩
    · have := abs_le_of_sub t2
      linarith only [this, ρℓ]
    · rw [show Real.logb 2 (val q + n) - Real.logb 2 (val X) - val e =
        (Real.logb 2 (val q + n) - Real.logb 2 (val X) - ρ * ℓ) - (val e - ρ * ℓ) by ring]
      have := abs_sub (Real.logb 2 (val q + n) - Real.logb 2 (val X) - ρ * ℓ) (val e - ρ * ℓ)
      linarith only [this, L, t2]
  have c3 : |val c / val X| ≤ 1 := by linarith only [bq, ρℓ]
  constructor
  · have f : Fin64 (c / X) := div_fin fc fX X0.ne' (c3.trans (by norm_num))
    exact fin _ _ f (div_val fX f) (q3.trans (by norm_num))
  · have f1 : Fin64 (o / X) := div_fin fo fX X0.ne' (by
      rw [vo, abs_of_pos iX0]; exact iX.trans (by norm_num))
    have e1 := rn (val o / val X)
    rw [← div_val fX f1, vo, abs_of_pos iX0] at e1
    have e2 : |val c * val (o / X) - ρ * ℓ| ≤ 1 / 2 ^ 98 := by
      rw [show val c * val (o / X) - ρ * ℓ = val c * (val (o / X) - 1 / val X) + (val c / val X - ρ * ℓ) by
        field_simp; ring]
      have a1 := pm (le_refl |val c|) e1
      have a2 : |val c| * (1 / val X) = |val c / val X| := by rw [abs_div, abs_of_pos X0]; ring
      have a3 := abs_add_le (val c * (val (o / X) - 1 / val X)) (val c / val X - ρ * ℓ)
      linarith only [a1, a2, a3, q3, bq, ρℓ, bc]
    have b3 := abs_le_of_sub e2
    have f : Fin64 (c * (o / X)) := mul_fin fc f1 ((show _ ≤ (1 : ℝ) by
      linarith only [b3, ρℓ]).trans (by norm_num))
    exact fin _ _ f (mul_val f) e2

end Mathri.Special.Zeta.F64
