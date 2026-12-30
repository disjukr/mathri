/-
The arctangent of `geoO` (`Mathri.Special.BesselN.F64.OscFn`): `atan t = t·(1 + z·(-1/3 + z·(1/5 + z·p(z))))`, `z = t²`, for the polynomial `p` of the program, within
`2^-56·t·z³` (`atan_fit`), and the rounding errors of `p` (`pA_ok`).
-/
module

public import Mathri.Special.BesselN.F64.OscAtDef
public import Mathri.Special.BesselN.F64.OscVal
import Mathri.Special.BesselN.F64.Cert.OscAt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathri.Atan.F64.CR.AccThetaSer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Poly Mathri.Special.BesselN Mathri.Special.RiemannZeta FloatLib.Floats
open Mathri.Atan (serS serS_succ)
open Mathri.IR.SL (word)

set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

private theorem aL_ev {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1 / 2) : ∀ (m k : ℕ) (s : ℤ), |(s : ℝ)| = 1 → |ev (aL s k m) z - 2 ^ 100 * (s * serS z k m)| ≤ 2
  | 0, k, s, _ => by simp [aL, ev, serS]
  | m + 1, k, s, hs => by
    have ih := aL_ev z0 z1 m (k + 1) (-s) (by push_cast; rwa [abs_neg])
    rw [aL, ev, serS_succ]
    have k0 : (0 : ℝ) < 2 * k + 1 := by positivity
    have e1 : |((2 ^ 100 / (2 * (k : ℤ) + 1) : ℤ) : ℝ) - 2 ^ 100 / (2 * k + 1)| ≤ 1 := by
      have a := Int.ediv_mul_le ((2 : ℤ) ^ 100) (show 2 * (k : ℤ) + 1 ≠ 0 by omega)
      have c := Int.lt_ediv_add_one_mul_self ((2 : ℤ) ^ 100) (show (0 : ℤ) < 2 * (k : ℤ) + 1 by omega)
      have a : ((2 ^ 100 / (2 * (k : ℤ) + 1) : ℤ) : ℝ) * (2 * k + 1) ≤ 2 ^ 100 := by exact_mod_cast a
      have c : (2 : ℝ) ^ 100 < (((2 ^ 100 / (2 * (k : ℤ) + 1) : ℤ) : ℝ) + 1) * (2 * k + 1) := by exact_mod_cast c
      rw [← le_div_iff₀ k0] at a
      rw [← div_lt_iff₀ k0] at c
      rw [abs_le]; constructor <;> linarith only [a, c]
    have e2 : |z * (ev (aL (-s) (k + 1) m) z - 2 ^ 100 * ((-s : ℤ) * serS z (k + 1) m))| ≤ 1 / 2 * 2 := by
      rw [abs_mul, abs_of_nonneg z0]; exact mul_le_mul z1 ih (abs_nonneg _) (by norm_num)
    have e3 : |(s : ℝ) * (((2 ^ 100 / (2 * (k : ℤ) + 1) : ℤ) : ℝ) - 2 ^ 100 / (2 * k + 1))| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact e1
    have := (abs_add_le _ _).trans (add_le_add e3 e2)
    rw [show (s : ℝ) * (((2 ^ 100 / (2 * (k : ℤ) + 1) : ℤ) : ℝ) - 2 ^ 100 / (2 * k + 1)) + z * (ev (aL (-s) (k + 1) m) z - 2 ^ 100 * ((-s : ℤ) * serS z (k + 1) m)) =
      ((s * (2 ^ 100 / (2 * (k : ℤ) + 1)) : ℤ) : ℝ) + z * ev (aL (-s) (k + 1) m) z - 2 ^ 100 * (s * (1 / (2 * k + 1) + -z * serS z (k + 1) m)) by push_cast; ring] at this
    linarith only [this]

private theorem trunc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ^ 2 ≤ 1 / 2) : |Real.arctan t - t * serS (t ^ 2) 0 44| ≤ 2 * t ^ 89 := by
  have t1 : t < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith only [h1])
  have hs := Real.hasSum_arctan (x := t) (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact t1)
  have ht := (hasSum_nat_add_iff' 44).mpr hs
  have he : t * serS (t ^ 2) 0 44 = ∑ i ∈ Finset.range 44, (-1) ^ i * t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
    unfold serS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    rw [neg_pow, ← pow_mul]
    ring
  rw [he]
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t) (by linarith only [h1])).mul_left (t ^ 89)
  have hb : ∀ n : ℕ, |(-1) ^ (n + 44) * t ^ (2 * (n + 44) + 1) / ((2 * (n + 44) + 1 : ℕ) : ℝ)| ≤ t ^ 89 * (t ^ 2) ^ n := fun n => by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), Nat.abs_cast]
    rw [show t ^ (2 * (n + 44) + 1) = t ^ 89 * (t ^ 2) ^ n by ring]
    exact div_le_self (by positivity) (by norm_cast; omega)
  have hi : (1 - t ^ 2)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith only [h1]) (by norm_num)]; linarith only [h1]
  have hp : t ^ 89 * (1 - t ^ 2)⁻¹ ≤ 2 * t ^ 89 := by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_le]
  exact ⟨by linarith only [hasSum_le (fun n => neg_le_of_abs_le (hb n)) hg.neg ht, hp], by linarith only [hasSum_le (fun n => le_of_abs_le (hb n)) ht hg, hp]⟩

private theorem fit_all {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 349540 / 2 ^ 20) : |pA z - ev (aL (-1) 3 41) z / 2 ^ 100| ≤ 3 / 2 ^ 58 := by
  obtain ⟨i, hi, h0, h1⟩ : ∃ i : ℕ, i < 8 ∧ (200 * i : ℝ) ≤ 4799 * z ∧ 4799 * z ≤ 200 * i + 200 := by
    refine ⟨⌊4799 * z / 200⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity)]; push_cast; linarith only [z1]
    · linarith only [Nat.floor_le (by positivity : 0 ≤ 4799 * z / 200)]
    · linarith only [Nat.lt_floor_add_one (4799 * z / 200)]
  exact atOK_spec (Cert.OscAt.all i hi) (by push_cast; linarith only [h0]) (by push_cast; linarith only [h1])

/-- **The arctangent.** -/
theorem atan_fit {t : ℝ} (t0 : 0 ≤ t) (t1 : t ^ 2 ≤ 349540 / 2 ^ 20) :
    |Real.arctan t - t * (1 + t ^ 2 * (-1 / 3 + t ^ 2 * (1 / 5 + t ^ 2 * pA (t ^ 2))))| ≤ 1 / 2 ^ 56 * (t * (t ^ 2) ^ 3) := by
  obtain ⟨z, hz⟩ : ∃ z, z = t ^ 2 := ⟨_, rfl⟩
  have z0 : 0 ≤ z := hz ▸ sq_nonneg t
  have h1 := trunc t0 (by linarith only [t1])
  have h2 := fit_all z0 (by rw [hz]; exact t1)
  have h3 := aL_ev z0 (by linarith only [t1, hz]) 41 3 (-1) (by norm_num)
  rw [show t ^ 89 = t * z ^ 44 by rw [hz]; ring, ← hz] at h1
  rw [← hz] at t1 ⊢
  rw [show serS z 0 44 = 1 - z * (1 / 3 - z * (1 / 5 - z * serS z 3 41)) by
    rw [serS_succ, serS_succ, serS_succ]; push_cast; ring] at h1
  push_cast at h3
  set S := serS z 3 41
  set E := ev (aL (-1) 3 41) z
  have h4 : |pA z + S| ≤ 7 / 2 ^ 59 := by
    have := (abs_add_le _ _).trans (add_le_add h2 (abs_mul (1 / 2 ^ 100 : ℝ) _ ▸ mul_le_mul_of_nonneg_left h3 (abs_nonneg (1 / 2 ^ 100 : ℝ))))
    refine (le_of_eq ?_).trans (this.trans ?_)
    · congr 1; ring
    · rw [abs_of_pos (by positivity)]; norm_num
  have z3 : 0 ≤ t * z ^ 3 := by positivity
  have h5 : |t * z ^ 3 * (pA z + S)| ≤ t * z ^ 3 * (7 / 2 ^ 59) := by rw [abs_mul, abs_of_nonneg z3]; exact mul_le_mul_of_nonneg_left h4 z3
  have h6 : 2 * (t * z ^ 44) ≤ t * z ^ 3 * (1 / 2 ^ 59) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 t1 41) z3
    rw [show 2 * (t * z ^ 44) = 2 * (t * z ^ 3 * z ^ 41) by ring]
    have k := mul_le_mul_of_nonneg_left (by norm_num : (2 : ℝ) * (349540 / 2 ^ 20) ^ 41 ≤ 1 / 2 ^ 59) z3
    linarith only [this, k]
  have := (abs_sub _ _).trans (add_le_add h1 h5)
  refine (le_of_eq ?_).trans (this.trans (by linarith only [h6]))
  congr 1; ring

private theorem at_dec : (ProgData.at_.all fun w => decodes w (mkRat (wz 128 w) (2 ^ 128))) = true := by decide +kernel

private def atI (b : Bool) (l h : ℤ) : Option IV := horI b 128 (ProgData.at_.map (wI 128)) ⟨l * 2 ^ 108, h * 2 ^ 108, 2 ^ 74⟩
private def atT (b : Bool) (l h : ℤ) (E : ℕ) : Bool := match atI b l h with | some r => decide (r.e * 10 ≤ E * 2 ^ 72) && decide (-2 ^ 126 ≤ r.lo) && decide (r.hi ≤ 2 ^ 126) | none => false

private theorem pA_cell {b : Bool} {l h : ℤ} {E : ℕ} (k : atT b l h E = true) {v : Binary64} {z : ℝ} (fv : Fin64 v) (z0 : l ≤ z * 2 ^ 20) (z1 : z * 2 ^ 20 ≤ h) (hv : |val v - z| ≤ 1 / 2 ^ 54) :
    Fin64 (horD b (ProgData.at_.map word) v) ∧ |val (horD b (ProgData.at_.map word) v) - pA z| ≤ E / 10 / 2 ^ 56 ∧ |pA z| ≤ 1 / 4 := by
  unfold atT at k
  match e : atI b l h, k with
  | some r, k =>
    have g := horI_good (b := b) (K := 128) (by norm_num) e (goodL_words at_dec) (v := v) (X := z)
      ⟨fv, by push_cast; linarith only [z0], by push_cast; linarith only [z1], by push_cast; linarith only [hv]⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k
    rw [pA, rv_pv]
    refine ⟨g.fin, ?_, ?_⟩
    · have := g.e
      have k' : (r.e : ℝ) * 10 ≤ E * 2 ^ 72 := by exact_mod_cast k.1.1
      change |val (horD b (ProgData.at_.map word) v) - _| * _ ≤ _ at this
      linarith only [this, k']
    · have k1 : (-2 ^ 126 : ℝ) ≤ r.lo := by exact_mod_cast k.1.2
      have k2 : (r.hi : ℝ) ≤ 2 ^ 126 := by exact_mod_cast k.2
      rw [abs_le]; constructor <;> linarith only [g.lo, g.hi, k1, k2]

private theorem c0 (b : Bool) : atT b 0 109231 50 = true := by cases b <;> decide +kernel
private theorem c1 (b : Bool) : atT b 109231 284001 50 = true := by cases b <;> decide +kernel
private theorem c2 (b : Bool) : atT b 284001 349540 50 = true := by cases b <;> decide +kernel

/-- **`p` as computed**: within `5·2^-56`. -/
theorem pA_ok (b : Bool) {v : Binary64} {z : ℝ} (fv : Fin64 v) (z0 : 0 ≤ z) (z1 : z ≤ 349540 / 2 ^ 20) (h : |val v - z| ≤ 1 / 2 ^ 54) :
    Fin64 (horD b (ProgData.at_.map word) v) ∧ |val (horD b (ProgData.at_.map word) v) - pA z| ≤ 5 / 2 ^ 56 ∧ |pA z| ≤ 1 / 4 := by
  rw [show (5 : ℝ) = (50 : ℕ) / 10 by norm_num]
  rcases le_total z (109231 / 2 ^ 20) with d | d
  · exact pA_cell (c0 b) fv (by push_cast; positivity) (by push_cast; linarith only [d]) h
  rcases le_total z (284001 / 2 ^ 20) with c | c
  · exact pA_cell (c1 b) fv (by push_cast; linarith only [d]) (by push_cast; linarith only [c]) h
  · exact pA_cell (c2 b) fv (by push_cast; linarith only [c]) (by push_cast; linarith only [z1]) h

end Mathri.Special.BesselN.F64
