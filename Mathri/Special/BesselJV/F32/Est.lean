/-
Estrin's scheme in binary64 with the count of its roundings: `est_fine` has the error `(2^k + 2k)·2^-53·Σ|c|` for up to `2^k` coefficients,
`k ≤ 5`, which the larger tables need (`est5` has `k·2^-48`).
-/
module

public import Mathri.Special.BesselN.F32.OscFn
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem sq_fine {a : Binary64} {g ε : ℝ} (fa : Fin64 a) (ha : |val a| ≤ 1) (hg : |g| ≤ 1) (he : |val a - g| ≤ ε) :
    Fin64 (a * a) ∧ |val (a * a)| ≤ 1 ∧ |val (a * a) - g ^ 2| ≤ 2 * ε + (1 / 2 ^ 53 + 1 / 2 ^ 200) := by
  have h1 : |val a * val a| ≤ 1 := by rw [abs_mul]; have := mul_le_mul ha ha (abs_nonneg _) zero_le_one; rwa [one_mul] at this
  obtain ⟨f, v⟩ := mul_ok fa fa (h1.trans (by norm_num))
  refine ⟨f, ?_, ?_⟩
  · rw [v, abs_le]
    obtain ⟨b1, b2⟩ := abs_le.1 h1
    exact ⟨rn_ge (by simpa using onGrid_int (-1) (by norm_num)) b1, rn_le onGrid_one b2⟩
  · have r := rn_err (val a * val a)
    rw [← v] at r
    have h2 : |val a * val a - g ^ 2| ≤ 2 * ε := by
      rw [show val a * val a - g ^ 2 = (val a - g) * (val a + g) by ring, abs_mul]
      have h3 : |val a + g| ≤ 2 := (abs_add_le _ _).trans (by linarith only [ha, hg])
      have := mul_le_mul he h3 (abs_nonneg _) ((abs_nonneg _).trans he)
      linarith only [this]
    have t := abs_sub_le (val (a * a)) (val a * val a) (g ^ 2)
    linarith only [r, h1, h2, t]

/-- The powers, `2^j - 1` roundings. -/
theorem pw5_fine {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1) :
    ∀ j < 5, Fin64 (pw5 t j) ∧ |val (pw5 t j)| ≤ 1 ∧ |val (pw5 t j) - val t ^ 2 ^ j| ≤ (2 ^ j - 1) / 2 ^ 53 + 1 / 2 ^ 190 := by
  have hp : ∀ n, |val t ^ n| ≤ 1 := fun n => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  obtain ⟨f1, a1, e1⟩ := sq_fine ft ht ht (ε := 0) (by rw [sub_self, abs_zero])
  obtain ⟨f2, a2, e2⟩ := sq_fine f1 a1 (hp 2) e1
  rw [← pow_mul] at e2
  obtain ⟨f3, a3, e3⟩ := sq_fine f2 a2 (hp _) e2
  rw [← pow_mul] at e3
  obtain ⟨f4, a4, e4⟩ := sq_fine f3 a3 (hp _) e3
  rw [← pow_mul] at e4
  intro j hj
  interval_cases j
  · exact ⟨ft, ht, by rw [show val t ^ 2 ^ 0 = val t by ring]; simp [pw5]⟩
  · exact ⟨f1, a1, e1.trans (by norm_num)⟩
  · exact ⟨f2, a2, e2.trans (by norm_num)⟩
  · exact ⟨f3, a3, e3.trans (by norm_num)⟩
  · exact ⟨f4, a4, e4.trans (by norm_num)⟩

private theorem step {p x y : Binary64} {h X Y AX AY e E F : ℝ} (fma : Bool) (fp : Fin64 p) (fx : Fin64 x) (fy : Fin64 y) (p1 : |val p| ≤ 1)
    (p2 : |val p - h| ≤ e) (hX : |X| ≤ AX) (hY : |Y| ≤ AY) (hA : AX + AY ≤ 2 ^ 100) (E1 : E ≤ 1 / 2 ^ 40) (F0 : 0 ≤ F) (F1 : F ≤ 1)
    (e1 : |val x - X| ≤ E * AX + F) (e2 : |val y - Y| ≤ E * AY + F) :
    Fin64 (maM .nearest fma p x y) ∧
      |val (maM .nearest fma p x y) - (h * X + Y)| ≤ (E + e + 201 / 100 / 2 ^ 53) * (AX + AY) + (3 * F + 1 / 2 ^ 199) := by
  have AX0 := (abs_nonneg _).trans hX
  have AY0 := (abs_nonneg _).trans hY
  have ee := (abs_nonneg _).trans p2
  have k1 := mul_le_mul_of_nonneg_right E1 AX0
  have k2 := mul_le_mul_of_nonneg_right E1 AY0
  have s1 := abs_sub_abs_le_abs_sub (val x) X
  have s2 := abs_sub_abs_le_abs_sub (val y) Y
  have m1 : |val p * val x| ≤ |val x| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) p1
  have b9 : (2 : ℝ) ^ 101 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, r⟩ := mas_ok fma fp fx fy (by linarith only [m1, s1, e1, hX, k1, F1, hA, AX0, AY0, b9]) (by linarith only [s2, e2, hY, k2, F1, hA, AX0, AY0, b9])
  refine ⟨f, ?_⟩
  have t1 := abs_add_le (val p * val x) (val y)
  have d : |val p * val x + val y - (h * X + Y)| ≤ E * AX + F + e * AX + (E * AY + F) := by
    rw [show val p * val x + val y - (h * X + Y) = val p * (val x - X) + (val p - h) * X + (val y - Y) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) e2)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) p1).trans e1
    · rw [abs_mul]; exact mul_le_mul p2 hX (abs_nonneg _) ee
  have t := abs_sub_le (val (maM .nearest fma p x y)) (val p * val x + val y) (h * X + Y)
  have eY := mul_nonneg ee AY0
  linarith only [t, r, d, t1, m1, s1, s2, e1, e2, hX, hY, k1, k2, F0, AX0, AY0, eY]

private theorem est_go (fma : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1) : ∀ (k : ℕ), k ≤ 5 → ∀ cs : List Binary64, (∀ c ∈ cs, Fin64 c) →
    cs.length ≤ 2 ^ k → absF cs ≤ 2 ^ 100 →
    Fin64 (est .nearest fma (pw5 t) k cs) ∧
      |val (est .nearest fma (pw5 t) k cs) - pvF cs (val t)| ≤ (2 ^ k + 2 * k) / 2 ^ 53 * absF cs + 4 ^ k / 2 ^ 180
  | 0, _, cs, hf, hl, _ => by
    rcases cs with _ | ⟨c, _ | ⟨d, cs⟩⟩
    · obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      refine ⟨f0, ?_⟩
      show |val (ExecFloat.Binary.ofNatBits 0 : Binary64) - 0| ≤ _
      rw [v0]; simp [absF]
    · refine ⟨hf c (by simp), ?_⟩
      show |val c - (val c + val t * 0)| ≤ _
      rw [mul_zero, add_zero, sub_self, abs_zero]
      have := absF_nonneg [c]
      positivity
    · simp at hl
  | k + 1, hk, cs, hf, hl, hA => by
    unfold est
    have A0 := absF_nonneg cs
    have p1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have p2 : (2 : ℝ) ^ k ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
    have q1 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have q2 : (4 : ℝ) ^ k ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have kR : (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
    split_ifs with hc
    · obtain ⟨f, e⟩ := est_go fma ft ht k (by omega) cs hf hc hA
      refine ⟨f, e.trans (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) A0) (div_le_div_of_nonneg_right ?_ (by positivity)))⟩
      · rw [pow_succ]; push_cast; linarith only [p1]
      · rw [pow_succ]; linarith only [q1]
    · rw [not_le] at hc
      have eA := absF_split (2 ^ k) cs
      have d0 := absF_nonneg (cs.drop (2 ^ k))
      have t0 := absF_nonneg (cs.take (2 ^ k))
      obtain ⟨f1, e1⟩ := est_go fma ft ht k (by omega) (cs.drop (2 ^ k)) (fun c hc => hf c (List.mem_of_mem_drop hc))
        (by rw [List.length_drop]; have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega) (by linarith only [eA, hA, t0])
      obtain ⟨f2, e2⟩ := est_go fma ft ht k (by omega) (cs.take (2 ^ k)) (fun c hc => hf c (List.mem_of_mem_take hc))
        (by rw [List.length_take]; exact min_le_left _ _) (by linarith only [eA, hA, d0])
      obtain ⟨fp, a1, a2⟩ := pw5_fine ft ht k (by omega)
      rw [pvF_split (val t) (2 ^ k) cs hc.le, eA]
      rw [eA] at hA
      have F1 : (4 : ℝ) ^ k / 2 ^ 180 ≤ 1 := by rw [div_le_one (by positivity)]; exact q2.trans (by norm_num)
      have E1 : ((2 : ℝ) ^ k + 2 * k) / 2 ^ 53 ≤ 1 / 2 ^ 40 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [p2, kR]
      obtain ⟨f, e⟩ := step fma fp f1 f2 a1 a2 (abs_pvF_le ht _) (abs_pvF_le ht _) hA E1 (by positivity) F1 e1 e2
      refine ⟨f, e.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (add_nonneg d0 t0)) ?_)⟩
      · rw [pow_succ (2 : ℝ) k]; push_cast; linarith only []
      · rw [pow_succ (4 : ℝ) k]; linarith only [q1]

/-- **Estrin's scheme**, for at most `2^k` coefficients. -/
theorem est_fine (fma : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1) {k : ℕ} (hk : k ≤ 5) {cs : List Binary64}
    (hc : ∀ c ∈ cs, Fin64 c) (hl : cs.length ≤ 2 ^ k) (hA : absF cs ≤ 2 ^ 100) :
    Fin64 (est .nearest fma (pw5 t) k cs) ∧
      |val (est .nearest fma (pw5 t) k cs) - pvF cs (val t)| ≤ (2 ^ k + 2 * k) / 2 ^ 53 * absF cs + 1 / 2 ^ 170 := by
  obtain ⟨f, e⟩ := est_go fma ft ht k hk cs hc hl hA
  refine ⟨f, e.trans (add_le_add le_rfl ?_)⟩
  have : (4 : ℝ) ^ k ≤ 4 ^ 5 := pow_le_pow_right₀ (by norm_num) hk
  exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)

end Mathri.Special.BesselJV.F32
