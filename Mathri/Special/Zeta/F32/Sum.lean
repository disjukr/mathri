/-
The binary64 sum of the binary32 Hurwitz zeta function (`sumF`): within `2^-26·ζ(s, q) + 2^-152` of
`ζ(s, q)`, or both beyond `2^128` (`sum_spec`).
-/
module

public import Mathri.Special.Zeta.F32.Fn
public import Mathri.Special.Zeta.Bounds
import Mathri.Special.Zeta.F32.Pow
import Mathri.Special.Zeta.F32.Tail
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.F32.Bits
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.Zeta.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem big {v : ℝ} (h : |v| ≤ 2 ^ 260) : |v| ≤ 2 ^ (1023 : ℤ) := h.trans (by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by rfl, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem add_err {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {A B : ℝ} (hx : |val x| ≤ A) (hy : |val y| ≤ B)
    (h : A + B ≤ 2 ^ 260) : Fin64 (x + y) ∧ |val (x + y) - (val x + val y)| ≤ 1 / 2 ^ 53 * (A + B) + 1 / 2 ^ 200 ∧
      |val (x + y)| ≤ 101 / 100 * (A + B) + 1 / 2 ^ 200 := by
  have hs : |val x + val y| ≤ A + B := (abs_add_le _ _).trans (add_le_add hx hy)
  have f := add_fin fx fy (big (hs.trans h))
  have e := rn_err (val x + val y)
  rw [← add_val f] at e
  have a := abs_le_of_sub e
  have h0 := (abs_nonneg _).trans hs
  exact ⟨f, by linarith only [e, hs], by linarith only [a, hs, h0]⟩

/-- `q + k`, rounded. -/
private theorem arg {q : Binary32} (fq : F32.Fin32 q) (q0 : 0 < F32.val q) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ 6) :
    Fin64 (extF q + c64 (wN k)) ∧ |val (extF q + c64 (wN k)) - (F32.val q + k)| ≤ 11 / 10 / 2 ^ 53 * (F32.val q + k) ∧
      1 ≤ F32.val q + k ∧ F32.val q + k ≤ 2 ^ 129 := by
  obtain ⟨fe, ve⟩ := ext_spec fq
  have c := nat_const k1 (by omega : k ≤ 10)
  have vc : val (c64 (wN k)) = k := by
    have := c.err; simp only [Nat.cast_zero, zero_div, zero_mul] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have hk2 : (k : ℝ) ≤ 6 := by exact_mod_cast k2
  have q1 := F32.abs_val_lt q fq
  rw [abs_of_pos q0] at q1
  have n1 : (2 : ℝ) ^ (128 : ℤ) = 1 / 2 * 2 ^ 129 := by norm_num
  have n2 : (6 : ℝ) ≤ 1 / 2 * 2 ^ 129 := by norm_num
  rw [n1] at q1
  have v2 : F32.val q + k ≤ 2 ^ 129 := by linarith only [q1, hk2, n2]
  have v1 : 1 ≤ F32.val q + k := by linarith only [q0, hk1]
  have ab : |F32.val q + (k : ℝ)| = F32.val q + k := abs_of_pos (by linarith only [v1])
  have f := add_fin fe c.fin (by rw [ve, vc, ab]; exact (le_abs_self _).trans (big (by rw [ab]; exact v2.trans (by norm_num))))
  have e := rn_err (val (extF q) + val (c64 (wN k)))
  rw [← add_val f, ve, vc, ab] at e
  exact ⟨f, e.trans (by linarith only [v1, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 10 / 2 ^ 53)]), v1, v2⟩

/-- `σ = min(s, 256)`. -/
private theorem sg {s : Binary32} (fs : F32.Fin32 s) (s1 : 1 < F32.val s) :
    let S := if extF s < c64 w256 then extF s else c64 w256
    Fin64 S ∧ val S = min (F32.val s) 256 ∧ ∃ n : ℤ, val S = n / 2 ^ 23 := by
  intro S
  obtain ⟨fe, ve⟩ := ext_spec fs
  obtain ⟨f, v⟩ := w256_val
  by_cases h : extF s < c64 w256
  · have e : S = extF s := ite_eq_left h
    rw [lt_iff fe f, v, ve] at h
    rw [e, ve, min_eq_left h.le]
    refine ⟨fe, rfl, ?_⟩
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val fs) 0 (by rw [abs_of_pos (by linarith only [s1])]; simpa using s1.le)
    refine ⟨n, hn.trans ?_⟩
    rw [show (0 : ℤ) - 23 = -((23 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; rfl
  · have e : S = c64 w256 := ite_eq_right h
    rw [lt_iff fe f, v, ve] at h
    rw [e, v, min_eq_right (not_lt.1 h)]
    exact ⟨f, rfl, 2 ^ 31, by norm_num⟩

private theorem split6 {s q : ℝ} (hs : 1 < s) (hq : 0 < q) :
    hz s q = q ^ (-s) + ((q + (1 : ℕ)) ^ (-s) + (q + (2 : ℕ)) ^ (-s) + (q + (3 : ℕ)) ^ (-s) + (q + (4 : ℕ)) ^ (-s) +
      (q + (5 : ℕ)) ^ (-s) + hz s (q + 6)) := by
  have h := FloatLib.Numerics.zeta_eq_sum_add hs hq 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_add] at h
  change hz s q = _ at h
  rw [h]
  push_cast
  rw [add_comm (1 : ℝ) q, add_comm (2 : ℝ) q, add_comm (3 : ℝ) q, add_comm (4 : ℝ) q, add_comm (5 : ℝ) q]
  ring

/-- The sum of the five terms and the tail. -/
def restF (b : Bool) (σ qd : Binary64) : Binary64 :=
  (termF b σ qd 1 + termF b σ qd 2) + (termF b σ qd 3 + termF b σ qd 4) + (termF b σ qd 5 + tailF b σ qd)

/-- Its rounding errors, against bounds of the terms. -/
private theorem rest_add {t1 t2 t3 t4 t5 t6 : Binary64} (f1 : Fin64 t1) (f2 : Fin64 t2) (f3 : Fin64 t3) (f4 : Fin64 t4)
    (f5 : Fin64 t5) (f6 : Fin64 t6) {B : ℝ} (B0 : B ≤ 2 ^ 250) (h1 : |val t1| ≤ B) (h2 : |val t2| ≤ B) (h3 : |val t3| ≤ B)
    (h4 : |val t4| ≤ B) (h5 : |val t5| ≤ B) (h6 : |val t6| ≤ B) :
    Fin64 ((t1 + t2) + (t3 + t4) + (t5 + t6)) ∧
      |val ((t1 + t2) + (t3 + t4) + (t5 + t6)) - (val t1 + val t2 + val t3 + val t4 + val t5 + val t6)| ≤
        20 / 2 ^ 53 * B + 1 / 2 ^ 190 ∧ |val ((t1 + t2) + (t3 + t4) + (t5 + t6))| ≤ 7 * B + 1 / 2 ^ 190 := by
  have b0 := (abs_nonneg _).trans h1
  have n0 : (1 : ℝ) / 2 ^ 200 = 1 / 1024 * (1 / 2 ^ 190) := by norm_num
  have p0 : (0 : ℝ) < 1 / 2 ^ 190 := by positivity
  have n1 : (1 : ℝ) / 2 ^ 190 ≤ 1 := by norm_num
  have n2 : 100 * (2 : ℝ) ^ 250 ≤ 2 ^ 260 := by norm_num
  have n3 : (1 : ℝ) ≤ 2 ^ 250 := by norm_num
  obtain ⟨g1, e1, a1⟩ := add_err f1 f2 h1 h2 (by linarith only [B0, n2, n3])
  obtain ⟨g2, e2, a2⟩ := add_err f3 f4 h3 h4 (by linarith only [B0, n2, n3])
  obtain ⟨g3, e3, a3⟩ := add_err f5 f6 h5 h6 (by linarith only [B0, n2, n3])
  obtain ⟨g4, e4, a4⟩ := add_err g1 g2 a1 a2 (by linarith only [B0, n2, n3, n0, n1])
  obtain ⟨g5, e5, a5⟩ := add_err g4 g3 a4 a3 (by linarith only [B0, n2, n3, n0, n1])
  rw [n0] at *
  refine ⟨g5, ?_, by linarith only [a5, b0, p0]⟩
  rw [abs_le] at e1 e2 e3 e4 e5 ⊢
  constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, b0, p0]

/-- The rest at `σ`, term by term. -/
private theorem rest_err (b : Bool) {q : Binary32} (fq : F32.Fin32 q) (q0 : 0 < F32.val q) {S : Binary64} (fS : Fin64 S)
    {n : ℤ} (hn : val S = n / 2 ^ 23) (h1 : 1 < val S) (h2 : val S ≤ 256) {W : ℝ} (W1 : W ≤ 2 ^ 240)
    (hW : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → (F32.val q + k) ^ (-val S) ≤ W) :
    let Q := F32.val q
    let x := Q + 6
    let Y := x ^ (1 - val S)
    let V := valR (1 / (val S - 1)) (1 / x) (val S * (1 / x))
    let M := majR (1 / (val S - 1)) (1 / x) (val S * (1 / x))
    Y * M ≤ W →
    Fin64 (restF b S (extF q)) ∧ |val (restF b S (extF q)) - ((Q + (1 : ℕ)) ^ (-val S) + (Q + (2 : ℕ)) ^ (-val S) +
      (Q + (3 : ℕ)) ^ (-val S) + (Q + (4 : ℕ)) ^ (-val S) + (Q + (5 : ℕ)) ^ (-val S) + Y * V)| ≤ 26 / 2 ^ 35 * W + 1 / 2 ^ 188 ∧
      |val (restF b S (extF q))| ≤ 8 * W + 1 / 2 ^ 188 := by
  intro Q x Y V M hYM
  have T : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → Fin64 (termF b S (extF q) k) ∧
      |val (termF b S (extF q) k) - (Q + k) ^ (-val S)| ≤ 4 / 2 ^ 35 * W + 1 / 2 ^ 298 ∧
      |val (termF b S (extF q) k)| ≤ 101 / 100 * W + 1 / 2 ^ 298 := by
    intro k k1 k2
    obtain ⟨fX, eX, v1, v2⟩ := arg fq q0 k1 (by omega : k ≤ 6)
    obtain ⟨f, e⟩ := term_err b fX fS (by linarith only [h1]) h2 v1 v2 eX
    have w := hW k k1 k2
    have p0 : 0 < (F32.val q + k) ^ (-val S) := Real.rpow_pos_of_pos (by linarith only [v1]) _
    have e' : |val (termF b S (extF q) k) - (Q + k) ^ (-val S)| ≤ 4 / 2 ^ 35 * W + 1 / 2 ^ 298 := e.trans (by linarith only [w])
    refine ⟨f, e', ?_⟩
    have := abs_le_of_sub e'
    change _ ≤ |(F32.val q + k) ^ (-val S)| + _ at this
    rw [abs_of_pos p0] at this
    linarith only [this, w, p0]
  obtain ⟨fX, eX, -, x2⟩ := arg fq q0 (k := 6) (by norm_num) (by norm_num)
  push_cast at eX x2
  obtain ⟨fT, eT, hV, M0, -⟩ := tail_raw b fS hn h1 h2 fX (x := x) (by change 6 ≤ F32.val q + 6; linarith only [q0]) x2 eX
  change |_ - Y * V| ≤ 5 / 2 ^ 35 * (Y * M) + _ at eT
  change |V| ≤ M at hV
  have Y0 : 0 < Y := Real.rpow_pos_of_pos (by change 0 < F32.val q + 6; linarith only [q0]) _
  have hYV : |Y * V| ≤ W := by
    rw [abs_mul, abs_of_pos Y0]; exact (mul_le_mul_of_nonneg_left hV Y0.le).trans hYM
  have W0 := (abs_nonneg _).trans hYV
  change Fin64 (tailF b S (extF q)) at fT
  change |val (tailF b S (extF q)) - _| ≤ _ at eT
  obtain ⟨f1, e1, a1⟩ := T 1 (by norm_num) (by norm_num)
  obtain ⟨f2, e2, a2⟩ := T 2 (by norm_num) (by norm_num)
  obtain ⟨f3, e3, a3⟩ := T 3 (by norm_num) (by norm_num)
  obtain ⟨f4, e4, a4⟩ := T 4 (by norm_num) (by norm_num)
  obtain ⟨f5, e5, a5⟩ := T 5 (by norm_num) (by norm_num)
  have n1 : (1 : ℝ) / 2 ^ 298 ≤ 1 / 100 * (1 / 2 ^ 199) := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 199 = 1 / 2048 * (1 / 2 ^ 188) := by norm_num
  have n3 : (1 : ℝ) / 2 ^ 190 = 1 / 4 * (1 / 2 ^ 188) := by norm_num
  have p0 : (0 : ℝ) < 1 / 2 ^ 188 := by positivity
  have n4 : (1 : ℝ) / 2 ^ 188 ≤ 1 := by norm_num
  have n5 : 100 * (2 : ℝ) ^ 240 + 100 ≤ 2 ^ 250 := by norm_num
  have a6 : |val (tailF b S (extF q))| ≤ 101 / 100 * W + 1 / 2 ^ 199 := by
    have := abs_le_of_sub eT; linarith only [this, hYV, hYM, W0]
  have w : ∀ {z : ℝ}, z ≤ 101 / 100 * W + 1 / 2 ^ 298 → z ≤ 101 / 100 * W + 1 / 2 ^ 199 := fun h => by linarith only [h, n1, n2, p0]
  obtain ⟨g, e, a⟩ := rest_add f1 f2 f3 f4 f5 fT (by linarith only [W1, n2, n4, n5]) (w a1) (w a2) (w a3) (w a4) (w a5) a6
  change Fin64 (restF b S (extF q)) at g
  change |val (restF b S (extF q)) - _| ≤ _ at e
  change |val (restF b S (extF q))| ≤ _ at a
  refine ⟨g, ?_, by linarith only [a, n2, n3, p0, W0]⟩
  clear a a1 a2 a3 a4 a5 a6 T
  rw [abs_le] at e1 e2 e3 e4 e5 eT e ⊢
  constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, eT.1, eT.2, e.1, e.2, n1, n2, n3, p0,
    W0, hYM]

private theorem rpow_small {v p : ℝ} (hv : 168 / 100 ≤ v) (hp : 255 ≤ p) : v ^ (-p) ≤ 1 / 2 ^ 190 := by
  have v0 : 0 < v := by linarith only [hv]
  have h1 : v ^ (-p) ≤ v ^ (-(255 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hv]) (by linarith only [hp])
  refine h1.trans ?_
  rw [Real.rpow_neg v0.le, show (255 : ℝ) = ((255 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by norm_num) hv 255))
  norm_num

/-- **The sum** is near `ζ(s, q)`, or both are beyond binary32. -/
theorem sum_spec (b : Bool) {s q : Binary32} (fs : F32.Fin32 s) (fq : F32.Fin32 q) (s1 : 1 < F32.val s) (q0 : 0 < F32.val q) :
    Fin64 (sumF b s q) ∧
      (|val (sumF b s q) - hz (F32.val s) (F32.val q)| ≤ 1 / 2 ^ 26 * |hz (F32.val s) (F32.val q)| + 1 / 2 ^ 152 ∨
        2 ^ 128 ≤ val (sumF b s q) ∧ 2 ^ 128 ≤ hz (F32.val s) (F32.val q)) := by
  obtain ⟨fe, ve⟩ := ext_spec fs
  obtain ⟨fS, vS, n, hn⟩ := sg fs s1
  have hdef : sumF b s q = headF b (extF s) q + restF b (if extF s < c64 w256 then extF s else c64 w256) (extF q) := rfl
  rw [hdef]
  generalize (if extF s < c64 w256 then extF s else c64 w256) = S at *
  have S1 : 1 < val S := by rw [vS]; exact lt_min s1 (by norm_num)
  have S2 : val S ≤ 256 := by rw [vS]; exact min_le_right _ _
  have sR := F32.abs_val_lt s fs
  rw [abs_of_pos (by linarith only [s1])] at sR
  have sR' : val (extF s) ≤ 2 ^ 128 := by rw [ve]; exact sR.le
  have z0 := hz_pos s1 q0
  have spl := split6 s1 q0
  have x0 : 0 < F32.val q + 6 := by linarith only [q0]
  have zx := hz_pos s1 x0
  have pw : ∀ k : ℕ, ∀ t : ℝ, 0 < (F32.val q + k) ^ t := fun k t =>
    Real.rpow_pos_of_pos (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith only [this, q0]) t
  have p1 := pw 1 (-F32.val s); have p2 := pw 2 (-F32.val s); have p3 := pw 3 (-F32.val s)
  have p4 := pw 4 (-F32.val s); have p5 := pw 5 (-F32.val s)
  have Q0 : 0 < F32.val q ^ (-F32.val s) := Real.rpow_pos_of_pos q0 _
  rw [abs_of_pos z0]
  rcases le_or_gt (F32.val q ^ (-F32.val s)) (2 ^ (140 : ℤ)) with hQ | hQ
  · -- the first term within the range of the powers
    obtain ⟨fH, eH⟩ := head_err b fe (by rw [ve]; exact s1.le) sR' fq q0 (by rw [ve]; exact hQ)
    rw [ve] at eH
    have aH := abs_le_of_sub eH
    rw [abs_of_pos Q0] at aH
    have n0 : (2 : ℝ) ^ (140 : ℤ) = 2 ^ 140 := by norm_cast
    rw [n0] at hQ
    have n1 : (1 : ℝ) / 2 ^ 160 = 1 / 256 * (1 / 2 ^ 152) := by norm_num
    have n2 : (1 : ℝ) / 2 ^ 188 ≤ 1 / 1024 * (1 / 2 ^ 152) := by norm_num
    have n3 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 1024 * (1 / 2 ^ 152) := by norm_num
    have n5 : (1 : ℝ) / 2 ^ 152 ≤ 1 := by norm_num
    have n6 : (2 : ℝ) ^ 140 * 100 + 100 ≤ 2 ^ 240 := by norm_num
    have n7 : (2 : ℝ) ^ 240 * 100 ≤ 2 ^ 260 := by norm_num
    have n9 : (2 : ℝ) ^ 240 = 2 * 2 ^ 239 := by norm_num
    have P0 : (0 : ℝ) < 1 / 2 ^ 152 := by positivity
    rcases le_or_gt (F32.val s) 256 with h | h
    · -- `σ = s`
      rw [min_eq_left h] at vS
      obtain ⟨t1, t2⟩ := tail_err s1 q0
      -- `ζ(s, q)` itself is small enough
      have zb : hz (F32.val s) (F32.val q) ≤ 2 ^ 239 := by
        have k1 := hz_le s1 (show 0 < F32.val q + 1 by linarith only [q0])
        have k2 : (F32.val q + 1) ^ (-F32.val s) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [q0]) (by linarith only [s1])
        have k3 : (F32.val q + 1) ^ (1 - F32.val s) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [q0]) (by linarith only [s1])
        have s2 := (sub_one fS hn S1 S2).2.2
        rw [vS] at s2
        have k4 : (F32.val q + 1) ^ (1 - F32.val s) / (F32.val s - 1) ≤ 2 ^ 23 := by
          rw [div_le_iff₀ (by linarith only [s1])]
          rw [div_le_iff₀ (by positivity)] at s2
          linarith only [k3, s2]
        rw [hz_split s1 q0]
        have n8 : (2 : ℝ) ^ 140 + 1 + 2 ^ 23 ≤ 2 ^ 239 := by norm_num
        linarith only [hQ, k1, k2, k4, n8]
      have q1' : F32.val q ^ (-F32.val s) + hz (F32.val s) (F32.val q + 6) ≤ hz (F32.val s) (F32.val q) := by
        linarith only [spl, p1, p2, p3, p4, p5]
      have R := rest_err b fq q0 fS hn S1 S2 (W := 3 / 2 * hz (F32.val s) (F32.val q)) (by linarith only [zb, n9])
        (by
          rw [vS]
          intro k k1 k2
          have e : (F32.val q + k) ^ (-F32.val s) ≤ hz (F32.val s) (F32.val q) := by
            interval_cases k <;> linarith only [spl, p1, p2, p3, p4, p5, Q0, zx]
          linarith only [e, z0])
      rw [vS] at R
      obtain ⟨fR, eR, aR⟩ := R (t2.trans (by linarith only [q1', zx, Q0, z0]))
      obtain ⟨g, e, -⟩ := add_err fH fR aH aR (by linarith only [zb, hQ, n1, n2, n5, n6, n7, n9, P0, Q0])
      refine ⟨g, .inl ?_⟩
      clear R
      change |_ - (F32.val q + 6) ^ (1 - F32.val s) *
        valR (1 / (F32.val s - 1)) (1 / (F32.val q + 6)) (F32.val s * (1 / (F32.val q + 6)))| ≤ _ at t1
      generalize (F32.val q + 6) ^ (1 - F32.val s) *
        valR (1 / (F32.val s - 1)) (1 / (F32.val q + 6)) (F32.val s * (1 / (F32.val q + 6))) = YV at *
      generalize headF b (extF s) q = H at *
      generalize restF b S (extF q) = R at *
      generalize hz (F32.val s) (F32.val q) = Z at *
      generalize hz (F32.val s) (F32.val q + 6) = Z6 at *
      generalize (F32.val q + ((1 : ℕ) : ℝ)) ^ (-F32.val s) = V1 at *
      generalize (F32.val q + ((2 : ℕ) : ℝ)) ^ (-F32.val s) = V2 at *
      generalize (F32.val q + ((3 : ℕ) : ℝ)) ^ (-F32.val s) = V3 at *
      generalize (F32.val q + ((4 : ℕ) : ℝ)) ^ (-F32.val s) = V4 at *
      generalize (F32.val q + ((5 : ℕ) : ℝ)) ^ (-F32.val s) = V5 at *
      generalize F32.val q ^ (-F32.val s) = Q at *
      generalize (1 : ℝ) / 2 ^ 188 = c1 at *
      generalize (1 : ℝ) / 2 ^ 160 = c2 at *
      generalize (1 : ℝ) / 2 ^ 200 = c3 at *
      generalize (1 : ℝ) / 2 ^ 152 = c4 at *
      rw [abs_le] at e eH eR t1 ⊢
      have k : val (H + R) - Z = (val (H + R) - (val H + val R)) + (val H - Q) +
          (val R - (V1 + V2 + V3 + V4 + V5 + YV)) - (Z6 - YV) := by rw [spl]; ring
      rw [k]
      clear spl k
      constructor <;> linarith only [e.1, e.2, eH.1, eH.2, eR.1, eR.2, t1.1, t1.2, n1, n2, n3, P0, q1', z0, zx, Q0]
    · -- `σ = 256`: the rest does not count
      rw [min_eq_right h.le] at vS
      have hq : 68 / 100 ≤ F32.val q := by
        by_contra hc
        rw [not_le] at hc
        have k1 : F32.val q ^ (-(256 : ℝ)) ≤ F32.val q ^ (-F32.val s) :=
          Real.rpow_le_rpow_of_exponent_ge q0 (by linarith only [hc]) (by linarith only [h])
        have k2 : (68 / 100 : ℝ) ^ (-(256 : ℝ)) ≤ F32.val q ^ (-(256 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos q0 hc.le (by norm_num)
        have k3 : (2 : ℝ) ^ 141 ≤ (68 / 100 : ℝ) ^ (-(256 : ℝ)) := by
          rw [show (-(256 : ℝ)) = ((-256 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
        have n8 : (2 : ℝ) ^ 140 < 2 ^ 141 := by norm_num
        linarith only [k1, k2, k3, n8, hQ]
      have zr : hz (F32.val s) (F32.val q + 1) ≤ 2 * (1 / 2 ^ 190) := by
        refine (hz_le s1 (by linarith only [q0])).trans ?_
        have k1 := rpow_small (v := F32.val q + 1) (p := F32.val s) (by linarith only [hq]) (by linarith only [h])
        have k2 := rpow_small (v := F32.val q + 1) (p := F32.val s - 1) (by linarith only [hq]) (by linarith only [h])
        rw [neg_sub] at k2
        have k3 : (F32.val q + 1) ^ (1 - F32.val s) / (F32.val s - 1) ≤ (F32.val q + 1) ^ (1 - F32.val s) :=
          div_le_self (Real.rpow_nonneg (by linarith only [q0]) _) (by linarith only [h])
        linarith only [k1, k2, k3]
      have z1 := hz_split s1 q0
      have zr0 := hz_pos s1 (show 0 < F32.val q + 1 by linarith only [q0])
      have R := rest_err b fq q0 fS hn S1 S2 (W := 1 / 2 ^ 190) (by norm_num) (by
        rw [vS]
        intro k k1 k2
        have : (1 : ℝ) ≤ k := by exact_mod_cast k1
        exact rpow_small (by linarith only [this, hq]) (by norm_num))
      obtain ⟨fX, eX, -, x2⟩ := arg fq q0 (k := 6) (by norm_num) (by norm_num)
      push_cast at eX x2
      obtain ⟨-, -, -, M0, M1⟩ := tail_raw b fS hn S1 S2 fX (x := F32.val q + 6) (by linarith only [q0]) x2 eX
      rw [vS] at R M0 M1
      have Y1 : (F32.val q + 6) ^ (1 - (256 : ℝ)) ≤ 1 / 6 ^ 255 := by
        rw [show 1 - (256 : ℝ) = -((255 : ℕ) : ℝ) by norm_num, Real.rpow_neg x0.le, Real.rpow_natCast, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith only [q0]) 255)
      obtain ⟨fR, -, aR⟩ := R ((mul_le_mul Y1 M1 M0.le (by positivity)).trans (by norm_num))
      have n8 : (1 : ℝ) / 2 ^ 190 ≤ 1 / 4096 * (1 / 2 ^ 152) := by norm_num
      obtain ⟨g, e, -⟩ := add_err fH fR aH aR (by linarith only [hQ, n1, n2, n5, n6, n7, n8, P0, Q0])
      refine ⟨g, .inl ?_⟩
      generalize headF b (extF s) q = H at *
      generalize restF b S (extF q) = R at *
      rw [z1]
      generalize hz (F32.val s) (F32.val q + 1) = Z1 at *
      rw [abs_le] at e eH aR ⊢
      constructor <;> linarith only [e.1, e.2, eH.1, eH.2, aR.1, aR.2, n1, n2, n3, n8, P0, Q0, zr, zr0]
  · -- the overflow
    obtain ⟨fH, h1, h2⟩ := head_big b fe (by rw [ve]; exact s1.le) sR' fq q0
      (by rw [ve]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hQ.le)
    have R := rest_err b fq q0 fS hn S1 S2 (W := 2 ^ 90) (by norm_num) (by
      intro k k1 k2
      refine le_trans (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith only [S1])) (by norm_num)
      have : (1 : ℝ) ≤ k := by exact_mod_cast k1
      linarith only [this, q0])
    obtain ⟨fX, eX, -, x2⟩ := arg fq q0 (k := 6) (by norm_num) (by norm_num)
    push_cast at eX x2
    obtain ⟨-, -, -, M0, M1⟩ := tail_raw b fS hn S1 S2 fX (x := F32.val q + 6) (by linarith only [q0]) x2 eX
    have Y1 : (F32.val q + 6) ^ (1 - val S) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [q0]) (by linarith only [S1])
    obtain ⟨fR, -, aR⟩ := R ((mul_le_mul Y1 M1 M0.le (by norm_num)).trans (by norm_num))
    have n1 : (1 : ℝ) / 2 ^ 188 ≤ 1 := by norm_num
    have aH : |val (headF b (extF s) q)| ≤ 2 ^ 251 := by
      rw [abs_of_pos (lt_of_lt_of_le (by positivity) h1)]; exact h2
    obtain ⟨n8, n9, n10⟩ : (2 : ℝ) ^ 251 + (8 * 2 ^ 90 + 1) ≤ 2 ^ 260 ∧ (2 : ℝ) ^ 129 = 2 * 2 ^ 128 ∧
        (8 * 2 ^ 90 + 10 : ℝ) ≤ 1 / 100 * 2 ^ 128 := by norm_num
    have f := add_fin fH fR (big (((abs_add_le _ _).trans (add_le_add aH aR)).trans (by linarith only [n1, n8])))
    refine ⟨f, .inr ⟨?_, ?_⟩⟩
    · rw [add_val f]
      refine rn_ge ?_ (by have := (abs_le.1 aR).1; linarith only [this, h1, n1, n9, n10])
      have := onGrid_of_int 1 128 (by norm_num) (by norm_num)
      simpa using this
    · have k := hz_split s1 q0
      have k2 := hz_pos s1 (show 0 < F32.val q + 1 by linarith only [q0])
      have k3 : (2 : ℝ) ^ 128 ≤ 2 ^ (140 : ℤ) := by norm_num
      linarith only [k, k2, k3, hQ]

end Mathri.Special.Zeta.F32
