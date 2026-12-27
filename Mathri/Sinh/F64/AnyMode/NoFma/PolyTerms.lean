/-
For the error of `Mathri.Sinh.shaPoly` (`PolySpec`): its polynomial `q` and the term `y·C6l`.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.PolyOps
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.NoFma Finset
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

namespace Poly

/-- The Horner step `fl(fl(s·q) + c)`. -/
private theorem horner_op (m : Mode) {s q c : Binary64} (fs : Fin64 s) (fq : Fin64 q) (fc : Fin64 c)
    {S C B E P : ℝ} (hS : val s = S) (hC : val c = C) (s0 : 0 ≤ S) (s1 : S ≤ 251 / 1000)
    (q0 : 0 ≤ val q) (qB : val q ≤ B) (B1 : B ≤ 1) (c0 : 1 / 2 ^ 90 ≤ C) (c1 : C ≤ 1)
    (hE : |val q - P| ≤ E) :
    Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.mul s q m) c m) ∧
      0 ≤ val (ExecFloat.Binary.add (ExecFloat.Binary.mul s q m) c m) ∧
      val (ExecFloat.Binary.add (ExecFloat.Binary.mul s q m) c m) ≤
        (251 / 1000 * B + C) * (1 + 1 / 2 ^ 49) ∧
      |val (ExecFloat.Binary.add (ExecFloat.Binary.mul s q m) c m) - (S * P + C)| ≤
        251 / 1000 * E + 1002 / 1000 / 2 ^ 52 * (C + 503 / 1000 * B) := by
  have C0 : 0 ≤ C := le_trans (by positivity) c0
  have B0 : 0 ≤ B := q0.trans qB
  have sq : 0 ≤ S * val q := mul_nonneg s0 q0
  have sqB : S * val q ≤ 251 / 1000 * B := mul_le_mul s1 qB q0 (by norm_num)
  have sq1 : S * val q ≤ 1 := by linarith only [sqB, B1]
  obtain ⟨ft, et⟩ := mul_op m fs fq (by rw [hS, abs_of_nonneg sq]; linarith only [sq1])
  rw [hS] at et
  set t := ExecFloat.Binary.mul s q m
  have tb := between et sq (lo := -(1 / 2 ^ 399)) (hi := 2515 / 10000 * B + 1 / 2 ^ 399) (by
    have := mul_nonneg sq (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 51)
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 399 := by norm_num
    linarith only [this, t]) (by
    have a := mul_le_mul_of_nonneg_right sqB (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 51)
    have b := mul_le_mul_of_nonneg_right
      (show 251 / 1000 * (1 + 1 / 2 ^ 51) ≤ (2515 / 10000 : ℝ) by norm_num) B0
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 399 := by norm_num
    linarith only [a, b, t])
  have tc : 0 ≤ val t + C := by
    have t' : (1 : ℝ) / 2 ^ 399 ≤ 1 / 2 ^ 90 := by norm_num
    linarith only [tb.1, c0, t']
  have tc1 : val t + C ≤ 2 := by
    have t' : (1 : ℝ) / 2 ^ 399 ≤ 1 / 100 := by norm_num
    linarith only [tb.2, c1, B1, t']
  obtain ⟨fr, er⟩ := add_op m ft fc (by rw [hC, abs_of_nonneg tc]; linarith only [tc1])
  rw [hC] at er
  set r := ExecFloat.Binary.add t c m
  have rb := between er tc (lo := 0) (hi := (251 / 1000 * B + C) * (1 + 1 / 2 ^ 49)) (by
    have h1 : 1 / 2 ^ 91 ≤ val t + C := by
      have t' : (1 : ℝ) / 2 ^ 399 ≤ 1 / 2 ^ 91 := by norm_num
      have t'' : (1 : ℝ) / 2 ^ 90 = 1 / 2 ^ 91 + 1 / 2 ^ 91 := by norm_num
      linarith only [tb.1, c0, t', t'']
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 51)
    have t' : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 91 * (1 - 1 / 2 ^ 51) := by norm_num
    linarith only [h2, t']) (by
    have a : val t + C ≤ 251 / 1000 * B * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 400 + C := by
      have := (between et sq (lo := -1) (hi := 251 / 1000 * B * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 400)
        (by
          have := mul_nonneg sq (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 51)
          have t : (1 : ℝ) / 2 ^ 400 ≤ 1 := by norm_num
          linarith only [this, t])
        (by
          have := mul_le_mul_of_nonneg_right sqB (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 51)
          linarith only [this])).2
      linarith only [this]
    have b := mul_le_mul_of_nonneg_right a (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 51)
    have t : (1 : ℝ) / 2 ^ 400 * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 400 ≤ 1 / 2 ^ 90 * (1 / 2 ^ 50) := by
      norm_num
    have c' := mul_le_mul_of_nonneg_right c0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 50)
    have k1 := mul_le_mul_of_nonneg_left
      (show (1 + 1 / 2 ^ 51) * (1 + 1 / 2 ^ 51) ≤ (1 + 1 / 2 ^ 49 : ℝ) by norm_num)
      (show (0 : ℝ) ≤ 251 / 1000 * B by positivity)
    have k2 := mul_le_mul_of_nonneg_left
      (show (1 + 1 / 2 ^ 51) + 1 / 2 ^ 50 ≤ (1 + 1 / 2 ^ 49 : ℝ) by norm_num) C0
    linarith only [b, t, c', k1, k2])
  refine ⟨fr, rb.1, rb.2, ?_⟩
  have a1 : |S * val q - S * P| ≤ 251 / 1000 * E := by
    rw [← mul_sub, abs_mul, abs_of_nonneg s0]
    exact mul_le_mul s1 hE (abs_nonneg _) (by norm_num)
  rw [abs_of_nonneg sq] at et
  rw [abs_of_nonneg tc] at er
  have a2 : |val t - S * val q| ≤ 1001 / 1000 / 2 ^ 52 * (251 / 1000 * B) + 1 / 2 ^ 400 :=
    et.trans (by
      have := mul_le_mul_of_nonneg_left sqB (by positivity : (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52)
      linarith only [this])
  have a3 : |val r - (val t + C)| ≤
      1001 / 1000 / 2 ^ 52 * (2516 / 10000 * B + C * (1 + 1 / 10000)) + 1 / 2 ^ 400 := by
    refine er.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
    have t' : (1 : ℝ) / 2 ^ 399 ≤ 1 / 2 ^ 90 * (1 / 10000) := by norm_num
    linarith only [tb.2, t', c0, B0]
  have tri : |val r - (S * P + C)| ≤
      |val r - (val t + C)| + |val t - S * val q| + |S * val q - S * P| := by
    have e : val r - (S * P + C) =
        (val r - (val t + C)) + (val t - S * val q) + (S * val q - S * P) := by ring
    rw [e]; exact abs_add_three _ _ _
  have t' : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 90 / 2 ^ 70 := by norm_num
  linarith only [tri, a1, a2, a3, t', c0, B0]

private theorem coef {v e : ℝ} {n : ℕ} (hv : |v - e| ≤ 1 / 2 ^ 64) {S : ℝ} (s0 : 0 ≤ S)
    (s1 : S ≤ 1) : |S ^ n * v - S ^ n * e| ≤ 1 / 2 ^ 64 * S ^ n := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg s0 n), mul_comm]
  have := pow_le_pow_left₀ s0 s1 n
  exact mul_le_mul_of_nonneg_right hv (pow_nonneg s0 n)

/-- One Horner step between two arguments. -/
private theorem shift {S A g g' c L M D : ℝ} (s0 : 0 ≤ S) (s1 : S ≤ 251 / 1000) (hd : |S - A| ≤ D)
    (hg : |g - g'| ≤ L) (hM : |g'| ≤ M) (_A0 : 0 ≤ A) :
    |(c + S * g) - (c + A * g')| ≤ 251 / 1000 * L + D * M := by
  have e : (c + S * g) - (c + A * g') = S * (g - g') + (S - A) * g' := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg s0]; exact mul_le_mul s1 hg (abs_nonneg _) (by norm_num)
  · rw [abs_mul]; exact mul_le_mul hd hM (abs_nonneg _) ((abs_nonneg _).trans hd)

/-- The exact polynomial `1/5! + t/7! + … + t^5/15!`. -/
noncomputable def polyR (t : ℝ) : ℝ :=
  1 / 120 + t * (1 / 5040 + t * (1 / 362880 + t * (1 / 39916800 + t * (1 / 6227020800 +
    t * (1 / 1307674368000)))))

/-- The polynomial `q`: within `1.2·2^-52` of the exact one at `a²`, relatively. -/
theorem polyQ_spec (m : Mode) {s : Binary64} (fs : Fin64 s) {A2 : ℝ} (A0 : 0 ≤ A2)
    (A1 : A2 ≤ 1 / 4) (s0 : 0 ≤ val s) (s1 : val s ≤ 251 / 1000)
    (hs : |val s - A2| ≤ 1002 / 1000 / 2 ^ 52 * A2) :
    Fin64 (shaPolyQ m s) ∧ |val (shaPolyQ m s) - polyR A2| ≤ 12 / 10 / 2 ^ 52 * polyR A2 := by
  obtain ⟨f5, v5⟩ := c5
  obtain ⟨f7, v7⟩ := c7
  obtain ⟨f9, v9⟩ := c9
  obtain ⟨f11, v11⟩ := c11
  obtain ⟨f13, v13⟩ := c13
  obtain ⟨f15, v15⟩ := c15
  obtain ⟨g13, n13, b13, e13⟩ := horner_op m (c := d64 wNfC13) (B := 1 / 2 ^ 40) (E := 0) fs f15 f13
    rfl v13 s0 s1 (by rw [v15]; norm_num) (by rw [v15]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (show |val (d64 wNfC15) - 7573384136472607 / 2 ^ 93| ≤ 0 by
      rw [v15, sub_self, abs_zero])
  obtain ⟨g11, n11, b11, e11⟩ := horner_op m (c := d64 wNfC11) (B := 1 / 2 ^ 32) fs g13 f11 rfl v11
    s0 s1 n13 (b13.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) e13
  obtain ⟨g9, n9, b9, e9⟩ := horner_op m (c := d64 wS9d) (B := 1 / 2 ^ 25) fs g11 f9 rfl v9
    s0 s1 n11 (b11.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) e11
  obtain ⟨g7, n7, b7, e7⟩ := horner_op m (c := d64 wS7d) (B := 1 / 2 ^ 18) fs g9 f7 rfl v7
    s0 s1 n9 (b9.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) e9
  obtain ⟨g5, -, -, e5⟩ := horner_op m (c := d64 wS5d) (B := 1 / 2 ^ 12) fs g7 f5 rfl v5
    s0 s1 n7 (b7.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) e7
  refine ⟨g5, ?_⟩
  change |val (shaPolyQ m s) - _| ≤ _ at e5
  set S := val s
  set q := val (shaPolyQ m s)
  -- the constants at `s`, then `s` against `a²`
  have S0 := s0
  have S1 : S ≤ 251 / 1000 := s1
  have hd : |S - A2| ≤ 1002 / 1000 / 2 ^ 52 / 4 := hs.trans (by
    have := mul_le_mul_of_nonneg_left A1 (by positivity : (0 : ℝ) ≤ 1002 / 1000 / 2 ^ 52)
    linarith only [this])
  set k15 : ℝ := 1 / 1307674368000 with hk15
  have M13 : |(1 / 6227020800 : ℝ) + A2 * k15| ≤ 1 / 2 ^ 32 := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right A1 (show 0 ≤ k15 by positivity)
    exact (add_le_add le_rfl this).trans (by rw [hk15]; norm_num)
  have L13 := shift (c := 1 / 6227020800) (g := k15) (g' := k15) (L := 0) (M := 1 / 2 ^ 40) S0 S1
    hd (by rw [sub_self, abs_zero]) (by rw [abs_of_nonneg (by positivity), hk15]; norm_num) A0
  have L11 := shift (c := 1 / 39916800) S0 S1 hd L13 M13 A0
  have M11 : |(1 / 39916800 : ℝ) + A2 * (1 / 6227020800 + A2 * k15)| ≤ 1 / 2 ^ 25 := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul A1 ((le_abs_self _).trans M13) (by positivity) (by norm_num)
    exact (add_le_add le_rfl this).trans (by norm_num)
  have L9 := shift (c := 1 / 362880) S0 S1 hd L11 M11 A0
  have M9 : |(1 / 362880 : ℝ) + A2 * (1 / 39916800 + A2 * (1 / 6227020800 + A2 * k15))| ≤
      1 / 2 ^ 18 := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul A1 ((le_abs_self _).trans M11) (by positivity) (by norm_num)
    exact (add_le_add le_rfl this).trans (by norm_num)
  have L7 := shift (c := 1 / 5040) S0 S1 hd L9 M9 A0
  have M7 : |(1 / 5040 : ℝ) + A2 * (1 / 362880 + A2 * (1 / 39916800 + A2 * (1 / 6227020800 +
      A2 * k15)))| ≤ 1 / 2 ^ 12 := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul A1 ((le_abs_self _).trans M9) (by positivity) (by norm_num)
    exact (add_le_add le_rfl this).trans (by norm_num)
  have L5 := shift (c := 1 / 120) S0 S1 hd L7 M7 A0
  have P0 : 1 / 120 ≤ polyR A2 := by
    unfold polyR
    exact le_add_of_nonneg_right (by positivity)
  have K : |(4803839602528529 / 2 ^ 59 + S * (3660068268593165 / 2 ^ 64 +
      S * (1626697008263629 / 2 ^ 69 + S * (1892883791434041 / 2 ^ 76 +
      S * (6212541674450185 / 2 ^ 85 + S * (7573384136472607 / 2 ^ 93)))))) -
      (1 / 120 + S * (1 / 5040 + S * (1 / 362880 + S * (1 / 39916800 + S * (1 / 6227020800 +
      S * k15)))))| ≤ 1 / 2 ^ 62 := by
    have S2 : S ≤ 1 := S1.trans (by norm_num)
    have d5 : |(4803839602528529 / 2 ^ 59 : ℝ) - 1 / 120| ≤ 3 / 2 ^ 64 := by
      rw [abs_le]; constructor <;> norm_num
    have d7 := coef (n := 1) (v := 3660068268593165 / 2 ^ 64) (e := 1 / 5040)
      (by rw [abs_le]; constructor <;> norm_num) S0 S2
    have d9 := coef (n := 2) (v := 1626697008263629 / 2 ^ 69) (e := 1 / 362880)
      (by rw [abs_le]; constructor <;> norm_num) S0 S2
    have d11 := coef (n := 3) (v := 1892883791434041 / 2 ^ 76) (e := 1 / 39916800)
      (by rw [abs_le]; constructor <;> norm_num) S0 S2
    have d13 := coef (n := 4) (v := 6212541674450185 / 2 ^ 85) (e := 1 / 6227020800)
      (by rw [abs_le]; constructor <;> norm_num) S0 S2
    have d15 := coef (n := 5) (v := 7573384136472607 / 2 ^ 93) (e := k15)
      (by rw [hk15, abs_le]; constructor <;> norm_num) S0 S2
    have p1 : S ^ 1 ≤ 251 / 1000 := by rw [pow_one]; exact S1
    have p2 := (pow_le_pow_left₀ S0 S1 2).trans (show (251 / 1000 : ℝ) ^ 2 ≤ 1 / 10 by norm_num)
    have p3 := (pow_le_pow_left₀ S0 S1 3).trans (show (251 / 1000 : ℝ) ^ 3 ≤ 1 / 10 by norm_num)
    have p4 := (pow_le_pow_left₀ S0 S1 4).trans (show (251 / 1000 : ℝ) ^ 4 ≤ 1 / 10 by norm_num)
    have p5 := (pow_le_pow_left₀ S0 S1 5).trans (show (251 / 1000 : ℝ) ^ 5 ≤ 1 / 10 by norm_num)
    have q1 := abs_le.1 d5
    have q7 := abs_le.1 d7
    have q9 := abs_le.1 d9
    have q11 := abs_le.1 d11
    have q13 := abs_le.1 d13
    have q15 := abs_le.1 d15
    have t : (1 : ℝ) / 2 ^ 64 = 1 / 2 ^ 62 / 4 := by norm_num
    have t3 : (3 : ℝ) / 2 ^ 64 = 1 / 2 ^ 62 * (3 / 4) := by norm_num
    rw [abs_le]
    constructor <;>
      linear_combination (norm := (ring_nf; skip))
        (0 : ℝ) * t
    all_goals
      linarith only [q1.1, q1.2, q7.1, q7.2, q9.1, q9.2, q11.1, q11.2, q13.1, q13.2, q15.1, q15.2,
        p1, p2, p3, p4, p5, t, t3]
  have E5 : |q - (4803839602528529 / 2 ^ 59 + S * (3660068268593165 / 2 ^ 64 +
      S * (1626697008263629 / 2 ^ 69 + S * (1892883791434041 / 2 ^ 76 +
      S * (6212541674450185 / 2 ^ 85 + S * (7573384136472607 / 2 ^ 93))))))| ≤
      103 / 100 / 2 ^ 52 / 120 := by
    refine le_trans (le_of_eq ?_) (e5.trans (by norm_num))
    congr 1
    ring
  have L := L5.trans (show _ ≤ 1 / 100 / 2 ^ 52 / 120 by norm_num)
  have tri := abs_sub_le q (4803839602528529 / 2 ^ 59 + S * (3660068268593165 / 2 ^ 64 +
      S * (1626697008263629 / 2 ^ 69 + S * (1892883791434041 / 2 ^ 76 +
      S * (6212541674450185 / 2 ^ 85 + S * (7573384136472607 / 2 ^ 93)))))) (polyR A2)
  have tri2 := abs_sub_le (4803839602528529 / 2 ^ 59 + S * (3660068268593165 / 2 ^ 64 +
      S * (1626697008263629 / 2 ^ 69 + S * (1892883791434041 / 2 ^ 76 +
      S * (6212541674450185 / 2 ^ 85 + S * (7573384136472607 / 2 ^ 93))))))
      (1 / 120 + S * (1 / 5040 + S * (1 / 362880 + S * (1 / 39916800 + S * (1 / 6227020800 +
      S * k15))))) (polyR A2)
  have L' : |(1 / 120 + S * (1 / 5040 + S * (1 / 362880 + S * (1 / 39916800 + S * (1 / 6227020800 +
      S * k15))))) - polyR A2| ≤ 1 / 100 / 2 ^ 52 / 120 := by unfold polyR; rw [← hk15]; exact L
  have P' := mul_le_mul_of_nonneg_left P0 (by positivity : (0 : ℝ) ≤ 12 / 10 / 2 ^ 52)
  have t : (1 : ℝ) / 2 ^ 62 ≤ 15 / 100 / 2 ^ 52 / 120 * 1 := by norm_num
  linarith only [tri, tri2, E5, K, L', P', t]

/-- `y·C6l`. -/
theorem c1_spec (m : Mode) {y : Binary64} (fy : Fin64 y) {Y aA : ℝ} (vy : val y = Y)
    (Y0 : 0 ≤ Y) (Ya : Y ≤ aA) (aAl : 1 / 2 ^ 78 ≤ aA) (aA4 : aA ≤ 1 / 8) :
    let c1 := ExecFloat.Binary.mul y (d64 wNfC6l) m
    Fin64 c1 ∧ |val c1 - Y * (1 / 6 - 87381 / 2 ^ 19)| ≤ 1 / 2 ^ 52 * aA / 100000 ∧
      |val c1| ≤ 101 / 100 * aA / 2 ^ 20 := by
  intro c1'
  obtain ⟨f6l, v6l⟩ := c6l
  have aA0 : 0 ≤ aA := Y0.trans Ya
  have W0' : (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 := by positivity
  have v6lb : val (d64 wNfC6l) ≤ 1 / 2 ^ 20 := by rw [v6l]; norm_num
  have v6l0 : 0 ≤ val (d64 wNfC6l) := by rw [v6l]; positivity
  have v6le : |val (d64 wNfC6l) - (1 / 6 - 87381 / 2 ^ 19)| ≤ 1 / 2 ^ 70 := by
    rw [v6l, abs_le]; constructor <;> norm_num
  have yl0 : 0 ≤ val y * val (d64 wNfC6l) := by rw [vy]; exact mul_nonneg Y0 v6l0
  have ylu : val y * val (d64 wNfC6l) ≤ aA / 2 ^ 20 := by
    rw [vy]
    exact (mul_le_mul Ya v6lb v6l0 aA0).trans (le_of_eq (by ring))
  obtain ⟨fc1, ec1⟩ := mul_op m fy f6l (by
    rw [abs_of_nonneg yl0]; linarith only [ylu, aA4])
  set c1 := ExecFloat.Binary.mul y (d64 wNfC6l) m with hc1
  rw [abs_of_nonneg yl0] at ec1
  have c1e : |val c1 - Y * (1 / 6 - 87381 / 2 ^ 19)| ≤ 1 / 2 ^ 52 * (aA) / 100000 := by
    have k1 := ec1.trans (add_le_add (mul_le_mul_of_nonneg_left ylu W0') le_rfl)
    have k2 : |val y * val (d64 wNfC6l) - Y * (1 / 6 - 87381 / 2 ^ 19)| ≤
        aA * (1 / 2 ^ 70) := by
      rw [vy, ← mul_sub, abs_mul, abs_of_nonneg Y0]
      exact mul_le_mul Ya v6le (abs_nonneg _) aA0
    have tri := abs_sub_le (val c1) (val y * val (d64 wNfC6l)) (Y * (1 / 6 - 87381 / 2 ^ 19))
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 52 / 2 ^ 20 * (1 / 2 ^ 78) := by norm_num
    have t' := mul_le_mul_of_nonneg_left aAl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52 / 2 ^ 20)
    linarith only [tri, k1, k2, t, t', aA0]
  have c1b : |val c1| ≤ 101 / 100 * (aA) / 2 ^ 20 := by
    have k := abs_le_of_sub ec1
    rw [abs_of_nonneg yl0] at k
    have k2 := mul_le_mul_of_nonneg_right
      (show (1001 / 1000 / 2 ^ 52 : ℝ) ≤ 1 / 1000 by norm_num) yl0
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 1000 / 2 ^ 20 * (1 / 2 ^ 78) := by norm_num
    have t' := mul_le_mul_of_nonneg_left aAl (by positivity : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 20)
    linarith only [k, k2, t, t', ylu, aA0]
  exact ⟨fc1, c1e, c1b⟩

end Poly

end Mathri.Sinh
