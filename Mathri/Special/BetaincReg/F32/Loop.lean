/-
The recurrence of the fraction in binary64, with FMA or without: `loF f A B R X Y L` is `p₁₄/q₁₄`, for `R ≈ a + b`, `Y ≈ 1 - x` and
`L ≈ a - (a+b)·x`. Every operation adds one to a count of `2^-52·p̂_n` and `2^-52·q̂_n`, the majorants of `Mathri.Special.BetaincReg.Grow`
(`loF_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.MaAb
public import Mathri.Special.BetaincReg.GrowAll
public import Mathri.Special.GammaInc.LoopsErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc

/-- `1/(a+2n+1)`, `n·(b-n)·x`, `α_n` and `β_n`. -/
def icF (A : Binary64) (n : ℕ) : Binary64 := cN 1 / (A + cN (2 * n + 1))
def nbF (B X : Binary64) (n : ℕ) : Binary64 := cN n * (B - cN n) * X
def alF (A R X N I : Binary64) (n : ℕ) : Binary64 := (A + cN (n - 1)) * (R + cN (n - 1)) * N * X * I * I
def beF (f : Bool) (A Y L N I J : Binary64) (n : ℕ) : Binary64 :=
  ma f N I (ma f ((A + cN n) * J) (L + cN 1 + cN n * (cN 1 + Y)) (cN n))

/-- `m` steps from the step `n` on, `I = 1/(a+2n-1)`. -/
def loG (f : Bool) (A B R X Y L : Binary64) : ℕ → ℕ → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64
  | 0, _, _, _, P, _, Q => P / Q
  | m + 1, n, I, P', P, Q', Q =>
    let J := icF A n
    let N := nbF B X n
    let S := alF A R X N I n
    let T := beF f A Y L N I J n
    loG f A B R X Y L m (n + 1) J P (ma f T P (S * P')) Q (ma f T Q (S * Q'))

def loF (f : Bool) (A B R X Y L : Binary64) : Binary64 :=
  let I := cN 1 / (A + cN 1)
  let Q := A * I * (L + cN 1)
  let J := icF A 1
  let N := nbF B X 1
  let S := alF A R X N I 1
  let T := beF f A Y L N I J 1
  loG f A B R X Y L 12 2 J (cN 1) T Q (ma f T Q S)

/-- What is known of the arguments. -/
structure LoIn (A B R X Y L : Binary64) (a b x : ℝ) : Prop where
  A : Fin64 A ∧ val A = a
  B : Fin64 B ∧ val B = b
  R : Nr 1 R (a + b)
  X : Nr 1 X x
  Y : Nr 1 Y (1 - x)
  L : Ab 4 L (a - (a + b) * x) (|a - (a + b) * x| + 1 / 2 ^ 60)
  a0 : 1 / 2 ^ 149 ≤ a
  a1 : a ≤ 2 ^ 128
  b0 : 1 / 2 ^ 149 ≤ b
  b1 : b ≤ 2 ^ 128
  x0 : 1 / 2 ^ 149 ≤ x
  x1 : x < 1
  y0 : 1 / 2 ^ 149 ≤ 1 - x
  l : |a - (a + b) * x| ≤ 2 ^ 14
  t : b * x ≤ 2 ^ 14

/-- Bounds by powers of two. -/
def Bd (i j : ℕ) (x : ℝ) : Prop := 1 / 2 ^ i ≤ x ∧ x ≤ 2 ^ j

theorem Bd.pos {i j : ℕ} {x : ℝ} (h : Bd i j x) : 0 < x := lt_of_lt_of_le (by positivity) h.1
theorem Bd.mid {i j : ℕ} {x : ℝ} (h : Bd i j x) (hi : i ≤ 900) (hj : j ≤ 900) : Mid x :=
  ⟨le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hi)) h.1, h.2.trans (pow_le_pow_right₀ (by norm_num) hj)⟩
theorem Bd.mul {i j k l : ℕ} {x y : ℝ} (h : Bd i j x) (g : Bd k l y) : Bd (i + k) (j + l) (x * y) :=
  ⟨by rw [pow_add, ← one_div_mul_one_div]; exact mul_le_mul h.1 g.1 (by positivity) h.pos.le,
    by rw [pow_add]; exact mul_le_mul h.2 g.2 g.pos.le (by positivity)⟩
theorem Bd.div {i j k l : ℕ} {x y : ℝ} (h : Bd i j x) (g : Bd k l y) : Bd (i + l) (j + k) (x / y) := by
  have y0 := g.pos
  constructor
  · rw [le_div_iff₀ y0, pow_add, ← one_div_mul_one_div, mul_assoc]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans h.1
    rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact g.2
  · rw [div_le_iff₀ y0, pow_add, mul_assoc]
    refine h.2.trans (le_mul_of_one_le_right (by positivity) ?_)
    have := mul_le_mul_of_nonneg_left g.1 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    rwa [mul_one_div, div_self (by positivity)] at this
theorem Bd.mono {i j k l : ℕ} {x : ℝ} (h : Bd i j x) (hi : i ≤ k) (hj : j ≤ l) : Bd k l x :=
  ⟨le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hi)) h.1, h.2.trans (pow_le_pow_right₀ (by norm_num) hj)⟩

section
variable {A B R X Y L I J : Binary64} {a b x : ℝ} {f : Bool} {n : ℕ}

/-- A parameter plus a number. -/
private theorem p_add {P : Binary64} {p : ℝ} {k m : ℕ} (hP : Nr k P p) (h0 : 1 / 2 ^ 149 ≤ p) (h1 : p ≤ 2 ^ 129) (hm : m < 40) (hk : k ≤ 100) :
    Nr (k + 1) (P + cN m) (p + m) ∧ Bd 149 130 (p + m) := by
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have m1 : (m : ℝ) ≤ 40 := by exact_mod_cast hm.le
  have q : Bd 149 130 (p + m) := ⟨by linarith only [h0, m0], by norm_num at h1 ⊢; linarith only [h1, m1]⟩
  exact ⟨hP.add (cN_nr hm k) (q.mid (by norm_num) (by norm_num)) (by omega), q⟩

private theorem ic_near (h : LoIn A B R X Y L a b x) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < 40) :
    Nr 2 (cN 1 / (A + cN m)) (1 / (a + m)) ∧ Bd 130 0 (1 / (a + m)) := by
  obtain ⟨fA, vA⟩ := h.A
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have nA : Nr 0 A a := by have := Nr.exact fA (by rw [vA]; exact a0.le) 0; rwa [vA] at this
  obtain ⟨n1, q1⟩ := p_add nA h.a0 (h.a1.trans (by norm_num)) hm (by norm_num)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have q : Bd 130 0 (1 / (a + m)) := ⟨one_div_le_one_div_of_le q1.pos q1.2, by rw [pow_zero, div_le_one q1.pos]; linarith only [m1, a0]⟩
  have c := cN_nr (n := 1) (by norm_num) 0
  rw [Nat.cast_one] at c
  exact ⟨Ab.div c n1 q1.pos (q.mid (by norm_num) (by norm_num)) (by norm_num), q⟩

/-- `b - n` with the bound `m`: `|b - n| + 2^-60` or `b + n`. -/
private theorem bn_near (h : LoIn A B R X Y L a b x) (hn : n < 40) {m : ℝ} (hm : |b - n| ≤ m) (h0 : 1 / 2 ^ 60 ≤ m) : Ab 1 (B - cN n) (b - n) m := by
  obtain ⟨fB, vB⟩ := h.B
  obtain ⟨fc, vc⟩ := cN_spec hn
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n1 : (n : ℝ) ≤ 40 := by exact_mod_cast hn.le
  have F : Fin64 (B - cN n) := sub_fin fB fc (by
    rw [vB, vc]
    have t : (2 : ℝ) ^ 129 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    refine le_trans ?_ t
    have b1 := h.b1
    norm_num at b1 ⊢
    rw [abs_le]; constructor <;> linarith only [b0, b1, n0, n1])
  refine ⟨F, hm, ?_⟩
  rw [sub_val F, vB, vc]
  have E := roundAt_err (b - n)
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have η0 : η ≤ 1 / 2 ^ 53 * (1 / 2 ^ 60) := by norm_num [η]
  rw [u0] at E
  push_cast
  linarith only [E, η0, hm, h0]

private theorem nb_near (h : LoIn A B R X Y L a b x) (hn1 : 1 ≤ n) (hn : n ≤ 13) {m : ℝ} (hm : |b - n| ≤ m) (h0 : 1 / 2 ^ 60 ≤ m) (h1 : m ≤ 2 ^ 129) :
    Ab 4 (nbF B X n) (n * (b - n) * x) (n * m * x) ∧ Bd 209 133 (n * m * x) := by
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n1 : (n : ℝ) ≤ 13 := by exact_mod_cast hn
  have bn : Bd 0 4 (n : ℝ) := ⟨by rw [pow_zero, div_one]; exact n0, by linarith only [n1]⟩
  have bm : Bd 60 129 m := ⟨h0, h1⟩
  have bx : Bd 149 0 x := ⟨h.x0, by norm_num; exact h.x1.le⟩
  have p := (cN_nr (n := n) (by omega) 0).mul (bn_near h (by omega) hm h0) ((bn.mul bm).mid (by norm_num) (by norm_num)) (by norm_num)
  exact ⟨p.mul h.X (((bn.mul bm).mul bx).mid (by norm_num) (by norm_num)) (by norm_num), ((bn.mul bm).mul bx).mono (by norm_num) (by norm_num)⟩

theorem ag_pos (h : LoIn A B R X Y L a b x) (hn1 : 1 ≤ n) : 0 < ag 1 a b x n := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n1 : 0 ≤ (n : ℝ) - 1 := by linarith only [n0]
  have n2 : 0 < a + 2 * (n : ℝ) - 1 := by linarith only [n0, a0]
  unfold ag; push_cast; positivity

/-- **`α_n`.** -/
theorem al_near (h : LoIn A B R X Y L a b x) (hn1 : 1 ≤ n) (hn : n ≤ 13) (hI : Nr 2 I (1 / (a + 2 * n - 1)) ∧ Bd 130 0 (1 / (a + 2 * n - 1))) :
    Ab 17 (alF A R X (nbF B X n) I n) (al a b x n) (ag 1 a b x n) ∧ 1 / 2 ^ 870 ≤ ag 1 a b x n := by
  obtain ⟨fA, vA⟩ := h.A
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n13 : (n : ℝ) ≤ 13 := by exact_mod_cast hn
  have nA : Nr 0 A a := by have := Nr.exact fA (by rw [vA]; exact a0.le) 0; rwa [vA] at this
  have hb1 := h.b1
  have ha1 := h.a1
  obtain ⟨a1, a2⟩ := p_add nA h.a0 (h.a1.trans (by norm_num)) (m := n - 1) (by omega) (by norm_num)
  obtain ⟨r1, r2⟩ := p_add h.R (h.a0.trans (by linarith only [b0])) (by norm_num at ha1 hb1 ⊢; linarith only [ha1, hb1]) (m := n - 1) (by omega) (by norm_num)
  obtain ⟨b1, b2⟩ := nb_near h hn1 hn (m := b + n) (by rw [abs_le]; constructor <;> linarith only [b0, n0]) (by norm_num; linarith only [b0, n0])
    (by norm_num at hb1 ⊢; linarith only [hb1, n13])
  have b2' : Bd 149 133 (n * (b + n) * x) := by
    refine ⟨?_, b2.2⟩
    have : 1 ≤ n * (b + n) := one_le_mul_of_one_le_of_one_le n0 (by linarith only [b0, n0])
    have x0 := h.x0
    exact x0.trans (le_mul_of_one_le_left (le_trans (by positivity) x0) this)
  have bx : Bd 149 0 x := ⟨h.x0, by norm_num; exact h.x1.le⟩
  obtain ⟨i1, i2⟩ := hI
  have e : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn1]; simp
  rw [e] at a1 a2 r1 r2
  have q1 := a2.mul r2
  have q2 := q1.mul b2'
  have q3 := q2.mul bx
  have q4 := q3.mul i2
  have q5 := q4.mul i2
  have k := ((((a1.mul r1 (q1.mid (by norm_num) (by norm_num)) (by norm_num)).mul b1 (q2.mid (by norm_num) (by norm_num)) (by norm_num)).mul h.X
    (q3.mid (by norm_num) (by norm_num)) (by norm_num)).mul i1 (q4.mid (by norm_num) (by norm_num)) (by norm_num)).mul i1
      (q5.mid (by norm_num) (by norm_num)) (by norm_num)
  have c0 : 0 < a + 2 * (n : ℝ) - 1 := by linarith only [a0, n0]
  have e1 : (a + (n - 1)) * (a + b + (n - 1)) * (n * (b - n) * x) * x * (1 / (a + 2 * n - 1)) * (1 / (a + 2 * n - 1)) = al a b x n := by
    unfold al; field_simp
  have e2 : (a + (n - 1)) * (a + b + (n - 1)) * (n * (b + n) * x) * x * (1 / (a + 2 * n - 1)) * (1 / (a + 2 * n - 1)) = ag 1 a b x n := by
    unfold ag; push_cast; field_simp
  rw [e1, e2] at k
  rw [e2] at q5
  exact ⟨k, (q5.mono (k := 870) (l := 900) (by norm_num) (by norm_num)).1⟩

/-- **`β_n`.** -/
theorem be_near (h : LoIn A B R X Y L a b x) (hn1 : 1 ≤ n) (hn : n ≤ 13) (hI : Nr 2 I (1 / (a + 2 * n - 1)) ∧ Bd 130 0 (1 / (a + 2 * n - 1)))
    (hJ : Nr 2 J (1 / (a + 2 * n + 1)) ∧ Bd 130 0 (1 / (a + 2 * n + 1))) (hb : bta a b x n ≤ 2 * bt a b x n) :
    Nr 39 (beF f A Y L (nbF B X n) I J n) (bt a b x n) ∧ 1 / 2 ≤ bt a b x n := by
  obtain ⟨fA, vA⟩ := h.A
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have x1 := h.x1
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n13 : (n : ℝ) ≤ 13 := by exact_mod_cast hn
  have nA : Nr 0 A a := by have := Nr.exact fA (by rw [vA]; exact a0.le) 0; rwa [vA] at this
  have hb1 := h.b1
  obtain ⟨a1, a2⟩ := p_add nA h.a0 (h.a1.trans (by norm_num)) (m := n) (by omega) (by norm_num)
  have c0 : 0 < a + 2 * (n : ℝ) - 1 := by linarith only [a0, n0]
  have c1 : 0 < a + 2 * (n : ℝ) + 1 := by linarith only [a0, n0]
  have m0 := abs_nonneg (b - n)
  obtain ⟨b1, b2⟩ := nb_near h hn1 hn (m := |b - n| + 1 / 2 ^ 60) (by linarith only) (by linarith only [m0]) (by
    have : |b - n| ≤ b + 13 := by rw [abs_le]; constructor <;> linarith only [b0, n0, n13]
    norm_num at hb1 ⊢; linarith only [hb1, this])
  -- `λ + 1 + n(2 - x)`
  have l0 := abs_nonneg (a - (a + b) * x)
  have l1 := h.l
  have n1 := cN_nr (n := 1) (by norm_num) 4
  rw [Nat.cast_one] at n1
  have s1 := Ab.addK (K := 1) (e := |a - (a + b) * x| + 1 / 2 ^ 60 + 1) h.L n1 (mid_ge (by linarith only [l0]) (le_trans (by linarith only [l1]) (by norm_num : (2 : ℝ) ^ 15 ≤ 2 ^ 900)))
    ((abs_add_le _ _).trans (by rw [abs_one]; linarith only)) (by push_cast; linarith only) (by norm_num)
  have n1' := cN_nr (n := 1) (by norm_num) 1
  rw [Nat.cast_one] at n1'
  have s2 := Nr.add n1' h.Y (mid_ge (by linarith only [x1]) (le_trans (by linarith only [x0] : _ ≤ (2 : ℝ)) (by norm_num))) (by norm_num)
  have s3 := (cN_nr (n := n) (by omega) 0).mul s2 (mid_ge (by nlinarith only [n0, x1]) (le_trans (by nlinarith only [n0, n13, x0] : _ ≤ (26 : ℝ)) (by norm_num))) (by norm_num)
  have g0 : 1 ≤ n * (1 + (1 - x)) := by nlinarith only [n0, x1]
  have g1 : n * (1 + (1 - x)) ≤ 26 := by nlinarith only [n0, n13, x0]
  set M := |a - (a + b) * x| + 1 / 2 ^ 60 + 1 + n * (1 + (1 - x)) with hM
  have M0 : 1 ≤ M := by linarith only [hM, l0, g0]
  have M1 : M ≤ 2 ^ 15 := by linarith only [hM, l1, g1]
  have s4 := Ab.addK (K := 1) (e := M) (s1.mono (m := 5) (by norm_num) le_rfl) (s3.mono (m := 5) (by norm_num) le_rfl) (mid_ge M0 (M1.trans (by norm_num)))
    ((abs_add_le _ _).trans (add_le_add s1.2.1 s3.2.1)) (by push_cast; linarith only [hM]) (by norm_num)
  -- the products
  have F0 : 1 / 3 ≤ (a + n) * (1 / (a + 2 * n + 1)) := by rw [mul_one_div, div_le_div_iff₀ (by norm_num) c1]; linarith only [a0, n0]
  have F1 : (a + n) * (1 / (a + 2 * n + 1)) ≤ 1 := by rw [mul_one_div, div_le_one c1]; linarith only [n0]
  have t1 := a1.mul hJ.1 (Bd.mid (i := 2) (j := 0) ⟨le_trans (by norm_num) F0, by rw [pow_zero]; exact F1⟩ (by norm_num) (by norm_num)) (by norm_num)
  set F := (a + n) * (1 / (a + 2 * n + 1)) with hF
  have FM : Bd 2 15 (F * M) := by
    simpa using (show Bd 2 0 F from ⟨le_trans (by norm_num) F0, by rw [pow_zero]; exact F1⟩).mul (show Bd 0 15 M from ⟨by rw [pow_zero, div_one]; exact M0, M1⟩)
  have t2 := ab_ma f (N := 11) t1 s4 (cN_nr (n := n) (by omega) 0) (FM.mid (by norm_num) (by norm_num))
    (mid_ge (by linarith only [FM.pos, n0]) (le_trans (by linarith only [FM.2, n13] : _ ≤ (2 : ℝ) ^ 16) (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
  have nI := b2.mul hI.2
  have top : F * M + n ≤ 2 ^ 16 := by linarith only [FM.2, n13]
  have t3 := ab_ma f (N := 12) b1 hI.1 t2 (nI.mid (by norm_num) (by norm_num))
    ((show Bd 0 134 _ from ⟨by rw [pow_zero, div_one]; linarith only [nI.pos, FM.pos, n0], by
      have := nI.2; norm_num at this top ⊢; linarith only [this, top]⟩).mid (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have e1 : n * (b - n) * x * (1 / (a + 2 * n - 1)) + (F * (a - (a + b) * x + 1 + n * (1 + (1 - x))) + n) = bt a b x n := by
    rw [hF]; unfold bt; ring
  rw [e1] at t3
  -- the terms of `β_n`
  have e2 : |n * (b - n) * x / (a + 2 * n - 1)| = n * |b - n| * x * (1 / (a + 2 * n - 1)) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos c0, abs_of_pos x0, abs_of_nonneg (by linarith only [n0] : (0 : ℝ) ≤ n)]; ring
  have e3 : bta a b x n = n + n * |b - n| * x * (1 / (a + 2 * n - 1)) + F * (|a - (a + b) * x| + 1 + n * (2 - x)) := by
    unfold bta; rw [e2, hF]; ring
  have hB : 1 ≤ bta a b x n := by
    rw [e3]
    have p1 : 0 ≤ n * |b - n| * x * (1 / (a + 2 * n - 1)) := by positivity
    have p2 : 0 ≤ F * (|a - (a + b) * x| + 1 + n * (2 - x)) := mul_nonneg (by linarith only [F0]) (by linarith only [l0, g0])
    linarith only [p1, p2, n0]
  have b12 : 1 / 2 ≤ bt a b x n := by linarith only [hB, hb]
  have sm : n * (|b - n| + 1 / 2 ^ 60) * x * (1 / (a + 2 * n - 1)) + (F * M + n) ≤ 3 * bt a b x n := by
    have w1 : n * x * (1 / (a + 2 * n - 1)) ≤ 13 := by
      have i1 : 1 / (a + 2 * n - 1) ≤ 1 := by have := hI.2.2; rwa [pow_zero] at this
      calc n * x * (1 / (a + 2 * n - 1)) ≤ 13 * 1 * 1 := by gcongr
        _ = 13 := by norm_num
    have w2 : n * (|b - n| + 1 / 2 ^ 60) * x * (1 / (a + 2 * n - 1)) + (F * M + n) =
        bta a b x n + 1 / 2 ^ 60 * (n * x * (1 / (a + 2 * n - 1))) + 1 / 2 ^ 60 * F := by rw [e3, hM]; ring
    rw [w2]; linarith only [w1, F1, hb, b12]
  refine ⟨⟨t3.1, (abs_of_pos (by linarith only [b12])).le, t3.2.2.trans ?_⟩, b12⟩
  push_cast
  linarith only [sm]

/-- Upper bounds, and a better lower bound of `α̂_n` from `n = 2` on. -/
theorem be_up (h : LoIn A B R X Y L a b x) (hn1 : 1 ≤ n) (hn : n ≤ 13) : bt a b x n ≤ 2 ^ 18 ∧ ag 1 a b x n ≤ 2 ^ 33 ∧ (2 ≤ n → 1 / 2 ^ 304 ≤ ag 1 a b x n) := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have x1 := h.x1
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n13 : (n : ℝ) ≤ 13 := by exact_mod_cast hn
  have c0 : 0 < a + 2 * (n : ℝ) - 1 := by linarith only [a0, n0]
  have c1 : 0 < a + 2 * (n : ℝ) + 1 := by linarith only [a0, n0]
  obtain ⟨l1, l2⟩ := abs_le.1 h.l
  have t := h.t
  have nx : n * x ≤ 13 := by nlinarith only [n0, n13, x0, x1]
  have nb : n * (b + n) * x ≤ 2 ^ 18 := by
    have k1 : n * (b * x) ≤ 13 * 2 ^ 14 := mul_le_mul n13 t (by positivity) (by norm_num)
    have k2 : n * (n * x) ≤ 13 * 13 := mul_le_mul n13 nx (by positivity) (by norm_num)
    linarith only [k1, k2]
  have p0 : 0 ≤ n * (b + n) * x := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold bt
    have t1 : n * (b - n) * x / (a + 2 * n - 1) ≤ 13 * 2 ^ 14 := by
      rw [div_le_iff₀ c0]
      have k1 : n * (b * x) ≤ 13 * 2 ^ 14 := mul_le_mul n13 t (by positivity) (by norm_num)
      have k2 : 0 ≤ n * n * x := by positivity
      linarith only [k1, k2, a0, n0]
    have t2 : (a + n) / (a + 2 * n + 1) * (a - (a + b) * x + 1 + n * (2 - x)) ≤ 1 * (2 ^ 14 + 27) := by
      refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (2 : ℝ) ^ 14 + 27) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by rw [div_le_one c1]; linarith only [n0]) (by norm_num))
      have : 0 ≤ n * x := by positivity
      linarith only [l2, this, n13]
    linarith only [t1, t2, n13]
  · have e : ag 1 a b x n = (a + (n - 1)) / (a + 2 * n - 1) * (((a + b) * x + (n - 1) * x) / (a + 2 * n - 1)) * (n * (b + n) * x) := by
      unfold ag; push_cast; field_simp
    have k1 : (a + (n - 1)) / (a + 2 * n - 1) ≤ 1 := by rw [div_le_one c0]; linarith only [n0]
    have k0 : 0 ≤ (a + (n - 1)) / (a + 2 * n - 1) := div_nonneg (by linarith only [a0, n0]) c0.le
    have k3 : 0 ≤ (n - 1) * x := mul_nonneg (by linarith only [n0]) x0.le
    have k2 : ((a + b) * x + (n - 1) * x) / (a + 2 * n - 1) ≤ 2 ^ 15 := by
      rw [div_le_iff₀ c0]; linarith only [l1, nx, x0, a0, n0]
    have k4 : 0 ≤ ((a + b) * x + (n - 1) * x) / (a + 2 * n - 1) := by positivity
    rw [e]
    calc _ ≤ 1 * (2 ^ 15 : ℝ) * 2 ^ 18 := mul_le_mul (mul_le_mul k1 k2 k4 one_pos.le) nb p0 (by positivity)
      _ = _ := by norm_num
  · intro h2
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have e : ag 1 a b x n = (a + (n - 1)) / (a + 2 * n - 1) * ((a + b + (n - 1)) / (a + 2 * n - 1)) * (n * (b + n)) * (x * x) := by
      unfold ag; push_cast; field_simp
    have k1 : 1 / 3 ≤ (a + (n - 1)) / (a + 2 * n - 1) := by rw [div_le_div_iff₀ (by norm_num) c0]; linarith only [n2, a0]
    have k2 : 1 / 3 ≤ (a + b + (n - 1)) / (a + 2 * n - 1) := by rw [div_le_div_iff₀ (by norm_num) c0]; linarith only [n2, a0, b0]
    have k3 : 1 ≤ n * (b + n) := one_le_mul_of_one_le_of_one_le n0 (by linarith only [b0, n0])
    have k4 := mul_le_mul h.x0 h.x0 (by positivity) x0.le
    rw [e]
    calc (1 : ℝ) / 2 ^ 304 ≤ 1 / 3 * (1 / 3) * 1 * (1 / 2 ^ 149 * (1 / 2 ^ 149)) := by
          rw [show (2 : ℝ) ^ 304 = 2 ^ 6 * (2 ^ 149 * 2 ^ 149) by rw [← pow_add, ← pow_add], one_div_mul_one_div, one_div_mul_one_div, mul_one,
            one_div_mul_one_div]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      _ ≤ _ := by gcongr

/-- One step of a sequence. -/
private theorem st_near {k i j : ℕ} {T S U V : Binary64} {t s s' u v u' v' : ℝ} (hT : Nr 39 T t) (t0 : 1 / 2 ≤ t) (t1 : t ≤ 2 ^ 18)
    (hS : Ab 17 S s s') (s0 : 1 / 2 ^ 304 ≤ s') (s1 : s' ≤ 2 ^ 33) (hU : Ab k U u u') (hV : Ab k V v v') (bu : Bd i j u') (bv : Bd i j v')
    (hk : k + 41 ≤ 2 ^ 22) (hi : i ≤ 500) (hj : j ≤ 800) :
    Ab (k + 41) (ma f T V (S * U)) (t * v + s * u) (t * v' + s' * u') ∧ Bd (i + 1) (j + 35) (t * v' + s' * u') := by
  have bt' : Bd 1 18 t := ⟨by rw [pow_one]; exact t0, t1⟩
  have bs : Bd 304 33 s' := ⟨s0, s1⟩
  have p1 := bt'.mul bv
  have p2 := bs.mul bu
  have b : Bd (i + 1) (j + 35) (t * v' + s' * u') := by
    refine ⟨?_, ?_⟩
    · have := p1.1
      rw [add_comm 1 i] at this; linarith only [this, p2.pos]
    · have h1 := p1.2
      have h2 := p2.2
      have e : (0 : ℝ) < 2 ^ j := by positivity
      rw [pow_add] at h1 h2 ⊢
      norm_num at h1 h2 ⊢
      linarith only [h1, h2, e]
  have a := hS.mul hU (p2.mid (by omega) (by omega)) (by omega)
  have r := ab_ma f (N := k + 40) hT hV a (p1.mid (by omega) (by omega)) (b.mid (by omega) (by omega)) (by omega) (by omega) (by omega)
  exact ⟨r, b⟩

/-- The rest of the recurrence, from the step `n + 1` on. -/
private theorem loG_near (h : LoIn A B R X Y L a b x) (hG : ∀ n : ℕ, n < 13 → bta a b x (n + 1) ≤ 2 * bt a b x (n + 1)) {z : ℝ} :
    ∀ (m n k i j : ℕ) {I P' P Q' Q : Binary64}, 1 ≤ n → n + 1 + m = 14 → k + 41 * m ≤ 2 ^ 22 → i + m ≤ 500 → j + 35 * m ≤ 800 →
      (Nr 2 I (1 / (a + 2 * ((n + 1 : ℕ) : ℝ) - 1)) ∧ Bd 130 0 (1 / (a + 2 * ((n + 1 : ℕ) : ℝ) - 1))) →
      Ab k P' (pn a b x n) (rg 1 a b x 0 1 n) → Ab k P (pn a b x (n + 1)) (rg 1 a b x 0 1 (n + 1)) →
      Ab k Q' (qn a b x n) (rg 1 a b x 1 z n) → Ab k Q (qn a b x (n + 1)) (rg 1 a b x 1 z (n + 1)) →
      Bd i j (rg 1 a b x 0 1 n) → Bd i j (rg 1 a b x 0 1 (n + 1)) → Bd i j (rg 1 a b x 1 z n) → Bd i j (rg 1 a b x 1 z (n + 1)) →
      ∃ U V, loG f A B R X Y L m (n + 1) I P' P Q' Q = U / V ∧ Ab (k + 41 * m) U (pn a b x 14) (rg 1 a b x 0 1 14) ∧
        Ab (k + 41 * m) V (qn a b x 14) (rg 1 a b x 1 z 14) ∧ Bd (i + m) (j + 35 * m) (rg 1 a b x 0 1 14) ∧
        Bd (i + m) (j + 35 * m) (rg 1 a b x 1 z 14)
  | 0, n, k, i, j, I, P', P, Q', Q, _, e, _, _, _, _, _, hP, _, hQ, _, bP, _, bQ => by
    obtain rfl : n = 13 := by omega
    exact ⟨P, Q, rfl, hP, hQ, bP, bQ⟩
  | m + 1, n, k, i, j, I, P', P, Q', Q, hn, e, hk, hi, hj, hI, hP', hP, hQ', hQ, bP', bP, bQ', bQ => by
    have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
    have hJ : Nr 2 (icF A (n + 1)) (1 / (a + 2 * ((n + 1 : ℕ) : ℝ) + 1)) ∧ Bd 130 0 (1 / (a + 2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
      have := ic_near h (m := 2 * (n + 1) + 1) (by omega) (by omega)
      rwa [show a + ((2 * (n + 1) + 1 : ℕ) : ℝ) = a + 2 * ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at this
    obtain ⟨t1, t2⟩ := be_near (f := f) h (n := n + 1) (by omega) (by omega) hI hJ (by have := hG n (by omega); push_cast; exact this)
    obtain ⟨s1, -⟩ := al_near h (n := n + 1) (by omega) (by omega) hI
    obtain ⟨u1, u2, u3⟩ := be_up h (n := n + 1) (by omega) (by omega)
    have u3 := u3 (by omega)
    obtain ⟨p1, p2⟩ := st_near (f := f) t1 t2 u1 s1 u3 u2 hP' hP bP' bP (by omega) (by omega) (by omega)
    obtain ⟨q1, q2⟩ := st_near (f := f) t1 t2 u1 s1 u3 u2 hQ' hQ bQ' bQ (by omega) (by omega) (by omega)
    have c : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; rfl
    have hJ' : Nr 2 (icF A (n + 1)) (1 / (a + 2 * ((n + 1 + 1 : ℕ) : ℝ) - 1)) ∧ Bd 130 0 (1 / (a + 2 * ((n + 1 + 1 : ℕ) : ℝ) - 1)) := by
      rwa [show a + 2 * ((n + 1 + 1 : ℕ) : ℝ) - 1 = a + 2 * ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    rw [c] at p1 p2 q1 q2
    obtain ⟨U, V, w1, w2, w3, w4, w5⟩ := loG_near h hG (z := z) m (n + 1) (k + 41) (i + 1) (j + 35) (by omega) (by omega) (by omega) (by omega) (by omega) hJ'
      (hP.mono (by omega) le_rfl) p1 (hQ.mono (by omega) le_rfl) q1 (bP.mono (by omega) (by omega)) p2 (bQ.mono (by omega) (by omega)) q2
    refine ⟨U, V, w1, ?_, ?_, ?_, ?_⟩
    · rwa [show k + 41 * (m + 1) = k + 41 + 41 * m by ring]
    · rwa [show k + 41 * (m + 1) = k + 41 + 41 * m by ring]
    · rwa [show i + (m + 1) = i + 1 + m by ring, show j + 35 * (m + 1) = j + 35 + 35 * m by ring]
    · rwa [show i + (m + 1) = i + 1 + m by ring, show j + 35 * (m + 1) = j + 35 + 35 * m by ring]

/-- **The fraction.** -/
theorem loF_near (h : LoIn A B R X Y L a b x) (hG : Grow a b x) :
    Nr 2300000 (loF f A B R X Y L) (pn a b x 14 / qn a b x 14) ∧ Mid (pn a b x 14 / qn a b x 14) := by
  obtain ⟨g1, g2, g3⟩ := hG
  obtain ⟨fA, vA⟩ := h.A
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have nA : Nr 0 A a := by have := Nr.exact fA (by rw [vA]; exact a0.le) 0; rwa [vA] at this
  have l0 := abs_nonneg (a - (a + b) * x)
  have l1 := h.l
  -- `q₁`
  obtain ⟨i1, i2⟩ := ic_near h (m := 1) le_rfl (by norm_num)
  rw [Nat.cast_one] at i1 i2
  have F0 : 1 / 2 ^ 150 ≤ a * (1 / (a + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := h.a0
    rw [div_le_iff₀ (by positivity)] at this
    rw [show (2 : ℝ) ^ 150 = 2 ^ 149 * 2 by rw [pow_succ]]
    have w : (1 : ℝ) ≤ 2 ^ 149 := one_le_pow₀ (by norm_num)
    have := mul_le_mul_of_nonneg_left w a0.le
    linarith only [‹1 ≤ a * 2 ^ 149›, this]
  have F1 : a * (1 / (a + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith only
  have bF : Bd 150 0 (a * (1 / (a + 1))) := ⟨F0, by rw [pow_zero]; exact F1⟩
  have k1 := nA.mul i1 (bF.mid (by norm_num) (by norm_num)) (by norm_num)
  have n1 := cN_nr (n := 1) (by norm_num) 4
  rw [Nat.cast_one] at n1
  have s1 := Ab.addK (K := 1) (e := |a - (a + b) * x| + 1 / 2 ^ 60 + 1) h.L n1 (mid_ge (by linarith only [l0]) (le_trans (by linarith only [l1]) (by norm_num : (2 : ℝ) ^ 15 ≤ 2 ^ 900)))
    ((abs_add_le _ _).trans (by rw [abs_one]; linarith only)) (by push_cast; linarith only) (by norm_num)
  have s2 : Ab 6 (L + cN 1) (a - (a + b) * x + 1) (|a - (a + b) * x| + 1) :=
    ⟨s1.1, (abs_add_le _ _).trans (by rw [abs_one]), s1.2.2.trans (by push_cast; linarith only [l0])⟩
  have bL : Bd 0 15 (|a - (a + b) * x| + 1) := ⟨by rw [pow_zero, div_one]; linarith only [l0], by linarith only [l1]⟩
  have bQ := bF.mul bL
  have k2 := k1.mul s2 (bQ.mid (by norm_num) (by norm_num)) (by norm_num)
  have eQ : a * (1 / (a + 1)) * (a - (a + b) * x + 1) = qn a b x 1 := by
    change _ = bt a b x 0; unfold bt; rw [mul_one_div]; simp
  have eQ' : a * (1 / (a + 1)) * (|a - (a + b) * x| + 1) = rg 1 a b x 1 (a / (a + 1) * (|a - (a + b) * x| + 1)) 1 := by
    rw [rg, mul_one_div]
  rw [eQ, eQ'] at k2
  rw [eQ'] at bQ
  -- the first step
  have hI : Nr 2 (cN 1 / (A + cN 1)) (1 / (a + 2 * ((1 : ℕ) : ℝ) - 1)) ∧ Bd 130 0 (1 / (a + 2 * ((1 : ℕ) : ℝ) - 1)) := by
    rw [show a + 2 * ((1 : ℕ) : ℝ) - 1 = a + 1 by push_cast; ring]; exact ⟨i1, i2⟩
  have hJ : Nr 2 (icF A 1) (1 / (a + 2 * ((1 : ℕ) : ℝ) + 1)) ∧ Bd 130 0 (1 / (a + 2 * ((1 : ℕ) : ℝ) + 1)) := by
    have := ic_near h (m := 2 * 1 + 1) (by norm_num) (by norm_num)
    rwa [show a + ((2 * 1 + 1 : ℕ) : ℝ) = a + 2 * ((1 : ℕ) : ℝ) + 1 by push_cast; ring] at this
  obtain ⟨t1, t2⟩ := be_near (f := f) h (n := 1) le_rfl (by norm_num) hI hJ (by have := g3 0 (by norm_num); simpa using this)
  obtain ⟨c1, c2⟩ := al_near h (n := 1) le_rfl (by norm_num) hI
  obtain ⟨u1, u2, -⟩ := be_up h (n := 1) le_rfl (by norm_num)
  set z := a / (a + 1) * (|a - (a + b) * x| + 1) with hz
  have eq2 : ∀ y0 y1, rg 1 a b x y0 y1 2 = bt a b x ((1 : ℕ) : ℝ) * rg 1 a b x y0 y1 1 + ag 1 a b x ((1 : ℕ) : ℝ) * y0 := fun y0 y1 => by
    simp [rg]
  have eqc : ∀ y0 y1, rc a b x y0 y1 2 = bt a b x ((1 : ℕ) : ℝ) * rc a b x y0 y1 1 + al a b x ((1 : ℕ) : ℝ) * y0 := fun y0 y1 => by
    simp [rc]
  have bT : Bd 1 18 (bt a b x ((1 : ℕ) : ℝ)) := ⟨by rw [pow_one]; exact t2, u1⟩
  have bTQ := bT.mul bQ
  have bS : Bd 870 33 (ag 1 a b x ((1 : ℕ) : ℝ)) := ⟨c2, u2⟩
  have bN : Bd 160 34 (rg 1 a b x 1 z 2) := by
    rw [eq2, mul_one]
    exact ⟨by have := (bTQ.mono (k := 160) (l := 33) (by norm_num) (by norm_num)).1; exact this.trans (le_add_of_nonneg_right bS.pos.le),
      by have h1 := (bTQ.mono (k := 160) (l := 33) (by norm_num) (by norm_num)).2; have h2 := bS.2; norm_num at h1 h2 ⊢; linarith only [h1, h2]⟩
  have w1 := ab_ma f (N := 50) t1 k2 c1 (bTQ.mid (by norm_num) (by norm_num))
    (by have := bN.mid (by norm_num) (by norm_num); rwa [eq2, mul_one] at this) (by norm_num) (by norm_num) (by norm_num)
  have w2 : Ab 51 (ma f (beF f A Y L (nbF B X 1) (cN 1 / (A + cN 1)) (icF A 1) 1) (A * (cN 1 / (A + cN 1)) * (L + cN 1))
      (alF A R X (nbF B X 1) (cN 1 / (A + cN 1)) 1)) (qn a b x 2) (rg 1 a b x 1 z 2) := by
    rw [eq2, mul_one]
    have : qn a b x 2 = bt a b x ((1 : ℕ) : ℝ) * qn a b x 1 + al a b x ((1 : ℕ) : ℝ) := by
      have := eqc 1 (bt a b x 0); rw [mul_one] at this; exact this
    rw [this]; exact w1
  have v1 : Ab 51 (cN 1) (pn a b x 1) (rg 1 a b x 0 1 1) := by
    have := cN_nr (n := 1) (by norm_num) 51
    rw [Nat.cast_one] at this; exact this
  have ep : pn a b x 2 = bt a b x ((1 : ℕ) : ℝ) ∧ rg 1 a b x 0 1 2 = bt a b x ((1 : ℕ) : ℝ) := by
    constructor
    · have := eqc 0 1; rw [mul_zero, add_zero] at this; exact this.trans (mul_one _)
    · rw [eq2, mul_zero, add_zero]; exact mul_one _
  obtain ⟨U, V, w, wU, wV, bU, bV⟩ := loG_near (f := f) h g3 (z := z) 12 1 51 160 34 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (I := icF A 1) (by rwa [show a + 2 * ((1 + 1 : ℕ) : ℝ) - 1 = a + 2 * ((1 : ℕ) : ℝ) + 1 by push_cast; ring]) v1
    (by change Ab 51 _ (pn a b x 2) (rg 1 a b x 0 1 2); rw [ep.1, ep.2]; exact t1.mono (by norm_num) le_rfl)
    (k2.mono (by norm_num) le_rfl) w2
    (by change Bd 160 34 1; exact ⟨by norm_num, by norm_num⟩) (by change Bd 160 34 (rg 1 a b x 0 1 2); rw [ep.2]; exact bT.mono (by norm_num) (by norm_num))
    (bQ.mono (by norm_num) (by norm_num)) bN
  have e : loF f A B R X Y L = U / V := w
  -- from the majorants to the values
  have rel : ∀ {W : Binary64} {y yh : ℝ}, Ab (51 + 41 * 12) W y yh → yh ≤ 2048 * y → Bd (160 + 12) (34 + 35 * 12) yh →
      Nr 1112064 W y ∧ Bd 183 454 y := fun hW hy hb => by
    have y0 := hb.pos
    have p := y0.trans_le hy
    refine ⟨⟨hW.1, (abs_of_pos (by linarith only [p])).le, hW.2.2.trans ?_⟩, ?_, (le_abs_self _).trans (hW.2.1.trans hb.2)⟩
    · push_cast; linarith only [hy]
    · have := hb.1
      rw [show (2 : ℝ) ^ 183 = 2048 * 2 ^ (160 + 12) by norm_num, ← one_div_mul_one_div]
      linarith only [this, hy]
  obtain ⟨x1, x2⟩ := rel wU g2 bU
  obtain ⟨y1, y2⟩ := rel wV g1 bV
  have m : Bd 637 637 (pn a b x 14 / qn a b x 14) := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ y2.pos]
      refine le_trans ?_ x2.1
      rw [show (2 : ℝ) ^ 637 = 2 ^ 183 * 2 ^ 454 by rw [← pow_add], ← one_div_mul_one_div]
      have := mul_le_mul_of_nonneg_left y2.2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 183 * (1 / 2 ^ 454))
      refine this.trans (le_of_eq ?_)
      field_simp
    · rw [div_le_iff₀ y2.pos]
      refine x2.2.trans ?_
      rw [show (2 : ℝ) ^ 637 = 2 ^ 454 * 2 ^ 183 by rw [← pow_add]]
      have := mul_le_mul_of_nonneg_left y2.1 (by positivity : (0 : ℝ) ≤ 2 ^ 454 * 2 ^ 183)
      refine le_trans (le_of_eq ?_) this
      field_simp
  have M := m.mid (by norm_num) (by norm_num)
  rw [e]
  exact ⟨(Ab.div x1 y1 y2.pos M (by norm_num)).mono (by norm_num) le_rfl, M⟩
end

end Mathri.Special.BetaincReg.F32
