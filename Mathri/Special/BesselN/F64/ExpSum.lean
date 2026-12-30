/-
The rounding errors of `sumE` (`Mathri.Special.BesselN.F64.ExpFn`), `a·2^(i/64)·e^d·(1 + E)` before its last addition: a quarter of a unit (`se_ok`).
-/
module

public import Mathri.Special.BesselN.F64.PairErr
public import Mathri.Special.BesselN.F64.HorErr
public import Mathri.Exp2.F64.Data
import Mathri.Exp2.F64.Table
import Mathri.F64.TwoSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

def exWs : List ℕ := [0x3fe0000000000000, 0x3fc5555555555555, 0x3fa5555555555555, 0x3f81111111111111, 0x3f56c16c16c16c17]

/-- `e^d - 1`. -/
def exV (b : Bool) (d : Binary64) : Binary64 := d + d * d * horD b (exWs.map word) d

/-- `2^(i/64)`. -/
def thV (i : ℕ) : Binary64 := word (Exp2.F64.Data.W.T0h.getD i 0).toNat
def tlV (i : ℕ) : Binary64 := word (Exp2.F64.Data.W.T0l.getD i 0).toNat

/-- The words of the last sum. -/
def seV (b : Bool) (d a E h l : Binary64) : Binary64 × Binary64 :=
  let x := exV b d
  let v := fastD h (l + h * (x + E + x * E))
  let r := prdD b a v.1
  (r.1, r.2 + a * v.2)

private theorem hor_ok (b : Bool) {d : Binary64} (fd : Fin64 d) (hd : |val d| ≤ 58 / 10000) :
    Fin64 (horD b (exWs.map word) d) ∧ |val (horD b (exWs.map word) d) - (1 / 2 + val d / 6 + val d ^ 2 / 24 + val d ^ 3 / 120 + val d ^ 4 / 720)| ≤ 3 / 2 ^ 53 := by
  have hd' := abs_le.1 hd
  have G := goodL_words (K := 120) (ws := exWs) (by decide +kernel)
  have X : (⟨-7709 * 2 ^ 100, 7709 * 2 ^ 100, 0⟩ : IV).Good 120 d (val d) := by
    refine ⟨fd, ?_, ?_, by simp⟩ <;> push_cast <;> linarith only [hd'.1, hd'.2]
  obtain ⟨r, h, e⟩ : ∃ r, horI b 120 (exWs.map (wI 120)) ⟨-7709 * 2 ^ 100, 7709 * 2 ^ 100, 0⟩ = some r ∧ r.e ≤ 2 * 2 ^ 67 := by
    have : ((horI b 120 (exWs.map (wI 120)) ⟨-7709 * 2 ^ 100, 7709 * 2 ^ 100, 0⟩).any fun r => decide (r.e ≤ 2 * 2 ^ 67)) = true := by cases b <;> decide +kernel
    obtain ⟨r, h1, h2⟩ := (Option.any_eq_true _ _).1 this
    exact ⟨r, h1, of_decide_eq_true h2⟩
  have g := horI_good (by norm_num) h G X
  refine ⟨g.fin, ?_⟩
  have e' : (r.e : ℝ) ≤ 2 * 2 ^ 67 := by exact_mod_cast e
  have ge := g.e.trans e'
  have q : |val (horD b (exWs.map word) d) - pvR (exWs.map fun w => val (word w)) (val d)| ≤ 2 / 2 ^ 53 := by
    refine le_of_mul_le_mul_right (ge.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 120)
    norm_num
  have k1 := (of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)).2
  have k2 := (of_decodes (w := 0x3fc5555555555555) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)).2
  have k3 := (of_decodes (w := 0x3fa5555555555555) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)).2
  have k4 := (of_decodes (w := 0x3f81111111111111) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)).2
  have k5 := (of_decodes (w := 0x3f56c16c16c16c17) (q := 6405119470038039 / 2 ^ 62) (by decide +kernel)).2
  push_cast at k1 k2 k3 k4 k5
  have P : pvR (exWs.map fun w => val (word w)) (val d) = 1 / 2 + val d * (6004799503160661 / 2 ^ 55 + val d * (6004799503160661 / 2 ^ 57 + val d * (4803839602528529 / 2 ^ 59 + val d * (6405119470038039 / 2 ^ 62)))) := by
    simp only [exWs, List.map_cons, List.map_nil, pvR]
    rw [show val (word 0x3fe0000000000000) = _ from k1, show val (word 0x3fc5555555555555) = _ from k2, show val (word 0x3fa5555555555555) = _ from k3,
      show val (word 0x3f81111111111111) = _ from k4, show val (word 0x3f56c16c16c16c17) = _ from k5]
    ring
  rw [P] at q
  generalize val d = D at *
  have D2 : |D ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hd.trans (by norm_num))
  have D3 : |D ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hd.trans (by norm_num))
  have D4 : |D ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hd.trans (by norm_num))
  have q' := abs_le.1 q
  have d2 := abs_le.1 D2; have d3 := abs_le.1 D3; have d4 := abs_le.1 D4
  rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2, hd'.1, hd'.2]

private theorem taylor {D : ℝ} (hd : |D| ≤ 58 / 10000) : |Real.exp D - 1 - (D + D ^ 2 * (1 / 2 + D / 6 + D ^ 2 / 24 + D ^ 3 / 120 + D ^ 4 / 720))| ≤ 1 / 1000 / 2 ^ 53 := by
  have h := Real.exp_bound (hd.trans (by norm_num)) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have p := pow_le_pow_left₀ (abs_nonneg D) hd 7
  rw [show Real.exp D - 1 - (D + D ^ 2 * (1 / 2 + D / 6 + D ^ 2 / 24 + D ^ 3 / 120 + D ^ 4 / 720)) = Real.exp D - (1 + D + D ^ 2 / 2 + D ^ 3 / 6 + D ^ 4 / 24 + D ^ 5 / 120 + D ^ 6 / 720) by ring]
  norm_num at h p ⊢
  refine (le_of_eq ?_).trans (h.trans ?_)
  · congr 1
  · linarith only [p]

private theorem ex_ok (b : Bool) {d : Binary64} (fd : Fin64 d) (hd : |val d| ≤ 58 / 10000) :
    Fin64 (exV b d) ∧ |val (exV b d) - (Real.exp (val d) - 1)| ≤ 71 / 10000 / 2 ^ 53 ∧ |Real.exp (val d) - 1| ≤ 583 / 100000 := by
  obtain ⟨fh, eh⟩ := hor_ok b fd hd
  have t := taylor hd
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := by norm_num
  have hd' := abs_le.1 hd
  have pb : |1 / 2 + val d / 6 + val d ^ 2 / 24 + val d ^ 3 / 120 + val d ^ 4 / 720| ≤ 502 / 1000 := by
    have a2 : |val d ^ 2| ≤ 58 / 10000 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans (by norm_num)
    have a3 : |val d ^ 3| ≤ 58 / 10000 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hd 3).trans (by norm_num)
    have a4 : |val d ^ 4| ≤ 58 / 10000 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hd 4).trans (by norm_num)
    have a2 := abs_le.1 a2; have a3 := abs_le.1 a3; have a4 := abs_le.1 a4
    rw [abs_le]; constructor <;> linarith only [hd'.1, hd'.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  unfold exV
  set p := horD b (exWs.map word) d
  generalize 1 / 2 + val d / 6 + val d ^ 2 / 24 + val d ^ 3 / 120 + val d ^ 4 / 720 = q at *
  have m1 : |val d * val d| ≤ 34 / 1000000 := (mul_le' hd hd).trans (by norm_num)
  obtain ⟨f1, -, e1⟩ := op_mul fd fd (m1.trans (by linarith only [big]))
  have b1 : |val (d * d)| ≤ 35 / 1000000 := by have := tri2 e1 m1; rw [sub_add_cancel] at this; linarith only [this, m1, T]
  have bp : |val p| ≤ 503 / 1000 := by have := tri2 eh pb; rw [sub_add_cancel] at this; linarith only [this]
  have m2 : |val (d * d) * val p| ≤ 18 / 1000000 := (mul_le' b1 bp).trans (by norm_num)
  obtain ⟨f2, -, e2⟩ := op_mul f1 fh (m2.trans (by linarith only [big]))
  have m3 : |val d + val (d * d * p)| ≤ 582 / 100000 := by
    have := tri3 hd e2 m2
    rw [show val d + (val (d * d * p) - val (d * d) * val p) + val (d * d) * val p = val d + val (d * d * p) by ring] at this
    linarith only [this, m2, T]
  obtain ⟨f3, -, e3⟩ := op_add fd f2 (m3.trans (by linarith only [big]))
  have c1 : |val (d * d) * val p - val d ^ 2 * q| ≤ 2 / 10000 / 2 ^ 53 := by
    have a := mul_le' (e1.trans (by linarith only [m1, T] : _ ≤ (4 : ℝ) / 100000 / 2 ^ 53)) bp
    have c := mul_le' m1 eh
    have := tri2 a c
    rw [show (val (d * d) - val d * val d) * val p + val d * val d * (val p - q) = val (d * d) * val p - val d ^ 2 * q by ring] at this
    linarith only [this]
  have t' := t
  rw [abs_sub_comm] at t'
  have F := tri3 (tri2 e3 e2) c1 t'
  rw [show val (d + d * d * p) - (val d + val (d * d * p)) + (val (d * d * p) - val (d * d) * val p) + (val (d * d) * val p - val d ^ 2 * q) + (val d + val d ^ 2 * q - (Real.exp (val d) - 1)) =
    val (d + d * d * p) - (Real.exp (val d) - 1) by ring] at F
  refine ⟨f3, by linarith only [F, m2, m3, T], ?_⟩
  have := tri3 t hd (mul_le' (by rw [sq]; exact m1 : |val d ^ 2| ≤ 34 / 1000000) pb)
  rw [show Real.exp (val d) - 1 - (val d + val d ^ 2 * q) + val d + val d ^ 2 * q = Real.exp (val d) - 1 by ring] at this
  linarith only [this]

theorem th_ok {i : ℕ} (h : i < 64) : Fin64 (thV i) ∧ Fin64 (tlV i) ∧ 1 ≤ val (thV i) ∧ val (thV i) ≤ 2 ∧ |val (tlV i)| ≤ val (thV i) / 2 ^ 53 ∧
    |val (thV i) + val (tlV i) - 2 ^ ((i : ℝ) / 64)| ≤ 3 / 2 ^ 100 := by
  obtain ⟨-, -, k⟩ := Exp2.e64Tab_spec (H := Exp2.F64.Data.W.T0h) (L := Exp2.F64.Data.W.T0l) (N := 64) (hb := 2) (by norm_num) (by decide +kernel)
  obtain ⟨a, b, c, d, e, f⟩ := k i h
  push_cast at d f
  refine ⟨a, b, c, d, e, f.trans ?_⟩
  have := (abs_le.1 e).2
  linarith only [this, d]

/-- **The sum**, `A = val a`. -/
theorem se_ok (b : Bool) {d a E h l : Binary64} {T : ℝ} (fd : Fin64 d) (hd : |val d| ≤ 58 / 10000) (fa : Fin64 a) (a1 : |val a| ≤ 2) (a0 : 1 / 2 ^ 20 ≤ |val a|)
    (fE : Fin64 E) (hE : |val E| ≤ 32 / 1000) (fh : Fin64 h) (fl : Fin64 l) (h1 : 1 ≤ val h) (h2 : val h ≤ 2) (hl : |val l| ≤ val h / 2 ^ 53) (hT : |val h + val l - T| ≤ 3 / 2 ^ 100) :
    Fin64 (seV b d a E h l).1 ∧ Fin64 (seV b d a E h l).2 ∧ |val (seV b d a E h l).1 + val (seV b d a E h l).2| ≤ 5 ∧
      |val (seV b d a E h l).1 + val (seV b d a E h l).2 - val a * T * (Real.exp (val d) * (1 + val E))| ≤ 1 / 4 / 2 ^ 53 * (|val a| * T) := by
  obtain ⟨fx, ex, bx⟩ := ex_ok b fd hd
  have T0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3, T4⟩ := T0
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 900 ∧ (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := by constructor <;> norm_num
  have ofz : ∀ {z e : ℝ}, |z| ≤ e → e ≤ 2 ^ 40 → |z| ≤ 2 ^ 1000 := fun h h' => h.trans (h'.trans (big.1.trans big.2))
  have th : |val h| = val h := abs_of_pos (by linarith only [h1])
  have hT' := abs_le.1 hT
  have hl' := abs_le.1 hl
  have Tl : 99 / 100 ≤ T := by linarith only [hT'.2, hl'.1, h1, h2]
  have hTT : val h ≤ T * (1 + 1 / 2 ^ 50) := by linarith only [hT'.2, hl'.1, h1, h2, Tl]
  unfold seV
  have eX : ∀ e : ℝ, Real.exp (val d) * (1 + e) = 1 + (Real.exp (val d) - 1 + e + (Real.exp (val d) - 1) * e) := fun e => by ring
  rw [eX]
  dsimp only
  set x := exV b d
  generalize Real.exp (val d) - 1 = X at *
  have H0 : 0 < val h := by linarith only [h1]
  -- the relative increment
  have bx' : |val x| ≤ 584 / 100000 := by have := tri2 ex bx; rw [sub_add_cancel] at this; linarith only [this]
  have m1 := tri2 bx' hE
  obtain ⟨f1, -, e1⟩ := op_add fx fE (ofz m1 (by norm_num))
  have m2 := mul_le' bx' hE
  obtain ⟨f2, -, e2⟩ := op_mul fx fE (ofz m2 (by norm_num))
  have b1 : |val (x + E)| ≤ 3785 / 100000 := by have := tri2 e1 m1; rw [sub_add_cancel] at this; linarith only [this, m1, T1]
  have b2 : |val (x * E)| ≤ 19 / 100000 := by have := tri2 e2 m2; rw [sub_add_cancel] at this; linarith only [this, m2, T1]
  have m3 := tri2 b1 b2
  obtain ⟨f3, -, e3⟩ := op_add f1 f2 (ofz m3 (by norm_num))
  have b3 : |val (x + E + x * E)| ≤ 381 / 10000 := by have := tri2 e3 m3; rw [sub_add_cancel] at this; linarith only [this, m3, T1]
  have hC : |X + val E + X * val E| ≤ 381 / 10000 := by have := tri3 bx hE (mul_le' bx hE); linarith only [this]
  have ec : |val (x + E + x * E) - (X + val E + X * val E)| ≤ 84 / 1000 / 2 ^ 53 := by
    have a := tri3 e3 e1 e2
    have c := tri3 a ex (mul_le' ex hE)
    rw [show val (x + E + x * E) - (val (x + E) + val (x * E)) + (val (x + E) - (val x + val E)) + (val (x * E) - val x * val E) + (val x - X) + (val x - X) * val E =
      val (x + E + x * E) - (X + val E + X * val E) by ring] at c
    linarith only [c, m1, m2, m3, T1]
  generalize X + val E + X * val E = C at *
  generalize x + E + x * E = c at *
  have m4 := mul_le' th.le b3
  obtain ⟨f4, -, e4⟩ := op_mul fh f3 (ofz m4 (by linarith only [h2]))
  have b4 : |val (h * c)| ≤ 3811 / 100000 * val h := by have := tri2 e4 m4; rw [sub_add_cancel] at this; linarith only [this, m4, T1, h1]
  have m5 := tri2 hl b4
  obtain ⟨f5, -, e5⟩ := op_add fl f4 (ofz m5 (by linarith only [h2]))
  have b5 : |val (l + h * c)| ≤ 3812 / 100000 * val h := by have := tri2 e5 m5; rw [sub_add_cancel] at this; linarith only [this, m5, T1, h1]
  have F := fast_err2 fh f5 (by rw [th]; linarith only [h2, big.1]) b5 (by linarith only [h2, big.1]) (tri2 th.le b5)
  -- the pair for `T (1 + C)`
  have ev : |val h + val (l + h * c) - T * (1 + C)| ≤ 1990 / 10000 / 2 ^ 53 * val h + 4 / 2 ^ 100 := by
    have a := tri3 e5 e4 (mul_le' th.le ec)
    have q' := tri2 (tri2 a ((abs_neg _).le.trans (mul_le' hl hC))) (mul_le' hT (tri2 (abs_one (α := ℝ)).le hC))
    rw [show val (l + h * c) - (val l + val (h * c)) + (val (h * c) - val h * val c) + val h * (val c - C) + -(val l * C) + (val h + val l - T) * (1 + C) =
      val h + val (l + h * c) - T * (1 + C) by ring] at q'
    linarith only [q', m4, m5, T1, h1]
  have V := F.near ev
  have v1 := V.h
  have v2 := V.l
  have ve := V.e
  have w1f := V.fh
  have w2f := V.fl
  set v := fastD h (l + h * c)
  have P := prd_err b fa w1f a1 v1 (by norm_num) (by linarith only [h2, T1, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1)])
  have t0 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 150 := by norm_num
  have bv2 : |val v.2| ≤ 12 / 10 / 2 ^ 53 * val h := by linarith only [v2, T2, t0, h1]
  have m6 := mul_le' a1 bv2
  obtain ⟨f6, -, e6⟩ := op_mul fa w2f (ofz m6 (by linarith only [h2]))
  have b6 : |val (a * v.2)| ≤ 25 / 10 / 2 ^ 53 * val h := by have := tri2 e6 m6; rw [sub_add_cancel] at this; linarith only [this, m6, T1, t0, h1]
  have p2 := P.l
  have pe := P.e
  have p2f := P.fl
  set r := prdD b a v.1
  have m7 : |val r.2 + val (a * v.2)| ≤ 5 / 2 ^ 53 * val h := by linarith only [tri2 p2 b6, h1, T1, T3, t0]
  obtain ⟨f7, -, e7⟩ := op_add p2f f6 (ofz m7 (by linarith only [h2]))
  have A0 := abs_nonneg (val a)
  have fin : |val r.1 + val (r.2 + a * v.2) - val a * T * (1 + C)| ≤ |val a| * (2380 / 10000 / 2 ^ 53 * val h) + 1 / 2 ^ 95 := by
    have g := tri3 (tri2 e7 pe) e6 (mul_le' (le_refl |val a|) ve)
    rw [show val (r.2 + a * v.2) - (val r.2 + val (a * v.2)) + (val r.1 + val r.2 - val a * val v.1) + (val (a * v.2) - val a * val v.2) + val a * (val v.1 + val v.2 - T * (1 + C)) =
      val r.1 + val (r.2 + a * v.2) - val a * T * (1 + C) by ring] at g
    have k := mul_le_mul_of_nonneg_left (show 3812 / 100000 * val h / 2 ^ 53 * (1 + 1 / 2 ^ 50) + (val h + 3812 / 100000 * val h) / 2 ^ 104 + 1 / 2 ^ 990 +
      (1990 / 10000 / 2 ^ 53 * val h + 4 / 2 ^ 100) ≤ 2379 / 10000 / 2 ^ 53 * val h + 5 / 2 ^ 100 by linarith only [T2, t0, h1, h2]) A0
    refine g.trans ?_
    linarith only [k, m6, m7, T1, T4, t0, h2, a1, mul_nonneg A0 H0.le]
  have k1 := mul_le_mul_of_nonneg_left hTT A0
  have k2 := mul_le_mul_of_nonneg_left Tl A0
  have B : |val r.1 + val (r.2 + a * v.2) - val a * T * (1 + C)| ≤ 1 / 4 / 2 ^ 53 * (|val a| * T) := by
    linarith only [fin, k1, k2, a0]
  refine ⟨P.fh, f7, ?_, B⟩
  have q := tri2 B (mul_le' (mul_le' a1 (abs_of_pos (by linarith only [Tl] : 0 < T)).le) (tri2 (abs_one (α := ℝ)).le hC))
  rw [sub_add_cancel] at q
  have k3 := mul_le_mul_of_nonneg_right a1 (by linarith only [Tl] : 0 ≤ T)
  linarith only [q, k3, hT'.1, hl'.2, h2]

end Mathri.Special.BesselN.F64
