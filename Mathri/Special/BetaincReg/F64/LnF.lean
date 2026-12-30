/-
The evaluation of the table of the small form as a pair (`lnF`): Horner's scheme in doubles but for the last steps, with a bound of the rounding
errors that the kernel computes (`lnA`), and the error of the whole, `lnF_spec`.
-/
module

public import Mathri.Special.BetaincReg.F64.HornerE
public import Mathri.Special.BetaincReg.F64.Tab.LN
public import Mathri.Special.BetaincReg.F64.DWAny
public import Mathri.Special.BetaincReg.F64.Ln
public import Mathri.Special.BetaincReg.F64.SmallReal
import Mathri.Special.BetaincReg.F64.LnOK
import Mathri.F64.FastSum
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Tab.LN FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

def lnD (w : BitVec 64) : Binary64 := d64 w.toNat

/-- The rows, by powers of `s1`, of powers of `s0`: the first without its first term. -/
def lnR0 : List (BitVec 64) := (lnT.take 22).tail
def lnR1 : List (List (BitVec 64)) :=
  [(lnT.drop 22).take 9, (lnT.drop 31).take 9, (lnT.drop 40).take 9, (lnT.drop 49).take 9, (lnT.drop 58).take 6, (lnT.drop 64).take 4,
    (lnT.drop 68).take 2]

def lnS0 (B : Binary64) : Binary64 := d64 0x4000000000000000 * B - d64 0x3ff0000000000000
def lnS1 (n : Binary64) : Binary64 := n * lnD (lnA.getD 1 0) - d64 0x3ff0000000000000

def lnV0 (b : Bool) (s0 : Binary64) : Binary64 := hF b s0 lnD lnR0
def lnV1 (b : Bool) (s0 s1 : Binary64) : Binary64 := hF b s1 (hF b s0 lnD) lnR1

/-- The program; `n` is `1/l²`. -/
def lnF (b : Bool) (B n : Binary64) : Pair :=
  pAd2 (pAd2 (lnD (lnT.getD 0 0), lnD (lnA.getD 0 0)) (pMulD b (lnV0 b (lnS0 B), d64 0) (lnS0 B)))
    (pMulD b (lnV1 b (lnS0 B) (lnS1 n), d64 0) (lnS1 n))

/-- `|s0|, |s1| ≤ 1`, within `9/8·2^-53` and `2^-46`. -/
def lnA0 : SL.AV := avB (2 ^ 256) (9 * 2 ^ 200)
def lnA1 : SL.AV := avB (2 ^ 256) (2 ^ 210)

/-- The bounds of `lnV0` and `lnV1`. -/
def lnAV (b : Bool) : Option (SL.AV × SL.AV) :=
  (hA b lnA0 cA lnR0).bind fun u => (hA b lnA1 (hA b lnA0 cA) lnR1).bind fun v => some (u, v)

/-- `2^183/2^256` is `2^-20` of `2^-53`. -/
private def lnAOK (b : Bool) : Bool := match lnAV b with
  | some (u, v) => u.p == 0 && v.p == 0 && decide (u.e ≤ 566000 * 2 ^ 183) && decide (u.m ≤ 508000 * 2 ^ 236) && decide (v.e ≤ 2700 * 2 ^ 183) &&
      decide (v.m ≤ 900 * 2 ^ 236)
  | none => false

private theorem lnA_ok : ∀ b, lnAOK b = true := by decide +kernel

private theorem hor {b : Bool} {s0 s1 : Binary64} {S0 S1 : ℝ} (h0 : lnA0.Good 1 s0 S0) (h1 : lnA1.Good 1 s1 S1) :
    (Fin64 (lnV0 b s0) ∧ |val (lnV0 b s0) - hR S0 (fun w => val (lnD w)) lnR0| ≤ 566000 / 2 ^ 73 ∧
      |hR S0 (fun w => val (lnD w)) lnR0| ≤ 508000 / 2 ^ 20) ∧
    (Fin64 (lnV1 b s0 s1) ∧ |val (lnV1 b s0 s1) - hR S1 (hR S0 fun w => val (lnD w)) lnR1| ≤ 2700 / 2 ^ 73 ∧
      |hR S1 (hR S0 fun w => val (lnD w)) lnR1| ≤ 900 / 2 ^ 20) := by
  have k := lnA_ok b
  unfold lnAOK at k
  split at k
  swap; · exact absurd k Bool.false_ne_true
  rename_i u v h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨⟨p1, p2⟩, a1⟩, a2⟩, a3⟩, a4⟩ := k
  obtain ⟨u', h2, h3⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h5)
  have g1 := hA_good (b := b) h0 cA_good lnR0 h2
  have g2 := hA_good (b := b) h1 (fun a v h => hA_good (b := b) h0 cA_good a h) lnR1 h4
  have c : ∀ {X : ℝ} {m n k j : ℕ}, X * SL.S ≤ m → m ≤ n * 2 ^ k → k + j = 256 → X ≤ n / 2 ^ j := fun {X m n k j} e1 e2 e3 => by
    rw [SL.S_eq, ← e3, pow_add] at e1
    have e2' : (m : ℝ) ≤ n * 2 ^ k := by exact_mod_cast e2
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ k)
    linarith only [e1, e2']
  have e1 := g1.2.e
  have m1 := g1.2.m
  have e2 := g2.2.e
  have m2 := g2.2.m
  rw [p1, pow_zero, mul_one] at e1 m1
  rw [p2, pow_zero, mul_one] at e2 m2
  exact ⟨⟨g1.1, c e1 a1 rfl, c m1 a2 rfl⟩, ⟨g2.1, c e2 a3 rfl, c m2 a4 rfl⟩⟩

/-! The polynomial. -/

private def wOK : Bool :=
  (lnZ.map (List.map (· * 2 ^ 18)) == ((iv (lnT.getD 0 0) + iv (lnA.getD 0 0)) :: lnR0.map iv) :: lnR1.map (List.map iv)) &&
    lnR0.all ivOK && lnR1.all (List.all · ivOK) && ivOK (lnT.getD 0 0) && ivOK (lnA.getD 0 0)

private theorem w_ok : wOK = true := by decide +kernel

private theorem lnQ_eq (B n : ℝ) : lnQ B n = val (lnD (lnT.getD 0 0)) + val (lnD (lnA.getD 0 0)) +
    (2 * B - 1) * hR (2 * B - 1) (fun w => val (lnD w)) lnR0 +
      (lnC / 2 ^ 46 * n - 1) * hR (lnC / 2 ^ 46 * n - 1) (hR (2 * B - 1) fun w => val (lnD w)) lnR1 := by
  have k := w_ok
  simp only [wOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at k
  obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩ := k
  unfold lnQ t1
  rw [hR_tab]
  simp only [hR_tab]
  generalize lnC / 2 ^ 46 * n - 1 = s1
  generalize 2 * B - 1 = s0
  have r : ∀ l : List ℤ, hR s0 Alg.re.c (l.map (· * 2 ^ 18)) = 2 ^ 18 * hR s0 Alg.re.c l := fun l => by
    rw [hR_map]; exact hR_smul s0 _ fun a _ => by show ((a * 2 ^ 18 : ℤ) : ℝ) = 2 ^ 18 * (a : ℝ); push_cast; ring
  have r' : ∀ l : List (BitVec 64), (∀ w ∈ l, ivOK w = true) → hR s0 Alg.re.c (l.map iv) = 2 ^ 130 * hR s0 (fun w => val (lnD w)) l := fun l hl => by
    rw [hR_map]; exact hR_smul s0 _ fun a ha => ivOK_spec (hl a ha)
  have e1 : hR s1 (hR s0 Alg.re.c) (lnZ.map (List.map (· * 2 ^ 18))) = 2 ^ 18 * hR s1 (hR s0 Alg.re.c) lnZ := by
    rw [hR_map]; exact hR_smul s1 _ fun a _ => r a
  have e2 : hR s1 (hR s0 Alg.re.c) (lnR1.map (List.map iv)) = 2 ^ 130 * hR s1 (hR s0 fun w => val (lnD w)) lnR1 := by
    rw [hR_map]; exact hR_smul s1 _ fun a ha => r' a (k2 a ha)
  have e3 := r' lnR0 k1
  have e4 : ∀ (x : ℝ) {γ : Type} (f : γ → ℝ) (a : γ) (l : List γ), hR x f (a :: l) = f a + x * hR x f l := fun _ _ _ _ _ => rfl
  rw [k0, e4, e4, e2, e3] at e1
  have i1 := ivOK_spec k3
  have i2 := ivOK_spec k4
  have e5 : Alg.re.c (iv (lnT.getD 0 0) + iv (lnA.getD 0 0)) = 2 ^ 130 * val (lnD (lnT.getD 0 0)) + 2 ^ 130 * val (lnD (lnA.getD 0 0)) := by
    show ((_ : ℤ) : ℝ) = _
    rw [Int.cast_add]; exact congrArg₂ (· + ·) i1 i2
  rw [e5] at e1
  rw [div_eq_iff (by norm_num)]
  linarith only [e1]

/-! The arguments and the pairs. -/

theorem lnD_dec {w : BitVec 64} {m : ℤ} (h : ivOK w = true) (e : iv w = m) : Fin64 (lnD w) ∧ val (lnD w) = m / 2 ^ 130 := by
  have v := ivOK_spec h
  exact ⟨(of_decodes h).1, by rw [eq_div_iff (by norm_num), ← e, v, mul_comm]; rfl⟩

private theorem c0_ok : Da 0 (lnD (lnT.getD 0 0), lnD (lnA.getD 0 0)) (val (lnD (lnT.getD 0 0)) + val (lnD (lnA.getD 0 0))) ∧
    |val (lnD (lnT.getD 0 0)) + val (lnD (lnA.getD 0 0))| ≤ 1 := by
  obtain ⟨f1, e1⟩ := lnD_dec (w := lnT.getD 0 0) (m := 474904284285283348584141229937483841536) (by decide +kernel) (by decide +kernel)
  obtain ⟨f2, e2⟩ := lnD_dec (w := lnA.getD 0 0) (m := -2732464498220274810880) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨f1, f2, ?_, by simp⟩, ?_⟩
  · show |val (lnD (lnA.getD 0 0))| ≤ |val (lnD (lnT.getD 0 0))| / 2 ^ 50
    rw [e1, e2]; norm_num [abs_of_pos, abs_of_neg]
  · rw [e1, e2]; norm_num [abs_of_pos]

theorem d64_one : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩
theorem d64_two : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩
theorem d64_zero : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩
private theorem lnC_ok : Fin64 (lnD (lnA.getD 1 0)) ∧ val (lnD (lnA.getD 1 0)) = lnC / 2 ^ 46 := by
  obtain ⟨f1, v1⟩ := lnD_dec (w := lnA.getD 1 0) (m := lnC * 2 ^ 84) (by decide +kernel) (by decide +kernel)
  exact ⟨f1, by rw [v1, Int.cast_mul, Int.cast_natCast, div_eq_div_iff (by norm_num) (by norm_num)]; norm_num; ring⟩

private theorem s0_ok {B : Binary64} (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) : lnA0.Good 1 (lnS0 B) (2 * val B - 1) := by
  obtain ⟨f1, v1⟩ := d64_one
  obtain ⟨f2, v2⟩ := d64_two
  have big : (1 : ℝ) * 8 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f3, v3, -⟩ := op_mul f2 fB (by rw [v2, abs_of_pos (by linarith only [B0])]; linarith only [B1, big])
  rw [v2, roundAt_of_onGrid (onGrid_two_mul (onGrid_val fB))] at v3
  have a : |2 * val B - 1| ≤ 1 := abs_le.2 ⟨by linarith only [B0], by linarith only [B1]⟩
  obtain ⟨f4, -, e4⟩ := op_sub f3 f1 (by rw [v3, v1]; linarith only [a, big])
  rw [v3, v1] at e4
  refine avB_good f4 (a.trans (by norm_num)) (e4.trans ?_)
  have := mul_le_mul_of_nonneg_left a (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  refine (add_le_add_left this _).trans ?_
  norm_num

private theorem s1_ok {n : Binary64} {N : ℝ} (fn : Fin64 n) (n0 : 0 ≤ val n) (N0 : 0 ≤ N) (N1 : N ≤ 4 / 225) (hn : |val n - N| ≤ 1 / 2 ^ 56) :
    lnA1.Good 1 (lnS1 n) (lnC / 2 ^ 46 * N - 1) := by
  obtain ⟨f1, v1⟩ := d64_one
  obtain ⟨f2, v2⟩ := lnC_ok
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = lnC / 2 ^ 46 := ⟨_, rfl⟩
  have c0 : 112 ≤ c := by rw [hc]; norm_num [lnC]
  have c1 : c ≤ 11236 / 100 := by rw [hc]; norm_num [lnC]
  rw [← hc] at v2 ⊢
  have hn' := abs_le.1 hn
  have n1 : val n ≤ 4 / 225 * (1 + 1 / 2 ^ 48) := by linarith only [hn'.2, N1]
  have big : (1 : ℝ) * 8 ≤ 2 ^ 1000 := by norm_num
  have p0 : 0 ≤ val n * c := mul_nonneg n0 (by linarith only [c0])
  have p1 : val n * c ≤ 2 := (mul_le_mul n1 c1 (by linarith only [c0]) (by norm_num)).trans (by norm_num)
  have P0 : 0 ≤ c * N := mul_nonneg (by linarith only [c0]) N0
  have P1 : c * N ≤ 2 := (mul_le_mul c1 N1 N0 (by norm_num)).trans (by norm_num)
  obtain ⟨f3, -, e3⟩ := op_mul fn f2 (by rw [v2, abs_of_nonneg p0]; linarith only [p1, big])
  rw [v2, abs_of_nonneg p0] at e3
  have d : |val n * c - c * N| ≤ 2 / 2 ^ 48 := by
    rw [show val n * c - c * N = c * (val n - N) by ring, abs_mul, abs_of_pos (by linarith only [c0])]
    have := mul_le_mul_of_nonneg_left hn (by linarith only [c0] : 0 ≤ c)
    linarith only [this, c1]
  have t3 : (1 : ℝ) / 2 ^ 53 * (val n * c) + 1 / 2 ^ 1000 ≤ 3 / 2 ^ 53 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 := by norm_num
    linarith only [p1, this]
  have e3' := abs_le.1 (e3.trans t3)
  have d' := abs_le.1 d
  have m : |val (n * lnD (lnA.getD 1 0)) - 1| ≤ 2 := abs_le.2 ⟨by linarith only [e3'.1, p0], by linarith only [e3'.2, p1]⟩
  obtain ⟨f4, -, e4⟩ := op_sub f3 f1 (by rw [v1]; linarith only [m, big])
  rw [v1] at e4
  have t4 : (1 : ℝ) / 2 ^ 53 * |val (n * lnD (lnA.getD 1 0)) - 1| + 1 / 2 ^ 1000 ≤ 3 / 2 ^ 53 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 := by norm_num
    linarith only [m, this]
  change |val (lnS1 n) - _| ≤ _ at e4
  have f4' : Fin64 (lnS1 n) := f4
  have e4' : -(3 / 2 ^ 53) ≤ val (lnS1 n) - _ ∧ val (lnS1 n) - _ ≤ 3 / 2 ^ 53 := abs_le.1 (e4.trans t4)
  obtain ⟨z, hz⟩ : ∃ z, z = val (lnS1 n) := ⟨_, rfl⟩
  rw [← hz] at e4'
  generalize val (n * lnD (lnA.getD 1 0)) = w at *
  have r : |z - (c * N - 1)| ≤ ((2 ^ 210 : ℕ) : ℝ) / 2 ^ 256 := by
    norm_num at e3' e4' d' ⊢
    exact abs_le.2 ⟨by linarith only [e3'.1, e3'.2, e4'.1, e4'.2, d'.1, d'.2], by linarith only [e3'.1, e3'.2, e4'.1, e4'.2, d'.1, d'.2]⟩
  exact avB_good f4' ((abs_le.2 ⟨by linarith only [P0], by linarith only [P1]⟩ : |c * N - 1| ≤ 1).trans (by norm_num)) (by rwa [← hz])

/-- A product of the last steps. -/
theorem mulD_last {b : Bool} {v s : Binary64} {V S ev es M : ℝ} (fv : Fin64 v) (fs : Fin64 s) (hv : |val v - V| ≤ ev) (hV : |V| ≤ M)
    (hs : |val s - S| ≤ es) (hS : |S| ≤ 1) (M1 : M ≤ 1 / 2) (e1 : ev ≤ 1 / 2 ^ 44) (e2 : es ≤ 1 / 2 ^ 44) :
    Da (ev + M * es + 1 / 2 ^ 80) (pMulD b (v, d64 0) s) (S * V) ∧ |S * V| ≤ 1 := by
  obtain ⟨f0, v0⟩ := d64_zero
  have es0 := (abs_nonneg _).trans hs
  have ev0 := (abs_nonneg _).trans hv
  have hv' : |val v| ≤ 1 := by
    have := abs_add_le (val v - V) V
    rw [sub_add_cancel] at this; linarith only [this, hv, hV, M1, e1, (by norm_num : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2)]
  have hs1 : |val s| ≤ 1 + es := by
    have := abs_add_le (val s - S) S
    rw [sub_add_cancel] at this; linarith only [this, hs, hS]
  have hs' : |val s| ≤ 2 := by linarith only [hs1, e2, (by norm_num : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2)]
  have k := pMulD_any b (Dw.single fv f0 v0).1 fs (M := 2) (by norm_num) (by norm_num) (hv'.trans (by norm_num)) hs'
  have p : |val v * val s| ≤ 1 * 2 := by rw [abs_mul]; exact mul_le_mul hv' hs' (abs_nonneg _) (by norm_num)
  have a1 : |(val v - V) * val s| ≤ ev * (1 + es) := by rw [abs_mul]; exact mul_le_mul hv hs1 (abs_nonneg _) ev0
  have a2 : |V * (val s - S)| ≤ M * es := by rw [abs_mul]; exact mul_le_mul hV hs (abs_nonneg _) ((abs_nonneg _).trans hV)
  have q : ev * es ≤ 1 / 2 ^ 44 * (1 / 2 ^ 44) := mul_le_mul e1 e2 es0 (by norm_num)
  refine ⟨(k.to (Y := S * V) (F := ev * (1 + es) + M * es) ?_).mono ?_, ?_⟩
  · rw [show val v * val s - S * V = (val v - V) * val s + V * (val s - S) by ring]
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  · norm_num at p q ⊢; linarith only [p, q]
  · rw [abs_mul]; exact (mul_le_mul hS (hV.trans M1) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- **The program's `L`**: `n` is within `2^-48` of `1/l²` relatively. -/
theorem lnF_spec (b : Bool) {A : ℝ} {B n : Binary64} (hA : 8 ≤ A) (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) (fn : Fin64 n)
    (n0 : 0 ≤ val n)
    (hn : |val n - 1 / (A + (val B - 1) / 2) ^ 2| ≤ 1 / 2 ^ 56) :
    Da (17 / 10 / 2 ^ 53) (lnF b B n) (smL A (val B)) ∧ |smL A (val B)| ≤ 4 := by
  have near := ln_near hA B0 B1
  obtain ⟨N, hN⟩ : ∃ N, N = 1 / (A + (val B - 1) / 2) ^ 2 := ⟨_, rfl⟩
  have l1 : 15 / 2 ≤ A + (val B - 1) / 2 := by linarith only [hA, B0]
  have N1 : N ≤ 4 / 225 := by
    rw [hN, show (4 : ℝ) / 225 = 1 / (15 / 2) ^ 2 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) l1 2)
  have N0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN] at hn near
  have g0 := s0_ok fB B0 B1
  have g1 := s1_ok fn n0 N0 N1 hn
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ := hor (b := b) g0 g1
  have bd : ∀ {a : SL.AV} {x : Binary64} {X : ℝ} {k : ℕ}, a.Good 1 x X → a.p = 0 → a.m = 2 ^ 256 → a.e = k →
      |X| ≤ 1 ∧ |val x - X| ≤ k / 2 ^ 256 := fun {a x X k} g p m e => by
    have g1 := g.2.m
    have g2 := g.2.e
    rw [p, m, pow_zero, mul_one, SL.S_eq] at g1
    rw [p, e, pow_zero, mul_one, SL.S_eq] at g2
    push_cast at g1
    refine ⟨?_, by rw [le_div_iff₀ (by positivity)]; exact g2⟩
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    linarith only [g1]
  obtain ⟨S0, d0⟩ := bd g0 rfl rfl (k := 9 * 2 ^ 200) rfl
  obtain ⟨S1, d1⟩ := bd g1 rfl rfl (k := 2 ^ 210) rfl
  obtain ⟨p1, q1⟩ := mulD_last (b := b) h1 g0.1 h2 h3 d0 S0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p2, q2⟩ := mulD_last (b := b) h4 g1.1 h5 h6 d1 S1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c0, q0⟩ := c0_ok
  have big : (8 : ℝ) ≤ 2 ^ 899 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 3 ≤ 899))
  have q3 := (abs_add_le _ _).trans (add_le_add q0 q1)
  have q4 := (abs_add_le _ _).trans (add_le_add q3 q2)
  rw [← lnQ_eq] at q4
  have r1 := (Da.add c0 p1 (by linarith only [q0, big]) (by norm_num at q1 ⊢; linarith only [q1, big])).1
  have r2 := (Da.add r1 p2 (by norm_num at q3 q0 q1 ⊢; linarith only [q3, q0, q1, big]) (by norm_num at q2 ⊢; linarith only [q2, big])).1
  rw [← lnQ_eq] at r2
  constructor
  · refine (r2.to near).mono ?_
    norm_num at q0 q1 q2 q3 ⊢
    linarith only [q0, q1, q2, q3]
  · have := abs_add_le (smL A (val B) - lnQ (val B) N) (lnQ (val B) N)
    rw [sub_add_cancel, abs_sub_comm] at this
    linarith only [this, near, q4, (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1)]

end Mathri.Special.BetaincReg.F64
