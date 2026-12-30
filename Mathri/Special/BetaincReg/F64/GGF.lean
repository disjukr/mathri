/-
The evaluation of the tables of `G` as a pair (`ggF`), as that of `L` in `Mathri.Special.BetaincReg.F64.LnF`: `ggF_spec`, with a bound for each cell
(`ggRho`, thousandths of `2^-53`) that contains the error of the table and that of `n`.
-/
module

public import Mathri.Special.BetaincReg.F64.LnF
public import Mathri.Special.BetaincReg.F64.GGOK
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Tab.GG FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

def ggC0 (c : ℕ) : BitVec 64 := ((ggW c).headD []).headD 0
def ggR0' (c : ℕ) : List (BitVec 64) := ((ggW c).headD []).tail
def ggR1' (c : ℕ) : List (List (BitVec 64)) := (ggW c).tail

/-- `2(B - c) - 1`, `C` the double `c`. -/
def ggS0 (C B : Binary64) : Binary64 := d64 0x4000000000000000 * (B - C) - d64 0x3ff0000000000000
def ggS1 (b : Bool) (c : ℕ) (n nl : Binary64) : Binary64 := pFm b nl (lnD (ggN.getD c 0)) (n * lnD (ggN.getD c 0) - d64 0x3ff0000000000000)

/-- The program; the pair `(n, nl)` is `1/l²`, `C` the double `c`. -/
def ggF (b : Bool) (c : ℕ) (C B n nl : Binary64) : Pair :=
  pAd2 (pAd2 (lnD (ggC0 c), lnD (ggE.getD c 0)) (pMulD b (hF b (ggS0 C B) lnD (ggR0' c), d64 0) (ggS0 C B)))
    (pMulD b (hF b (ggS1 b c n nl) (hF b (ggS0 C B) lnD) (ggR1' c), d64 0) (ggS1 b c n nl))

/-- The error of a cell, in thousandths of `2^-53`. -/
def ggRho (c : ℕ) : ℕ := [1100, 630, 510, 505, 655, 715, 935, 1090].getD c 0

def ggA1 : SL.AV := avB (2 ^ 256) (17 * 2 ^ 201)

private def chk (b : Bool) (c : ℕ) : Bool :=
  match (hA b lnA0 cA (ggR0' c)).bind fun u => (hA b ggA1 (hA b lnA0 cA) (ggR1' c)).bind fun v => some (u, v) with
  | some (u, v) => u.p == 0 && v.p == 0 && ivOK (ggC0 c) && ivOK (ggE.getD c 0) && ivOK (ggN.getD c 0) && ggW c == (ggC0 c :: ggR0' c) :: ggR1' c &&
      decide (0 ≤ iv (ggC0 c) ∧ 4 * iv (ggC0 c) ≤ 5 * 2 ^ 130 ∧ |iv (ggE.getD c 0)| * 2 ^ 50 ≤ iv (ggC0 c) ∧ u.m ≤ 2 ^ 255 ∧ v.m ≤ 2 ^ 255 ∧
        u.e ≤ 2 ^ 212 ∧ v.e ≤ 2 ^ 212 ∧ 0 ≤ iv (ggN.getD c 0) ∧ iv (ggN.getD c 0) * 4 ≤ 2 * 2 ^ 130 * (15 + c) ^ 2 ∧
        1000 * (8 * (u.e + v.e : ℕ) * 2 ^ 53 + 9 * u.m + 34 * v.m + 2 ^ 236 : ℤ) ≤
          8 * (ggRho c - 212) * (iv (ggC0 c) * 2 ^ 126 - 2 ^ 208 - u.m - v.m : ℤ) ∧ (2 : ℤ) ^ 240 ≤ iv (ggC0 c) * 2 ^ 126 - 2 ^ 208 - u.m - v.m)
  | none => false

private theorem chk_ok : ∀ b, ∀ c < 8, chk b c = true := by decide +kernel

private theorem ggQ_eq {c : ℕ} (h : ggW c = (ggC0 c :: ggR0' c) :: ggR1' c) (s n : ℝ) : ggQ c s n = val (lnD (ggC0 c)) + val (lnD (ggE.getD c 0)) +
    (2 * s - 1) * hR (2 * s - 1) (fun w => val (lnD w)) (ggR0' c) +
      (val (lnD (ggN.getD c 0)) * n - 1) * hR (val (lnD (ggN.getD c 0)) * n - 1) (hR (2 * s - 1) fun w => val (lnD w)) (ggR1' c) := by
  have e4 : ∀ (x : ℝ) {γ : Type} (f : γ → ℝ) (a : γ) (l : List γ), hR x f (a :: l) = f a + x * hR x f l := fun _ _ _ _ _ => rfl
  rw [ggQ, h, e4, e4]
  simp only [lnD]
  ring

/-- `B - c` is exact. -/
theorem subC_ok {C B : Binary64} {c : ℕ} (hc : c < 8) (fC : Fin64 C) (hC : val C = c) (fB : Fin64 B) (B0 : 0 < val B) (cB : c ≤ val B)
    (Bc : val B < c + 1) : Fin64 (B - C) ∧ val (B - C) = val B - c := by
  have big : (1 : ℝ) * 8 ≤ 2 ^ 1000 := by norm_num
  have b8 : (c : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hc
  rcases Nat.eq_zero_or_pos c with h | h
  · have h : (c : ℝ) = 0 := by rw [h, Nat.cast_zero]
    rw [← hC] at h ⊢
    refine Mathri.F64.sub_ex fB fC (by rw [h, sub_zero]; exact onGrid_val fB) ?_
    rw [h, sub_zero, abs_of_pos B0]; linarith only [Bc, b8, big, (by norm_num : (8 : ℝ) ≤ 2 ^ 64)]
  · have h : (1 : ℝ) ≤ c := by exact_mod_cast h
    rw [← hC] at h Bc cB b8 ⊢
    exact Mathri.F64.sub_sterb fB fC (by linarith only [Bc, h]) (by linarith only [cB, h]) (by linarith only [Bc, b8, (by norm_num : (8 : ℝ) ≤ 2 ^ 62)])

private theorem s0_ok {C B : Binary64} {c : ℕ} (hc : c < 8) (fC : Fin64 C) (hC : val C = c) (fB : Fin64 B) (B0 : 0 < val B) (cB : c ≤ val B)
    (Bc : val B < c + 1) : lnA0.Good 1 (ggS0 C B) (2 * (val B - c) - 1) := by
  obtain ⟨f1, v1⟩ := d64_one
  obtain ⟨f2, v2⟩ := d64_two
  have big : (1 : ℝ) * 8 ≤ 2 ^ 1000 := by norm_num
  have ex := subC_ok hc fC hC fB B0 cB Bc
  obtain ⟨f0, v0⟩ := ex
  obtain ⟨f3, v3, -⟩ := op_mul f2 f0 (by rw [v2, v0, abs_of_nonneg (by linarith only [cB])]; linarith only [Bc, big])
  rw [v2, roundAt_of_onGrid (onGrid_two_mul (onGrid_val f0)), v0] at v3
  have a : |2 * (val B - c) - 1| ≤ 1 := abs_le.2 ⟨by linarith only [cB], by linarith only [Bc]⟩
  obtain ⟨f4, -, e4⟩ := op_sub f3 f1 (by rw [v3, v1]; linarith only [a, big])
  rw [v3, v1] at e4
  refine avB_good f4 (a.trans (by norm_num)) (e4.trans ?_)
  have := mul_le_mul_of_nonneg_left a (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  refine (add_le_add_left this _).trans ?_
  norm_num

/-- A small product added to a double. -/
private theorem pFm_rel (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h1 : |val x * val y| ≤ 1) (h2 : |val z| ≤ 2) :
    Fin64 (pFm b x y z) ∧ |val (pFm b x y z) - (val x * val y + val z)| ≤
      1 / 2 ^ 53 * |val x * val y + val z| + 3 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 900 := by
  have big : (8 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 910 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t1 : (1 : ℝ) / 2 ^ 910 * 2 ^ 10 = 1 / 2 ^ 900 := by norm_num
  have t2 : (0 : ℝ) < 1 / 2 ^ 910 := by positivity
  have t3 : (1 : ℝ) / 2 ^ 910 ≤ 1 := by norm_num
  have q0 := abs_nonneg (val x * val y)
  have hs := (abs_add_le (val x * val y) (val z)).trans (add_le_add h1 h2)
  cases b
  · have e : pFm false x y z = x * y + z := rfl
    rw [e]
    obtain ⟨f1, -, e1⟩ := op_mul fx fy (by linarith only [h1, big])
    have a := abs_add_le (val (x * y) - val x * val y) (val x * val y + val z)
    rw [show val (x * y) - val x * val y + (val x * val y + val z) = val (x * y) + val z by ring] at a
    obtain ⟨f2, -, e2⟩ := op_add f1 fz (by linarith only [a, e1, hs, h1, big, t0, t3])
    have d := abs_add_le (val (x * y + z) - (val (x * y) + val z)) (val (x * y) - val x * val y)
    rw [show val (x * y + z) - (val (x * y) + val z) + (val (x * y) - val x * val y) = val (x * y + z) - (val x * val y + val z) by ring] at d
    exact ⟨f2, by linarith only [d, e1, e2, a, q0, t0, t1, t2]⟩
  · have e : pFm true x y z = ExecFloat.Binary.fma x y z := rfl
    rw [e]
    obtain ⟨f, e1⟩ := op_fma fx fy fz (by linarith only [hs, big])
    exact ⟨f, by linarith only [e1, q0, t0, t1, t2]⟩

private theorem s1_ok (b : Bool) {g n nl : Binary64} {N : ℝ} (fc : Fin64 g) (c0 : 0 ≤ val g) (cN : val g * N ≤ 2) (fn : Fin64 n) (fl : Fin64 nl) (N0 : 0 ≤ N)
    (g8 : val g ≤ 2 ^ 8) (hl : |val nl| ≤ 5 / 4 / 2 ^ 53 * N + 1 / 2 ^ 500) (hn : |val n + val nl - N| ≤ 1 / 2 ^ 70 * N + 1 / 2 ^ 500) :
    ggA1.Good 1 (pFm b nl g (n * g - d64 0x3ff0000000000000)) (val g * N - 1) := by
  obtain ⟨f1, v1⟩ := d64_one
  have big : (1 : ℝ) * 8 ≤ 2 ^ 1000 := by norm_num
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 70 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 80 := by norm_num
  have P0 := mul_nonneg c0 N0
  have dl : |val nl * val g| ≤ 21 / 8 / 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg c0]
    have := mul_le_mul_of_nonneg_right hl c0
    linarith only [this, cN, g8, t2]
  have dn : |val n * val g + val nl * val g - val g * N| ≤ 4 / 2 ^ 70 := by
    rw [show val n * val g + val nl * val g - val g * N = val g * (val n + val nl - N) by ring, abs_mul, abs_of_nonneg c0]
    have := mul_le_mul_of_nonneg_left hn c0
    linarith only [this, cN, g8, t2]
  have dl' := abs_le.1 dl
  have dn' := abs_le.1 dn
  have a : |val n * val g| ≤ 2 + 3 / 2 ^ 53 := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num at dl' dn' ⊢
    · linarith only [dl'.2, dn'.1, P0]
    · linarith only [dl'.1, dn'.2, cN]
  obtain ⟨f3, -, e3⟩ := op_mul fn fc (by norm_num at a ⊢; linarith only [a])
  have e3' := abs_le.1 (e3.trans (c := (33 / 16 / 2 ^ 53 : ℝ)) (by norm_num at a t0 ⊢; linarith only [a]))
  have m : |val (n * g) - 1| ≤ 1 + 8 / 2 ^ 53 := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num at dl' dn' e3' ⊢
    · linarith only [dl'.2, dn'.1, P0, e3'.1]
    · linarith only [dl'.1, dn'.2, cN, e3'.2]
  obtain ⟨f4, -, e4⟩ := op_sub f3 f1 (by rw [v1]; norm_num at m ⊢; linarith only [m])
  rw [v1] at e4
  have e4' := abs_le.1 (e4.trans (c := (17 / 16 / 2 ^ 53 : ℝ)) (by norm_num at m ⊢; linarith only [m]))
  change -_ ≤ val (n * g - d64 0x3ff0000000000000) - _ ∧ val (n * g - d64 0x3ff0000000000000) - _ ≤ _ at e4'
  have f4' : Fin64 (n * g - d64 0x3ff0000000000000) := f4
  generalize n * g - d64 0x3ff0000000000000 = z at *
  have m' := abs_le.1 m
  have z2 : |val z| ≤ 1 + 10 / 2 ^ 53 := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num at m' e4' ⊢
    · linarith only [m'.1, e4'.1]
    · linarith only [m'.2, e4'.2]
  obtain ⟨f5, e5⟩ := pFm_rel b fl fc f4' (dl.trans (by norm_num)) (z2.trans (by norm_num))
  have s := (abs_add_le (val nl * val g) (val z)).trans (add_le_add dl z2)
  have e5' := abs_le.1 (e5.trans (c := (17 / 16 / 2 ^ 53 : ℝ)) (by norm_num at s dl t1 ⊢; linarith only [s, dl]))
  refine avB_good f5 ((abs_le.2 ⟨by linarith only [P0], by linarith only [cN]⟩ : |val g * N - 1| ≤ 1).trans (by norm_num)) ?_
  generalize val (pFm b nl g z) = y at *
  generalize val z = z at *
  generalize val (n * g) = w at *
  norm_num at e3' e4' e5' dn' ⊢
  exact abs_le.2 ⟨by linarith only [e3'.1, e4'.1, e5'.1, dn'.1], by linarith only [e3'.2, e4'.2, e5'.2, dn'.2]⟩

private theorem ofGood {a : SL.AV} {x : Binary64} {X : ℝ} (g : a.Good 1 x X) (p : a.p = 0) : |X| ≤ a.m / 2 ^ 256 ∧ |val x - X| ≤ a.e / 2 ^ 256 := by
  have g1 := g.2.m
  have g2 := g.2.e
  rw [p, pow_zero, mul_one, SL.S_eq] at g1 g2
  exact ⟨by rw [le_div_iff₀ (by positivity)]; exact g1, by rw [le_div_iff₀ (by positivity)]; exact g2⟩

private theorem fin_err {P0 P1 P2 : Pair} {h0 h1 X1 X2 G ρ U V Ue Ve : ℝ} (x0 : Da 0 P0 (h0 + h1)) (q1 : Da (Ue + U * (9 / 8 / 2 ^ 53) + 1 / 2 ^ 80) P1 X1)
    (q2 : Da (Ve + V * (17 / 4 / 2 ^ 53) + 1 / 2 ^ 80) P2 X2) (t1 : |X1| ≤ U) (t2 : |X2| ≤ V) (near : |h0 + h1 + X1 + X2 - G| ≤ 27 / 2 ^ 60 * G)
    (a2 : 4 * (2 ^ 130 * h0) ≤ 5 * 2 ^ 130) (a3 : 2 ^ 130 * |h1| * 2 ^ 50 ≤ 2 ^ 130 * h0)
    (a10 : 1000 * (8 * (2 ^ 256 * Ue + 2 ^ 256 * Ve) * 2 ^ 53 + 9 * (2 ^ 256 * U) + 34 * (2 ^ 256 * V) + 2 ^ 236) ≤
      8 * (ρ - 212) * (2 ^ 130 * h0 * 2 ^ 126 - 2 ^ 208 - 2 ^ 256 * U - 2 ^ 256 * V))
    (a11 : 2 ^ 240 ≤ 2 ^ 130 * h0 * 2 ^ 126 - 2 ^ 208 - 2 ^ 256 * U - 2 ^ 256 * V) (r1 : 212 ≤ ρ) (r2 : ρ ≤ 1920) (U0 : 0 ≤ U) (V0 : 0 ≤ V)
    (U1 : U ≤ 1 / 2) (V1 : V ≤ 1 / 2) (E1 : Ue ≤ 1 / 2 ^ 44) (F1 : Ve ≤ 1 / 2 ^ 44) (G0 : 0 < G) :
    Da (ρ / 1000 / 2 ^ 53 * G) (pAd2 (pAd2 P0 P1) P2) G ∧ 1 / 2 ^ 17 ≤ G ∧ G ≤ 4 := by
  obtain ⟨K, hK⟩ : ∃ K, K = h0 - 1 / 2 ^ 48 - U - V := ⟨_, rfl⟩
  have b1 : 1000 * (Ue + Ve + 9 / 8 / 2 ^ 53 * U + 17 / 4 / 2 ^ 53 * V + 1 / 2 ^ 76) ≤ (ρ - 212) * K / 2 ^ 53 := by
    rw [hK, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 8 * 2 ^ 256)
    linarith only [a10]
  have b2 : 1 / 2 ^ 16 ≤ K := by
    rw [hK]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    linarith only [a11]
  have b3 : |h1| ≤ 1 / 2 ^ 48 ∧ h0 ≤ 5 / 4 := by
    have h : h0 ≤ 5 / 4 := by linarith only [a2]
    exact ⟨by linarith only [a3, h], h⟩
  have h1' := abs_le.1 b3.1
  have t1' := abs_le.1 t1
  have t2' := abs_le.1 t2
  have n' := abs_le.1 near
  have g1 : K ≤ (1 + 27 / 2 ^ 60) * G := by linarith only [hK, h1'.1, t1'.1, t2'.1, n'.2]
  have g2 : G ≤ 4 := by linarith only [b3.2, h1'.2, t1'.2, t2'.2, U1, V1, n'.1]
  have g3 : 1 / 2 ^ 17 ≤ G := by linarith only [g1, b2]
  have big : (8 : ℝ) ≤ 2 ^ 899 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 3 ≤ 899))
  have z0 : |h0 + h1| ≤ 2 := by
    have h0' : 0 ≤ h0 := by linarith only [hK, b2, U0, V0]
    exact abs_le.2 ⟨by linarith only [h0', h1'.1], by linarith only [b3.2, h1'.2]⟩
  have z1 := (abs_add_le _ _).trans (add_le_add z0 t1)
  have s1 := (Da.add x0 q1 (by linarith only [z0, big]) (by linarith only [t1, U1, E1, big])).1
  have s2 := (Da.add s1 q2 (by linarith only [z1, z0, t1, U1, U0, E1, big]) (by linarith only [t2, V1, F1, big])).1
  refine ⟨(s2.to near).mono ?_, g3, g2⟩
  have m1 := mul_le_mul_of_nonneg_left g1 (by linarith only [r1] : 0 ≤ ρ - 212)
  have m2 := mul_le_mul_of_nonneg_right r2 G0.le
  have m3 := b1.trans (div_le_div_of_nonneg_right m1 (by positivity))
  linarith only [m2, m3, z0, z1, t1, t2, U0, V0, U1, V1, E1, F1, g3]

/-- **The program's `G`**: the pair `(n, nl)` is near `1/l²`. -/
theorem ggF_spec (b : Bool) {A : ℝ} {c : ℕ} {C B n nl : Binary64} (hc : c < 8) (hA : 8 ≤ A) (fC : Fin64 C) (hC : val C = c) (fB : Fin64 B) (B0 : 0 < val B)
    (cB : c ≤ val B) (Bc : val B < c + 1) (fn : Fin64 n) (fl : Fin64 nl)
    (hl : |val nl| ≤ 5 / 4 / 2 ^ 53 * (1 / (A + (val B - 1) / 2) ^ 2) + 1 / 2 ^ 500)
    (hn : |val n + val nl - 1 / (A + (val B - 1) / 2) ^ 2| ≤ 1 / 2 ^ 70 * (1 / (A + (val B - 1) / 2) ^ 2) + 1 / 2 ^ 500) :
    Da (ggRho c / 1000 / 2 ^ 53 * ggG c A (val B)) (ggF b c C B n nl) (ggG c A (val B)) ∧ 1 / 2 ^ 17 ≤ ggG c A (val B) ∧ ggG c A (val B) ≤ 4 := by
  have near := gg_near hc hA B0 cB Bc
  obtain ⟨N, hN⟩ : ∃ N, N = 1 / (A + (val B - 1) / 2) ^ 2 := ⟨_, rfl⟩
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have l1 : (15 + c) / 2 ≤ A + (val B - 1) / 2 := by linarith only [hA, cB]
  have N1 : N ≤ 4 / (15 + c) ^ 2 := by
    rw [hN, show (4 : ℝ) / (15 + c) ^ 2 = 1 / ((15 + c) / 2) ^ 2 by rw [div_pow, one_div_div]; norm_num]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) l1 2)
  have N0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN] at hn hl near
  have k := chk_ok b c hc
  unfold chk at k
  split at k
  swap; · exact absurd k Bool.false_ne_true
  rename_i u v h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨p1, p2⟩, i1⟩, i2⟩, i3⟩, w⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := k
  obtain ⟨u', h2, h3⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h5)
  have fdec : ∀ {w : BitVec 64}, ivOK w = true → Fin64 (lnD w) ∧ (iv w : ℝ) = 2 ^ 130 * val (lnD w) := fun h => ⟨(of_decodes h).1, ivOK_spec h⟩
  obtain ⟨f1, v1⟩ := fdec i1
  obtain ⟨f2, v2⟩ := fdec i2
  obtain ⟨f3, v3⟩ := fdec i3
  have g0 := s0_ok hc fC hC fB B0 cB Bc
  have a8' : (0 : ℝ) ≤ val (lnD (ggN.getD c 0)) := by
    have : (0 : ℝ) ≤ iv (ggN.getD c 0) := by exact_mod_cast a8
    rw [v3] at this; exact nonneg_of_mul_nonneg_right this (by positivity)
  have cN : val (lnD (ggN.getD c 0)) * N ≤ 2 := by
    have : (iv (ggN.getD c 0) : ℝ) * 4 ≤ 2 * 2 ^ 130 * (15 + c) ^ 2 := by exact_mod_cast a9
    rw [v3] at this
    refine (mul_le_mul_of_nonneg_left N1 a8').trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith only [this]
  have g8 : val (lnD (ggN.getD c 0)) ≤ 2 ^ 8 := by
    have h : (iv (ggN.getD c 0) : ℝ) * 4 ≤ 2 * 2 ^ 130 * (15 + c) ^ 2 := by exact_mod_cast a9
    have c7 : (c : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hc
    have q := pow_le_pow_left₀ (by positivity) (by linarith only [c7] : 15 + (c : ℝ) ≤ 22) 2
    rw [v3] at h
    linarith only [h, q]
  have g1 : ggA1.Good 1 (ggS1 b c n nl) (val (lnD (ggN.getD c 0)) * N - 1) := s1_ok b f3 a8' cN fn fl N0 g8 hl hn
  have k1 : u'.Good 1 (hF b (ggS0 C B) lnD (ggR0' c)) (hR (2 * (val B - c) - 1) (fun w => val (lnD w)) (ggR0' c)) := hA_good (b := b) g0 cA_good (ggR0' c) h2
  have k2 : v'.Good 1 (hF b (ggS1 b c n nl) (hF b (ggS0 C B) lnD) (ggR1' c))
      (hR (val (lnD (ggN.getD c 0)) * N - 1) (hR (2 * (val B - c) - 1) fun w => val (lnD w)) (ggR1' c)) := hA_good (b := b) g1
        (fun a v h => hA_good (b := b) g0 cA_good a h) (ggR1' c) h4
  obtain ⟨m1, e1⟩ := ofGood k1 p1
  obtain ⟨m2, e2⟩ := ofGood k2 p2
  obtain ⟨S0, d0⟩ := ofGood g0 rfl
  obtain ⟨S1, d1⟩ := ofGood g1 rfl
  have S0' : |2 * (val B - c) - 1| ≤ 1 := S0.trans (by norm_num [lnA0, avB])
  have S1' : |val (lnD (ggN.getD c 0)) * N - 1| ≤ 1 := S1.trans (by norm_num [ggA1, avB])
  have d0' := d0.trans (by norm_num [lnA0, avB] : _ ≤ (9 / 8 / 2 ^ 53 : ℝ))
  have d1' := d1.trans (by norm_num [ggA1, avB] : _ ≤ (17 / 4 / 2 ^ 53 : ℝ))
  have cs : ∀ {x j : ℕ}, x ≤ 2 ^ j → j ≤ 256 → (x : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ (256 - j) := fun {x j} h hj => by
    have h' : (x : ℝ) ≤ 2 ^ j := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (2 : ℝ) ^ 256 = 2 ^ j * 2 ^ (256 - j) by rw [← pow_add]; congr 1; omega]
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  obtain ⟨q1, r1⟩ := mulD_last (b := b) k1.1 g0.1 e1 m1 d0' S0' ((cs a4 (by norm_num)).trans (by norm_num)) ((cs a6 (by norm_num)).trans (by norm_num)) (by norm_num)
  obtain ⟨q2, r2⟩ := mulD_last (b := b) k2.1 g1.1 e2 m2 d1' S1' ((cs a5 (by norm_num)).trans (by norm_num)) ((cs a7 (by norm_num)).trans (by norm_num)) (by norm_num)
  have t1 : |(2 * (val B - c) - 1) * hR (2 * (val B - c) - 1) (fun w => val (lnD w)) (ggR0' c)| ≤ u'.m / 2 ^ 256 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) S0').trans m1
  have t2 : |(val (lnD (ggN.getD c 0)) * N - 1) * hR (val (lnD (ggN.getD c 0)) * N - 1) (hR (2 * (val B - c) - 1) fun w => val (lnD w)) (ggR1' c)| ≤
      v'.m / 2 ^ 256 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) S1').trans m2
  have q := ggQ_eq w (val B - c) N
  rw [q] at near
  unfold ggF
  generalize pMulD b (hF b (ggS0 C B) lnD (ggR0' c), d64 0) (ggS0 C B) = P1 at *
  generalize pMulD b (hF b (ggS1 b c n nl) (hF b (ggS0 C B) lnD) (ggR1' c), d64 0) (ggS1 b c n nl) = P2 at *
  generalize (2 * (val B - c) - 1) * hR (2 * (val B - c) - 1) (fun w => val (lnD w)) (ggR0' c) = X1 at *
  generalize (val (lnD (ggN.getD c 0)) * N - 1) * hR (val (lnD (ggN.getD c 0)) * N - 1) (hR (2 * (val B - c) - 1) fun w => val (lnD w)) (ggR1' c) = X2 at *
  have G0 : 0 < ggG c A (val B) := Real.exp_pos _
  have a1' : (0 : ℝ) ≤ iv (ggC0 c) := by exact_mod_cast a1
  have a2' : (4 : ℝ) * iv (ggC0 c) ≤ 5 * 2 ^ 130 := by exact_mod_cast a2
  have a3' : |(iv (ggE.getD c 0) : ℝ)| * 2 ^ 50 ≤ iv (ggC0 c) := by exact_mod_cast a3
  have a10' : (1000 : ℝ) * (8 * (u'.e + v'.e) * 2 ^ 53 + 9 * u'.m + 34 * v'.m + 2 ^ 236) ≤ 8 * (ggRho c - 212) * (iv (ggC0 c) * 2 ^ 126 - 2 ^ 208 - u'.m - v'.m) := by
    exact_mod_cast a10
  have a11' : (2 : ℝ) ^ 240 ≤ iv (ggC0 c) * 2 ^ 126 - 2 ^ 208 - u'.m - v'.m := by exact_mod_cast a11
  rw [v1] at a1' a2' a3' a10' a11'
  rw [v2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130)] at a3'
  have rho : (212 : ℝ) ≤ ggRho c ∧ (ggRho c : ℝ) ≤ 1920 := by
    have : ∀ c < 8, 212 ≤ ggRho c ∧ ggRho c ≤ 1920 := by decide
    exact_mod_cast this c hc
  generalize ggG c A (val B) = G at *
  generalize (ggRho c : ℝ) = ρ at *
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = u'.m / 2 ^ 256 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = v'.m / 2 ^ 256 := ⟨_, rfl⟩
  obtain ⟨Ue, hUe⟩ : ∃ U : ℝ, U = u'.e / 2 ^ 256 := ⟨_, rfl⟩
  obtain ⟨Ve, hVe⟩ : ∃ V : ℝ, V = v'.e / 2 ^ 256 := ⟨_, rfl⟩
  have U1 : U ≤ 1 / 2 := by rw [hU]; exact (cs a4 (by norm_num)).trans (by norm_num)
  have V1 : V ≤ 1 / 2 := by rw [hV]; exact (cs a5 (by norm_num)).trans (by norm_num)
  have Ue1 : Ue ≤ 1 / 2 ^ 44 := by rw [hUe]; exact (cs a6 (by norm_num)).trans (by norm_num)
  have Ve1 : Ve ≤ 1 / 2 ^ 44 := by rw [hVe]; exact (cs a7 (by norm_num)).trans (by norm_num)
  have dU : (u'.m : ℝ) = 2 ^ 256 * U := by rw [hU]; field_simp
  have dV : (v'.m : ℝ) = 2 ^ 256 * V := by rw [hV]; field_simp
  have dUe : (u'.e : ℝ) = 2 ^ 256 * Ue := by rw [hUe]; field_simp
  have dVe : (v'.e : ℝ) = 2 ^ 256 * Ve := by rw [hVe]; field_simp
  rw [← hU, ← hUe] at q1
  rw [← hV, ← hVe] at q2
  rw [← hU] at t1
  rw [← hV] at t2
  rw [dU, dV, dUe, dVe] at a10'
  rw [dU, dV] at a11'
  have x0 : Da 0 (lnD (ggC0 c), lnD (ggE.getD c 0)) (val (lnD (ggC0 c)) + val (lnD (ggE.getD c 0))) :=
    ⟨f1, f2, by
      show |val (lnD (ggE.getD c 0))| ≤ |val (lnD (ggC0 c))| / 2 ^ 50
      rw [abs_of_nonneg (nonneg_of_mul_nonneg_right a1' (by positivity)), le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 130)
      linarith only [a3'], by simp⟩
  generalize (lnD (ggC0 c), lnD (ggE.getD c 0)) = P0 at *
  generalize val (lnD (ggC0 c)) = h0 at *
  generalize val (lnD (ggE.getD c 0)) = h1 at *
  exact fin_err x0 q1 q2 t1 t2 near a2' a3' a10' a11' rho.1 rho.2 ((abs_nonneg _).trans t1) ((abs_nonneg _).trans t2) U1 V1
    Ue1 Ve1 G0

end Mathri.Special.BetaincReg.F64
