/-
The small form in binary64 (`smF_near`): `1 - I_x(a, b)` for `a < 1` and small `x`, as `τ - (1-τ)·g` with `τ = 1 - T = (ρ-t)/(1+ρ)`,
`T = x^a·Γ(a+b)/(Γ(b)·Γ(1+a))`, `t = e^(a·m) - 1` at `b + 8` for `b < 8`, `1 + ρ = Π (1 + a/(b+i))`.

An error of `T` counts `1 + g = a·Σ… ≤ 1/T` times, which `1 - I ≥ a·T/101`, `1 - I ≥ a·T/(25·b)` bound where `T ≥ 1/4`; else
`1 - I ≥ 0.49`.
-/
module

public import Mathri.Special.BetaincReg.F32.SmM
public import Mathri.Special.BetaincReg.F32.SmG
public import Mathri.Special.BetaincReg.F32.Out
public import Mathri.Special.BetaincReg.SmallLow
import Mathri.Special.BetaincReg.SmallErr
import Mathri.Special.BetaincReg.Wt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data

/-- `Π_{i≤n} (1 + a/(b+i)) - 1`. -/
def rhF (A B : Binary64) : Nat → Binary64
  | 0 => A / B
  | n + 1 => let H := A / (B + cN (n + 1)); rhF A B n * H + (rhF A B n + H)

/-- `1 - T`. -/
def t1F (K : Ker) (A M R : Binary64) : Binary64 := (R - K.em.run (A * M)) / (cN 1 + R)

/-- `1 - I`. -/
def smF (K : Ker) (A B X : Binary64) : Binary64 :=
  let l := decide (B < cN 8)
  let BB := if l then B + cN 8 else B
  let R := if l then rhF A B 7 else cN 0
  let T1 := t1F K A (mF A X BB) R
  T1 - (cN 1 - T1) * gsF A B X

theorem rhF_near {A B : Binary64} {a b : ℝ} (hA : Nr 0 A a) (hB : Nr 0 B b) (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a ≤ 1) (b0 : 1 / 2 ^ 149 ≤ b)
    (b1 : b ≤ 8) : ∀ n : ℕ, n ≤ 7 → Nr (4 * n + 1) (rhF A B n) (rhoP a b (n + 1) - 1) ∧ Bd 153 160 (rhoP a b (n + 1) - 1) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  have ba : Bd 149 0 a := ⟨a0, by rw [pow_zero]; exact a1⟩
  have top : ∀ n : ℕ, n ≤ 7 → rhoP a b (n + 1) - 1 ≤ 2 ^ 160 := fun n hn => by
    have h8 : rhoP a b (n + 1) ≤ rhoP a b 8 := by
      have k : ∀ j : ℕ, rhoP a b (n + 1) ≤ rhoP a b (n + 1 + j) := fun j => by
        induction j with
        | zero => exact le_rfl
        | succ j ih => exact ih.trans (rhoP_succ ap bp (n + 1 + j))
      have := k (7 - n); rwa [show n + 1 + (7 - n) = 8 by omega] at this
    have q : a / b ≤ 2 ^ 149 := by
      rw [div_le_iff₀ bp]
      have := mul_le_mul_of_nonneg_left b0 (by positivity : (0 : ℝ) ≤ 2 ^ 149)
      norm_num at this ⊢; linarith only [this, a1]
    have := rhoP_le ap a1 bp
    norm_num at q ⊢; linarith only [this, q, h8, a1]
  have low : ∀ n : ℕ, 1 / 2 ^ 153 ≤ rhoP a b (n + 1) - 1 := fun n => by
    have k : ∀ j : ℕ, 1 + a / b ≤ rhoP a b (j + 1) := fun j => by
      induction j with
      | zero => simp [rhoP]
      | succ j ih => exact ih.trans (rhoP_succ ap bp (j + 1))
    have q : a / 8 ≤ a / b := div_le_div_of_nonneg_left ap.le bp b1
    have := k n
    norm_num at a0 ⊢; linarith only [this, q, a0]
  intro n
  induction n with
  | zero =>
    intro hn
    refine ⟨?_, low 0, top 0 hn⟩
    have e : rhoP a b (0 + 1) - 1 = a / b := by simp [rhoP]
    have l := low 0
    have t := top 0 hn
    rw [e] at l t ⊢
    exact hA.div hB bp (mid_of (n := 200) (by norm_num) (le_trans (by norm_num) l) (t.trans (by norm_num))) (by norm_num)
  | succ n ih =>
    intro hn
    obtain ⟨I1, I2⟩ := ih (by omega)
    refine ⟨?_, low _, top _ hn⟩
    have hN := cN_nr (n := n + 1) (by omega) 0
    have p : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have n1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have n7 : ((n + 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast hn
    have bS : Bd 0 4 (b + ((n + 1 : ℕ) : ℝ)) := ⟨by rw [pow_zero, div_one]; linarith only [n1, bp], le_trans (by linarith only [b1, n7]) (by norm_num : (15 : ℝ) ≤ 2 ^ 4)⟩
    have S := Nr.add hB hN (bS.mid (by norm_num) (by norm_num)) (by norm_num)
    have bH := ba.div bS
    have H := hA.div S bS.pos (bH.mid (by norm_num) (by norm_num)) (by norm_num)
    set h := a / (b + ((n + 1 : ℕ) : ℝ)) with hh
    set r := rhoP a b (n + 1) - 1 with hr
    have P := I1.mul H ((I2.mul bH).mid (by norm_num) (by norm_num)) (by omega)
    have h1 : h ≤ 1 := by rw [hh, div_le_one bS.pos]; linarith only [a1, n1, bp]
    have bs : Bd 153 161 (r + h) := ⟨by linarith only [I2.1, bH.pos], by have := I2.2; norm_num at this ⊢; linarith only [this, h1]⟩
    have Q := Nr.add (I1.mono (m := 4 * n + 2) (by omega) le_rfl) (H.mono (m := 4 * n + 2) (by omega) le_rfl) (bs.mid (by norm_num) (by norm_num)) (by omega)
    have rh : r * h ≤ r := mul_le_of_le_one_right I2.pos.le h1
    have bt : Bd 153 163 (r * h + (r + h)) := ⟨by linarith only [bs.1, (I2.mul bH).pos], by have := bs.2; have q := I2.2; norm_num at this q ⊢; linarith only [this, q, rh]⟩
    have F := Nr.add (P.mono (m := 4 * n + 4) (by omega) le_rfl) (Q.mono (m := 4 * n + 4) (by omega) le_rfl) (bt.mid (by norm_num) (by norm_num)) (by omega)
    have e : rhoP a b (n + 1 + 1) - 1 = r * h + (r + h) := by rw [hr, hh, rhoP]; ring
    rw [e]
    exact F

private theorem em1 (z : ℝ) : |Real.exp z - 1| ≤ |z| * (1 + Real.exp z) := by
  have q := Real.exp_pos z
  rcases le_or_gt 0 z with h | h
  · have := Real.add_one_le_exp (-z)
    have r : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
    have s := mul_le_mul_of_nonneg_left this q.le
    rw [abs_of_nonneg (by linarith only [Real.add_one_le_exp z, h]), abs_of_nonneg h]
    linarith only [r, s, h]
  · rw [abs_of_nonpos (by linarith only [Real.exp_le_one_iff.2 h.le]), abs_of_neg h]
    have := mul_pos_of_neg_of_neg h (neg_lt_zero.2 q)
    linarith only [Real.add_one_le_exp z, this]

/-- `t = e^y - 1`. -/
private theorem t_near {K : Ker} (hK : KerOK K) {A M : Binary64} {a m y : ℝ} (hA : Nr 0 A a) (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a ≤ 1)
    (fM : Fin64 M) (hM : |val M - m| ≤ 1 / 2 ^ 36) (m1 : |m| ≤ 113) (hy : |a * m - y| ≤ 1 / 2 ^ 35 * a) :
    Fin64 (K.em.run (A * M)) ∧ |val (K.em.run (A * M)) - (Real.exp y - 1)| ≤ a * (97 / 2 * Real.exp y + 1 / 8) / 2 ^ 40 ∧
      |Real.exp y - 1| ≤ a * 114 * (1 + Real.exp y) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have p := Real.exp_pos y
  have vA : val A = a := by have := hA.2.2; simp at this; linarith only [this]
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have z0 : (0 : ℝ) < 1 / 2 ^ 1070 := by positivity
  have z1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 * a := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 209 ≤ 2 ^ 1070)) ?_
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by norm_num))
  have z2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1070 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- the product
  have am : |a * m| ≤ a * 113 := by rw [abs_mul, abs_of_pos ap]; exact mul_le_mul_of_nonneg_left m1 ap.le
  have k0 : |val A * val M - a * m| ≤ a * (1 / 2 ^ 36) := by
    rw [vA, ← mul_sub, abs_mul, abs_of_pos ap]; exact mul_le_mul_of_nonneg_left hM ap.le
  have fY := mul_fin hA.1 fM (by
    have := abs_sub_abs_le_abs_sub (val A * val M) (a * m)
    refine le_trans ?_ big
    generalize |val A * val M| = q1 at *
    generalize |a * m| = q2 at *
    norm_num at k0 ⊢; linarith only [this, k0, am, a1])
  have kY := roff k0
  rw [← mul_val fY] at kY
  have hd : |val (A * M) - y| ≤ a * (193 / 4 / 2 ^ 40) := by
    have s := abs_sub_le (val (A * M)) (a * m) y
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    generalize |a * m| = q2 at *
    norm_num at kY hy z1 ⊢; linarith only [s, kY, hy, z1, am, ap]
  have yb : |y| ≤ a * 114 := by
    have := abs_sub_abs_le_abs_sub y (a * m); rw [abs_sub_comm] at this
    norm_num at hy; linarith only [this, hy, am, ap]
  have hd1 : |val (A * M) - y| ≤ 1 / 2 ^ 34 := by refine hd.trans ?_; norm_num; linarith only [a1]
  have k2 : Real.exp (val (A * M) - y) ≤ 1 + 1 / 2 ^ 33 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_le (hd1.trans (by norm_num)))).2
    norm_num at this hd1 ⊢; linarith only [this, hd1]
  have k3 : |Real.exp (val (A * M)) - Real.exp y| ≤ Real.exp y * (a * (193 / 4 / 2 ^ 40) * (1 + 1 / 2 ^ 30)) := by
    have e : Real.exp (val (A * M)) - Real.exp y = Real.exp y * (Real.exp (val (A * M) - y) - 1) := by
      rw [mul_sub, ← Real.exp_add]; ring_nf
    rw [e, abs_mul, abs_of_pos p]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    have q := Real.abs_exp_sub_one_sub_id_le (x := val (A * M) - y) (hd1.trans (by norm_num))
    have q1 := abs_add_le (Real.exp (val (A * M) - y) - 1 - (val (A * M) - y)) (val (A * M) - y)
    rw [sub_add_cancel] at q1
    have q2 : (val (A * M) - y) ^ 2 ≤ a * (193 / 4 / 2 ^ 40) * (1 / 2 ^ 34) := by
      rw [← sq_abs, sq]; exact mul_le_mul hd hd1 (abs_nonneg _) (by positivity)
    norm_num at q q1 q2 hd ⊢; linarith only [q, q1, q2, hd, ap]
  have k4 : |Real.exp y - 1| ≤ a * 114 * (1 + Real.exp y) := (em1 y).trans (mul_le_mul_of_nonneg_right yb (by positivity))
  have yb' : val (A * M) ≤ 200 := by
    have h1 := (abs_le.1 hd1).2
    have h2 := (abs_le.1 yb).2
    norm_num at h1; linarith only [h1, h2, a1]
  obtain ⟨f, g⟩ := hK.em.1 (A * M) fY (by linarith only [yb', Real.log_two_gt_d9])
  refine ⟨f, ?_, k4⟩
  rw [zpow_zero, one_mul] at g
  have u := ulp64_le (Real.exp (val (A * M)) - 1)
  have s1 := abs_sub_le (val (K.em.run (A * M))) (Real.exp (val (A * M)) - 1) (Real.exp y - 1)
  have s2 := abs_sub_le (Real.exp (val (A * M)) - 1) (Real.exp y - 1) 0
  rw [show Real.exp (val (A * M)) - 1 - (Real.exp y - 1) = Real.exp (val (A * M)) - Real.exp y by ring] at s1 s2
  rw [sub_zero, sub_zero] at s2
  have w := mul_pos ap p
  generalize (1 : ℝ) / 2 ^ 1074 = z at *
  generalize (1 : ℝ) / 2 ^ 1070 = z' at *
  generalize |val (K.em.run (A * M)) - (Real.exp y - 1)| = b1 at *
  generalize |val (K.em.run (A * M)) - (Real.exp (val (A * M)) - 1)| = b2 at *
  generalize |Real.exp (val (A * M)) - Real.exp y| = b3 at *
  generalize |Real.exp (val (A * M)) - 1| = b4 at *
  generalize |Real.exp y - 1| = b5 at *
  norm_num at g u k3 k4 z1 s1 s2 ⊢
  linarith only [g, u, k3, k4, z1, z2, s1, s2, w, ap]

/-- `1 - T`, `T = e^y/(1+ρ)`. -/
theorem t1_near {K : Ker} (hK : KerOK K) {A M R : Binary64} {a m y ρ : ℝ} (hA : Nr 0 A a) (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a ≤ 1)
    (fM : Fin64 M) (hM : |val M - m| ≤ 1 / 2 ^ 36) (m1 : |m| ≤ 113) (hy : |a * m - y| ≤ 1 / 2 ^ 35 * a)
    (hR : Nr 40 R ρ) (r0 : 0 ≤ ρ) (r1 : ρ ≤ 2 ^ 160) :
    Fin64 (t1F K A M R) ∧ |val (t1F K A M R) - (1 - Real.exp y / (1 + ρ))| ≤
      (50 * (a * (Real.exp y / (1 + ρ))) + 3 / 2 * (a / (1 + ρ))) / 2 ^ 40 + 100 / 2 ^ 52 * (ρ / (1 + ρ)) := by
  obtain ⟨fT, kT, bT⟩ := t_near hK hA a0 a1 fM hM m1 hy
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have p := Real.exp_pos y
  have rp : 0 < 1 + ρ := by linarith only [r0]
  have w := mul_pos ap p
  have ey : Real.exp y ≤ 2 ^ 230 := by
    have yb : y ≤ 114 := by
      have := (abs_le.1 hy).1
      have q := (abs_le.1 m1).2
      have q2 := mul_le_mul_of_nonneg_left q ap.le
      norm_num at this; linarith only [this, q2, a1, ap]
    refine (Real.exp_le_exp.2 yb).trans ?_
    rw [show (114 : ℝ) = (114 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (4 : ℝ))) 114).trans ?_
    norm_num
  set E := Real.exp y
  set T := K.em.run (A * M) with hT
  have aE : a * E ≤ 2 ^ 230 := (mul_le_mul a1 ey p.le (by norm_num)).trans (by norm_num)
  -- the numerator
  have k0 : |val R - val T - (ρ - (E - 1))| ≤ a * (97 / 2 * E + 1 / 8) / 2 ^ 40 + 40 / 2 ^ 52 * ρ := by
    rw [show val R - val T - (ρ - (E - 1)) = (val R - ρ) - (val T - (E - 1)) by ring]
    have := hR.2.2
    push_cast at this
    exact (abs_sub _ _).trans (by linarith only [this, kT])
  have bN : |ρ - (E - 1)| ≤ ρ + a * 114 * (1 + E) := (abs_sub _ _).trans (by rw [abs_of_nonneg r0]; linarith only [bT])
  have fN := sub_fin hR.1 fT (by
    have := abs_sub_abs_le_abs_sub (val R - val T) (ρ - (E - 1))
    refine le_trans (b := (2 : ℝ) ^ 1000) ?_ (by
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine le_trans (b := (2 : ℝ) ^ 260) ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at this k0 aE r1 ⊢; linarith only [this, k0, aE, r1, bN, a1])
  have kN := roff k0
  rw [← sub_val fN] at kN
  have z1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 * a := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 209 ≤ 2 ^ 1070)) ?_
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by norm_num))
  have kN2 : |val (R - T) - (ρ - (E - 1))| ≤ (a * (487 / 10 * E + 3 / 20)) / 2 ^ 40 + 42 / 2 ^ 52 * ρ := by
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    norm_num at kN z1 ⊢; linarith only [kN, z1, bN, w, ap, r0]
  set b := 101 / 100 * ρ + a * 115 * (1 + E) with hb
  have nb : |val (R - T)| ≤ b := by
    have := abs_sub_abs_le_abs_sub (val (R - T)) (ρ - (E - 1))
    norm_num at kN2; linarith only [this, kN2, bN, hb, w, ap, r0]
  -- the quotient
  have D := Ab.addK (K := 1) (e := 1 + ρ) ((show Nr 0 (cN 1) 1 by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this).mono (m := 40) (by norm_num) le_rfl) hR
    (mid_of (n := 200) (by norm_num) (le_trans (by norm_num) (by linarith only [r0] : (1 : ℝ) ≤ 1 + ρ)) (by norm_num at r1 ⊢; linarith only [r1]))
    (abs_of_pos rp).le (by push_cast; linarith only []) (by norm_num)
  have bb : Mid (b / (1 + ρ)) := by
    refine mid_of (n := 600) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ rp]
      have : (1 : ℝ) / 2 ^ 600 * (1 + ρ) ≤ 1 / 2 ^ 149 := by norm_num at r1 ⊢; linarith only [r1]
      linarith only [this, a0, r0, w, hb, ap]
    · rw [div_le_iff₀ rp]
      have : b ≤ 2 ^ 260 := by norm_num at aE r1 ⊢; linarith only [hb, aE, r1, a1]
      have q : (2 : ℝ) ^ 600 * 1 ≤ 2 ^ 600 * (1 + ρ) := mul_le_mul_of_nonneg_left (by linarith only [r0]) (by positivity)
      refine this.trans (le_trans (by norm_num) q)
  have F := (show Ab 0 (R - T) (val (R - T)) b from ⟨fN, nb, by simp⟩).div D rp bb (by norm_num)
  refine ⟨F.1, ?_⟩
  have s := abs_sub_le (val (t1F K A M R)) (val (R - T) / (1 + ρ)) (1 - E / (1 + ρ))
  have f2 := F.2.2
  change |val (t1F K A M R) - _| ≤ _ at f2
  have g : |val (R - T) / (1 + ρ) - (1 - E / (1 + ρ))| ≤ ((a * (487 / 10 * E + 3 / 20)) / 2 ^ 40 + 42 / 2 ^ 52 * ρ) / (1 + ρ) := by
    rw [show val (R - T) / (1 + ρ) - (1 - E / (1 + ρ)) = (val (R - T) - (ρ - (E - 1))) / (1 + ρ) by field_simp; ring, abs_div, abs_of_pos rp]
    exact div_le_div_of_nonneg_right kN2 rp.le
  have e1 : b / (1 + ρ) = 101 / 100 * (ρ / (1 + ρ)) + 115 * (a / (1 + ρ)) + 115 * (a * (E / (1 + ρ))) := by rw [hb]; field_simp; ring
  have e2 : ((a * (487 / 10 * E + 3 / 20)) / 2 ^ 40 + 42 / 2 ^ 52 * ρ) / (1 + ρ) =
      (487 / 10 * (a * (E / (1 + ρ))) + 3 / 20 * (a / (1 + ρ))) / 2 ^ 40 + 42 / 2 ^ 52 * (ρ / (1 + ρ)) := by field_simp
  rw [e1] at f2
  rw [e2] at g
  have p1 : 0 < a / (1 + ρ) := div_pos ap rp
  have p2 : 0 < a * (E / (1 + ρ)) := mul_pos ap (div_pos p rp)
  have p3 : 0 ≤ ρ / (1 + ρ) := div_nonneg r0 rp.le
  norm_num at f2 g ⊢
  linarith only [s, f2, g, p1, p2, p3]

/-- The sum at the end. -/
private theorem sm_comb {T1 G : Binary64} {a b T g J q s : ℝ} (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a ≤ 1) (b0 : 0 < b) (fT : Fin64 T1)
    (hT : |val T1 - (1 - T)| ≤ (50 * (a * T) + 3 / 2 * q) / 2 ^ 40 + 100 / 2 ^ 52 * s) (q0 : 0 ≤ q) (qa : q ≤ a) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (sb : s ≤ 8 * (a / b) + 7 * a) (hG : Ab 400 G g (9 * a)) (T0 : 0 < T) (J0 : 0 ≤ J) (J1 : J ≤ 1)
    (hJ : |J - (1 - T * (1 + g))| ≤ 1 / 2 ^ 28 * J) (c1 : a * T ≤ 101 * J) (c2 : a * T ≤ 25 * b * J) (c3 : T ≤ 1 / 4 → 49 / 100 ≤ J) :
    Fin64 (T1 - (cN 1 - T1) * G) ∧ |val (T1 - (cN 1 - T1) * G) - J| ≤ 31 / 2 ^ 30 * J := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have aT := mul_pos ap T0
  set e := (50 * (a * T) + 3 / 2 * q) / 2 ^ 40 + 100 / 2 ^ 52 * s with he
  have e0 : 0 ≤ e := (abs_nonneg _).trans hT
  have e1 : e ≤ T / 2 ^ 34 + 1 / 2 ^ 38 := by
    have := mul_le_of_le_one_left T0.le a1
    rw [he]; norm_num; linarith only [this, qa, s1, a1, T0]
  have Tb : T ≤ 2 ^ 156 := by
    have q1 := mul_le_mul_of_nonneg_right a0 T0.le
    norm_num at q1 ⊢; linarith only [q1, c1, J1]
  have z1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 * a := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 209 ≤ 2 ^ 1070)) ?_
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by norm_num))
  have z0 : (0 : ℝ) < 1 / 2 ^ 1070 := by positivity
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 200 → |z| ≤ 2 ^ (1023 : ℤ) := fun z h => h.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f1, v1⟩ : Fin64 (cN 1) ∧ val (cN 1) = 1 := by have := cN_spec (n := 1) (by norm_num); exact_mod_cast this
  obtain ⟨fG, G1, G2⟩ := hG
  -- `V = 1 - T1`
  have k1 : |val (cN 1) - val T1 - T| ≤ e := by
    rw [v1, show 1 - val T1 - T = -(val T1 - (1 - T)) by ring, abs_neg]; exact hT
  have V0 : |1 - val T1| ≤ T + e := by
    have := abs_sub_abs_le_abs_sub (1 - val T1) T
    rw [v1] at k1; rw [abs_of_pos T0] at this; linarith only [this, k1]
  have fV := sub_fin f1 fT (big _ (by rw [v1]; refine V0.trans ?_; norm_num at Tb e1 ⊢; linarith only [Tb, e1]))
  have rV := roff (z := val (cN 1) - val T1) (y := 1 - val T1) (e := 0) (by rw [v1]; simp)
  rw [← sub_val fV, add_zero, zero_add] at rV
  set V := cN 1 - T1 with hV
  set u := T + e with hu
  have u0 : 0 < u := by linarith only [T0, e0]
  have V1 : |val V| ≤ u * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1070 := by
    have := abs_sub_abs_le_abs_sub (val V) (1 - val T1)
    norm_num at rV V0 ⊢; linarith only [this, rV, V0]
  have V2 : |val V| ≤ 2 * u + 1 / 2 ^ 40 := by
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    norm_num at V1 z1 ⊢; linarith only [V1, z1, a1, u0]
  -- `P = V·G`
  have G3 : |val G| ≤ 10 * a := by
    have := abs_sub_abs_le_abs_sub (val G) g
    norm_num at G2; linarith only [this, G1, G2, ap]
  have p1 : |val V * val G| ≤ (2 * u + 1 / 2 ^ 40) * (10 * a) := by
    rw [abs_mul]; exact mul_le_mul V2 G3 (abs_nonneg _) (by positivity)
  have ua := mul_pos u0 ap
  have uT : u ≤ 2 ^ 157 := by rw [hu]; norm_num at Tb e1 ⊢; linarith only [Tb, e1]
  have uaT : u * a ≤ u := mul_le_of_le_one_right u0.le a1
  have p1' : |val V * val G| ≤ 20 * (u * a) + a / 2 ^ 36 := p1.trans (by norm_num; linarith only [ap])
  have fP := mul_fin fV fG (big _ (p1'.trans (by norm_num at uT ⊢; linarith only [uT, uaT, a1])))
  have rP := roff (z := val V * val G) (y := val V * val G) (e := 0) (by simp)
  rw [← mul_val fP, add_zero, zero_add] at rP
  -- the errors of the product
  have d1 : |(val V - (1 - val T1)) * g| ≤ a / 2 ^ 49 * u + a / 2 ^ 50 := by
    rw [abs_mul]
    refine (mul_le_mul rV G1 (abs_nonneg _) (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_right V0 (by positivity : 0 ≤ 9 * a)
    have w := mul_le_mul_of_nonneg_right (z1.trans (mul_le_of_le_one_right (by positivity) a1)) (by positivity : 0 ≤ 9 * a)
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    norm_num at this w ⊢; linarith only [this, w, ua, ap]
  have d2 : |val V * (val G - g)| ≤ a * u * (9 / 10 / 2 ^ 40) + a / 2 ^ 50 := by
    rw [abs_mul]
    refine (mul_le_mul V1 G2 (abs_nonneg _) (by positivity)).trans ?_
    have w := mul_le_mul_of_nonneg_right (z1.trans (mul_le_of_le_one_right (by positivity) a1)) (by positivity : 0 ≤ 9 * a)
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    norm_num at w ⊢; linarith only [w, ua, ap]
  have d3 : |val (V * G) - (1 - val T1) * g| ≤ a * u * (1 / 2 ^ 40) + a / 2 ^ 47 := by
    have s1 := abs_add_le (val (V * G) - val V * val G) ((val V - (1 - val T1)) * g + val V * (val G - g))
    have s2 := abs_add_le ((val V - (1 - val T1)) * g) (val V * (val G - g))
    rw [show val (V * G) - val V * val G + ((val V - (1 - val T1)) * g + val V * (val G - g)) = val (V * G) - (1 - val T1) * g by ring] at s1
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    generalize |(val V - (1 - val T1)) * g| = q1 at *
    generalize |val V * (val G - g)| = q2 at *
    generalize |val V * val G| = q3 at *
    norm_num at d1 d2 rP z1 ⊢; linarith only [s1, s2, d1, d2, rP, z1, p1', ua, ap]
  -- the sum
  have Jt : |T * (1 + g)| ≤ 1 := by
    have := abs_le.1 hJ
    norm_num at this
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, J0, J1]
  have g1 : |val T1 - val (V * G) - (1 - T * (1 + g))| ≤ e * |1 + g| + (a * u * (1 / 2 ^ 40) + a / 2 ^ 47) := by
    rw [show val T1 - val (V * G) - (1 - T * (1 + g)) = (val T1 - (1 - T)) * (1 + g) - (val (V * G) - (1 - val T1) * g) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ d3)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hT (abs_nonneg _)
  -- against `J`
  have key : e * |1 + g| + (a * u * (1 / 2 ^ 40) + a / 2 ^ 47) ≤ 26 / 2 ^ 30 * J := by
    rcases le_or_gt T (1 / 4) with h | h
    · have j := c3 h
      have g2 : |1 + g| ≤ 10 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [G1, a1])
      have aT1 : a * T ≤ 1 / 4 := (mul_le_mul a1 h T0.le (by norm_num)).trans (by norm_num)
      have e2 : e ≤ 15 / 2 ^ 40 := by rw [he]; norm_num; linarith only [aT1, qa, a1, s1]
      have e3 := mul_le_mul e2 g2 (abs_nonneg _) (by positivity)
      have u1 : u ≤ 1 := by rw [hu]; norm_num at e2; linarith only [e2, h]
      have au : a * u ≤ 1 := (mul_le_mul a1 u1 u0.le (by norm_num)).trans (by norm_num)
      norm_num at e3 ⊢; linarith only [e3, au, a1, j]
    · have g2 : |1 + g| ≤ 4 := by
        rw [abs_mul, abs_of_pos T0] at Jt
        have := mul_le_mul_of_nonneg_right h.le (abs_nonneg (1 + g)); linarith only [this, Jt]
      have aJ : a ≤ 404 * J := by have := mul_le_mul_of_nonneg_left h.le ap.le; linarith only [this, c1]
      have abJ : a / b ≤ 100 * J := by
        rw [div_le_iff₀ b0]; have := mul_le_mul_of_nonneg_left h.le ap.le; linarith only [this, c2]
      have e2 : e ≤ 5746 / 2 ^ 40 * J := by rw [he]; norm_num; linarith only [c1, qa, aJ, abJ, sb, J0]
      have e3 := mul_le_mul e2 g2 (abs_nonneg _) (by positivity)
      have u1 : u ≤ 2 * T := by rw [hu]; norm_num at e1; linarith only [e1, h]
      have au := mul_le_mul_of_nonneg_left u1 ap.le
      norm_num at e3 ⊢; linarith only [e3, au, c1, aJ, J0]
  have g3 : |val T1 - val (V * G) - J| ≤ 301 / 10 / 2 ^ 30 * J := by
    have := abs_sub_le (val T1 - val (V * G)) (1 - T * (1 + g)) J
    rw [abs_sub_comm (1 - T * (1 + g)) J] at this
    norm_num at hJ key g1 ⊢; linarith only [this, hJ, key, g1, J0]
  have fR := sub_fin fT fP (big _ (by
    have := abs_sub_abs_le_abs_sub (val T1 - val (V * G)) J
    rw [abs_of_nonneg J0] at this
    norm_num at g3 ⊢; linarith only [this, g3, J1]))
  refine ⟨fR, ?_⟩
  have rR := roff g3
  rw [← sub_val fR, abs_of_nonneg J0] at rR
  have aJ : a ≤ 500 * J := by
    rcases le_or_gt T (1 / 4) with h | h
    · linarith only [c3 h, a1]
    · have := mul_le_mul_of_nonneg_left h.le ap.le; linarith only [this, c1, J0]
  generalize (1 : ℝ) / 2 ^ 1070 = η' at *
  norm_num at rR z1 ⊢; linarith only [rR, z1, aJ, J0]

/-- **`1 - I_x(a, b)` by the small form.** -/
theorem smF_near {K : Ker} (hK : KerOK K) {A B X : Binary64} {a b x : ℝ} (hA : Nr 0 A a) (hB : Fin64 B ∧ val B = b) (hX : Nr 1 X x)
    (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a < 1) (b0 : 1 / 2 ^ 149 ≤ b) (b1 : b ≤ 2 ^ 128) (x0 : 1 / 2 ^ 149 ≤ x) (hx : x ≤ 1025 / 2048)
    (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    Fin64 (smF K A B X) ∧ |val (smF K A B X) - (1 - betainc a b x)| ≤ 31 / 2 ^ 30 * (1 - betainc a b x) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have xa := mul_pos xp ap
  have h1 : x < 1 := by linarith only [hx]
  have T0 : 0 < tT a b x := div_pos (Real.rpow_pos_of_pos xp a) (mul_pos ap (ProbabilityTheory.beta_pos ap bp))
  have G := gsF_near hA hB hX a0 a1.le bp x0 hx (by linarith only [hr, xa, xp])
  have J0 : 0 ≤ 1 - betainc a b x := by linarith only [betainc_le_one ap bp xp.le h1.le]
  have J1 : 1 - betainc a b x ≤ 1 := by linarith only [betainc_nonneg ap bp xp.le h1.le]
  have hJ := small_near ap a1 bp xp hx hr
  rw [show a * ib a b x 26 = 1 + (a * ib a b x 26 - 1) by ring] at hJ
  have c1 := co_T ap a1 bp xp hx hr
  have c2 := co_Tb ap bp xp hx hr
  have fin : ∀ {R BB : Binary64} {B' ρ : ℝ}, Nr 1 BB B' → 8 ≤ B' → B' ≤ 2 ^ 129 → x * B' ≤ 7 → Nr 40 R ρ → 0 ≤ ρ → ρ ≤ 2 ^ 160 →
      ρ ≤ 8 * (a / b) + 7 * a → tT a B' x / (1 + ρ) = tT a b x →
      Fin64 (t1F K A (mF A X BB) R - (cN 1 - t1F K A (mF A X BB) R) * gsF A B X) ∧
        |val (t1F K A (mF A X BB) R - (cN 1 - t1F K A (mF A X BB) R) * gsF A B X) - (1 - betainc a b x)| ≤ 31 / 2 ^ 30 * (1 - betainc a b x) := by
    intro R BB B' ρ hBB B8 B9 xB hR r0 r1 r2 hT
    obtain ⟨m, fM, kM, bM, eM⟩ := mF_near hA hX hBB a0 a1.le x0 B8 B9 xB
    obtain ⟨f, k⟩ := t1_near hK hA a0 a1.le fM kM bM eM hR r0 r1
    rw [← tT_eq ap (by linarith only [B8]) xp, hT] at k
    have rp : 0 < 1 + ρ := by linarith only [r0]
    exact sm_comb a0 a1.le bp f k (div_nonneg ap.le rp.le) (div_le_self ap.le (by linarith only [r0])) (div_nonneg r0 rp.le)
      (by rw [div_le_one rp]; linarith only []) ((div_le_self r0 (by linarith only [r0])).trans r2) G T0 J0 J1 hJ c1 c2 (co_quarter ap bp xp hx)
  have nB : Nr 0 B b := by have := Nr.exact hB.1 (by rw [hB.2]; exact bp.le) 0; rwa [hB.2] at this
  obtain ⟨f8, v8⟩ : Fin64 (cN 8) ∧ val (cN 8) = 8 := by have := cN_spec (n := 8) (by norm_num); exact_mod_cast this
  have n8 : Nr 0 (cN 8) 8 := by have := Nr.exact f8 (by rw [v8]; norm_num) 0; rwa [v8] at this
  have L := lt_iff hB.1 f8
  rw [hB.2, v8] at L
  unfold smF
  by_cases h : b < 8
  · have P := rhF_near hA nB a0 a1.le b0 h.le 7 le_rfl
    have e := tT_shift ap bp xp 8
    have ρ1 := rhoP_one ap bp 8
    simp only [L.2 h, decide_true, ite_true]
    refine fin (B' := b + 8) (Nr.add nB n8 (mid_of (n := 5) (by norm_num) (by norm_num; linarith only [bp]) (by norm_num; linarith only [h])) (by norm_num))
      (by linarith only [bp]) (by norm_num; linarith only [h]) (by linarith only [hr, hx, xa]) (P.1.mono (by norm_num) le_rfl) P.2.pos.le P.2.2
      (by linarith only [rhoP_le ap a1.le bp]) ?_
    rw [add_sub_cancel, div_eq_iff (by linarith only [ρ1])]
    norm_num at e ⊢; exact e.symm
  · have h' : ¬ B < cN 8 := fun k => h (L.1 k)
    have n0 : Nr 40 (cN 0) 0 := by have := cN_nr (n := 0) (by norm_num) 40; simpa using this
    simp only [h', decide_false, Bool.false_eq_true, ite_false]
    exact fin (B' := b) (nB.mono (by norm_num) le_rfl) (not_lt.1 h) (b1.trans (by norm_num)) (by linarith only [hr, xa, xp]) n0 le_rfl (by positivity)
      (by positivity) (by rw [add_zero, div_one])

end Mathri.Special.BetaincReg.F32
