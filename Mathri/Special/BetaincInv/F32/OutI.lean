/-
The last operations of the inverse: from the step `d` in `log(x/(1-x))` to the two numbers `x` and `1 - x` in binary32 (`out_ok`).
-/
module

public import Mathri.Special.BetaincInv.F32.Sc
public import Mathri.Special.BetaincInv.Real
public import Mathri.Special.BetaincReg.F32.Out
import Mathri.Special.GammaInc.LoopsErr
import Mathri.Special.F64.CallD
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open Mathri.Special.BetaincReg.F32

namespace Em
def eH : ℕ := 0x3fe0000000000000
def e6 : ℕ := 0x3fc5555555555555
def e24 : ℕ := 0x3fa5555555555555
def e120 : ℕ := 0x3f81111111111111
end Em
open Em

/-- `exp(d) - 1`. -/
def emF (d : Binary64) : Binary64 :=
  d + d * d * ((f64w eH + d * f64w e6) + d * d * (f64w e24 + d * f64w e120))

/-- `1 + z·(exp(d) - 1)`. -/
def denF (Z d : Binary64) : Binary64 := cN 1 + Z * emF d

namespace Em
private abbrev d : Ex := .v 0
private def emE : Ex :=
  .add d (.mul (.mul d d) (.add (.add (.c eH (1 / 2) 0) (.mul d (.c e6 (1 / 6) 0))) (.mul (.mul d d) (.add (.c e24 (1 / 24) 0) (.mul d (.c e120 (1 / 120) 0))))))
private def env : ℕ → Bn
  | 0 => ⟨0, 3 / 64, 0⟩
  | _ => ⟨0, 1, 1⟩
private def rF (d : Binary64) : ℕ → Binary64
  | 0 => d
  | _ => f64w 0
private noncomputable def rR (d : ℝ) : ℕ → ℝ
  | 0 => d
  | _ => 0
end Em

theorem exp_trunc {t : ℝ} (h : |t| ≤ 3 / 64) :
    |Real.exp t - 1 - (t + t * t * ((1 / 2 + t * (1 / 6)) + t * t * (1 / 24 + t * (1 / 120))))| ≤ 5 / 8 / 2 ^ 35 := by
  have b := Real.exp_bound (h.trans (by norm_num)) (n := 6) (by norm_num)
  have p := pow_le_pow_left₀ (abs_nonneg t) h 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
  norm_num at b p ⊢
  have e : Real.exp t - 1 - (t + t * t * (1 / 2 + t * (1 / 6) + t * t * (1 / 24 + t * (1 / 120)))) =
      Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) := by ring
  rw [e]
  refine b.trans ?_
  linarith only [p]

theorem em_near {d : Binary64} (f : Fin64 d) (h : |val d| ≤ 3 / 64) :
    Fin64 (emF d) ∧ |val (emF d) - (Real.exp (val d) - 1)| ≤ 1 / 2 ^ 35 := by
  have S : Scale 1 1 := ⟨by norm_num, by norm_num, le_refl _⟩
  have hv : ∀ i, ScB 1 (Em.env i) (Em.rF d i) (Em.rR (val d) i) := fun i => match i with
    | 0 => ⟨f, by change |val d| ≤ ((3 / 64 : ℚ) : ℝ) * 1 ^ (0 : ℤ); push_cast; norm_num; exact h, by change |val d - val d| ≤ _; simp [Em.env]⟩
    | _ + 1 => by
      obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      refine ⟨f, by change |(0 : ℝ)| ≤ _; simp [Em.env], ?_⟩
      change |val (ExecFloat.Binary.ofNatBits 0 : Binary64) - 0| ≤ _
      rw [v]; simp [Em.env]
  obtain ⟨a, -, c⟩ := Ex.near S hv Em.emE (k := 0) (B := 1) (e := 1 / 2 ^ 50) (by decide +kernel)
  have e2 : Em.emE.R (Em.rR (val d)) = val d + val d * val d * ((1 / 2 + val d * (1 / 6)) + val d * val d * (1 / 24 + val d * (1 / 120))) := by
    simp only [Em.emE, Ex.R, Em.rR]; push_cast; ring
  rw [e2] at c
  refine ⟨a, ?_⟩
  change |val (emF d) - _| ≤ ((1 / 2 ^ 50 : ℚ) : ℝ) * 1 ^ (0 : ℤ) at c
  push_cast at c
  have t := exp_trunc h
  have s := abs_sub_le (val (emF d)) (val d + val d * val d * ((1 / 2 + val d * (1 / 6)) + val d * val d * (1 / 24 + val d * (1 / 120)))) (Real.exp (val d) - 1)
  have t' := abs_sub_comm (Real.exp (val d) - 1) (val d + val d * val d * ((1 / 2 + val d * (1 / 6)) + val d * val d * (1 / 24 + val d * (1 / 120))))
  rw [← t'] at s
  norm_num at c t ⊢; linarith only [s, c, t]

/-- Moving the step by `e` moves both numbers by a factor within `exp e` of 1. -/
theorem mv_move {x d t e : ℝ} (x0 : 0 < x) (x1 : x < 1) (h : |t - d| ≤ e) :
    |mv x d - mv x t| ≤ (Real.exp e - 1) * mv x t ∧ |1 - mv x d - (1 - mv x t)| ≤ (Real.exp e - 1) * (1 - mv x t) := by
  have y0 : 0 < 1 - x := by linarith only [x1]
  have key : ∀ {y z p q r : ℝ}, 0 < y → 0 < z → 0 < p → 0 < q → 1 ≤ r → p ≤ r * q → q ≤ r * p →
      |y / (z + y * p) - y / (z + y * q)| ≤ (r - 1) * (y / (z + y * q)) ∧ |y * p / (z + y * p) - y * q / (z + y * q)| ≤ (r - 1) * (y * q / (z + y * q)) := by
    intro y z p q r y0 z0 p0 q0 r1 h1 h2
    have P : 0 < z + y * p := by positivity
    have Q : 0 < z + y * q := by positivity
    have r0 : 0 ≤ r - 1 := by linarith only [r1]
    have k1 : |q - p| ≤ (r - 1) * p := by
      rw [abs_le]; refine ⟨?_, by linarith only [h2]⟩
      have := mul_le_mul_of_nonneg_left h2 r0
      have a := mul_nonneg r0 p0.le
      have b := mul_nonneg r0 a
      rcases le_or_gt p q with c | c
      · linarith only [c, a]
      · have := mul_le_mul_of_nonneg_left c.le r0; linarith only [h1, this]
    constructor
    · rw [show y / (z + y * p) - y / (z + y * q) = y / (z + y * q) * (y * (q - p) / (z + y * p)) by field_simp; ring, abs_mul, abs_of_pos (div_pos y0 Q), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (div_pos y0 Q).le
      rw [abs_div, abs_of_pos P, div_le_iff₀ P, abs_mul, abs_of_pos y0]
      have := mul_le_mul_of_nonneg_left k1 y0.le
      have := mul_nonneg r0 z0.le
      linarith only [‹y * |q - p| ≤ _›, this]
    · rw [show y * p / (z + y * p) - y * q / (z + y * q) = y * q / (z + y * q) * (z * (p - q) / (q * (z + y * p))) by field_simp; ring, abs_mul,
        abs_of_pos (div_pos (mul_pos y0 q0) Q), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (div_pos (mul_pos y0 q0) Q).le
      rw [abs_div, abs_of_pos (mul_pos q0 P), div_le_iff₀ (mul_pos q0 P), abs_mul, abs_of_pos z0]
      have k2 : |p - q| ≤ (r - 1) * q := by
        rw [abs_le]; refine ⟨?_, by linarith only [h1]⟩
        rcases le_or_gt q p with c | c
        · have := mul_nonneg r0 q0.le; linarith only [c, this]
        · have := mul_le_mul_of_nonneg_left c.le r0; linarith only [h2, this]
      have a := mul_le_mul_of_nonneg_left k2 z0.le
      have b := mul_nonneg (mul_nonneg r0 q0.le) (mul_pos y0 p0).le
      linarith only [a, b]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e0 : 0 ≤ e := (abs_nonneg _).trans h
  have r1 : 1 ≤ Real.exp e := Real.one_le_exp e0
  have hd := Real.exp_pos d
  have ht := Real.exp_pos t
  have a1 : Real.exp d ≤ Real.exp e * Real.exp t := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [h1])
  have a2 : Real.exp t ≤ Real.exp e * Real.exp d := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [h2])
  obtain ⟨-, k⟩ := key x0 y0 hd ht r1 a1 a2
  refine ⟨k, ?_⟩
  -- the other one, with the inverse of the exponential
  have c : ∀ s, 1 - mv x s = (1 - x) / (1 - x + x * Real.exp s) := fun s => by
    have := mv_den x0 x1 s
    unfold mv; field_simp; ring
  rw [c, c]
  have P := mv_den x0 x1 d
  have Q := mv_den x0 x1 t
  rw [show (1 - x) / (1 - x + x * Real.exp d) - (1 - x) / (1 - x + x * Real.exp t) =
    (1 - x) / (1 - x + x * Real.exp t) * (x * (Real.exp t - Real.exp d) / (1 - x + x * Real.exp d)) by field_simp; ring, abs_mul, abs_of_pos (div_pos y0 Q), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (div_pos y0 Q).le
  rw [abs_div, abs_of_pos P, div_le_iff₀ P, abs_mul, abs_of_pos x0]
  have r0 : 0 ≤ Real.exp e - 1 := by linarith only [r1]
  have k3 : |Real.exp t - Real.exp d| ≤ (Real.exp e - 1) * Real.exp d := by
    rw [abs_le]; refine ⟨?_, by linarith only [a2]⟩
    rcases le_or_gt (Real.exp d) (Real.exp t) with c | c
    · have := mul_nonneg r0 hd.le; linarith only [c, this]
    · have := mul_le_mul_of_nonneg_left c.le r0; linarith only [a1, this]
  have a := mul_le_mul_of_nonneg_left k3 x0.le
  have b := mul_nonneg r0 y0.le
  linarith only [a, b]

/-- **The last operations.** -/
theorem out_ok {Z W d : Binary64} {x t : ℝ} (hZ : Nr 4 Z x) (hW : Nr 4 W (1 - x)) (x0 : 1 / 2 ^ 150 ≤ x) (y0 : 1 / 2 ^ 150 ≤ 1 - x) (fd : Fin64 d)
    (hd : |val d| ≤ 3 / 64) (ht : |t - val d| ≤ 19 / 10 / 2 ^ 26) :
    Ulp1 (rndF (Z * (cN 1 + emF d) / denF Z d)) (mv x t) ∧ Ulp1 (rndF (W / denF Z d)) (1 - mv x t) := by
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have yp : 0 < 1 - x := lt_of_lt_of_le (by positivity) y0
  obtain ⟨fe, he⟩ := em_near fd hd
  obtain ⟨M1, M2⟩ := mv_move xp (by linarith only [yp]) ht
  obtain ⟨f1, v1⟩ := cN_spec (n := 1) (by norm_num)
  push_cast at v1
  have E1 := (Real.abs_exp_sub_one_le (hd.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hm : mv x (val d) = x * Real.exp (val d) / (1 + x * (Real.exp (val d) - 1)) := by unfold mv; congr 1; ring
  have hm' : 1 - mv x (val d) = (1 - x) / (1 + x * (Real.exp (val d) - 1)) := by
    have := (mv_den xp (by linarith only [yp]) (val d)).ne'
    rw [show 1 + x * (Real.exp (val d) - 1) = 1 - x + x * Real.exp (val d) by ring]
    unfold mv; field_simp; ring
  obtain ⟨E2, E3⟩ := abs_le.1 E1
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have B : ∀ {y : ℝ}, |y| ≤ 4 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans
    (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have mp := mv_pos xp (by linarith only [yp]) t
  have mq := mv_lt xp (by linarith only [yp]) t
  generalize Real.exp (val d) = E at *
  -- `exp d`
  have O : Nr (2 ^ 18) (cN 1 + emF d) E := by
    have b : |val (cN 1) + val (emF d)| ≤ 2 := by
      rw [v1]; norm_num at e1 e2 E2 E3; rw [abs_le]; constructor <;> linarith only [e1, e2, E2, E3]
    have f := add_fin f1 fe (B (b.trans (by norm_num)))
    have r := (rn64 (val (cN 1) + val (emF d))).trans (add_le_add (mul_le_mul_of_nonneg_left b (by positivity)) sm)
    rw [← add_val f, v1] at r
    refine ⟨f, by rw [abs_of_nonneg (by norm_num at E2; linarith only [E2])], ?_⟩
    have := abs_sub_le (val (cN 1 + emF d)) (1 + val (emF d)) E
    rw [show 1 + val (emF d) - E = val (emF d) - (E - 1) by ring] at this
    norm_num at r he E2 ⊢; linarith only [this, r, he, E2]
  -- the denominator
  obtain ⟨fZ, -, kZ⟩ := hZ
  have xE : |x * (E - 1)| ≤ 3 / 32 := by
    rw [abs_mul, abs_of_pos xp]; norm_num at E1 ⊢
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [yp])).trans E1
  obtain ⟨xE1, xE2⟩ := abs_le.1 xE
  have D0 : 0 < 1 + x * (E - 1) := by linarith only [xE1]
  have S : Nr (2 ^ 18) (denF Z d) (1 + x * (E - 1)) := by
    have k : |val Z * val (emF d) - x * (E - 1)| ≤ 1 / 2 ^ 35 + 1 / 2 ^ 50 := by
      rw [show val Z * val (emF d) - x * (E - 1) = (val Z - x) * val (emF d) + x * (val (emF d) - (E - 1)) by ring]
      have a : |val (emF d)| ≤ 1 := by norm_num at e1 e2 E2 E3; rw [abs_le]; constructor <;> linarith only [e1, e2, E2, E3]
      have k1 : |(val Z - x) * val (emF d)| ≤ 1 / 2 ^ 50 := by
        rw [abs_mul]; refine (mul_le_of_le_one_right (abs_nonneg _) a).trans (kZ.trans ?_); norm_num; linarith only [yp]
      have k2 : |x * (val (emF d) - (E - 1))| ≤ 1 / 2 ^ 35 := by
        rw [abs_mul, abs_of_pos xp]; exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [yp])).trans he
      linarith only [abs_add_le ((val Z - x) * val (emF d)) (x * (val (emF d) - (E - 1))), k1, k2]
    obtain ⟨k1, k2⟩ := abs_le.1 k
    have b : |val Z * val (emF d)| ≤ 1 := by norm_num at k1 k2; rw [abs_le]; constructor <;> linarith only [k1, k2, xE1, xE2]
    have f := mul_fin fZ fe (B (b.trans (by norm_num)))
    have r := (rn64 (val Z * val (emF d))).trans (add_le_add (mul_le_mul_of_nonneg_left b (by positivity)) sm)
    rw [← mul_val f] at r
    obtain ⟨r1, r2⟩ := abs_le.1 r
    have b' : |val (cN 1) + val (Z * emF d)| ≤ 2 := by
      rw [v1]; norm_num at k1 k2 r1 r2; rw [abs_le]; constructor <;> linarith only [k1, k2, xE1, xE2, r1, r2]
    have f' := add_fin f1 f (B (b'.trans (by norm_num)))
    have r' := (rn64 (val (cN 1) + val (Z * emF d))).trans (add_le_add (mul_le_mul_of_nonneg_left b' (by positivity)) sm)
    rw [← add_val f', v1] at r'
    refine ⟨f', by rw [abs_of_pos D0], ?_⟩
    obtain ⟨s1, s2⟩ := abs_le.1 r'
    change |val (cN 1 + Z * emF d) - _| ≤ _
    norm_num at k1 k2 r1 r2 s1 s2 ⊢
    rw [abs_le]; constructor <;> linarith only [k1, k2, r1, r2, s1, s2, xE1]
  have hZ : Nr 4 Z x := ⟨fZ, (abs_of_pos xp).le, kZ⟩
  have E0 : 9 / 10 ≤ E := by norm_num at E2; linarith only [E2]
  have E4 : E ≤ 11 / 10 := by norm_num at E3; linarith only [E3]
  have lo : ∀ {y : ℝ}, 1 / 2 ^ 150 ≤ y → 1 / 2 ^ 152 ≤ y * E := fun {y} h => by
    have := mul_le_mul h E0 (by norm_num) (le_trans (by positivity) h); refine le_trans ?_ this; norm_num
  have dv : ∀ {y : ℝ}, 1 / 2 ^ 152 ≤ y → y ≤ 2 → Mid (y / (1 + x * (E - 1))) := fun {y} h h' => by
    refine mid_of (n := 153) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ D0]; norm_num at h ⊢; linarith only [h, xE2]
    · rw [div_le_iff₀ D0]; norm_num; linarith only [h', xE1]
  have xE3 : x * E ≤ 2 := by have := mul_le_mul_of_nonneg_left E4 xp.le; linarith only [this, yp]
  have P := hZ.mul O (mid_of (n := 152) (by norm_num) (lo x0) (xE3.trans (by norm_num))) (by norm_num)
  have Q1 := P.div S D0 (dv (lo x0) xE3) (by norm_num)
  have Q2 := hW.div S D0 (dv (le_trans (by norm_num) y0) (by linarith only [xp])) (by norm_num)
  rw [← hm] at Q1
  rw [← hm'] at Q2
  -- the step's error
  have ex : Real.exp (19 / 10 / 2 ^ 26) - 1 ≤ 1901 / 1000 / 2 ^ 26 := by
    have := Real.add_one_le_exp (-(19 / 10 / 2 ^ 26))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at this
    norm_num at this ⊢; linarith only [this]
  have fin : ∀ {y m m' : ℝ} {n : ℕ}, (n : ℝ) ≤ 2 ^ 20 → 0 < m' → |y - m| ≤ n / 2 ^ 52 * m → |m - m'| ≤ (Real.exp (19 / 10 / 2 ^ 26) - 1) * m' →
      |y - m'| ≤ 31 / 2 ^ 30 * m' + 1 / 2 ^ 156 := fun {y m m' n} hn h0 h1 h2 => by
    have a := h2.trans (mul_le_mul_of_nonneg_right ex h0.le)
    have b := (abs_le.1 a).2
    have m0 : 0 ≤ m := by have := (abs_le.1 a).1; norm_num at this; linarith only [this, h0]
    have c := mul_le_mul_of_nonneg_right hn m0
    have t := abs_sub_le y m m'
    have z : (0 : ℝ) < 1 / 2 ^ 156 := by positivity
    generalize (1 : ℝ) / 2 ^ 156 = z' at *
    have h1' : |y - m| ≤ (n * m) / 2 ^ 52 := h1.trans (le_of_eq (by ring))
    norm_num at a b c h1' ⊢; linarith only [a, b, c, h1', t, z, h0]
  exact ⟨rnd31 Q1.1 mp.le mq.le (fin (by norm_num) mp Q1.2.2 M1),
    rnd31 Q2.1 (by linarith only [mq]) (by linarith only [mp]) (fin (by norm_num) (by linarith only [mq]) Q2.2.2 M2)⟩

end Mathri.Special.BetaincInv.F32
