/-
The term `(2/π)·log(x/2)·J_n` of `Y_n` for small `x`, from the pair of the logarithm and that of the kernel of `J_n` (`term_ok`), and the last sum
(`ysum_ok`).
-/
module

public import Mathri.Special.BesselN.F64.SmallYR
public import Mathri.Special.F64.LnPair
import Mathri.Special.RelEntr.F64.LnAll
import Mathri.F64.TwoSum
import Mathri.Special.F64.RootScale
import Mathri.Real.Log2
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Log2 Mathri.Special.F64 Mathri.Special.BesselN Mathri.Special FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

private theorem mo {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 1000) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 1000 := by
  have f := mul_fin fa fb (h.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  exact ⟨f, by rw [mul_val f]; exact rerr _⟩

private theorem ao {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 1000) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 1000 := by
  have f := add_fin fa fb (h.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  exact ⟨f, by rw [add_val f]; exact rerr _⟩

/-- `x/2`, or `2^-31` for a tiny `x`, where the term is negligible. -/
def xhV (x : Binary64) : Binary64 := if x < word 0x3e10000000000000 then word 0x3e00000000000000 else x * word 0x3fe0000000000000

/-- `(2/π)·log(x/2)·J`. -/
def clV (b : Bool) (W : L64Words) (x : Binary64) (J : Binary64 × Binary64) : Binary64 :=
  word 0x3fe45f306dc9c883 * ((lnPair b W (xhV x)).1 + (lnPair b W (xhV x)).2) * (J.1 + J.2)

private theorem two_pi : Fin64 (word 0x3fe45f306dc9c883) ∧ |val (word 0x3fe45f306dc9c883) - 2 / Real.pi| ≤ 4 / 5 / 2 ^ 53 * (2 / Real.pi) := by
  have k := of_decodes (w := 0x3fe45f306dc9c883) (q := 5734161139222659 / 2 ^ 53) (by decide +kernel)
  refine ⟨k.1, ?_⟩
  have v : val (word 0x3fe45f306dc9c883) = 5734161139222659 / 2 ^ 53 := by have := k.2; push_cast at this; exact this
  obtain ⟨p0, p1⟩ := Mathri.Real.pi_mem96
  have pp := Real.pi_pos
  rw [v, show (5734161139222659 : ℝ) / 2 ^ 53 - 2 / Real.pi = (5734161139222659 / 2 ^ 53 * Real.pi - 2) / Real.pi by field_simp, abs_div, abs_of_pos pp,
    show (4 : ℝ) / 5 / 2 ^ 53 * (2 / Real.pi) = 4 / 5 / 2 ^ 53 * 2 / Real.pi by ring]
  refine div_le_div_of_nonneg_right ?_ pp.le
  rw [abs_le]
  norm_num at p0 p1 ⊢
  constructor <;> linarith only [p0, p1]

/-- The factor of the logarithm and the product, `P = (2/π)·|l|`, `S = X·g`, `R` the unit of the error of `J`. -/
private theorem prod_err {d l' j L1 l p : ℝ} {P S R : ℝ} (hd : |d - p| ≤ 4 / 5 / 2 ^ 53 * p) (p0 : 0 ≤ p) (p1 : p ≤ 13 / 20) (hl : |l| ≤ 22) (h1 : |L1 - l| ≤ 118 / 2 ^ 69 * |l|)
    (h2 : |l' - L1| ≤ 1 / 2 ^ 53 * |L1| + 1 / 2 ^ 1000) (hP : P = p * |l|) (S0 : 0 ≤ S) (S1 : S ≤ 2 ^ 20) (R0 : 0 ≤ R) (R1 : R ≤ 2 ^ 30)
    {m J1 : ℝ} (h3 : |m - d * l'| ≤ 1 / 2 ^ 53 * |d * l'| + 1 / 2 ^ 1000) (h4 : |J1 - S| ≤ 985 / 1000 / 2 ^ 53 * R) (h5 : |j - J1| ≤ 1 / 2 ^ 53 * |J1| + 1 / 2 ^ 1000) :
    |m| ≤ 16 ∧ |m * j - p * l * S| ≤ 1 / 2 ^ 53 * (P * (390 / 100 * S + 99 / 100 * R)) + 1 / 2 ^ 900 ∧ |m * j| ≤ P * S + 1 / 2 ^ 53 * (P * (390 / 100 * S + 99 / 100 * R)) + 1 / 2 ^ 900 := by
  have l0 := abs_nonneg l
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have P1 : P ≤ 15 := by rw [hP]; exact (mul_le_mul p1 hl l0 (by norm_num)).trans (by norm_num)
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 990 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 900 = 2 ^ 90 * (1 / 2 ^ 990) := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3⟩ := T
  have δ0 : (0 : ℝ) < 1 / 2 ^ 990 := by positivity
  rw [T3]
  have h2 := h2.trans (add_le_add_right T1 _)
  have h3 := h3.trans (add_le_add_right T1 _)
  have h5 := h5.trans (add_le_add_right T1 _)
  generalize (1 : ℝ) / 2 ^ 990 = δ at *
  have a1 : |L1| ≤ |l| + 118 / 2 ^ 69 * |l| := by have := abs_sub_abs_le_abs_sub L1 l; linarith only [this, h1]
  have a2 : |l' - l| ≤ 101 / 100 / 2 ^ 53 * |l| + δ := (abs_sub_le _ L1 _).trans (by linarith only [h1, h2, a1, l0])
  have a3 : |d| ≤ 101 / 100 * p := by have := abs_sub_abs_le_abs_sub d p; rw [abs_of_nonneg p0] at this; linarith only [this, hd, p0]
  have b1 : |d * (l' - l)| ≤ 101 / 100 * p * (101 / 100 / 2 ^ 53 * |l| + δ) := mul_le' a3 a2
  have b2 : |(d - p) * l| ≤ 4 / 5 / 2 ^ 53 * p * |l| := mul_le' hd le_rfl
  have pδ : p * δ ≤ δ := mul_le_of_le_one_left δ0.le (p1.trans (by norm_num))
  have b3 : |d * l' - p * l| ≤ 183 / 100 / 2 ^ 53 * P + 2 * δ := by
    rw [show d * l' - p * l = d * (l' - l) + (d - p) * l by ring]
    refine (tri2 b1 b2).trans ?_
    have : 0 ≤ p * |l| := by positivity
    rw [hP]
    linarith only [pδ, δ0, this]
  have b4 : |p * l| = P := by rw [hP, abs_mul, abs_of_nonneg p0]
  have b5 : |d * l'| ≤ P + 183 / 100 / 2 ^ 53 * P + 2 * δ := by have := abs_sub_abs_le_abs_sub (d * l') (p * l); rw [b4] at this; linarith only [this, b3]
  have m1 : |m - p * l| ≤ 284 / 100 / 2 ^ 53 * P + 4 * δ := (abs_sub_le _ (d * l') _).trans (by linarith only [h3, b3, b5, P0, δ0])
  have m2 : |m| ≤ P + 284 / 100 / 2 ^ 53 * P + 4 * δ := by have := abs_sub_abs_le_abs_sub m (p * l); rw [b4] at this; linarith only [this, m1]
  have c1 : |J1| ≤ S + 985 / 1000 / 2 ^ 53 * R := by have := abs_sub_abs_le_abs_sub J1 S; rw [abs_of_nonneg S0] at this; linarith only [this, h4]
  have c2 : |j - S| ≤ 1 / 2 ^ 53 * S + 986 / 1000 / 2 ^ 53 * R + δ := (abs_sub_le _ J1 _).trans (by linarith only [h4, h5, c1, S0, R0])
  have e1 := mul_le' m2 c2
  have e2 : |(m - p * l) * S| ≤ (284 / 100 / 2 ^ 53 * P + 4 * δ) * S := mul_le' m1 (abs_of_nonneg S0).le
  have PS : 0 ≤ P * S := mul_nonneg P0 S0
  have PR : 0 ≤ P * R := mul_nonneg P0 R0
  have dS : δ * S ≤ δ * 2 ^ 20 := mul_le_mul_of_nonneg_left S1 δ0.le
  have dR : δ * R ≤ δ * 2 ^ 30 := mul_le_mul_of_nonneg_left R1 δ0.le
  have dP : δ * P ≤ δ * 15 := mul_le_mul_of_nonneg_left P1 δ0.le
  have dd : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left (T2.trans (by norm_num)) δ0.le
  have key : |m * j - p * l * S| ≤ 1 / 2 ^ 53 * (P * (390 / 100 * S + 99 / 100 * R)) + 2 ^ 90 * δ := by
    rw [show m * j - p * l * S = m * (j - S) + (m - p * l) * S by ring]
    refine (tri2 e1 e2).trans ?_
    ring_nf at dS dR dP dd ⊢
    linarith only [PS, PR, dS, dR, dP, dd, δ0]
  refine ⟨?_, key, ?_⟩
  · have : δ ≤ 1 / 100 := T2.trans (by norm_num)
    linarith only [m2, P1, P0, this]
  · have := abs_sub_abs_le_abs_sub (m * j) (p * l * S)
    rw [abs_mul (p * l), b4, abs_of_nonneg S0] at this
    linarith only [this, key]

/-- The last product and the scaling by `G = 2^(2·n·e)`. -/
private theorem scale_err {q z c r G P S R : ℝ} (hz : |z| = P * S) (h1 : |q - z| ≤ 1 / 2 ^ 53 * (P * (390 / 100 * S + 99 / 100 * R)) + 1 / 2 ^ 900)
    (h2 : |c - q| ≤ 1 / 2 ^ 53 * |q| + 1 / 2 ^ 1000) (h3 : |r - c * G| ≤ 1 / 2 ^ 53 * |c * G| + 1 / 2 ^ 1000) (G0 : 0 ≤ G) (G1 : G ≤ 2 ^ 130)
    (PS : 0 ≤ P * S) (PR : 0 ≤ P * R) : |r - z * G| + 1 / 2 ^ 53 * |r| ≤ 1 / 2 ^ 53 * (G * P * (8 * S + R)) + 1 / 2 ^ 700 := by
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 ∧ (1 : ℝ) / 2 ^ 700 = 2 ^ 200 * (1 / 2 ^ 900) := by refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T3⟩ := T
  have τ0 : (0 : ℝ) < 1 / 2 ^ 900 := by positivity
  rw [T3]
  have h2 := h2.trans (add_le_add_right T1 _)
  have h3 := h3.trans (add_le_add_right T1 _)
  generalize (1 : ℝ) / 2 ^ 900 = τ at *
  have a1 : |q| ≤ P * S + 1 / 2 ^ 53 * (P * (390 / 100 * S + 99 / 100 * R)) + τ := by have := abs_sub_abs_le_abs_sub q z; rw [hz] at this; linarith only [this, h1]
  have a2 : |c - z| ≤ 1 / 2 ^ 53 * (491 / 100 * (P * S) + 995 / 1000 * (P * R)) + 3 * τ := (abs_sub_le _ q _).trans (by linarith only [h1, h2, a1, PS, PR, τ0])
  have a3 : |c| ≤ P * S + 1 / 2 ^ 53 * (491 / 100 * (P * S) + 995 / 1000 * (P * R)) + 3 * τ := by
    have := abs_sub_abs_le_abs_sub c z; rw [hz] at this; linarith only [this, a2]
  have b1 : |c * G - z * G| ≤ (1 / 2 ^ 53 * (491 / 100 * (P * S) + 995 / 1000 * (P * R)) + 3 * τ) * G := by
    rw [← sub_mul]; exact mul_le' a2 (abs_of_nonneg G0).le
  have b2 : |c * G| ≤ (P * S + 1 / 2 ^ 53 * (491 / 100 * (P * S) + 995 / 1000 * (P * R)) + 3 * τ) * G := mul_le' a3 (abs_of_nonneg G0).le
  have b3 := abs_sub_le r (c * G) (z * G)
  have b4 := abs_sub_abs_le_abs_sub r (c * G)
  have GS := mul_nonneg G0 PS
  have GR := mul_nonneg G0 PR
  have Gτ : G * τ ≤ 2 ^ 130 * τ := mul_le_mul_of_nonneg_right G1 τ0.le
  generalize |c * G - z * G| = v1 at *
  generalize |c * G| = v2 at *
  generalize |r - z * G| = v3 at *
  generalize |r - c * G| = v4 at *
  ring_nf at b1 b2 GS GR Gτ ⊢
  linarith only [b1, b2, b3, b4, h3, GS, GR, Gτ, τ0]

/-- `2^r` with `r = max(2·E, -1000)`. -/
def pV2 (e : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (e <<< 52).toNat

/-- **The term**: `X = t^n`, `G = 2^(2E)`, `x² = y`, `y^n = X²·G`. -/
theorem term_ok (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 32) {n : ℕ} (h2 : 2 ≤ n) {X g e : ℝ} (X1 : 1 ≤ X) (X2 : X ≤ 2 ^ 16) (g0 : 0 ≤ g) (e0 : 0 ≤ e) (eg : e ≤ 2 ^ 10 * g)
    {J : Binary64 × Binary64} (hJ : Pb J (X * g) (6 * X) (X / 2 ^ 49) (985 / 1000 * (1 / 2 ^ 53 * (X * e)))) {E : ℤ} (hE : E ≤ 62)
    (hn : (val x ^ 2) ^ n = X ^ 2 * 2 ^ (2 * E)) (hs : 1 / 2 ^ 30 ≤ val x → -1000 ≤ 2 * E) {p : Binary64} (fp : Fin64 p) (vp : val p = 2 ^ (max (2 * E) (-1000))) :
    let y := val x ^ 2
    let r := clV b W x J * p
    Fin64 r ∧ |val r| ≤ 2 ^ 200 ∧ Real.pi * X * (|val r - y ^ (n - 1) * (y * Real.log (y / 4) * g) / (Real.pi * X)| + 1 / 2 ^ 53 * |val r|) ≤
      1 / 2 ^ 53 * (y ^ (n - 1) * (|y * Real.log (y / 4)| * (8 * g + e))) + 1 / 2 ^ 58 := by
  intro y r
  have pp := Real.pi_pos
  have π3 : 3 < Real.pi := Real.pi_gt_three
  have π4 : Real.pi < 4 := by have := Real.pi_lt_d2; linarith only [this]
  have p0 : 0 ≤ 2 / Real.pi := by positivity
  have p1 : 2 / Real.pi ≤ 13 / 20 := by
    rw [div_le_iff₀ pp]
    have := Real.pi_gt_d2
    linarith only [this]
  -- the argument of the logarithm
  have k1 := of_decodes (w := 0x3e10000000000000) (q := 1 / 2 ^ 30) (by decide +kernel)
  have k2 := of_decodes (w := 0x3e00000000000000) (q := 1 / 2 ^ 31) (by decide +kernel)
  have k3 := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  have w1 : val (word 0x3e10000000000000) = 1 / 2 ^ 30 := by have := k1.2; push_cast at this; exact this
  have w2 : val (word 0x3e00000000000000) = 1 / 2 ^ 31 := by have := k2.2; push_cast at this; exact this
  have w3 : val (word 0x3fe0000000000000) = 1 / 2 := by have := k3.2; push_cast at this; exact this
  have hx : Fin64 (xhV x) ∧ 1 / 2 ^ 31 ≤ val (xhV x) ∧ val (xhV x) ≤ 16 ∧ (1 / 2 ^ 30 ≤ val x → val (xhV x) = val x / 2) := by
    unfold xhV
    split_ifs with c
    · have c' := (lt_iff fx k1.1).1 c
      rw [show val (ExecFloat.Binary.ofNatBits 0x3e10000000000000) = _ from w1] at c'
      exact ⟨k2.1, w2.ge, by rw [w2]; norm_num, fun h => absurd c' (not_lt.2 h)⟩
    · have c' := not_lt.1 (fun h => c ((lt_iff fx k1.1).2 h))
      rw [show val (ExecFloat.Binary.ofNatBits 0x3e10000000000000) = _ from w1] at c'
      obtain ⟨f, v⟩ := RootFaithful.scale_exact (m := -1) fx k3.1 (w3.trans (by norm_num)) (RootFaithful.onGrid_scale_down (onGrid_val fx) (k := -30)
        (by rw [abs_of_pos h0]; exact le_trans (by norm_num) c') (by norm_num)) (by
          rw [abs_of_pos (by positivity)]; exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by norm_num))
      have v : val (x * word 0x3fe0000000000000) = val x / 2 := v.trans (by norm_num; ring)
      exact ⟨f, by rw [v]; linarith only [c'], by rw [v]; linarith only [h1], fun _ => v⟩
  obtain ⟨fh, h31, h16, hh⟩ := hx
  have xp : 0 < val (xhV x) := lt_of_lt_of_le (by positivity) h31
  have L22 : |Real.log (val (xhV x))| ≤ 22 := by
    have l2 := Mathri.Real.log2_lt
    have a := Real.log_le_log (by positivity) h31
    have c := Real.log_le_log xp h16
    rw [show (1 : ℝ) / 2 ^ 31 = (2 ^ 31)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at a
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at c
    push_cast at a c
    rw [abs_le]; constructor <;> linarith only [a, c, l2]
  obtain ⟨f1, f2, e1, -⟩ := RelEntr.F64.lnPair_all b hI fh (le_trans (by norm_num) h31)
  set l := Real.log (val (xhV x)) with hl
  set L := lnPair b W (xhV x)
  have big : (2 : ℝ) ^ 100 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f3, e3⟩ := ao f1 f2 (by
    have := abs_sub_abs_le_abs_sub (val L.1 + val L.2) l
    linarith only [this, e1, L22, big])
  have a3 : |val (L.1 + L.2)| ≤ 23 := by
    have a := abs_sub_abs_le_abs_sub (val L.1 + val L.2) l
    have c := abs_sub_abs_le_abs_sub (val (L.1 + L.2)) (val L.1 + val L.2)
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
    linarith only [a, c, e1, e3, L22, this]
  obtain ⟨fd, hd⟩ := two_pi
  have d1 : |val (word 0x3fe45f306dc9c883)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (word 0x3fe45f306dc9c883)) (2 / Real.pi)
    rw [abs_of_nonneg p0] at this
    linarith only [this, hd, p1, p0]
  obtain ⟨f4, e4⟩ := mo fd f3 ((mul_le' d1 a3).trans (by linarith only [big]))
  have S0 : 0 ≤ X * g := by positivity
  have R0 : 0 ≤ X * e := by positivity
  have R1 : X * e ≤ 2 ^ 10 * (X * g) := by have := mul_le_mul_of_nonneg_left eg (by linarith only [X1] : 0 ≤ X); linarith only [this]
  have j1 := tri2 hJ.h hJ.l
  have Se : X * g ≤ 7 * X := by
    have := abs_sub_abs_le_abs_sub (X * g) (val J.1 + val J.2)
    rw [abs_sub_comm, abs_of_nonneg S0] at this
    linarith only [this, hJ.e, j1, R1, X1, S0]
  obtain ⟨f5, e5⟩ := ao hJ.fh hJ.fl (j1.trans (by linarith only [X2, big]))
  obtain ⟨m16, q1, q2⟩ := prod_err (P := 2 / Real.pi * |l|) hd p0 p1 L22 e1 e3 rfl S0 (Se.trans (by linarith only [X2])) R0 (R1.trans (by linarith only [Se, X2])) e4
    (by rw [show (985 : ℝ) / 1000 / 2 ^ 53 * (X * e) = 985 / 1000 * (1 / 2 ^ 53 * (X * e)) by ring]; exact hJ.e) e5
  set P := 2 / Real.pi * |l|
  set S := X * g
  set R := X * e
  set m := word 0x3fe45f306dc9c883 * (L.1 + L.2)
  have P0 : 0 ≤ P := by positivity
  have P1 : P ≤ 143 / 10 := (mul_le_mul p1 L22 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have PS : P * S ≤ 101 * X := (mul_le_mul P1 Se S0 (by norm_num)).trans (by linarith only [X1])
  have PR : P * R ≤ 2 ^ 17 * X := (mul_le_mul P1 (R1.trans (mul_le_mul_of_nonneg_left Se (by positivity))) R0 (by norm_num)).trans (by linarith only [X1])
  have t9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 100 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 ∧ (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 80 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨t9, t10, t7⟩ := t9
  have q3 : |val m * val (J.1 + J.2)| ≤ 102 * X := q2.trans (by linarith only [PS, PR, t9, X1])
  obtain ⟨f6, e6⟩ := mo f4 f5 (q3.trans (by linarith only [X2, big]))
  set c := m * (J.1 + J.2) with hc
  have c1 : |val c| ≤ 103 * X := by
    have := abs_sub_abs_le_abs_sub (val c) (val m * val (J.1 + J.2))
    linarith only [this, e6, q3, X1, t10, t7]
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 ^ (max (2 * E) (-1000)) := ⟨_, rfl⟩
  rw [← hG] at vp
  have G0 : 0 < G := by rw [hG]; positivity
  have G1 : G ≤ 2 ^ 130 := by rw [hG, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have cG : |val c * val p| ≤ 103 * X * G := by rw [vp]; exact mul_le' c1 (abs_of_nonneg G0.le).le
  have cG' : 103 * X * G ≤ 103 * 2 ^ 16 * 2 ^ 130 := mul_le_mul (mul_le_mul_of_nonneg_left X2 (by norm_num)) G1 G0.le (by positivity)
  obtain ⟨f7, e7⟩ := mo f6 fp ((cG.trans cG').trans (by norm_num))
  have hr : r = c * p := rfl
  rw [hr]
  have r1 : |val (c * p)| ≤ 104 * X * G + 1 / 2 ^ 1000 := by
    have := abs_sub_abs_le_abs_sub (val (c * p)) (val c * val p)
    have XG : 0 ≤ X * G := by positivity
    linarith only [this, e7, cG, XG]
  have πX : 0 < Real.pi * X := by positivity
  have πX1 : Real.pi * X ≤ 2 ^ 18 := (mul_le_mul π4.le X2 (by linarith only [X1]) (by norm_num)).trans (by norm_num)
  refine ⟨f7, ?_, ?_⟩
  · have : (104 : ℝ) / 103 * (103 * 2 ^ 16 * 2 ^ 130) + 1 / 100 ≤ 2 ^ 200 := by norm_num
    linarith only [r1, cG', this, t10, t7, show (1 : ℝ) / 2 ^ 80 ≤ 1 / 100 by norm_num]
  have y0 : 0 < y := by positivity
  have hy : y ^ (n - 1) * y = X ^ 2 * 2 ^ (2 * E) := by rw [← hn, ← pow_succ]; congr 1; omega
  have W0 : 0 ≤ y ^ (n - 1) := by positivity
  rcases le_or_gt (1 / 2 ^ 30) (val x) with q | q
  · have G2 : G = 2 ^ (2 * E) := by rw [hG, max_eq_left (hs q)]
    rw [vp] at e7
    have k := scale_err (P := P) (S := S) (R := R) (z := 2 / Real.pi * l * S) (by rw [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg S0]) q1 e6 e7 G0.le G1
      (by positivity) (by positivity)
    have ly : Real.log (y / 4) = 2 * l := by
      rw [hl, hh q, show y / 4 = (val x / 2) ^ 2 by simp only [y]; ring, Real.log_pow]; norm_num
    have e8 : y ^ (n - 1) * (y * Real.log (y / 4) * g) / (Real.pi * X) = 2 / Real.pi * l * S * G := by
      rw [ly, show y ^ (n - 1) * (y * (2 * l) * g) = y ^ (n - 1) * y * (2 * l * g) by ring, hy, G2]
      simp only [S]; field_simp
    have e9 : Real.pi * X * (G * P * (8 * S + R)) = y ^ (n - 1) * (|y * Real.log (y / 4)| * (8 * g + e)) := by
      rw [ly, abs_mul, abs_of_pos y0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        show y ^ (n - 1) * (y * (2 * |l|) * (8 * g + e)) = y ^ (n - 1) * y * (2 * |l| * (8 * g + e)) by ring, hy, G2]
      simp only [S, R, P]; field_simp
    rw [e8]
    have k' := mul_le_mul_of_nonneg_left k πX.le
    have t : Real.pi * X * (1 / 2 ^ 700) ≤ 2 ^ 18 * (1 / 2 ^ 80) := mul_le_mul πX1 t7 (by positivity) (by positivity)
    rw [← e9]
    linarith only [k', t]
  · -- both are negligible
    have y1 : y ≤ 1 / 2 ^ 60 := (pow_le_pow_left₀ h0.le q.le 2).trans (by norm_num)
    have W1 : y ^ (n - 1) ≤ 1 / 2 ^ 60 := by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      rw [show j + 2 - 1 = j + 1 by omega, pow_succ]
      have : y ^ j ≤ 1 := pow_le_one₀ y0.le (y1.trans (by norm_num))
      exact (mul_le_mul this y1 y0.le (by norm_num)).trans (by norm_num)
    have l1 := (ylog4_le y0).trans (add_le_add_left ((ylog_le y0).2 (y1.trans (by norm_num))) _)
    have l2 : |y * Real.log (y / 4)| ≤ 2 / 5 := l1.trans (by linarith only [y1])
    have g7 : g ≤ 7 := by
      refine le_of_mul_le_mul_left ?_ (by linarith only [X1] : 0 < X)
      linarith only [Se]
    have b1 : |y ^ (n - 1) * (y * Real.log (y / 4) * g)| ≤ 1 / 2 ^ 60 * (2 / 5 * 7) :=
      mul_le' ((abs_of_nonneg W0).le.trans W1) (mul_le' l2 ((abs_of_nonneg g0).le.trans g7))
    have b2 : Real.pi * X * |y ^ (n - 1) * (y * Real.log (y / 4) * g) / (Real.pi * X)| ≤ 1 / 2 ^ 60 * (2 / 5 * 7) := by
      rw [abs_div, abs_of_pos πX, mul_div_cancel₀ _ πX.ne']; exact b1
    have XX : X ^ 2 * G ≤ 1 / 2 ^ 80 := by
      rcases le_total (2 * E) (-1000) with o | o
      · rw [hG, max_eq_right o]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [X1]) X2 2) (by positivity)).trans (by norm_num)
      · rw [hG, max_eq_left o, ← hy]
        exact (mul_le_mul W1 y1 y0.le (by positivity)).trans (by norm_num)
    have b3 : Real.pi * X * |val (c * p)| ≤ 416 / 2 ^ 80 + 2 ^ 18 / 2 ^ 80 := by
      have a := mul_le_mul_of_nonneg_left r1 πX.le
      have a2 : Real.pi * X * (1 / 2 ^ 1000) ≤ 2 ^ 18 * (1 / 2 ^ 80) := mul_le_mul πX1 (t10.trans t7) (by positivity) (by positivity)
      have a3 : Real.pi * (X ^ 2 * G) ≤ 4 * (1 / 2 ^ 80) := mul_le_mul π4.le XX (by positivity) (by norm_num)
      linarith only [a, a2, a3]
    have b4 := mul_le_mul_of_nonneg_left (abs_sub (val (c * p)) (y ^ (n - 1) * (y * Real.log (y / 4) * g) / (Real.pi * X))) πX.le
    have b5 : 0 ≤ y ^ (n - 1) * (|y * Real.log (y / 4)| * (8 * g + e)) := by positivity
    have b6 : 0 ≤ Real.pi * X * |val (c * p)| := by positivity
    linarith only [b2, b3, b4, b5, b6]

end Mathri.Special.BesselN.F64
