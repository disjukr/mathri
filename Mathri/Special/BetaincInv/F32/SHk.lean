/-
`hKF`: `θ - 1` for `θ = p·Π_{i<8} (1 + a/(b+i))` (`p` alone if `b ≥ 8`), with an error that has the factor `|θ - 1| + a` (`hK_near`), and the
logarithm of `θ` over `a` less the rest of the exponent, `K` (`kF_near`).
-/
module

public import Mathri.Special.BetaincInv.F32.SNum
public import Mathri.Special.BetaincInv.F32.SP7
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincInv.F32.SMr
import Mathri.Special.BetaincInv.F32.SLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- `θ`. -/
noncomputable def thK (a b p : ℝ) : ℝ := if b < 8 then p * rhoP a b 8 else p

private theorem fin160 {z : ℝ} (h : |z| ≤ 2 ^ 200) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- A product of two approximations, rounded. -/
private theorem mulE {X Y : Binary64} {x y c d ζ : ℝ} (fX : Fin64 X) (fY : Fin64 Y) (hx : |val X - x| ≤ c / 2 ^ 52 * |x| + ζ) (hy : |val Y - y| ≤ d / 2 ^ 52 * |y|)
    (c0 : 0 ≤ c) (d0 : 0 ≤ d) (cd : c + d ≤ 64) (z0 : 1 / 2 ^ 1000 ≤ ζ) (z1 : ζ * (|y| + 1) ≤ 1) (hs : |x| * |y| ≤ 2 ^ 180) :
    Fin64 (X * Y) ∧ |val (X * Y) - x * y| ≤ (c + d + 3 / 4) / 2 ^ 52 * |x * y| + 2 * ζ * (|y| + 1) := by
  have x0 := abs_nonneg x
  have y0 := abs_nonneg y
  have ζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) z0
  have xy := mul_nonneg x0 y0
  have ζy := mul_nonneg ζ0.le y0
  have k : |val X * val Y - x * y| ≤ (c + d + 1 / 8) / 2 ^ 52 * |x * y| + 3 / 2 * ζ * (|y| + 1) := by
    have e : val X * val Y - x * y = (val X - x) * (val Y - y) + (val X - x) * y + x * (val Y - y) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have m1 := mul_le_mul hx hy (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right hx y0
    have m3 := mul_le_mul_of_nonneg_left hy x0
    have m4 : (c / 2 ^ 52 * |x| + ζ) * (d / 2 ^ 52 * |y|) ≤ 1 / 8 / 2 ^ 52 * (|x| * |y|) + 1 / 4 * (ζ * |y|) := by
      have q1 : c * d ≤ 64 * 64 := mul_le_mul (by linarith only [cd, d0]) (by linarith only [cd, c0]) d0 (by norm_num)
      have q2 := mul_le_mul_of_nonneg_right q1 xy
      have q3 := mul_le_mul_of_nonneg_right (by linarith only [cd, c0] : d ≤ 64) ζy
      norm_num at q2 q3 ⊢; linarith only [q2, q3, xy, ζy]
    linarith only [m1, m2, m3, m4, ζy, ζ0]
  have s := abs_sub_abs_le_abs_sub (val X * val Y) (x * y)
  have m := abs_mul x y
  have b1 : |val X * val Y| ≤ 2 ^ 182 := by
    have q := mul_le_mul_of_nonneg_right cd xy
    rw [m, abs_mul] at s
    rw [m] at k
    rw [abs_mul]
    norm_num at k hs ⊢; linarith only [k, s, hs, z1, q, xy]
  have f := mul_fin fX fY (fin160 (b1.trans (by norm_num)))
  refine ⟨f, ?_⟩
  rw [mul_val f]
  have r := roundAt_err (val X * val Y)
  have η1 : η ≤ 1 / 4 * (1 / 2 ^ 1000) := by norm_num [η]
  rw [show u = 1 / 2 ^ 53 by norm_num [u]] at r
  have t := abs_sub_le (Model.roundAt fmt (val X * val Y)) (val X * val Y) (x * y)
  have q := mul_le_mul_of_nonneg_right cd (abs_nonneg (x * y))
  have ζy' : 0 ≤ ζ * |y| := ζy
  generalize η = g at *
  generalize (1 : ℝ) / 2 ^ 1000 = z' at *
  have xy' := abs_nonneg (x * y)
  generalize |x * y| = w at *
  generalize |val X * val Y| = w' at *
  norm_num at k r ⊢; linarith only [k, r, s, t, q, η1, z0, ζy', ζ0, xy']

/-- A rounded sum. -/
private theorem addE {X Y : Binary64} {x y s d : ℝ} (fX : Fin64 X) (fY : Fin64 Y) (h : |val X + val Y - (x + y)| ≤ d) (hs : |x + y| ≤ s) (d1 : d ≤ s + 1) (s1 : s ≤ 2 ^ 180) :
    Fin64 (X + Y) ∧ |val (X + Y) - (x + y)| ≤ d + 1 / 2 ^ 53 * (s + d) + 1 / 2 ^ 1000 := by
  have t := abs_sub_abs_le_abs_sub (val X + val Y) (x + y)
  have f := add_fin fX fY (fin160 (by norm_num at s1 ⊢; linarith only [t, h, hs, d1, s1]))
  refine ⟨f, ?_⟩
  rw [add_val f]
  have r := roundAt_err (val X + val Y)
  have η1 : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  rw [show u = 1 / 2 ^ 53 by norm_num [u]] at r
  have k := abs_sub_le (Model.roundAt fmt (val X + val Y)) (val X + val Y) (x + y)
  linarith only [k, r, h, η1, t, hs]

variable {A B V W : Binary64} {a b p : ℝ}

theorem lt8_iff (hB : Fin64 B ∧ val B = b) : B < cN 8 ↔ b < 8 := by
  obtain ⟨f8, v8⟩ := cN_val (n := 8) (by norm_num)
  have c := lt_iff hB.1 f8
  rw [hB.2, v8] at c; push_cast at c; exact c

/-- The two parts and what they add up to: real numbers. -/
private theorem sumE {e ρ : ℝ} (r0 : 0 ≤ ρ) : |e| + ρ + |e| * ρ ≤ |e + (ρ + e * ρ)| + 2 * ρ := by
  rcases le_total 0 e with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by positivity)]; linarith only [r0]
  · rw [abs_of_nonpos h0]
    have := neg_le_abs (e + (ρ + e * ρ)); linarith only [this]

private theorem hK_lo (h : PIn V W p) (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (ga : G24 a) (gb : G24 b)
    (a0 : 1 / 2 ^ 149 ≤ a) (a2 : a ≤ 2) (b0 : 1 / 2 ^ 149 ≤ b) (b8 : b < 8) :
    Fin64 (hKF A B V W) ∧ |val (hKF A B V W) - (p * rhoP a b 8 - 1)| ≤ 45 / 2 ^ 52 * |p * rhoP a b 8 - 1| + 1665 / 2 ^ 52 * a := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  have p0 := h.p0
  have p1 := h.p1
  obtain ⟨fN, eN⟩ := nn_near h hA hB ga gb ap (a2.trans (by norm_num)) bp b8.le
  obtain ⟨fR, -, eR⟩ := r6_near hA hB a0 a2 bp b8
  obtain ⟨r0, r1⟩ := rho7_bd ap.le a2 bp.le
  set ρ := rho7 a b with hρ
  have nB : Nr 0 B b := by have := Nr.exact hB.1 (by rw [hB.2]; exact bp.le) 0; rwa [hB.2] at this
  have n1 : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
  have i0 : 0 < 1 / b := by positivity
  have i1 : 1 / b ≤ 2 ^ 149 := by rw [div_le_iff₀ bp]; have := mul_le_mul_of_nonneg_left b0 (by positivity : (0 : ℝ) ≤ 2 ^ 149); norm_num at this ⊢; exact this
  have I := n1.div nB bp (mid_of (n := 200) (by norm_num) (by rw [le_div_iff₀ bp]; norm_num; linarith only [b8]) (i1.trans (by norm_num))) (by norm_num)
  have eI := I.2.2
  push_cast at eI
  set e := (p * a - (1 - p) * b) * (1 / b) with he
  have ee : p * rhoP a b 8 - 1 = e + (ρ + e * ρ) := by rw [rhoP8, he, ← hρ]; field_simp; ring
  have n8 : |p * a - (1 - p) * b| ≤ 8 := by
    have q1 := mul_le_mul p1.le a2 ap.le zero_le_one
    have q2 := mul_le_mul (by linarith only [p0] : 1 - p ≤ 1) b8.le bp.le zero_le_one
    have q3 := mul_pos p0 ap
    have q4 := mul_pos (by linarith only [p1] : 0 < 1 - p) bp
    rw [abs_le]; constructor <;> linarith only [q1, q2, q3, q4]
  have aI := abs_of_pos i0
  have eb : |e| ≤ 2 ^ 152 := by
    rw [he, abs_mul, aI]; exact (mul_le_mul n8 i1 i0.le (by norm_num)).trans (by norm_num)
  have w1 : (1 : ℝ) / 2 ^ 1000 * (2 ^ 149 + 1) ≤ 1 / 2 ^ 850 := by norm_num
  have w2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 990 := by norm_num
  have w3 : (1 : ℝ) / 2 ^ 850 ≤ 1 / 2 ^ 149 * (1 / 2 ^ 600) := by norm_num
  have w4 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 100 := by norm_num
  have w5 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 850 := by norm_num
  have w6 : (1 : ℝ) / 2 ^ 850 ≤ 1 / 2 ^ 100 := by norm_num
  have z1 : 1 / 2 ^ 1000 * (|1 / b| + 1) ≤ 1 / 2 ^ 850 := by
    rw [aI]; exact (mul_le_mul_of_nonneg_left (by linarith only [i1] : 1 / b + 1 ≤ 2 ^ 149 + 1) (by positivity)).trans w1
  obtain ⟨fE, eE⟩ := mulE (c := 2) (d := 1) (ζ := 1 / 2 ^ 1000) fN I.1 eN (by rw [aI]; convert eI using 2) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (z1.trans (by linarith only [w6, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)])) (by
      rw [aI]; exact (mul_le_mul n8 i1 i0.le (by norm_num)).trans (by norm_num))
  rw [← he] at eE
  have aρ := abs_of_nonneg r0
  have r35 : ρ ≤ 35 := by linarith only [r1, a2]
  -- `E` in short
  have w0 : (0 : ℝ) < 1 / 2 ^ 850 := by positivity
  set Z : ℝ := 1 / 2 ^ 850 with hZ
  have eE' : |val (nnF A B V W * (cN 1 / B)) - e| ≤ 4 / 2 ^ 52 * |e| + 2 * Z := by
    have := abs_nonneg e; norm_num at eE z1 ⊢; linarith only [eE, z1, this]
  have eR' : |val (r6F A B) - ρ| ≤ 36 / 2 ^ 52 * |ρ| := by rw [aρ]; exact eR
  have Z1 : Z ≤ 1 / 2 ^ 100 := w6
  obtain ⟨fM, eM⟩ := mulE (c := 4) (d := 36) (ζ := 2 * Z) fE fR eE' eR' (by norm_num) (by norm_num) (by norm_num) (by linarith only [w5, w0]) (by
      rw [aρ]
      refine (mul_le_mul (by linarith only [Z1] : 2 * Z ≤ 2 * (1 / 2 ^ 100)) (by linarith only [r35] : ρ + 1 ≤ 36) (by positivity) (by positivity)).trans (by norm_num)) (by
      rw [aρ]; exact (mul_le_mul eb r35 r0 (by positivity)).trans (by norm_num))
  rw [aρ] at eM eR'
  have e0 := abs_nonneg e
  have er0 := mul_nonneg e0 r0
  have meρ : |e * ρ| = |e| * ρ := by rw [abs_mul, aρ]
  rw [meρ] at eM
  have Zρ := mul_le_mul_of_nonneg_left r35 w0.le
  have eρ35 : |e| * ρ ≤ 2 ^ 152 * 35 := mul_le_mul eb r35 r0 (by positivity)
  clear_value Z
  obtain ⟨fS, eS⟩ := addE (x := ρ) (y := e * ρ) (s := ρ + |e| * ρ) (d := 41 / 2 ^ 52 * (ρ + |e| * ρ) + 150 * Z) fR fM (by
      rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans ?_
      norm_num at eR' eM ⊢; linarith only [eR', eM, r0, er0, Zρ, w0])
    ((abs_add_le _ _).trans (by rw [aρ, meρ])) (by norm_num at Z1 ⊢; linarith only [r0, er0, Z1]) (by norm_num at eρ35 ⊢; linarith only [r35, eρ35])
  obtain ⟨fH, eH⟩ := addE (x := e) (y := ρ + e * ρ) (s := |e| + ρ + |e| * ρ) (d := 42 / 2 ^ 52 * (|e| + ρ + |e| * ρ) + 160 * Z) fE fS (by
      rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans ?_
      norm_num at eE' eS w5 ⊢; linarith only [eE', eS, r0, er0, e0, w0, w5])
    ((abs_add_le _ _).trans (by have := abs_add_le ρ (e * ρ); rw [aρ, meρ] at this; linarith only [this]))
    (by norm_num at Z1 ⊢; linarith only [r0, er0, e0, Z1]) (by norm_num at eρ35 eb ⊢; linarith only [r35, eρ35, eb])
  have eq : hKF A B V W = nnF A B V W * (cN 1 / B) + (r6F A B + nnF A B V W * (cN 1 / B) * r6F A B) := by
    rw [hKF, ite_eq_left ((lt8_iff hB).2 b8)]
  rw [eq, ee]
  refine ⟨fH, eH.trans ?_⟩
  have S := sumE (e := e) r0
  have Za : Z ≤ a * (1 / 2 ^ 100) := w3.trans (mul_le_mul a0 w4 (by positivity) ap.le)
  generalize |e + (ρ + e * ρ)| = t at *
  generalize |e| * ρ = eρ at *
  norm_num at w5 Za ⊢; linarith only [S, r1, Za, w5, r0, er0, e0, w0, ap]

private theorem hK_hi (h : PIn V W p) (hB : Fin64 B ∧ val B = b) (a0 : 1 / 2 ^ 149 ≤ a) (b8 : 8 ≤ b) :
    Fin64 (hKF A B V W) ∧ |val (hKF A B V W) - (p - 1)| ≤ 45 / 2 ^ 52 * |p - 1| + 1665 / 2 ^ 52 * a := by
  have c : ¬ B < cN 8 := fun g => absurd ((lt8_iff hB).1 g) (not_lt.2 b8)
  have p0 := h.p0
  have p1 := h.p1
  obtain ⟨f0, v0⟩ := cN_val (n := 0) (by norm_num)
  rw [Nat.cast_zero] at v0
  have fN := neg_fin h.fW
  have vN := val_neg h.fW
  have r0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  have fM := mul_fin fN f0 (fin160 (by rw [v0, mul_zero, abs_zero]; positivity))
  have vM : val (-W * cN 0) = 0 := by rw [mul_val fM, v0, mul_zero, r0]
  have fS := add_fin f0 fM (fin160 (by rw [v0, vM, add_zero, abs_zero]; positivity))
  have vS : val (cN 0 + -W * cN 0) = 0 := by rw [add_val fS, v0, vM, add_zero, r0]
  have eW : |val W - (1 - p)| ≤ 1 / 2 ^ 53 * (1 - p) + 1 / 2 ^ 1000 := by
    rcases h.h with ⟨-, -, w⟩ | ⟨w, -, -⟩
    · have := roundAt_err (1 - p)
      have η1 : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
      rw [← w, show u = 1 / 2 ^ 53 by norm_num [u], abs_of_pos (by linarith only [p1] : 0 < 1 - p)] at this
      linarith only [this, η1]
    · rw [w, sub_self, abs_zero]; have : 0 < 1 - p := by linarith only [p1]
      positivity
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 149 * (1 / 2 ^ 800) := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 100 := by norm_num
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have za := t0.trans (mul_le_mul a0 t1 (by positivity) ap.le)
  have z1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have fH := add_fin fN fS (fin160 (by
    rw [vN, vS, add_zero, abs_neg]
    have := abs_sub_abs_le_abs_sub (val W) (1 - p)
    rw [abs_of_pos (by linarith only [p1] : 0 < 1 - p)] at this
    norm_num at eW z1 ⊢; linarith only [this, eW, z1, p0]))
  have eq : hKF A B V W = -W + (cN 0 + -W * cN 0) := by rw [hKF, r6F, ite_eq_right c, ite_eq_right c]
  rw [eq]
  refine ⟨fH, ?_⟩
  rw [add_val fH, vN, vS, add_zero, ← vN, roundAt_of_onGrid (onGrid_val fN), vN, show -val W - (p - 1) = -(val W - (1 - p)) by ring, abs_neg,
    show p - 1 = -(1 - p) by ring, abs_neg, abs_of_pos (by linarith only [p1] : 0 < 1 - p)]
  norm_num at eW za ⊢; linarith only [eW, za, p1, ap]

/-- **`θ - 1`.** -/
theorem hK_near (h : PIn V W p) (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (ga : G24 a) (gb : G24 b)
    (a0 : 1 / 2 ^ 149 ≤ a) (a2 : a ≤ 2) (b0 : 1 / 2 ^ 149 ≤ b) :
    Fin64 (hKF A B V W) ∧ |val (hKF A B V W) - (thK a b p - 1)| ≤ 45 / 2 ^ 52 * |thK a b p - 1| + 1665 / 2 ^ 52 * a := by
  unfold thK
  rcases lt_or_ge b 8 with c | c
  · rw [ite_eq_left c]; exact hK_lo h hA hB ga gb a0 a2 b0 c
  · rw [ite_eq_right (not_lt.2 c)]; exact hK_hi h hB a0 c

/-- `θ` as a product. -/
theorem thP_near (h : PIn V W p) (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (a0 : 1 / 2 ^ 149 ≤ a) (a2 : a ≤ 2) (b0 : 1 / 2 ^ 149 ≤ b) :
    Nr 43 (V * (if B < cN 8 then cN 1 + A * (cN 1 / B) else cN 1) * (cN 1 + r6F A B)) (thK a b p) ∧ 1 / 2 ^ 149 ≤ thK a b p ∧ thK a b p ≤ 2 ^ 160 := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  have p0 := h.p0
  have p1 := h.p1
  have pl := h.lo.1
  have hV : Nr 1 V p := by
    refine ⟨h.fV, (abs_of_pos p0).le, ?_⟩
    rcases h.h with ⟨v, -, -⟩ | ⟨-, -, v⟩
    · rw [v, sub_self, abs_zero]; positivity
    · have := roundAt_err p
      have t0 : η ≤ 1 / 2 ^ 149 * (1 / 2 ^ 100) := by norm_num [η]
      have t1 := mul_le_mul_of_nonneg_right pl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
      rw [← v, show u = 1 / 2 ^ 53 by norm_num [u], abs_of_pos p0] at this
      push_cast; norm_num at this t0 t1 ⊢; linarith only [this, t0, t1, p0]
  have n1 : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
  have nA : Nr 0 A a := by have := Nr.exact hA.1 (by rw [hA.2]; exact ap.le) 0; rwa [hA.2] at this
  have nB : Nr 0 B b := by have := Nr.exact hB.1 (by rw [hB.2]; exact bp.le) 0; rwa [hB.2] at this
  have md : ∀ {z : ℝ}, 1 / 2 ^ 149 ≤ z → z ≤ 2 ^ 160 → Mid z := fun g1 g2 =>
    mid_of (n := 200) (by norm_num) (le_trans (by norm_num) g1) (g2.trans (by norm_num))
  unfold thK
  rcases lt_or_ge b 8 with c | c
  · rw [ite_eq_left c, ite_eq_left ((lt8_iff hB).2 c), rhoP8]
    obtain ⟨r0, r1⟩ := rho7_bd ap.le a2 bp.le
    have i0 : 0 < 1 / b := by positivity
    have i1 : 1 / b ≤ 2 ^ 149 := by rw [div_le_iff₀ bp]; have := mul_le_mul_of_nonneg_left b0 (by positivity : (0 : ℝ) ≤ 2 ^ 149); norm_num at this ⊢; exact this
    have i2 : 1 / 8 ≤ 1 / b := one_div_le_one_div_of_le bp c.le
    have I := n1.div nB bp (md (le_trans (by norm_num) i2) (i1.trans (by norm_num))) (by norm_num)
    have q0 : 0 < a * (1 / b) := by positivity
    have q1 : a * (1 / b) ≤ 2 ^ 150 := (mul_le_mul a2 i1 i0.le (by norm_num)).trans (by norm_num)
    have q2 : 1 / 2 ^ 152 ≤ a * (1 / b) := le_trans (by norm_num) (mul_le_mul a0 i2 (by norm_num) ap.le)
    have M := nA.mul I (mid_of (n := 200) (by norm_num) (le_trans (by norm_num) q2) (q1.trans (by norm_num))) (by norm_num)
    have T := Nr.add (n1.mono (m := 2) (by norm_num) le_rfl) M (md (le_trans (by norm_num) (by linarith only [q0] : 1 ≤ 1 + a * (1 / b)))
      (by norm_num at q1 ⊢; linarith only [q1])) (by norm_num)
    have g1 : 1 ≤ 1 + a * (1 / b) := by linarith only [q0]
    have g2 : 1 + a * (1 / b) ≤ 2 ^ 151 := by norm_num at q1 ⊢; linarith only [q1]
    have P1 := hV.mul T (md (pl.trans (le_mul_of_one_le_right p0.le g1)) ((mul_le_mul p1.le g2 (by linarith only [g1]) zero_le_one).trans (by norm_num))) (by norm_num)
    have R := Nr.add (n1.mono (m := 36) (by norm_num) le_rfl) (r6_near hA hB a0 a2 bp c) (md (le_trans (by norm_num) (by linarith only [r0] : 1 ≤ 1 + rho7 a b))
      (by norm_num; linarith only [r1, a2])) (by norm_num)
    have g3 : 1 / 2 ^ 149 ≤ p * (1 + a * (1 / b)) * (1 + rho7 a b) := (pl.trans (le_mul_of_one_le_right p0.le g1)).trans (le_mul_of_one_le_right (by positivity) (by linarith only [r0]))
    have g4 : p * (1 + a * (1 / b)) * (1 + rho7 a b) ≤ 2 ^ 160 :=
      (mul_le_mul (mul_le_mul p1.le g2 (by linarith only [g1]) zero_le_one) (by linarith only [r1, a2] : 1 + rho7 a b ≤ 36) (by linarith only [r0]) (by positivity)).trans (by norm_num)
    have P2 := P1.mul R (md g3 g4) (by norm_num)
    rw [show p * ((1 + a / b) * (1 + rho7 a b)) = p * (1 + a * (1 / b)) * (1 + rho7 a b) by ring]
    exact ⟨P2, g3, g4⟩
  · have cc : ¬ B < cN 8 := fun g => absurd ((lt8_iff hB).1 g) (not_lt.2 c)
    rw [ite_eq_right (not_lt.2 c), ite_eq_right cc, r6F, ite_eq_right cc]
    have n0 : Fin64 (cN 1 + cN 0) ∧ val (cN 1 + cN 0) = 1 := by
      obtain ⟨f0, v0⟩ := cN_val (n := 0) (by norm_num)
      obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
      rw [Nat.cast_zero] at v0
      rw [Nat.cast_one] at v1
      have f := add_fin f1 f0 (fin160 (by rw [v0, v1]; norm_num))
      exact ⟨f, by rw [add_val f, v0, v1, add_zero, ← v1, roundAt_of_onGrid (onGrid_val f1)]⟩
    have N0 : Nr 0 (cN 1 + cN 0) 1 := by have := Nr.exact n0.1 (by rw [n0.2]; norm_num) 0; rwa [n0.2] at this
    have g4 : p ≤ 2 ^ 160 := p1.le.trans (one_le_pow₀ (by norm_num))
    have P1 := hV.mul n1 (by rw [mul_one]; exact md pl g4) (by norm_num)
    rw [mul_one] at P1
    have P2 := P1.mul N0 (by rw [mul_one]; exact md pl g4) (by norm_num)
    rw [mul_one] at P2
    exact ⟨P2.mono (by norm_num) le_rfl, pl, g4⟩

end Mathri.Special.BetaincInv.F32
