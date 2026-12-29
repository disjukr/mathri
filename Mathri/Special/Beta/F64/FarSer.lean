/-
`b + (a - h)·log(a/(a + b))` for `ρ = b/a ≤ 5/256` and `h = 0` or `1/2` (docs/beta64.md), with FMA (`f`) or without (`tser`):

    bρ/2 - bρ²·F(ρ) + hρ·(1 - ρ/2 + ρ²·F(ρ)),   F(ρ) = (log(1 + ρ) - ρ + ρ²/2)/ρ³,

the leading term as a pair (`tser_ap`).
-/
module

public import Mathri.Special.Beta.F64.Ser
public import Mathri.Special.Beta.F64.Quo
public import Mathri.Special.F64.InvPair
import Mathri.Expm1.F64.Poly
import Mathri.F64.Exact
import Mathri.Real.ListPoly
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of `1/2` and `-1/2`. -/
def wH : ℕ := 0x3fe0000000000000
def wMH : ℕ := 0xbfe0000000000000

/-- `b/2·ρ - …` for `a = x`, `b = y`, `r = RN(y/x)`. -/
def tser (f : Bool) (h x y r : Binary64) : Binary64 × Binary64 :=
  let t := y * r
  let tl := mulE f y r t + y * (quoR f r y x / x)
  let F := serF f r
  let G := ma f (r * r) F (ma f r (d64 wMH) (d64 w1P))
  normP (t * d64 wH, tl * d64 wH + (r * G * h - t * r * F))

/-! ## Relative errors -/

/-- `x'` is within `ε·x` of `x`. -/
private def Rl (x' x ε : ℝ) : Prop := |x' - x| ≤ ε * x

private theorem Rl.mul {a' a b' b α β : ℝ} (h1 : Rl a' a α) (h2 : Rl b' b β) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    Rl (a' * b') (a * b) (α + β + α * β) := by
  unfold Rl at *
  rw [show a' * b' - a * b = (a' - a) * (b' - b) + a * (b' - b) + (a' - a) * b by ring]
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hα ha)
  have h4 := mul_le_mul_of_nonneg_left h2 ha
  have h5 := mul_le_mul_of_nonneg_right h1 hb
  rw [← abs_mul] at h3
  have e4 : |a * (b' - b)| = a * |b' - b| := by rw [abs_mul, abs_of_nonneg ha]
  have e5 : |(a' - a) * b| = |a' - a| * b := by rw [abs_mul, abs_of_nonneg hb]
  have j1 := abs_add_le ((a' - a) * (b' - b) + a * (b' - b)) ((a' - a) * b)
  have j2 := abs_add_le ((a' - a) * (b' - b)) (a * (b' - b))
  rw [e4] at j2; rw [e5] at j1
  refine (j1.trans (add_le_add (j2.trans (add_le_add h3 h4)) h5)).trans (le_of_eq (by ring))

private theorem Rl.mono {a' a α β : ℝ} (h : Rl a' a α) (h2 : α ≤ β) (ha : 0 ≤ a) : Rl a' a β :=
  h.trans (mul_le_mul_of_nonneg_right h2 ha)

/-- A product of two approximations, rounded. -/
private theorem rl_op {x y : Binary64} {a b α β : ℝ} (fx : Fin64 x) (fy : Fin64 y) (h1 : Rl (val x) a α) (h2 : Rl (val y) b β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα1 : α ≤ 1 / 2 ^ 40) (hβ1 : β ≤ 1 / 2 ^ 40)
    (h0 : 1 / 2 ^ 850 ≤ a * b) (hu : a * b ≤ 2 ^ 200) :
    Fin64 (x * y) ∧ Rl (val (x * y)) (a * b) (α + β + 1 / 2 ^ 53 + 1 / 2 ^ 78) := by
  have m := h1.mul h2 ha hb hα
  have hαβ : α * β ≤ 1 / 2 ^ 80 := (mul_le_mul hα1 hβ1 hβ (by positivity)).trans (by norm_num)
  have ab0 : 0 ≤ a * b := mul_nonneg ha hb
  have m' : |val x * val y - a * b| ≤ (α + β + 1 / 2 ^ 80) * (a * b) := m.mono (by linarith only [hαβ]) ab0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (a * b) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity))
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have sz := abs_le_of_sub m'
  rw [abs_of_nonneg ab0] at sz
  have k1 : (α + β + 1 / 2 ^ 80) * (a * b) ≤ 1 / 2 ^ 38 * (a * b) :=
    mul_le_mul_of_nonneg_right (le_trans (add_le_add_left (add_le_add hα1 hβ1) _) (by norm_num)) ab0
  have B : (2 : ℝ) ^ 201 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g, -, e⟩ := op_mul fx fy (by linarith only [sz, k1, hu, B, ab0])
  refine ⟨g, ?_⟩
  unfold Rl
  have := abs_add_le (val (x * y) - val x * val y) (val x * val y - a * b)
  rw [sub_add_sub_cancel] at this
  linarith only [this, e, m', sz, k1, t, ab0]

private theorem w1 : Fin64 (d64 w1P) ∧ val (d64 w1P) = 1 := by
  have := of_decodes (w := w1P) (q := 1) (by decide +kernel); push_cast at this; exact this
private theorem wh : Fin64 (d64 wH) ∧ val (d64 wH) = 1 / 2 := by
  have := of_decodes (w := wH) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this
private theorem wmh : Fin64 (d64 wMH) ∧ val (d64 wMH) = -1 / 2 := by
  have := of_decodes (w := wMH) (q := -1 / 2) (by decide +kernel); push_cast at this; exact this

/-! ## The series -/

theorem serL_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 128) : 327 / 1000 ≤ serL r ∧ serL r ≤ 1 / 3 := by
  have hw : |r| ≤ ((3 / 128 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have h := Mathri.Real.abs_pv_le hw [0, 1 / 5, -1 / 6, 1 / 7, -1 / 8, 1 / 9, -1 / 10, 1 / 11, -1 / 12]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 200 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  push_cast at h2
  have a := abs_le.1 h2
  have e : serL r = 1 / 3 - r / 4 + r * (0 + r * (1 / 5 + r * (-1 / 6 + r * (1 / 7 + r * (-1 / 8 + r * (1 / 9 + r * (-1 / 10 + r * (1 / 11 +
    r * (-1 / 12 + r * 0)))))))))  := by unfold serL; ring
  rw [e]
  have m1 := mul_le_mul_of_nonneg_left a.1 h0
  have m2 := mul_le_mul_of_nonneg_left a.2 h0
  constructor <;> linarith only [m1, m2, h0, h1]

theorem serL_move {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 3 / 128) (hy : 0 ≤ y) (hy1 : y ≤ 3 / 128) : |serL x - serL y| ≤ |x - y| / 2 := by
  have hd : ∀ q ∈ Set.Icc (0 : ℝ) (3 / 128), HasDerivWithinAt serL (-1 / 4 + q * (2 / 5 + q * (-3 / 6 + q * (4 / 7 + q * (-5 / 8 +
      q * (6 / 9 + q * (-7 / 10 + q * (8 / 11 + q * (-9 / 12))))))))) (Set.Icc (0 : ℝ) (3 / 128)) q := by
    intro q _
    refine HasDerivAt.hasDerivWithinAt ?_
    have e : serL = fun q => 1 / 3 * q ^ 0 + -1 / 4 * q ^ 1 + 1 / 5 * q ^ 2 + -1 / 6 * q ^ 3 + 1 / 7 * q ^ 4 + -1 / 8 * q ^ 5 +
        1 / 9 * q ^ 6 + -1 / 10 * q ^ 7 + 1 / 11 * q ^ 8 + -1 / 12 * q ^ 9 := by
      funext q; unfold serL; ring
    rw [e]
    have P : ∀ (c : ℝ) (n : ℕ), HasDerivAt (fun q => c * q ^ n) (c * (n * q ^ (n - 1))) q := fun c n => (hasDerivAt_pow n q).const_mul c
    have h := (((((((((P (1 / 3) 0).add (P (-1 / 4) 1)).add (P (1 / 5) 2)).add (P (-1 / 6) 3)).add (P (1 / 7) 4)).add
      (P (-1 / 8) 5)).add (P (1 / 9) 6)).add (P (-1 / 10) 7)).add (P (1 / 11) 8)).add (P (-1 / 12) 9)
    refine h.congr_deriv ?_
    push_cast; ring
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / 2) hd (fun q hq => by
      rw [Real.norm_eq_abs]
      have hw : |q| ≤ ((3 / 128 : ℚ) : ℝ) := by rw [abs_of_nonneg hq.1]; push_cast; exact hq.2
      have h := Mathri.Real.abs_pv_le hw [-1 / 4, 2 / 5, -3 / 6, 4 / 7, -5 / 8, 6 / 9, -7 / 10, 8 / 11, -9 / 12]
      have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2 : ℚ) by decide +kernel))
      simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
      push_cast at h2
      refine le_of_eq_of_le ?_ h2
      congr 1; ring)
    (convex_Icc _ _) ⟨hy, hy1⟩ ⟨hx, hx1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at m
  linarith only [m]

/-- **`tser`**, exact values. -/
theorem tser_real {X Y H : ℝ} (hX : 16 ≤ X) (hY : 0 < Y) (h1 : Y / X ≤ 3 / 128) (hH : 0 ≤ H) (hH1 : H ≤ 1 / 2) :
    |(Y / 2 * (Y / X) + (H * (Y / X * (1 - Y / X / 2 + Y / X * (Y / X) * serL (Y / X))) - Y * (Y / X) * (Y / X) * serL (Y / X))) -
      (Y + (X - H) * Real.log (X / (X + Y)))| ≤ Y * (Y / X) * (Y / X) / 2 ^ 57 := by
  have X0 : 0 < X := by linarith only [hX]
  set r := Y / X with hr
  have r0 : 0 < r := div_pos hY X0
  have h := log1p_ser r0.le h1
  have e1 : Real.log (X / (X + Y)) = -Real.log (1 + r) := by
    rw [← Real.log_inv]; congr 1
    rw [hr]; field_simp
  have e2 : X * r = Y := by rw [hr]; field_simp
  rw [e1]
  have e3 : (Y / 2 * r + (H * (r * (1 - r / 2 + r * r * serL r)) - Y * r * r * serL r)) - (Y + (X - H) * -Real.log (1 + r)) =
      (X - H) * (Real.log (1 + r) - (r - r * r / 2 + r * r * r * serL r)) := by
    rw [← e2]; ring
  rw [e3, abs_mul, abs_of_pos (by linarith only [hX, hH1] : 0 < X - H)]
  refine (mul_le_mul_of_nonneg_left h (by linarith only [hX, hH1])).trans ?_
  have p : 0 ≤ r * r * r / 2 ^ 57 := by positivity
  have := mul_le_mul_of_nonneg_right (show X - H ≤ X by linarith only [hH]) p
  refine this.trans (le_of_eq ?_)
  rw [← e2]; ring

/-- The last sums. -/
private theorem tser_sum {t2 s2 a b s d t A B K Z : ℝ} (hA0 : 0 ≤ A) (hK0 : 0 ≤ K) (Z0 : 0 ≤ Z)
    (h1 : |t2 + s2 - K| ≤ K / 2 ^ 98) (hs2 : |s2| ≤ K / 2 ^ 50)
    (ha : |a - A| ≤ 41 / 10 / 2 ^ 53 * A) (hb : |b - B| ≤ 8 / 2 ^ 53 * B)
    (hd : |d - (a - b)| ≤ 1 / 2 ^ 53 * |a - b| + Z) (hs : |s - (s2 + d)| ≤ 1 / 2 ^ 53 * |s2 + d| + Z) (ht : t = t2 + s) :
    |t - (K + (A - B))| ≤ (41 / 10 * A + 8 * B + 201 / 100 * max A B) / 2 ^ 53 + K / 2 ^ 97 + 3 * Z ∧
      |s| ≤ 101 / 100 * max A B + K / 2 ^ 49 + 3 * Z := by
  have m1 := le_max_left A B; have m2 := le_max_right A B
  have a' := abs_le.1 ha; have b' := abs_le.1 hb
  have hab : |a - b| ≤ 2001 / 2000 * max A B := by
    rw [abs_le]; constructor <;> linarith only [a'.1, a'.2, b'.1, b'.2, hA0, m1, m2]
  have k1 := abs_le_of_sub hd
  have k2 := abs_add_le s2 d
  have k3 := abs_le_of_sub hs
  have M0 : 0 ≤ max A B := hA0.trans m1
  constructor
  · rw [ht, show t2 + s - (K + (A - B)) = (t2 + s2 - K) + (s - (s2 + d)) + (d - (a - b)) + ((a - A) - (b - B)) by ring]
    have j1 := abs_add_le ((t2 + s2 - K) + (s - (s2 + d)) + (d - (a - b))) ((a - A) - (b - B))
    have j2 := abs_add_le ((t2 + s2 - K) + (s - (s2 + d))) (d - (a - b))
    have j3 := abs_add_le (t2 + s2 - K) (s - (s2 + d))
    have j4 := abs_sub (a - A) (b - B)
    linarith only [j1, j2, j3, j4, h1, hs2, ha, hb, hd, hs, hab, k1, k2, M0, hK0, Z0]
  · linarith only [k1, k2, k3, hs2, hab, M0, hK0, Z0]

private theorem tiny {k : ℕ} {W : ℝ} (hW : 1 / 2 ^ 600 ≤ W) (hk : k ≤ 350 := by norm_num) : (1 : ℝ) / 2 ^ 998 ≤ W / 2 ^ k := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hW
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The rest of `b·ρ`. -/
private theorem tl_spec (f : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : 16 ≤ val x) (hx1 : val x ≤ 2 ^ 200)
    (hy : 1 / 2 ^ 70 ≤ val y) (hy1 : val y ≤ 2 ^ 70) (h1 : val y / val x ≤ 3 / 128) :
    Fin64 (y * (y / x)) ∧ Fin64 (mulE f y (y / x) (y * (y / x)) + y * (quoR f (y / x) y x / x)) ∧
      |val (y * (y / x)) + val (mulE f y (y / x) (y * (y / x)) + y * (quoR f (y / x) y x / x)) - val y * (val y / val x)| ≤
        val y * (val y / val x) / 2 ^ 99 ∧
      |val (mulE f y (y / x) (y * (y / x)) + y * (quoR f (y / x) y x / x))| ≤ val y * (val y / val x) / 2 ^ 51 ∧
      Rl (val (y / x)) (val y / val x) (1 / 2 ^ 53 + 1 / 2 ^ 78) ∧ 1 / 2 ^ 340 ≤ val y * (val y / val x) := by
  have x0 : 0 < val x := by linarith only [hx]
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have hr0 : 1 / 2 ^ 270 ≤ val y / val x := by
    rw [div_le_div_iff₀ (by positivity) x0]
    have := mul_le_mul_of_nonneg_right hy (show (0 : ℝ) ≤ 2 ^ 270 by positivity)
    refine le_trans ?_ this
    rw [one_mul]; refine hx1.trans (le_of_eq ?_); norm_num
  have t70 : (2 : ℝ) ^ 70 ≤ 2 ^ 80 := by norm_num
  obtain ⟨fr, er, fq, eq, eq2⟩ := quo_spec f fy fx (le_trans (by norm_num) hy) (hy1.trans t70)
    (le_trans (by rw [div_le_iff₀ (by positivity)]; have : (1 : ℝ) ≤ 2 ^ 484 := one_le_pow₀ (by norm_num); linarith only [this]) hx)
    (hx1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    ((one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans hr0)
    (h1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
  have eYr : val y * (val y / val x) * val x = val y * val y := by field_simp
  have eD : (val y - val (y / x) * val x) / val x = val y / val x - val (y / x) := by field_simp
  have t4 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 78 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  set r := val y / val x
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr0
  have er2 : Rl (val (y / x)) r (1 / 2 ^ 53 + 1 / 2 ^ 78) := by
    unfold Rl; rw [mul_comm]; exact er.trans (mul_le_mul_of_nonneg_left (by linarith only [t4]) r0.le)
  have er3 := abs_le.1 (show |val (y / x) - r| ≤ r / 2 ^ 52 by unfold Rl at er2; linarith only [er2, r0])
  have W0 : 1 / 2 ^ 340 ≤ val y * r := le_trans (by norm_num) (mul_le_mul hy hr0 (by positivity) y0.le)
  have W6 : 1 / 2 ^ 600 ≤ val y * r := (one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans W0
  have W1 : val y * r ≤ 2 ^ 70 := by
    have := mul_le_mul hy1 h1 r0.le (by positivity); linarith only [this]
  have t9 := tiny (k := 150) W6
  have t9' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 998 := by norm_num
  have t9'' : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 998 := by norm_num
  have big : (2 : ℝ) ^ 72 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  set R := y / x
  have R0 : 0 < val R := by linarith only [er3.1, r0]
  have WR : |val y * val R| ≤ val y * r * (1 + 1 / 2 ^ 52) := by
    rw [abs_of_pos (mul_pos y0 R0)]
    have := mul_le_mul_of_nonneg_left (show val R ≤ r * (1 + 1 / 2 ^ 52) by linarith only [er3.2]) y0.le
    linarith only [this]
  obtain ⟨ft, fm, et, em⟩ := mulE_wide f fy fr (by rw [abs_of_pos y0]; exact le_trans (by norm_num) hy)
    (by rw [abs_of_pos y0]; exact hy1.trans (by norm_num))
    (by rw [abs_of_pos R0]; refine le_trans ?_ (show r / 2 ≤ val R by linarith only [er3.1, r0])
        have : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 270 / 2 := by norm_num
        linarith only [this, hr0])
    (by rw [abs_of_pos R0]; refine (show val R ≤ 1 by linarith only [er3.2, h1]).trans (by norm_num))
    (WR.trans (by have : (2 : ℝ) ^ 72 ≤ 2 ^ (900 : ℤ) := by norm_num
                  linarith only [this, W1]))
  refine ⟨ft, ?_⟩
  -- the residual over `a`
  have hq1 : |val (quoR f R y x) / val x - (r - val R)| ≤ r / 2 ^ 101 := by
    rw [← eD, ← sub_div, abs_div, abs_of_pos x0, div_right_comm]; exact div_le_div_of_nonneg_right eq x0.le
  have hq2 := abs_le_of_sub hq1
  have hq3 : |r - val R| ≤ r / 2 ^ 52 := by rw [abs_sub_comm, abs_le]; exact er3
  have fd := div_fin fq fx x0.ne' (by
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    linarith only [hq2, hq3, this, h1, r0])
  have ed := rerr (val (quoR f R y x) / val x)
  rw [← div_val fx fd] at ed
  have tr : (1 : ℝ) / 2 ^ 1000 ≤ r / 2 ^ 150 := (t9'.trans (tiny (k := 150) (W := r) ((one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans hr0)))
  have hd1 : |val (quoR f R y x / x) - (r - val R)| ≤ r / 2 ^ 100 := by
    have := abs_sub_le (val (quoR f R y x / x)) (val (quoR f R y x) / val x) (r - val R)
    linarith only [this, ed, hq1, hq2, hq3, tr, r0]
  have hd2 := abs_le_of_sub hd1
  have hp1 : |val y * val (quoR f R y x / x) - val y * (r - val R)| ≤ val y * r / 2 ^ 100 := by
    rw [← mul_sub, abs_mul, abs_of_pos y0, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hd1 y0.le
  have hp2 : |val y * val (quoR f R y x / x)| ≤ val y * r * (1 / 2 ^ 52 + 1 / 2 ^ 100) := by
    rw [abs_mul, abs_of_pos y0, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith only [hd2, hq3]) y0.le
  obtain ⟨fp, -, ep⟩ := op_mul fy fd (by linarith only [hp2, W1, big])
  have ep2 := abs_le_of_sub ep
  have em2 := abs_le_of_sub em
  have et2 := abs_sub_comm (val (y * R)) (val y * val R)
  have sm := abs_add_le (val (mulE f y R (y * R))) (val (y * (quoR f R y x / x)))
  obtain ⟨fs, -, es⟩ := op_add fm fp (by linarith only [sm, em2, et, et2, WR, ep2, hp2, W1, big, t9, t9', t9''])
  refine ⟨fs, ?_, ?_, er2, W0⟩
  · rw [show val (y * R) + val (mulE f y R (y * R) + y * (quoR f R y x / x)) - val y * r =
      (val (mulE f y R (y * R)) - (val y * val R - val (y * R))) + (val (y * (quoR f R y x / x)) - val y * val (quoR f R y x / x)) +
      (val y * val (quoR f R y x / x) - val y * (r - val R)) +
      (val (mulE f y R (y * R) + y * (quoR f R y x / x)) - (val (mulE f y R (y * R)) + val (y * (quoR f R y x / x)))) by ring]
    refine (abs_add4 _ _ _ _).trans ?_
    linarith only [sm, em, em2, et, et2, WR, ep, ep2, hp1, hp2, es, t9, t9', t9'', W0]
  · linarith only [abs_le_of_sub es, sm, em2, et, et2, WR, ep2, hp2, t9, t9', t9'', W0]

/-- `serF` against the true argument. -/
private theorem F_rl (f : Bool) {R : Binary64} {r : ℝ} (fR : Fin64 R) (h : Rl (val R) r (1 / 2 ^ 53 + 1 / 2 ^ 78)) (r0 : 0 < r)
    (h1 : r ≤ 5 / 256 * (1 + 1 / 2 ^ 50)) (hR : val R ≤ 5 / 256) :
    Fin64 (serF f R) ∧ Rl (val (serF f R)) (serL r) (295 / 100 / 2 ^ 53) := by
  have hR0 : 0 ≤ val R := by unfold Rl at h; linarith only [(abs_le.1 h).1, r0]
  obtain ⟨g, e⟩ := serF_spec f fR hR0 (by linarith only [hR])
  refine ⟨g, ?_⟩
  have m := serL_move hR0 (by linarith only [hR]) r0.le (by linarith only [h1])
  have l := serL_le r0.le (by linarith only [h1])
  unfold Rl at *
  have := abs_sub_le (val (serF f R)) (serL (val R)) (serL r)
  linarith only [this, e, m, l.1, h, h1]

/-- `1 - ρ/2 + ρ²F`. -/
private theorem G_rl (f : Bool) {R F : Binary64} {r : ℝ} (fR : Fin64 R) (fF : Fin64 F) (h : Rl (val R) r (1 / 2 ^ 53 + 1 / 2 ^ 78))
    (hF : Rl (val F) (serL r) (295 / 100 / 2 ^ 53)) (r0 : 0 < r) (hr0 : 1 / 2 ^ 270 ≤ r)
    (h1 : r ≤ 5 / 256 * (1 + 1 / 2 ^ 50)) :
    Fin64 (ma f (R * R) F (ma f R (d64 wMH) (d64 w1P))) ∧
      Rl (val (ma f (R * R) F (ma f R (d64 wMH) (d64 w1P)))) (1 - r / 2 + r * r * serL r) (207 / 100 / 2 ^ 53) ∧
      98 / 100 ≤ 1 - r / 2 + r * r * serL r ∧ 1 - r / 2 + r * r * serL r ≤ 1 := by
  have l := serL_le r0.le (by linarith only [h1])
  have h' := h
  unfold Rl at h'
  have hb := abs_le.1 (h'.trans (show _ ≤ r / 2 ^ 52 by linarith only [r0]))
  have t9 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have big : (100 : ℝ) ≤ 2 ^ 900 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 10 ≤ 900 by norm_num))
  have rr : r * r ≤ 1 / 2500 := (mul_le_mul h1 h1 r0.le (by positivity)).trans (by norm_num)
  have rr0 : 0 < r * r := mul_pos r0 r0
  have rrF : r * r * serL r ≤ r * r / 3 := by have := mul_le_mul_of_nonneg_left l.2 rr0.le; linarith only [this]
  have rrF0 : 0 ≤ r * r * serL r := mul_nonneg rr0.le (by linarith only [l.1])
  obtain ⟨g1, e1⟩ := rl_op fR fR h h r0.le r0.le (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by refine le_trans ?_ (mul_le_mul hr0 hr0 (by positivity) r0.le)
        rw [one_div_mul_one_div, ← pow_add]; exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num))
    (rr.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
  have m := e1.mul hF rr0.le (by linarith only [l.1]) (by positivity)
  have m2 : |val (R * R) * val F - r * r * serL r| ≤ 1 / 2 ^ 63 := by
    refine m.trans ?_
    have := mul_le_mul_of_nonneg_left (rrF.trans (show r * r / 3 ≤ 1 / 7500 by linarith only [rr]))
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 78 + (1 / 2 ^ 53 + 1 / 2 ^ 78) + 1 / 2 ^ 53 + 1 / 2 ^ 78 + 295 / 100 / 2 ^ 53 +
        (1 / 2 ^ 53 + 1 / 2 ^ 78 + (1 / 2 ^ 53 + 1 / 2 ^ 78) + 1 / 2 ^ 53 + 1 / 2 ^ 78) * (295 / 100 / 2 ^ 53) by positivity)
    exact this.trans (by norm_num)
  have m3 := abs_le.1 m2
  have q1 : |val R * val (d64 wMH)| ≤ 99 / 10000 := by
    rw [wmh.2, abs_le]; constructor <;> linarith only [hb.1, hb.2, h1, r0]
  obtain ⟨g2, e2⟩ := ma_wide f fR wmh.1 w1.1 (q1.trans (by linarith only [big])) (by rw [w1.2, abs_one]; linarith only [big])
  have s1 : |val R * val (d64 wMH) + val (d64 w1P)| ≤ 1 := by
    rw [wmh.2, w1.2, abs_le]; constructor <;> linarith only [hb.1, hb.2, h1, r0]
  have e2' := abs_le.1 (e2.trans (show _ ≤ (101 / 100 : ℝ) / 2 ^ 53 by linarith only [s1, q1, t9]))
  rw [wmh.2, w1.2] at e2'
  have q2 : |val (R * R) * val F| ≤ 1 / 5000 := by
    rw [abs_le]; constructor <;> linarith only [m3.1, m3.2, rrF, rrF0, rr]
  obtain ⟨g3, e3⟩ := ma_wide f g1 fF g2 (q2.trans (by linarith only [big])) (by
    rw [abs_le]; constructor <;> linarith only [e2'.1, e2'.2, big, hb.1, hb.2, h1, r0])
  have s2 : |val (R * R) * val F + val (ma f R (d64 wMH) (d64 w1P))| ≤ 1 + 1 / 2 ^ 40 := by
    rw [abs_le]; constructor <;> linarith only [m3.1, m3.2, e2'.1, e2'.2, rrF, rrF0, hb.1, hb.2, h1, r0, rr, rr0,
      mul_le_mul_of_nonneg_left h1 r0.le, hr0]
  have e3' := abs_le.1 (e3.trans (show _ ≤ (1002 / 1000 : ℝ) / 2 ^ 53 by linarith only [s2, q2, t9]))
  refine ⟨g3, ?_, by linarith only [rrF0, h1], by linarith only [rrF, mul_le_mul_of_nonneg_left h1 r0.le, r0]⟩
  have lo : 98 / 100 ≤ 1 - r / 2 + r * r * serL r := by linarith only [rrF0, h1]
  unfold Rl
  have k := abs_le.1 (h'.trans (show _ ≤ (1 : ℝ) / 50 / 2 ^ 53 by linarith only [h1, r0]))
  rw [abs_le]
  constructor <;> linarith only [e3'.1, e3'.2, e2'.1, e2'.2, m3.1, m3.2, k.1, k.2, lo]

/-- **`b + (a - h)·log(a/(a + b))`** for a small `b/a`. -/
theorem tser_ap (f : Bool) {h x y : Binary64} (fh : Fin64 h) (hh : val h = 0 ∨ val h = 1 / 2) (fx : Fin64 x) (fy : Fin64 y)
    (hx : 16 ≤ val x) (hx1 : val x ≤ 2 ^ 200) (hy : 1 / 2 ^ 70 ≤ val y) (hy1 : val y ≤ 2 ^ 70)
    (h1 : val y / val x ≤ 5 / 256 * (1 + 1 / 2 ^ 50)) (hR : val (y / x) ≤ 5 / 256) :
    Ap (tser f h x y (y / x)) (val y + (val x - val h) * Real.log (val x / (val x + val y)))
      ((41 / 10 * (val y / val x / 2) + 41 / 15 * (val y * (val y / val x) * (val y / val x)) +
        201 / 100 * max (val y / val x / 2) (val y * (val y / val x) * (val y / val x) / 3)) / 2 ^ 53 + val y / 2 ^ 100)
      (val y / 64 + 1 / 16) := by
  have x0 : 0 < val x := by linarith only [hx]
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have H0 : 0 ≤ val h ∧ val h ≤ 1 / 2 := by rcases hh with h | h <;> rw [h] <;> norm_num
  obtain ⟨ft, fl, k1, k2, eR, W0⟩ := tl_spec f fx fy hx hx1 hy hy1 (by linarith only [h1])
  have tr := tser_real hx y0 (show val y / val x ≤ 3 / 128 by linarith only [h1]) H0.1 H0.2
  have hr0 : 1 / 2 ^ 270 ≤ val y / val x := by
    rw [div_le_div_iff₀ (by positivity) x0]
    have := mul_le_mul_of_nonneg_right hy (show (0 : ℝ) ≤ 2 ^ 270 by positivity)
    refine le_trans ?_ this
    rw [one_mul]; refine hx1.trans (le_of_eq ?_); norm_num
  have fr : Fin64 (y / x) := div_fin fy fx x0.ne' (by
    rw [abs_of_pos (div_pos y0 x0)]
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    linarith only [h1, this])
  unfold tser
  dsimp only
  generalize y / x = R at *
  generalize mulE f y R (y * R) + y * (quoR f R y x / x) = tl at *
  generalize val x = X at *
  set r := val y / X
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr0
  have l := serL_le r0.le (by linarith only [h1])
  obtain ⟨fF, eF⟩ := F_rl f fr eR r0 h1 hR
  obtain ⟨fG, eG, G0, G1⟩ := G_rl f fr fF eR eF r0 hr0 h1
  generalize serF f R = F at *
  generalize ma f (R * R) F (ma f R (d64 wMH) (d64 w1P)) = G at *
  set g := 1 - r / 2 + r * r * serL r
  have yr0 : 0 < val y * r := mul_pos y0 r0
  have yr1 : val y * r ≤ 2 ^ 70 := by have := mul_le_mul hy1 h1 r0.le (by positivity); linarith only [this]
  have hp : ∀ {k : ℕ} {z : ℝ}, 1 / 2 ^ k ≤ z → k ≤ 850 → 1 / 2 ^ 850 ≤ z := fun h hk =>
    (one_div_pow_le_one_div_pow_of_le (by norm_num) hk).trans h
  have t200 : (2 : ℝ) ^ 80 ≤ 2 ^ 200 := by norm_num
  -- `b·ρ·ρ·F`
  have ey : Rl (val y) (val y) 0 := by unfold Rl; rw [sub_self, abs_zero, zero_mul]
  obtain ⟨fb1, eb1⟩ := rl_op fy fr ey eR y0.le r0.le le_rfl (by positivity) (by positivity) (by norm_num) (hp W0 (by norm_num)) (by linarith only [yr1, t200])
  obtain ⟨fb2, eb2⟩ := rl_op fb1 fr eb1 eR yr0.le r0.le (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by refine hp (k := 610) ?_ (by norm_num)
        refine le_trans (le_of_eq (by rw [one_div_mul_one_div, ← pow_add])) (mul_le_mul W0 hr0 (by positivity) yr0.le))
    (by have := mul_le_mul yr1 h1 r0.le (by positivity); linarith only [this, t200])
  have yrr0 : 0 < val y * r * r := mul_pos yr0 r0
  have yrr1 : val y * r * r ≤ 2 ^ 70 := by have := mul_le_mul yr1 h1 r0.le (by positivity); linarith only [this]
  have yrr2 : 1 / 2 ^ 610 ≤ val y * r * r :=
    le_trans (le_of_eq (by rw [one_div_mul_one_div, ← pow_add])) (mul_le_mul W0 hr0 (by positivity) yr0.le)
  obtain ⟨fb, eb⟩ := rl_op fb2 fF eb2 eF yrr0.le (by linarith only [l.1]) (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by have h2 := mul_le_mul_of_nonneg_left l.1 yrr0.le
        have h3 : (1 : ℝ) / 2 ^ 850 ≤ 1 / 2 ^ 610 * (327 / 1000) := by
          have : (1 : ℝ) / 2 ^ 850 ≤ 1 / 2 ^ 612 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
          have e : (1 : ℝ) / 2 ^ 610 = 4 * (1 / 2 ^ 612) := by norm_num
          have p : (0 : ℝ) < 1 / 2 ^ 612 := by positivity
          linarith only [this, e, p]
        linarith only [h2, h3, yrr2])
    (by have h2 := mul_le_mul_of_nonneg_left l.2 yrr0.le; linarith only [h2, yrr1, yrr0, t200])
  have B0 : 0 ≤ val y * r * r * serL r := mul_nonneg yrr0.le (by linarith only [l.1])
  have B1 : val y * r * r * serL r ≤ val y * r * r / 3 := by have := mul_le_mul_of_nonneg_left l.2 yrr0.le; linarith only [this]
  have eb' : |val (y * R * R * F) - val y * r * r * serL r| ≤ 8 / 2 ^ 53 * (val y * r * r * serL r) := eb.mono (by norm_num) B0
  -- `hρ·G`
  have hbd : val y ≤ 2 ^ 70 := hy1
  obtain ⟨fa1, ea1⟩ := rl_op fr fG eR eG r0.le (by linarith only [G0]) (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by have h2 := mul_le_mul_of_nonneg_left G0 r0.le
        have h3 : (1 : ℝ) / 2 ^ 850 ≤ 1 / 2 ^ 271 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
        linarith only [h2, h3, hr0, show (1 : ℝ) / 2 ^ 270 = 2 * (1 / 2 ^ 271) by norm_num, show (0 : ℝ) < 1 / 2 ^ 271 by positivity])
    (by have h2 := mul_le_mul_of_nonneg_left G1 r0.le
        have : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
        linarith only [h2, this, h1])
  have ea1' : |val (R * G) - r * g| ≤ 41 / 10 / 2 ^ 53 * (r * g) :=
    ea1.mono (by norm_num) (mul_nonneg r0.le (by linarith only [G0]))
  have rg1 : r * g ≤ r := by have h2 := mul_le_mul_of_nonneg_left G1 r0.le; linarith only [h2]
  have rg0 : r * (98 / 100) ≤ r * g := mul_le_mul_of_nonneg_left G0 r0.le
  have ea : Fin64 (R * G * h) ∧ |val (R * G * h) - val h * (r * g)| ≤ 41 / 10 / 2 ^ 53 * (val h * (r * g)) := by
    have big : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    rcases hh with h0 | h0
    · obtain ⟨g1, v, -⟩ := op_mul fa1 fh (by rw [h0, mul_zero, abs_zero]; positivity)
      refine ⟨g1, ?_⟩
      rw [v, h0, mul_zero, roundAt_of_onGrid onGrid_zero]; norm_num
    · have lo := (abs_le.1 ea1').1
      have hi := (abs_le.1 ea1').2
      have v0 : r / 2 ≤ val (R * G) := by linarith only [lo, rg0, r0, rg1]
      have m0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 270 / 2 / 2 := by
        rw [show (1 : ℝ) / 2 ^ 270 / 2 / 2 = 2 ^ (-272 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have m1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ r / 2 / 2 := m0.trans (by linarith only [hr0])
      obtain ⟨g1, v⟩ := Mathri.Expm1.mul_pow2 (k := -1) fa1 fh (by rw [h0]; norm_num)
        (by rw [abs_of_pos (by linarith only [v0, r0])]; exact m1.trans (by linarith only [v0, r0]))
        (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_pos (by linarith only [v0, r0])]; exact m1.trans (by linarith only [v0]))
        (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_pos (by linarith only [v0, r0])]
            have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
            linarith only [hi, rg1, h1, this, r0])
      refine ⟨g1, ?_⟩
      rw [v, h0, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num,
        show val (R * G) * (1 / 2) - 1 / 2 * (r * g) = (val (R * G) - r * g) / 2 by ring, abs_div, abs_two]
      linarith only [ea1']
  obtain ⟨fa, ea⟩ := ea
  have A0 : 0 ≤ val h * (r * g) := mul_nonneg H0.1 (by linarith only [rg0, r0])
  have A1 : val h * (r * g) ≤ r / 2 := by
    have := mul_le_mul H0.2 rg1 (by linarith only [rg0, r0]) (by norm_num); linarith only [this]
  -- the halves
  have k3 : |val (y * R)| ≤ val y * r * 2 := by
    have := abs_add_le (val (y * R) + val tl - val y * r) (val y * r - val tl)
    rw [show val (y * R) + val tl - val y * r + (val y * r - val tl) = val (y * R) by ring] at this
    have h2 := abs_sub (val y * r) (val tl)
    rw [abs_of_pos yr0] at h2
    linarith only [this, h2, k1, k2, yr0]
  have k4 : val y * r / 2 ≤ val (y * R) := by linarith only [(abs_le.1 k1).1, (abs_le.1 k2).2, yr0]
  have m2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y * r / 2 / 2 := by
    refine le_trans ?_ (show 1 / 2 ^ 340 / 2 / 2 ≤ val y * r / 2 / 2 by linarith only [W0])
    rw [show (1 : ℝ) / 2 ^ 340 / 2 / 2 = 2 ^ (-342 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f2, v2⟩ := Mathri.Expm1.mul_pow2 (k := -1) ft wh.1 (by rw [wh.2]; norm_num)
    (by rw [abs_of_pos (by linarith only [k4, yr0])]; exact m2.trans (by linarith only [k4, yr0]))
    (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_pos (by linarith only [k4, yr0])]; exact m2.trans (by linarith only [k4]))
    (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_pos (by linarith only [k4, yr0])]
        have : (2 : ℝ) ^ 72 ≤ 2 ^ (1023 : ℤ) := by norm_num
        linarith only [this, (abs_le.1 k3).2, yr1])
  rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at v2
  have big : (2 : ℝ) ^ 72 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tZ : (1 : ℝ) / 2 ^ 1000 ≤ val y / 2 ^ 150 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hy
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have yr2 : val y * r ≤ val y * (5 / 256 * (1 + 1 / 2 ^ 50)) := mul_le_mul_of_nonneg_left h1 y0.le
  have yrr3 : val y * r * r ≤ val y / 2000 := by
    have := mul_le_mul yr2 h1 r0.le (by positivity); linarith only [this, y0]
  have hl2 : |val tl * val (d64 wH)| ≤ val y * r / 2 ^ 52 := by
    rw [wh.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [k2]
  obtain ⟨f3, -, e3⟩ := op_mul fl wh.1 (by linarith only [hl2, yr1, big, yr0])
  have e3' := abs_le_of_sub e3
  -- the last sums
  have a2 := abs_le_of_sub ea; have b2 := abs_le_of_sub eb'
  rw [abs_of_nonneg A0] at a2; rw [abs_of_nonneg B0] at b2
  have ab := abs_sub (val (R * G * h)) (val (y * R * R * F))
  have ab1 : |val (R * G * h) - val (y * R * R * F)| ≤ 1 + val y := by
    linarith only [ab, a2, b2, A1, B1, h1, yrr3, y0]
  have big1 : (1 : ℝ) ≤ 2 ^ 70 := by norm_num
  obtain ⟨f4, -, e4⟩ := op_sub fa fb (by linarith only [ab1, hy1, big, big1])
  have e4' := abs_le_of_sub e4
  have s5 := abs_add_le (val (tl * d64 wH)) (val (R * G * h - y * R * R * F))
  have tu : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨f5, -, e5⟩ := op_add f3 f4 (by linarith only [s5, e3', hl2, yr1, e4', ab1, hy1, big, tu, big1, yr0])
  have S := tser_sum (t2 := val (y * R * d64 wH)) (K := val y / 2 * r) (Z := val y / 2 ^ 150) A0 (by linarith only [yr0]) (by positivity)
    (s2 := val (tl * d64 wH)) (by
      rw [v2]
      rw [show val (y * R) * (1 / 2) + val (tl * d64 wH) - val y / 2 * r =
        (val (y * R) + val tl - val y * r) / 2 + (val (tl * d64 wH) - val tl * val (d64 wH)) by rw [wh.2]; ring]
      have j := abs_add_le ((val (y * R) + val tl - val y * r) / 2) (val (tl * d64 wH) - val tl * val (d64 wH))
      rw [abs_div, abs_two] at j
      have tK : (1 : ℝ) / 2 ^ 1000 ≤ val y * r / 2 ^ 150 := le_trans (by norm_num) (tiny (k := 150) (W := val y * r)
        ((one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans W0))
      linarith only [j, k1, e3, hl2, tK, yr0])
    (by have tK : (1 : ℝ) / 2 ^ 1000 ≤ val y * r / 2 ^ 150 := le_trans (by norm_num) (tiny (k := 150) (W := val y * r)
          ((one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans W0))
        linarith only [e3', hl2, tK, yr0])
    ea eb' (e4.trans (by linarith only [tZ])) (e5.trans (by linarith only [tZ])) rfl
  have M1 : max (val h * (r * g)) (val y * r * r * serL r) ≤ max (r / 2) (val y * r * r / 3) := max_le_max A1 B1
  have M2 : max (r / 2) (val y * r * r / 3) ≤ 1 / 100 + val y / 6000 := max_le (by linarith only [h1, y0]) (by linarith only [yrr3])
  refine normP_ap f2 f5 ?_ ?_ ?_ ?_
  · have j := abs_sub_le (val (y * R * d64 wH) + val (tl * d64 wH + (R * G * h - y * R * R * F)))
      (val y / 2 * r + (val h * (r * g) - val y * r * r * serL r)) (val y + (X - val h) * Real.log (X / (X + val y)))
    linarith only [j, S.1, tr, M1, A1, B1, yr2, yrr0, y0]
  · dsimp only
    rw [v2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have k3' : |val (y * R)| ≤ val y * r * (1 + 1 / 2 ^ 50) := by
      have h2 := abs_le.1 k1; have h3 := abs_le.1 k2
      rw [abs_le]; constructor <;> linarith only [h2.1, h2.2, h3.1, h3.2, yr0]
    linarith only [k3', S.2, M1, M2, yr2, y0]
  · linarith only [y0, show (1 : ℝ) / 2 ^ 120 ≤ 1 / 16 by norm_num]
  · linarith only [hy1, show (2 : ℝ) ^ 70 / 64 + 1 / 16 ≤ 2 ^ 80 by norm_num]

end Mathri.Special.Beta.F64
