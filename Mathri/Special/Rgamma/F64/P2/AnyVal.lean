/-
The values of `Mathri.Special.Rgamma.F64.P2.Any.anyFn` in any rounding mode: the reciprocal of a
double-double of `Γ` (`rinvM_spec`).
-/
module

public import Mathri.F64.TwoProdM
public import Mathri.F64.Mode
import Mathri.F64.ModeDiv
public import Mathri.F64.EFT

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma.F64.P2.Any

open Mathri.IR Mathri.F64 Mathri.Special.Rgamma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The value of `rinvIR` in the mode `m`. -/
noncomputable def rinvM (m : Mode) (q o : Binary64) : Binary64 :=
  let y := ExecFloat.Binary.div (d64 0x3ff0000000000000) q m
  let p := ExecFloat.Binary.mul y q m
  let d := dkPM m y q p
  let t := ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 0x3ff0000000000000) p m)
    d m) (ExecFloat.Binary.mul y o m) m
  ExecFloat.Binary.add y (ExecFloat.Binary.mul y t m) m

/-- One rounding of a value of size at least `2^-200`. -/
private theorem rel (m : Mode) {z : ℝ} (hz : 1 / 2 ^ 200 ≤ |z|) :
    |Model.roundAt fmt z m - z| ≤ 10001 / 10000 / 2 ^ 52 * |z| := by
  have h := roundAtM_err m z
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have e0 : 2 * η ≤ 1 / 10000 / 2 ^ 52 * (1 / 2 ^ 200) := by norm_num [η]
  have m1 := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 1 / 10000 / 2 ^ 52 by positivity)
  rw [u0] at h
  have e : 10001 / 10000 / 2 ^ 52 * |z| = 1 / 2 ^ 52 * |z| + 1 / 10000 / 2 ^ 52 * |z| := by ring
  linarith only [h, e0, m1, e]

/-- One rounding of a value of any size. -/
private theorem abs_rnd (m : Mode) {z B : ℝ} (hz : |z| ≤ B) :
    |Model.roundAt fmt z m - z| ≤ B / 2 ^ 52 + 1 / 2 ^ 900 := by
  have h := roundAtM_err m z
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have e0 : 2 * η ≤ 1 / 2 ^ 900 := by norm_num [η]
  rw [u0] at h
  linarith only [h, e0, hz]

/-- **The reciprocal** of the double-double. -/
theorem rinvM_spec (m : Mode) {q o : Binary64} {G : ℝ} (fq : Fin64 q) (fo : Fin64 o)
    (hv : |val q + val o - G| ≤ 1 / 2 ^ 55 * |G|) (ho : |val o| ≤ 1 / 2 ^ 49 * |G|)
    (G0 : 1 / 32 ≤ |G|) (G1 : |G| ≤ 2 ^ 64) :
    Fin64 (rinvM m q o) ∧ |val (rinvM m q o) - G⁻¹| ≤ 4 * ulp G⁻¹ := by
  have big : ∀ x : ℝ, x ≤ 2 ^ 70 → x ≤ 2 ^ (1023 : ℤ) := fun x h => h.trans (by
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have aG : 0 < |G| := lt_of_lt_of_le (by norm_num) G0
  have Gne : G ≠ 0 := abs_pos.1 aG
  have qa : |val q - G| ≤ 1 / 2 ^ 48 * |G| := by
    have h := abs_add_le (val q + val o - G) (-val o)
    rw [abs_neg, show val q + val o - G + -val o = val q - G by ring] at h
    linarith only [h, hv, ho, aG]
  have ql : 9999 / 10000 * |G| ≤ |val q| := by
    have := abs_sub_abs_le_abs_sub G (val q)
    rw [abs_sub_comm] at this
    linarith only [this, qa, aG]
  have qu : |val q| ≤ 10001 / 10000 * |G| := by
    have := abs_sub_abs_le_abs_sub (val q) G
    linarith only [this, qa, aG]
  have q0 : 1 / 64 ≤ |val q| := by linarith only [ql, G0]
  have q1 : |val q| ≤ 2 ^ 65 := by
    have : (10001 / 10000 : ℝ) * 2 ^ 64 ≤ 2 ^ 65 := by norm_num
    linarith only [qu, G1, this]
  have aq : 0 < |val q| := lt_of_lt_of_le (by norm_num) q0
  have qne : val q ≠ 0 := abs_pos.1 aq
  obtain ⟨f1, v1⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    refine ⟨f, ?_⟩
    change val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = 1
    rw [v]; norm_num
  have iq : |1 / val q| ≤ 64 := by
    rw [abs_div, abs_one, div_le_iff₀ aq]; linarith only [q0]
  have iql : 1 / 2 ^ 65 ≤ |1 / val q| := by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le aq q1
  obtain ⟨fy, vy⟩ : Fin64 (ExecFloat.Binary.div (d64 0x3ff0000000000000) q m) ∧
      val (ExecFloat.Binary.div (d64 0x3ff0000000000000) q m) = Model.roundAt fmt (1 / val q) m := by
    have := Mathri.F64.divM_spec m f1 fq qne (by rw [v1]; exact big _ (iq.trans (by norm_num)))
    rwa [v1] at this
  set y := ExecFloat.Binary.div (d64 0x3ff0000000000000) q m with hy
  have ey := rel m (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 65) iql)
  rw [← vy] at ey
  have yu : |val y| ≤ 65 := by
    have := abs_sub_abs_le_abs_sub (val y) (1 / val q)
    linarith only [this, ey, iq]
  have yl : 1 / 2 ^ 66 ≤ |val y| := by
    have := abs_sub_abs_le_abs_sub (1 / val q) (val y)
    rw [abs_sub_comm] at this
    have n : (1 : ℝ) / 2 ^ 66 ≤ 9 / 10 * (1 / 2 ^ 65) * 1 := by norm_num
    linarith only [this, ey, iql]
  -- `ε = 1 - y·q`
  set eps := 1 - val y * val q with heps
  have eps_le : |eps| ≤ 1 / 2 ^ 51 := by
    have e : eps = -((val y - 1 / val q) * val q) := by rw [heps]; field_simp; ring
    rw [e, abs_neg, abs_mul]
    refine (mul_le_mul_of_nonneg_right ey (abs_nonneg _)).trans ?_
    rw [mul_assoc, ← abs_mul, one_div_mul_cancel qne, abs_one]
    norm_num
  have yq : |val y * val q| ≤ 101 / 100 := by
    have := abs_sub_abs_le_abs_sub (val y * val q) 1
    rw [abs_sub_comm, ← heps, abs_one] at this
    have n : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100 := by norm_num
    linarith only [this, eps_le, n]
  obtain ⟨-, fd, vd⟩ := dkPM_spec m fy fq
    (Or.inr (le_trans (by
      rw [show (1 : ℝ) / 2 ^ 66 = 2 ^ (-66 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) yl))
    (yu.trans (le_trans (by norm_num : (65 : ℝ) ≤ 2 ^ (7 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
    (Or.inr (le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-484 : ℤ) ≤ -6 by norm_num))
      (show (2 : ℝ) ^ (-6 : ℤ) ≤ 1 / 64 by norm_num)) q0))
    (q1.trans (by
      rw [show (2 : ℝ) ^ 65 = 2 ^ (65 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fp, vp⟩ := mulM_spec m fy fq (big _ (yq.trans (by norm_num)))
  set p := ExecFloat.Binary.mul y q m with hp
  set d := dkPM m y q p with hd
  have ep := abs_rnd m yq
  rw [← vp] at ep
  -- `a = 1 - p`
  have ap : |val (d64 0x3ff0000000000000) - val p| ≤ 1 / 2 ^ 50 := by
    rw [v1]
    have h := abs_add_le eps (-(val p - val y * val q))
    rw [abs_neg, show eps + -(val p - val y * val q) = 1 - val p by rw [heps]; ring] at h
    linarith only [h, ep, eps_le]
  obtain ⟨fa, va⟩ := subM_spec m f1 fp (big _ (ap.trans (by norm_num)))
  set a := ExecFloat.Binary.sub (d64 0x3ff0000000000000) p m with had
  have ea := abs_rnd m ap
  rw [← va, v1] at ea
  -- `b = a - d`
  have bx : |val a - val d - eps| ≤ 1 / 2 ^ 101 := by
    have e : val a - val d - eps = val a - (1 - val p) := by rw [vd, heps]; ring
    rw [e]; exact ea.trans (by norm_num)
  have bm : |val a - val d| ≤ 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (val a - val d) eps
    linarith only [this, bx, eps_le]
  obtain ⟨fb, vb⟩ := subM_spec m fa fd (big _ (bm.trans (by norm_num)))
  set b := ExecFloat.Binary.sub a d m with hbd
  have eb := abs_rnd m bm
  rw [← vb] at eb
  -- `c = y·o`
  have yG : |val y * G| ≤ 101 / 100 := by
    have h1 : |val y * (val q - G)| ≤ 1 / 2 ^ 48 * |val y * G| := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left qa (abs_nonneg _)).trans (le_of_eq ?_)
      rw [abs_mul]; ring
    have h2 : |val y * val q| ≤ 1 + 1 / 2 ^ 51 := by
      have := abs_sub_abs_le_abs_sub (val y * val q) 1
      rw [abs_sub_comm, ← heps, abs_one] at this
      linarith only [this, eps_le]
    have h3 := abs_sub (val y * val q) (val y * (val q - G))
    rw [show val y * val q - val y * (val q - G) = val y * G by ring] at h3
    generalize |val y * G| = A at h1 h3 ⊢
    norm_num [-abs_mul] at h1 h2 ⊢
    linarith only [h1, h2, h3]
  have yo : |val y * val o| ≤ 1 / 2 ^ 48 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ho (abs_nonneg _)).trans ?_
    have e : |val y| * (1 / 2 ^ 49 * |G|) = 1 / 2 ^ 49 * |val y * G| := by rw [abs_mul]; ring
    rw [e]; linarith only [yG]
  obtain ⟨fc, vc⟩ := mulM_spec m fy fo (big _ (yo.trans (by norm_num)))
  set c := ExecFloat.Binary.mul y o m with hcd
  have ec := abs_rnd m yo
  rw [← vc] at ec
  -- `t = b - c`
  set s := val y * val o - eps with hs
  have sb : |s| ≤ 1 / 2 ^ 47 := by
    have := abs_sub (val y * val o) eps
    linarith only [this, yo, eps_le]
  have bc : |val b - val c + s| ≤ 1 / 2 ^ 98 := by
    have e : val b - val c + s = (val b - (val a - val d)) + (val a - val d - eps) - (val c - val y * val o) := by
      rw [hs]; ring
    rw [e]
    have h1 := abs_sub ((val b - (val a - val d)) + (val a - val d - eps)) (val c - val y * val o)
    have h2 := abs_add_le (val b - (val a - val d)) (val a - val d - eps)
    linarith only [h1, h2, eb, bx, ec]
  have bcm : |val b - val c| ≤ 1 / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub (val b - val c) (-s)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith only [this, bc, sb]
  obtain ⟨ft, vt⟩ := subM_spec m fb fc (big _ (bcm.trans (by norm_num)))
  set t := ExecFloat.Binary.sub b c m with htd
  have et := abs_rnd m bcm
  rw [← vt] at et
  have d1 : |val t + s| ≤ 1 / 2 ^ 96 := by
    have h := abs_add_le (val t - (val b - val c)) (val b - val c + s)
    rw [show val t - (val b - val c) + (val b - val c + s) = val t + s by ring] at h
    linarith only [h, et, bc]
  have tb : |val t| ≤ 1 / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub (val t) (-s)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith only [this, d1, sb]
  -- `w = y·t`
  have yt : |val y * val t| ≤ |val y| * (1 / 2 ^ 46) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left tb (abs_nonneg _)
  have yt' : |val y * val t| ≤ 1 / 2 ^ 39 := by
    have := yt.trans (mul_le_mul_of_nonneg_right yu (by positivity))
    linarith only [this]
  obtain ⟨fw', vw⟩ := mulM_spec m fy ft (big _ (yt'.trans (by norm_num)))
  set w := ExecFloat.Binary.mul y t m with hwd
  have ew : |val w - val y * val t| ≤ |val y| * (1 / 2 ^ 97) := by
    have h := roundAtM_err m (val y * val t)
    rw [← vw] at h
    have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
    rw [u0] at h
    have e0 : 2 * η ≤ 1 / 2 ^ 66 * (1 / 2 ^ 99) := by norm_num [η]
    have m1 := mul_le_mul_of_nonneg_right yl (show (0 : ℝ) ≤ 1 / 2 ^ 99 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * (|val y| * (1 / 2 ^ 46)) + |val y| * (1 / 2 ^ 99) ≤
        |val y| * (1 / 2 ^ 97) := by
      have := abs_nonneg (val y)
      norm_num; linarith only [this]
    have m2 := mul_le_mul_of_nonneg_left yt (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    linarith only [h, e0, m1, n, m2]
  -- `y + w` against `1/G`
  have key : |(val y + val w) * G - 1| ≤ 1 / 2 ^ 54 := by
    set de := G - val q - val o with hde
    have deb : |val y * de| ≤ 101 / 100 / 2 ^ 55 := by
      have h : |de| ≤ 1 / 2 ^ 55 * |G| := by
        rw [hde, show G - val q - val o = -(val q + val o - G) by ring, abs_neg]; exact hv
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
      have e : |val y| * (1 / 2 ^ 55 * |G|) = 1 / 2 ^ 55 * |val y * G| := by rw [abs_mul]; ring
      rw [e]; linarith only [yG]
    have yGe : val y * G = 1 + s + val y * de := by rw [hs, heps, hde]; ring
    set d5 := val w - val y * val t with hd5
    have e : (val y + val w) * G - 1 = val y * de - s * s - s * (val y * de) +
        (val y * G) * (val t + s) + d5 * G := by
      have : val w = val y * val t + d5 := by rw [hd5]; ring
      rw [this]
      have : (val y + (val y * val t + d5)) * G - 1 =
          (val y * G) * (1 + val t) - 1 + d5 * G := by ring
      rw [this]
      linear_combination (1 - s) * yGe
    rw [e]
    have d5G : |d5 * G| ≤ 102 / 100 / 2 ^ 97 := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right ew (abs_nonneg _)).trans ?_
      have e : |val y| * (1 / 2 ^ 97) * |G| = 1 / 2 ^ 97 * |val y * G| := by rw [abs_mul]; ring
      rw [e]; linarith only [yG]
    have ss : |s * s| ≤ 1 / 2 ^ 94 := by
      rw [abs_mul]
      exact (mul_le_mul sb sb (abs_nonneg _) (by positivity)).trans (by norm_num)
    have sde : |s * (val y * de)| ≤ 1 / 2 ^ 100 := by
      rw [abs_mul]
      exact (mul_le_mul sb deb (abs_nonneg _) (by positivity)).trans (by norm_num)
    have yGt : |(val y * G) * (val t + s)| ≤ 1 / 2 ^ 95 := by
      rw [abs_mul]
      exact (mul_le_mul yG d1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have t1 := abs_add_le (val y * de - s * s - s * (val y * de) + (val y * G) * (val t + s)) (d5 * G)
    have t2 := abs_add_le (val y * de - s * s - s * (val y * de)) ((val y * G) * (val t + s))
    have t3 := abs_sub (val y * de - s * s) (s * (val y * de))
    have t4 := abs_sub (val y * de) (s * s)
    have n : (101 : ℝ) / 100 / 2 ^ 55 + 1 / 2 ^ 94 + 1 / 2 ^ 100 + 1 / 2 ^ 95 + 102 / 100 / 2 ^ 97 ≤
        1 / 2 ^ 54 := by norm_num
    linarith only [t1, t2, t3, t4, deb, d5G, ss, sde, yGt, n]
  have iv : |val y + val w - G⁻¹| ≤ 1 / 2 ^ 54 * |G⁻¹| := by
    have e : val y + val w - G⁻¹ = ((val y + val w) * G - 1) * G⁻¹ := by field_simp
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right key (abs_nonneg _)
  have vi : |G⁻¹| ≤ 32 := by
    rw [abs_inv, inv_le_comm₀ aG (by norm_num)]; linarith only [G0]
  have vl : 1 / 2 ^ 64 ≤ |G⁻¹| := by
    rw [abs_inv, one_div]; exact inv_anti₀ aG G1
  have ywu : |val y + val w| ≤ 10001 / 10000 * |G⁻¹| := by
    have := abs_sub_abs_le_abs_sub (val y + val w) G⁻¹
    have n := abs_nonneg G⁻¹
    linarith only [this, iv, n]
  have ywl : 1 / 2 ^ 200 ≤ |val y + val w| := by
    have := abs_sub_abs_le_abs_sub G⁻¹ (val y + val w)
    rw [abs_sub_comm] at this
    have n : (1 : ℝ) / 2 ^ 200 ≤ 99 / 100 * (1 / 2 ^ 64) := by norm_num
    linarith only [this, iv, vl, n]
  obtain ⟨fr, vr⟩ := addM_spec m fy fw' (big _ (ywu.trans (le_trans
    (mul_le_mul_of_nonneg_left vi (by norm_num)) (by norm_num))))
  have er := rel m ywl
  rw [← vr] at er
  have e : rinvM m q o = ExecFloat.Binary.add y w m := rfl
  rw [e]
  refine ⟨fr, ?_⟩
  have h := abs_add_le (val (ExecFloat.Binary.add y w m) - (val y + val w)) (val y + val w - G⁻¹)
  rw [show val (ExecFloat.Binary.add y w m) - (val y + val w) + (val y + val w - G⁻¹) =
    val (ExecFloat.Binary.add y w m) - G⁻¹ by ring] at h
  have u1 := ulp_ge G⁻¹
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have n := abs_nonneg G⁻¹
  have m1 := mul_le_mul_of_nonneg_left ywu (show (0 : ℝ) ≤ 10001 / 10000 / 2 ^ 52 by positivity)
  norm_num [-abs_inv] at h er iv m1 u1 ⊢
  linarith only [h, er, iv, m1, u1, n]

end Mathri.Special.Rgamma.F64.P2.Any
