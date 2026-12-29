/-
`D = x^a·e^-x/Γ(a+1)` of the program for `a < 8`, by `z = a + 16` (`Mathri.Special.GammaInc.xdens_shift`): the exponent (`feS_near`),
the product `(a+1)…(a+16)` (`prF_near`) and `D` (`dsS_ok`).
-/
module

public import Mathri.Special.GammaInc.F32.BigS
public import Mathri.Special.GammaInc.Shift
import Mathri.Special.GammaInc.GStar
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Data

private theorem up900 {y : ℝ} {k : ℕ} (hk : k ≤ 900) (h : y ≤ 2 ^ k) : y ≤ 2 ^ 900 := h.trans (pow_le_pow_right₀ (by norm_num) hk)

/-- `z = a + 16`. -/
theorem z_near {A : Binary64} (fA : Fin64 A) (h0 : 0 < val A) (h8 : val A < 8) :
    Fin64 (A + cN 16) ∧ 16 ≤ val (A + cN 16) ∧ val (A + cN 16) ≤ 24 ∧ |val (A + cN 16) - (val A + 16)| ≤ 1 / 2 ^ 48 := by
  obtain ⟨f, v⟩ := cN_spec (n := 16) (by norm_num)
  push_cast at v
  have fs := add_fin fA f (by rw [v, abs_of_pos (by linarith only [h0] : 0 < val A + 16)]; exact le_trans (by linarith only [h8]) (by norm_num : (24 : ℝ) ≤ _))
  have e : val (A + cN 16) = Model.roundAt fmt (val A + 16) := by rw [add_val fs, v]
  have g : ∀ n : ℤ, |n| < 2 ^ 53 → Model.roundAt fmt (n : ℝ) = n := fun n hn => roundAt_of_onGrid (onGrid_int n hn)
  have g1 := g 16 (by norm_num)
  have g2 := g 24 (by norm_num)
  push_cast at g1 g2
  have r := rn64 (val A + 16)
  rw [abs_of_pos (by linarith only [h0] : 0 < val A + 16)] at r
  refine ⟨fs, ?_, ?_, ?_⟩
  · rw [e]; exact g1.symm.le.trans (Model.roundAt_mono fmt (by linarith only [h0]))
  · rw [e]; exact (Model.roundAt_mono fmt (by linarith only [h8])).trans g2.le
  · rw [e]; refine r.trans ?_; norm_num; linarith only [h8]

/-- `z·log z - 16`. -/
private theorem zl_near {K : Ker} (hK : KerOK K) {A : Binary64} (fA : Fin64 A) (h0 : 0 < val A) (h8 : val A < 8) :
    Ab 11 ((A + cN 16) * K.lg.run (A + cN 16) - cN 16) ((val A + 16) * Real.log (val A + 16) - 16) 112 := by
  obtain ⟨fz, z1, z2, z3⟩ := z_near fA h0 h8
  obtain ⟨m1, m2⟩ := zlog_mem h0 h8
  set z := val A + 16 with hz
  have z0 : 0 < z := by linarith only [h0]
  have v0 : 0 < val (A + cN 16) := by linarith only [z1]
  obtain ⟨fl, hl⟩ := lg_ab hK fz v0
  have l0 : 0 ≤ Real.log z := Real.log_nonneg (by linarith only [h0])
  have l4 : Real.log z ≤ 4 := by
    by_contra hc
    have := mul_le_mul (by linarith only [h0] : 16 ≤ z) (not_le.1 hc).le (by norm_num) z0.le
    have h24 := mul_le_mul_of_nonneg_left (not_le.1 hc).le z0.le
    have hm : z * Real.log z ≤ 80 := by linarith only [m2]
    have k := Real.log_le_sub_one_of_pos (by positivity : 0 < z / 16)
    rw [Real.log_div z0.ne' (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at k
    have := Real.log_two_lt_d9
    push_cast at k
    linarith only [k, this, not_le.1 hc, h8]
  have q : |Real.log (val (A + cN 16)) - Real.log z| ≤ 1 / 2 ^ 51 := by
    rw [← Real.log_div v0.ne' z0.ne']
    have u1 := Real.log_le_sub_one_of_pos (div_pos v0 z0)
    have u2 := Real.one_sub_inv_le_log_of_pos (div_pos v0 z0)
    obtain ⟨t1, t2⟩ := abs_le.1 z3
    have w1 : val (A + cN 16) / z ≤ 1 + 1 / 2 ^ 52 := by rw [div_le_iff₀ z0]; norm_num at t2 ⊢; linarith only [t2, h0]
    have w2 : (val (A + cN 16) / z)⁻¹ ≤ 1 + 1 / 2 ^ 52 := by
      rw [inv_div, div_le_iff₀ v0]; norm_num at t1 ⊢; linarith only [t1, z1]
    generalize val (A + cN 16) / z = y at *
    generalize y⁻¹ = yi at *
    rw [abs_le]; norm_num at w1 w2 ⊢; constructor <;> linarith only [u1, u2, w1, w2]
  have L : Ab 8 (K.lg.run (A + cN 16)) (Real.log z) 4 := by
    refine ⟨fl, by rw [abs_of_nonneg l0]; exact l4, ?_⟩
    have s := abs_sub_le (val (K.lg.run (A + cN 16))) (Real.log (val (A + cN 16))) (Real.log z)
    have p := abs_sub_abs_le_abs_sub (Real.log (val (A + cN 16))) (Real.log z)
    rw [abs_of_nonneg l0] at p
    have zz : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = w at *
    norm_num at hl q zz ⊢
    linarith only [s, p, hl, q, zz, l4]
  have Z : Ab 1 (A + cN 16) z 24 := by
    refine ⟨fz, by rw [abs_of_pos z0]; linarith only [h8], z3.trans (by norm_num)⟩
  have c := cN_nr (n := 16) (by norm_num) 10
  push_cast at c
  have M := Z.mul L (mid_ge (by norm_num) (by norm_num)) (by norm_num)
  exact (M.subK (K := 1) (e := 112) c (mid_ge (by norm_num) (by norm_num)) (by rw [abs_of_nonneg m1]; linarith only [m2]) (by norm_num)
    (by norm_num)).mono (by norm_num) le_rfl

/-- **The exponent.** -/
theorem feS_near {K : Ker} (hK : KerOK K) {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (h0 : 0 < val A) (h8 : val A < 8)
    (x0 : 1 / 2 ^ 150 ≤ val X) (xM : val X ≤ 2 ^ 128) :
    Fin64 ((A + cN 16) * K.lg.run (A + cN 16) - cN 16 + (X - A - A * K.lg.run X)) ∧
      |val ((A + cN 16) * K.lg.run (A + cN 16) - cN 16 + (X - A - A * K.lg.run X)) - shE (val A) (val X)| ≤ 12 * (val X + 1000) / 2 ^ 52 := by
  have xp : 0 < val X := lt_of_lt_of_le (by positivity) x0
  have l1 := log104 x0 xM
  obtain ⟨fL, hL⟩ := lg_ab hK fX xp
  have L : Ab 2 (K.lg.run X) (Real.log (val X)) 104 := ⟨fL, l1, by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at hL this ⊢; linarith only [hL, this, l1]⟩
  have AL := (Ab.exact fA (b := 8) (by rw [abs_of_pos h0]; exact h8.le) 0).mul L (mid_ge (by norm_num) (by norm_num)) (by norm_num)
  have up : ∀ c : ℝ, 1 ≤ c → c ≤ 1000 → Mid (val X + c) := fun c h1 h2 => mid_ge (by linarith only [h1, xp])
    (up900 (k := 129) (by norm_num) (by norm_num at xM ⊢; linarith only [xM, h2]))
  have D := (Nr.exact fX xp.le 0).subK (K := 1) (e := val X + 8) (Nr.exact fA h0.le 0) (up 8 (by norm_num) (by norm_num))
    (by rw [abs_le]; constructor <;> linarith only [h0, h8, xp]) (by push_cast; linarith only [h8]) (by norm_num)
  have S := (D.mono (m := 3) (by norm_num) le_rfl).subK (K := 1) (e := val X + 840) AL (up 840 (by norm_num) (by norm_num))
    ((abs_sub _ _).trans (by have := add_le_add D.2.1 AL.2.1; norm_num at this ⊢; linarith only [this])) (by push_cast; linarith only [])
    (by norm_num)
  have Z := (zl_near hK fA h0 h8).addK (K := 1) (e := val X + 952) (S.mono (m := 11) (by norm_num) le_rfl) (up 952 (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans (by have := add_le_add (zl_near hK fA h0 h8).2.1 S.2.1; linarith only [this]))
    (by push_cast; linarith only []) (by norm_num)
  refine ⟨Z.1, Z.2.2.trans ?_⟩
  norm_num; linarith only [xp]

private theorem wP_ok : (List.range 8).all (fun i => decodes (wP.getD i 0) (((i + 1) * (16 - i) : ℕ) : ℚ)) = true := by decide +kernel

/-- **The product.** -/
theorem prF_near {A : Binary64} (fA : Fin64 A) (h0 : 1 / 2 ^ 150 ≤ val A) (h8 : val A < 8) : Nr 40 (prF A) (ris (val A) 16) := by
  set a := val A with ha
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h0
  have nA := Nr.exact fA a0.le 0
  rw [← ha] at nA
  have aa : 1 / 2 ^ 300 ≤ a * a := le_trans (by norm_num) (mul_le_mul h0 h0 (by positivity) a0.le)
  have a64 : a * a ≤ 64 := (mul_le_mul h8.le h8.le a0.le (by norm_num)).trans (by norm_num)
  have c17 := cN_nr (n := 17) (by norm_num) 0
  push_cast at c17
  have P1 := nA.mul nA (mid_of (n := 300) (by norm_num) aa (a64.trans (by norm_num))) (by norm_num)
  have P2 := c17.mul nA (mid_of (n := 300) (by norm_num) (le_trans (by norm_num) (h0.trans (by linarith only [a0] : a ≤ 17 * a)))
    (le_trans (by linarith only [h8] : 17 * a ≤ 136) (by norm_num))) (by norm_num)
  have P := Nr.add P1 P2 (mid_of (n := 300) (by norm_num) (aa.trans (by linarith only [a0])) (le_trans (by linarith only [a64, h8] : _ ≤ (200 : ℝ)) (by norm_num)))
    (by norm_num)
  set p := a * a + 17 * a with hp
  have p0 : 0 < p := by positivity
  have p1 : p ≤ 200 := by linarith only [a64, h8]
  have k : ∀ i, i < 8 → Nr 3 (A * A + cN 17 * A + c64 (wP.getD i 0)) (p + (((i + 1) * (16 - i) : ℕ) : ℝ)) ∧
      1 ≤ p + (((i + 1) * (16 - i) : ℕ) : ℝ) ∧ p + (((i + 1) * (16 - i) : ℕ) : ℝ) ≤ 2 ^ 9 := fun i hi => by
    obtain ⟨f, v⟩ := of_decodes (List.all_eq_true.1 wP_ok i (List.mem_range.2 hi))
    have b1 : 1 ≤ (i + 1) * (16 - i) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have b2 : (i + 1) * (16 - i) ≤ 8 * 16 := Nat.mul_le_mul (by omega) (by omega)
    generalize (i + 1) * (16 - i) = n at *
    have b1' : (1 : ℝ) ≤ n := by exact_mod_cast b1
    have b2' : (n : ℝ) ≤ 128 := by exact_mod_cast b2
    rw [Rat.cast_natCast] at v
    have C := Nr.exact f (by rw [v]; linarith only [b1']) 2
    rw [v] at C
    have hi : p + n ≤ 2 ^ 9 := by norm_num; linarith only [p1, b2']
    exact ⟨Nr.add P C (mid_ge (by linarith only [b1', p0]) (up900 (by norm_num) hi)) (by norm_num), by linarith only [b1', p0], hi⟩
  have m : ∀ {n l i j : ℕ} {Y Z : Binary64} {y z : ℝ}, Nr n Y y ∧ 1 ≤ y ∧ y ≤ 2 ^ i → Nr l Z z ∧ 1 ≤ z ∧ z ≤ 2 ^ j → i + j ≤ 100 →
      n + l ≤ 100 → Nr (n + l + 1) (Y * Z) (y * z) ∧ 1 ≤ y * z ∧ y * z ≤ 2 ^ (i + j) := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h h' => by
    have t1 := one_le_mul_of_one_le_of_one_le a2 b2
    have t2 := mul_le_mul a3 b3 (by linarith only [b2]) (by positivity)
    rw [← pow_add] at t2
    exact ⟨a1.mul b1 (mid_ge t1 (up900 (by omega) t2)) (by omega), t1, t2⟩
  have R := (m (m (m (k 0 (by norm_num)) (k 1 (by norm_num)) (by norm_num) (by norm_num)) (m (k 2 (by norm_num)) (k 3 (by norm_num)) (by norm_num)
    (by norm_num)) (by norm_num) (by norm_num)) (m (m (k 4 (by norm_num)) (k 5 (by norm_num)) (by norm_num) (by norm_num))
      (m (k 6 (by norm_num)) (k 7 (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)).1
  have e : ris a 16 = (p + (((0 + 1) * (16 - 0) : ℕ) : ℝ)) * (p + (((1 + 1) * (16 - 1) : ℕ) : ℝ)) *
      ((p + (((2 + 1) * (16 - 2) : ℕ) : ℝ)) * (p + (((3 + 1) * (16 - 3) : ℕ) : ℝ))) *
      ((p + (((4 + 1) * (16 - 4) : ℕ) : ℝ)) * (p + (((5 + 1) * (16 - 5) : ℕ) : ℝ)) *
        ((p + (((6 + 1) * (16 - 6) : ℕ) : ℝ)) * (p + (((7 + 1) * (16 - 7) : ℕ) : ℝ)))) := by
    rw [hp]; simp only [ris]; norm_num; ring
  rw [e]
  exact R.mono (by norm_num) le_rfl

/-- **`D` for `a < 8`**, where `E ≤ 150`; then `x ≤ 400`. -/
theorem dsS_ok {K : Ker} (hK : KerOK K) {A X E : Binary64} (fA : Fin64 A) (a0' : 1 / 2 ^ 150 ≤ val A) (h8 : val A < 8)
    (x0 : 0 < val X) (fE : Fin64 E) (hE : |val E - shE (val A) (val X)| ≤ 12 * (val X + 1000) / 2 ^ 52) (h150 : val E ≤ 150) :
    val X ≤ 400 ∧ Rt (3 / 2 ^ 38) 0 (dF K (A + cN 16) E * prF A) (val X * dens (val A) (val X) / val A) := by
  have h0 : 0 < val A := lt_of_lt_of_le (by positivity) a0'
  have sx := shE_x h0 h8 x0
  have x4 : val X ≤ 400 := by
    have := (abs_le.1 hE).1; norm_num at this; linarith only [this, h150, sx, x0]
  refine ⟨x4, ?_⟩
  obtain ⟨fz, z1, z2, z3⟩ := z_near fA h0 h8
  have hd : |val E - shE (val A) (val X)| ≤ 11 / 10 / 2 ^ 38 := hE.trans (by norm_num; linarith only [x4])
  have e0 := shE_pos h0 x0
  have hZ : Nr 1 (A + cN 16) (val A + 16) := by
    refine ⟨fz, (abs_of_pos (by linarith only [h0])).le, z3.trans ?_⟩
    norm_num; linarith only [h0]
  have M := (dF_gen hK hZ (by linarith only [h0]) (le_trans (by linarith only [h8] : _ ≤ (24 : ℝ)) (by norm_num)) e0 fE hd (by norm_num)
    (by norm_num) (by norm_num) (gi16_near hZ (by linarith only [h0]) (le_trans (by linarith only [h8] : _ ≤ (24 : ℝ)) (by norm_num))))
  obtain ⟨r1, r2⟩ := ris16_mem h0 h8
  have P := nr_rt (prF_near fA a0' h8) (by linarith only [r1]) 2
  obtain ⟨-, g2, g3⟩ := gOK (by linarith only [h0] : 8 ≤ val A + 16)
  have q : 1 / √(2 * Real.pi * (val A + 16)) ≤ 1 := by
    refine (div_le_one (Real.sqrt_pos.2 (by positivity))).2 (Real.one_le_sqrt.2 ?_)
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by linarith only [h0] : 0 ≤ val A + 16)
    linarith only [this, h0]
  have b : Real.exp (-shE (val A) (val X)) * (1 / √(2 * Real.pi * (val A + 16))) * Real.exp (-lnG (val A + 16)) ≤ 2 ^ 190 :=
    (mul_le_mul (mul_le_mul (Real.exp_le_one_iff.2 (neg_nonpos.2 e0)) q (by positivity) (by norm_num)) g3 (Real.exp_pos _).le
      (by norm_num)).trans (by norm_num)
  have N := M.mul P (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (r2.trans (by norm_num)) (by norm_num)
  rw [xdens_shift h0 x0]
  have lo : 1 / 2 ^ 300 ≤ Real.exp (-shE (val A) (val X)) * (1 / √(2 * Real.pi * (val A + 16))) * Real.exp (-lnG (val A + 16)) * ris (val A) 16 := by
    have e1 : Real.exp 151 ≤ 2 ^ 242 := by
      have := pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) 151
      rw [← Real.exp_nat_mul] at this; norm_num at this ⊢; linarith only [this]
    have e2 : 1 / 2 ^ 242 ≤ Real.exp (-shE (val A) (val X)) := by
      refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg (?_ : shE (val A) (val X) ≤ 151)))
      · rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) e1
      · have := (abs_le.1 hd).1; norm_num at this; linarith only [this, h150]
    have q2 : 1 / 2 ^ 4 ≤ 1 / √(2 * Real.pi * (val A + 16)) := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
      have := mul_le_mul (by linarith only [Real.pi_lt_four] : 2 * Real.pi ≤ 8) (by linarith only [h8] : val A + 16 ≤ 24)
        (by linarith only [h0]) (by norm_num)
      norm_num at this ⊢; linarith only [this]
    have m := mul_le_mul (mul_le_mul (mul_le_mul e2 q2 (by positivity) (Real.exp_pos _).le) g2 (by norm_num) (by positivity)) r1
      (by norm_num) (by positivity)
    exact le_trans (by norm_num) m
  exact (N.low (by norm_num) lo).mono (by norm_num) le_rfl

end Mathri.Special.GammaInc.F32
