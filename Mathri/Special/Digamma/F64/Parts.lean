/-
The errors of the parts of the binary64 `digamma` (`Mathri.Special.Digamma.F64.Fn`):

* `oneP_spec`: `ψ(1 + a)` for `a < 15` by the row of `1 + a`;
* `posF_spec`: `ψ(a) = ψ(1 + a) - 1/a` within an ulp for `a < 1`;
* `negF_nan`, `negF_spec`: `ψ(-a) = ψ(1 + a) + π·cot(πa)` within an ulp or `2^-53`.
-/
module

public import Mathri.Special.Digamma.F64.Fn
public import Mathri.Tan.F64.TableRot
import Mathri.Special.Digamma.Encl
import Mathri.Special.Trigamma.Real
import Mathri.F64.Split
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Digamma.F64

open Mathri.F64 Mathri.NoFma Mathri.IR Mathri.Log2 Mathri.Erf Mathri.Sin Mathri.Sin.F64 Mathri.Tan Mathri.Pi Mathri.Special.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## `ψ` -/

theorem hz2_le {t : ℝ} (ht : 1 ≤ t) : Mathri.Real.hz 2 t ≤ 1 / t + 1 / t ^ 2 := by
  have t0 : 0 < t := by linarith only [ht]
  refine (Mathri.Special.Trigamma.psi1_le t0).trans ?_
  unfold Mathri.Special.Trigamma.G
  have u0 : 0 < 1 / t := by positivity
  have u1 : 1 / t ≤ 1 := by rw [div_le_one t0]; exact ht
  rw [show 1 / (2 * t ^ 2) = (1 / t) ^ 2 / 2 by field_simp, show 1 / (6 * t ^ 3) = (1 / t) ^ 3 / 6 by field_simp,
    show 1 / (30 * t ^ 5) = (1 / t) ^ 5 / 30 by field_simp, show 1 / (42 * t ^ 7) = (1 / t) ^ 7 / 42 by field_simp,
    show 1 / t ^ 2 = (1 / t) ^ 2 by field_simp]
  generalize 1 / t = u at *
  have h3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one u0.le u1 (by norm_num)
  have h7 : u ^ 7 ≤ u ^ 2 := pow_le_pow_of_le_one u0.le u1 (by norm_num)
  have h5 : 0 ≤ u ^ 5 := by positivity
  have h2 : 0 ≤ u ^ 2 := by positivity
  linarith only [h3, h7, h5, h2]

/-- A rounding error of the size `t/19·2^-53` in the argument. -/
private theorem psi_move {t h : ℝ} (ht : 1 ≤ t) (hh : |h| ≤ (t / 19 + 1 / 2 ^ 46) / 2 ^ 53) (h16 : t ≤ 16) :
    |psi (t + h) - psi t| ≤ 9 / 10 / 2 ^ 56 := by
  have t0 : 0 < t := by linarith only [ht]
  have hr : |h| ≤ 1 / 2 ^ 50 := by linarith only [hh, h16]
  have k := abs_psi_expand_le t0 hr (by linarith only [ht]) 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, zero_add] at k
  refine k.trans ?_
  have hz := hz2_le ht
  have hz0 := Mathri.Real.hz_nonneg 2 t0
  have hq : 1 / 2 ^ 50 / t ≤ 1 / 2 ^ 50 := div_le_self (by positivity) ht
  have hd : Mathri.Real.hz 2 t / (1 - 1 / 2 ^ 50 / t) ≤ (1 / t + 1 / t ^ 2) * (1 + 1 / 2 ^ 48) := by
    rw [div_le_iff₀ (by linarith only [hq])]
    have p0 : 0 ≤ 1 / t + 1 / t ^ 2 := by positivity
    refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ^ 50 ≤ 1 - 1 / 2 ^ 50 / t by linarith only [hq])
      (by positivity)))
    linarith only [p0]
  have u0 : 0 < 1 / t := by positivity
  have u1 : 1 / t ≤ 1 := by rw [div_le_one t0]; exact ht
  have tu : t * (1 / t) = 1 := by field_simp
  refine (mul_le_mul hh hd (div_nonneg hz0 (by linarith only [hq])) (by positivity)).trans ?_
  rw [show 1 / t ^ 2 = 1 / t * (1 / t) by field_simp]
  generalize 1 / t = u at *
  rw [show (t / 19 + 1 / 2 ^ 46) / 2 ^ 53 * ((u + u * u) * (1 + 1 / 2 ^ 48)) =
    ((t * u) * (1 + u) / 19 + (u + u * u) / 2 ^ 46) * (1 + 1 / 2 ^ 48) / 2 ^ 53 by ring, tu]
  have uu : u * u ≤ 1 := by nlinarith only [u0, u1]
  linarith only [uu, u1]

/-- `ψ` at `1` and `2`. -/
theorem psi1_near : |psi 1 + 605254 / 2 ^ 20| ≤ 1 / 2 ^ 10 ∧ |psi 2 - 443322 / 2 ^ 20| ≤ 1 / 2 ^ 10 := by
  constructor
  · have h := psiNear_spec (F := 20) (t := 0) (a := 1) (S := 30) (D := 40) (P := 60) (w := 1) (z := -605254) (e := 1024)
      (by decide +kernel)
    norm_num at h ⊢; exact h
  · have h := psiNear_spec (F := 20) (t := 0) (a := 2) (S := 30) (D := 40) (P := 60) (w := 1) (z := 443322) (e := 1024)
      (by decide +kernel)
    norm_num at h ⊢; exact h

/-- `|ψ|` on `[1, 16]`. -/
theorem psi_le16 {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 16) : |psi x| ≤ 2 ^ 63 := by
  have a := psi1_near.1
  have m1 := psi_mono (by norm_num) h1
  have m2 := psi_mono (by linarith only [h1]) h2.le
  have b := asy_val false (a := 16) (by norm_num)
  have d := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
  simp only [Bool.false_eq_true, ite_false] at b
  rw [abs_le] at a b ⊢
  norm_num at a b d m1 m2 ⊢
  constructor <;> linarith only [a.1, b.2, d, m1, m2]

/-- The last addition. -/
theorem sum_ulp {s l : Binary64} {V : ℝ} (fs : Fin64 s) (fl : Fin64 l) (h : |val s + val l - V| ≤ 1 / 2 ^ 54 * |V|)
    (hV : |V| ≤ 2 ^ 63) : Fin64 (s + l) ∧ |val (s + l) - V| ≤ ulp V := by
  have h1 := abs_le_of_sub h
  obtain ⟨f, v⟩ := add_ok fs fl (by linarith only [h1, hV])
  refine ⟨f, ?_⟩
  rw [v]
  have hu := ulp_ge V
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  exact faithful (by linarith only [h, hu])

/-! ## `ψ(1 + a)` by the rows -/

private theorem og (n : ℤ) (e : ℤ) (v : ℝ) (hv : v = n * 2 ^ e) (hn : |n| < 2 ^ 53) (he : -1074 ≤ e) : OnGrid v :=
  hv ▸ onGrid_of_int n e hn he

theorem one_spec : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel); push_cast at this; exact this

theorem none_spec : Fin64 (d64 wNOne) ∧ val (d64 wNOne) = -1 := by
  have := of_decodes (w := wNOne) (q := -1) (by decide +kernel); push_cast at this; exact this

/-- **`ψ(1 + a)`** for `a < 15`. -/
theorem oneP_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 60 ≤ val a) (h1 : val a ≤ 15 - 1 / 2 ^ 49) :
    Fin64 (oneP b T a).1 ∧ Fin64 (oneP b T a).2 ∧
      |val (oneP b T a).1 + val (oneP b T a).2 - psi (1 + val a)| ≤ 19 / 10 / 2 ^ 56 ∧ |val (oneP b T a).2| ≤ 1 / 2 ^ 9 := by
  obtain ⟨f1, v1⟩ := one_spec
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hs : |val (d64 wOne) + val a| = 1 + val a := by rw [v1, abs_of_pos (by linarith only [a0])]
  obtain ⟨fy, vy⟩ := add_ok f1 fa (by rw [hs]; norm_num at h1 ⊢; linarith only [h1])
  have ey := rn_err (val (d64 wOne) + val a)
  rw [hs, ← vy, v1] at ey
  have y1 : 1 ≤ val (d64 wOne + a) := by
    rw [vy, v1]; exact rn_ge (og 1 0 1 (by norm_num) (by norm_num) (by norm_num)) (by linarith only [a0])
  have y2 : val (d64 wOne + a) ≤ 16 - 1 / 2 ^ 49 := by
    rw [vy, v1]
    exact rn_le (og (2 ^ 53 - 1) (-49) _ (by norm_num) (by norm_num) (by norm_num)) (by linarith only [h1])
  obtain ⟨c, g12, w12, g13, w13, hc, c1, c17, H⟩ := cell_spec b hT fy y1 (by linarith only [y2])
  unfold oneP
  set y := d64 wOne + a with hy
  have hc' := abs_le.1 hc
  have ey' := abs_le.1 ey
  have z0 : |val a - (c - 1)| ≤ (1 + val a) / 19 + 1 / 2 ^ 47 := by
    rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, ey'.1, ey'.2, h1]
  obtain ⟨fz, vz⟩ := sub_ok fa g13 (by rw [w13]; norm_num at z0 h1 ⊢; linarith only [z0, h1])
  rw [w13] at vz
  have ez := rn_err (val a - (c - 1))
  rw [← vz] at ez
  have hz : ∃ k : ℤ, val (a - dW T y 13) * 2 ^ 112 = k := by
    have m1 : IsMul (-112) (val a) := by
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) (-60) (by rw [abs_of_pos a0]; norm_num at h0 ⊢; exact h0)
      exact ⟨n, by rw [hn]; norm_num⟩
    have m2 : IsMul (-112) c := by
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val g12) 0 (by
        rw [w12, abs_of_pos (by linarith only [c1])]; norm_num; exact c1)
      rw [w12] at hn
      exact IsMul.mono ⟨n, hn⟩ (by norm_num)
    obtain ⟨k, hk⟩ := round_isMul (by norm_num) (m1.sub (m2.sub (IsMul.one (by norm_num))))
    refine ⟨k, ?_⟩
    rw [vz, hk, mul_assoc]
    norm_num
  have hd : |c + val (a - dW T y 13) - (1 + val a)| ≤ ((1 + val a) / 19 + 1 / 2 ^ 46) / 2 ^ 53 := by
    rw [show c + val (a - dW T y 13) - (1 + val a) = val (a - dW T y 13) - (val a - (c - 1)) by ring]
    linarith only [ez, z0]
  have hd' := abs_le.1 hd
  obtain ⟨k1, k2, k3, k4, -⟩ := H _ fz hz (by
    rw [abs_le]; constructor <;> linarith only [hd'.1, hd'.2, ey'.1, ey'.2, h1])
  refine ⟨k1, k2, ?_, k4⟩
  have m := psi_move (by linarith only [a0]) hd (by linarith only [h1])
  rw [add_sub_cancel] at m
  have := abs_add_le (val (dK b T y (a - dW T y 13)).1 + val (dK b T y (a - dW T y 13)).2 -
    psi (c + val (a - dW T y 13))) (psi (c + val (a - dW T y 13)) - psi (1 + val a))
  rw [sub_add_sub_cancel] at this
  linarith only [this, m, k3]

/-! ## `0 < x < 1` -/

private theorem res_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 60 ≤ val a) (h1 : val a < 1) :
    Fin64 (d64 wNOne / a) ∧ |val (d64 wNOne / a) + 1 / val a| ≤ 1 / val a / 2 ^ 53 + 1 / 2 ^ 200 ∧
      Fin64 (resF b (d64 wNOne / a) a) ∧
        |val (resF b (d64 wNOne / a) a) - (1 + val (d64 wNOne / a) * val a)| ≤ 1 / 2 ^ 101 := by
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨fm, vm⟩ := none_spec
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have Q0 : 0 < 1 / val a := by positivity
  have Q1 : 1 / val a ≤ 2 ^ 60 := by
    rw [div_le_iff₀ a0]; norm_num at h0 ⊢; linarith only [h0]
  have hQa : 1 / val a * val a = 1 := by field_simp
  have eQ : val (d64 wNOne) / val a = -(1 / val a) := by rw [vm]; ring
  obtain ⟨fq, vq⟩ := div_ok fm fa a0.ne' (by rw [eQ, abs_neg, abs_of_pos Q0]; linarith only [Q1])
  have eq := rn_err (val (d64 wNOne) / val a)
  rw [← vq, eQ, abs_neg, abs_of_pos Q0, sub_neg_eq_add] at eq
  refine ⟨fq, eq, ?_⟩
  set q := d64 wNOne / a
  have eq' := abs_le.1 eq
  have Q2 : 1 ≤ 1 / val a := by rw [le_div_iff₀ a0]; linarith only [h1]
  have E1 : |1 + val q * val a| ≤ 3 / 2 / 2 ^ 53 := by
    rw [show 1 + val q * val a = (val q + 1 / val a) * val a by rw [add_mul, hQa]; ring, abs_mul, abs_of_pos a0]
    have := mul_le_mul_of_nonneg_right eq a0.le
    rw [add_mul, div_mul_eq_mul_div, hQa] at this
    linarith only [this, h1]
  have E1' := abs_le.1 E1
  have hqa : |val q * val a| ≤ 1 + 1 / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [E1'.1, E1'.2]
  unfold resF
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨fp, fe, ep, ee⟩ := mulE_spec false fq fa (by
        rw [abs_of_neg (by linarith only [eq'.2, Q2])]
        linarith only [eq'.2, Q2]) (by
        have := abs_le_of_sub (show |val q - -(1 / val a)| ≤ 1 / val a / 2 ^ 53 + 1 / 2 ^ 200 by rw [sub_neg_eq_add]; exact eq)
        rw [abs_neg, abs_of_pos Q0] at this
        linarith only [this, Q1]) (by rw [abs_of_pos a0]; linarith only [h0]) (by rw [abs_of_pos a0]; linarith only [h1])
        (by linarith only [hqa])
    have ep' := abs_le.1 ep
    have s1 : |val (d64 wOne) + val (q * a)| ≤ 3 / 2 ^ 53 := by
      rw [v1, abs_le]; constructor <;> linarith only [ep'.1, ep'.2, hqa, E1'.1, E1'.2]
    obtain ⟨g1, w1⟩ := add_ok f1 fp (by linarith only [s1])
    have r1 := rn_err (val (d64 wOne) + val (q * a))
    rw [← w1, v1] at r1
    rw [v1] at s1
    have r1' := abs_le.1 r1
    have ee' := abs_le.1 ee
    have hb1 : |val (d64 wOne + q * a) + val (mulE false q a (q * a)) - (1 + val q * val a)| ≤ 1 / 2 ^ 103 := by
      rw [abs_le]; constructor <;> linarith only [r1'.1, r1'.2, ee'.1, ee'.2, s1, hqa]
    have hb1' := abs_le.1 hb1
    have s2 : |val (d64 wOne + q * a) + val (mulE false q a (q * a))| ≤ 2 / 2 ^ 53 := by
      rw [abs_le]; constructor <;> linarith only [hb1'.1, hb1'.2, E1'.1, E1'.2]
    obtain ⟨g2, w2⟩ := add_ok g1 fe (by linarith only [s2])
    have r2 := abs_le.1 (rn_err (val (d64 wOne + q * a) + val (mulE false q a (q * a))))
    rw [← w2] at r2
    refine ⟨g2, ?_⟩
    rw [abs_le]; constructor <;> linarith only [r2.1, r2.2, s2, hb1'.1, hb1'.2]
  · simp only [ite_true]
    have s : |val q * val a + val (d64 wOne)| ≤ 3 / 2 / 2 ^ 53 := by rw [v1, add_comm]; exact E1
    have g := fma_fin fq fa f1 (s.trans (by norm_num))
    have r := rn_err (val q * val a + val (d64 wOne))
    rw [← fma_val g] at r
    refine ⟨g, ?_⟩
    rw [show 1 + val q * val a = val q * val a + val (d64 wOne) by rw [v1]; ring]
    linarith only [r, s]

/-- **`ψ(a) = ψ(1 + a) - 1/a`**, `0 < a < 1`, within an ulp. -/
theorem posF_spec (b : Bool) {s l a : Binary64} (fs : Fin64 s) (fl : Fin64 l) (fa : Fin64 a) (h0 : 1 / 2 ^ 60 ≤ val a)
    (h1 : val a < 1) (h : |val s + val l - psi (1 + val a)| ≤ 19 / 10 / 2 ^ 56) (hl : |val l| ≤ 1 / 2 ^ 9) :
    Fin64 (posF b s l a) ∧ |val (posF b s l a) - psi (val a)| ≤ ulp (psi (val a)) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨fq, eq, fe, ee⟩ := res_spec b fa h0 h1
  unfold posF
  set q := d64 wNOne / a
  set e := resF b q a
  have Q1 : 1 / val a ≤ 2 ^ 60 := by
    rw [div_le_iff₀ a0]; norm_num at h0 ⊢; linarith only [h0]
  have Q2 : 1 ≤ 1 / val a := by rw [le_div_iff₀ a0]; linarith only [h1]
  have hP : psi (1 + val a) = psi (val a) + 1 / val a := by rw [add_comm]; exact psi_step (reg_pos a0)
  have hQa : 1 / val a * val a = 1 := by field_simp
  have P1 := abs_le.1 psi1_near.1
  have P2 := abs_le.1 psi1_near.2
  have m1 : psi (val a) ≤ psi 1 := psi_mono a0 h1.le
  have m2 : psi (1 + val a) ≤ psi 2 := psi_mono (by linarith only [a0]) (by linarith only [h1])
  have m3 : psi 1 ≤ psi (1 + val a) := psi_mono (by norm_num) (by linarith only [a0])
  set Q := 1 / val a
  set V := psi (val a)
  have E : 1 + val q * val a = (val q + Q) * val a := by rw [add_mul, hQa]; ring
  have hE : |1 + val q * val a| ≤ 3 / 2 / 2 ^ 53 := by
    rw [E, abs_mul, abs_of_pos a0]
    have := mul_le_mul_of_nonneg_right eq a0.le
    rw [add_mul, div_mul_eq_mul_div, hQa] at this
    linarith only [this, h1]
  have hq : |val q| ≤ Q * (1 + 1 / 2 ^ 52) := by
    have := abs_le_of_sub (show |val q - -Q| ≤ Q / 2 ^ 53 + 1 / 2 ^ 200 by rw [sub_neg_eq_add]; exact eq)
    rw [abs_neg, abs_of_pos (show 0 < Q by linarith only [Q2])] at this
    linarith only [this, Q2]
  have hq0 := abs_nonneg (val q)
  -- the product `e·q` against `-Q - q`
  have hr : |val e * val q - (-Q - val q)| ≤ Q / 2 ^ 100 := by
    have e1 : -Q - val q = -((1 + val q * val a) * Q) := by
      rw [E, mul_assoc, mul_comm (val a), hQa]; ring
    rw [e1, show val e * val q - -((1 + val q * val a) * Q) =
      (val e - (1 + val q * val a)) * val q + (1 + val q * val a) * (val q + Q) by ring]
    have t1 := abs_add_le ((val e - (1 + val q * val a)) * val q) ((1 + val q * val a) * (val q + Q))
    rw [abs_mul, abs_mul] at t1
    have t2 := mul_le_mul ee hq hq0 (by positivity)
    have t3 := mul_le_mul hE eq (abs_nonneg _) (by positivity)
    linarith only [t1, t2, t3, Q2]
  have hr' := abs_le.1 hr
  have eq' := abs_le.1 eq
  have hm : |val e * val q| ≤ Q / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [hr'.1, hr'.2, eq'.1, eq'.2, Q2]
  obtain ⟨fr, vr⟩ := mul_ok fe fq (by linarith only [hm, Q1])
  have er := rn_err (val e * val q)
  rw [← vr] at er
  have er' := abs_le.1 er
  have hR : |val (e * q) - (-Q - val q)| ≤ Q / 2 ^ 99 := by
    rw [abs_le]; constructor <;> linarith only [er'.1, er'.2, hm, hr'.1, hr'.2, Q2]
  have hRl : |val (e * q)| ≤ Q / 2 ^ 51 := by
    rw [abs_le]; constructor <;> linarith only [er'.1, er'.2, abs_le.1 hm, hm, Q2]
  have h' := abs_le.1 h
  have hl' := abs_le.1 hl
  have hs : |val s| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, hl'.1, hl'.2, P1.1, P2.2, m2, m3]
  obtain ⟨fw, w, vw, ew⟩ := pairSum_spec fs fl fq fr (by linarith only [hs, hq, Q1]) (by linarith only [hl, hRl, Q1])
  refine ⟨fw, ?_⟩
  rw [vw]
  have hsq := abs_add_le (val s) (val q)
  have hV : 576 / 1000 ≤ |V| := by
    rw [abs_of_neg (by linarith only [m1, P1.2])]; linarith only [m1, P1.2]
  have hV' : Q ≤ |V| + 1 / 2 := by
    rw [abs_of_neg (by linarith only [m1, P1.2])]; linarith only [hP, m2, P2.2]
  refine faithful ?_
  have hu := ulp_ge V
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hR' := abs_le.1 hR
  have ew' := abs_le.1 ew
  have key : |w - V| ≤ 1 / 2 ^ 54 * |V| := by
    rw [abs_le]
    constructor <;> linarith only [ew'.1, ew'.2, hR'.1, hR'.2, h'.1, h'.2, hP, hl, hRl, hsq, hs, hq, hV, hV']
  linarith only [key, hu]

/-! ## `x < 0` -/

private theorem abs_zero_word {x : Binary64} (h : F64.absW x = 0#64) : Fin64 x ∧ val x = 0 := by
  have := sp64_absW x
  rw [h] at this
  exact zero_of_magword this.symm

/-- At an integer: NaN. -/
theorem negF_nan (b : Bool) (D : Tabs) {s l a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 2 ^ 52)
    (h : ∃ n : ℤ, val a = n) : negF b D s l a = d64 wNaN64 := by
  obtain ⟨n, hn, fv, vv⟩ := fracN_spec fa h0 h1
  obtain ⟨m, hm⟩ := h
  have hz : val (fracN a) = 0 := by
    rw [hm] at hn vv
    rw [← Int.cast_sub, ← Int.cast_abs] at hn
    have : |m - n| < 1 := by
      have : ((|m - n| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := lt_of_le_of_lt hn (by norm_num)
      exact_mod_cast this
    rw [vv, ← Int.cast_sub, Int.abs_lt_one_iff.1 this, Int.cast_zero]
  unfold negF
  rw [ite_eq_left]
  apply BitVec.eq_of_toNat_eq
  rw [sp64_absW, sp64_zero fv hz]; rfl

/-- **`ψ(-a) = ψ(1 + a) + π·cot(πa)`** within an ulp or `2^-53`, from `ψ(1 + a) ≈ s + l`. -/
theorem negF_spec (b : Bool) {D : Tabs} {K : D1Tab} (hK : D.t = K.ws) (hok : K.ok = true)
    (hcr : d1TabCR K.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot K.ws = true) {Q : List (ℚ × ℚ)}
    (hW : rowsOK D.w K.ws K.qs Q = true) {s l a : Binary64} (fs : Fin64 s) (fl : Fin64 l) (fa : Fin64 a)
    (h0 : 1 / 2 ^ 60 ≤ val a) (h1 : val a ≤ 2 ^ 52) (hn : ∀ n : ℤ, val a ≠ n) {ε L A : ℝ}
    (h : |val s + val l - psi (1 + val a)| ≤ ε) (hl : |val l| ≤ L) (hA : |psi (1 + val a)| ≤ A) (hA1 : A ≤ 2 ^ 10)
    (hL1 : L ≤ 1) (hε : ε + L / 2 ^ 52 * (1025 / 1024) + A * (221 / 2 ^ 69) ≤ 127 / 2 ^ 61) :
    Fin64 (negF b D s l a) ∧ |val (negF b D s l a) - psi (-val a)| ≤ max (ulp (psi (-val a))) (1 / 2 ^ 53) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨n, hv1, fv, vv⟩ := fracN_spec fa a0.le h1
  rw [← vv] at hv1
  have hP := psi_neg hn
  have htan : Real.tan (Real.pi * -val a + Real.pi / 2) = Real.tan (Real.pi * -val (fracN a) + Real.pi / 2) := by
    rw [vv, show Real.pi * -(val a - n) + Real.pi / 2 = Real.pi * -val a + Real.pi / 2 + n * Real.pi by ring,
      Real.tan_add_int_mul_pi]
  rw [htan] at hP
  set v := fracN a with hv
  have hv0 : val v ≠ 0 := fun h0 => hn n (by linarith only [vv, h0])
  have hv2 : 1 / 2 ^ 60 ≤ |val v| := by
    rcases eq_or_ne n 0 with hn0 | hn0
    · rw [vv, hn0, Int.cast_zero, sub_zero, abs_of_pos a0]; exact h0
    · have a1 : 1 / 2 ≤ val a := by
        by_contra hc
        have h3 := abs_le.1 hv1
        rw [vv] at h3
        have : 1 ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
        rcases le_abs.1 this with h4 | h4
        · linarith only [h4, h3.1, hc]
        · linarith only [h4, h3.2, a0]
      have m := (isMul_half (onGrid_val fa) (by rw [abs_of_pos a0]; exact a1)).sub
        (IsMul.mono (K := 0) (L := -53) (a := (n : ℝ)) ⟨n, by simp⟩ (by norm_num))
      rw [← vv] at m
      rcases m.ge with m | m
      · exact absurd m hv0
      · exact le_trans (by norm_num) m
  have hw0 : F64.absW v ≠ 0#64 := fun hc => hv0 (abs_zero_word hc).2
  have hhalf := word_cmp fv (c := 0x3fe0000000000000) (by norm_num)
  rw [show wordAbs 0x3fe0000000000000 = 1 / 2 by unfold wordAbs; norm_num] at hhalf
  have hs : |val s| ≤ A + 1 + ε := by
    have h' := abs_le.1 h; have hl' := abs_le.1 hl; have hA' := abs_le.1 hA
    rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, hl'.1, hl'.2, hA'.1, hA'.2, hL1]
  have hA0 := (abs_nonneg _).trans hA
  have hL0 := (abs_nonneg _).trans hl
  have hε1 : ε ≤ 1 := by linarith only [hε, hA0, hL0]
  -- the rest of the proof for a pair `(c, d)` near `B`
  have key : ∀ (c d : Binary64) (B : ℝ), psi (-val a) = psi (1 + val a) + B → Fin64 c → Fin64 d →
      |val c + val d - B| ≤ 220 / 2 ^ 69 * |B| → |val d| ≤ 1 / 2 ^ 40 * |B| → |B| ≤ 2 ^ 63 →
      Fin64 (pairSum s l c d) ∧
        |val (pairSum s l c d) - psi (-val a)| ≤ max (ulp (psi (-val a))) (1 / 2 ^ 53) := by
    intro c d B hB fc fd k1 k2 k3
    have k1' := abs_le.1 k1; have k2' := abs_le.1 k2
    have hB0 := abs_nonneg B
    have hBb := abs_le.1 (le_refl |B|)
    have hc : |val c| ≤ |B| * (1 + 1 / 2 ^ 39) := by
      rw [abs_le]; constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2, hB0, hBb.1, hBb.2]
    obtain ⟨fw, w, vw, ew⟩ := pairSum_spec fs fl fc fd (by linarith only [hs, hc, k3, hA1, hε1])
      (by linarith only [hl, k2, k3, hL1])
    refine ⟨fw, ?_⟩
    rw [vw]
    refine rn_mix ?_
    have hsc := abs_add_le (val s) (val c)
    have hBV : |B| ≤ |psi (-val a)| + A := by
      have := abs_sub (psi (-val a)) (psi (1 + val a))
      rw [show psi (-val a) - psi (1 + val a) = B by rw [hB]; ring] at this
      linarith only [this, hA]
    have m1 := le_max_left 1 |psi (-val a)|
    have m2 := le_max_right 1 |psi (-val a)|
    have h' := abs_le.1 h
    have ew' := abs_le.1 ew
    rw [abs_le]
    constructor <;> linarith only [ew'.1, ew'.2, k1'.1, k1'.2, h'.1, h'.2, hB, hl, k2, hsc, hs, hc, hBV, m1, m2, hε, hA1,
      hε1, hB0]
  unfold negF
  rw [← hv, ite_eq_right hw0]
  by_cases hw1 : F64.absW v = 0x3fe0000000000000#64
  · rw [ite_eq_left hw1]
    have hz : |val v| = 1 / 2 := by
      refine hhalf.2.1 ?_
      rw [← sp64_absW, hw1]; rfl
    have hB : Real.pi * Real.tan (Real.pi * -val v + Real.pi / 2) = 0 := by
      rcases (abs_eq (by norm_num)).1 hz with h2 | h2
      · rw [h2, show Real.pi * -(1 / 2) + Real.pi / 2 = 0 by ring, Real.tan_zero, mul_zero]
      · rw [h2, show Real.pi * -(-(1 / 2)) + Real.pi / 2 = Real.pi by ring, Real.tan_pi, mul_zero]
    rw [hB] at hP
    have z : val (d64 0) = 0 := zero64_spec.2
    exact key _ _ 0 hP zero64_spec.1 zero64_spec.1 (by rw [z]; simp) (by rw [z]; simp) (by simp)
  · rw [ite_eq_right hw1]
    have h2 : ∀ m : ℤ, 2 * val v ≠ m := by
      intro m hm
      have hvh : |val v| ≠ 1 / 2 := by
        intro hc
        have e := sp64_absW v
        rcases lt_trichotomy (ExecFloat.Binary.toNatBits v % 2 ^ 63) 0x3fe0000000000000 with h3 | h3 | h3
        · exact absurd (hhalf.1 h3) (by rw [hc]; exact lt_irrefl _)
        · exact hw1 (BitVec.eq_of_toNat_eq (by rw [e, h3]; rfl))
        · exact absurd (hhalf.2.2 h3) (by rw [hc]; exact lt_irrefl _)
      have h3 : |(m : ℝ)| < 1 := by
        rw [← hm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := lt_of_le_of_ne hv1 hvh; linarith only [this]
      rw [← Int.cast_abs] at h3
      have h4 : |m| < 1 := by exact_mod_cast h3
      rw [Int.abs_lt_one_iff.1 h4, Int.cast_zero] at hm
      exact hv0 (by linarith only [hm])
    rw [hK]
    obtain ⟨f1, f2, e1, e2, e3⟩ := piCot_spec b hok hcr hw hW fv hv2 hv1 h2 rfl
    exact key _ _ _ hP f1 f2 e1 e2 e3

end Mathri.Special.Digamma.F64
