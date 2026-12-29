/-
The kernel of `sinmx` with FMA before its last rounding (`Mathri.Special.Sinmx.F64.fmaK`): `X·Z·D(Z)`, `Z = X²`,
within the bound of `fma_real`, for `2^-330 ≤ |x| ≤ 2`.
-/
module

public import Mathri.Special.Sinmx.F64.Ker
import Mathri.Special.Sinmx.F64.Bound
import Mathri.Special.Sinmx.F64.Range
import Mathri.F64.EFT
import Mathri.F64.MagExact
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Sinmx.Data

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

private theorem kS_spec {z : Binary64} (fz : Fin64 z) (h0 : 0 ≤ val z) (h4 : val z ≤ 4) :
    Fin64 (kS z) ∧ |val (kS z) - (val (d64 wC1) * val z + val (d64 wC0h))| ≤
      1 / 2 ^ 53 * |val (d64 wC1) * val z + val (d64 wC0h)| + η ∧
    -(18 / 100) ≤ val (kS z) ∧ val (kS z) ≤ -(12 / 100) ∧
    Fin64 (d64 wC0h - kS z) ∧ val (d64 wC0h - kS z) = val (d64 wC0h) - val (kS z) := by
  obtain ⟨fh, a1, a2⟩ := c0h_spec
  obtain ⟨f1, b1, b2⟩ := c1_spec
  have p0 := mul_nonneg b1 h0
  have p1 := mul_le_mul b2 h4 h0 (by norm_num)
  have hb : |val (d64 wC1) * val z + val (d64 wC0h)| ≤ 17 / 100 := by
    rw [abs_le]; constructor <;> linarith only [p0, p1, a1, a2]
  obtain ⟨f, v⟩ := o_fma f1 fz fh (hb.trans (by norm_num))
  have e := err (val (d64 wC1) * val z + val (d64 wC0h))
  rw [← v] at e
  have η1 : η ≤ 1 / 2 ^ 200 := η_le
  have e' := abs_le.1 (e.trans (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) η1))
  norm_num at e' p1
  unfold kS
  obtain ⟨s, hs⟩ : ∃ s : Binary64, ExecFloat.Binary.fma (d64 wC1) z (d64 wC0h) = s := ⟨_, rfl⟩
  rw [hs] at f v e e' ⊢
  have s1 : -(18 / 100) ≤ val s := by linarith only [e'.1, p0, a1]
  have s2 : val s ≤ -(12 / 100) := by linarith only [e'.2, p1, a2]
  have n1 : val s < 0 := by linarith only [s2]
  have n2 : val (d64 wC0h) < 0 := by linarith only [a2]
  have g : Model.roundAt fmt (val (d64 wC0h) - val s) = val (d64 wC0h) - val s :=
    sterbenz_of_mul_pos (onGrid_val fh) (onGrid_val f) (mul_pos_of_neg_of_neg n2 n1)
      (by rw [abs_of_neg n1, abs_of_neg n2]; linarith only [a1, s2])
      (by rw [abs_of_neg n1, abs_of_neg n2]; linarith only [a2, s1])
  obtain ⟨fd, vd⟩ := sub_ok fh f (by
    rw [abs_le]; norm_num; constructor <;> linarith only [a1, a2, s1, s2])
  exact ⟨f, e, s1, s2, fd, vd.trans g⟩

/-- The coefficient. -/
private theorem kL_spec {z : Binary64} (fz : Fin64 z) (h0 : 0 ≤ val z) (h4 : val z ≤ 4) :
    Fin64 (kL z) ∧
      |val (kS z) + val (kL z) - (val (d64 wC0h) + val (d64 wC0l) + val (d64 wC1) * val z +
        val z * val z * polyQ (val z))| ≤ 1 / 2 ^ 53 * (val z * val z * (110 / 100000)) + 1 / 2 ^ 100 ∧
      |val (kL z)| ≤ val z * val z * (201 / 1000000) + 1 / 2 ^ 52 ∧
      |val (kS z) - (val (d64 wC1) * val z + val (d64 wC0h))| ≤ 1 / 2 ^ 54 := by
  obtain ⟨fs, es, s1, s2, fd, vd⟩ := kS_spec fz h0 h4
  obtain ⟨fh, a1, a2⟩ := c0h_spec
  obtain ⟨fl, a3⟩ := c0l_spec
  obtain ⟨f1, b1, b2⟩ := c1_spec
  have η1 : η ≤ 1 / 2 ^ 150 := η_le.trans (by norm_num)
  have bz : |val z| ≤ 4 := by rw [abs_of_nonneg h0]; exact h4
  have bw : |val z * val z| ≤ 16 := (pm bz bz).trans (by norm_num)
  have b1' : |val (d64 wC1)| ≤ 1 / 100 := by rw [abs_of_nonneg b1]; exact b2.trans (by norm_num)
  have ha : |val (d64 wC0h)| ≤ 17 / 100 := by rw [abs_le]; constructor <;> linarith only [a1, a2]
  have k1 := (pm b1' bz).trans (by norm_num : (1 : ℝ) / 100 * 4 ≤ 1)
  have bd : |val (d64 wC0h - kS z)| ≤ 1 := by
    rw [vd, abs_le]; constructor <;> linarith only [a1, a2, s1, s2]
  have k2 := (abs_add_le _ _).trans (add_le_add k1 bd)
  obtain ⟨ft1, vt1⟩ := o_fma f1 fz fd (k2.trans (by norm_num))
  have et1 := err (val (d64 wC1) * val z + val (d64 wC0h - kS z))
  rw [← vt1] at et1
  have bt1 : |val (ExecFloat.Binary.fma (d64 wC1) z (d64 wC0h - kS z))| ≤ 3 :=
    (abs_le_of_sub et1).trans (by norm_num at k2 η1 ⊢; linarith only [k2, η1])
  have k3 := (abs_add_le _ _).trans (add_le_add bt1 a3)
  obtain ⟨ft, vt⟩ := add_ok ft1 fl (k3.trans (by norm_num))
  have et := err (val (ExecFloat.Binary.fma (d64 wC1) z (d64 wC0h - kS z)) + val (d64 wC0l))
  rw [← vt] at et
  have bt := (abs_le_of_sub et).trans (show _ ≤ (5 : ℝ) by norm_num at k3 η1 ⊢; linarith only [k3, η1])
  obtain ⟨fw, vw⟩ := mul_ok fz fz (bw.trans (by norm_num))
  have ew := err (val z * val z)
  rw [← vw] at ew
  have bw' := (abs_le_of_sub ew).trans (show _ ≤ (17 : ℝ) by norm_num at bw η1 ⊢; linarith only [bw, η1])
  obtain ⟨fq, eq⟩ := pQ_err true fz h0 h4
  have hQ := polyQ_le h0 (h4.trans (by norm_num))
  have bq := (abs_le_of_sub eq).trans (show _ ≤ (1 : ℝ) by norm_num; linarith only [hQ])
  have k4 := (abs_add_le _ _).trans (add_le_add (pm bw' bq) bt)
  obtain ⟨fL, vL⟩ := o_fma fw fq ft (k4.trans (by norm_num))
  have eL := err (val (z * z) * val (pQ true z) +
    val (ExecFloat.Binary.fma (d64 wC1) z (d64 wC0h - kS z) + d64 wC0l))
  rw [← vL] at eL
  obtain ⟨r1, r2, r3, -⟩ := co_fma h0 (h4.trans (by norm_num)) η1 ha a3 b1' hQ eq es vd et1 et ew eL
  exact ⟨fL, r1, r2, r3⟩

/-- **The kernel with FMA**, before the last rounding. -/
theorem fmaK_spec {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-330 : ℤ) ≤ |val x|) (h2 : |val x| ≤ 2) :
    ∃ v : ℝ, Fin64 (fmaK x) ∧ val (fmaK x) = Model.roundAt fmt v ∧
      |v - val x * (val x * val x * polyD (val x * val x))| ≤
        1 / 2 ^ 53 * (|val x| * (val x * val x) * (3 / 1000 + val x * val x * (95 / 10000))) := by
  obtain ⟨Z1, Z4, η1, η2, η3⟩ := sizes h1 h2
  have Z0 := mul_self_nonneg (val x)
  have bZ : |val x * val x| ≤ 4 := by rw [abs_of_nonneg Z0]; exact Z4
  obtain ⟨fz, vz⟩ := mul_ok fx fx (bZ.trans (by norm_num))
  have ez := err (val x * val x)
  rw [← vz] at ez
  have hz4 : val (x * x) ≤ 4 := by
    rw [vz]; exact rn_le (by simpa using onGrid_int 4 (by norm_num)) Z4
  have hz1 : (2 : ℝ) ^ (-660 : ℤ) ≤ val (x * x) := by
    rw [vz]; refine rn_ge ?_ Z1
    have := onGrid_of_int 1 (-660) (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul] at this
  -- `ze`, exact
  have fnz := neg_fin fz
  have vnz := val_neg fz
  have eze : val x * val x + val (-(x * x)) = val x * val x - val (x * x) := by rw [vnz]; ring
  have bze : |val x * val x - val (x * x)| ≤ 1 := by
    rw [abs_sub_comm]; norm_num at ez η1 ⊢; norm_num at bZ; linarith only [ez, bZ, η1]
  have fze : Fin64 (ExecFloat.Binary.fma x x (-(x * x))) :=
    fma_fin fx fx fnz (big64 (by rw [eze]; exact bze.trans (by norm_num)))
  have vze : val (ExecFloat.Binary.fma x x (-(x * x))) = val x * val x - val (x * x) := by
    rw [fma_exact fze ?_, eze]
    rw [eze, vz, ← neg_sub]
    exact onGrid_neg (mul_err_onGrid (onGrid_val fx) (onGrid_val fx) h1 h1 (by norm_num))
  unfold fmaK
  generalize x * x = z at *
  obtain ⟨ze, hze⟩ : ∃ s : Binary64, ExecFloat.Binary.fma x x (-z) = s := ⟨_, rfl⟩
  rw [hze] at fze vze ⊢
  have hz0 : 0 ≤ val z := (two_zpow_pos _).le.trans hz1
  obtain ⟨fs, -, s1, s2, fd, vd⟩ := kS_spec fz hz0 hz4
  obtain ⟨fL, r1, r2, r3⟩ := kL_spec fz hz0 hz4
  obtain ⟨-, a1, a2⟩ := c0h_spec
  obtain ⟨-, a3⟩ := c0l_spec
  obtain ⟨-, b1, b2⟩ := c1_spec
  have b1' : |val (d64 wC1)| ≤ 1 / 100 := by rw [abs_of_nonneg b1]; exact b2.trans (by norm_num)
  have ha : |val (d64 wC0h)| ≤ 17 / 100 := by rw [abs_le]; constructor <;> linarith only [a1, a2]
  have bz : |val z| ≤ 4 := by rw [abs_of_nonneg hz0]; exact hz4
  have bs : |val (kS z)| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith only [s1, s2]
  have bL : |val (kL z)| ≤ 1 := r2.trans (by
    have := mul_le_mul hz4 hz4 hz0 (by norm_num); norm_num at this ⊢; linarith only [this])
  unfold kG
  generalize kL z = sl at *
  -- `p`, `pe`
  have k1 := pm bz bs
  obtain ⟨fp, vp⟩ := mul_ok fz fs (k1.trans (by norm_num))
  have ep := err (val z * val (kS z))
  rw [← vp] at ep
  have epe : val z * val (kS z) + val (-(z * kS z)) = val z * val (kS z) - val (z * kS z) := by
    rw [val_neg fp]; ring
  have bpe : |val z * val (kS z) - val (z * kS z)| ≤ 1 := by
    rw [abs_sub_comm]; norm_num at ep k1 η1 ⊢; linarith only [ep, k1, η1]
  have fpe : Fin64 (ExecFloat.Binary.fma z (kS z) (-(z * kS z))) :=
    fma_fin fz fs (neg_fin fp) (big64 (by rw [epe]; exact bpe.trans (by norm_num)))
  have vpe : val (ExecFloat.Binary.fma z (kS z) (-(z * kS z))) = val z * val (kS z) - val (z * kS z) := by
    rw [fma_exact fpe ?_, epe]
    rw [epe, vp, ← neg_sub]
    exact onGrid_neg (mul_err_onGrid (Ea := -660) (Eb := -4) (onGrid_val fz) (onGrid_val fs)
      (by rw [abs_of_nonneg hz0]; exact hz1)
      (by rw [abs_of_neg (by linarith only [s2])]; norm_num; linarith only [s2]) (by norm_num))
  have bp : |val (z * kS z)| ≤ 3 := by rw [vp]; exact (rn_bd k1).trans (by norm_num)
  obtain ⟨pe, hpe⟩ : ∃ s : Binary64, ExecFloat.Binary.fma z (kS z) (-(z * kS z)) = s := ⟨_, rfl⟩
  rw [hpe] at fpe vpe ⊢
  generalize z * kS z = p at *
  generalize kS z = s at *
  generalize d64 wC0h - s = d at *
  -- `s2`, `e1`, `g`
  have bd : |val d| ≤ 1 := by rw [vd, abs_le]; constructor <;> linarith only [a1, a2, s1, s2]
  have k2 := (abs_sub _ _).trans (add_le_add bs bd)
  obtain ⟨f2, v2⟩ := sub_ok fs fd (k2.trans (by norm_num))
  have e2 := err (val s - val d)
  rw [← v2] at e2
  have b2' : |val (s - d)| ≤ 4 := by rw [v2]; exact (rn_bd k2).trans (by norm_num)
  have bze' : |val ze| ≤ 1 := by rw [vze]; exact bze
  have bpe' : |val pe| ≤ 1 := by rw [vpe]; exact bpe
  have k3 := (abs_add_le _ _).trans (add_le_add (pm bze' b2') bpe')
  obtain ⟨f3, v3⟩ := o_fma fze f2 fpe (k3.trans (by norm_num))
  have e3 := err (val ze * val (s - d) + val pe)
  rw [← v3] at e3
  have b3 : |val (ExecFloat.Binary.fma ze (s - d) pe)| ≤ 11 := by
    rw [v3]; exact (rn_bd k3).trans (by norm_num)
  have k4 := (abs_add_le _ _).trans (add_le_add (pm bz bL) b3)
  obtain ⟨f4, v4⟩ := o_fma fz fL f3 (k4.trans (by norm_num))
  have e4 := err (val z * val sl + val (ExecFloat.Binary.fma ze (s - d) pe))
  rw [← v4] at e4
  have b4 : |val (ExecFloat.Binary.fma z sl (ExecFloat.Binary.fma ze (s - d) pe))| ≤ 31 := by
    rw [v4]; exact (rn_bd k4).trans (by norm_num)
  obtain ⟨g, hg⟩ : ∃ g : Binary64, ExecFloat.Binary.fma z sl (ExecFloat.Binary.fma ze (s - d) pe) = g :=
    ⟨_, rfl⟩
  rw [hg] at f4 v4 e4 b4 ⊢
  have k5 := pm h2 b4
  obtain ⟨f5, v5⟩ := mul_ok fx f4 (k5.trans (by norm_num))
  have e5 := err (val x * val g)
  rw [← v5] at e5
  have b5 : |val (x * g)| ≤ 125 := by rw [v5]; exact (rn_bd k5).trans (by norm_num)
  have k6 := (abs_add_le _ _).trans (add_le_add (pm h2 bp) b5)
  obtain ⟨f6, v6⟩ := o_fma fx fp f5 (k6.trans (by norm_num))
  refine ⟨_, f6, v6, ?_⟩
  have r := fma_real rfl Z4 hz0 η1 η2 η3 ha a3 b1' ez vze vd r1 r2 r3 bs ep vpe e2 e3 e4 e5
  obtain ⟨-, w0⟩ := of_decodes qC0h_ok
  obtain ⟨-, w1⟩ := of_decodes qC0l_ok
  obtain ⟨-, w2⟩ := of_decodes qC1_ok
  rw [show val (d64 wC0h) = _ from w0, show val (d64 wC0l) = _ from w1, show val (d64 wC1) = _ from w2,
    ← polyD_eq] at r
  exact r

end Mathri.Special.Sinmx.F64
