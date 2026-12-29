/-
What the parts of the programs of the rows of `J_n` and `Y_n` give, for `x` within the margin `InRow` (`parts`).
-/
module

public import Mathri.Special.BesselN.F32.RowsPow
public import Mathri.Special.BesselN.F32.RowsIn
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.Special.BesselN.F32.RowsCellSpec
import Mathri.Special.BesselN.F32.RowsCert
import Mathri.Special.BesselN.F32.RowsReal
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open RowsData Mathri.Poly Mathri.Special.BesselJ Mathri.Special.BesselK

set_option exponentiation.threshold 2000

/-- What the parts of the program give. -/
structure Parts (n : ℕ) (x q Gh Hh : Binary64) (p A Mg M α β ρ Z : ℝ) : Prop where
  x1 : val x ≤ 20
  X1 : val x ^ n ≤ 2 ^ 65
  q : Pw q (val x ^ n) 14 690
  fG : Fin64 Gh
  G : |val Gh - gR n (val x ^ 2)| ≤ α
  G1 : |val Gh| ≤ 2 ^ 101
  fH : Fin64 Hh
  H : |val Hh - p| ≤ ρ - 3 / 2 ^ 48 * A
  HA : |val Hh| ≤ 2 * A
  A1 : 1 ≤ A
  A2 : A ≤ 2 ^ 100
  g : |gR n (val x ^ 2)| ≤ Mg
  gM : |gR n (val x ^ 2)| ≤ M
  e : |eR n (val x ^ 2)| ≤ M
  B : Mg + α ≤ 5
  α0 : 0 ≤ α
  Mg0 : 0 ≤ Mg
  ρ0 : 0 ≤ ρ
  b : |Real.pi * p + hR n (val x ^ 2)| ≤ β
  Z1 : 1 ≤ Z
  Zy : (val x ^ 2) ^ n ≤ Z
  J : 2 ^ 27 * (α + (Mg + α) / 2 ^ 46) ≤ |gR n (val x ^ 2)| + |eR n (val x ^ 2)|
  Y : 2 ^ 27 * (3 * Z * (M * (α + 17 * (Mg + α) / 2 ^ 36)) + (M * β / 2 + 11 / 7 * (M * ρ))) ≤ 1
  z : val x ^ 2 ≤ 1 / 2 ^ 20 → 2 ≤ hR n (val x ^ 2) ∧ |Real.pi * p + hR n (val x ^ 2)| ≤ hR n (val x ^ 2) / 8 ∧
    |val Hh - p| ≤ hR n (val x ^ 2) / 8

theorem parts (fma : Bool) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {i : BitVec 32} (hi : i.toNat = n - 2) {x : Binary64}
    (fx : Fin64 x) (gx : F32.OnGrid (val x)) (x0 : 0 ≤ val x) (hx : InRow n (val x)) :
    ∃ p A Mg M α β ρ Z, Parts n x (pwF (i + 2#32) x (x * x)) (rowG fma T i (tF fma (x * x) (rwF S i 0)))
      (rowH fma T i (tF fma (x * x) (rwF S i 0))) p A Mg M α β ρ Z := by
  obtain ⟨R, hR, hS⟩ := RowsCert.rows n h2 h15
  obtain ⟨⟨fg, Ag⟩, ⟨fh, A1, Ah⟩, -, Y0, hrow⟩ := row_spec hR
  simp only [scOK, forceZ_eq, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := hS
  have y1 := in_row hx s4 s6
  have hY : (R.Y : ℝ) ≤ 400 := by exact_mod_cast s5
  have x1 : val x ≤ 20 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    linarith only [y1, hY]
  obtain ⟨fy, vy⟩ := sq_ok fx gx x0 x1
  have Y0' : (0 : ℝ) < R.Y := by exact_mod_cast Y0
  -- the scale
  have eS : rwF S i 0 = ExecFloat.Binary.ofNatBits (S.getD (n - 2) 0).toNat := by
    rw [rwF, show S.length = 16 from rfl, BitVec.toNat_add, hi, BitVec.toNat_ofNat,
      show ((n - 2) + 0 % 2 ^ 32) % 2 ^ 32 % 16 = n - 2 by omega]
  obtain ⟨fK, vK⟩ := of_decodes s1
  rw [← eS] at fK vK
  rw [mkRat_real] at vK
  push_cast at vK
  have s2' : ((wz 100 (S.getD (n - 2) 0).toNat : ℤ) : ℝ) * R.Y ≤ 2 ^ 101 := by exact_mod_cast s2
  have s3' : (2 : ℝ) ^ 101 ≤ ((wz 100 (S.getD (n - 2) 0).toNat : ℤ) : ℝ) * R.Y + 2 ^ 48 := by exact_mod_cast s3
  generalize ((wz 100 (S.getD (n - 2) 0).toNat : ℤ) : ℝ) = z at *
  have K1 : val (rwF S i 0) * R.Y ≤ 2 := by
    rw [vK, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact s2'.trans (by norm_num)
  have K2 : 2 ≤ val (rwF S i 0) * R.Y + 1 / 2 ^ 52 := by
    have : val (rwF S i 0) * R.Y = z * R.Y / 2 ^ 100 := by rw [vK]; ring
    rw [this]
    generalize z * R.Y = u at *
    norm_num at s3' ⊢; linarith only [s3']
  have K0 : 0 ≤ val (rwF S i 0) := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) Y0'
    norm_num at K2; linarith only [this, K2]
  obtain ⟨ft, t1, et⟩ := tF_ok fma fy fK Y0' (by rw [vy]; positivity) (by rw [vy]; exact y1) K0 K1 K2
  rw [vy] at et
  set t := tF fma (x * x) (rwF S i 0)
  obtain ⟨hz, Mg, M, α, β, ρ, Z, hA⟩ := hrow (val x ^ 2) (by positivity) y1
  set tt : ℝ := 2 * (val x ^ 2 / R.Y) - 1 with htt
  have tt1 : |tt| ≤ 1 := by
    have a : val x ^ 2 / R.Y ≤ 1 := (div_le_one Y0').2 y1
    have b : 0 ≤ val x ^ 2 / R.Y := by positivity
    rw [abs_le]; constructor <;> linarith only [a, b, htt]
  obtain ⟨Mg0, α0, β0, ρ0, B⟩ := hA.sizes tt1
  have hj : n - 2 < 14 := by omega
  obtain ⟨fG, eG⟩ := est5 fma ft t1 (k := 4) (by norm_num) fg (by simp [fls, gwT]) Ag
  obtain ⟨fH, eH⟩ := est5 fma ft t1 (k := 5) (by norm_num) fh (by simp [fls, hwT]) Ah
  rw [← toFls_G hi hj] at fG eG
  rw [← toFls_H hi hj] at fH eH
  change Fin64 (rowG fma T i t) at fG
  change Fin64 (rowH fma T i t) at fH
  change |val (rowG fma T i t) - _| ≤ _ at eG
  change |val (rowH fma T i t) - _| ≤ _ at eH
  rw [toFls_G hi hj] at eG
  rw [toFls_H hi hj] at eH
  have a := hA.a _ t1 et
  have r := hA.r _ t1 et
  have z' := fun h => (hz h).r _ t1 et
  have pG := abs_pvF_le t1 (fls (gwT T (n - 2)))
  have pH := abs_pvF_le t1 (fls (hwT T (n - 2)))
  have tG := abs_sub_le (val (rowG fma T i t)) (pvF (fls (gwT T (n - 2))) (val t)) (gR n (val x ^ 2))
  have tH := abs_sub_le (val (rowH fma T i t)) (pvF (fls (hwT T (n - 2))) (val t)) (pvF (fls (hwT T (n - 2))) tt)
  have uG := abs_le_of_sub eG
  have uH := abs_le_of_sub eH
  have e900 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 := by norm_num
  have hn : (i + 2#32).toNat = n := by rw [BitVec.toNat_add, hi, BitVec.toNat_ofNat]; omega
  have hq := pwF_ok (n := i + 2#32) (by omega) fx x0 x1 fy vy
  rw [hn] at hq
  push_cast at eG eH uG uH
  generalize pvF (fls (gwT T (n - 2))) (val t) = pg at *
  generalize pvF (fls (hwT T (n - 2))) (val t) = ph at *
  refine ⟨pvF (fls (hwT T (n - 2))) tt, absF (fls (hwT T (n - 2))), Mg, M, α, β, ρ, Z, ?_⟩
  refine { x1 := x1, X1 := ?_, q := hq, fG := fG, G := by linarith only [tG, eG, a], G1 := ?_, fH := fH, H := ?_, HA := ?_, A1 := A1,
           A2 := Ah, g := hA.g, gM := hA.g.trans hA.gM, e := hA.e, B := B, α0 := α0, Mg0 := Mg0, ρ0 := ρ0, b := hA.b, Z1 := hA.Z1,
           Zy := hA.Zy, J := hA.J, Y := hA.Y, z := fun h => ?_ }
  · refine (pow_le_pow_left₀ x0 x1 n).trans ((pow_le_pow_right₀ (by norm_num) h15).trans (by norm_num))
  · norm_num at uG Ag ⊢; linarith only [uG, pG, Ag, e900]
  · linarith only [tH, eH, r]
  · norm_num at uH ⊢; linarith only [uH, pH, A1, e900]
  · have z0 := hz h
    have r' := z' h
    exact ⟨z0.h, z0.b, by linarith only [tH, eH, r', A1]⟩

end Mathri.Special.BesselN.F32
