/-
`Mathri.Special.Sinmx.F64.Bound` for the kernel without FMA: `xh`, 14 bits, is the head of `X`, `xl` the rest,
`zh = xh²`, and `zl ≈ Z - zh`; the head `s` of the coefficient is a multiple of `2^-13`, so that `xh·zh·s` is
exact.

* `co_nofma`: the coefficient, `s + sl ≈ D(Z)`;
* `nofma_real`: the value before the last rounding, with the bound of `fma_real`.
-/
module

public import Mathri.Special.Sinmx.F64.Bound
import Mathri.F64.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.Special.Sinmx.Data
open Mathri.F64 (pm abs_le_of_sub)

theorem co_nofma {Z z zh zl tt s e z2 q m c1 c2 c3 c4 c5 sl C0h C0l C1 C1h C1l E : ℝ} (Z0 : 0 ≤ Z)
    (hZ4 : Z ≤ 4) (z0 : 0 ≤ z) (hE : E ≤ 1 / 2 ^ 150) (hE1 : E ≤ 1 / 2 ^ 70 * Z) (h0l : |C0l| ≤ 1 / 2 ^ 56)
    (h1 : |C1| ≤ 1 / 100) (h1l : |C1l| ≤ 1 / 2 ^ 24) (hC1 : C1h + C1l = C1)
    (hz : |z - Z| ≤ 1 / 2 ^ 53 * |Z| + E) (hzh : |zh| ≤ Z) (hzl' : |Z - zh| ≤ 1 / 2 ^ 12 * Z)
    (hzl : |zl - (Z - zh)| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 10 * Z)) (htt : tt = C1h * zh)
    (hse : |C0h - s + tt| ≤ 1 / 2 ^ 12)
    (he : |e - (C0h - s + tt)| ≤ 1 / 2 ^ 53 * |C0h - s + tt| + E)
    (hz2 : |z2 - z * z| ≤ 1 / 2 ^ 53 * |z * z| + E) (hq : |q - polyQ z| ≤ 1 / 2 ^ 53 * (68 / 100000))
    (hm : |m - z2 * q| ≤ 1 / 2 ^ 53 * |z2 * q| + E)
    (hc1 : |c1 - C1 * zl| ≤ 1 / 2 ^ 53 * |C1 * zl| + E)
    (hc2 : |c2 - C1l * zh| ≤ 1 / 2 ^ 53 * |C1l * zh| + E)
    (hc3 : |c3 - (c2 + C0l)| ≤ 1 / 2 ^ 53 * |c2 + C0l| + E)
    (hc4 : |c4 - (c1 + c3)| ≤ 1 / 2 ^ 53 * |c1 + c3| + E)
    (hc5 : |c5 - (m + c4)| ≤ 1 / 2 ^ 53 * |m + c4| + E)
    (hsl : |sl - (e + c5)| ≤ 1 / 2 ^ 53 * |e + c5| + E) :
    |s + sl - (C0h + C0l + C1 * Z + Z * Z * polyQ Z)| ≤ 1 / 2 ^ 53 * (Z * Z * (193 / 100000) + 1 / 1000) ∧
      |sl| ≤ Z * Z * (202 / 1000000) + 1 / 3000 := by
  rw [abs_of_nonneg Z0] at hz
  have W0 := mul_nonneg Z0 Z0
  have W16 : Z * Z ≤ 16 := (mul_le_mul hZ4 hZ4 Z0 (by norm_num)).trans (by norm_num)
  have dz : |z - Z| ≤ 1 / 2 ^ 53 * (Z * (1001 / 1000)) := by linarith only [hz, hE1, Z0]
  have zZ : z ≤ 1001 / 1000 * Z := by linarith only [(abs_le.1 dz).2, Z0]
  have zw : z * z ≤ Z * Z * (1003 / 1000) := by
    have := mul_le_mul zZ zZ z0 (by linarith only [Z0]); linarith only [this, W0]
  have w0 := mul_nonneg z0 z0
  have hQ := polyQ_le z0 (by linarith only [zZ, hZ4])
  -- the polynomial
  have lip : |Z * Z * polyQ Z - z * z * polyQ z| ≤ 1 / 2 ^ 53 * (Z * Z * (431 / 1000000)) := by
    have a := zzQ_lip z0 (by linarith only [zZ, hZ4]) Z0 hZ4 zZ
    rw [abs_sub_comm Z z] at a
    have b := mul_le_mul_of_nonneg_right dz (mul_nonneg Z0 (by norm_num : (0 : ℝ) ≤ 43 / 100000))
    linarith only [a, b, W0]
  have e1 := z2q z0 hE hQ hq hz2
  have p1 := abs_sub_le (z2 * q) (z * z * polyQ z) (Z * Z * polyQ Z)
  rw [abs_sub_comm (z * z * polyQ z)] at p1
  have QZ : |Z * Z * polyQ Z| ≤ Z * Z * (1 / 5000) := by
    rw [abs_mul, abs_of_nonneg W0]
    exact mul_le_mul_of_nonneg_left (polyQ_le Z0 (hZ4.trans (by norm_num))) W0
  have p2 := abs_le_of_sub (p1.trans (add_le_add e1 lip))
  have b1 : |z2 * q| ≤ Z * Z * (2001 / 10000000) + 1 / 2 ^ 150 := by
    linarith only [p2, QZ, zw, W0]
  have hm' := rd hm b1
  have mb := abs_le_of_sub hm'
  -- the small terms
  have zlb : |zl| ≤ 1 / 2 ^ 12 * (Z * (1001 / 1000)) := by
    have := abs_le_of_sub hzl; linarith only [this, hzl', Z0]
  have k1 := pm h1 zlb
  have hc1' := rd hc1 k1
  have c1b := abs_le_of_sub hc1'
  have k2 := pm h1l hzh
  have hc2' := rd hc2 k2
  have c2b := abs_le_of_sub hc2'
  have k3 := abs_add_le c2 C0l
  have k3' : |c2 + C0l| ≤ 1 / 2 ^ 21 := by linarith only [k3, c2b, k2, h0l, hE, hZ4]
  have hc3' := rd hc3 k3'
  have c3b := abs_le_of_sub hc3'
  have k4 := abs_add_le c1 c3
  have k4' : |c1 + c3| ≤ 1 / 2 ^ 16 := by linarith only [k4, c1b, k1, c3b, k3', hE, hZ4]
  have hc4' := rd hc4 k4'
  have c4b := abs_le_of_sub hc4'
  have k5 := abs_add_le m c4
  have k5' : |m + c4| ≤ Z * Z * (2002 / 10000000) + 1 / 2 ^ 15 := by
    linarith only [k5, mb, b1, c4b, k4', hE, W0]
  have hc5' := rd hc5 k5'
  have c5b := abs_le_of_sub hc5'
  have he' := rd he hse
  have eb := abs_le_of_sub he'
  have k6 := abs_add_le e c5
  have k6' : |e + c5| ≤ Z * Z * (2004 / 10000000) + 3 / 10000 := by
    linarith only [k6, eb, hse, c5b, k5', hE, W0]
  have hsl' := rd hsl k6'
  refine ⟨?_, by have := abs_le_of_sub hsl'; linarith only [this, k6', hE, W0]⟩
  have k7 : |C1 * (zl - (Z - zh))| ≤ 1 / 100 * (1 / 2 ^ 53 * (1 / 2 ^ 10 * Z)) := pm h1 hzl
  rw [show s + sl - (C0h + C0l + C1 * Z + Z * Z * polyQ Z) =
    ((sl - (e + c5)) + (e - (C0h - s + tt)) + (c5 - (m + c4)) + (m - z2 * q)) +
    ((c4 - (c1 + c3)) + (c1 - C1 * zl) + (c3 - (c2 + C0l)) + (c2 - C1l * zh)) +
    C1 * (zl - (Z - zh)) + (z2 * q - Z * Z * polyQ Z) by rw [htt, ← hC1]; ring]
  refine (Mathri.F64.abs_add4 _ _ _ _).trans ?_
  have g1 := Mathri.F64.abs_add4 (sl - (e + c5)) (e - (C0h - s + tt)) (c5 - (m + c4)) (m - z2 * q)
  have g2 := Mathri.F64.abs_add4 (c4 - (c1 + c3)) (c1 - C1 * zl) (c3 - (c2 + C0l)) (c2 - C1l * zh)
  linarith only [g1, g2, hsl', he', hc5', hm', hc4', hc1', hc3', hc2', k7, p1, e1, lip, zw, hE, hZ4, W0]

/-- **The kernel without FMA**, before the last rounding. -/
theorem nofma_real {X Z xh xl z zh zl ch d1 d2 d s sl gs g1 g2 g D E : ℝ} (hZ : Z = X * X) (hZ4 : Z ≤ 4)
    (hE1 : E ≤ 1 / 2 ^ 70) (hE2 : E ≤ 1 / 2 ^ 70 * (|X| * Z)) (hX : xh + xl = X) (hxh : |xh| ≤ |X|)
    (hxl : |xl| ≤ 1 / 2 ^ 13 * |X|) (hch : ch = xh * zh)
    (hz : |z - Z| ≤ 1 / 2 ^ 53 * (Z * (1001 / 1000))) (hzh : |zh| ≤ Z) (hzl' : |Z - zh| ≤ 1 / 2 ^ 12 * Z)
    (hzl : |zl - (Z - zh)| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 10 * Z))
    (hco : |s + sl - D| ≤ 1 / 2 ^ 53 * (Z * Z * (193 / 100000) + 1 / 1000))
    (hslb : |sl| ≤ Z * Z * (202 / 1000000) + 1 / 3000) (hD : |D| ≤ 1 / 4)
    (hd1 : |d1 - xh * zl| ≤ 1 / 2 ^ 53 * |xh * zl| + E) (hd2 : |d2 - xl * z| ≤ 1 / 2 ^ 53 * |xl * z| + E)
    (hdd : |d - (d1 + d2)| ≤ 1 / 2 ^ 53 * |d1 + d2| + E)
    (hgs : |gs - (s + sl)| ≤ 1 / 2 ^ 53 * |s + sl| + E)
    (hg1 : |g1 - ch * sl| ≤ 1 / 2 ^ 53 * |ch * sl| + E) (hg2 : |g2 - d * gs| ≤ 1 / 2 ^ 53 * |d * gs| + E)
    (hg : |g - (g1 + g2)| ≤ 1 / 2 ^ 53 * |g1 + g2| + E) :
    |ch * s + g - X * (Z * D)| ≤ 1 / 2 ^ 53 * (|X| * Z * (3 / 1000 + Z * (95 / 10000))) := by
  have Z0 : 0 ≤ Z := by rw [hZ]; exact mul_self_nonneg X
  have x0 := abs_nonneg X
  have T0 := mul_nonneg x0 Z0
  have W0 := mul_nonneg Z0 Z0
  have W4 : Z * Z ≤ 4 * Z := mul_le_mul_of_nonneg_right hZ4 Z0
  have zb : |z| ≤ Z * (1001 / 1000) := by
    have := abs_le_of_sub hz; rw [abs_of_nonneg Z0] at this; linarith only [this, Z0]
  have zlb : |zl| ≤ 1 / 2 ^ 12 * (Z * (1001 / 1000)) := by
    have := abs_le_of_sub hzl; linarith only [this, hzl', Z0]
  -- `d ≈ X·Z - ch`
  have a1 := pm hxh zlb
  have hd1' := rd hd1 a1
  have a2 := pm hxl zb
  have hd2' := rd hd2 a2
  have a3 : |d1 + d2| ≤ 1 / 2700 * (|X| * Z) := by
    have k := abs_add_le d1 d2
    have k1 := abs_le_of_sub hd1'
    have k2 := abs_le_of_sub hd2'
    linarith only [k, k1, k2, a1, a2, hE2, T0]
  have hdd' := rd hdd a3
  have db : |d| ≤ 1 / 2600 * (|X| * Z) := by
    have := abs_le_of_sub hdd'; linarith only [this, a3, hE2, T0]
  have a4 := pm hxh hzl
  have a5 := pm hxl hz
  have dd : |d - (X * Z - ch)| ≤ 1 / 2 ^ 53 * (1 / 400 * (|X| * Z)) := by
    rw [show d - (X * Z - ch) = (d - (d1 + d2)) + (d1 - xh * zl) + (d2 - xl * z) +
      (xh * (zl - (Z - zh)) + xl * (z - Z)) by rw [hch, ← hX]; ring]
    refine (Mathri.F64.abs_add4 _ _ _ _).trans ?_
    have := abs_add_le (xh * (zl - (Z - zh))) (xl * (z - Z))
    linarith only [this, hdd', hd1', hd2', a4, a5, hE2, T0]
  -- the coefficient
  have W16 : Z * Z ≤ 16 := by linarith only [W4, hZ4]
  have c1 := abs_le_of_sub hco
  have c2 : |s + sl| ≤ 26 / 100 := by linarith only [c1, hD, W16]
  have hgs' := rd hgs c2
  have gsb : |gs| ≤ 27 / 100 := by have := abs_le_of_sub hgs'; linarith only [this, c2, hE1]
  have hgD : |gs - D| ≤ 1 / 2 ^ 53 * (3 / 10) + 1 / 2 ^ 70 := by
    have := abs_sub_le gs (s + sl) D; linarith only [this, hgs', hco, W16, hE1]
  -- the products
  have chb : |ch| ≤ |X| * Z := by rw [hch]; exact pm hxh hzh
  have slT : |ch * sl| ≤ |X| * Z * (Z * (808 / 1000000) + 1 / 3000) :=
    pm chb (hslb.trans (by linarith only [W4]))
  have hg1' := rd hg1 slT
  have TZ := mul_nonneg T0 Z0
  have dgs := pm db gsb
  have hg2' := rd hg2 dgs
  have b1 : |g1 + g2| ≤ |X| * Z * (Z * (81 / 100000) + 1 / 2200) := by
    have k := abs_add_le g1 g2
    have k1 := abs_le_of_sub hg1'
    have k2 := abs_le_of_sub hg2'
    linarith only [k, k1, k2, slT, dgs, hE2, T0, TZ]
  have hg' := rd hg b1
  have m1 : |ch * (s + sl - D)| ≤ |X| * Z * (1 / 2 ^ 53 * (Z * (772 / 100000) + 1 / 1000)) :=
    pm chb (hco.trans (by linarith only [W4]))
  have m2 := pm db hgD
  have m3 := pm dd hD
  rw [show ch * s + g - X * (Z * D) = ((g - (g1 + g2)) + (g1 - ch * sl) + (g2 - d * gs) +
    ch * (s + sl - D)) + d * (gs - D) + (d - (X * Z - ch)) * D + 0 by ring]
  refine (Mathri.F64.abs_add4 _ _ _ _).trans ?_
  have n1 := Mathri.F64.abs_add4 (g - (g1 + g2)) (g1 - ch * sl) (g2 - d * gs) (ch * (s + sl - D))
  rw [abs_zero]
  linarith only [n1, hg', hg1', hg2', m1, m2, m3, hE2, T0, TZ]

end Mathri.Special.Sinmx.F64
