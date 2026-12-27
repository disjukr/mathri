/-
The reduction of `Mathri.Exp.acKerNf` in any mode (`acnRed_spec`): for a finite `x` with `|x| < 708`,
`s = x·INV + SH` (two roundings) is `SH + k` with `|k - x·4096/log 2| ≤ 1 + 2^-29`, `kd = k`, and `z`
within `2^-63` of `zt = x - k·log 2/4096`, `|zt| ≤ 1/5900`. `kd·L2H` is exact, the three other
operations round.
-/
module

public import Mathri.Exp.F64.AnyMode.NoFma.KerFn
public import Mathri.F64.Mode
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem big1023n {a : ℝ} (h : |a| ≤ 2 ^ 60) : |a| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- `s = x·INV + SH` in the mode `m` is `SH + k`, `k` an integer within `1 + 2^-29` of `x·INV`, and
`s - SH` is `k`. -/
theorem mulSH_spec (m : Mode) {x : Binary64} {w : Nat} {C : ℝ} (hx : Fin64 x)
    (hc : Fin64 (d64 w)) (hCv : val (d64 w) = C) (hXC : |val x * C| ≤ 4190000) :
    let s := ExecFloat.Binary.add (ExecFloat.Binary.mul x (d64 w) m) (d64 wSH52) m
    let kd := ExecFloat.Binary.sub s (d64 wSH52) m
    ∃ k : ℤ, |(k : ℝ)| ≤ 4190002 ∧ |(k : ℝ) - val x * C| ≤ 1 + 1 / 2 ^ 29 ∧
      Fin64 kd ∧ val kd = k ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + k := by
  intro S KD
  obtain ⟨hSf, hSv⟩ := wSH52_spec
  set SH : ℝ := 6755399441055744 with hSHd
  -- the product
  have hXC' : |val x * val (d64 w)| ≤ 4190000 := by rw [hCv]; exact hXC
  obtain ⟨hpf, hpv⟩ := mulM_spec m hx hc (big1023n (hXC'.trans (by norm_num)))
  have hpe := weakM (roundAtM_err m (val x * val (d64 w)))
  rw [← hpv, hCv] at hpe
  set P := ExecFloat.Binary.mul x (d64 w) m with hPd
  set p := val P with hpd
  have hpd' : |p - val x * C| ≤ 1 / 2 ^ 30 := by
    have h := mul_le_mul_of_nonneg_left hXC (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hpe, h]
  have hXC2 : |p| ≤ 4190001 := by
    have := abs_le_of_sub hpd'; linarith only [this, hXC]
  -- the sum
  obtain ⟨hsf, hsv⟩ := addM_spec m hpf hSf (by
    rw [hSv, ← hpd]; refine big1023n ((abs_add_le _ _).trans ?_)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)]
    linarith only [hXC2])
  rw [hSv, ← hpd] at hsv
  have hs : S = ExecFloat.Binary.add P (d64 wSH52) m := rfl
  rw [← hs] at hsf hsv
  -- the integers around `p`
  set n0 : ℤ := ⌊p⌋ with hn0
  have hn0a : (n0 : ℝ) ≤ p := Int.floor_le _
  have hn0b : p < n0 + 1 := Int.lt_floor_add_one _
  have hpa' := abs_le.1 hXC2
  have hn0lo : -4190002 < n0 := by
    have : (-4190002 : ℝ) < n0 := by linarith only [hn0b, hpa'.1]
    exact_mod_cast this
  have hn0hi : n0 ≤ 4190001 := by
    have : (n0 : ℝ) ≤ 4190001 := by linarith only [hn0a, hpa'.2]
    exact_mod_cast this
  have g0 : OnGrid (SH + n0) := by
    have := onGrid_int (6755399441055744 + n0) (by rw [abs_lt]; constructor <;> omega)
    rw [hSHd]; push_cast at this; exact this
  have g1 : OnGrid (SH + ((n0 + 1 : ℤ) : ℝ)) := by
    have := onGrid_int (6755399441055744 + (n0 + 1)) (by rw [abs_lt]; constructor <;> omega)
    rw [hSHd]; push_cast at this ⊢; exact this
  obtain ⟨hs0, hs1⟩ := roundAtM_between m g0 g1
    (by linarith only [hn0a] : SH + (n0 : ℝ) ≤ p + SH) (by push_cast; linarith only [hn0b])
  rw [← hsv] at hs0 hs1
  have hn0r : (-4190002 : ℝ) < n0 := by exact_mod_cast hn0lo
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (S)| := by
    rw [abs_of_nonneg (by rw [hSHd] at hs0; linarith only [hs0, hn0r])]
    rw [hSHd] at hs0; norm_num; linarith only [hs0, hn0r]
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val hsf) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hN
  set k : ℤ := N - 6755399441055744 with hkd
  have hsk : val (S) = SH + k := by rw [hN, hkd, hSHd]; push_cast; ring
  have hk0 : n0 ≤ k := by
    have : (n0 : ℝ) ≤ k := by rw [hsk] at hs0; linarith only [hs0]
    exact_mod_cast this
  have hk1 : k ≤ n0 + 1 := by
    have : (k : ℝ) ≤ n0 + 1 := by rw [hsk] at hs1; push_cast at hs1; linarith only [hs1]
    exact_mod_cast this
  have hkr0 : (n0 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkr1 : (k : ℝ) ≤ n0 + 1 := by exact_mod_cast hk1
  have hkp : |(k : ℝ) - p| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hkr0, hkr1, hn0a, hn0b]
  have hka : |(k : ℝ)| ≤ 4190002 := by
    have := abs_le_of_sub hkp; linarith only [this, hXC2]
  have hkx : |(k : ℝ) - val x * C| ≤ 1 + 1 / 2 ^ 29 := by
    have h := abs_sub_le (k : ℝ) p (val x * C)
    linarith only [h, hkp, hpd']
  have hkl : -4190002 ≤ k := by
    have : (-4190002 : ℝ) ≤ k := (abs_le.1 hka).1
    exact_mod_cast this
  have hkh : k ≤ 4190002 := by
    have : (k : ℝ) ≤ 4190002 := (abs_le.1 hka).2
    exact_mod_cast this
  have e : val (S) - val (d64 wSH52) = k := by rw [hsk, hSv, hSHd]; ring
  obtain ⟨hkdf, hkdv⟩ := subM_exact m hsf hSf (by
    rw [e]; exact big1023n (hka.trans (by norm_num)))
    (by rw [e]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega))
  rw [e] at hkdv
  refine ⟨k, hka, hkx, hkdf, hkdv, ?_⟩
  have := toNatBits_mod_normal (S) hsf N 0 (by rw [hN, zpow_zero, mul_one])
    (by omega) (by omega) (by norm_num)
  rw [this]; omega

/-- The constants against `log 2`. -/
private theorem acn_consts {inv : ℚ} {N : ℕ} {l2l : ℚ}
    (hinv : 4096 / Mathri.Real.ln2Lo - 1 / 2 ^ 43 ≤ inv ∧
      inv ≤ 4096 / Mathri.Real.ln2Hi + 1 / 2 ^ 43)
    (hl2 : Mathri.Real.ln2Hi / 4096 - 1 / 2 ^ 96 ≤ (N : ℚ) / 2 ^ 42 + l2l ∧
      (N : ℚ) / 2 ^ 42 + l2l ≤ Mathri.Real.ln2Lo / 4096 + 1 / 2 ^ 96) :
    |(inv : ℝ) - 4096 / Real.log 2| ≤ 1 / 2 ^ 43 ∧
      |(N : ℝ) / 2 ^ 42 + l2l - Real.log 2 / 4096| ≤ 1 / 2 ^ 96 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have a1 : 4096 / (Mathri.Real.ln2Hi : ℝ) ≤ 4096 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) Mathri.Real.log2_pos l2
  have a2 : 4096 / Real.log 2 ≤ 4096 / (Mathri.Real.ln2Lo : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hl0 l1
  have i1 : 4096 / (Mathri.Real.ln2Lo : ℝ) - 1 / 2 ^ 43 ≤ inv := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.1; push_cast at this; exact this
  have i2 : (inv : ℝ) ≤ 4096 / (Mathri.Real.ln2Hi : ℝ) + 1 / 2 ^ 43 := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.2; push_cast at this; exact this
  have j1 : (Mathri.Real.ln2Hi : ℝ) / 4096 - 1 / 2 ^ 96 ≤ (N : ℝ) / 2 ^ 42 + l2l := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.1; push_cast at this; exact this
  have j2 : (N : ℝ) / 2 ^ 42 + l2l ≤ (Mathri.Real.ln2Lo : ℝ) / 4096 + 1 / 2 ^ 96 := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.2; push_cast at this; exact this
  constructor
  · rw [abs_le]; constructor
    · linarith only [i1, a2]
    · linarith only [i2, a1]
  · rw [abs_le]; constructor
    · linarith only [j1, l2]
    · linarith only [j2, l1]

/-- The real part of the reduction: `zt = x - k·log 2/4096`. -/
private theorem acn_zt {X L Y : ℝ} {k : ℤ} (hL1 : 6931 / 10000 < L) (hL2 : L < 6932 / 10000)
    (hY : X = L * Y) (hk : |(k : ℝ) - 4096 * Y| ≤ 1 + 1 / 2 ^ 28) :
    |X - k * L / 4096| ≤ 1 / 5900 := by
  have e : X - k * L / 4096 = L / 4096 * (4096 * Y - k) := by rw [hY]; ring
  rw [e, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L / 4096), abs_sub_comm]
  have := mul_le_mul (show L / 4096 ≤ 6932 / 10000 / 4096 by linarith only [hL2]) hk
    (abs_nonneg _) (by norm_num)
  linarith only [this]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** -/
theorem acnRed_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 708) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧
      (ExecFloat.Binary.toNatBits (acnS m x) : ℤ) % 4503599627370496 = 2251799813685248 + k ∧
      Fin64 (acnZ m x) ∧ |val (acnZ m x) - (val x - k * Real.log 2 / 4096)| ≤ 1 / 2 ^ 63 ∧
      |val x - k * Real.log 2 / 4096| ≤ 1 / 5900 := by
  have hR := F64.Inst.inst.red
  have hN := F64.Inst.instN
  set X := val x with hXd
  set L := Real.log 2 with hLd
  have hL1 : 6931 / 10000 < L := by have := Real.log_two_gt_d9; linarith only [this]
  have hL2 : L < 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have hdec := hR.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, -⟩, -⟩ := hdec
  obtain ⟨fI, vI⟩ := of_decodes d1
  have hdec' := hN.dec
  simp only [Bool.and_eq_true] at hdec'
  obtain ⟨d2, d3⟩ := hdec'
  obtain ⟨fH, vH⟩ := of_decodes d2
  obtain ⟨fL, vL⟩ := of_decodes d3
  push_cast at vH
  obtain ⟨hinv, hl2⟩ := acn_consts hR.inv hN.l2
  rw [← hLd] at hinv hl2
  obtain ⟨Nl, hNl⟩ : ∃ n : ℕ, n = 744261118 := ⟨_, rfl⟩
  obtain ⟨l2l, hll⟩ : ∃ q : ℚ, q = (-3250300606318355 / 316912650057057350374175801344 : ℚ) := ⟨_, rfl⟩
  rw [← hll] at vL hl2
  have vH' : val (d64 F64.Inst.En.wL2H) = (Nl : ℝ) / 2 ^ 42 := by rw [vH, hNl]; norm_num
  have hN2 := hN.N_lt
  have hl2l' := hN.l2l_le
  rw [← hll] at hl2l'
  rw [show (744261118 : ℕ) = Nl from hNl.symm] at hl2 hN2
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 43 := by
    have := (Rat.cast_le (K := ℝ)).2 hl2l'; push_cast at this; exact this
  have hN30 : (Nl : ℝ) < 2 ^ 30 := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) ≤ Nl := Nat.cast_nonneg _
  have hXa : |X| ≤ 708 := hxa.le
  have h4L : 4096 / L < 59097 / 10 := by
    rw [div_lt_iff₀ (by linarith only [hL1])]; linarith only [hL1]
  have h4L0 : 0 < 4096 / L := div_pos (by norm_num) (by linarith only [hL1])
  obtain ⟨inv, hinvd⟩ : ∃ q : ℚ, q = (3248660424278399 / 549755813888 : ℚ) := ⟨_, rfl⟩
  rw [← hinvd] at hinv vI
  have hIa : |(inv : ℝ)| ≤ 5910 := by
    rw [hinvd, abs_of_nonneg (by push_cast; norm_num)]; push_cast; norm_num
  have hXC : |X * inv| ≤ 4190000 := (pm hXa hIa).trans (by norm_num)
  obtain ⟨k, hka, hkXC, hkdf, hkdv, hmod⟩ := mulSH_spec m hx fI vI hXC
  replace hkdf : Fin64 (acnKd m x) := hkdf
  replace hkdv : val (acnKd m x) = k := hkdv
  replace hmod : (ExecFloat.Binary.toNatBits (acnS m x) : ℤ) % 4503599627370496 =
    2251799813685248 + k := hmod
  set Y := X / L with hYd
  have hY : X = L * Y := by rw [hYd]; field_simp
  have hXY : X * (4096 / L) = 4096 * Y := by rw [hYd]; ring
  have hk : |(k : ℝ) - 4096 * Y| ≤ 1 + 1 / 2 ^ 28 := by
    have h1 : |X * inv - X * (4096 / L)| ≤ 708 * (1 / 2 ^ 43) := by
      rw [← mul_sub]; exact pm hXa hinv
    have e : (k : ℝ) - 4096 * Y = ((k : ℝ) - X * inv) + (X * inv - X * (4096 / L)) := by
      rw [← hXY]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hkXC, h1]
  have hk1 : -4403200 ≤ k := by
    have : (-4403200 : ℝ) ≤ k := by have := (abs_le.1 hka).1; linarith only [this]
    exact_mod_cast this
  have hk2 : k ≤ 4194304 := by
    have : (k : ℝ) ≤ 4194304 := by have := (abs_le.1 hka).2; linarith only [this]
    exact_mod_cast this
  have hzt := acn_zt hL1 hL2 hY hk
  -- `p1 = kd·L2H`, exact
  have hkN : |(k : ℝ) * Nl| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg hN0]
    have := mul_le_mul hka hN30.le hN0 (by norm_num); linarith only [this]
  have gp1 : OnGrid ((k : ℝ) * ((Nl : ℝ) / 2 ^ 42)) := by
    have hkN' : |((k * Nl : ℤ) : ℝ)| ≤ 2 ^ 53 := by push_cast; exact hkN
    rw [← Int.cast_abs] at hkN'
    have := onGrid_of_int_le (k * Nl) (-42) (by exact_mod_cast hkN') (by norm_num)
    rw [show ((k * Nl : ℤ) : ℝ) * 2 ^ (-42 : ℤ) = (k : ℝ) * ((Nl : ℝ) / 2 ^ 42) by
      push_cast; ring] at this
    exact this
  have hp1a : |(k : ℝ) * ((Nl : ℝ) / 2 ^ 42)| ≤ 2 ^ 11 := by
    rw [show (k : ℝ) * ((Nl : ℝ) / 2 ^ 42) = k * Nl / 2 ^ 42 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 42)]
    rw [div_le_iff₀ (by norm_num)]; linarith only [hkN]
  have fp1 := mulM_exact m hkdf fH (by
    rw [hkdv, vH']; exact big1023n (hp1a.trans (by norm_num))) (by rw [hkdv, vH']; exact gp1)
  rw [hkdv, vH'] at fp1
  obtain ⟨fp1, vp1⟩ := fp1
  -- `zh = x - p1`
  have hdh : |(k : ℝ) * (L / 4096 - (Nl : ℝ) / 2 ^ 42)| ≤ 4190002 * (1 / 2 ^ 43 + 1 / 2 ^ 96) := by
    refine pm hka ?_
    have e : L / 4096 - (Nl : ℝ) / 2 ^ 42 = -((Nl : ℝ) / 2 ^ 42 + l2l - L / 4096) + l2l := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [hl2, hl2l]
  have ezh : X - k * ((Nl : ℝ) / 2 ^ 42) =
      (X - k * L / 4096) + k * (L / 4096 - (Nl : ℝ) / 2 ^ 42) := by ring
  have hzha : |X - k * ((Nl : ℝ) / 2 ^ 42)| ≤ 1 / 5700 := by
    rw [ezh]; refine (abs_add_le _ _).trans ?_; linarith only [hzt, hdh]
  obtain ⟨fzh, vzh⟩ := subM_spec m hx fp1 (by
    rw [vp1]; exact big1023n (hzha.trans (by norm_num)))
  rw [vp1] at vzh
  have hzh : acnZh m x = ExecFloat.Binary.sub x
      (ExecFloat.Binary.mul (acnKd m x) (d64 F64.Inst.En.wL2H) m) m := rfl
  rw [← hzh] at fzh vzh
  have ezh' := weakM (by
    have := roundAtM_err m (X - k * ((Nl : ℝ) / 2 ^ 42))
    rwa [← vzh] at this)
  have hzhe : |val (acnZh m x) - (X - k * ((Nl : ℝ) / 2 ^ 42))| ≤ 1 / 5700 / 4503599627370496 + 1 / 2 ^ 199 := by
    linarith only [ezh', hzha]
  have hzhv : |val (acnZh m x)| ≤ 1 / 5699 := by
    have := abs_le_of_sub hzhe; linarith only [this, hzha]
  -- `p2 = kd·L2L`
  have hkl : |(k : ℝ) * l2l| ≤ 4190002 * (1 / 2 ^ 43) := pm hka hl2l
  obtain ⟨fp2, ep2, -⟩ := rm_mul (A := 4190002) (B := 1 / 2 ^ 43) m hkdf fL
    (by rw [hkdv]; exact hka) (by rw [vL]; exact hl2l) (by norm_num)
  have ep2' := weakM ep2
  rw [hkdv, vL] at ep2'
  set p2 := ExecFloat.Binary.mul (acnKd m x) (d64 F64.Inst.En.wL2L) m with hp2d
  have ep2'' : |val p2 - k * l2l| ≤ 1 / 2 ^ 72 := by
    have h := mul_le_mul_of_nonneg_left hkl (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ep2', h]
  have hp2v : |val p2| ≤ 1 / 2 ^ 20 := by
    have := abs_le_of_sub ep2''; linarith only [this, hkl]
  -- `z`
  have hsa : |val (acnZh m x) - val p2| ≤ 1 / 5650 := (abs_sub _ _).trans (by
    linarith only [hzhv, hp2v])
  obtain ⟨fz, vz⟩ := subM_spec m fzh fp2 (big1023n (hsa.trans (by norm_num)))
  have hz : acnZ m x = ExecFloat.Binary.sub (acnZh m x) p2 m := rfl
  rw [← hz] at fz vz
  have ez' := weakM (by
    have := roundAtM_err m (val (acnZh m x) - val p2)
    rwa [← vz] at this)
  -- the whole
  have hdl : |(k : ℝ) * (L / 4096 - ((Nl : ℝ) / 2 ^ 42 + l2l))| ≤ 4190002 * (1 / 2 ^ 96) := by
    refine pm hka ?_; rw [abs_sub_comm]; exact hl2
  have hsz : |val (acnZh m x) - val p2 - (X - k * L / 4096)| ≤
      1 / 5700 / 4503599627370496 + 1 / 2 ^ 71 := by
    have e : val (acnZh m x) - val p2 - (X - k * L / 4096) =
        (val (acnZh m x) - (X - k * ((Nl : ℝ) / 2 ^ 42))) - (val p2 - k * l2l) +
          k * (L / 4096 - ((Nl : ℝ) / 2 ^ 42 + l2l)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_sub (val (acnZh m x) - (X - k * ((Nl : ℝ) / 2 ^ 42))) (val p2 - k * l2l)
    linarith only [this, hzhe, ep2'', hdl]
  have hsa' : |val (acnZh m x) - val p2| ≤ 1 / 5890 := by
    have := abs_le_of_sub hsz; linarith only [this, hzt]
  refine ⟨k, hk1, hk2, hmod, fz, ?_, hzt⟩
  have h := abs_sub_le (val (acnZ m x)) (val (acnZh m x) - val p2) (X - k * L / 4096)
  have b1 := mul_le_mul_of_nonneg_left hsa' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  linarith only [h, ez', hsz, b1]

end Mathri.Exp
