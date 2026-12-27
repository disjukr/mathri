/-
The end of the FMA-free programs of every rounding mode of the binary64 `log`, `log2` and `log10`
(`lna_end`), and the correctly rounded (`lnaCRFn_spec`) and faithful (`lnaPNFn_spec`) programs.
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.Sizes
public import Mathri.Log.F64.AnyMode.CrKer
import Mathri.Log.F64.AnyMode.NoFma.Err
import Mathri.Log.F64.CR.FastKer
import Mathri.Log.F64.CR.FastTable
import Mathri.Log.F64.CR.FastPoly
import Mathri.F64.ModeDD
import Mathri.F64.ModeOut
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Special
import Mathri.IR.LinMode
import Mathri.Log2.F64.P1.Spec
import Mathri.Log2.F64.Red

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log.LFN Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The end -/

/-- `h`. -/
noncomputable def lnaHi (m : Mode) (s t : Binary64) : Binary64 := ExecFloat.Binary.add s t m

/-- `l`. -/
noncomputable def lnaLw (m : Mode) (P : LFWords) (v s t a : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.mul v v m)
    (lnaQ m P v (ExecFloat.Binary.mul v v m)) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub s (lnaHi m s t) m) t m) a m) m

/-- The width of the test. -/
noncomputable def lnaE (m : Mode) (P : LFWords) (v h : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.mul v v m) (d64 (lnaW P)) m)
    (ExecFloat.Binary.mul (lfAbs h) (d64 lnaW67) m) m

/-- What the programs need of `h`, `l` and the width `e`, for a result `Y`. -/
structure LNAEnd (h l e : Binary64) (Y M : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  fe : Fin64 e
  e0 : 0 ≤ val e
  e1 : val e ≤ 1
  hl : |val l| ≤ 1
  hH : |val h| ≤ 2 ^ 11
  hm : |val h + val l - Y| + (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 ≤ val e
  hδ : |val h + val l - Y| ≤ 30 / 2 ^ 53 * M / 21 + M / 2 ^ 67
  hM0 : 1 / 2 ^ 60 ≤ M
  hM1 : M ≤ 1101
  hlh : |val l| ≤ |val h| / 4
  hh : 99 / 100 * M ≤ |val h|
  hY : 96 / 100 * M ≤ |Y|
  hY1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Y|
  hY2 : |Y| ≤ 2 ^ (900 : ℤ)
  hew : val e ≤ |val h| / 2 ^ 40

/-- A product and a sum, each rounded in the mode. -/
private theorem lna_step (m : Mode) {x y z : Binary64} {X Z : ℝ} (fx : Fin64 x) (fy : Fin64 y)
    (fz : Fin64 z) (hx : |val x| ≤ 1) (hy : |val y| ≤ X) (hz : |val z| ≤ Z) (hX : X ≤ 8)
    (hZ : Z ≤ 8) : Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.mul x y m) z m) ∧
      RndM2 (val (ExecFloat.Binary.add (ExecFloat.Binary.mul x y m) z m)) (val x * val y) (val z) := by
  have X0 := (abs_nonneg _).trans hy
  have p : |val x * val y| ≤ X := by
    rw [abs_mul]
    have := mul_le_mul hx hy (abs_nonneg _) zero_le_one; linarith only [this]
  obtain ⟨g, r⟩ := lcr_mul m fx fy (p.trans (hX.trans (by norm_num)))
  have bm := (r.abs_le p).2
  obtain ⟨g2, r2⟩ := lcr_add m g fz (by
    have := abs_add_le (val (ExecFloat.Binary.mul x y m)) (val z)
    linarith only [this, bm, hz, hX, hZ])
  exact ⟨g2, _, r, r2⟩

/-- **`v²` and the polynomial** in any mode. -/
theorem lna_poly (m : Mode) {P : LFWords} {G : ℝ → ℝ} {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G 0 B φ cE p0 p1 p2 p3 p4 p5) {v : Binary64} (fv : Fin64 v)
    (hv : |val v| ≤ 23 / 4000) :
    Fin64 (ExecFloat.Binary.mul v v m) ∧ RndM (val (ExecFloat.Binary.mul v v m)) (val v * val v) ∧
      |val (ExecFloat.Binary.mul v v m)| ≤ 1 ∧
      Fin64 (lnaQ m P v (ExecFloat.Binary.mul v v m)) ∧
      |val (lnaQ m P v (ExecFloat.Binary.mul v v m)) - quintR p0 p1 p2 p3 p4 p5 (val v)| ≤
        45 / 10 * (B : ℝ) / 2 ^ 53 ∧
      |val (lnaQ m P v (ExecFloat.Binary.mul v v m))| ≤ 102 / 100 * (B : ℝ) := by
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := hd
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace b0 := cast b0; replace b1 := cast b1
  replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  push_cast at hB0 hB1 b0 b1 b2 b3 b4 b5
  have b34 : ∀ {x : ℝ}, |x| ≤ B → |x| ≤ 1 := fun h => by linarith only [h, hB1]
  -- `v²`
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hv1 : |val v| ≤ 1 := hv.trans (by norm_num)
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lcr_mul m fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  set v2 := ExecFloat.Binary.mul v v m with hv2d
  have hv2 : |val v2| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  have bp : ∀ {x : Binary64} {q : ℚ}, val x = q → |(q : ℝ)| ≤ B → |val x| ≤ 1 :=
    fun h1 h2 => by rw [h1]; exact b34 h2
  obtain ⟨g1, r1⟩ := lna_step m (X := 1) (Z := 1) fv f5 f4 hv1 (bp w5 b5) (bp w4 b4) (by norm_num)
    (by norm_num)
  obtain ⟨g2, r2⟩ := lna_step m (X := 1) (Z := 1) fv f3 f2 hv1 (bp w3 b3) (bp w2 b2) (by norm_num)
    (by norm_num)
  obtain ⟨g4, r4⟩ := lna_step m (X := 1) (Z := 1) fv f1 f0 hv1 (bp w1 b1) (bp w0 b0) (by norm_num)
    (by norm_num)
  rw [w5, w4] at r1; rw [w3, w2] at r2; rw [w1, w0] at r4
  set t1 := ExecFloat.Binary.add (ExecFloat.Binary.mul v (d64 P.p5) m) (d64 P.p4) m with ht1d
  set t2 := ExecFloat.Binary.add (ExecFloat.Binary.mul v (d64 P.p3) m) (d64 P.p2) m with ht2d
  set t4 := ExecFloat.Binary.add (ExecFloat.Binary.mul v (d64 P.p1) m) (d64 P.p0) m with ht4d
  have small : ∀ {x : Binary64} {p q : ℝ}, RndM2 (val x) (val v * p) q → |p| ≤ B → |q| ≤ B →
      |val x| ≤ 2 := by
    intro x p q r hp hq
    have h1 : |val v * p| ≤ 3 / 4 := by
      rw [abs_mul]
      have := mul_le_mul hv1 hp (abs_nonneg _) zero_le_one
      linarith only [this, hB1]
    have := (r.abs_le h1 (hq.trans hB1) (by norm_num) (by norm_num)).2
    linarith only [this]
  have bt1 := small r1 b5 b4
  have bt2 := small r2 b3 b2
  have bt4 := small r4 b1 b0
  obtain ⟨g3, r3⟩ := lna_step m (X := 2) (Z := 2) fv2 g1 g2 hv2 bt1 bt2 (by norm_num) (by norm_num)
  set t3 := ExecFloat.Binary.add (ExecFloat.Binary.mul v2 t1 m) t2 m with ht3d
  have bt3 : |val t3| ≤ 8 := by
    have hv3 : |val v2| ≤ 1 / 2 ^ 13 := by
      have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
      linarith only [this]
    have h1 : |val v2 * val t1| ≤ 1 := by
      rw [abs_mul]
      have := mul_le_mul hv3 bt1 (abs_nonneg _) (by positivity); linarith only [this]
    have := (r3.abs_le h1 bt2 le_rfl le_rfl).2
    linarith only [this]
  obtain ⟨g5, r5⟩ := lna_step m (X := 8) (Z := 2) fv2 g3 g4 hv2 bt3 bt4 (by norm_num) (by norm_num)
  set q := ExecFloat.Binary.add (ExecFloat.Binary.mul v2 t3 m) t4 m with hqd
  obtain ⟨hqQ, hq, -⟩ := lna_quint hB0 hB1 hv' b0 b1 b2 b3 b4 b5 rv2 r1 r2 r4 r3 r5
  have eq : lnaQ m P v v2 = q := rfl
  rw [eq]
  exact ⟨fv2, rv2, hv2, g5, hqQ, hq⟩

set_option maxRecDepth 8000 in
/-- **The kernel's end**, in any mode. -/
theorem lna_end (m : Mode) {P : LFWords} {L : ℝ}
    {B φ cE p0 p1 p2 p3 p4 p5 : ℚ} (hP : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5)
    (hcE : decodes (lnaW P) (4 * cE / 2 ^ 53) = true)
    {v s t a : Binary64} {Y : ℝ} (F : LNAFront v s t a Y L) :
    LNAEnd (lnaHi m s t) (lnaLw m P v s t a) (lnaE m P v (lnaHi m s t)) Y |val s + val t| ∧
      (11 * (B : ℝ) + φ ≤ 99 / 10 → |val (lnaHi m s t) + val (lnaLw m P v s t a) - Y| ≤
        (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Y|) := by
  obtain ⟨fv, fs, ft, fa, hv, hsg, hsb, htb, hts, hM0, hvM, ha, hY⟩ := F
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := hd
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  obtain ⟨fE, wE⟩ := of_decodes hcE
  obtain ⟨f67, w67⟩ := of_decodes (w := lnaW67) (q := 1 / 2 ^ 67) (by decide +kernel)
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, -⟩, hc1⟩, hc⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace b0 := cast b0; replace b1 := cast b1
  replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  replace hφ := cast hφ; replace hc1 := cast hc1; replace hc := cast hc
  push_cast at hB0 hB1 b0 b1 b2 b3 b4 b5 hφ hc1 hc wE w67
  rw [add_zero] at hc
  have hB0' : 0 ≤ (B : ℝ) := le_trans (by norm_num) hB0
  have b34 : ∀ {x : ℝ}, |x| ≤ B → |x| ≤ 1 := fun h => by linarith only [h, hB1]
  have hG := hP.poly (val v) hv
  set st := val s + val t with hst
  have hst1 : |st| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have M0 := abs_nonneg st
  -- `h` and `e1`
  unfold lnaLw lnaE
  obtain ⟨fh, rh⟩ := lcr_add m fs ft (hst1.trans (by norm_num))
  rw [← hst] at rh
  change Fin64 (lnaHi m s t) at fh
  change RndM (val (lnaHi m s t)) st at rh
  have hh1 := rh.abs_le (le_refl |st|)
  have hH : |val (lnaHi m s t)| ≤ 1102 := by linarith only [hh1.2, hst1]
  have hg : OnGrid (val s - val (lnaHi m s t)) := by
    unfold lnaHi
    rw [(addM_spec m fs ft (hst1.trans (le_trans (by norm_num : (1101 : ℝ) ≤ 2 ^ (11 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))).2]
    rcases eq_or_ne (val s) 0 with h0 | h0
    · rw [h0, zero_add, roundAtM_of_onGrid m (onGrid_val ft), zero_sub]
      exact onGrid_neg (onGrid_val ft)
    · have hts' := hts.resolve_left h0
      refine f2s_first_onGrid m (onGrid_val fs) (onGrid_val ft) hts' ?_
      obtain ⟨n, hn⟩ := hsg
      have hn0 : n ≠ 0 := by
        intro h; rw [h, Int.cast_zero, zero_mul] at hn; exact h0 hn
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h2 : (2 : ℝ) ^ (-42 : ℤ) ≤ |val s| := by
        rw [hn, abs_mul, abs_of_pos (two_zpow_pos _)]
        exact le_mul_of_one_le_left (two_zpow_pos _).le h1
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h2
  set h := lnaHi m s t with hhd
  obtain ⟨fd, vd⟩ := subM_exact m fs fh (by
    have := abs_sub (val s) (val h)
    exact lna_big (show |val s - val h| ≤ 2 ^ 13 by linarith only [this, hsb, hH])) hg
  have hd1 : val (ExecFloat.Binary.sub s h m) + val t = st - val h := by rw [vd, hst]; ring
  have hsmall : |st - val h| ≤ 1 := by
    rw [abs_sub_comm]; linarith only [show |val h - st| ≤ |st| / 2 ^ 52 + 1 / 2 ^ 199 from rh, hst1]
  obtain ⟨fe1, re1⟩ := lcr_add m fd ft (by rw [hd1]; exact hsmall.trans (by norm_num))
  rw [hd1] at re1
  set e1 := ExecFloat.Binary.add (ExecFloat.Binary.sub s h m) t m with he1d
  have be1 : |val e1| ≤ 2 := by
    have := (re1.abs_le hsmall).2; linarith only [this]
  have ba : |val a| ≤ 1 := by linarith only [ha, hst1]
  obtain ⟨fl0, rl0⟩ := lcr_add m fe1 fa (by
    have := abs_add_le (val e1) (val a)
    exact le_trans this (by linarith only [be1, ba]))
  set l0 := ExecFloat.Binary.add e1 a m with hl0d
  have bl0 : |val l0| ≤ 4 := by
    have := (rl0.abs_le (X := 3) (by
      have := abs_add_le (val e1) (val a); linarith only [this, be1, ba])).2
    linarith only [this]
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hv1 : |val v| ≤ 1 := hv.trans (by norm_num)
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2, hv2, g5, hqQ, hq⟩ := lna_poly m hP fv hv
  set v2 := ExecFloat.Binary.mul v v m with hv2d
  set q := lnaQ m P v v2 with hqd
  have hq1 : |val q| ≤ 1 := hq.trans (by linarith only [hB1])
  obtain ⟨fl, rl⟩ := lna_step m (X := 1) (Z := 4) fv2 g5 fl0 hv2 hq1 bl0 (by norm_num) (by norm_num)
  set l := ExecFloat.Binary.add (ExecFloat.Binary.mul v2 q m) l0 m with hld
  -- the sum
  obtain ⟨c1, c2⟩ := lna_sum (M := |st|) (h := val h) (st := st) hB0' hB1 hW0 rfl hM0 rv2 hqQ hq hG
    rh re1 ha hY rl0 rl
  -- the width
  obtain ⟨fab, vab⟩ := lfAbs_spec fh
  have hab : |val (lfAbs h)| ≤ 1102 := by rw [vab, abs_abs]; exact hH
  have h67 : |val (d64 lnaW67)| ≤ 1 / 2 ^ 67 := by rw [w67, abs_of_nonneg (by positivity)]
  have hcE0 : 0 ≤ (cE : ℝ) := by linarith only [hc, hB0', hφ]
  have bE : |val (d64 (lnaW P))| ≤ 1 := by
    rw [wE, abs_of_nonneg (by positivity)]; linarith only [hc1]
  obtain ⟨fm1, rm1⟩ := lcr_mul m fv2 fE (by
    rw [abs_mul]
    have := mul_le_mul hv2 bE (abs_nonneg _) zero_le_one; exact this.trans (by norm_num))
  rw [wE] at rm1
  obtain ⟨fm2, rm2⟩ := lcr_mul m fab f67 (by
    rw [abs_mul]
    have := mul_le_mul hab h67 (abs_nonneg _) (by norm_num); exact this.trans (by norm_num))
  rw [vab, w67] at rm2
  have bm1 : |val (ExecFloat.Binary.mul v2 (d64 (lnaW P)) m)| ≤ 2 := by
    have := (rm1.abs_le (X := 1) (by
      rw [← wE, abs_mul]
      exact (mul_le_mul hv2 bE (abs_nonneg _) zero_le_one).trans (by norm_num))).2
    linarith only [this]
  have bm2 : |val (ExecFloat.Binary.mul (lfAbs h) (d64 lnaW67) m)| ≤ 2 := by
    have := (rm2.abs_le (X := 1) (by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
      have := mul_le_mul_of_nonneg_right hH (show (0 : ℝ) ≤ 1 / 2 ^ 67 by positivity)
      linarith only [this])).2
    linarith only [this]
  obtain ⟨fe, re⟩ := lcr_add m fm1 fm2 ((abs_add_le _ _).trans (by linarith only [bm1, bm2]))
  set e := ExecFloat.Binary.add (ExecFloat.Binary.mul v2 (d64 (lnaW P)) m)
    (ExecFloat.Binary.mul (lfAbs h) (d64 lnaW67) m) m with hed
  have hM1 : |st| ≤ 2 ^ 11 := hst1.trans (by norm_num)
  obtain ⟨e0, e1', em⟩ := lna_width (δ := |val h + val l - Y|) hB0' hφ hc hc1 hW0 hW1 rfl hM0 hM1 rv2
    rh rm1 rm2 re c1 c2
  have hBW : (B : ℝ) * (val v * val v) ≤ 3 / 4 * (1 / 2 ^ 14) := mul_le_mul hB1 hW1 hW0 (by norm_num)
  have bl : |val l| ≤ 1 := by linarith only [c2, hBW, hM1]
  -- the sizes against `M`
  have hWM : val v * val v ≤ |st| / 21 := hvM
  have hφB : 11 * (B : ℝ) + φ ≤ 30 := by linarith only [hc, hc1, hB0', hB1]
  have hφW : (11 * (B : ℝ) + φ) * (val v * val v) ≤ 30 * (|st| / 21) :=
    mul_le_mul hφB hWM hW0 (by norm_num)
  have hBWM : (B : ℝ) * (val v * val v) ≤ 3 / 4 * (|st| / 21) := mul_le_mul hB1 hWM hW0 (by norm_num)
  have hδf : |val h + val l - Y| ≤ 30 / 2 ^ 53 * |st| / 21 + |st| / 2 ^ 67 := by
    linarith only [c1, hφW, M0]
  have hlM : |val l| ≤ 4 / 100 * |st| := by linarith only [c2, hBWM, M0]
  have hhlo : 99 / 100 * |st| ≤ |val h| := by
    have a2 := abs_sub_abs_le_abs_sub st (val h)
    rw [abs_sub_comm] at a2
    have := show |val h - st| ≤ |st| / 2 ^ 52 + 1 / 2 ^ 199 from rh
    linarith only [a2, this, hM0]
  have hYlo : 96 / 100 * |st| ≤ |Y| := by
    have hQ : |quintR p0 p1 p2 p3 p4 p5 (val v)| ≤ 77 / 100 := by
      have := abs_sub_abs_le_abs_sub (quintR p0 p1 p2 p3 p4 p5 (val v)) (val q)
      rw [abs_sub_comm] at this
      linarith only [this, hqQ, hq, hB1]
    have hGb : |lfG L (val v)| ≤ 78 / 100 * (val v * val v) := by
      have h1 := abs_sub_abs_le_abs_sub (lfG L (val v)) (val v * val v * quintR p0 p1 p2 p3 p4 p5 (val v))
      rw [abs_sub_comm] at h1
      rw [abs_mul (val v * val v), abs_of_nonneg hW0] at h1
      have h2 := mul_le_mul_of_nonneg_left hQ hW0
      have h3 : (φ : ℝ) / 2 ^ 53 * (val v * val v) ≤ 30 / 2 ^ 53 * (val v * val v) :=
        mul_le_mul_of_nonneg_right (by linarith only [hφB, hB0']) hW0
      linarith only [h1, h2, h3, hG, hW0]
    have a1 := abs_sub_abs_le_abs_sub st Y
    have a2 : |st - Y| ≤ |val a| + |lfG L (val v)| + 6 * |st| / 2 ^ 70 := by
      have h1 := abs_sub (st + val a + lfG L (val v) - Y) (val a + lfG L (val v))
      rw [show st + val a + lfG L (val v) - Y - (val a + lfG L (val v)) = st - Y by ring] at h1
      have h2 := abs_add_le (val a) (lfG L (val v))
      linarith only [h1, h2, hY]
    linarith only [a1, a2, ha, hGb, hWM, M0]
  have hM900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 61 := by
    rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hY1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Y| := hM900.trans (le_trans (by linarith only [hM0]) hYlo)
  have hY2 : |Y| ≤ 2 ^ (900 : ℤ) := by
    have h1 : |Y| ≤ 2 ^ 13 := by
      have a1 := abs_sub_abs_le_abs_sub Y (val h + val l)
      rw [abs_sub_comm] at a1
      have a2 := abs_add_le (val h) (val l)
      linarith only [a1, a2, hH, bl, hδf, hst1, M0]
    refine h1.trans ?_
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hew : val e ≤ |val h| / 2 ^ 40 := by
    have hv3 : |val v2| ≤ |st| / 20 := by
      have := (rv2.abs_le (X := |st| / 21) (by rw [abs_of_nonneg hW0]; exact hWM)).2
      linarith only [this, hM0]
    have x1 : |val v2 * (4 * (cE : ℝ) / 2 ^ 53)| ≤ |st| / 2 ^ 45 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (cE : ℝ) / 2 ^ 53)]
      have := mul_le_mul hv3 (show 4 * (cE : ℝ) / 2 ^ 53 ≤ 64 / 2 ^ 53 by linarith only [hc1])
        (by positivity) (by positivity)
      linarith only [this, M0]
    have x2 : |(|val h|) * (1 / 2 ^ 67)| ≤ |st| / 2 ^ 60 := by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
      have := (rh.abs_le (le_refl |st|)).2
      linarith only [this, hM0]
    have y1 := (rm1.abs_le x1).2
    have y2 := (rm2.abs_le x2).2
    have y3 := (re.abs_le (X := |st| / 2 ^ 44) (by
      refine (abs_add_le _ _).trans ?_; linarith only [y1, y2, hM0])).2
    have := le_abs_self (val e)
    linarith only [this, y3, hhlo, hM0]
  refine ⟨⟨fh, fl, fe, e0, e1', bl, hH.trans (by norm_num), em, hδf, hM0, hst1,
    by linarith only [hlM, hhlo, M0], hhlo, hYlo, hY1, hY2, hew⟩, fun hB => ?_⟩
  have h9 : (11 * (B : ℝ) + φ) * (val v * val v) ≤ 99 / 10 * (|st| / 21) :=
    mul_le_mul hB hWM hW0 (by norm_num)
  linarith only [c1, h9, hYlo, M0]

end Mathri.Log
