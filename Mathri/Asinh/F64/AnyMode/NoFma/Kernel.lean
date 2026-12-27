/-
The kernel of the FMA-free `asinh`, `acosh` and `atanh` in any rounding mode: that of the FMA-free
`log_cr` (`Mathri.Log.lnaV`, ...) on `th`, with `n/q ~= tl/th` added to its low part. `h + l` is within
`(2^-54 - 2^-60)·|T|` of `T = log th + n/q` (to `2^-66`), and within the width `w` of the test.
-/
module

public import Mathri.Asinh.F64.AnyMode.NoFma.Fn
public import Mathri.Asinh.F64.AnyMode.NoFma.Err
public import Mathri.Log.F64.CR.NoFma.Data
public import Mathri.Log.F64.CR.FastEnd
public import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.F64.Split
import Mathri.Log.F64.AnyMode.NoFma.Sizes
import Mathri.Log.F64.AnyMode.NoFma.Err
import Mathri.Log.F64.AnyMode.CrKer
import Mathri.Log.F64.CR.FastData
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Asinh.NF

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Log2 Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `h`. -/
noncomputable def kH (m : Mode) (th : Binary64) : Binary64 :=
  ExecFloat.Binary.add (lnaS m KP th) (lnaV m KP th) m

/-- `l`. -/
noncomputable def kL (m : Mode) (th n q : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (lnaV2 m KP th) (lnaQ m KP (lnaV m KP th) (lnaV2 m KP th)) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub (lnaS m KP th) (kH m th) m)
      (lnaV m KP th) m) (ExecFloat.Binary.add (lnaLo m KP th) (ExecFloat.Binary.div n q m) m) m) m

/-- `w`. -/
noncomputable def kW (m : Mode) (th : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (lnaV2 m KP th) (d64 (wV KP)) m)
    (ExecFloat.Binary.mul (lfAbs (kH m th)) (d64 wH) m) m

/-- The sign `sx` on `x`. -/
def kSgn (sx : BitVec 64) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ^^^ sx).toNat

/-- The factor of `atanh`. -/
noncomputable def kHalf (m : Mode) (half : Bool) (x : Binary64) : Binary64 :=
  if half then ExecFloat.Binary.mul x (d64 wHalfAt) m else x

/-- **The kernel**, as the program computes it. -/
theorem nfKerIR_evalM (half : Bool) (m : Mode) (pool : Nat → Binary32) (sx : BitVec 64)
    (th n q : Binary64) :
    (nfKerIR KP half).evalM m pool (.cons sx (.cons q (.cons n (.cons th .nil)))) =
      (kHalf m half (kSgn sx (kH m th)), kHalf m half (kSgn sx (kL m th n q)),
        kHalf m half (kW m th), ()) := by
  have hc : ∀ {Γ' : List Ty} (c : Prop) [Decidable c] (a b : Exp Γ' .f64) (ρ' : Env Γ'),
      (if c then a else b).evalM m pool ρ' = if c then a.evalM m pool ρ' else b.evalM m pool ρ' := by
    intro Γ' c _ a b ρ'; split_ifs <;> rfl
  have hh : ∀ {Γ' : List Ty} (a : Exp Γ' .f64) (ρ' : Env Γ'),
      (hi27IR a).evalM m pool ρ' = hi (a.evalM m pool ρ') 27 := by
    intro Γ' a ρ'
    have h := hi27IR_eval (Γ := [.f64]) (v# 0) pool (.cons (a.evalM m pool ρ') .nil)
    exact h
  cases half <;> (unfold nfKerIR; simp only [Exp.evalM, l64TabIR, hh, hc, Env.get, Bool.false_eq_true, ↓reduceIte]; rfl)

/-! ## The analysis -/

/-- What the consumers need of `h`, `l` and `w` for a value `T`. -/
structure NK (h l w : Binary64) (T : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  fw : Fin64 w
  w0 : 0 ≤ val w
  w1 : val w ≤ 1
  hm : |val h + val l - T| + (|val l| + val w) / 2 ^ 52 + 1 / 2 ^ 197 ≤ val w
  hw : val w ≤ |val h| / 2 ^ 41
  hl : |val l| ≤ |val h| / 4
  hH : |val h| ≤ 2 ^ 11
  l1 : |val l| ≤ 1
  hY1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |T|
  hY2 : |T| ≤ 2 ^ 11
  hf : |val h + val l - T| + 1 / 2 ^ 900 ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T|

/-- What halving `h`, `l` and `w` needs besides. -/
structure NKS (h l w : Binary64) (T : ℝ) : Prop where
  hl : |val l| ≤ |val h| / 8
  hm : |val h + val l - T| + (2 * |val l| + 8 * val w) / 2 ^ 52 + 1 / 2 ^ 196 ≤ val w
  hf : |val h + val l - T| + |val l| / 2 ^ 52 + 1 / 2 ^ 400 ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T|

set_option maxRecDepth 8000 in
private theorem k_spec' {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly KP (lfG 1) 0 B φ cE p0 p1 p2 p3 p4 p5) (hBv : B ≤ 500001 / 1000000)
    (hφv : φ ≤ 1363 / 1000) (m : Mode) {th n q : Binary64} {T : ℝ} (fth : Fin64 th) (fn : Fin64 n)
    (fq : Fin64 q) (hth : 1 + 1 / 2 ^ 40 ≤ val th) (hq : 1 / 2 ≤ |val q|) (hn : |val n| ≤ 2 ^ 20)
    (hd : |val n / val q| ≤ Real.log (val th) / 2 ^ 17)
    (hT : |T - (Real.log (val th) + val n / val q)| ≤ Real.log (val th) / 2 ^ 66) :
    NK (kH m th) (kL m th n q) (kW m th) T ∧ NKS (kH m th) (kL m th n q) (kW m th) T ∧
      (2 : ℝ) ^ (-70 : ℤ) ≤ |T| := by
  have h1th : (1 : ℝ) ≤ val th := le_trans (by norm_num) hth
  have hne : val th ≠ 1 := fun h => by rw [h] at hth; norm_num at hth
  have hnorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ val th :=
    le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) h1th
  have F := lna_front m (e := true) (Mathri.Log.F64.CR.NoFma.Data.all) (fun _ => rfl) fth hnorm hne
  rw [div_one] at F
  have eT : lnaT m true KP Mathri.Log.F64.CR.NoFma.Data.N th = lnaV m KP th := by
    unfold lnaT; exact ite_eq_left rfl
  have eA : lnaA m true KP Mathri.Log.F64.CR.NoFma.Data.N th = lnaLo m KP th := by
    unfold lnaA; exact ite_eq_left rfl
  obtain ⟨⟨fv, fs, -, fa, hv, hsg, hsb, htb, hts, hM0, hvM, -, -⟩, hY, ha⟩ := F
  rw [eT] at htb hts hM0 hvM hY ha
  rw [eA] at ha hY fa
  unfold kH kL kW kH
  -- names
  set v := lnaV m KP th with hvd
  set s := lnaS m KP th with hsd
  set a := lnaLo m KP th with had
  set L := Real.log (val th) with hLd
  set st := val s + val v with hst
  have M0 := abs_nonneg st
  have hst1 : |st| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have hL0 : 0 ≤ L := Real.log_nonneg h1th
  have hLlo : 1 / 2 ^ 41 ≤ L := by
    have h1 := Real.one_sub_inv_le_log_of_pos (lt_of_lt_of_le one_pos h1th)
    have h2 : (val th)⁻¹ ≤ 1 - 1 / 2 ^ 41 := by
      rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le one_pos h1th)]
      have := mul_le_mul_of_nonneg_left hth (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 41)
      exact le_trans (by norm_num) this
    linarith only [h1, h2]
  -- the polynomial
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1
  push_cast at hB0 hB1
  have hBv' : (B : ℝ) ≤ 500001 / 1000000 := by
    have := cast hBv; push_cast at this; exact this
  have hφv' : (φ : ℝ) ≤ 1363 / 1000 := by
    have := cast hφv; push_cast at this; exact this
  have hB00 : (0 : ℝ) ≤ B := le_trans (by norm_num) hB0
  have hG := hP.poly (val v) hv
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hv1 : |val v| ≤ 1 := hv.trans (by norm_num)
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, g5, hqQ, hqb, hv2, rv2⟩ := k_poly hP m fv hv'
  have ev2 : lnaV2 m KP th = ExecFloat.Binary.mul v v m := rfl
  rw [ev2]
  set v2 := ExecFloat.Binary.mul v v m with hv2d
  have hv2' : |val v2| ≤ 1 := hv2.trans (by norm_num)
  set Q := lnaQ m KP v v2 with hQd
  -- `h`, `s - h`, `e1`, `d`, `a'`, `l0`, `l`
  obtain ⟨fh, rh⟩ := lcr_add m fs fv (hst1.trans (by norm_num))
  rw [← hst] at rh
  set h := ExecFloat.Binary.add s v m with hhd
  have bh : |val h| ≤ 1102 := by
    have := (rh.abs_le (le_refl |st|)).2; linarith only [this, hst1]
  have hg : OnGrid (val s - val h) := by
    rw [hhd, (addM_spec m fs fv (lna_big (hst1.trans (by norm_num)))).2]
    rcases eq_or_ne (val s) 0 with h0 | h0
    · rw [h0, zero_add, roundAtM_of_onGrid m (onGrid_val fv), zero_sub]
      exact onGrid_neg (onGrid_val fv)
    · have hts' := hts.resolve_left h0
      refine f2s_first_onGrid m (onGrid_val fs) (onGrid_val fv) hts' ?_
      obtain ⟨k, hk⟩ := hsg
      have hk0 : k ≠ 0 := by
        intro h; rw [h, Int.cast_zero, zero_mul] at hk; exact h0 hk
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : (2 : ℝ) ^ (-42 : ℤ) ≤ |val s| := by
        rw [hk, abs_mul, abs_of_pos (two_zpow_pos _)]
        exact le_mul_of_one_le_left (two_zpow_pos _).le h1
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h2
  obtain ⟨fsh, vsh⟩ := subM_exact m fs fh (by
    have := abs_sub (val s) (val h)
    exact lna_big (by linarith only [this, hsb, bh])) hg
  have hd1 : val (ExecFloat.Binary.sub s h m) + val v = st - val h := by rw [vsh, hst]; ring
  have hsmall : |st - val h| ≤ 1 := by
    rw [abs_sub_comm]; linarith only [show |val h - st| ≤ |st| / 2 ^ 52 + 1 / 2 ^ 199 from rh, hst1]
  obtain ⟨fe1, re1⟩ := lcr_add m fsh fv (by rw [hd1]; exact hsmall.trans (by norm_num))
  rw [hd1] at re1
  set e1 := ExecFloat.Binary.add (ExecFloat.Binary.sub s h m) v m with he1d
  have hq0 : val q ≠ 0 := fun h0 => by rw [h0, abs_zero] at hq; norm_num at hq
  have hnq : |val n / val q| ≤ 2 ^ 21 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hq0)]
    have : (2 : ℝ) ^ 21 = 2 ^ 20 * 2 := by norm_num
    linarith only [hn, hq, this]
  obtain ⟨fd, ed⟩ := divM_err m fn fq hq0 (hnq.trans (by norm_num))
  have rd : RndM (val (ExecFloat.Binary.div n q m)) (val n / val q) := by
    have h2 : 2 * η ≤ 1 / 2 ^ 199 := by
      have h3 : (1 : ℝ) / 2 ^ 199 = 2 * (1 / 2 ^ 200) := by norm_num
      rw [h3]; exact mul_le_mul_of_nonneg_left η_le (by norm_num)
    rw [u_eq] at ed
    unfold RndM
    linarith only [ed, h2]
  set d := ExecFloat.Binary.div n q m with hdd
  -- `M` against `log th`
  set G := lfG 1 (val v) with hGd
  have hGb : |G| ≤ 4 / 100 * |st| := by
    have h1 := abs_sub_abs_le_abs_sub G (val v * val v * quintR p0 p1 p2 p3 p4 p5 (val v))
    rw [abs_sub_comm] at h1
    have hQb : |quintR p0 p1 p2 p3 p4 p5 (val v)| ≤ 52 / 100 := by
      have := abs_sub_abs_le_abs_sub (quintR p0 p1 p2 p3 p4 p5 (val v)) (val Q)
      rw [abs_sub_comm] at this
      linarith only [this, hqQ, hqb, hBv']
    rw [abs_mul (val v * val v), abs_of_nonneg hW0] at h1
    have h2 := mul_le_mul_of_nonneg_left hQb hW0
    have h3 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hφv' (by positivity : (0 : ℝ) ≤ 2 ^ 53)) hW0
    linarith only [h1, h2, h3, hG, hvM, hW0]
  have hY' : |st + val a + G - L| ≤ 8 * |st| / 2 ^ 70 :=
    le_trans hY (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) M0) (by positivity))
  have hLM : 95 / 100 * |st| ≤ L ∧ L ≤ 105 / 100 * |st| := by
    have h1 := abs_le.1 hY'
    have h2 := abs_le.1 hGb
    have h3 := abs_le.1 ha
    have hst0 : 0 ≤ st := by
      by_contra hn'
      rw [not_le] at hn'
      rw [abs_of_neg hn'] at h1 h2 h3 hM0
      linarith only [h1.1, h2.2, h3.2, hn', hL0, hM0]
    rw [abs_of_nonneg hst0] at h1 h2 h3 ⊢
    constructor
    · linarith only [h1.2, h2.1, h3.1, hst0]
    · linarith only [h1.1, h2.2, h3.2, hst0]
  -- `a'`
  have bd : |val n / val q| ≤ |st| / 2 ^ 16 := by
    have := hd; linarith only [this, hLM.2, M0]
  have bad : |val a + val d| ≤ |st| / 2 ^ 15 * (999 / 1000) := by
    have h1 := (rd.abs_le bd).2
    have h2 := abs_add_le (val a) (val d)
    linarith only [h1, h2, ha, hM0]
  obtain ⟨fa', ra'⟩ := lcr_add m fa fd (bad.trans (by linarith only [hst1]))
  set a' := ExecFloat.Binary.add a d m with ha'd
  have ba' : |val a'| ≤ |st| / 2 ^ 15 := by
    have := (ra'.abs_le bad).2; linarith only [this, hM0]
  have be1 : |val e1| ≤ 1 := by
    have := (re1.abs_le (X := |st| / 2 ^ 52 + 1 / 2 ^ 199) (by rw [abs_sub_comm]; exact rh)).2
    linarith only [this, hst1]
  have bas : |val a'| ≤ 1 := ba'.trans (by linarith only [hst1])
  obtain ⟨fl0, rl0⟩ := lcr_add m fe1 fa' ((abs_add_le _ _).trans (by linarith only [be1, bas]))
  set l0 := ExecFloat.Binary.add e1 a' m with hl0d
  have bl0 : |val l0| ≤ 4 := by
    have := (rl0.abs_le (X := 2) ((abs_add_le _ _).trans (by linarith only [be1, bas]))).2
    linarith only [this]
  have hQ1 : |val Q| ≤ 1 := hqb.trans (by linarith only [hBv'])
  obtain ⟨fl, rl⟩ := k_step m (X := 1) (Z := 4) fv2 g5 fl0 hv2' hQ1 bl0 (by norm_num) (by norm_num)
  change Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.mul v2 Q m) l0 m) at fl
  change RndM2 (val (ExecFloat.Binary.add (ExecFloat.Binary.mul v2 Q m) l0 m)) (val v2 * val Q)
    (val l0) at rl
  set l := ExecFloat.Binary.add (ExecFloat.Binary.mul v2 Q m) l0 m with hld
  obtain ⟨c1, c2⟩ := k_sum (M := |st|) (h := val h) (st := st) hB00 hB1 hW0 rfl
    hM0 rv2 hqQ hqb hG rh re1 ba' rfl rl0 rl
  -- the error against `T`
  have hε : |st + val a' + G - T| ≤ 40 * |st| / 2 ^ 70 := by
    have e : st + val a' + G - T = (st + val a + G - L) + (val a' - (val a + val d)) +
        (val d - val n / val q) - (T - (L + val n / val q)) := by ring
    rw [e]
    have h1 := abs_sub ((st + val a + G - L) + (val a' - (val a + val d)) + (val d - val n / val q))
      (T - (L + val n / val q))
    have h2 := abs_add_le ((st + val a + G - L) + (val a' - (val a + val d))) (val d - val n / val q)
    have h3 := abs_add_le (st + val a + G - L) (val a' - (val a + val d))
    have h4 : |val a' - (val a + val d)| ≤ |val a + val d| / 2 ^ 52 + 1 / 2 ^ 199 := ra'
    have h5 : |val d - val n / val q| ≤ |val n / val q| / 2 ^ 52 + 1 / 2 ^ 199 := rd
    linarith only [h1, h2, h3, h4, h5, bad, bd, hY', hT, hLM.2, hM0, M0]
  have hδ : |val h + val l - T| ≤ 7 / 2 ^ 53 * (val v * val v) + 70 / 2 ^ 70 * |st| := by
    have h1 := abs_sub_le (val h + val l) (st + val a' + G) T
    have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show 11 * (B : ℝ) + φ ≤ 7 by linarith only [hBv', hφv']) (by positivity : (0 : ℝ) ≤ 2 ^ 53)) hW0
    linarith only [h1, h2, c1, hε]
  -- the width
  have hW2 : val v * val v ≤ |st| / 21 := hvM
  have g1 : |val h| ≤ |st| + |st| / 2 ^ 52 + 1 / 2 ^ 199 := (rh.abs_le (le_refl |st|)).2
  have g2 : |st| - |st| / 2 ^ 52 - 1 / 2 ^ 199 ≤ |val h| := by
    have := abs_sub_abs_le_abs_sub st (val h)
    rw [abs_sub_comm] at this
    have h2 : |val h - st| ≤ |st| / 2 ^ 52 + 1 / 2 ^ 199 := rh
    linarith only [this, h2]
  have dv : |val v2 - val v * val v| ≤ val v * val v / 2 ^ 52 + 1 / 2 ^ 199 := by
    have := rv2; rwa [RndM, abs_of_nonneg hW0] at this
  obtain ⟨fw, wlo, whi⟩ := k_width m fv2 fh hv2' dv hW0 hW1 g1 g2 hM0 hst1 bh
  set w := ExecFloat.Binary.add (ExecFloat.Binary.mul v2 (d64 (wV KP)) m)
    (ExecFloat.Binary.mul (lfAbs h) (d64 wH) m) m with hwd
  have w00 : 0 ≤ val w := le_trans (add_nonneg (mul_nonneg (by norm_num) hW0) (by positivity)) wlo
  have bl : |val l| ≤ |st| / 25 := by
    have h1 := mul_le_mul_of_nonneg_right hBv' hW0
    linarith only [c2, h1, hW2, M0]
  have hTM : 94 / 100 * |st| ≤ |T| ∧ |T| ≤ 106 / 100 * |st| := by
    have h1 := abs_sub_abs_le_abs_sub T L
    have h2 := abs_sub_abs_le_abs_sub L T
    rw [abs_sub_comm L T] at h2
    have h3 : |T - L| ≤ |st| / 2 ^ 15 := by
      have e : T - L = (T - (L + val n / val q)) + val n / val q := by ring
      rw [e]
      have := abs_add_le (T - (L + val n / val q)) (val n / val q)
      linarith only [this, hT, bd, hLM.2, M0]
    rw [abs_of_nonneg hL0] at h1 h2
    constructor
    · linarith only [h2, h3, hLM.1, M0]
    · linarith only [h1, h3, hLM.2, M0]
  obtain ⟨fin1, fin2, fin3, fin4, fin5, fin6, fin7, fin8, fin9, fin10, fin11, fin12, fin13⟩ :=
    k_tail (w := val w) (by exact_mod_cast hB00 : (0 : ℝ) ≤ B) hBv' hW0 hW1 hM0 hst1 hW2 hδ c2
      wlo whi g2 bh hTM
  exact ⟨⟨fh, fl, fw, w00, fin1, fin2, fin3, fin4, fin5, fin6, fin7, fin8, fin9⟩,
    ⟨fin10, fin11, fin12⟩, fin13⟩

/-- **The kernel** in any mode: `T` within `2^-66` of `log th + n/q`, `n/q` small against it. -/
theorem k_spec (m : Mode) {th n q : Binary64} {T : ℝ} (fth : Fin64 th) (fn : Fin64 n) (fq : Fin64 q)
    (hth : 1 + 1 / 2 ^ 40 ≤ val th) (hq : 1 / 2 ≤ |val q|) (hn : |val n| ≤ 2 ^ 20)
    (hd : |val n / val q| ≤ Real.log (val th) / 2 ^ 17)
    (hT : |T - (Real.log (val th) + val n / val q)| ≤ Real.log (val th) / 2 ^ 66) :
    NK (kH m th) (kL m th n q) (kW m th) T ∧ NKS (kH m th) (kL m th n q) (kW m th) T ∧
      (2 : ℝ) ^ (-70 : ℤ) ≤ |T| :=
  k_spec' Mathri.Log.F64.CR.FastData.poly le_rfl le_rfl m fth fn fq hth hq hn hd hT

end Mathri.Asinh.NF
