/-
What the two classes need of the double-double of `log |x|`, in every rounding mode.
-/
module

public import Mathri.Lgamma.F64.AnyMode.NoFma.Model
public import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.Log.F64.AnyMode.NoFma.Sizes
import Mathri.Log.F64.CR.FastData
import Mathri.F64.Mode
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Lgamma.F64.AnyMode.NoFma

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Tgamma
open Mathri.Tgamma.F64.AnyMode.NoFma (f2sM f2sM_spec)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The kernel of `log` -/

private theorem hcE : decodes (lnaW P) (4 * (33 / 8 : ℚ) / 2 ^ 53) = true := by decide +kernel

/-- The kernel at any normal `a ≠ 1`. -/
theorem lna_gen (m : Mode) {a : Binary64} (fa : Fin64 a) (hn : 2 ^ (-1022 : ℤ) ≤ val a)
    (h1 : val a ≠ 1) :
    (∃ M, LNAEnd (lnaH m true P N a) (lnaL m true P N a)
        (lnaE m P (lnaV m P a) (lnaH m true P N a)) (Real.log (val a)) M) ∧
      |val (lnaL m true P N a)| ≤ 3 / 2 ^ 11 ∧
      val (lnaE m P (lnaV m P a) (lnaH m true P N a)) ≤
        1 / 2 ^ 63 + |val (lnaH m true P N a)| / 2 ^ 66 ∧
      |val (lnaH m true P N a) - Real.log (val a)| ≤ 1 / 2 ^ 7 := by
  obtain ⟨F, -, -⟩ := lna_front m Mathri.Log.F64.CR.NoFma.Data.all (fun _ => rfl) fa hn h1
  have E := (lna_end m Mathri.Log.F64.CR.FastData.poly hcE F).1
  have eH : lnaH m true P N a = lnaHi m (lnaS m P a) (lnaT m true P N a) := rfl
  have eL : lnaL m true P N a =
      lnaLw m P (lnaV m P a) (lnaS m P a) (lnaT m true P N a) (lnaA m true P N a) := rfl
  rw [eH, eL]
  rw [← div_one (Real.log (val a))]
  obtain ⟨fv, fs, ft, fat, hv, -, hsb, htb, -, -, -, ha, hY⟩ := F
  set v := lnaV m P a
  set s := lnaS m P a
  set t := lnaT m true P N a
  set at' := lnaA m true P N a
  set h := lnaHi m s t with hh
  set l := lnaLw m P v s t at'
  set Y := Real.log (val a) / 1 with hYd
  -- `h` against `s + t`
  have st : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  obtain ⟨-, hr⟩ := addM_err m fs ft (st.trans (le_trans (by norm_num : (1101 : ℝ) ≤ 2 ^ (11 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  have hr' : |val h - (val s + val t)| ≤ 1 / 2 ^ 41 := by
    refine hr.trans ?_
    have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
    have e0 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
    rw [u0]
    have := mul_le_mul_of_nonneg_left st (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * 1101 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [this, e0, n]
  -- `log(1 + v) - v`
  have G : |lfG 1 (val v)| ≤ 1 / 2 ^ 13 := by
    unfold lfG
    rw [div_one]
    obtain ⟨v1, v2⟩ := abs_le.1 hv
    have p : 0 < 1 + val v := by linarith only [v1]
    have up := Real.log_le_sub_one_of_pos p
    have lo := Real.one_sub_inv_le_log_of_pos p
    have q : val v - 2 * val v ^ 2 ≤ 1 - (1 + val v)⁻¹ := by
      rw [show 1 - (1 + val v)⁻¹ = val v / (1 + val v) by field_simp; ring, le_div_iff₀ p]
      have : 0 ≤ val v ^ 2 * (1 + 2 * val v) :=
        mul_nonneg (sq_nonneg _) (by linarith only [v1])
      nlinarith only [this]
    have v3 : val v ^ 2 ≤ (23 / 4000) ^ 2 := sq_le_sq' (by linarith only [v1]) v2
    have n : 2 * (23 / 4000 : ℝ) ^ 2 ≤ 1 / 2 ^ 13 := by norm_num
    rw [abs_le]
    have nn : (23 / 4000 : ℝ) ^ 2 * 2 ≤ 1 / 2 ^ 13 := by norm_num
    constructor <;> linarith only [up, lo, q, v3, nn]
  have ab : |val at'| ≤ 9 / 2 ^ 13 := by
    refine ha.trans ?_
    have n : (1101 : ℝ) / 2 ^ 20 ≤ 9 / 2 ^ 13 := by norm_num
    exact (div_le_div_of_nonneg_right st (by positivity)).trans n
  have hs : |val h - Y| ≤ 11 / 2 ^ 13 - 1 / 2 ^ 20 := by
    have e : val h - Y = (val h - (val s + val t)) + (val s + val t + val at' + lfG 1 (val v) - Y)
        - val at' - lfG 1 (val v) := by ring
    have y' : |val s + val t + val at' + lfG 1 (val v) - Y| ≤ 1 / 2 ^ 50 := by
      refine hY.trans ?_
      have n : 6 * (1101 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 50 := by norm_num
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) n
      linarith only [st]
    have n : (1 : ℝ) / 2 ^ 41 + 1 / 2 ^ 50 + 9 / 2 ^ 13 + 1 / 2 ^ 13 ≤ 11 / 2 ^ 13 - 1 / 2 ^ 20 := by
      norm_num
    rw [e]
    refine (abs_sub _ _).trans (le_trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hr' y')) ab)) G) n)
  -- the width
  have we : val (lnaE m P v h) ≤ 1 / 2 ^ 63 + |val h| / 2 ^ 66 := by
    have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
    have e0 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
    have v1 : |val v| ≤ 1 := hv.trans (by norm_num)
    have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 13 → |z| ≤ 2 ^ (1023 : ℤ) := lna_big
    have vv : |val v * val v| ≤ 1 / 2 ^ 14 := by
      rw [abs_mul]
      refine (mul_le_mul hv hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
    obtain ⟨f2, r2⟩ := mulM_err m fv fv (big (vv.trans (by norm_num)))
    set v2 := ExecFloat.Binary.mul v v m
    have b2 : |val v2| ≤ 1 / 2 ^ 13 := by
      have := abs_le_of_sub r2
      rw [u0] at this
      have n : (1 : ℝ) / 2 ^ 14 + 1 / 2 ^ 52 * (1 / 2 ^ 14) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 13 := by
        norm_num
      have := mul_le_mul_of_nonneg_left vv (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
      linarith only [‹|val v2| ≤ _›, this, vv, e0, n]
    have b2' : |val v2| ≤ 34 / 1000000 := by
      have := abs_le_of_sub r2
      rw [u0] at this
      have vv' : |val v * val v| ≤ (23 / 4000) ^ 2 := by
        rw [abs_mul, pow_two]; exact mul_le_mul hv hv (abs_nonneg _) (by norm_num)
      have n : (23 / 4000 : ℝ) ^ 2 + 1 / 2 ^ 52 * (23 / 4000) ^ 2 + 1 / 2 ^ 1000 ≤ 34 / 1000000 := by
        norm_num
      have := mul_le_mul_of_nonneg_left vv' (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
      linarith only [‹|val v2| ≤ _›, this, vv', e0, n]
    obtain ⟨fc, wc⟩ := of_decodes hcE
    have cW : val (d64 (lnaW P)) = 33 / 2 / 2 ^ 53 := by
      unfold d64; rw [wc]; push_cast; ring
    obtain ⟨f7, w7⟩ : Fin64 (d64 lnaW67) ∧ val (d64 lnaW67) = ((1 / 2 ^ 67 : ℚ) : ℝ) :=
      of_decodes (by decide +kernel)
    have w7' : val (d64 lnaW67) = 1 / 2 ^ 67 := by rw [w7]; push_cast; ring
    have fh : Fin64 h := E.fh
    obtain ⟨fabs, vabs⟩ : Fin64 (lfAbs h) ∧ val (lfAbs h) = |val h| := by
      have e : lfAbs h = ExecFloat.Binary.abs h := by
        rw [abs_eq_word]
        unfold lfAbs
        congr 1
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
        exact Nat.and_two_pow_sub_one_eq_mod _ 63
      rw [e]; exact ⟨abs_fin fh, val_abs fh⟩
    have p1 : |val v2 * val (d64 (lnaW P))| ≤ 34 / 1000000 * (33 / 2 / 2 ^ 53) := by
      rw [abs_mul, cW, abs_of_nonneg (show (0 : ℝ) ≤ 33 / 2 / 2 ^ 53 by positivity)]
      exact mul_le_mul_of_nonneg_right b2' (by positivity)
    obtain ⟨g1, s1⟩ := mulM_err m f2 fc (big (p1.trans (by norm_num)))
    have hH : |val h| ≤ 2 ^ 11 := E.hH
    have p2 : |val (lfAbs h) * val (d64 lnaW67)| = |val h| / 2 ^ 67 := by
      rw [vabs, w7', abs_mul, abs_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 67 by positivity)]
      ring
    have p2b : |val h| / 2 ^ 67 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hH.trans (by norm_num)
    obtain ⟨g2, s2⟩ := mulM_err m fabs f7 (big (by rw [p2]; exact p2b.trans (by norm_num)))
    set t1 := ExecFloat.Binary.mul v2 (d64 (lnaW P)) m
    set t2 := ExecFloat.Binary.mul (lfAbs h) (d64 lnaW67) m
    have c1 : |val t1| ≤ 600 / 1000000 / 2 ^ 53 := by
      have := abs_le_of_sub s1
      rw [u0] at this
      have := mul_le_mul_of_nonneg_left p1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
      have n : (34 : ℝ) / 1000000 * (33 / 2 / 2 ^ 53) +
          1 / 2 ^ 52 * (34 / 1000000 * (33 / 2 / 2 ^ 53)) + 1 / 2 ^ 1000 ≤
          600 / 1000000 / 2 ^ 53 := by norm_num
      linarith only [‹|val t1| ≤ _›, this, p1, e0, n]
    have c2 : |val t2| ≤ |val h| / 2 ^ 67 + |val h| / 2 ^ 119 + 1 / 2 ^ 1000 := by
      have := abs_le_of_sub s2
      rw [u0, p2] at this
      have e : (1 : ℝ) / 2 ^ 52 * (|val h| / 2 ^ 67) = |val h| / 2 ^ 119 := by ring
      linarith only [this, e, e0]
    have sum : |val t1 + val t2| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_
      have n : (600 : ℝ) / 1000000 / 2 ^ 53 ≤ 1 := by norm_num
      have m' : |val h| / 2 ^ 119 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hH.trans (by norm_num)
      have k : (1 : ℝ) / 2 ^ 1000 ≤ 0.5 := by norm_num
      linarith only [c1, c2, n, m', k, p2b]
    obtain ⟨g3, s3⟩ := addM_err m g1 g2 (big (sum.trans (by norm_num)))
    change val (ExecFloat.Binary.add t1 t2 m) ≤ _
    have := le_of_abs_le s3
    rw [u0] at this
    have q1 := le_abs_self (val t1)
    have q2 := le_abs_self (val t2)
    have q3 := mul_le_mul_of_nonneg_left (abs_add_le (val t1) (val t2))
      (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have q4 := le_abs_self (val (ExecFloat.Binary.add t1 t2 m) - (val t1 + val t2))
    have r := abs_le_of_sub s3
    have h0 := abs_nonneg (val h)
    have n1 : (600 : ℝ) / 1000000 / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 2 / 2 ^ 1000 ≤ 1 / 2 ^ 63 := by
      norm_num
    have n2 : |val h| * ((1 / 2 ^ 67 + 1 / 2 ^ 119) * (1 + 1 / 2 ^ 52)) ≤ |val h| * (1 / 2 ^ 66) :=
      mul_le_mul_of_nonneg_left (by norm_num) h0
    have n3 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 1000 := by norm_num
    have lin : val (ExecFloat.Binary.add t1 t2 m) ≤
        (|val t1| + |val t2|) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000 := by
      linarith only [q1, q2, q3, q4, this, e0]
    have mono := mul_le_mul_of_nonneg_right (add_le_add c1 c2)
      (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by positivity)
    linarith only [lin, mono, n1, n2, n3]
  have E' : LNAEnd h l (lnaE m P v h) Y |val s + val t| := E
  have hb : |val h| ≤ |Y| + 1 := by
    have := abs_le_of_sub hs
    have n : (11 : ℝ) / 2 ^ 13 - 1 / 2 ^ 20 ≤ 1 := by norm_num
    linarith only [this, n]
  have y1 : |Y| ≤ 1103 := by
    have d : |Y| ≤ |val h| + |val h - Y| := by
      have := abs_sub (val h) (val h - Y); rwa [sub_sub_cancel] at this
    have : |val h| ≤ 1101 + 1 := by
      have b := abs_le_of_sub hr'
      have n : (1 : ℝ) / 2 ^ 41 ≤ 1 := by norm_num
      linarith only [b, st, n]
    have n : (11 : ℝ) / 2 ^ 13 - 1 / 2 ^ 20 ≤ 0.9 := by norm_num
    linarith only [d, hs, n, this]
  have dd : |val h + val l - Y| ≤ val (lnaE m P v h) := by
    have hm := E'.hm
    have a0 : 0 ≤ (|val l| + val (lnaE m P v h)) / 2 ^ 52 :=
      div_nonneg (add_nonneg (abs_nonneg _) E'.e0) (by positivity)
    have : (0 : ℝ) < 1 / 2 ^ 199 := by positivity
    linarith only [hm, a0, this]
  have bl : |val l| ≤ 3 / 2 ^ 11 := by
    have e : val l = (val h + val l - Y) - (val h - Y) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have w1 : val (lnaE m P v h) ≤ 1 / 2 ^ 63 + 1102 / 2 ^ 66 := by
      refine we.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity)))
      have n : (1 : ℝ) / 2 ^ 41 ≤ 1 := by norm_num
      have b := abs_le_of_sub hr'
      linarith only [b, st, n]
    have n : (1 : ℝ) / 2 ^ 63 + 1102 / 2 ^ 66 + (11 / 2 ^ 13 - 1 / 2 ^ 20) ≤ 3 / 2 ^ 11 := by
      norm_num
    linarith only [dd, hs, w1, n]
  exact ⟨⟨_, E'⟩, bl, we, hs.trans (by norm_num)⟩

/-- What the body needs of `h + l` of the kernel at `a`. -/
theorem log_dd (m : Mode) {a : Binary64} (fa : Fin64 a) (hn : 2 ^ (-1022 : ℤ) ≤ val a)
    (hL : 48 ≤ |Real.log (val a)|) :
    Fin64 (lnaH m true P N a) ∧ Fin64 (lnaL m true P N a) ∧
      |val (lnaL m true P N a)| ≤ 3 / 2 ^ 11 ∧
      |val (lnaH m true P N a) + val (lnaL m true P N a) - Real.log (val a)| ≤
        1 / 2 ^ 63 + |Real.log (val a)| / 2 ^ 65 ∧
      |val (lnaH m true P N a) - Real.log (val a)| ≤ 1 / 2 ^ 7 := by
  have h1 : val a ≠ 1 := fun c => by rw [c, Real.log_one, abs_zero] at hL; norm_num at hL
  obtain ⟨⟨M, E⟩, bl, we, hs⟩ := lna_gen m fa hn h1
  set h := lnaH m true P N a
  set l := lnaL m true P N a
  set Y := Real.log (val a)
  have dd : |val h + val l - Y| ≤ val (lnaE m P (lnaV m P a) h) := by
    have hm := E.hm
    have a0 : 0 ≤ (|val l| + val (lnaE m P (lnaV m P a) h)) / 2 ^ 52 :=
      div_nonneg (add_nonneg (abs_nonneg _) E.e0) (by positivity)
    have : (0 : ℝ) < 1 / 2 ^ 199 := by positivity
    linarith only [hm, a0, this]
  have hb : |val h| ≤ |Y| + 1 := by
    have := abs_le_of_sub hs
    have n : (1 : ℝ) / 2 ^ 7 ≤ 1 := by norm_num
    linarith only [this, n]
  have dd' : |val h + val l - Y| ≤ 1 / 2 ^ 63 + |Y| / 2 ^ 65 := by
    have h48 : 48 ≤ |Y| := hL
    refine dd.trans (we.trans (add_le_add le_rfl ?_))
    have : |val h| ≤ |Y| * 2 := by linarith only [hb, h48]
    refine (div_le_div_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    ring
  exact ⟨E.fh, E.fl, bl, dd', hs⟩

end Mathri.Lgamma.F64.AnyMode.NoFma
