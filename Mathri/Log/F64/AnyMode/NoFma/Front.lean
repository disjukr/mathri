/-
The front of the FMA-free kernel of the binary64 logarithms in any rounding mode (`Mathri.Log.lnaV`,
`lnaS`, ...): `v`, `s` and `t` have the values of the round-to-nearest ones
(`Mathri.Log.LFN.lfRedN_spec`), since they are exact, and `a` is within `|s + t|/2^70` of its own
(`lna_front`).
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.Fn
public import Mathri.Log.F64.AnyMode.CrSpec
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Log.F64.CR.FastPoly
import Mathri.Log.F64.CR.FastLn
import Mathri.Log2.F64.Red

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log.LFN Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `v` in the mode `m`. -/
noncomputable def lnaV (m : Mode) (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.mul (hi (lfZ x) 27)
    (l64Tab P.R (lfI x)) m) (d64 wMOne64) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.sub (lfZ x) (hi (lfZ x) 27) m) (l64Tab P.R (lfI x)) m) m

/-- `kk` as a binary64, in the mode `m`. -/
noncomputable def lnaKf (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (lfK x + 0x4330000000000000#64).toNat)
    (d64 0x4330000000000000) m

/-- `lo` in the mode `m`. -/
noncomputable def lnaLo (m : Mode) (P : LFWords) (x : Binary64) : Binary64 :=
  if P.wCL = 0 then l64Tab P.Ll (lfI x)
  else ExecFloat.Binary.add (ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCL) m) (l64Tab P.Ll (lfI x)) m

/-- `s` in the mode `m`. -/
noncomputable def lnaS (m : Mode) (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (if P.wCH = 0x3ff0000000000000 then lnaKf m x
    else ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCH) m) (l64Tab P.Lh (lfI x)) m

/-- `t` in the mode `m`. -/
noncomputable def lnaT (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 :=
  if e then lnaV m P x else ExecFloat.Binary.mul (hi (lnaV m P x) 27) (d64 N.c0h) m

/-- `a` in the mode `m`. -/
noncomputable def lnaA (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 :=
  if e then lnaLo m P x else
    ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.sub (lnaV m P x)
      (hi (lnaV m P x) 27) m) (d64 N.c0h) m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul (lnaV m P x) (d64 N.c0l) m) (lnaLo m P x) m) m

/-- `h = s + t`. -/
noncomputable def lnaH (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (lnaS m P x) (lnaT m e P N x) m

/-- `v²`. -/
noncomputable def lnaV2 (m : Mode) (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (lnaV m P x) (lnaV m P x) m

/-- The polynomial. -/
noncomputable def lnaQ (m : Mode) (P : LFWords) (v v2 : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul v2
    (ExecFloat.Binary.add (ExecFloat.Binary.mul v2
      (ExecFloat.Binary.add (ExecFloat.Binary.mul v (d64 P.p5) m) (d64 P.p4) m) m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul v (d64 P.p3) m) (d64 P.p2) m) m) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul v (d64 P.p1) m) (d64 P.p0) m) m

/-- The tail `l`. -/
noncomputable def lnaL (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (lnaV2 m P x) (lnaQ m P (lnaV m P x) (lnaV2 m P x)) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub (lnaS m P x) (lnaH m e P N x) m)
      (lnaT m e P N x) m) (lnaA m e P N x) m) m

/-- **The kernel in the mode `m`**, as the program binds it. -/
theorem lnaCore_evalM (e : Bool) (P : LFWords) (N : LFWordsN) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (lfCoreNIR e P N body).evalM m pool (.cons x ρ) = body.evalM m pool
      (.cons (lnaL m e P N x) (.cons (lnaV2 m P x) (.cons (lnaH m e P N x)
        (.cons (lnaA m e P N x) (.cons (lnaT m e P N x) (.cons (lnaS m P x) (.cons (lnaV m P x)
          (.cons (lnaLo m P x) (.cons (lnaKf m x) (.cons (l64Tab P.R (lfI x)) (.cons (hi (lfZ x) 27)
            (.cons (lfZ x) (.cons (lfI x) (.cons (lfK x)
              (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd)
                (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x ρ))))))))))))))))) := by
  unfold lfCoreNIR
  have hc : ∀ {Γ' : List Ty} (c : Prop) [Decidable c] (a b : Exp Γ' .f64) (ρ' : Env Γ'),
      (if c then a else b).evalM m pool ρ' = if c then a.evalM m pool ρ' else b.evalM m pool ρ' := by
    intro Γ' c _ a b ρ'; split_ifs <;> rfl
  have hh : ∀ {Γ' : List Ty} (a : Exp Γ' .f64) (ρ' : Env Γ'),
      (hi27IR a).evalM m pool ρ' = hi (a.evalM m pool ρ') 27 := by
    intro Γ' a ρ'
    have h := hi27IR_eval (Γ := [.f64]) (v# 0) pool (.cons (a.evalM m pool ρ') .nil)
    exact h
  simp only [Exp.evalM, l64TabIR, hh, hc, Env.get]
  rfl

/-! ## The exact operations -/

private theorem small_grid {x D : ℝ} {n e : ℤ} (hD : 0 < D) (hx : x = n * 2 ^ e)
    (he : (2 : ℝ) ^ e = 1 / D) (hn : |x| ≤ 2 ^ 40 / D) (h : -1074 ≤ e) : OnGrid x := by
  rw [hx, he, abs_mul, abs_of_pos (by positivity : 0 < 1 / D), mul_one_div,
    div_le_div_iff_of_pos_right hD] at hn
  rw [hx]
  refine onGrid_of_int n e ?_ h
  have : |(n : ℝ)| < 2 ^ 53 := hn.trans_lt (by norm_num)
  rw [← Int.cast_abs] at this; exact_mod_cast this

/-- The parts of the split product (`Mathri.Log.LFN`). -/
private theorem split_grid {z zh r : ℝ} (hz1 : 7 / 10 ≤ z) (hz2 : z ≤ 141 / 100) (hzg : OnGrid z)
    {M e b : ℤ} (hM : zh = M * 2 ^ e) (hMb : |M| < 2 ^ 26) (hl : |z - zh| ≤ 1 / 2 ^ 25 * z)
    (hb : r = b * 2 ^ (-8 : ℤ)) (hr0 : 0 < r) (hr1 : r ≤ 3 / 2) :
    OnGrid (zh * r) ∧ OnGrid (zh * r - 1) ∧ OnGrid ((z - zh) * r) := by
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hzh1 : 69 / 100 ≤ zh := by linarith only [l2, hz1, hz2]
  have hzh2 : zh ≤ 142 / 100 := by linarith only [l1, hz2, hz1]
  have he : -26 ≤ e := by
    by_contra hc
    have h1 : (2 : ℝ) ^ e ≤ 1 / 2 ^ 27 := by
      rw [show (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (M : ℝ) ≤ 2 ^ 26 := by exact_mod_cast (le_abs_self M).trans hMb.le
    have h3 := mul_le_mul h2 h1 (by positivity) (by norm_num)
    rw [← hM] at h3
    linarith only [h3, hzh1]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, e = -26 + n := ⟨(e + 26).toNat, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, zh = N * 2 ^ (-26 : ℤ) := ⟨M * 2 ^ n, by
    rw [hM, hn, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring⟩
  obtain ⟨a, ha⟩ := exists_int_of_le hzg (-1) (by
    rw [abs_of_pos (by linarith only [hz1])]; norm_num; linarith only [hz1])
  rw [show (-1 : ℤ) - 52 = -53 by norm_num] at ha
  have e1 : zh * r = ((N * b : ℤ) : ℝ) * 2 ^ (-34 : ℤ) := by
    rw [hN, hb]; push_cast; norm_num; ring
  have e2 : zh * r - 1 = ((N * b - 2 ^ 34 : ℤ) : ℝ) * 2 ^ (-34 : ℤ) := by
    rw [hN, hb]; push_cast; norm_num; ring
  have e3 : (z - zh) * r = (((a - N * 2 ^ 27) * b : ℤ) : ℝ) * 2 ^ (-61 : ℤ) := by
    rw [ha, hN, hb]; push_cast; norm_num; ring
  have p34 : (2 : ℝ) ^ (-34 : ℤ) = 1 / 2 ^ 34 := by norm_num
  have p61 : (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 := by norm_num
  have b1 : 0 ≤ zh * r := mul_nonneg (by linarith only [hzh1]) hr0.le
  have b2 : zh * r ≤ 142 / 100 * (3 / 2) :=
    mul_le_mul hzh2 hr1 hr0.le (by norm_num)
  have b3 : |(z - zh) * r| ≤ 1 / 2 ^ 25 * (141 / 100) * (3 / 2) := by
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul (hl.trans (by linarith only [hz2])) hr1 hr0.le (by norm_num)
  have b1' : |zh * r| ≤ 3 := abs_le.2 ⟨by linarith only [b1], by linarith only [b2]⟩
  have b2' : |zh * r - 1| ≤ 3 := abs_le.2 ⟨by linarith only [b1], by linarith only [b2]⟩
  exact ⟨small_grid (by norm_num) e1 p34 (b1'.trans (by norm_num)) (by norm_num),
    small_grid (by norm_num) e2 p34 (b2'.trans (by norm_num)) (by norm_num),
    small_grid (by norm_num) e3 p61 (b3.trans (by norm_num)) (by norm_num)⟩

theorem lna_big {x : ℝ} (h : |x| ≤ 2 ^ 13) : |x| ≤ 2 ^ (1023 : ℤ) := h.trans (by
  rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- `kk` is exact. -/
private theorem lna_kf (m : Mode) {x : Binary64} {k : ℤ} (hk : (lfK x).toNat = k + 1024)
    (hk1 : -1022 ≤ k) (hk2 : k ≤ 1024) : Fin64 (lnaKf m x) ∧ val (lnaKf m x) = k + 1024 := by
  have h : (lfK x).toNat ≤ 2048 := by omega
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x4330000000000000) (q := 2 ^ 52) (by decide +kernel)
  push_cast at vc
  have hw : (lfK x + 0x4330000000000000#64).toNat = 0x4330000000000000 + (lfK x).toNat := by
    rw [BitVec.toNat_add, show (0x4330000000000000#64).toNat = 0x4330000000000000 from rfl]; omega
  have hlt : 0x4330000000000000 + (lfK x).toNat < 2 ^ 63 := by omega
  have hf : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (0x4330000000000000 + (lfK x).toNat) :
      Binary64) = 0x4330000000000000 + (lfK x).toNat :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have f1 : Fin64 (ExecFloat.Binary.ofNatBits (0x4330000000000000 + (lfK x).toNat) : Binary64) :=
    (fin_iff_word64 _).2 (by rw [hf]; omega)
  have v1 : val (ExecFloat.Binary.ofNatBits (0x4330000000000000 + (lfK x).toNat) : Binary64) =
      2 ^ 52 + (lfK x).toNat := by
    rw [val_word f1 (by rw [hf]; omega), hf, ite_eq_left hlt, one_mul, Nat.mod_eq_of_lt hlt]
    unfold wordAbs
    rw [show (0x4330000000000000 + (lfK x).toNat) / 2 ^ 52 = 1075 by omega,
      show (0x4330000000000000 + (lfK x).toNat) % 2 ^ 52 = (lfK x).toNat by omega]
    push_cast; norm_num
  have hR : ((lfK x).toNat : ℝ) = k + 1024 := by exact_mod_cast hk
  have hq0 : (0 : ℝ) ≤ k + 1024 := by rw [← hR]; positivity
  have hq1 : (k : ℝ) + 1024 ≤ 2048 := by rw [← hR]; exact_mod_cast h
  have hgk : OnGrid ((k : ℝ) + 1024) := by
    have := onGrid_int (k + 1024) (by rw [abs_lt]; constructor <;> omega)
    exact_mod_cast this
  unfold lnaKf
  rw [hw]
  obtain ⟨g, w⟩ := subM_exact m f1 fc (by
    rw [v1, vc, hR, add_sub_cancel_left]; exact lna_big (by
      rw [abs_of_nonneg hq0]; linarith only [hq1]))
    (by rw [v1, vc, hR, add_sub_cancel_left]; exact hgk)
  exact ⟨g, by rw [w, v1, vc, hR, add_sub_cancel_left]⟩

/-- `v`, `kk` and `s` in the mode `m` are those of round-to-nearest; `lo` is close to its own. -/
theorem lna_vals (m : Mode) {P : LFWords} {L : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    {x : Binary64} {k : ℤ} {r : ℝ} (h : LFRed P L x k r) :
    Fin64 (lnaV m P x) ∧ val (lnaV m P x) = val (lfVN P x) ∧
      Fin64 (lnaS m P x) ∧ val (lnaS m P x) = val (lfSN P x) ∧
      Fin64 (lnaLo m P x) ∧
      |val (lnaLo m P x) - val (lfLoN P x)| ≤ |val (lfSN P x)| / 2 ^ 72 + 1 / 2 ^ 190 := by
  obtain ⟨vv, pre⟩ := lfRedN_spec hL1 hL2 h
  have eV : val (lfVN P x) = val (lfZ x) * val (l64Tab P.R (lfI x)) - 1 := by
    rw [vv, h.vz, h.vR, h.hX]; ring
  obtain ⟨fm1, vm1⟩ := of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
  push_cast at vm1
  have fz := h.fz
  have hz1 : 7 / 10 ≤ val (lfZ x) := by rw [h.vz]; exact h.hz.1
  have hz2 : val (lfZ x) ≤ 141 / 100 := by rw [h.vz]; exact h.hz.2
  have hz0 : 0 < val (lfZ x) := by linarith only [hz1]
  obtain ⟨b, hb⟩ := h.hr8
  have hr0 : 0 < val (l64Tab P.R (lfI x)) := by rw [h.vR]; exact h.hr0
  have hr1 : val (l64Tab P.R (lfI x)) ≤ 3 / 2 := by rw [h.vR]; exact h.hr1
  obtain ⟨fh, ⟨M, e, hM, hMb, -⟩, hlg, hl, -⟩ := hi_spec fz (Or.inr (by
    rw [abs_of_pos hz0]
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (by norm_num; linarith only [hz1]))) 27 ⟨by norm_num, by norm_num⟩
  rw [abs_of_pos hz0, show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hl
  obtain ⟨g1, g2, g3⟩ := split_grid hz1 hz2 (onGrid_val fz) hM (by simpa using hMb) hl
    (h.vR.trans hb) hr0 hr1
  have fR := h.fR
  have bh : |val (hi (lfZ x) 27)| ≤ 2 := by
    obtain ⟨l1, l2⟩ := abs_le.1 hl
    exact abs_le.2 ⟨by linarith only [l2, hz1, hz2], by linarith only [l1, hz1, hz2]⟩
  have br : |val (l64Tab P.R (lfI x))| ≤ 3 / 2 := by rw [abs_of_pos hr0]; exact hr1
  have b1 : |val (hi (lfZ x) 27) * val (l64Tab P.R (lfI x))| ≤ 3 := by
    rw [abs_mul]
    have := mul_le_mul bh br (abs_nonneg _) (by norm_num); linarith only [this]
  have bl : |val (lfZ x) - val (hi (lfZ x) 27)| ≤ 1 := hl.trans (by linarith only [hz2])
  have b2 : |(val (lfZ x) - val (hi (lfZ x) 27)) * val (l64Tab P.R (lfI x))| ≤ 3 / 2 := by
    rw [abs_mul]
    have := mul_le_mul bl br (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨f1, v1⟩ := mulM_exact m fh fR (lna_big (b1.trans (by norm_num))) g1
  have b3 : |val (hi (lfZ x) 27) * val (l64Tab P.R (lfI x)) + -1| ≤ 4 := by
    have := abs_add_le (val (hi (lfZ x) 27) * val (l64Tab P.R (lfI x))) (-1)
    rw [abs_neg, abs_one] at this; linarith only [this, b1]
  obtain ⟨f2, v2⟩ := addM_exact m f1 fm1 (lna_big (by rw [v1, vm1]; exact b3.trans (by norm_num)))
    (by rw [v1, vm1, ← sub_eq_add_neg]; exact g2)
  rw [v1, vm1, ← sub_eq_add_neg] at v2
  obtain ⟨f3, v3⟩ := subM_exact m fz fh (lna_big (bl.trans (by norm_num))) hlg
  obtain ⟨f4, v4⟩ := mulM_exact m f3 fR (lna_big (by rw [v3]; exact b2.trans (by norm_num)))
    (by rw [v3]; exact g3)
  rw [v3] at v4
  have esum : val (hi (lfZ x) 27) * val (l64Tab P.R (lfI x)) - 1 +
      (val (lfZ x) - val (hi (lfZ x) 27)) * val (l64Tab P.R (lfI x)) =
      val (lfZ x) * val (l64Tab P.R (lfI x)) - 1 := by ring
  have hg : OnGrid (val (lfZ x) * val (l64Tab P.R (lfI x)) - 1) := by rw [← eV]; exact onGrid_val pre.fv
  have bv : |val (lfZ x) * val (l64Tab P.R (lfI x)) - 1| ≤ 1 := by
    rw [← eV]; exact pre.hv.trans (by norm_num)
  obtain ⟨f5, v5⟩ := addM_exact m f2 f4 (lna_big (by rw [v2, v4, esum]; exact bv.trans (by norm_num)))
    (by rw [v2, v4, esum]; exact hg)
  rw [v2, v4, esum, ← eV] at v5
  -- `kk`
  obtain ⟨ch, cl, lh, ll, fCH, vCH, fCL, vCL, fLh, vLh, fLl, vLl, ⟨n, hn⟩, hch0, hch1, hcl, hll, vs, -⟩ :=
    h.parts
  have hk1 := h.hk1
  have hk2 := h.hk2
  have hkk : (lfK x).toNat ≤ 2048 := by have := h.hk; omega
  have vk' : val (lnKf0 (lfK x)) = k + 1024 := by
    rw [(lnKf0_spec hkk).2]; exact_mod_cast h.hk
  have hq0 : (0 : ℝ) ≤ k + 1024 := by
    have : (0 : ℤ) ≤ k + 1024 := by omega
    exact_mod_cast this
  have hq1 : (k : ℝ) + 1024 ≤ 2048 := by
    have : (k : ℤ) + 1024 ≤ 2048 := by omega
    exact_mod_cast this
  obtain ⟨fk, vk⟩ := lna_kf m h.hk h.hk1 h.hk2
  -- `s`
  have hg' : OnGrid ((k + 1024) * ch) := by
    rw [hn, show ((k : ℝ) + 1024) * (n * 2 ^ (-42 : ℤ)) =
      (((k + 1024) * n : ℤ) : ℝ) * 2 ^ (-42 : ℤ) by push_cast; ring]
    refine onGrid_of_int_le _ _ ?_ (by norm_num)
    have h1 : (n : ℝ) ≤ 2 ^ 42 := by
      rw [hn, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at hch1; linarith only [hch1]
    have h2 : n ≤ 2 ^ 42 := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ n := by
      rw [hn, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at hch0; linarith only [hch0]
    have h4 : 0 ≤ n := by exact_mod_cast h3
    rw [abs_of_nonneg (mul_nonneg (by omega) h4)]
    calc (k + 1024) * n ≤ 2048 * 2 ^ 42 := mul_le_mul (by omega) h2 h4 (by norm_num)
      _ = 2 ^ 53 := by norm_num
  have bg : |((k : ℝ) + 1024) * ch| ≤ 2 ^ 12 := by
    rw [abs_of_nonneg (mul_nonneg hq0 hch0)]
    have := mul_le_mul hq1 hch1 hch0 (by norm_num); linarith only [this]
  have one1 : val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨-, w1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    rw [w1]; norm_num
  have eS : val (lfSN P x) = (k + 1024) * ch + lh := by
    have key : ∀ a : Binary64, Fin64 a → val a = (k + 1024) * ch →
        val (a + l64Tab P.Lh (lfI x)) = val (lfS P x) := by
      intro a fa va
      have e' : val a + val (l64Tab P.Lh (lfI x)) = val (lfS P x) := by rw [va, vLh, vs]
      obtain ⟨-, w⟩ := add_ok fa fLh (show |val a + val (l64Tab P.Lh (lfI x))| ≤ 2 ^ 64 by
        rw [e']; exact h.hsb.trans (by norm_num))
      rw [w, e']; exact roundAt_of_onGrid (onGrid_val h.fs)
    rw [← vs]
    unfold lfSN
    split_ifs with hc
    · refine key _ (lnKf0_spec hkk).1 ?_
      rw [← vCH, hc, one1, vk', mul_one]
    · obtain ⟨g, w⟩ := mul_ok (lnKf0_spec hkk).1 fCH (show |val (lnKf0 (lfK x)) * val (d64 P.wCH)| ≤
          2 ^ 64 by rw [vk', vCH]; exact bg.trans (by norm_num))
      rw [vk', vCH, roundAt_of_onGrid hg'] at w
      exact key _ g w
  have hs : Fin64 (lnaS m P x) ∧ val (lnaS m P x) = val (lfSN P x) := by
    have key : ∀ a : Binary64, Fin64 a → val a = (k + 1024) * ch →
        Fin64 (ExecFloat.Binary.add a (l64Tab P.Lh (lfI x)) m) ∧
          val (ExecFloat.Binary.add a (l64Tab P.Lh (lfI x)) m) = val (lfSN P x) := by
      intro a fa va
      have e' : val a + val (l64Tab P.Lh (lfI x)) = val (lfSN P x) := by rw [va, vLh, eS]
      obtain ⟨g, w⟩ := addM_exact m fa fLh (lna_big (by
        rw [e']; exact pre.hsb.trans (by norm_num))) (by rw [e']; exact onGrid_val pre.fs)
      exact ⟨g, w.trans e'⟩
    unfold lnaS
    split_ifs with hc
    · refine key _ fk ?_
      rw [← vCH, hc, one1, vk, mul_one]
    · obtain ⟨g, w⟩ := mulM_exact m fk fCH (lna_big (by rw [vk, vCH]; exact bg.trans (by norm_num)))
        (by rw [vk, vCH]; exact hg')
      rw [vk, vCH] at w
      exact key _ g w
  -- `lo`
  have hlo : Fin64 (lnaLo m P x) ∧
      |val (lnaLo m P x) - val (lfLoN P x)| ≤ |val (lfSN P x)| / 2 ^ 72 + 1 / 2 ^ 190 := by
    unfold lnaLo lfLoN
    split_ifs with hc
    · refine ⟨fLl, ?_⟩
      rw [sub_self, abs_zero]; positivity
    · have hx : |((k : ℝ) + 1024) * cl| ≤ 1 / 2 ^ 31 := by
        rw [abs_mul, abs_of_nonneg hq0]
        have := mul_le_mul hq1 hcl (abs_nonneg _) (by norm_num); linarith only [this]
      have hll1 : |ll| ≤ 1 := by
        have h1 := abs_sub (ll + 1024 * cl) (1024 * cl)
        rw [show ll + 1024 * cl - 1024 * cl = ll by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1024)] at h1
        linarith only [h1, hll, hcl]
      have hX : |((k : ℝ) + 1024) * cl + ll| ≤ 1 / 2 ^ 30 := by
        have e : ((k : ℝ) + 1024) * cl + ll = k * cl + (ll + 1024 * cl) := by ring
        have hK : |(k : ℝ)| ≤ 1024 := by
          rw [abs_le]; constructor
          · exact_mod_cast (show -1024 ≤ k by omega)
          · exact_mod_cast hk2
        rw [e]
        have h1 := abs_add_le ((k : ℝ) * cl) (ll + 1024 * cl)
        rw [abs_mul] at h1
        have := mul_le_mul hK hcl (abs_nonneg _) (by norm_num)
        linarith only [h1, this, hll]
      obtain ⟨g, w⟩ := lcr_mul m fk fCL (by
        rw [vk, vCL]; exact hx.trans (by norm_num))
      rw [vk, vCL] at w
      have bg1 := (w.abs_le hx).2
      have xb2 : |val (ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCL) m) + val (l64Tab P.Ll (lfI x))| ≤ 2 := by
        have := abs_add_le (val (ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCL) m))
          (val (l64Tab P.Ll (lfI x)))
        rw [vLl] at this ⊢
        linarith only [this, bg1, hll1]
      obtain ⟨g2, w2⟩ := lcr_add m g fLl (xb2.trans (by norm_num))
      rw [vLl] at w2
      obtain ⟨f', w'⟩ := lf_mul (lnKf0_spec hkk).1 fCL (show
        |val (lnKf0 (lfK x)) * val (d64 P.wCL)| ≤ 2 ^ 13 by
          rw [vk', vCL]; exact hx.trans (by norm_num))
      rw [vk', vCL] at w'
      have bf := (w'.abs_le hx).2
      have yb : |val (lnKf0 (lfK x) * d64 P.wCL) + val (l64Tab P.Ll (lfI x))| ≤ 2 := by
        have := abs_add_le (val (lnKf0 (lfK x) * d64 P.wCL)) (val (l64Tab P.Ll (lfI x)))
        rw [vLl] at this ⊢
        linarith only [this, bf, hll1]
      obtain ⟨f2', w2'⟩ := lf_add f' fLl (yb.trans (by norm_num))
      rw [vLl] at w2'
      refine ⟨g2, ?_⟩
      -- where `s = 0`, `k = 0` and everything is exact
      by_cases s0 : val (lfSN P x) = 0
      · have hk0 : k = 0 := h.hs0 (by rw [vs, ← eS, s0])
        have l0 : val (lnKf0 (lfK x) * d64 P.wCL + l64Tab P.Ll (lfI x)) = 0 := by
          rcases pre.hs with ⟨-, l0, -⟩ | ⟨s1, -⟩
          · unfold lfLoN at l0; rwa [ite_eq_right hc] at l0
          · rw [s0, abs_zero, zero_mul] at s1; norm_num at s1
        have gx : OnGrid (((k : ℝ) + 1024) * cl) := by
          rw [hk0, Int.cast_zero, zero_add]
          obtain ⟨M', e', hm, hm1, he⟩ := onGrid_val fCL
          rw [vCL] at hm
          refine ⟨M', e' + 10, ?_, hm1, by omega⟩
          rw [hm, zpow_add₀ (by norm_num)]; norm_num; ring
        obtain ⟨-, a1⟩ := mulM_exact m fk fCL (lna_big (by
          rw [vk, vCL]; exact hx.trans (by norm_num))) (by rw [vk, vCL]; exact gx)
        rw [vk, vCL] at a1
        obtain ⟨-, c1⟩ := mul_ok (lnKf0_spec hkk).1 fCL (show
          |val (lnKf0 (lfK x)) * val (d64 P.wCL)| ≤ 2 ^ 64 by
            rw [vk', vCL]; exact hx.trans (by norm_num))
        rw [vk', vCL, roundAt_of_onGrid gx] at c1
        have d : |((k : ℝ) + 1024) * cl + ll| ≤ 1 / 2 ^ 198 := by
          have d := w2'
          rw [l0, c1] at d
          unfold Rnd at d
          rw [zero_sub, abs_neg] at d
          have := abs_nonneg (((k : ℝ) + 1024) * cl + ll)
          linarith only [d, this]
        rw [a1] at w2
        have b2 := (w2.abs_le d).2
        rw [l0, sub_zero]
        refine b2.trans ?_
        rw [s0, abs_zero, zero_div, zero_add]; norm_num
      · have d1 := (w.abs_le hx).1
        have d3 := (w'.abs_le hx).1
        have m1 : |val (ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCL) m) + ll| ≤ 1 / 2 ^ 30 + 1 / 2 ^ 80 := by
          have := abs_add_le (((k : ℝ) + 1024) * cl + ll)
            (val (ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCL) m) - (k + 1024) * cl)
          rw [show ((k : ℝ) + 1024) * cl + ll + (val (ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCL) m) -
            (k + 1024) * cl) = val (ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCL) m) + ll by ring] at this
          linarith only [this, d1, hX]
        have m2 : |val (lnKf0 (lfK x) * d64 P.wCL) + ll| ≤ 1 / 2 ^ 30 + 1 / 2 ^ 80 := by
          have := abs_add_le (((k : ℝ) + 1024) * cl + ll)
            (val (lnKf0 (lfK x) * d64 P.wCL) - (k + 1024) * cl)
          rw [show ((k : ℝ) + 1024) * cl + ll + (val (lnKf0 (lfK x) * d64 P.wCL) - (k + 1024) * cl) =
            val (lnKf0 (lfK x) * d64 P.wCL) + ll by ring] at this
          linarith only [this, d3, hX]
        have d2 := (w2.abs_le m1).1
        have d4 := (w2'.abs_le m2).1
        have tri : ∀ a2 c2 a1 c1 X : ℝ, |a2 - c2| ≤ |a2 - (a1 + ll)| + |a1 - X| + |c2 - (c1 + ll)| +
            |c1 - X| := by
          intro a2 c2 a1 c1 X
          have h1 := abs_add_le ((a2 - (a1 + ll)) + (a1 - X)) (-((c2 - (c1 + ll)) + (c1 - X)))
          have h2 := abs_add_le (a2 - (a1 + ll)) (a1 - X)
          have h3 := abs_add_le (c2 - (c1 + ll)) (c1 - X)
          rw [abs_neg, show (a2 - (a1 + ll)) + (a1 - X) + -((c2 - (c1 + ll)) + (c1 - X)) = a2 - c2 by
            ring] at h1
          linarith only [h1, h2, h3]
        have t := tri (val (ExecFloat.Binary.add (ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCL) m)
            (l64Tab P.Ll (lfI x)) m)) (val (lnKf0 (lfK x) * d64 P.wCL + l64Tab P.Ll (lfI x)))
          (val (ExecFloat.Binary.mul (lnaKf m x) (d64 P.wCL) m)) (val (lnKf0 (lfK x) * d64 P.wCL))
          (((k : ℝ) + 1024) * cl)
        have s1 : 3 / 1024 ≤ |val (lfSN P x)| := by
          rcases pre.hs with ⟨s0', -⟩ | ⟨s1, -⟩
          · exact absurd s0' s0
          · have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val (lfSN P x)))
            linarith only [this, s1]
        linarith only [t, d1, d2, d3, d4, s1]
  exact ⟨f5, v5, hs.1, hs.2, hlo.1, hlo.2⟩

end Mathri.Log
