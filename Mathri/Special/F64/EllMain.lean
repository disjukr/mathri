/-
The shell of the binary64 `ellint_1` and `ellint_2` (`ellMain`): NaN for `|k| > 1`, `φ` itself for `|φ| < 2^-26` and `±∞`, and in
between the sign of `φ` on a program for `|k|` and `|φ|`, the choice of which is by `|k|`; what it is worth (`ellMain_ok`), its ends
(`ellMain_nan`, `ellMain_id`) and as a program (`ellMainB`).
-/
module

public import Mathri.Special.Ci.F64.Fn
public import Mathri.F64.Result
import Mathri.F64.Abs
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn)

set_option exponentiation.threshold 2000

/-- The word of `2^-26`. -/
def wTin : BitVec 64 := 0x3e50000000000000#64
/-- The word of `1`. -/
def wUnit : BitVec 64 := 0x3ff0000000000000#64
/-- The word of `|x|`. -/
def aw (x : Binary64) : BitVec 64 := bw x &&& 0x7fffffffffffffff#64

/-- The function from its paths, `slow` for `|k|` above the value of the word `kb`. -/
def ellMain (kb : BitVec 64) (fast slow : Binary64 → Binary64 → Binary64) (k x : Binary64) : Binary64 :=
  if wUnit.toNat < (aw k).toNat then ofW 0x7ff8000000000000#64
  else if (aw x - wTin).toNat < (wInf - wTin).toNat then
    ofW (bw (if kb.toNat < (aw k).toNat then slow (ofW (aw k)) (ofW (aw x)) else fast (ofW (aw k)) (ofW (aw x))) ^^^ (bw x &&& wSgn))
  else x

/-- `ellMain` from two calls. -/
def ellMainB (kb : BitVec 64) (F S : {Γ : List Ty} → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64) : Exp [.f64, .f64] .f64 :=
  .let_ "uk" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .let_ "ux" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.word wUnit) (v# 1)) false)
    (.note (.rem "|k| > 1 and a NaN k.") <| .flag .invalid (v# 3) (.ofBits64 (.word 0x7ff8000000000000#64))) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wTin)) (.word (wInf - wTin))) true)
    (.let_ "a" (.ofBits64 (v# 1)) <|
     .let_ "x" (.ofBits64 (v# 1)) <|
     .let_ "y" (.ite (.ult (.word kb) (v# 3)) (S (v# 1) (v# 0)) (F (v# 1) (v# 0))) <|
     .note (.rem "Both functions are odd in phi.") <|
     .ofBits64 (.xor (.bits64 (v# 0)) (.and (.bits64 (v# 5)) (.word wSgn)))) <|
  .note (.rem "|phi| < 2^-26, an infinite and a NaN phi.") (v# 2)

theorem ellMainB_eval {kb : BitVec 64} {F S : {Γ : List Ty} → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64} {fast slow : Binary64 → Binary64 → Binary64}
    (hF : ∀ {Γ : List Ty} (a c : Exp Γ .f64) (ρ : Env Γ), (F a c).evalP rwPool ρ = fast (a.evalP rwPool ρ) (c.evalP rwPool ρ))
    (hS : ∀ {Γ : List Ty} (a c : Exp Γ .f64) (ρ : Env Γ), (S a c).evalP rwPool ρ = slow (a.evalP rwPool ρ) (c.evalP rwPool ρ)) (k x : Binary64) :
    (ellMainB kb F S).evalP rwPool (.cons x (.cons k .nil)) = ellMain kb fast slow k x := by
  unfold ellMainB ellMain
  simp only [Exp.evalP, hF, hS, Env.get, decide_eq_true_eq]
  rfl

/-- The value of a program of two arguments. (By unfolding the program with its body the kernel would take seconds.) -/
theorem run_eval (name : String) (e : Exp [.f64, .f64] .f64) (k x : Binary64) :
    (Fn2D.mk name e).run k x = e.evalP rwPool (.cons x (.cons k .nil)) := rfl

/-! ## The words -/

theorem aw_toNat (x : Binary64) : (aw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x

theorem ofW_aw (x : Binary64) : ofW (aw x) = ExecFloat.Binary.abs x := by
  rw [ofW, aw_toNat, ← abs_eq_word]

theorem abs_ok {x : Binary64} (fx : Fin64 x) : Fin64 (ofW (aw x)) ∧ val (ofW (aw x)) = |val x| ∧ bw (ofW (aw x)) = aw x := by
  have h : ExecFloat.Binary.toNatBits (ofW (aw x)) = (aw x).toNat := toNatBits_ofNatBits_lt _ (by rw [aw_toNat]; have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num); omega)
  refine ⟨?_, by rw [ofW_aw, val_abs fx], BitVec.eq_of_toNat_eq (by rw [← h]; exact sp64_bits _)⟩
  show ExecFloat.Binary.isFinite _ = true
  have := sp64_fin_lt fx
  rw [fin_iff_word64, h, aw_toNat]; omega

private theorem e1 : wordAbs wUnit.toNat = 1 := by unfold wordAbs wUnit; norm_num

/-- `|k|` against 1. -/
theorem aw_one {k : Binary64} (fk : Fin64 k) : (wUnit.toNat < (aw k).toNat ↔ 1 < |val k|) ∧ (aw k = wUnit ↔ |val k| = 1) := by
  obtain ⟨a, b, c⟩ := word_cmp fk (c := wUnit.toNat) (by unfold wUnit; norm_num)
  rw [e1] at a b c
  have e : aw k = wUnit ↔ ExecFloat.Binary.toNatBits k % 2 ^ 63 = wUnit.toNat := by
    rw [← aw_toNat]; exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩
  rw [e, aw_toNat]
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits k % 2 ^ 63) wUnit.toNat with t | t | t
  · have := a t
    exact ⟨⟨fun h => absurd h t.asymm, fun h => absurd h this.asymm⟩, ⟨fun h => absurd h t.ne, fun h => absurd h this.ne⟩⟩
  · have := b t
    exact ⟨⟨fun h => absurd t h.ne', fun h => absurd this h.ne'⟩, ⟨fun _ => this, fun _ => t⟩⟩
  · have := c t
    exact ⟨⟨fun _ => this, fun _ => t⟩, ⟨fun h => absurd h t.ne', fun h => absurd h this.ne'⟩⟩

/-- Below 1 a binary64 value is at most `1 - 2^-53`. -/
theorem lt_one_le {k : Binary64} (fk : Fin64 k) (h : |val k| < 1) : |val k| ≤ 1 - 1 / 2 ^ 53 := by
  have w : ExecFloat.Binary.toNatBits k % 2 ^ 63 < wUnit.toNat := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits k % 2 ^ 63) wUnit.toNat with t | t | t
    · exact t
    · exact absurd (((word_cmp fk (c := wUnit.toNat) (by unfold wUnit; norm_num)).2.1 t).trans e1) h.ne
    · exact absurd (e1.symm.trans_lt ((word_cmp fk (c := wUnit.toNat) (by unfold wUnit; norm_num)).2.2 t)) h.asymm
  obtain ⟨a, b, -⟩ := word_cmp fk (c := 0x3fefffffffffffff) (by norm_num)
  have e : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num
  rw [e] at a b
  have w' : wUnit.toNat = 0x3fefffffffffffff + 1 := rfl
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (w'.symm ▸ w)) with t | t
  · exact (a t).le
  · exact (b t).le

/-- `|φ|` against `2^-26`. -/
theorem aw_mid {x : Binary64} (fx : Fin64 x) : (aw x - wTin).toNat < (wInf - wTin).toNat ↔ 1 / 2 ^ 26 ≤ |val x| := by
  have e : wordAbs wTin.toNat = 1 / 2 ^ 26 := by unfold wordAbs wTin; norm_num
  have c : 2 ^ 52 ≤ wTin.toNat := by unfold wTin; norm_num
  have f := sp64_fin_lt fx
  have t : (aw x - wTin).toNat < (wInf - wTin).toNat ↔ ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTin.toNat := by
    rw [← aw_toNat] at f ⊢
    have h1 : wTin.toNat = 0x3e50000000000000 := rfl
    have h2 : wInf.toNat = 0x7ff0000000000000 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_sub, h1, h2]
    omega
  rw [t, ← e]
  exact ⟨fun h => word_ge fx c h, fun h q => absurd ((word_cmp fx c).1 q) (not_lt.2 h)⟩

/-! ## The sign -/

private theorem neg_close {v : Binary64} {r : ℝ} (h : Close64 v r 0) : Close64 (-v) (-r) 0 := by
  rcases h with ⟨f, e⟩ | ⟨e, m⟩
  · refine .inl ⟨neg_fin f, ?_⟩
    rw [val_neg f, ulp_neg, show -val v - -r = -(val v - r) by ring, abs_neg]; exact e
  · have r0 : r ≠ 0 := by
      rintro rfl
      rw [max64_def, abs_zero, zero_add, zpow_zero, one_mul] at m
      have h1 : ulp 0 ≤ ulp 1 := Model.ulpAt_mono fmt (by rw [abs_zero, abs_one]; norm_num)
      have h2 := ulp_le_of_lt (v := 1) (E := 1) one_ne_zero (by norm_num) (by rw [abs_one]; norm_num)
      have h3 : (2 : ℝ) ^ (1 - 53 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      have h4 : (2 : ℝ) ^ 1024 = 2 ^ 971 * 2 ^ 53 := by rw [← pow_add]
      have h5 : (1 : ℝ) ≤ 2 ^ 971 := one_le_pow₀ (by norm_num)
      generalize (2 : ℝ) ^ 971 = P at *
      norm_num at h4
      linarith only [m, h1, h2, h3, h4, h5]
    refine .inr ⟨?_, by rwa [abs_neg, ulp_neg]⟩
    rw [e]; unfold infOf64
    rcases lt_or_gt_of_ne r0 with h | h
    · rw [ite_eq_left h, ite_eq_right (by linarith only [h])]; decide +kernel
    · rw [ite_eq_right (by linarith only [h]), ite_eq_left (by linarith only [h])]; decide +kernel

/-- The sign of `x`, put on a word. -/
theorem sg_eq (v x : Binary64) : ofW (bw v ^^^ (bw x &&& wSgn)) = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then v else -v := by
  rw [show bw x &&& wSgn = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else wSgn from sp64_sign_mask _ (toNatBits_lt64 x)]
  split_ifs
  · rw [BitVec.xor_zero, ofW, show (bw v).toNat = ExecFloat.Binary.toNatBits v from sp64_bits v, ExecFloat.Binary.ofNatBits_toNatBits]
  · exact sp64_xor_neg v

variable {kb : BitVec 64} {fast slow : Binary64 → Binary64 → Binary64} {R : ℝ → ℝ} {k x : Binary64}

/-- **The function from its paths**, for `2^-26 ≤ |φ|`. -/
theorem ellMain_mid (hR : ∀ t, R (-t) = -R t) (fk : Fin64 k) (fx : Fin64 x) (k1 : |val k| ≤ 1) (x0 : 1 / 2 ^ 26 ≤ |val x|) (hkb : 2 ^ 52 ≤ kb.toNat)
    (hf : |val k| ≤ wordAbs kb.toNat → Close64 (fast (ofW (aw k)) (ofW (aw x))) (R |val x|) 0)
    (hs : Close64 (slow (ofW (aw k)) (ofW (aw x))) (R |val x|) 0) : Close64 (ellMain kb fast slow k x) (R (val x)) 0 := by
  unfold ellMain
  rw [ite_eq_right (by rw [(aw_one fk).1]; exact not_lt.2 k1), ite_eq_left ((aw_mid fx).2 x0), sg_eq]
  have h : Close64 (if kb.toNat < (aw k).toNat then slow (ofW (aw k)) (ofW (aw x)) else fast (ofW (aw k)) (ofW (aw x))) (R |val x|) 0 := by
    split_ifs with q
    · exact hs
    · rw [aw_toNat] at q
      refine hf ?_
      rcases lt_or_eq_of_le (not_lt.1 q) with t | t
      · exact ((word_cmp fk hkb).1 t).le
      · exact ((word_cmp fk hkb).2.1 t).le
  by_cases s : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left s]
    rwa [abs_of_nonneg ((val_word_sign x fx).1 s)] at h
  · rw [ite_eq_right s]
    have := neg_close h
    rwa [abs_of_nonpos ((val_word_sign x fx).2.1 (not_lt.1 s)), hR, neg_neg] at this

/-- `±∞` where the path for `|k| = 1` gives `+∞`. -/
theorem ellMain_inf (fk : Fin64 k) (fx : Fin64 x) (k1 : |val k| = 1) (x0 : 1 / 2 ^ 26 ≤ |val x|) (hkb : kb.toNat < wUnit.toNat)
    (hs : slow (ofW (aw k)) (ofW (aw x)) = ofW wInf) : ellMain kb fast slow k x = infOf64 (val x) := by
  unfold ellMain
  rw [ite_eq_right (by rw [(aw_one fk).1]; exact not_lt.2 k1.le), ite_eq_left ((aw_mid fx).2 x0), (aw_one fk).2.2 k1, ite_eq_left hkb, sg_eq,
    ← (aw_one fk).2.2 k1, hs]
  have x0' : val x ≠ 0 := fun h => by rw [h, abs_zero] at x0; exact absurd x0 (by norm_num)
  unfold infOf64
  split_ifs with s t t
  · exact absurd ((val_word_sign x fx).1 s) (not_le.2 t)
  · rfl
  · decide +kernel
  · exact absurd (lt_of_le_of_ne ((val_word_sign x fx).2.1 (not_lt.1 s)) x0') t

/-- `φ` itself for `|φ| < 2^-26` and `±∞`. -/
theorem ellMain_id (fk : Fin64 k) (k1 : |val k| ≤ 1) (h : Fin64 x ∧ |val x| < 1 / 2 ^ 26 ∨ x = inf64 ∨ x = ninf64) : ellMain kb fast slow k x = x := by
  unfold ellMain
  rw [ite_eq_right (by rw [(aw_one fk).1]; exact not_lt.2 k1), ite_eq_right]
  rcases h with ⟨fx, h⟩ | rfl | rfl
  · rw [aw_mid fx]; exact not_le.2 h
  · decide +kernel
  · decide +kernel

/-- NaN for `|k| > 1` and NaNs. -/
theorem ellMain_nan (h : ¬(Fin64 k ∧ |val k| ≤ 1) ∨ ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (ellMain kb fast slow k x) = true := by
  unfold ellMain
  by_cases q : wUnit.toNat < (aw k).toNat
  · rw [ite_eq_left q]; exact sp64_isNaN_nan
  rw [ite_eq_right q]
  have hk : Fin64 k ∧ |val k| ≤ 1 := by
    have fk : Fin64 k := by
      show ExecFloat.Binary.isFinite _ = true
      rw [aw_toNat, show wUnit.toNat = 0x3ff0000000000000 from rfl] at q
      rw [fin_iff_word64]; omega
    exact ⟨fk, not_lt.1 (by rwa [(aw_one fk).1] at q)⟩
  have hx := h.resolve_left (not_not.2 hk)
  rw [ite_eq_right]
  · exact hx
  · have := sp64_nan_word hx
    have h0 := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
    rw [← aw_toNat] at this h0
    have h1 : wTin.toNat = 0x3e50000000000000 := rfl
    have h2 : wInf.toNat = 0x7ff0000000000000 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_sub, h1, h2]
    omega

/-- **`|φ| < 2^-26`**: `φ` is within an ulp of an odd `R` with `|R(t) - t| ≤ t³/4`. -/
theorem tiny_close (hR : ∀ t, R (-t) = -R t) (fx : Fin64 x) (x0 : |val x| < 1 / 2 ^ 26) (z : val x = 0 → R 0 = 0)
    (h : ∀ t, 0 < t → t ≤ 1 / 100 → |R t - t| ≤ t ^ 3 / 4) : Close64 x (R (val x)) 0 := by
  refine .inl ⟨fx, ?_⟩
  rw [zpow_zero, one_mul]
  have key : |R (val x) - val x| ≤ |val x| ^ 3 / 4 := by
    rcases lt_trichotomy (val x) 0 with t | t | t
    · have := h (-val x) (by linarith only [t]) (by rw [abs_of_neg t] at x0; exact x0.le.trans (by norm_num))
      rw [hR, show -R (val x) - -val x = -(R (val x) - val x) by ring, abs_neg] at this
      rwa [abs_of_neg t]
    · rw [t, z t]; norm_num
    · have := h (val x) t (by rw [abs_of_pos t] at x0; exact x0.le.trans (by norm_num))
      rwa [abs_of_pos t]
  have a0 := abs_nonneg (val x)
  have k2 : |val x| ^ 3 / 4 ≤ 1 / 2 ^ 54 * |val x| := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 x0.le 2) a0
    linarith only [this]
  have u := ulp_ge (R (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  have r := abs_sub_abs_le_abs_sub (val x) (R (val x))
  rw [abs_sub_comm] at r ⊢
  linarith only [key, k2, u, r, a0]

end Mathri.Special.F64
