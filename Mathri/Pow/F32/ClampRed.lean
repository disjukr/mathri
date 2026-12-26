/-
The binary32 powers within `2^p` ulp without a test of the range of `t`: the reductions of `Mathri.Pow.F32.FastRed`
on `|x|`, the gates of `powf`, `powrf` and `pownf`, and a kernel that clamps `t = y·log2|x|` to `[-155, 155]` and
runs the exponential of `Mathri.Pow.F32.FastEnds` on every input. Overflow, underflow and the exact `1` at `t = 0`
come out of the final rounding (`cK_spec`).
-/
module

public import Mathri.Pow.F32.FastRed
import Mathri.Pow.F32.FastEndsSpec
import Mathri.Pow.F32.CR.Fma.FastExp
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.CR.Fma.FastRedN
import Mathri.Pow.F32.Shell
import Mathri.F32.EFT
import Mathri.F32.RoundNear
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F64.Cvt
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.Log2.Table
import Mathri.Log2.Red
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Clamp

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F32.Fast
open Mathri.F32 (wordOf wordAbs32)
open Mathri.Log2 (l64TabOK wAdd wOff f64_word wordAbs_eq l2TabP_spec l2EntryG_spec iOne)
open Mathri.Exp2 (p0TabOK p0Tab_spec tabW)
open Mathri.Pow.F64.Lite (Poly)
open Mathri.Pow.F64 (ma maIR maIR_eval)

set_option exponentiation.threshold 2000

/-! ## The gates -/

/-- `powf` on `[y, x]`: `|x|` normal and finite, `y` finite, and `x > 0` or `|y| ≥ 2^24`. -/
def powfGc : Exp [.f32, .f32] .bool :=
  .note (.rem "Common arguments: |x| normal and finite, y finite, and x > 0 or |y| >= 2^24, where y is") <|
  .note (.rem "an even integer and x^y = |x|^y") <|
  .let_ "lo" (.and (.isub (.word 0#32) (.shr (.bits (v# 1)) 31)) (.word 0x4b800000#32))
  (.eq (.or (.ite (.ult (.isub (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (.word 0x00800000#32))
        (.word 0x7f000000#32)) (.word 0#32) (.word 1#32))
      (.ite (.ult (.isub (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (v# 0))
        (.isub (.word 0x7f800000#32) (v# 0))) (.word 0#32) (.word 1#32))) (.word 0#32))

/-- `powrf` on `[y, x]`: `x` positive, normal and finite, `y` finite. -/
def powrfGc : Exp [.f32, .f32] .bool :=
  .note (.rem "Common arguments: x positive, normal and finite, y finite") <|
  .eq (.or (.ite (.ult (.isub (.bits (v# 1)) (.word 0x00800000#32)) (.word 0x7f000000#32))
        (.word 0#32) (.word 1#32))
      (.ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) (.word 0#32) (.word 1#32)))
    (.word 0#32)

/-- `pownf` on `[n, x]`: `|x|` normal and finite. -/
def pownfGc : Exp [.u64, .f32] .bool :=
  .note (.rem "Common arguments: |x| normal and finite, any n") <|
  .ult (.isub (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x00800000#32)) (.word 0x7f000000#32)

private theorem or2 {a b : Prop} [Decidable a] [Decidable b]
    (h : decide (((if a then 0#32 else 1#32) ||| (if b then 0#32 else 1#32)) = 0#32) = true) : a ∧ b := by
  have h := of_decide_eq_true h
  split_ifs at h with h1 h2
  all_goals first | exact ⟨h1, h2⟩ | exact absurd h (by decide)

/-- `|x|` normal, from the test of its word. -/
theorem abs_normal {x : Binary32}
    (h : ((wordOf x &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ 2 ^ 23 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 255 * 2 ^ 23 := by
  have hax : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    rw [F32.ax_toNat]
  rw [show wordOf x &&& 0x7fffffff#32 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) by
    rw [← hax, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at h
  obtain ⟨a, b⟩ := sub_lt (c := 0x00800000) (d := 0x7f000000) (by omega) (by norm_num) h
  have f : F32.Fin32 x := F32.fin_of_magword (by omega)
  refine ⟨f, fun h0 => ?_, ?_, ?_⟩
  · have := F32.word_zero f h0; omega
  · rw [F32.toNatBits_abs32]; omega
  · rw [F32.toNatBits_abs32]; omega

/-- What `powfGc` gives: `y` is finite, and an even integer for a negative `x`. -/
theorem powfGc_dom {x y : Binary32} (h : powfGc.evalP P0 (.cons y (.cons x .nil)) = true) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ 2 ^ 23 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 255 * 2 ^ 23 ∧ F32.Fin32 y ∧
      (F32.val x < 0 → ∃ m : ℤ, F32.val y = 2 * m) := by
  change decide (((if decide (((wordOf x &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat)
      then 0#32 else 1#32) |||
    (if decide (((wordOf y &&& 0x7fffffff#32) - ((0#32 - (wordOf x >>> 31)) &&& 0x4b800000#32)).toNat <
      (0x7f800000#32 - ((0#32 - (wordOf x >>> 31)) &&& 0x4b800000#32)).toNat) then 0#32 else 1#32)) = 0#32) =
    true at h
  obtain ⟨a, b⟩ := or2 h
  obtain ⟨x1, x2, x3, x4⟩ := abs_normal (of_decide_eq_true a)
  have b := of_decide_eq_true b
  have hxw : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    unfold wordOf; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x)]
  have hay : (wordOf y &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
    rw [F32.ax_toNat]
  have hsh : (wordOf x >>> 31).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 31 := by
    rw [BitVec.toNat_ushiftRight, hxw, Nat.shiftRight_eq_div_pow]
  have hw := F32.bits32_lt x
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have e : wordOf x >>> 31 = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [hsh, Nat.div_eq_of_lt hs]; rfl)
    rw [e, show (0#32 - 0#32) &&& 0x4b800000#32 = 0#32 by decide, BitVec.sub_zero, BitVec.sub_zero,
      hay, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at b
    refine ⟨x1, x2, x3, x4, F32.fin_of_magword b, fun g => ?_⟩
    have := (F32.val_word_sign x x1).1 hs
    linarith only [this, g]
  · have e : wordOf x >>> 31 = 1#32 :=
      BitVec.eq_of_toNat_eq (by rw [hsh, show (1#32).toNat = 1 from rfl]; omega)
    rw [e, show (0#32 - 1#32) &&& 0x4b800000#32 = 0x4b800000#32 by decide] at b
    rw [show wordOf y &&& 0x7fffffff#32 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y % 2 ^ 31) by
        rw [← hay, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      show (0x4b800000#32 : BitVec 32) = BitVec.ofNat 32 0x4b800000 from rfl] at b
    obtain ⟨b1, b2⟩ := sub_lt (c := 0x4b800000) (d := 0x34000000) (by omega) (by norm_num)
      (b.trans_eq (by decide))
    have fy : F32.Fin32 y := F32.fin_of_magword (by omega)
    refine ⟨x1, x2, x3, x4, fy, fun _ => ?_⟩
    have hv := F32.abs_val_word fy (by omega)
    set a := ExecFloat.Binary.toNatBits y % 2 ^ 31
    have hk : ∃ k : ℕ, a / 2 ^ 23 = 151 + k := ⟨a / 2 ^ 23 - 151, by omega⟩
    obtain ⟨k, hk⟩ := hk
    have e2 : |F32.val y| = 2 * (((2 ^ 23 + a % 2 ^ 23) * 2 ^ k : ℕ) : ℝ) := by
      rw [hv]
      unfold wordAbs32
      rw [hk, show ((151 + k : ℕ) : ℤ) - 150 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_succ]
      push_cast; ring
    obtain ⟨n, hn⟩ : ∃ n : ℕ, |F32.val y| = 2 * (n : ℝ) := ⟨_, e2⟩
    rcases abs_cases (F32.val y) with ⟨c, -⟩ | ⟨c, -⟩
    · exact ⟨n, by rw [← c, hn, Int.cast_natCast]⟩
    · refine ⟨-(n : ℤ), ?_⟩
      rw [show F32.val y = -|F32.val y| by rw [c, neg_neg], hn, Int.cast_neg, Int.cast_natCast]; ring

theorem powrfGc_dom {x y : Binary32} (h : powrfGc.evalP P0 (.cons y (.cons x .nil)) = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 ∧ F32.Fin32 y := by
  change decide (((if decide ((wordOf x - 0x00800000#32).toNat < (0x7f000000#32).toNat) then 0#32 else 1#32) |||
    (if decide ((wordOf y &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat) then 0#32 else 1#32)) = 0#32) =
    true at h
  obtain ⟨a, b⟩ := or2 h
  obtain ⟨x1, x2⟩ := sub_lt (c := 0x00800000) (d := 0x7f000000) (F32.bits32_lt x) (by norm_num)
    (of_decide_eq_true a)
  have b := of_decide_eq_true b
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at b
  exact ⟨by omega, by omega, F32.fin_of_magword b⟩

theorem pownfGc_dom {x : Binary32} {n : BitVec 64} (h : pownfGc.evalP P0 (.cons n (.cons x .nil)) = true) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ 2 ^ 23 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 255 * 2 ^ 23 := by
  change decide (((wordOf x &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat) = true at h
  exact abs_normal (of_decide_eq_true h)

/-! ## The reductions on `|x|` -/

/-- `powf`: `y` as a binary64, the logarithm of `|x|`. -/
def powfRedA (T : List (BitVec 64)) (nf : Bool) : FRed .f32 where
  g := powfGc
  red := .let_ "y" (.ext (v# 0)) (.let_ "ax" (.ofBits (.and (.bits (v# 2)) (.word 0x7fffffff#32)))
    (fkInIR nf T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

/-- `pownf`: `n` as a binary64, the logarithm of `|x|`. -/
def pownfRedA (T : List (BitVec 64)) (nf : Bool) : FRed .u64 where
  g := pownfGc
  red := .let_ "y" (.cvt64 (v# 0)) (.let_ "ax" (.ofBits (.and (.bits (v# 2)) (.word 0x7fffffff#32)))
    (fkInIR nf T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

private theorem ax_eq (x : Binary32) : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffff#32).toNat : Binary32) = ExecFloat.Binary.abs x := ofW32_ax x

theorem powfRedA_eval (T : List (BitVec 64)) (nf : Bool) (x y : Binary32) :
    (powfRedA T nf).red.evalP P0 (.cons y (.cons x .nil)) = (extF y, fkW nf T (ExecFloat.Binary.abs x),
      (fkIn T (ExecFloat.Binary.abs x)).2, ()) := by
  unfold powfRedA
  simp only [Exp.evalP, Env.get]
  rw [fkInIR_eval nf T _ _ (f := fun w kt => (extF y, w, kt, ())) (fun _ _ _ _ _ => rfl), ax_eq]

theorem pownfRedA_eval (T : List (BitVec 64)) (nf : Bool) (x : Binary32) (n : BitVec 64) :
    (pownfRedA T nf).red.evalP P0 (.cons n (.cons x .nil)) = (cvt64F n, fkW nf T (ExecFloat.Binary.abs x),
      (fkIn T (ExecFloat.Binary.abs x)).2, ()) := by
  unfold pownfRedA
  simp only [Exp.evalP, Env.get]
  rw [fkInIR_eval nf T _ _ (f := fun w kt => (cvt64F n, w, kt, ())) (fun _ _ _ _ _ => rfl), ax_eq]

/-! ## The kernel -/

/-- `155` and `-155`: `2^155` rounds to `+∞` in binary32 and `2^-155` to `0`. -/
def wP155 : Nat := 0x4063600000000000
def wM155 : Nat := 0xc063600000000000

/-- `t` within `[-155, 155]`, by the two selects. -/
def clampT (t : Binary64) : Binary64 :=
  let th := if decide (t < d64 wP155) then t else d64 wP155
  if decide (th < d64 wM155) then d64 wM155 else th

/-- The kernel on `[kt, w, y, …]`: `2^t` rounded to binary32, `t` clamped, with no test. -/
def cKIR (nf : Bool) (S : Poly) (E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f32 :=
  -- w2: [kt, w, y]; t: [w2, kt, w, y]
  .note (.rem "t = y*(kt + log2(1 + w)) = y*log2|x|") <|
  .let_ "w2" (.mul64 (v# 1) (v# 1))
  (.let_ "t" (.mul64 (v# 3) (maIR nf (v# 0) (S.QIR (v# 2) (v# 0))
    (maIR nf (v# 2) (.f64 Mathri.Pow.F64.Fs.wC1h) (v# 1))))
  -- th: [t, …]; tc: [th, t, …]; v: [tc, th, t, …]; n: [v, tc, …]
  (.note (.rem "tc: t clamped to [-155, 155], beyond which the rounding to binary32 gives inf or 0 all") <|
   .note (.rem "the same; so the exponential runs on every argument. v holds tc rounded to a multiple of 2^-7") <|
  .let_ "th" (.ite (.lt64 (v# 0) (.f64 wP155)) (v# 0) (.f64 wP155))
  (.let_ "tc" (.ite (.lt64 (v# 0) (.f64 wM155)) (.f64 wM155) (v# 0))
  (.let_ "v" (.add64 (v# 0) (.f64 wS))
  (.let_ "n" (.bits64 (v# 0))
  (expIR nf S E (.rnd (v# 0))))))))

/-- What `cKIR` computes. -/
def cVal (nf : Bool) (S : Poly) (E : List (BitVec 64)) (y w kt : Binary64) : Binary32 :=
  rndF (fkEP S.P E (clampT (y * kL nf S w kt)) nf)

theorem cKIR_eval (nf : Bool) (S : Poly) (E : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty}
    (y w kt : Binary64) (ρ : Env Γ) :
    (cKIR nf S E).evalP pool (.cons kt (.cons w (.cons y ρ))) = cVal nf S E y w kt := by
  have e := fun {Γ : List Ty} (t : Binary64) (ρ : Env Γ) => expIR_eval nf S E (pool := pool) (τ := .f32)
    (f := .rnd (v# 0)) (F := fun e _ => rndF e) (fun _ _ _ _ _ _ _ => rfl) t ρ
  unfold cKIR
  simp only [Exp.evalP, Env.get, S.evQ, maIR_eval]
  rw [show ∀ (t : Binary64) {Γ : List Ty} (ρ : Env Γ), _ from fun t _ ρ => e t ρ]
  rfl

/-! ### The clamp -/

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (d64 w) ∧ val (d64 w) = q := of_decodes h

private theorem wP_spec : Fin64 (d64 wP155) ∧ val (d64 wP155) = 155 := by
  have := cst (w := wP155) (q := 155) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wM_spec : Fin64 (d64 wM155) ∧ val (d64 wM155) = -155 := by
  have := cst (w := wM155) (q := -155) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem clampT_spec {t : Binary64} (ft : Fin64 t) :
    Fin64 (clampT t) ∧ -155 ≤ val (clampT t) ∧ val (clampT t) ≤ 155 ∧
      (-155 ≤ val t → val t < 155 → clampT t = t) ∧ (val t ≤ -152 → val (clampT t) ≤ -152) ∧
      (1285 / 10 ≤ val t → 1285 / 10 ≤ val (clampT t)) := by
  obtain ⟨fP, vP⟩ := wP_spec
  obtain ⟨fM, vM⟩ := wM_spec
  have h1 : decide (t < d64 wP155) = true ↔ val t < 155 := by rw [decide_eq_true_iff, lt_iff ft fP, vP]
  unfold clampT
  by_cases a : val t < 155
  · rw [ite_eq_left (h1.2 a)]
    have h2 : decide (t < d64 wM155) = true ↔ val t < -155 := by rw [decide_eq_true_iff, lt_iff ft fM, vM]
    by_cases b : val t < -155
    · rw [ite_eq_left (h2.2 b)]
      exact ⟨fM, vM.ge, by rw [vM]; norm_num, fun c _ => absurd c (not_le.2 b), fun _ => by rw [vM]; norm_num,
        fun c => absurd c (not_le.2 (b.trans (by norm_num)))⟩
    · rw [ite_eq_right (mt h2.1 b)]
      exact ⟨ft, not_lt.1 b, a.le, fun _ _ => rfl, id, id⟩
  · rw [ite_eq_right (mt h1.1 a)]
    have h2 : ¬ decide (d64 wP155 < d64 wM155) = true := by
      rw [decide_eq_true_iff, lt_iff fP fM, vP, vM]; norm_num
    rw [ite_eq_right h2]
    have a := not_lt.1 a
    exact ⟨fP, by rw [vP]; norm_num, vP.le, fun _ c => absurd c (not_lt.2 a),
      fun c => absurd c (not_le.2 (lt_of_lt_of_le (by norm_num) a)), fun _ => by rw [vP]; norm_num⟩

/-! ### `t = 0` -/

private theorem round0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero

private theorem round1 : Model.roundAt fmt 1 = 1 := by
  have := onGrid_of_int 1 0 (by norm_num) (by norm_num)
  rw [Int.cast_one, zpow_zero, mul_one] at this
  exact roundAt_of_onGrid this

/-- `a·b + c` for a zero product, exact on `0` and `1`. -/
private theorem ma_zero (nf : Bool) {a b c : Binary64} {C : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : val a * val b = 0) (hc : val c = C) (h1 : |C| ≤ 1) (hg : Model.roundAt fmt C = C) :
    Fin64 (ma nf a b c) ∧ val (ma nf a b c) = C := by
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have e : val a * val b + val c = C := by rw [h, zero_add, hc]
  cases nf
  · have f : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (by rw [e]; exact h1.trans big)
    exact ⟨f, by change val (ExecFloat.Binary.fma a b c) = C; rw [fma_val f, e, hg]⟩
  · have fm : Fin64 (a * b) := mul_fin fa fb (by rw [h, abs_zero]; exact zero_le_one.trans big)
    have vm : val (a * b) = 0 := by rw [mul_val fm, h, round0]
    have f : Fin64 (a * b + c) := add_fin fm fc (by rw [vm, zero_add, hc]; exact h1.trans big)
    exact ⟨f, by change val (a * b + c) = C; rw [add_val f, vm, zero_add, hc, hg]⟩

private theorem zeros {t : Binary64} (ft : Fin64 t) (h : val t = 0) : t = d64 0 ∨ t = d64 0x8000000000000000 := by
  have hz : ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 := by
    obtain ⟨-, -, hnz, -⟩ := val_word_sign t ft
    by_contra c; exact hnz c h
  have hb := toNatBits_lt64 t
  have e : ExecFloat.Binary.toNatBits t = 0 ∨ ExecFloat.Binary.toNatBits t = 0x8000000000000000 := by omega
  rcases e with e | e
  · exact .inl (by rw [← e]; exact (ExecFloat.Binary.ofNatBits_toNatBits t).symm)
  · exact .inr (by rw [← e]; exact (ExecFloat.Binary.ofNatBits_toNatBits t).symm)

/-- The exponential of `±0` is exactly `1`. -/
theorem fkEP_zero {T : List (BitVec 64)} (hT : p0TabOK T = true) (nf : Bool) {S : Poly} {κ ε : ℝ}
    (hS : TierOK S κ ε) {t : Binary64} (ft : Fin64 t) (h : val t = 0) :
    Fin64 (fkEP S.P (fkExp T) t nf) ∧ val (fkEP S.P (fkExp T) t nf) = 1 := by
  have hv : t + d64 wS = d64 wS := by
    rcases zeros ft h with e | e <;> rw [e] <;> decide +kernel
  have hr : t - (d64 wS - d64 wS) = t := by
    rcases zeros ft h with e | e <;> rw [e] <;> decide +kernel
  have hn : ExecFloat.Binary.toNatBits (d64 wS) = 0x42c8000000000000 := by decide +kernel
  have hl : (fkExp T).length = 128 := by unfold fkExp; rw [List.length_map, List.length_range]
  have h0 : (fkExp T).getD 0 0 = T.getD 0 0 - (BitVec.ofNat 64 0 <<< 45) := by
    unfold fkExp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by norm_num : 0 < 128)]
    rfl
  obtain ⟨f0, -, -, -, -, z, -⟩ := (p0Tab_spec hT).2 0 (by norm_num)
  obtain ⟨v0, -⟩ := z rfl
  have hi : ((BitVec.ofNat 64 0x42c8000000000000 &&& 127#64).setWidth 32).toNat % 128 = 0 := by decide
  have hs : (BitVec.ofNat 64 0x42c8000000000000) <<< 45 = 0#64 := by decide
  have hs0 : (BitVec.ofNat 64 0) <<< 45 = 0#64 := by decide
  have eT : (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 0x42c8000000000000 <<< 45) + (fkExp T).getD
      (((BitVec.ofNat 64 0x42c8000000000000 &&& 127#64).setWidth 32).toNat % (fkExp T).length) 0).toNat :
        Binary64) = tabW T (2 * 0) := by
    rw [hl, hi, h0, hs, hs0, BitVec.sub_zero, BitVec.zero_add]
  unfold fkEP
  simp only
  rw [hv, hr, hn, eT]
  obtain ⟨fp, -, -⟩ := hS.p t ft (by rw [h, abs_zero]; positivity)
  have vp : val (t * S.P t) = 0 := by rw [mul_val fp, h, zero_mul, round0]
  refine ma_zero nf f0 fp f0 (by rw [vp, mul_zero]) v0 (by norm_num) round1

private theorem one32 : F32.Fin32 (w32 0x3f800000) ∧ F32.val (w32 0x3f800000) = 1 := by
  have := of_toRat32' (v := w32 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- At `t = ±0` the result is `1`. -/
theorem cVal_zero {T : List (BitVec 64)} (hT : p0TabOK T = true) (nf : Bool) {S : Poly} {κ ε : ℝ}
    (hS : TierOK S κ ε) {y g : Binary64} (fy : Fin64 y) (fg : Fin64 g) (h : val y * val g = 0) :
    rndF (fkEP S.P (fkExp T) (clampT (y * g)) nf) = ExecFloat.Binary.ofNatBits pw32.one := by
  have ft : Fin64 (y * g) := mul_fin fy fg (by rw [h, abs_zero]; positivity)
  have vt : val (y * g) = 0 := by rw [mul_val ft, h, round0]
  have e : clampT (y * g) = y * g :=
    (clampT_spec ft).2.2.2.1 (by rw [vt]; norm_num) (by rw [vt]; norm_num)
  obtain ⟨fe, ve⟩ := fkEP_zero hT nf hS ft vt
  rw [e]
  obtain ⟨fz, vz⟩ := rnd_spec fe (by rw [ve, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
  refine eq_one fz ?_
  rw [vz, ve]
  have := F32.roundAt_of_onGrid (F32.onGrid_val one32.1)
  rwa [one32.2] at this

/-! ### `x = 1` -/

private theorem k_word128 : Fin64 (ExecFloat.Binary.ofNatBits 4843621399236968576 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 4843621399236968576 : Binary64) = 6755399441055872 := by
  have := cst (w := 4843621399236968576) (q := 6755399441055872) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 8000 in
/-- At `x = 1` the reduction gives `w = kt = 0` exactly. -/
theorem fkIn_one {R Lh Ll : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (nf : Bool) {x : Binary32}
    (hx : ExecFloat.Binary.toNatBits x = 0x3f800000) :
    Fin64 (fkW nf (fkTab R Lh Ll) x) ∧ val (fkW nf (fkTab R Lh Ll) x) = 0 ∧
      Fin64 (fkIn (fkTab R Lh Ll) x).2 ∧ val (fkIn (fkTab R Lh Ll) x).2 = 0 := by
  have h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x := by rw [hx]; norm_num
  have h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 := by rw [hx]; norm_num
  obtain ⟨-, -, -, hrow⟩ := l2TabP_spec hL
  obtain ⟨q, j, zw, q1, q2, hj, z1, z2, z3, hk, hi, hzw, hv⟩ := red_word h1 h2
  have hw1 : wordAbs32 (ExecFloat.Binary.toNatBits x) = 1 := by
    rw [hx]; unfold wordAbs32; norm_num
  have ej : j = iOne := by
    have e : (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + 0x00ccaaaa#32) >>> 16) &&& 127#32) = 76#32 := by
      rw [hx]; decide
    rw [e] at hi
    have h76 : (BitVec.ofNat 32 j).toNat = 76 := by rw [← hi]; rfl
    rw [BitVec.toNat_ofNat] at h76
    change j = 76
    omega
  have eq : q = 1024 := by
    have e : (0x4338000000000000#64 + ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + 0x00ccaaaa#32) >>>
        23).setWidth 64).toNat = 4843621399236968576 := by rw [hx]; decide
    omega
  rw [hw1, eq, show ((1024 : ℕ) : ℤ) - 1024 = 0 by norm_num, zpow_zero, mul_one] at hv
  obtain ⟨r, lh, ll, fR, vR, fh, vh, fl, vl, H⟩ := hrow j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, one, -⟩ := l2EntryG_spec H
  obtain ⟨o1, o2, o3⟩ := one ej
  have hoff : wOff = 4604484950273206955 := rfl
  obtain ⟨fz, vz⟩ := f64_word (a := zw) (by omega) (by omega)
  rw [hv] at vz
  obtain ⟨hlen, tR, -⟩ := fkTab_get (R := R) (Lh := Lh) (Ll := Ll) hj
  have i1 : (BitVec.ofNat 32 j <<< 1).toNat = 2 * j := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have i2 : (BitVec.ofNat 32 j <<< 1 + 1#32).toNat = 2 * j + 1 := by
    rw [BitVec.toNat_add, i1, show (1#32).toNat = 1 from rfl]; omega
  set z : Binary64 := ExecFloat.Binary.ofNatBits zw with hzd
  have fR' : Fin64 (wd R j) := fR
  have vR' : val (wd R j) = 1 := by
    change val (ExecFloat.Binary.ofNatBits (R.getD j 0).toNat : Binary64) = 1
    rw [vR, o1, Rat.cast_one]
  have fh' : Fin64 (wd Lh j) := fh
  have vh' : val (wd Lh j) = 0 := by
    change val (ExecFloat.Binary.ofNatBits (Lh.getD j 0).toNat : Binary64) = 0
    rw [vh, o2, Rat.cast_zero]
  have fl' : Fin64 (wd Ll j) := fl
  have vl' : val (wd Ll j) = 0 := by
    change val (ExecFloat.Binary.ofNatBits (Ll.getD j 0).toNat : Binary64) = 0
    rw [vl, o3, Rat.cast_zero]
  clear fR vR fh vh fl vl hrow
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have big0 : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := zero_le_one.trans big
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have er : val z * val (wd R j) + val (d64 wM1) = 0 := by rw [vz, vR', fM.2]; norm_num
  have zR : val z * val (wd R j) = 1 := by rw [vz, vR', one_mul]
  -- `w`
  have hIn : (fkIn (fkTab R Lh Ll) x) = (ExecFloat.Binary.fma z (wd R j) (d64 wM1),
      (ExecFloat.Binary.ofNatBits 4843621399236968576 - d64 wK) + (wd Lh j + wd Ll j)) := by
    unfold fkIn wordOf
    simp only [ext_word h1 h2, hzw, hi, hk, eq]
    rw [tab32_get hlen i1 (by omega), tab32_get hlen i2 (by omega), wd_sum hj,
      show wd (fkTab R Lh Ll) (2 * j) = wd R j by unfold wd; rw [tR]]
  have hInN : fkInN (fkTab R Lh Ll) x = z * wd R j + d64 wM1 := by
    unfold fkInN wordOf
    simp only [ext_word h1 h2, hzw, hi]
    rw [tab32_get hlen i1 (by omega), show wd (fkTab R Lh Ll) (2 * j) = wd R j by unfold wd; rw [tR]]
  have hw : Fin64 (fkW nf (fkTab R Lh Ll) x) ∧ val (fkW nf (fkTab R Lh Ll) x) = 0 := by
    cases nf
    · have f : Fin64 (ExecFloat.Binary.fma z (wd R j) (d64 wM1)) :=
        fma_fin fz fR' fM.1 (by rw [er, abs_zero]; exact big0)
      have e : fkW false (fkTab R Lh Ll) x = ExecFloat.Binary.fma z (wd R j) (d64 wM1) := congrArg Prod.fst hIn
      rw [e]
      exact ⟨f, by rw [fma_val f, er, round0]⟩
    · have fp : Fin64 (z * wd R j) := mul_fin fz fR' (by rw [zR, abs_one]; exact big)
      have vp : val (z * wd R j) = 1 := by rw [mul_val fp, zR, round1]
      have f : Fin64 (z * wd R j + d64 wM1) := add_fin fp fM.1 (by rw [vp, fM.2]; norm_num)
      have e : fkW true (fkTab R Lh Ll) x = z * wd R j + d64 wM1 := hInN
      rw [e]
      exact ⟨f, by rw [add_val f, vp, fM.2, add_neg_cancel, round0]⟩
  have fC : Fin64 (d64 wK) ∧ val (d64 wK) = 6755399441055872 := by
    have := of_decodes (w := wK) (q := 6755399441055872) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have ek : val (ExecFloat.Binary.ofNatBits 4843621399236968576 : Binary64) - val (d64 wK) = 0 := by
    rw [k_word128.2, fC.2, sub_self]
  have fA := sub_fin k_word128.1 fC.1 (by rw [ek, abs_zero]; exact big0)
  have vA : val (ExecFloat.Binary.ofNatBits 4843621399236968576 - d64 wK) = 0 := by
    rw [sub_val fA, ek, round0]
  have fT : Fin64 (wd Lh j + wd Ll j) := add_fin fh' fl' (by rw [vh', vl', add_zero, abs_zero]; exact big0)
  have vT : val (wd Lh j + wd Ll j) = 0 := by rw [add_val fT, vh', vl', add_zero, round0]
  have fkt := add_fin fA fT (by rw [vA, vT, add_zero, abs_zero]; exact big0)
  rw [show (fkIn (fkTab R Lh Ll) x).2 = _ from congrArg Prod.snd hIn]
  exact ⟨hw.1, hw.2, fkt, by rw [add_val fkt, vA, vT, add_zero, round0]⟩

/-- `log2 1 = 0` exactly in the kernel. -/
theorem kL_one {R Lh Ll : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (nf : Bool) {S : Poly} {κ ε : ℝ}
    (hS : TierOK S κ ε) {x : Binary32} (hx : ExecFloat.Binary.toNatBits x = 0x3f800000) :
    Fin64 (kL nf S (fkW nf (fkTab R Lh Ll) x) (fkIn (fkTab R Lh Ll) x).2) ∧
      val (kL nf S (fkW nf (fkTab R Lh Ll) x) (fkIn (fkTab R Lh Ll) x).2) = 0 := by
  obtain ⟨fw, vw, fk, vk⟩ := fkIn_one hL nf hx
  generalize fkW nf (fkTab R Lh Ll) x = w at *
  generalize (fkIn (fkTab R Lh Ll) x).2 = kt at *
  have big0 : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := (two_zpow_pos _).le
  have hC : Fin64 (d64 Mathri.Pow.F64.Fs.wC1h) := (cst (w := Mathri.Pow.F64.Fs.wC1h)
    (q := 3248660424278399 / 2251799813685248) (by decide +kernel)).1
  have f1 := ma_zero nf (C := 0) fw hC fk (by rw [vw, zero_mul]) vk (by simp) round0
  have f2 : Fin64 (w * w) := mul_fin fw fw (by rw [vw, mul_zero, abs_zero]; exact big0)
  have v2 : val (w * w) = 0 := by rw [mul_val f2, vw, mul_zero, round0]
  obtain ⟨fQ, -, -⟩ := hS.q w fw (by rw [vw, abs_zero]; positivity)
  unfold kL
  exact ma_zero nf f2 fQ f1.1 (by rw [v2, zero_mul]) f1.2 (by simp) round0

/-- `t` is finite for a bounded `y`, whatever `x`. -/
theorem tK_fin {R Lh Ll : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (nf : Bool) {S : Poly} {κ ε : ℝ}
    (hS : TierOK S κ ε) (k1 : 0 ≤ κ) (k2 : κ ≤ 1 / 2 ^ 16) {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) {y : Binary64} (fy : Fin64 y)
    (hy0 : val y = 0 ∨ 1 / 2 ^ 150 ≤ |val y|) (hy : |val y| ≤ 2 ^ (128 : ℤ)) {X : ℝ}
    (hX : |X - val y * Real.logb 2 (F32.val x)| ≤ 1 / 2 ^ 51 * |val y * Real.logb 2 (F32.val x)|) :
    Fin64 (y * kL nf S (fkW nf (fkTab R Lh Ll) x) (fkIn (fkTab R Lh Ll) x).2) := by
  obtain ⟨fx, -, -⟩ := word_pos h1 h2
  have zero : ∀ {g : Binary64}, Fin64 g → val y * val g = 0 → Fin64 (y * g) :=
    fun fg h => mul_fin fy fg (by rw [h, abs_zero]; positivity)
  by_cases hx1 : F32.val x = 1
  · have ex : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
      have := congrArg ExecFloat.Binary.toNatBits (eq_one fx hx1)
      rwa [one_bits] at this
    obtain ⟨fg, vg⟩ := kL_one hL nf hS ex
    exact zero fg (by rw [vg, mul_zero])
  have H := fkW_ok nf hL h1 h2 hx1
  by_cases hy1 : val y = 0
  · exact zero (fkL_spec nf hS k1 k2 H).1 (by rw [hy1, zero_mul])
  exact (t_spec nf hS k1 k2 H fy (hy0.resolve_left hy1) hy hX).1

/-! ### Off the range -/

private theorem two_ge {X : ℝ} {k : ℤ} (h : (k : ℝ) ≤ X) : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ X := by
  have := Mathri.Real.two_rpow_le h; rwa [Mathri.Real.two_rpow_int] at this

theorem two_le {X : ℝ} {k : ℤ} (h : X ≤ (k : ℝ)) : (2 : ℝ) ^ X ≤ (2 : ℝ) ^ k := by
  have := Mathri.Real.two_rpow_le h; rwa [Mathri.Real.two_rpow_int] at this

private theorem ulp_low (v : ℝ) : 1 / 2 ^ 149 ≤ F32.ulp v := by
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
  rw [hu]
  exact le_trans (le_of_eq (by norm_num)) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc)

/-- A zero result for a tiny power. -/
private theorem low_zero {X : ℝ} {p : ℤ} {z : Binary32} (fz : F32.Fin32 z) (vz : F32.val z = 0) (hp : 0 ≤ p)
    (h : X ≤ -151) : Close32 z ((2 : ℝ) ^ X) p := by
  have V0 := Mathri.Real.two_rpow_pos X
  have V1 := two_le (X := X) (k := -151) (by rw [show ((-151 : ℤ) : ℝ) = -151 by norm_num]; exact h)
  refine .inl ⟨fz, ?_⟩
  rw [vz, zero_sub, abs_neg, abs_of_pos V0]
  have u := ulp_low ((2 : ℝ) ^ X)
  refine (V1.trans (le_trans (by norm_num) u)).trans (le_mul_of_one_le_left (le_trans (by positivity) u) ?_)
  exact one_le_zpow₀ (by norm_num) hp

theorem x_le {X t c d : ℝ} (hX : |X - t| ≤ 1 / 40000 * |t|) (h : t ≤ c) (hc : c ≤ 0)
    (hd : c * (39999 / 40000) ≤ d) : X ≤ d := by
  rw [abs_of_nonpos (h.trans hc)] at hX
  linarith only [(abs_le.1 hX).2, h, hd]

theorem x_ge {X t c d : ℝ} (hX : |X - t| ≤ 1 / 40000 * |t|) (h : c ≤ t) (hc : 0 ≤ c)
    (hd : d ≤ c * (39999 / 40000)) : d ≤ X := by
  rw [abs_of_nonneg (hc.trans h)] at hX
  linarith only [(abs_le.1 hX).1, h, hd]

/-- `2^tc` closely enough, on the whole clamped range. -/
theorem far_exp {T : List (BitVec 64)} (hT : p0TabOK T = true) (nf : Bool) {S : Poly} {κ ε : ℝ}
    (hS : TierOK S κ ε) (hε : ε ≤ 1 / 2 ^ 17) {t : Binary64} (ft : Fin64 t) (h1 : -155 ≤ val t)
    (h2 : val t ≤ 155) :
    Fin64 (fkEP S.P (fkExp T) t nf) ∧ 0 < val (fkEP S.P (fkExp T) t nf) ∧
      9999 / 10000 * (2 : ℝ) ^ val t ≤ val (fkEP S.P (fkExp T) t nf) ∧
      val (fkEP S.P (fkExp T) t nf) ≤ 10001 / 10000 * (2 : ℝ) ^ val t := by
  have hr := range_of ft (lo := 0x42c7ffffffffb200#64) (sz := 39936#64) (a := -19968) (by norm_num) (by decide)
    (by decide) (by push_cast; linarith only [h1]) (by
      rw [show (39936#64).toNat = 39936 from rfl]; push_cast; linarith only [h2])
  obtain ⟨f, e0, -, -, err⟩ := fkEP_gen hT nf hS.p hε ft (K := -156) (β := 1 / 2 ^ 40) (a := -19968)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) hr
  have err' := abs_le.1 (err.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hε] : _ ≤ (1 / 100000 : ℝ)) e0.le))
  exact ⟨f, e0, by linarith only [err'.1, e0], by linarith only [err'.2, e0]⟩

/-- **The clamped exponential** within `2^p` ulp, for `t = y·g` next to `X`. -/
private theorem clamp_close {T : List (BitVec 64)} (hT : p0TabOK T = true) (nf : Bool) {S : Poly} {κ ε ρ L X Y g : ℝ}
    {p : ℤ} (hS : TierOK S κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 17)
    (hρ : 120 * κ + 102 / 100 * ε + 1 / 2 ^ 42 ≤ ρ) (hp : 0 ≤ p) (hn : PNok ρ p) {t : Binary64} (ft : Fin64 t)
    (hX : |X - Y * L| ≤ 1 / 2 ^ 51 * |Y * L|) (H : TOK X Y L κ (val t) g) :
    Close32 (rndF (fkEP S.P (fkExp T) (clampT t) nf)) ((2 : ℝ) ^ X) p := by
  obtain ⟨fc, c1, c2, cid, clo, chi⟩ := clampT_spec ft
  by_cases h : rng loA szA t = true
  · have e : clampT t = t := by
      obtain ⟨r1, r2⟩ := range_to ft (a := -19584) (by norm_num) (by decide) (by decide) (of_decide_eq_true h)
      rw [show szA.toNat = 36096 from rfl] at r2
      push_cast at r1 r2
      exact cid (by linarith only [r1]) (by linarith only [r2])
    rw [e]
    exact endPN_spec (fk_spec hT nf hS hκ0 hκ hε0 hε hρ ft hX H h) hn
  have h' : ¬ (-19584 / 128 + 1 / 256 ≤ val t ∧ val t ≤ 16512 / 128 - 3 / 256) := fun g =>
    h (decide_eq_true (range_of ft (a := -19584) (by norm_num) (by decide) (by decide)
      (by push_cast; exact g.1) (by rw [show szA.toNat = 36096 from rfl]; push_cast; linarith only [g.2])))
  obtain ⟨fe, e0, lo, hi⟩ := far_exp hT nf hS hε fc c1 c2
  rcases lt_or_ge (val t) 0 with g0 | g0
  · have g : val t ≤ -152 := by
      by_contra hc
      exact h' ⟨by linarith only [not_le.1 hc], by linarith only [g0]⟩
    have V : (2 : ℝ) ^ val (clampT t) ≤ 2 ^ (-152 : ℤ) :=
      two_le (by rw [show ((-152 : ℤ) : ℝ) = -152 by norm_num]; exact clo g)
    have s : val (fkEP S.P (fkExp T) (clampT t) nf) < 1 / 2 ^ 150 := by
      refine hi.trans_lt ((mul_le_mul_of_nonneg_left V (by norm_num)).trans_lt ?_)
      norm_num
    obtain ⟨fz, vz⟩ := rnd_spec fe (by
      rw [abs_of_pos e0]; exact s.le.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (0 : ℤ) ≤ 127))))
    have z0 : F32.val (rndF (fkEP S.P (fkExp T) (clampT t) nf)) = 0 := by
      have := F32.roundAt_eq_of_near (z := val (fkEP S.P (fkExp T) (clampT t) nf)) (N := 0) (K := -149)
        (F32.roundAt_mul_of_le _ le_rfl)
        (by rw [Int.cast_zero, zero_mul]; exact F32.onGrid_zero)
        (by rw [Int.cast_zero, zero_mul, sub_zero, abs_of_pos e0]; refine s.trans_le ?_; norm_num)
      rw [vz, this]; norm_num
    exact low_zero fz z0 hp (x_le H.hX g (by norm_num) (by norm_num))
  · have g : 1285 / 10 ≤ val t := by
      by_contra hc
      exact h' ⟨by linarith only [g0], by linarith only [not_le.1 hc]⟩
    have V : (2 : ℝ) ^ (128 : ℤ) * (14 / 10) ≤ (2 : ℝ) ^ val (clampT t) := by
      have a := Mathri.Real.two_rpow_le (chi g)
      have b : (2 : ℝ) ^ (128 : ℤ) * (14 / 10) ≤ (2 : ℝ) ^ (1285 / 10 : ℝ) := by
        rw [show (1285 / 10 : ℝ) = ((128 : ℤ) : ℝ) + (1 / 2 : ℝ) by norm_num, Mathri.Real.two_rpow_add,
          Mathri.Real.two_rpow_int]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 by rw [Real.sqrt_eq_rpow]]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      exact b.trans a
    have big : 340282356779733661637539395458142568448 ≤ val (fkEP S.P (fkExp T) (clampT t) nf) := by
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left V (by norm_num : (0 : ℝ) ≤ 9999 / 10000)).trans lo)
      norm_num
    rw [rnd_inf fe big]
    exact high_close (x_ge H.hX g (by norm_num) (by norm_num))

/-! ### The kernel on the reduction -/

/-- **The kernel** on the logarithm of a positive normal `x`, for `y` next to the exponent: within `2^p` ulp of
`2^X`, and exactly `1` for `y = 0` or `x = 1`. -/
theorem cVal_spec {R Lh Ll T : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK T = true) (nf : Bool)
    {S : Poly} {p : ℤ} (hS : TierPN S p) {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) {y : Binary64} (fy : Fin64 y)
    (hy0 : val y = 0 ∨ 1 / 2 ^ 150 ≤ |val y|) (hy : |val y| ≤ 2 ^ (128 : ℤ)) {X : ℝ}
    (hX : |X - val y * Real.logb 2 (F32.val x)| ≤ 1 / 2 ^ 51 * |val y * Real.logb 2 (F32.val x)|) :
    Close32 (cVal nf S (fkExp T) y (fkW nf (fkTab R Lh Ll) x) (fkIn (fkTab R Lh Ll) x).2) ((2 : ℝ) ^ X) p ∧
      (val y = 0 ∨ F32.val x = 1 →
        cVal nf S (fkExp T) y (fkW nf (fkTab R Lh Ll) x) (fkIn (fkTab R Lh Ll) x).2 =
          ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨κ, ε, ρ, hS, k1, k2, k3, k4, k5, hp, hn⟩ := hS
  obtain ⟨fx, px, -⟩ := word_pos h1 h2
  have one : ∀ {g : Binary64}, Fin64 g → val y * val g = 0 → X = 0 →
      Close32 (rndF (fkEP S.P (fkExp T) (clampT (y * g)) nf)) ((2 : ℝ) ^ X) p ∧
        rndF (fkEP S.P (fkExp T) (clampT (y * g)) nf) = ExecFloat.Binary.ofNatBits pw32.one := by
    intro g fg h0 X0
    have e := cVal_zero hT nf hS fy fg h0
    refine ⟨.inl ?_, e⟩
    rw [e, X0, Real.rpow_zero]
    refine ⟨one32.1, ?_⟩
    change |F32.val (w32 0x3f800000) - 1| ≤ _
    rw [one32.2, sub_self, abs_zero]
    exact mul_nonneg (two_zpow_pos p).le (le_trans (by positivity) (ulp_low 1))
  have X0 : val y * Real.logb 2 (F32.val x) = 0 → X = 0 := fun h => by
    rw [h, abs_zero, mul_zero, sub_zero] at hX
    exact abs_nonpos_iff.1 hX
  unfold cVal
  by_cases hx1 : F32.val x = 1
  · have ex : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
      have := congrArg ExecFloat.Binary.toNatBits (eq_one fx hx1)
      rwa [one_bits] at this
    obtain ⟨fg, vg⟩ := kL_one hL nf hS ex
    have := one fg (by rw [vg, mul_zero]) (X0 (by rw [hx1, Real.logb_one, mul_zero]))
    exact ⟨this.1, fun _ => this.2⟩
  have H := fkW_ok nf hL h1 h2 hx1
  by_cases hy1 : val y = 0
  · have fg := (fkL_spec nf hS k1 k2 H).1
    have := one fg (by rw [hy1, zero_mul]) (X0 (by rw [hy1, zero_mul]))
    exact ⟨this.1, fun _ => this.2⟩
  obtain ⟨ft, ht⟩ := t_spec nf hS k1 k2 H fy (hy0.resolve_left hy1) hy hX
  exact ⟨clamp_close hT nf hS k1 k2 k3 k4 k5 hp hn ft hX ht, fun h => absurd h (not_or.2 ⟨hy1, hx1⟩)⟩

end Mathri.Pow.F32.Clamp
