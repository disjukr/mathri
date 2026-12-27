/-
The ends of a binary32 interval version from two binary64 bounds `l ≤ |f| ≤ h` of a value, by
integers on their words only, the same in every rounding mode: where both lie in one cell of
binary32, strictly above its lower end, the ends of that cell, with the sign; else NaN
(undecided). Subnormal cells included, without any flag.

`cwIR` is the program on `[lb, hb, s, …]` (the words of `l`, `h` and the sign), `cwM` its value,
`cwM_spec` the enclosure.
-/
module

public import Mathri.F32.Directed
public import Mathri.F32.EndsEx
public import Mathri.F64.Mode
import Mathri.F32.EndsX
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Interval
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-! ## The program -/

/-- The ends from the word `w` of the lower end, where `bad` is zero, with the sign `s`. -/
def cwOutIR {Γ : List Ty} (w : Exp Γ .u32) (bad : Exp Γ .u64) (s : Exp Γ .bool) :
    Exp Γ (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.ite (.eq bad (.word 0#64))
      (.ite s (.or (.iadd w (.word 1#32)) (.word 0x80000000#32)) w) (.word 0x7fc00000#32)))
    (.tcons (.ofBits (.ite (.eq bad (.word 0#64))
      (.ite s (.or w (.word 0x80000000#32)) (.iadd w (.word 1#32))) (.word 0x7fc00000#32))) .tnil)

/-- The program on `[lb, hb, s, …]`. -/
def cwIR {Γ : List Ty} : Exp (.u64 :: .u64 :: .bool :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "\nThe binary32 cell of the magnitude, by integers: the word is the significand of") <|
  .note (.rem "lb shifted right by sh (29 for a normal result). Undecided (NaN) if hb is in") <|
  .note (.rem "another cell or lb is its lower end.") <|
  .let_ "e" (.shr (v# 0) 52)
  -- [e, lb, hb, s]
  (.let_ "low" (.ult (v# 0) (.word 897#64))
  (.let_ "sh" (.ite (v# 0)
      (.ite (.ult (.isub (.word 926#64) (v# 1)) (.word 63#64)) (.isub (.word 926#64) (v# 1))
        (.word 63#64))
      (.word 29#64))
  -- [sh, low, e, lb, hb, s]
  (.let_ "sig" (.or (.and (v# 3) (.word 0x000fffffffffffff#64)) (.word 0x0010000000000000#64))
  (.let_ "q" (.shrv (v# 0) (v# 1))
  -- [q, sig, sh, low, e, lb, hb, s]
  (.let_ "w" (.trunc (.iadd (v# 0)
      (.shl (.ite (v# 3) (.word 0#64) (.isub (v# 4) (.word 897#64))) 23)))
  -- [w, q, sig, sh, low, e, lb, hb, s]
  (.let_ "bad" (.or
      (.shrv (.xor (v# 6) (v# 7)) (.ite (.ult (v# 3) (.word 52#64)) (v# 3) (.word 52#64)))
      (.ite (.eq (.shlv (v# 1) (v# 3)) (v# 2)) (.word 1#64) (.word 0#64)))
  -- [bad, w, q, sig, sh, low, e, lb, hb, s]
  (cwOutIR (v# 1) (v# 0) (v# 9))))))))

/-! ## The value -/

/-- The shift of the significand. -/
def cwSh (l : BitVec 64) : BitVec 64 :=
  if (l >>> 52).ult 897#64 then
    if (926#64 - l >>> 52).ult 63#64 then 926#64 - l >>> 52 else 63#64
  else 29#64

def cwSig (l : BitVec 64) : BitVec 64 := (l &&& 0x000fffffffffffff#64) ||| 0x0010000000000000#64

/-- The word of the lower end of the magnitude. -/
def cwW (l : BitVec 64) : BitVec 32 :=
  (BitVec.setWidth 32 ((cwSig l) >>> ((cwSh l).toNat % 64) +
    (if (l >>> 52).ult 897#64 then 0#64 else l >>> 52 - 897#64) <<< 23))

/-- Zero where the cell decides. -/
def cwBad (l h : BitVec 64) : BitVec 64 :=
  (l ^^^ h) >>> ((if (cwSh l).ult 52#64 then cwSh l else 52#64).toNat % 64) |||
    (if (cwSig l) >>> ((cwSh l).toNat % 64) <<< ((cwSh l).toNat % 64) = cwSig l then 1#64 else 0#64)

/-- The ends. -/
def cwM (l h : BitVec 64) (s : Bool) : Ends32 :=
  endsW (if cwBad l h = 0#64 then
      (if s then (cwW l + 1#32) ||| 0x80000000#32 else cwW l) else 0x7fc00000#32)
    (if cwBad l h = 0#64 then
      (if s then cwW l ||| 0x80000000#32 else cwW l + 1#32) else 0x7fc00000#32)

theorem cwIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (l h : BitVec 64) (s : Bool)
    (ρ : Env Γ) : cwIR.evalM m pool (.cons l (.cons h (.cons s ρ))) = cwM l h s := by
  simp only [cwIR, cwOutIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold cwM cwBad cwW cwSig cwSh endsW
  simp only [BitVec.ult, decide_eq_true_eq]

/-! ## The enclosure -/

/-- The cell of a positive binary64 `l ≥ 2^-1000`, in integers. -/
private theorem cell {n n' : ℕ} (_hE : 23 ≤ n / 2 ^ 52) (_hE' : n / 2 ^ 52 ≤ 1150)
    (k : ℕ) (hk : k = if n / 2 ^ 52 < 897 then min (926 - n / 2 ^ 52) 63 else 29)
    (S q : ℕ) (hS : S = 2 ^ 52 + n % 2 ^ 52) (hq : q = S / 2 ^ k) (hr : q * 2 ^ k ≠ S)
    (hx : n / 2 ^ min k 52 = n' / 2 ^ min k 52) :
    n' / 2 ^ 52 = n / 2 ^ 52 ∧ q * 2 ^ k < S ∧ 2 ^ 52 + n' % 2 ^ 52 < (q + 1) * 2 ^ k := by
  have h1 : q * 2 ^ k < S := lt_of_le_of_ne (hq ▸ Nat.div_mul_le_self _ _) hr
  have hm : min k 52 ≤ 52 := min_le_right _ _
  have he : n' / 2 ^ 52 = n / 2 ^ 52 := by
    have p : 2 ^ min k 52 * 2 ^ (52 - min k 52) = 2 ^ 52 := by rw [← pow_add]; congr 1; omega
    rw [← p, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hx]
  refine ⟨he, h1, ?_⟩
  have hn := Nat.div_add_mod n (2 ^ 52)
  have hn' := Nat.div_add_mod n' (2 ^ 52)
  rw [he] at hn'
  have hS2 : n' % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  rcases le_or_gt k 52 with c | c
  · have mk : min k 52 = k := min_eq_left c
    rw [mk] at hx
    have p : 2 ^ k * 2 ^ (52 - k) = 2 ^ 52 := by rw [← pow_add]; congr 1; omega
    have d : ∀ a : ℕ, (2 ^ 52 * (n / 2 ^ 52) + a) / 2 ^ k =
        2 ^ (52 - k) * (n / 2 ^ 52) + a / 2 ^ k := by
      intro a
      rw [← p, mul_assoc, Nat.mul_add_div (by positivity)]
    have e1 := d (n % 2 ^ 52)
    have e2 := d (n' % 2 ^ 52)
    rw [hn] at e1; rw [hn'] at e2
    have low : n % 2 ^ 52 / 2 ^ k = n' % 2 ^ 52 / 2 ^ k := by omega
    have d2 : ∀ a : ℕ, (2 ^ 52 + a) / 2 ^ k = 2 ^ (52 - k) + a / 2 ^ k := by
      intro a
      conv_lhs => rw [← p]
      rw [Nat.mul_add_div (by positivity)]
    have : (2 ^ 52 + n' % 2 ^ 52) / 2 ^ k = q := by
      rw [d2, ← low, ← d2, ← hS, hq]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).1 (by omega)
  · have big : 2 ^ 53 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) c
    have : 2 ^ k ≤ (q + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- The cell `[W, W + 1]` around `L = S·2^(E-1075)` and `H`. -/
private theorem cell_val {E S T k q W : ℕ} (hE : 23 ≤ E) (hE' : E ≤ 1150)
    (hk : k = if E < 897 then min (926 - E) 63 else 29)
    (hS : 2 ^ 52 ≤ S) (hS' : S < 2 ^ 53) (hT : T < 2 ^ 53) (hq : q = S / 2 ^ k)
    (h1 : q * 2 ^ k < S) (h2 : T < (q + 1) * 2 ^ k)
    (hW : W = q + (if E < 897 then 0 else E - 897) * 2 ^ 23) :
    wordVal W < (S : ℝ) * 2 ^ ((E : ℤ) - 1075) ∧
      (T : ℝ) * 2 ^ ((E : ℤ) - 1075) < wordVal (W + 1) := by
  have P : (0 : ℝ) < 2 ^ ((E : ℤ) - 1075) := zpow_pos (by norm_num) _
  have r1 : ((q : ℝ) * 2 ^ k) * 2 ^ ((E : ℤ) - 1075) < (S : ℝ) * 2 ^ ((E : ℤ) - 1075) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast h1) P
  have r2 : (T : ℝ) * 2 ^ ((E : ℤ) - 1075) < (((q + 1 : ℕ) : ℝ) * 2 ^ k) * 2 ^ ((E : ℤ) - 1075) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast h2) P
  have G : ∀ a : ℕ, ((a : ℝ) * 2 ^ k) * 2 ^ ((E : ℤ) - 1075) =
      (a : ℝ) * 2 ^ ((k : ℤ) + E - 1075) := by
    intro a
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 2; omega
  rw [G] at r1 r2
  have big : ∀ a : ℕ, a ≤ 2 ^ 23 → wordVal a = (a : ℝ) * 2 ^ (-149 : ℤ) := by
    intro a ha
    unfold wordVal
    split_ifs with c
    · rfl
    · have : a = 2 ^ 23 := by omega
      subst this
      unfold wordAbs32
      norm_num
  have nrm : ∀ x a : ℕ, 2 ^ 23 ≤ a → a ≤ 2 ^ 24 →
      wordVal (a + x * 2 ^ 23) = (a : ℝ) * 2 ^ ((x : ℤ) - 149) := by
    intro x a a1 a2
    have nc : ¬ a + x * 2 ^ 23 < 2 ^ 23 := by omega
    unfold wordVal wordAbs32
    rw [ite_eq_right nc]
    rcases Nat.lt_or_ge a (2 ^ 24) with c | c
    · have d : (a + x * 2 ^ 23) / 2 ^ 23 = x + 1 := by omega
      have md : (a + x * 2 ^ 23) % 2 ^ 23 = a - 2 ^ 23 := by omega
      rw [d, md, show 2 ^ 23 + (a - 2 ^ 23) = a by omega]
      congr 2; push_cast; ring
    · have e : a = 2 ^ 24 := by omega
      have d : (a + x * 2 ^ 23) / 2 ^ 23 = x + 2 := by omega
      have md : (a + x * 2 ^ 23) % 2 ^ 23 = 0 := by omega
      rw [d, md, e]
      rw [show (((x + 2 : ℕ)) : ℤ) - 150 = ((x : ℤ) - 149) + 1 by push_cast; ring,
        zpow_add_one₀ (by norm_num)]
      push_cast; ring
  by_cases c : E < 897
  · rw [ite_eq_left c] at hk hW
    rw [zero_mul, add_zero] at hW
    rw [hW]
    have q23 : q < 2 ^ 23 := by
      rw [hq, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le hS' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [big _ q23.le, big _ (by omega)]
    rcases le_or_gt 863 E with d | d
    · have e : (k : ℤ) + E - 1075 = -149 := by omega
      rw [e] at r1 r2
      exact ⟨r1, r2⟩
    · have k63 : k = 63 := by omega
      have q0 : q = 0 := by
        rw [hq, k63]; exact Nat.div_eq_of_lt (lt_trans hS' (by norm_num))
      rw [q0]
      have S0 : (0 : ℝ) < S := by
        have : 0 < S := lt_of_lt_of_le (by positivity) hS
        exact_mod_cast this
      refine ⟨by rw [Nat.cast_zero, zero_mul]; exact mul_pos S0 P, ?_⟩
      have tT : (T : ℝ) ≤ 2 ^ (53 : ℤ) := by exact_mod_cast hT.le
      have a : (T : ℝ) * 2 ^ ((E : ℤ) - 1075) ≤ 2 ^ (53 : ℤ) * 2 ^ (-213 : ℤ) :=
        mul_le_mul tT (zpow_le_zpow_right₀ (by norm_num) (by omega)) P.le (by positivity)
      refine lt_of_le_of_lt a ?_
      rw [← zpow_add₀ (by norm_num)]
      norm_num
  · rw [ite_eq_right c] at hk hW
    have q1 : 2 ^ 23 ≤ q := by
      rw [hq, hk, Nat.le_div_iff_mul_le (by positivity)]
      exact le_trans (by norm_num) hS
    have q2 : q < 2 ^ 24 := by
      rw [hq, hk, Nat.div_lt_iff_lt_mul (by positivity)]
      exact lt_of_lt_of_le hS' (by norm_num)
    have e : (k : ℤ) + E - 1075 = ((E - 897 : ℕ) : ℤ) - 149 := by omega
    rw [e] at r1 r2
    rw [hW, nrm _ _ q1 q2.le, show q + (E - 897) * 2 ^ 23 + 1 = (q + 1) + (E - 897) * 2 ^ 23 by
      omega, nrm _ _ (by omega) (by omega)]
    exact ⟨r1, r2⟩

/-- **The words**: where the cell decides, `val (word W) < l` and `h < val (word (W + 1))`. -/
private theorem cw_words {L H : Binary64} (fL : F64.Fin64 L) (fH : F64.Fin64 H)
    (l0 : 1 / 2 ^ 1000 ≤ F64.val L) (lh : F64.val L ≤ F64.val H) (top : F64.val H ≤ 2 ^ 126)
    (ok : cwBad (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits L))
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits H)) = 0#64) :
    let W := (cwW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits L))).toNat
    W + 1 < 0x7f800000 ∧ wordVal W < F64.val L ∧ F64.val H < wordVal (W + 1) := by
  intro W
  have hpos : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have L0 : 0 < F64.val L := lt_of_lt_of_le hpos l0
  have H0 : 0 < F64.val H := L0.trans_le lh
  have word : ∀ X : Binary64, F64.Fin64 X → 1 / 2 ^ 1000 ≤ F64.val X → F64.val X ≤ 2 ^ 126 →
      23 ≤ ExecFloat.Binary.toNatBits X / 2 ^ 52 ∧ ExecFloat.Binary.toNatBits X / 2 ^ 52 ≤ 1149 ∧
      F64.val X = ((2 ^ 52 + ExecFloat.Binary.toNatBits X % 2 ^ 52 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits X / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
    intro X fX lo hi
    have X0 : 0 < F64.val X := lt_of_lt_of_le hpos lo
    have n64 := F64.toNatBits_lt64 X
    have s0 : ExecFloat.Binary.toNatBits X < 2 ^ 63 := by
      by_contra c
      exact absurd ((F64.val_word_sign X fX).2.1 (by omega)) (not_le.2 X0)
    have e63 : ExecFloat.Binary.toNatBits X / 2 ^ 63 = 0 := by omega
    have md : ExecFloat.Binary.toNatBits X / 2 ^ 52 % 2048 =
        ExecFloat.Binary.toNatBits X / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have e0 : ExecFloat.Binary.toNatBits X / 2 ^ 52 % 2048 ≠ 0 := by
      intro c
      have v := F64.val_of_word_sub X c
      rw [e63, ite_eq_right (by norm_num), one_mul] at v
      have a : ((ExecFloat.Binary.toNatBits X % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ (52 : ℤ) := by
        exact_mod_cast (Nat.mod_lt _ (by positivity)).le
      have b : F64.val X ≤ 2 ^ (52 : ℤ) * 2 ^ (-1074 : ℤ) := by
        rw [v]; exact mul_le_mul_of_nonneg_right a (by positivity)
      rw [← zpow_add₀ (by norm_num)] at b
      have c : (2 : ℝ) ^ ((52 : ℤ) + -1074) < 1 / 2 ^ 1000 := by
        rw [one_div, ← zpow_natCast, ← zpow_neg]
        exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      exact absurd (lt_of_le_of_lt (lo.trans b) c) (lt_irrefl _)
    have v := F64.val_of_word X fX e0
    rw [e63, ite_eq_right (by norm_num), one_mul, md] at v
    rw [md] at e0
    have m1 : (2 : ℝ) ^ (52 : ℤ) ≤ ((2 ^ 52 + ExecFloat.Binary.toNatBits X % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    refine ⟨?_, ?_, v⟩
    · by_contra c
      have a : ((2 ^ 52 + ExecFloat.Binary.toNatBits X % 2 ^ 52 : ℕ) : ℝ) < 2 ^ (53 : ℤ) := by
        have := Nat.mod_lt (ExecFloat.Binary.toNatBits X) (show 0 < 2 ^ 52 by positivity)
        exact_mod_cast (show 2 ^ 52 + ExecFloat.Binary.toNatBits X % 2 ^ 52 < 2 ^ 53 by omega)
      have b : F64.val X < 2 ^ (53 : ℤ) * 2 ^ (-1053 : ℤ) := by
        rw [v]
        exact mul_lt_mul a (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
          (by positivity)
      rw [← zpow_add₀ (by norm_num), show (53 : ℤ) + -1053 = -((1000 : ℕ) : ℤ) by norm_num,
        zpow_neg, zpow_natCast, ← one_div] at b
      exact absurd (lt_of_le_of_lt lo b) (lt_irrefl _)
    · by_contra c
      have a : (2 : ℝ) ^ (52 : ℤ) * 2 ^ (75 : ℤ) ≤ F64.val X := by
        rw [v]
        exact mul_le_mul m1 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
          (by positivity)
      rw [← zpow_add₀ (by norm_num), show (52 : ℤ) + 75 = ((127 : ℕ) : ℤ) by norm_num,
        zpow_natCast] at a
      exact absurd ((a.trans hi).trans_lt (pow_lt_pow_right₀ one_lt_two
        (by norm_num : 126 < 127))) (lt_irrefl _)
  obtain ⟨E0, E1, vL⟩ := word L fL l0 (lh.trans top)
  obtain ⟨-, -, vH⟩ := word H fH (l0.trans lh) top
  have nL := F64.toNatBits_lt64 L
  have nH := F64.toNatBits_lt64 H
  revert ok
  unfold W
  clear W
  generalize ExecFloat.Binary.toNatBits L = n at nL E0 E1 vL ⊢
  generalize ExecFloat.Binary.toNatBits H = n' at nH vH ⊢
  intro ok
  set l := BitVec.ofNat 64 n with hl
  set h := BitVec.ofNat 64 n' with hh
  have ln : l.toNat = n := by rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nL]
  have hn : h.toNat = n' := by rw [hh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nH]
  have en : (l >>> 52).toNat = n / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, ln, Nat.shiftRight_eq_div_pow]
  have low : ((l >>> 52).ult 897#64 = true) ↔ n / 2 ^ 52 < 897 := by
    rw [BitVec.ult, decide_eq_true_eq, en]; rfl
  obtain ⟨k, hk⟩ : ∃ k, k = if n / 2 ^ 52 < 897 then min (926 - n / 2 ^ 52) 63 else 29 :=
    ⟨_, rfl⟩
  have kb : 29 ≤ k ∧ k < 64 := by rw [hk]; split_ifs <;> omega
  have shk : (cwSh l).toNat = k := by
    unfold cwSh
    rw [hk]
    by_cases c : n / 2 ^ 52 < 897
    · rw [ite_eq_left (low.2 c), ite_eq_left c]
      have sub : (926#64 - l >>> 52).toNat = 926 - n / 2 ^ 52 := by
        rw [BitVec.toNat_sub, en]
        change (2 ^ 64 - n / 2 ^ 52 + 926) % 2 ^ 64 = _
        omega
      by_cases d : (926#64 - l >>> 52).ult 63#64 = true
      · rw [ite_eq_left d, sub]
        rw [BitVec.ult, decide_eq_true_eq, sub] at d
        change 926 - n / 2 ^ 52 < 63 at d
        omega
      · rw [ite_eq_right d]
        rw [BitVec.ult, decide_eq_true_eq, sub] at d
        change ¬ 926 - n / 2 ^ 52 < 63 at d
        change 63 = _
        omega
    · rw [ite_eq_right (fun a => c (low.1 a)), ite_eq_right c]
      rfl
  have Sn : (cwSig l).toNat = 2 ^ 52 + n % 2 ^ 52 := by
    unfold cwSig
    rw [BitVec.toNat_or, BitVec.toNat_and, ln]
    change (n &&& (2 ^ 52 - 1)) ||| 2 ^ 52 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm]
    have := Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt n (show 0 < 2 ^ 52 by positivity)) 1
    rw [mul_one] at this
    exact this.symm
  obtain ⟨S, hS⟩ : ∃ S, S = 2 ^ 52 + n % 2 ^ 52 := ⟨_, rfl⟩
  have S1 : 2 ^ 52 ≤ S := by omega
  have S2 : S < 2 ^ 53 := by
    have := Nat.mod_lt n (show 0 < 2 ^ 52 by positivity); omega
  obtain ⟨q, hq⟩ : ∃ q, q = S / 2 ^ k := ⟨_, rfl⟩
  have qn : (cwSig l >>> ((cwSh l).toNat % 64)).toNat = q := by
    rw [BitVec.toNat_ushiftRight, Sn, shk, Nat.mod_eq_of_lt kb.2, Nat.shiftRight_eq_div_pow, hq, hS]
  unfold cwBad at ok
  rw [BitVec.or_eq_zero_iff] at ok
  obtain ⟨ok1, ok2⟩ := ok
  have r : q * 2 ^ k ≠ S := by
    intro c
    have eq : cwSig l >>> ((cwSh l).toNat % 64) <<< ((cwSh l).toNat % 64) = cwSig l := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, qn, shk, Nat.mod_eq_of_lt kb.2, Nat.shiftLeft_eq, c, Sn, ← hS,
        Nat.mod_eq_of_lt (lt_trans S2 (by norm_num))]
    rw [ite_eq_left eq] at ok2
    exact absurd ok2 (by decide)
  have mk : (if (cwSh l).ult 52#64 then cwSh l else 52#64).toNat % 64 = min k 52 := by
    by_cases d : (cwSh l).ult 52#64 = true
    · rw [ite_eq_left d, shk, Nat.mod_eq_of_lt kb.2]
      rw [BitVec.ult, decide_eq_true_eq, shk] at d
      change k < 52 at d
      omega
    · rw [ite_eq_right d]
      rw [BitVec.ult, decide_eq_true_eq, shk] at d
      change ¬ k < 52 at d
      change 52 = _
      omega
  have hx : n / 2 ^ min k 52 = n' / 2 ^ min k 52 := by
    rw [BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff] at ok1
    have z := congrArg BitVec.toNat ok1
    rwa [mk, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, ln, hn,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at z
  obtain ⟨eE, c1, c2⟩ := cell E0 (by omega) k hk S q hS hq r hx
  have Wn : (cwW l).toNat = q + (if n / 2 ^ 52 < 897 then 0 else n / 2 ^ 52 - 897) * 2 ^ 23 ∧
      q + (if n / 2 ^ 52 < 897 then 0 else n / 2 ^ 52 - 897) * 2 ^ 23 + 1 < 0x7f800000 := by
    have x : (if (l >>> 52).ult 897#64 then (0#64 : BitVec 64) else l >>> 52 - 897#64).toNat =
        if n / 2 ^ 52 < 897 then 0 else n / 2 ^ 52 - 897 := by
      by_cases c : n / 2 ^ 52 < 897
      · rw [ite_eq_left (low.2 c), ite_eq_left c]; rfl
      · rw [ite_eq_right (fun a => c (low.1 a)), ite_eq_right c, BitVec.toNat_sub, en]
        change (2 ^ 64 - 897 + n / 2 ^ 52) % 2 ^ 64 = _
        omega
    have xb : (if n / 2 ^ 52 < 897 then 0 else n / 2 ^ 52 - 897) ≤ 252 := by split_ifs <;> omega
    have q24 : q < 2 ^ 24 := by
      rw [hq, Nat.div_lt_iff_lt_mul (by positivity)]
      exact lt_of_lt_of_le S2 (le_trans (by norm_num : 2 ^ 53 ≤ 2 ^ 24 * 2 ^ 29)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) kb.1)))
    refine ⟨?_, by omega⟩
    unfold cwW
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, qn, x, Nat.shiftLeft_eq]
    omega
  refine ⟨by rw [Wn.1]; exact Wn.2, ?_⟩
  have := cell_val (E := n / 2 ^ 52) (S := S) (T := 2 ^ 52 + n' % 2 ^ 52) (k := k) (q := q)
    (W := (cwW l).toNat) E0 (by omega) hk S1 S2
    (by have := Nat.mod_lt n' (show 0 < 2 ^ 52 by positivity); omega) hq c1 c2 Wn.1
  rw [vL, vH, eE, ← hS]
  exact this

/-- The value of a word with the sign bit. -/
private theorem val_signed {W : ℕ} (hW : W < 0x7f800000) :
    Fin32 (ExecFloat.Binary.ofNatBits (W + 2 ^ 31) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (W + 2 ^ 31) : Binary32) = -wordVal W := by
  have t : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (W + 2 ^ 31) : Binary32) =
      W + 2 ^ 31 := toNatBits_ofNatBits32 _ (by omega)
  have f : Fin32 (ExecFloat.Binary.ofNatBits (W + 2 ^ 31) : Binary32) :=
    fin_of_magword (by rw [t]; omega)
  refine ⟨f, ?_⟩
  generalize (ExecFloat.Binary.ofNatBits (W + 2 ^ 31) : Binary32) = x at t f ⊢
  have a := val_eq_wordVal (abs_fin f) (by rw [toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num))
  rw [val_abs f, abs_of_nonpos ((val_word_sign x f).2.1 (by omega)), toNatBits_abs32, t,
    show (W + 2 ^ 31) % 2 ^ 31 = W by omega] at a
  linarith only [a]

private theorem of_ltR {a : Binary32} (ha : Fin32 a) {v : ℝ} (h : LtR a v) : val a < v := by
  rcases h with h | h
  · exact absurd (h ▸ ha) (by unfold Fin32; decide +kernel)
  · exact h.2

private theorem of_gtR {a : Binary32} (ha : Fin32 a) {v : ℝ} (h : GtR a v) : v < val a := by
  rcases h with h | h
  · exact absurd (h ▸ ha) (by unfold Fin32; decide +kernel)
  · exact h.2

/-- **The ends of one cell**: `[±word W, ±word (W+1)]` enclose `±X` strictly. -/
theorem enclX_words {W : ℕ} (W1 : W + 1 < 0x7f800000) {X : ℝ} (aX : wordVal W < X)
    (bX : X < wordVal (W + 1)) (s : Bool) :
    EnclX (ExecFloat.Binary.ofNatBits (if s then W + 1 + 2 ^ 31 else W))
      (ExecFloat.Binary.ofNatBits (if s then W + 2 ^ 31 else W + 1))
      (if s then -X else X) := by
  have W0 : 0 ≤ wordVal W := by
    unfold wordVal; split_ifs
    · positivity
    · unfold wordAbs32; positivity
  have X0 : 0 < X := W0.trans_lt aX
  have fin : ∀ n, n < 0x7f800000 → Fin32 (ExecFloat.Binary.ofNatBits n : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits n : Binary32) = wordVal n := by
    intro n hn
    have f := fin_of_word hn
    have t := toNatBits_ofNatBits32 n (by omega)
    exact ⟨f, by rw [val_eq_wordVal f (by rw [t]; omega), t]⟩
  have none : ∀ z : Binary32, Fin32 z → wordVal W < val z → val z < wordVal (W + 1) → False := by
    intro z fz h1 h2
    have z0 : 0 < val z := W0.trans_lt h1
    obtain ⟨-, zb⟩ := word_pos fz z0
    have zs : ExecFloat.Binary.toNatBits z < 2 ^ 31 := lt_trans zb (by norm_num)
    rw [val_eq_wordVal fz zs] at h1 h2
    have c1 : W < ExecFloat.Binary.toNatBits z := by
      by_contra c
      exact absurd (wordVal_le (not_lt.1 c)) (not_le.2 h1)
    have c2 : ExecFloat.Binary.toNatBits z < W + 1 := by
      by_contra c
      exact absurd (wordVal_le (not_lt.1 c)) (not_le.2 h2)
    omega
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨f1, v1⟩ := fin W (by omega)
    obtain ⟨f2, v2⟩ := fin (W + 1) W1
    refine enclX_of ⟨.inr ⟨f1, v1 ▸ aX.le⟩, .inr ⟨f2, v2 ▸ bX.le⟩, fun z fz h1 h2 => ?_⟩
      (fun z fz e => none z fz (e ▸ aX) (e ▸ bX)) (fun _ _ _ => ?_) (fun h => absurd h
        (not_lt.2 X0.le))
    · refine none z fz ?_ ?_
      · exact v1 ▸ of_ltR f1 h1
      · exact v2 ▸ of_gtR f2 h2
    · rw [signBit_word W (by omega)]
      simp only [decide_eq_false_iff_not]; omega
  · simp only [ite_true]
    obtain ⟨f1, v1⟩ := val_signed (W := W + 1) W1
    obtain ⟨f2, v2⟩ := val_signed (W := W) (by omega)
    refine enclX_of ⟨.inr ⟨f1, by rw [v1]; linarith only [bX]⟩,
      .inr ⟨f2, by rw [v2]; linarith only [aX]⟩, fun z fz h1 h2 => ?_⟩
      (fun z fz e => ?_) (fun h => absurd h (by linarith only [X0])) (fun _ _ _ => ?_)
    · have g1 := of_ltR f1 h1
      have g2 := of_gtR f2 h2
      change val (ExecFloat.Binary.ofNatBits (W + 1 + 2 ^ 31) : Binary32) < val z at g1
      change val z < val (ExecFloat.Binary.ofNatBits (W + 2 ^ 31) : Binary32) at g2
      rw [v1] at g1
      rw [v2] at g2
      exact none (-z) (neg_fin fz) (by rw [val_neg fz]; linarith only [g2])
        (by rw [val_neg fz]; linarith only [g1])
    · exact none (-z) (neg_fin fz) (by rw [val_neg fz, e, neg_neg]; exact aX)
        (by rw [val_neg fz, e, neg_neg]; exact bX)
    · rw [signBit_word _ (by omega)]
      simp only [decide_eq_true_eq]; omega

/-- **The ends of `cwM` enclose** `±X` strictly, or the lower one is NaN. -/
theorem cwM_spec {L H : Binary64} (fL : F64.Fin64 L) (fH : F64.Fin64 H)
    (l0 : 1 / 2 ^ 1000 ≤ F64.val L) {X : ℝ} (lx : F64.val L ≤ X) (xh : X ≤ F64.val H)
    (top : F64.val H ≤ 2 ^ 126) (s : Bool) :
    let y := cwM (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits L))
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits H)) s
    ExecFloat.Binary.isNaN y.1 = true ∨ EnclX y.1 y.2.1 (if s then -X else X) := by
  intro y
  unfold y cwM
  clear y
  by_cases ok : cwBad (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits L))
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits H)) = 0#64
  swap
  · rw [ite_eq_right ok, ite_eq_right ok]
    exact .inl (by unfold endsW; decide +kernel)
  obtain ⟨W1, a, b⟩ := cw_words fL fH l0 (lx.trans xh) top ok
  rw [ite_eq_left ok, ite_eq_left ok]
  right
  generalize cwW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits L)) = w at W1 a b ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = w.toNat := ⟨_, rfl⟩
  rw [← hW] at W1 a b
  have w1 : (w + 1#32).toNat = W + 1 := by
    rw [BitVec.toNat_add, ← hW]; change (W + 1) % 2 ^ 32 = _; omega
  have q := enclX_words W1 (a.trans_le lx) (xh.trans_lt b) s
  have o : ∀ v : BitVec 32, v.toNat < 2 ^ 31 → (v ||| 0x80000000#32).toNat = v.toNat + 2 ^ 31 := by
    intro v hv
    rw [BitVec.toNat_or]
    change v.toNat ||| 2 ^ 31 = _
    have := Nat.two_pow_add_eq_or_of_lt hv 1
    rw [mul_one] at this
    rw [Nat.or_comm, ← this, add_comm]
  unfold endsW
  cases s
  · simp only [Bool.false_eq_true, ite_false] at q ⊢
    rw [← hW, w1]; exact q
  · simp only [ite_true] at q ⊢
    rw [o _ (by omega), o _ (by omega), ← hW, w1]; exact q

end Mathri.F32
