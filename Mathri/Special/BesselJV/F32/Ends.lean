/-
The special values of the binary32 `jv` and `yv` (`coldJ`, `coldY`): `jv_ends`, `yv_ends`; and when the main path is taken (`hot_iff`).
-/
module

public import Mathri.Special.BesselJV.F32.Main
public import Mathri.Special.BesselJV.Spec
public import Mathri.Special.BesselV.F32.Arg
import Mathri.Special.BesselV.F32.Sn
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Special
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.F64 Mathri.Special.BesselV Mathri.Special.BesselJ Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {v x : Binary32}

private theorem c31 : (0x80000000#32).toNat = 2 ^ 31 := rfl
private theorem c7 : (0x7f800000#32).toNat = 0x7f800000 := rfl
private theorem c4 : (0x4b800000#32).toNat = 0x4b800000 := rfl

/-! ## The domain -/

/-- `|v| ≤ 2^24` by the word. -/
theorem ord_iff : Ord32 v ↔ ExecFloat.Binary.toNatBits v % 2 ^ 31 ≤ 0x4b800000 := by
  have e : F32.wordAbs32 0x4b800000 = 2 ^ 24 := by unfold F32.wordAbs32; norm_num
  constructor
  · rintro ⟨hv, h⟩
    by_contra c
    have := F32.wordAbs32_lt (not_le.1 c)
    rw [← F32.abs_val_word hv (by omega), e] at this
    exact not_lt.2 h this
  · intro h
    have hv : F32.Fin32 v := F32.fin_of_magword (by omega)
    refine ⟨hv, ?_⟩
    rcases h.lt_or_eq with h | h
    · exact ((lt24 hv).1 h).le
    · rw [F32.abs_val_word hv (by omega), h, e]

theorem hot_iff (w a : BitVec 32) (hw : w.toNat ≤ 0x7fffffff + 0x80000000) :
    HotJ (w - 1#32) a ↔ w.toNat ≠ 0 ∧ w.toNat < 0x7f800000 ∧ a.toNat ≤ 0x4b800000 := by
  unfold HotJ
  rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl, show (0x4b800001#32).toNat = 0x4b800001 from rfl]
  split_ifs with h
  · constructor
    · intro h2; omega
    · intro h; omega
  · rw [show (0x7fffffff#32).toNat = 0x7fffffff from rfl]; constructor <;> intro h2 <;> omega

/-! ## The integers -/

/-- The integers and their parity. -/
theorem int_j (hv : Ord32 v) : (IntF (aX v) ↔ IsInt (F32.val v)) ∧
    ∀ n : ℤ, |F32.val v| = n → ExecFloat.Binary.toNatBits (mgF (aX v)) % 2 = (n % 2).toNat := by
  obtain ⟨fa, ea⟩ := aX_ok hv.1
  obtain ⟨k, k1, -, -, p, z⟩ := near_ok fa (by rw [ea, abs_abs]; exact hv.2.trans (by norm_num))
  rw [ea] at k1 z
  have eq : ∀ n : ℤ, |F32.val v| = n → n = k := fun n hn => by
    rw [hn] at k1
    by_contra hc
    have : (1 : ℝ) ≤ |((n - k : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hc)
    rw [Int.cast_sub] at this; linarith only [this, k1]
  refine ⟨z.trans ⟨fun h => ?_, fun ⟨n, hn⟩ => ?_⟩, fun n hn => by rw [p, eq n hn]⟩
  · rcases abs_choice (F32.val v) with c | c
    · exact ⟨k, by rw [← h, c]⟩
    · exact ⟨-k, by rw [Int.cast_neg, ← h, c, neg_neg]⟩
  · have h : |F32.val v| = (|n| : ℤ) := by rw [hn, Int.cast_abs]
    rw [h, eq _ h]

private theorem hh : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- Half an odd integer. -/
private theorem half_iff (hv : Ord32 v) : IntF (aX v - f64w 0x3fe0000000000000) ↔ IsHalf (F32.val v) := by
  obtain ⟨fa, ea⟩ := aX_ok hv.1
  have a0 := abs_nonneg (F32.val v)
  have a1 := hv.2
  have H : IsHalf (F32.val v) ↔ ∃ n : ℤ, |F32.val v| - 1 / 2 = n := by
    rcases abs_choice (F32.val v) with c | c <;> rw [c]
    · exact ⟨fun ⟨n, h⟩ => ⟨n, by rw [h]; ring⟩, fun ⟨n, h⟩ => ⟨n, by rw [← h]; ring⟩⟩
    · exact ⟨fun ⟨n, h⟩ => ⟨-n - 1, by rw [h]; push_cast; ring⟩, fun ⟨n, h⟩ => ⟨-n - 1, by push_cast; rw [← h]; ring⟩⟩
  have b : |val (aX v) - val (f64w 0x3fe0000000000000)| ≤ 2 ^ 24 := by
    rw [ea, hh.2, abs_le]; norm_num at a1 ⊢; constructor <;> linarith only [a0, a1]
  obtain ⟨fy, vy⟩ := sub_ok fa hh.1 (b.trans (by norm_num))
  have by' : |val (aX v - f64w 0x3fe0000000000000)| ≤ 2 ^ 40 := by
    have e := rn_err (val (aX v) - val (f64w 0x3fe0000000000000))
    rw [← vy] at e
    have := abs_sub_abs_le_abs_sub (val (aX v - f64w 0x3fe0000000000000)) (val (aX v) - val (f64w 0x3fe0000000000000))
    norm_num [-abs_mul] at e b ⊢; linarith only [e, this, b]
  obtain ⟨k, k1, -, -, -, z⟩ := near_ok fy by'
  rw [H]
  refine z.trans ?_
  rw [ea, hh.2] at vy
  have g := gr_of hv.1
  rw [ea] at g
  have small : |F32.val v| < 1 / 2 ^ 20 → (val (aX v - f64w 0x3fe0000000000000) = k ↔ ∃ n : ℤ, |F32.val v| - 1 / 2 = n) := fun s => by
    have l1 : -(1 / 2) ≤ val (aX v - f64w 0x3fe0000000000000) := by
      rw [vy]; exact rn_ge ⟨-1, -1, by norm_num, by norm_num, by norm_num⟩ (by linarith only [a0])
    have l2 : val (aX v - f64w 0x3fe0000000000000) ≤ -(1 / 4) := by
      rw [vy]; exact rn_le ⟨-1, -2, by norm_num, by norm_num, by norm_num⟩ (by norm_num at s ⊢; linarith only [s])
    have no : ∀ (t : ℝ) (n : ℤ), -(1 / 2) ≤ t → t ≤ -(1 / 4) → t ≠ n := fun t n h1 h2 h => by
      rw [h] at h1 h2
      have p : (-1 : ℝ) < n := by linarith only [h1]
      have q : (n : ℝ) < 0 := by linarith only [h2]
      have p : -1 < n := by exact_mod_cast p
      have q : n < 0 := by exact_mod_cast q
      omega
    exact ⟨fun h => absurd h (no _ _ l1 l2), fun ⟨n, h⟩ => absurd h (no _ _ (by linarith only [a0]) (by norm_num at s ⊢; linarith only [s]))⟩
  rcases g with (g | ⟨-, g⟩) | ⟨m, hm⟩
  · exact small (by rw [g]; positivity)
  · exact small g
  -- otherwise the difference is exact
  have ex : OnGrid (|F32.val v| - 1 / 2) := by
    rcases lt_or_ge |F32.val v| 1 with s | s
    · rw [hm, div_lt_one (by positivity)] at s
      have s : m < 2 ^ 43 := by exact_mod_cast s
      have t : 0 ≤ m := by rw [hm] at a0; have := (div_nonneg_iff.1 a0).resolve_right (fun h => absurd h.2 (by norm_num)); exact_mod_cast this.1
      exact ⟨m - 2 ^ 42, -43, by rw [hm]; push_cast; norm_num; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
    · obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hv.1) 0 (by simpa using s)
      have e : F32.val v = n / 2 ^ 23 := by rw [hn]; norm_num; ring
      have n2 : |n| ≤ 2 ^ 47 := by
        rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 23), div_le_iff₀ (by positivity), ← Int.cast_abs] at a1
        have : ((|n| : ℤ) : ℝ) ≤ 2 ^ 47 := a1.trans (by norm_num)
        exact_mod_cast this
      refine ⟨|n| - 2 ^ 22, -23, by rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 23)]; push_cast; norm_num; ring, ?_, by norm_num⟩
      have := abs_nonneg n
      rw [abs_lt]; constructor <;> omega
  rw [roundAt_of_onGrid ex] at vy
  rw [vy] at k1 ⊢
  refine ⟨fun h => ⟨k, h⟩, fun ⟨n, h⟩ => ?_⟩
  rw [h] at k1 ⊢
  by_contra c
  have : (1 : ℝ) ≤ |((n - k : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun h => c (by rw [h]))
  rw [Int.cast_sub] at this; linarith only [this, k1]

/-! ## The words -/

theorem word_eq {w : ℕ} (h : ExecFloat.Binary.toNatBits x = w) : x = ExecFloat.Binary.ofNatBits w := by
  rw [← h]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm
private theorem inf_word : ExecFloat.Binary.toNatBits F32.inf32 = 0x7f800000 := by decide +kernel
private theorem ninf_word : ExecFloat.Binary.toNatBits F32.ninf32 = 0xff800000 := by decide +kernel
theorem nan_w : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by decide +kernel

private theorem nan_gt (hx : ExecFloat.Binary.isNaN x = true) : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have h := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h; omega

private theorem eqw (w : BitVec 32) (c : BitVec 32) : w = c ↔ w.toNat = c.toNat := ⟨fun h => by rw [h], BitVec.eq_of_toNat_eq⟩

private theorem or0 (a b : BitVec 32) : a ||| b = 0#32 ↔ a.toNat = 0 ∧ b.toNat = 0 := by
  rw [eqw, BitVec.toNat_or, show (0#32).toNat = 0 from rfl, Nat.or_eq_zero_iff]

private theorem od_eq (y : Binary64) : odF y = if ExecFloat.Binary.toNatBits (mgF y) % 2 = 0 then 0#32 else 0x80000000#32 := od_ok y

/-- `coldJ` by the words. -/
private theorem coldJ_eq (v x : Binary32) : coldJ (wd x) (wd v) (aX v) =
    if 0x4b800000 < ExecFloat.Binary.toNatBits v % 2 ^ 31 then 0x7fc00000#32
    else if 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 then 0x7fc00000#32
    else if IntF (aX v) then (if ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 ∧ ExecFloat.Binary.toNatBits v % 2 ^ 31 = 0 then 0x3f800000#32 else
      (wd x ^^^ wd v) &&& odF (aX v))
    else if ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 then
      (if ExecFloat.Binary.toNatBits v < 2 ^ 31 then 0#32 else 0x7f800000#32 ^^^ odF (aX v - f64w 0x3fe0000000000000))
    else if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0#32 else 0x7fc00000#32 := by
  unfold coldJ
  simp only [or0, eqw (_ &&& 0x7fffffff#32), wa_nat, wd_nat, c31, c7, c4, show (0#32).toNat = 0 from rfl]

private theorem coldY_eq (v x : Binary32) : coldY (wd x) (wd v) (aX v) =
    if 0x4b800000 < ExecFloat.Binary.toNatBits v % 2 ^ 31 then 0x7fc00000#32
    else if 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 then 0x7fc00000#32
    else if ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 then
      (if ExecFloat.Binary.toNatBits v < 2 ^ 31 then 0xff800000#32 else if IntF (aX v - f64w 0x3fe0000000000000) then odF (aX v - f64w 0x3fe0000000000000) else
        0xff800000#32 ^^^ odF (aX v))
    else if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0#32 else 0x7fc00000#32 := by
  unfold coldY
  simp only [eqw (_ &&& 0x7fffffff#32), wa_nat, wd_nat, c31, c7, c4, show (0#32).toNat = 0 from rfl]

theorem jvF_eq (fma : Bool) (HI MID : List (BitVec 64)) (v x : Binary32) : jvF fma HI MID v x =
    if HotJ ((wd x &&& 0x7fffffff#32) - 1#32) (wd v &&& 0x7fffffff#32) then
      if (wd x).toNat < (0x80000000#32).toNat then rndF (jyV fma HI MID false (wd v) (wd x) (extF v) (aX v) (aX x))
      else if IntF (aX v) then rndF (flF (mgF (aX v)) (jyV fma HI MID false (wd v) (wd x) (extF v) (aX v) (aX x)))
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
    else ExecFloat.Binary.ofNatBits (coldJ (wd x) (wd v) (aX v)).toNat := rfl

theorem yvF_eq (fma : Bool) (HI MID : List (BitVec 64)) (v x : Binary32) : yvF fma HI MID v x =
    if HotJ (wd x - 1#32) (wd v &&& 0x7fffffff#32) then rndF (jyV fma HI MID true (wd v) (wd x) (extF v) (aX v) (extF x))
    else ExecFloat.Binary.ofNatBits (coldY (wd x) (wd v) (aX v)).toNat := rfl

private theorem coldj (fma : Bool) (HI MID : List (BitVec 64)) (h : ¬ (ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∧
    ExecFloat.Binary.toNatBits v % 2 ^ 31 ≤ 0x4b800000)) : jvF fma HI MID v x = ExecFloat.Binary.ofNatBits (coldJ (wd x) (wd v) (aX v)).toNat := by
  rw [jvF_eq, ite_eq_right fun c => h ?_]
  have := (hot_iff _ _ (by rw [wa_nat]; omega)).1 c
  rwa [wa_nat, wa_nat] at this

private theorem coldy (fma : Bool) (HI MID : List (BitVec 64)) (h : ¬ (ExecFloat.Binary.toNatBits x ≠ 0 ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 ∧
    ExecFloat.Binary.toNatBits v % 2 ^ 31 ≤ 0x4b800000)) : yvF fma HI MID v x = ExecFloat.Binary.ofNatBits (coldY (wd x) (wd v) (aX v)).toNat := by
  have hw := F32.bits32_lt x
  rw [yvF_eq, ite_eq_right fun c => h ?_]
  have := (hot_iff _ _ (by rw [wd_nat]; omega)).1 c
  rwa [wa_nat, wd_nat] at this

/-- The sign bit. -/
private theorem sg (x : Binary32) : wd x &&& 0x80000000#32 = if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0#32 else 0x80000000#32 :=
  F32.sign_mask32 _ (F32.bits32_lt x)

/-- The word of a zero with the sign of an integer order. -/
private theorem sgn2 (v x : Binary32) : (wd x ^^^ wd v) &&& 0x80000000#32 =
    if (ExecFloat.Binary.toNatBits x < 2 ^ 31 ↔ ExecFloat.Binary.toNatBits v < 2 ^ 31) then 0#32 else 0x80000000#32 := by
  have : (wd x ^^^ wd v) &&& 0x80000000#32 = (wd x &&& 0x80000000#32) ^^^ (wd v &&& 0x80000000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
  rw [this, sg, sg]
  by_cases a : ExecFloat.Binary.toNatBits x < 2 ^ 31 <;> by_cases b : ExecFloat.Binary.toNatBits v < 2 ^ 31 <;>
    simp only [a, b, ite_true, ite_false, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero, iff_true, iff_false, not_true_eq_false]

/-- The parity of an integer order. -/
private theorem od_int (hv : Ord32 v) (hi : IsInt (F32.val v)) :
    (IsOdd (F32.val v) → odF (aX v) = 0x80000000#32) ∧ (¬ IsOdd (F32.val v) → odF (aX v) = 0#32) := by
  obtain ⟨n, hn⟩ := hi
  have p := (int_j hv).2 |n| (by rw [hn, Int.cast_abs])
  have a : |n| % 2 = n % 2 := by
    rcases abs_choice n with c | c <;> rw [c]
    omega
  rw [a] at p
  have o : IsOdd (F32.val v) ↔ n % 2 = 1 := by
    constructor
    · rintro ⟨m, hm, h⟩
      have : n = m := by exact_mod_cast hn.symm.trans hm
      rwa [this]
    · exact fun h => ⟨n, hn, h⟩
  rw [od_eq, p, o]
  constructor <;> intro h
  · rw [h]; rfl
  · rw [show n % 2 = 0 by omega]; rfl

private theorem sign_v (hv : F32.Fin32 v) (h : F32.val v ≠ 0) : ExecFloat.Binary.toNatBits v < 2 ^ 31 ↔ 0 < F32.val v := by
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign v hv
  exact ⟨fun c => lt_of_le_of_ne (s1 c) h.symm, fun c => by by_contra d; linarith only [s2 (not_lt.1 d), c]⟩

private theorem odd_ne {t : ℝ} (h : IsOdd t) : t ≠ 0 := fun e => by
  obtain ⟨n, hn, h2⟩ := h
  have : n = 0 := by exact_mod_cast (hn.symm.trans e)
  omega

/-- **`J_v`.** -/
theorem jv_ends (fma : Bool) (HI MID : List (BitVec 64)) : JvEnds32 (jvF fma HI MID) := by
  refine ⟨fun v x hv hx h0 => ?_, fun v hv => ?_, fun v x hv hn hx => ?_, fun v x hv => ?_, fun v x h => ?_⟩
  · have a := F32.word_zero hx h0
    have b := ord_iff.1 hv
    rw [coldj fma HI MID (by omega), coldJ_eq, a, ite_eq_right (by omega), ite_eq_right (by norm_num)]
    have io := (int_j hv).1
    refine ⟨fun e => ?_, fun e => ?_, fun e0 e1 e2 => ?_, fun e0 e1 => ?_⟩
    · rw [ite_eq_left (io.2 ⟨0, by rw [e, Int.cast_zero]⟩), ite_eq_left ⟨rfl, F32.word_zero hv.1 e⟩]; rfl
    · have hi : IsInt (F32.val v) := e.imp fun _ h => h.1
      have ne := odd_ne e
      rw [ite_eq_left (io.2 hi), ite_eq_right (fun c => F32.word_nonzero hv.1 ne c.2), (od_int hv hi).1 e, sgn2]
      simp only [sign_v hv.1 ne]
      have hw := F32.bits32_lt x
      have z0 : ExecFloat.Binary.toNatBits F32.zero32 = 0 := by decide +kernel
      have xw : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
      rcases xw with w | w
      · rw [w, show x = F32.zero32 from (word_eq w).trans (word_eq z0).symm]
        by_cases p : 0 < F32.val v
        · simp only [p, ite_true, Nat.ofNat_pos, pow_pos]; exact (word_eq z0).symm
        · simp only [p, ite_true, ite_false, Nat.ofNat_pos, pow_pos, iff_false, not_true_eq_false]; rfl
      · have ne2 : x ≠ F32.zero32 := fun h => by rw [h, z0] at w; exact absurd w (by norm_num)
        rw [w]
        by_cases p : 0 < F32.val v
        · simp only [p, ite_true, show ¬ (0x80000000 < 2 ^ 31) by norm_num, false_iff, not_true_eq_false, ite_false]; exact (word_eq w).symm
        · simp only [p, ite_false, show ¬ (0x80000000 < 2 ^ 31) by norm_num, ite_true, ne2]; exact (word_eq z0).symm
    · by_cases hi : IsInt (F32.val v)
      · rw [ite_eq_left (io.2 hi), ite_eq_right (fun c => F32.word_nonzero hv.1 e0 c.2), (od_int hv hi).2 e1, BitVec.and_zero]; rfl
      · have p := e2.resolve_right hi
        rw [ite_eq_right (fun c => hi (io.1 c)), ite_eq_left rfl, ite_eq_left ((sign_v hv.1 e0).2 p)]; rfl
    · rw [ite_eq_right (fun c => e1 (io.1 c)), ite_eq_left rfl, ite_eq_right (fun c => by linarith only [(sign_v hv.1 e0.ne).1 c, e0]), od_eq]
      by_cases g : 0 < Real.Gamma (F32.val v + 1)
      · rw [ite_eq_left g, ite_eq_left ((gam_ok hv.1 e0 e1).2 g)]; decide +kernel
      · rw [ite_eq_right g, ite_eq_right (fun c => g ((gam_ok hv.1 e0 e1).1 c))]; decide +kernel
  · have b := ord_iff.1 hv
    have io := (int_j hv).1
    have ni : ¬ (ExecFloat.Binary.toNatBits F32.inf32 % 2 ^ 31 = 0 ∧ ExecFloat.Binary.toNatBits v % 2 ^ 31 = 0) := by rw [inf_word]; norm_num
    have nn : ¬ (ExecFloat.Binary.toNatBits F32.ninf32 % 2 ^ 31 = 0 ∧ ExecFloat.Binary.toNatBits v % 2 ^ 31 = 0) := by rw [ninf_word]; norm_num
    have P : jvF fma HI MID v F32.inf32 = ExecFloat.Binary.ofNatBits (if IntF (aX v) then (if ExecFloat.Binary.toNatBits v < 2 ^ 31 then 0#32 else 0x80000000#32) &&& odF (aX v)
        else 0#32).toNat := by
      rw [coldj fma HI MID (by rw [inf_word]; omega), coldJ_eq, ite_eq_right (by omega), ite_eq_right (by rw [inf_word]; norm_num), ite_eq_right ni,
        ite_eq_right (by rw [inf_word]; norm_num : ¬ ExecFloat.Binary.toNatBits F32.inf32 % 2 ^ 31 = 0), ite_eq_left (by rw [inf_word]; norm_num : ExecFloat.Binary.toNatBits F32.inf32 < 2 ^ 31)]
      by_cases hi : IntF (aX v)
      · rw [ite_eq_left hi, ite_eq_left hi, od_eq]
        split_ifs with q p p
        · rw [BitVec.and_zero, BitVec.and_zero]
        · rw [BitVec.and_zero, BitVec.and_zero]
        · rw [sgn2, inf_word, ite_eq_left (iff_of_true (by norm_num) p)]; rfl
        · rw [sgn2, inf_word, ite_eq_right (fun c => p (c.1 (by norm_num)))]; rfl
      · rw [ite_eq_right hi, ite_eq_right hi]
    have N : jvF fma HI MID v F32.ninf32 = ExecFloat.Binary.ofNatBits (if IntF (aX v) then (if ExecFloat.Binary.toNatBits v < 2 ^ 31 then 0x80000000#32 else 0#32) &&& odF (aX v)
        else 0x7fc00000#32).toNat := by
      rw [coldj fma HI MID (by rw [ninf_word]; omega), coldJ_eq, ite_eq_right (by omega), ite_eq_right (by rw [ninf_word]; norm_num), ite_eq_right nn,
        ite_eq_right (by rw [ninf_word]; norm_num : ¬ ExecFloat.Binary.toNatBits F32.ninf32 % 2 ^ 31 = 0), ite_eq_right (by rw [ninf_word]; norm_num : ¬ ExecFloat.Binary.toNatBits F32.ninf32 < 2 ^ 31)]
      by_cases hi : IntF (aX v)
      · rw [ite_eq_left hi, ite_eq_left hi, od_eq]
        split_ifs with q p p
        · rw [BitVec.and_zero, BitVec.and_zero]
        · rw [BitVec.and_zero, BitVec.and_zero]
        · rw [sgn2, ninf_word, ite_eq_right (fun c => absurd (c.2 p) (by norm_num))]; rfl
        · rw [sgn2, ninf_word, ite_eq_left (iff_of_false (by norm_num) p)]; rfl
      · rw [ite_eq_right hi, ite_eq_right hi]
    have sv := F32.val_word_sign v hv.1
    refine ⟨fun e h => ?_, fun h => ?_, fun e h => ?_, fun hi h => ?_⟩
    · have hi : IsInt (F32.val v) := e.imp fun _ h => h.1
      rw [P, ite_eq_left (io.2 hi), (od_int hv hi).1 e, ite_eq_right (fun c => by linarith only [sv.1 c, h])]; rfl
    · rw [P]
      by_cases hi : IsInt (F32.val v)
      · rw [ite_eq_left (io.2 hi)]
        by_cases e : IsOdd (F32.val v)
        · rw [ite_eq_left ((sign_v hv.1 (odd_ne e)).2 (lt_of_le_of_ne (h.resolve_left (not_not.2 e)) (odd_ne e).symm)), BitVec.zero_and]; rfl
        · rw [(od_int hv hi).2 e, BitVec.and_zero]; rfl
      · rw [ite_eq_right (fun c => hi (io.1 c))]; rfl
    · have hi : IsInt (F32.val v) := e.imp fun _ h => h.1
      rw [N, ite_eq_left (io.2 hi), (od_int hv hi).1 e, ite_eq_left ((sign_v hv.1 h.ne').2 h)]; rfl
    · rw [N, ite_eq_left (io.2 hi)]
      by_cases e : IsOdd (F32.val v)
      · rw [ite_eq_right (fun c => by linarith only [sv.1 c, h.resolve_left (not_not.2 e)]), BitVec.zero_and]; rfl
      · rw [(od_int hv hi).2 e, BitVec.and_zero]; rfl
  · have b := ord_iff.1 hv
    have io := (int_j hv).1
    rcases hx with rfl | ⟨hx, h⟩
    · rw [coldj fma HI MID (by rw [ninf_word]; omega), coldJ_eq, ninf_word, ite_eq_right (by omega), ite_eq_right (by norm_num), ite_eq_right (fun c => hn (io.1 c)),
        ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; exact nan_w
    · rw [jvF_eq, ite_eq_left ((hot_iff _ _ (by rw [wa_nat]; omega)).2 (by
        rw [wa_nat, wa_nat]; exact ⟨F32.word_nonzero hx h.ne, F32.word_fin hx, b⟩)), wd_nat, c31, ite_eq_right (fun c => by linarith only [(F32.val_word_sign x hx).1 c, h]),
        ite_eq_right (fun c => hn (io.1 c))]; exact nan_w
  · have c : ¬ ExecFloat.Binary.toNatBits v % 2 ^ 31 ≤ 0x4b800000 := fun h => hv (ord_iff.2 h)
    rw [coldj fma HI MID (by omega), coldJ_eq, ite_eq_left (by omega)]; exact nan_w
  · have c := nan_gt h
    rw [coldj fma HI MID (by omega), coldJ_eq, ite_eq_left c, ite_self]; exact nan_w

/-- The sign of `cos(πv)`. -/
private theorem cos_sg (hv : Ord32 v) (hh : ¬ IsHalf (F32.val v)) :
    ExecFloat.Binary.toNatBits (mgF (aX v)) % 2 = 0 ↔ 0 < Real.cos (Real.pi * F32.val v) := by
  obtain ⟨fa, ea⟩ := aX_ok hv.1
  obtain ⟨k, k1, -, -, p, -⟩ := near_ok fa (by rw [ea, abs_abs]; exact hv.2.trans (by norm_num))
  rw [ea] at k1
  have e : Real.cos (Real.pi * F32.val v) = Real.cos (Real.pi * |F32.val v|) := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
  have s := sin_half (|F32.val v| + 1 / 2) k
  rw [show Real.pi * (|F32.val v| + 1 / 2) = Real.pi * |F32.val v| + Real.pi / 2 by ring, show Real.pi * (|F32.val v| + 1 / 2 - k) = Real.pi * (|F32.val v| - k) + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.sin_add_pi_div_two] at s
  have half : ∀ n : ℤ, |F32.val v| ≠ n + 1 / 2 := fun n h => hh (by
    rcases abs_choice (F32.val v) with c | c <;> rw [c] at h
    · exact ⟨n, h⟩
    · exact ⟨-n - 1, by push_cast; linarith only [h]⟩)
  have k2 : |(|F32.val v| - k)| < 1 / 2 := lt_of_le_of_ne k1 fun h => by
    rcases abs_choice (|F32.val v| - k) with c | c <;> rw [c] at h
    · exact half k (by linarith only [h])
    · exact half (k - 1) (by push_cast; linarith only [h])
  have q : 0 < Real.cos (Real.pi * (|F32.val v| - k)) := by
    obtain ⟨a, b⟩ := abs_lt.1 k2
    have := Real.pi_pos
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [mul_lt_mul_of_pos_left a this], by linarith only [mul_lt_mul_of_pos_left b this]⟩
  rw [e, s, p]
  split_ifs with h
  · rw [one_mul]; exact ⟨fun _ => q, fun _ => by rw [h]; rfl⟩
  · rw [neg_one_mul]; exact ⟨fun c => by omega, fun c => by linarith only [c, q]⟩

/-- **`Y_v`.** -/
theorem yv_ends (fma : Bool) (HI MID : List (BitVec 64)) : YvEnds32 (yvF fma HI MID) := by
  refine ⟨fun v x hv hx h0 => ?_, fun v hv => ?_, fun v x hx => ?_, fun v x hv => ?_, fun v x h => ?_⟩
  · have a := F32.word_zero hx h0
    have b := ord_iff.1 hv
    have hw := F32.bits32_lt x
    rw [coldy fma HI MID (by omega), coldY_eq, a, ite_eq_right (by omega), ite_eq_right (by norm_num), ite_eq_left rfl]
    have sv := F32.val_word_sign v hv.1
    refine ⟨fun h => ?_, fun h hh => ?_, fun h hh => ?_⟩
    · split_ifs with c d
      · decide +kernel
      · -- `-0`
        have z : F32.val v = 0 := le_antisymm (sv.2.1 (not_lt.1 c)) h
        obtain ⟨n, hn⟩ := (half_iff hv).1 d
        rw [z] at hn
        have : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [hn]
        have : 2 * n + 1 = 0 := by exact_mod_cast this
        omega
      · have z : F32.val v = 0 := le_antisymm (sv.2.1 (not_lt.1 c)) h
        have : ¬ IsOdd (F32.val v) := fun o => odd_ne o z
        rw [(od_int hv ⟨0, by rw [z, Int.cast_zero]⟩).2 this]; decide +kernel
    · rw [ite_eq_right (fun c => by linarith only [sv.1 c, h]), ite_eq_left ((half_iff hv).2 hh), od_eq]
      split_ifs
      · left; decide +kernel
      · right; decide +kernel
    · rw [ite_eq_right (fun c => by linarith only [sv.1 c, h]), ite_eq_right (fun c => hh ((half_iff hv).1 c)), od_eq]
      by_cases g : 0 < Real.cos (Real.pi * F32.val v)
      · rw [ite_eq_left g, ite_eq_left ((cos_sg hv hh).2 g)]; decide +kernel
      · rw [ite_eq_right g, ite_eq_right (fun c => g ((cos_sg hv hh).1 c))]; decide +kernel
  · have b := ord_iff.1 hv
    rw [coldy fma HI MID (by rw [inf_word]; omega), coldY_eq, inf_word, ite_eq_right (by omega), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; rfl
  · have a : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
      rcases hx with rfl | ⟨hx, h⟩
      · rw [ninf_word]; norm_num
      · refine ⟨?_, F32.word_nonzero hx h.ne⟩
        by_contra c; linarith only [(F32.val_word_sign x hx).1 (by omega), h]
    rw [coldy fma HI MID (by omega), coldY_eq, ite_eq_right a.2, ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31), ite_self, ite_self]; exact nan_w
  · have c : ¬ ExecFloat.Binary.toNatBits v % 2 ^ 31 ≤ 0x4b800000 := fun h => hv (ord_iff.2 h)
    rw [coldy fma HI MID (by omega), coldY_eq, ite_eq_left (by omega)]; exact nan_w
  · have c := nan_gt h
    rw [coldy fma HI MID (by omega), coldY_eq, ite_eq_left c, ite_self]; exact nan_w

end Mathri.Special.BesselJV.F32
