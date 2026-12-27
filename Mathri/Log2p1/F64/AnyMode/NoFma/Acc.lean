/-
The accurate path of `log2p1_in` without FMA in every rounding mode: the split `1 + x = X + T`
computed in the mode (exact, `split_spec`), then the truncating paths of `_in` (`slow_ok`, axiom
`Mathri.TMD.log2p1_in_tmd`).
-/
module

public import Mathri.Log2p1.F64.AnyMode.NoFma.AccErr
public import Mathri.Log2p1.F64.IN.Inst
public import Mathri.Log1p.F64.AnyMode.NoFma.In
import Mathri.Log2p1.F64.CR.LinAccM
import Mathri.Log2p1.F64.IN.LinM
import Mathri.F64.EndsSIR
import Mathri.F64.EndsZ
import Mathri.F64.InShellM
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.IR.LinMode
import Mathri.F64.Exact
import Mathri.Log1p.F64.CR.FastArg
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute

@[expose] public section

namespace Mathri.Log2p1.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log2p1 Mathri.Log1p.AnyMode Mathri.Log1p.AnyMode.NoFma
  Mathri.Log2.F64.Data FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The split `1 + x = X + T` -/

/-- A multiple of `2^e` up to `2^(e+53)` is on the grid. -/
private theorem onGrid_le {v : ℝ} {n e : ℤ} (h : v = n * 2 ^ e) (hv : |v| ≤ 2 ^ (e + 53))
    (he : -1074 ≤ e) : OnGrid v := by
  have p := two_zpow_pos e
  have hn : |n| ≤ 2 ^ 53 := by
    rw [h, abs_mul, abs_of_pos p, show e + 53 = 53 + e by ring, zpow_add₀ (by norm_num)] at hv
    have := le_of_mul_le_mul_right hv p
    rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℤ) : ℝ) by norm_num, ← Int.cast_abs] at this
    exact_mod_cast this
  rcases lt_or_eq_of_le hn with c | c
  · rw [h]; exact onGrid_of_int n e c he
  · have g : ∀ s : ℤ, |s| < 2 ^ 53 → n = s * 2 → OnGrid v := fun s hs e2 => by
      have : v = (s : ℝ) * 2 ^ (e + 1) := by
        rw [h, e2, zpow_add_one₀ (by norm_num)]; push_cast; ring
      rw [this]; exact onGrid_of_int s (e + 1) hs (by omega)
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2 ^ 53) |>.1 c with k | k
    · exact g (2 ^ 52) (by norm_num) (by rw [k]; norm_num)
    · exact g (-2 ^ 52) (by norm_num) (by rw [k]; norm_num)

/-- The error of a rounding, against a power of two below the rounded value. -/
private theorem err_le (m : Mode) {z : ℝ} (hz : (2 : ℝ) ^ (-1022 : ℤ) ≤ z) :
    ∃ e : ℤ, (2 : ℝ) ^ e ≤ z ∧ z < 2 ^ (e + 1) ∧
      (-1074 ≤ e → (2 : ℝ) ^ e ≤ Model.roundAt fmt z m) ∧ |Model.roundAt fmt z m - z| ≤ 2 ^ (e - 52) := by
  have z0 : 0 < z := lt_of_lt_of_le (two_zpow_pos _) hz
  obtain ⟨e, h1, h2⟩ := exists_mem_Ico_zpow z0 (one_lt_two (α := ℝ))
  have hE : -1022 < e + 1 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (hz.trans_lt h2)
  refine ⟨e, h1, h2, fun he => ?_, ?_⟩
  · have g : OnGrid ((2 : ℝ) ^ e) := by simpa using onGrid_of_int 1 e (by norm_num) he
    have := Model.roundAt_mono fmt h1 m
    rwa [roundAtM_of_onGrid m g] at this
  · have a := Model.abs_roundAt_sub_le_halfUlps_mul fmt z m
    have b : (m.halfUlps : ℝ) ≤ 2 := by
      cases m <;> simp [Model.IEEERoundingMode.halfUlps]
    have c : ulp z ≤ 2 ^ (e - 52) := by
      have := ulp_le_of_lt z0.ne' (E := e + 1) (by omega) (by rwa [abs_of_pos z0])
      rwa [show e + 1 - 53 = e - 52 by ring] at this
    change |Model.roundAt fmt z m - z| ≤ (m.halfUlps : ℝ) * (ulp z / 2) at a
    have u0 : 0 ≤ ulp z / 2 := by
      have m0 : (0 : ℝ) < m.halfUlps := by cases m <;> simp [Model.IEEERoundingMode.halfUlps]
      exact (mul_nonneg_iff_of_pos_left m0).1 ((abs_nonneg _).trans a)
    refine a.trans ((mul_le_mul_of_nonneg_right b u0).trans ?_)
    linarith only [c]

/-- `X` of the split, in the mode. -/
noncomputable def splitX (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x4340000000000000#64).toNat then
    ExecFloat.Binary.add
      (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3ff0000000000000#64).toNat then d64 wOne64 else x)
      (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3ff0000000000000#64).toNat then x else d64 wOne64) m
  else x

/-- `T` of the split, in the mode. -/
noncomputable def splitT (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x4340000000000000#64).toNat then
    ExecFloat.Binary.sub
      (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3ff0000000000000#64).toNat then x else d64 wOne64)
      (ExecFloat.Binary.sub (splitX m x)
        (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          (0x3ff0000000000000#64).toNat then d64 wOne64 else x) m) m
  else d64 wOne64

/-- The two rounded operations of the split are exact: from `X = RN_m(1 + x)` with `X - b`
and `1 + x - X` on the grid. -/
private theorem two_sum (m : Mode) {a b X : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hX : Fin64 X ∧ val X = Model.roundAt fmt (val a + val b) m) (g1 : OnGrid (val X - val a))
    (g2 : OnGrid (val a + val b - val X)) (s1 : |val X - val a| ≤ 2 ^ (1023 : ℤ))
    (s2 : |val a + val b - val X| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.sub b (ExecFloat.Binary.sub X a m) m) ∧
      val X + val (ExecFloat.Binary.sub b (ExecFloat.Binary.sub X a m) m) = val a + val b := by
  have i := subM_spec m hX.1 fa s1
  rw [roundAtM_of_onGrid m g1] at i
  have e : val b - (val X - val a) = val a + val b - val X := by ring
  have o := subM_spec m fb i.1 (by rw [i.2, e]; exact s2)
  rw [i.2, e, roundAtM_of_onGrid m g2] at o
  exact ⟨o.1, by rw [o.2]; ring⟩

/-- **The split is exact** in every mode, for `x > -1` with `|x| ≥ 2^-8`. -/
theorem split_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (h8 : 1 / 2 ^ 8 ≤ |val x|) : LpSplit x (splitX m x) (splitT m x) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have big : ∀ {r : ℝ}, |r| ≤ 2 ^ (900 : ℤ) → |r| ≤ 2 ^ (1023 : ℤ) := fun h =>
    h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have p54 : (2 : ℝ) ^ (54 : ℤ) ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have n54 : (2 : ℝ) ^ (54 : ℤ) = 2 ^ 54 := zpow_natCast _ 54
  -- `1 + x` is at least `2^-53`
  have low : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 + val x := by
    rcases lt_or_ge (val x) (-(1 / 2)) with s | s
    · have h : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
        rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_neg (s.trans (by norm_num))]
        linarith only [s]
      obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) (-1) h
      rw [show (-1 : ℤ) - 52 = -53 by norm_num] at hk
      have e : 1 + val x = ((2 ^ 53 + k : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
        push_cast; rw [add_mul, ← hk]; norm_num
      have p53 : (0 : ℝ) < 2 ^ (-53 : ℤ) := two_zpow_pos _
      have pos : 0 < 1 + val x := by linarith only [h1]
      rw [e] at pos ⊢
      have a : (0 : ℝ) < ((2 ^ 53 + k : ℤ) : ℝ) := (mul_pos_iff_of_pos_right p53).1 pos
      have a' : (0 : ℤ) < 2 ^ 53 + k := by exact_mod_cast a
      have b : (1 : ℝ) ≤ ((2 ^ 53 + k : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 a'
      exact le_mul_of_one_le_left p53.le b
    · have : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 := by norm_num
      exact this.trans (by linarith only [s])
  have low' : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + val x :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans low
  obtain ⟨e, e1, e2, eX, eerr⟩ := err_le m low'
  have he : -53 ≤ e := by
    have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (low.trans_lt e2)
    omega
  have X2 := eX (by omega)
  have X53 : 1 / 2 ^ 53 ≤ Model.roundAt fmt (1 + val x) m := by
    have g : OnGrid ((2 : ℝ) ^ (-53 : ℤ)) := by
      simpa using onGrid_of_int 1 (-53) (by norm_num) (by norm_num)
    have := Model.roundAt_mono fmt low m
    rw [roundAtM_of_onGrid m g] at this
    rwa [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
  have tail : |1 + val x - Model.roundAt fmt (1 + val x) m| ≤
      Model.roundAt fmt (1 + val x) m / 2 ^ 52 := by
    rw [abs_sub_comm]
    refine eerr.trans ?_
    rw [zpow_sub₀ (by norm_num), show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 from zpow_natCast _ 52]
    exact div_le_div_of_nonneg_right X2 (by positivity)
  unfold splitX splitT splitX
  rw [show (0x4340000000000000#64).toNat = 1076 * 2 ^ 52 from rfl,
    show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl, ax_toNat]
  by_cases c53 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1076 * 2 ^ 52
  swap
  · simp only [ite_eq_right c53]
    have x53 : (2 : ℝ) ^ 53 ≤ val x := by
      have := le_abs_of_ax hx (T := 1076) (by norm_num) (by norm_num) (by omega)
      rw [show (((1076 : ℕ) : ℤ) - 1023) = 53 by norm_num,
        show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 from zpow_natCast _ 53] at this
      rcases le_abs'.1 this with k | k
      · have : (1 : ℝ) < 2 ^ 53 := by norm_num
        linarith only [k, h1, this]
      · exact k
    have q : (2 : ℝ) ^ 52 ≤ 2 ^ 53 := by norm_num
    have one : (1 : ℝ) ≤ 2 ^ 53 := by norm_num
    refine ⟨hx, f1, by rw [v1, add_comm], ?_, ?_⟩
    · have : (1 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
      linarith only [this, one, x53]
    · rw [v1, abs_one, le_div_iff₀ (by positivity), one_mul]
      exact q.trans x53
  simp only [ite_eq_left c53]
  have x53 : |val x| < 2 ^ 53 := by
    have := abs_lt_of_ax hx (T := 1076) (by norm_num) c53
    rwa [show (((1076 : ℕ) : ℤ) - 1023) = 53 by norm_num,
      show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 from zpow_natCast _ 53] at this
  have xb := abs_lt.1 x53
  have zb : |1 + val x| ≤ 2 ^ (54 : ℤ) := by
    rw [n54, abs_of_pos (by linarith only [h1]), show (2 : ℝ) ^ 54 = 2 ^ 53 + 2 ^ 53 by norm_num]
    have : (1 : ℝ) ≤ 2 ^ 53 := by norm_num
    linarith only [xb.2, this]
  by_cases c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52
  · simp only [ite_eq_left c1]
    have x1 : |val x| < 1 := by
      have := abs_lt_of_ax hx (T := 1023) (by norm_num) c1
      rwa [show (((1023 : ℕ) : ℤ) - 1023) = 0 by norm_num, zpow_zero] at this
    have i := addM_spec m f1 hx (by rw [v1]; exact big (zb.trans p54))
    set X := ExecFloat.Binary.add (d64 wOne64) x m with hXd
    have vX : val X = Model.roundAt fmt (1 + val x) m := by rw [i.2, v1]
    have x8 : (2 : ℝ) ^ (-8 : ℤ) ≤ |val x| := by
      rwa [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 2 ^ 8 by norm_num]
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-8) x8
    rw [show (-8 : ℤ) - 52 = -60 by norm_num] at hn
    have g12 : OnGrid (val X - 1) ∧ OnGrid (1 + val x - val X) := by
      rcases le_or_gt (val x) (-(1 / 2)) with s | s
      · have h : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
          rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_neg (by linarith only [s])]
          linarith only [s]
        obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) (-1) h
        rw [show (-1 : ℤ) - 52 = -53 by norm_num] at hk
        have g : OnGrid (1 + val x) := by
          have q : (2 : ℝ) ^ (-53 + 53 : ℤ) = 1 := by norm_num
          refine onGrid_le (n := 2 ^ 53 + k) (e := -53) ?_ ?_ (by norm_num)
          · push_cast; rw [add_mul, ← hk]; norm_num
          · rw [q, abs_of_pos (by linarith only [h1])]; linarith only [s]
        have e : val X = 1 + val x := by rw [vX]; exact roundAtM_of_onGrid m g
        rw [e, sub_self, add_sub_cancel_left]
        exact ⟨onGrid_val hx, by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)⟩
      · have z0 : (2 : ℝ) ^ (-1 : ℤ) ≤ 1 + val x := by
          rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [s]
        have X1 : (2 : ℝ) ^ (-1 : ℤ) ≤ val X := by
          have g : OnGrid ((2 : ℝ) ^ (-1 : ℤ)) := by
            simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
          have := Model.roundAt_mono fmt z0 m
          rwa [roundAtM_of_onGrid m g, ← vX] at this
        have X2' : val X ≤ 2 := by
          have g : OnGrid (2 : ℝ) := by simpa using onGrid_of_int 2 0 (by norm_num) (by norm_num)
          have z2 : 1 + val x ≤ 2 := by have := (abs_lt.1 x1).2; linarith only [this]
          have := Model.roundAt_mono fmt z2 m
          rwa [roundAtM_of_onGrid m g, ← vX] at this
        have X0 : 0 < val X := lt_of_lt_of_le (two_zpow_pos _) X1
        obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val i.1) (-1) (by rwa [abs_of_pos X0])
        rw [show (-1 : ℤ) - 52 = -53 by norm_num] at hk
        refine ⟨?_, ?_⟩
        · have q : (2 : ℝ) ^ (-53 + 53 : ℤ) = 1 := by norm_num
          refine onGrid_le (n := k - 2 ^ 53) (e := -53) ?_ ?_ (by norm_num)
          · push_cast; rw [sub_mul, ← hk]; norm_num
          · rw [q, abs_le]
            have h : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
            rw [h] at X1
            constructor
            · linarith only [X1]
            · linarith only [X2']
        · refine onGrid_le (n := 2 ^ 60 + n - 2 ^ 7 * k) (e := -60) ?_ ?_ (by norm_num)
          · have a : (2 : ℝ) ^ (-53 : ℤ) = 2 ^ 7 * 2 ^ (-60 : ℤ) := by norm_num
            have b : (2 : ℝ) ^ 60 * 2 ^ (-60 : ℤ) = 1 := by norm_num
            rw [hk, hn, a]; push_cast
            linear_combination -b
          · have z2 : (1 : ℝ) + val x < 2 ^ (1 : ℤ) := by
              rw [zpow_one]; have := (abs_lt.1 x1).2; linarith only [this]
            have : e ≤ 0 := by
              have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (e1.trans_lt z2)
              omega
            rw [vX, abs_sub_comm]
            refine eerr.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have X0 : 0 < val X := by rw [vX]; exact lt_of_lt_of_le (by positivity) X53
    have d1 : |val X - 1| ≤ 2 ^ (900 : ℤ) := by
      have X2' : val X ≤ 2 := by
        have g : OnGrid (2 : ℝ) := by simpa using onGrid_of_int 2 0 (by norm_num) (by norm_num)
        have z2 : 1 + val x ≤ 2 := by have := (abs_lt.1 x1).2; linarith only [this]
        have := Model.roundAt_mono fmt z2 m
        rwa [roundAtM_of_onGrid m g, ← vX] at this
      refine le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num))
      rw [abs_le]; constructor <;> linarith only [X0, X2']
    have d2 : |1 + val x - val X| ≤ 2 ^ (900 : ℤ) := by
      rw [vX]
      refine tail.trans ?_
      rw [← vX]
      have X2' : val X ≤ 2 := by
        have := (abs_le.1 (d1.trans le_rfl))
        have g : OnGrid (2 : ℝ) := by simpa using onGrid_of_int 2 0 (by norm_num) (by norm_num)
        have z2 : 1 + val x ≤ 2 := by have := (abs_lt.1 x1).2; linarith only [this]
        have := Model.roundAt_mono fmt z2 m
        rwa [roundAtM_of_onGrid m g, ← vX] at this
      refine le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num))
      rw [div_le_one (by positivity)]
      exact X2'.trans (by norm_num)
    have r := two_sum m f1 hx (X := X) ⟨i.1, by rw [v1]; exact vX⟩ (by rw [v1]; exact g12.1)
      (by rw [v1]; exact g12.2) (by rw [v1]; exact big d1) (by rw [v1]; exact big d2)
    rw [v1] at r
    exact ⟨i.1, r.1, r.2, by rw [vX]; exact X53, by
      have t : val (ExecFloat.Binary.sub x (ExecFloat.Binary.sub X (d64 wOne64) m) m) =
          1 + val x - val X := by linarith only [r.2]
      rw [t, vX]; exact tail⟩
  · simp only [ite_eq_right c1]
    have x1 : 1 ≤ val x := by
      have := le_abs_of_ax hx (T := 1023) (by norm_num) (by norm_num) (by omega)
      rw [show (((1023 : ℕ) : ℤ) - 1023) = 0 by norm_num, zpow_zero] at this
      rcases le_abs'.1 this with k | k
      · linarith only [k, h1]
      · exact k
    obtain ⟨f, f2, f3⟩ := exists_mem_Ico_zpow (lt_of_lt_of_le one_pos x1) (one_lt_two (α := ℝ))
    have f0 : 0 ≤ f := by
      have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1
        (show (2 : ℝ) ^ (0 : ℤ) < 2 ^ (f + 1) by rw [zpow_zero]; exact lt_of_le_of_lt x1 f3)
      omega
    have f52 : f ≤ 52 := by
      have q : val x < 2 ^ (53 : ℤ) := by
        rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 from zpow_natCast _ 53]; exact xb.2
      have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (f2.trans_lt q)
      omega
    have i := addM_spec m hx f1 (by rw [v1, add_comm]; exact big (zb.trans p54))
    set X := ExecFloat.Binary.add x (d64 wOne64) m with hXd
    have vX : val X = Model.roundAt fmt (1 + val x) m := by rw [i.2, v1, add_comm]
    have x0 : 0 < val x := lt_of_lt_of_le one_pos x1
    have XL : val x ≤ val X := by
      have := Model.roundAt_mono fmt (show val x ≤ 1 + val x by linarith only []) m
      rwa [roundAtM_of_onGrid m (onGrid_val hx), ← vX] at this
    have XU : val X ≤ 2 * val x := by
      have g : OnGrid (2 * val x) := by
        obtain ⟨n, k, h, hn, hk⟩ := onGrid_val hx
        exact ⟨n, k + 1, by rw [h, zpow_add_one₀ (by norm_num)]; ring, hn, by omega⟩
      have := Model.roundAt_mono fmt (show 1 + val x ≤ 2 * val x by linarith only [x1]) m
      rwa [roundAtM_of_onGrid m g, ← vX] at this
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) f (by rwa [abs_of_pos x0])
    obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val i.1) f (by
      rw [abs_of_pos (lt_of_lt_of_le x0 XL)]; exact f2.trans XL)
    have q : f - 52 + 53 = f + 1 := by ring
    have gD : OnGrid (val X - val x) := by
      refine onGrid_le (n := k - n) (e := f - 52) (by push_cast; rw [sub_mul, ← hk, ← hn]) ?_
        (by omega)
      rw [q, abs_of_nonneg (by linarith only [XL])]
      linarith only [XU, f3]
    have ee : e ≤ f + 1 := by
      have z2 : 1 + val x < 2 ^ (f + 2) := by
        rw [show f + 2 = f + 1 + 1 by ring, zpow_add_one₀ (by norm_num)]
        linarith only [f3, x1]
      have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (e1.trans_lt z2)
      omega
    have errf : |1 + val x - val X| ≤ 2 ^ (f + 1 - 52) := by
      rw [vX, abs_sub_comm]
      exact eerr.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have gT : OnGrid (1 + val x - val X) := by
      have one : (1 : ℝ) = ((2 ^ (52 - f).toNat : ℤ) : ℝ) * 2 ^ (f - 52) := by
        push_cast
        rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega),
          show 52 - f + (f - 52) = 0 by ring, zpow_zero]
      refine onGrid_le (n := 2 ^ (52 - f).toNat + n - k) (e := f - 52) ?_ ?_ (by omega)
      · rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, ← one, ← hn, ← hk]
      · rw [q]
        exact errf.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have d1 : |val X - val x| ≤ 2 ^ (900 : ℤ) := by
      rw [abs_of_nonneg (by linarith only [XL])]
      have : val x ≤ 2 ^ (54 : ℤ) := by
        rw [n54]; refine xb.2.le.trans (by norm_num)
      linarith only [this, XU, p54]
    have d2 : |1 + val x - val X| ≤ 2 ^ (900 : ℤ) :=
      errf.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have s : val x + val (d64 wOne64) = 1 + val x := by rw [v1, add_comm]
    have r := two_sum m hx f1 (X := X) ⟨i.1, by rw [s]; exact vX⟩ gD (by rw [s]; exact gT)
      (big d1) (by rw [s]; exact big d2)
    rw [s] at r
    exact ⟨i.1, r.1, r.2, by rw [vX]; exact X53, by
      have t : val (ExecFloat.Binary.sub (d64 wOne64) (ExecFloat.Binary.sub X x m) m) =
          1 + val x - val X := by linarith only [r.2]
      rw [t, vX]; exact tail⟩

/-! ## The program -/

/-- The accurate path of `log2p1_in`, on the word of `x`. -/
def slow : SlowIR := fun _ =>
  .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x3f70000000000000#64))
    (truncEndsIR (.call (ps := [.u64]) (params := ["ux"]) "log2p1_accurate_small_in" .cold
      (accSZIR D.C [.u64]) (.tcons (v# 0) .tnil)))
    (.note (.rem "1 + x = X + T exactly (X rounded, T the error).") <|
      .let_ "x" (.ofBits64 (v# 0))
      -- [x, ux]
      (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
      -- [ax, x, ux]
      (.let_ "bg" (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.f64 wOne64) (v# 1))
      (.let_ "sm" (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (v# 2) (.f64 wOne64))
      -- [sm, bg, ax, x, ux]
      (.let_ "X" (.ite (.ult (v# 2) (.word 0x4340000000000000#64)) (.add64 (v# 1) (v# 0)) (v# 3))
      -- [X, sm, bg, ax, x, ux]
      (.let_ "T" (.ite (.ult (v# 3) (.word 0x4340000000000000#64))
          (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (.f64 wOne64))
      -- [T, X, …]
      (truncEndsIR (.call (ps := [.u64, .u64]) (params := ["wT", "wX"]) "log2p1_accurate_in" .cold
        (accMZIR D [.u64, .u64]) (.tcons (.bits64 (v# 0)) (.tcons (.bits64 (v# 1)) .tnil))))))))))

/-- What `slow` computes in the mode `m`. -/
noncomputable def slowF (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  truncEnds
    (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3f70000000000000#64).toNat then accSZF D.C (bits64 x)
    else accMZF D (bits64 (splitT m x)) (bits64 (splitX m x)))

private theorem lin_noRnd (g : ℕ → Lin.Gen ℕ) (Γ : List Ty) : (Mathri.Asinh.zIR g Γ).noRnd = true :=
  Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

private theorem small_noRnd (C : List ℕ) (Γ : List Ty) : (accSZIR C Γ).noRnd = true := by
  unfold accSZIR
  exact Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

private theorem main_noRnd (Γ : List Ty) : (accMZIR D Γ).noRnd = true := by
  unfold accMZIR
  exact Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

theorem slow_eval (m : Mode) (Γ : List Ty) (x : Binary64) (ρ : Env Γ) :
    (slow Γ).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) ρ) =
      ((slowF m x).1, (slowF m x).2, ()) := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hpool
  have back : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat :
      Binary64) = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]
  have ends : ∀ {Γ' : List Ty} (z : Exp Γ' .f64) (ρ' : Env Γ') (y : Binary64),
      z.evalM m pool ρ' = y → (truncEndsIR z).evalM m pool ρ' =
        ((truncEnds y).1, (truncEnds y).2, ()) := by
    intro Γ' z ρ' y h
    have free : ∀ Δ : List Ty, (endsSIR (Γ := Δ)).noRnd = true := fun _ => rfl
    simp only [truncEndsIR, Exp.evalM, Env.get, h]
    rw [Exp.evalM_of_noRnd m _ _ (free _), endsSIR_eval]
    rfl
  unfold slow slowF
  rw [Exp.evalM]
  have cond : (Exp.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x3f70000000000000#64) :
      Exp (.u64 :: Γ) .bool).evalM m pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) ρ) =
      true ↔ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3f70000000000000#64).toNat := by
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  by_cases a : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3f70000000000000#64).toNat
  · rw [ite_eq_left (cond.2 a), ite_eq_left a]
    refine ends _ _ _ ?_
    rw [Exp.evalM_of_noRnd m _ _ (by simp only [Exp.noRnd, Bool.and_true]; exact small_noRnd _ _)]
    rfl
  rw [ite_eq_right (mt cond.1 a), ite_eq_right a]
  simp only [Exp.evalM, Env.get]
  refine ends _ _ _ ?_
  have call : ∀ wT wX : BitVec 64, (accMZIR D [.u64, .u64]).evalM m pool (.cons wX (.cons wT .nil)) =
      accMZF D wT wX := fun wT wX => by
    rw [Exp.evalM_of_noRnd m _ _ (main_noRnd _)]; rfl
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, back, decide_eq_true_eq, call]
  unfold splitT splitX
  rfl

/-- **The accurate path encloses** (axiom `Mathri.TMD.log2p1_in_tmd`). -/
theorem slow_ok {A : LPN} (hA : A.p2 = true) (m : Mode) :
    SlowOK A (Real.log 2) (fun _ => False) m slow (slowF m) where
  p2 := fun _ => rfl
  eval := fun Γ x ρ => slow_eval m Γ x ρ
  encl := fun x hx h1 h0 np _ => by
    have hne : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n - 1 := fun n h =>
      np hA ⟨n, by linarith only [h]⟩
    have hI := Mathri.Log2.F64.Inst.inst
    have hD := Mathri.Log2.F64.Inst.accOK
    have hL := Mathri.Log2.F64.Inst.linOK
    have hTab := Mathri.Log2p1.F64.CR.Inst.tabOK
    change EnclX (slowF m x).1 (slowF m x).2 (log2p1R (val x))
    refine enclX_trunc ?_
    rw [show (0x3f70000000000000#64).toNat = 1015 * 2 ^ 52 from rfl, ax_toNat]
    split_ifs with a
    · have h8 : |val x| < 1 / 2 ^ 8 := by
        have := abs_lt_of_ax hx (T := 1015) (by norm_num) a
        rwa [show (((1015 : ℕ) : ℤ) - 1023) = -8 by norm_num,
          show (2 : ℝ) ^ (-8 : ℤ) = 1 / 2 ^ 8 by norm_num] at this
      exact accSZF_spec hD hL hx h0 h8
    have h8 : 1 / 2 ^ 8 ≤ |val x| := by
      have := le_abs_of_ax hx (T := 1015) (by norm_num) (by norm_num) (by omega)
      rwa [show (((1015 : ℕ) : ℤ) - 1023) = -8 by norm_num,
        show (2 : ℝ) ^ (-8 : ℤ) = 1 / 2 ^ 8 by norm_num] at this
    have S := split_spec m hx h1 h8
    have h1' : -1 + 1 / 2 ^ 53 ≤ val x := by
      have := Mathri.Log1p.lp_ge_m1 hx h1
      linarith only [this]
    have k := lpAccM_split hI hD hTab S h1' h8
    obtain ⟨hlt, ht⟩ := lpAccMZ_out hx h1 hne k
    have pre : LpMPre D (ExecFloat.Binary.toNatBits (splitX m x))
        (ExecFloat.Binary.toNatBits (splitT m x)) := by
      have hg := lpMOK_gap k
      obtain ⟨ha, hE, -, -, -, -⟩ := k
      obtain ⟨-, hJ, -⟩ := l64AccRed_bounds (ExecFloat.Binary.toNatBits (splitX m x))
      exact ⟨ha, hE, ((lpTabOK_spec hTab).2 _ hJ).2.1, Or.inr hg⟩
    have hH := (L64AccOK_spec hD).2.2.2.2.2.2
    unfold accMZF
    rw [accMZIR_eval _ hL hH _ (Lin.word_cons_zero _ _)
      (by rw [Lin.word_cons_succ, Lin.word_cons_zero]) (by rw [sp64_bits, sp64_bits]; exact pre)
      (by rw [sp64_bits, sp64_bits]; exact hlt), sp64_bits, sp64_bits]
    exact ht

end Mathri.Log2p1.AnyMode.NoFma
