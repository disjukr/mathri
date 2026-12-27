/-
**An ending of a double-double with a result next to the value on both sides** (`guardDD`): `fixDD` is within
an ulp of the value, but right above a power of two it may step twice below. Taking the larger in magnitude
of it and of the pair moved toward zero by more than its error keeps the result a neighbour.
-/
module

public import Mathri.F64.ModeDD
public import Mathri.F64.ModeEnds
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Class

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `fixDD`, or `h + (l - 2^-62 h)` where that is larger in magnitude. -/
noncomputable def guardDD (m : Mode) (h l : Binary64) : Binary64 :=
  let r := fixDD m h l
  let w := ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits 0x3c10000000000000) m
  let r2 := ExecFloat.Binary.add h (ExecFloat.Binary.sub l w m) m
  if (bits64 r).toNat < (bits64 r2).toNat then r2 else r

/-- The program, on `[l, h, …]`. -/
def guardDDIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "r" fixDDIR
  -- [r, l, h]
  (.note (.rem "Right above a power of two fixDD may step twice below: h + (l - 2^-62 h) is below the \
      value, so the larger in magnitude of the two is a neighbour of it.") <|
    .let_ "r2" (.add64 (v# 2) (.sub64 (v# 1) (.mul64 (v# 2) (.f64 0x3c10000000000000))))
  (.ite (.ult (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 0) (v# 1)))

theorem guardDDIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (h l : Binary64) (ρ : Env Γ) :
    (guardDDIR (Γ := Γ)).evalM m pool (.cons l (.cons h ρ)) = guardDD m h l := by
  unfold guardDDIR guardDD
  simp only [Exp.evalM, Env.get, fixDDIR_evalM, decide_eq_true_eq]

/-- On one side of zero, a smaller word is a smaller magnitude. -/
private theorem abs_le_of_word_lt {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (s : 0 < val a ∧ 0 < val b ∨ val a < 0 ∧ val b < 0)
    (na : 2 ^ (-1022 : ℤ) ≤ |val a|) (_nb : 2 ^ (-1022 : ℤ) ≤ |val b|)
    (h : (bits64 a).toNat < (bits64 b).toNat) : |val a| ≤ |val b| := by
  have ea : (bits64 a).toNat = ExecFloat.Binary.toNatBits a := by
    rw [show bits64 a = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) from rfl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (toNatBits_lt64 a)
  have eb : (bits64 b).toNat = ExecFloat.Binary.toNatBits b := by
    rw [show bits64 b = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) from rfl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (toNatBits_lt64 b)
  rw [ea, eb] at h
  have la := toNatBits_lt64 a
  have lb := toNatBits_lt64 b
  have sa := val_word_sign a fa
  have sb := val_word_sign b fb
  have m : ExecFloat.Binary.toNatBits a % 2 ^ 63 ≤ ExecFloat.Binary.toNatBits b % 2 ^ 63 := by
    have neg : ∀ x : Binary64, Fin64 x → val x < 0 → 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      intro x fx hx
      by_contra hc
      exact absurd ((val_word_sign x fx).1 (by omega)) (not_le.2 hx)
    have pos : ∀ x : Binary64, Fin64 x → 0 < val x → ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      intro x fx hx
      by_contra hc
      exact absurd ((val_word_sign x fx).2.1 (by omega)) (not_le.2 hx)
    rcases s with ⟨p, q⟩ | ⟨p, q⟩
    · have := pos a fa p; have := pos b fb q; omega
    · have := neg a fa p; have := neg b fb q; omega
  have normal : ∀ x : Binary64, 2 ^ (-1022 : ℤ) ≤ |val x| → 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x hx
    by_contra hc
    exact absurd (abs_val_lt_of_word (x := x) (by omega)) (not_lt.2 hx)
  have ha := normal a na
  rw [(word_cmp fa ha).2.1 rfl]
  rcases m.lt_or_eq with c | c
  · exact ((word_cmp fb ha).2.2 c).le
  · rw [(word_cmp fb ha).2.1 c.symm]

/-- A value `v ≠ 0` has a grid point of its sign within an ulp beyond it. -/
private theorem grid_beyond {v : ℝ} (v0 : 0 < v) (_v1 : v ≤ 2 ^ 500) (_vlo : 1 / 2 ^ 500 ≤ v) :
    ∃ g, OnGrid g ∧ v ≤ g ∧ g ≤ v + ulp v := by
  obtain ⟨c, c0, e, hv, -⟩ := ulp_spec v
  rw [abs_of_pos v0] at hv
  have p : (0 : ℝ) < 2 ^ c := two_zpow_pos c
  refine ⟨(⌈v / 2 ^ c⌉ : ℝ) * 2 ^ c, ?_, ?_, ?_⟩
  · refine onGrid_of_int_le _ _ ?_ c0
    have h1 : v / 2 ^ c ≤ 2 ^ 53 := by
      rw [div_le_iff₀ p]
      refine hv.le.trans (le_of_eq ?_)
      rw [zpow_add₀ two_ne_zero, mul_comm]; norm_num
    have h2 : 0 ≤ ⌈v / 2 ^ c⌉ := Int.ceil_nonneg (div_nonneg v0.le p.le)
    rw [abs_of_nonneg h2]
    exact Int.ceil_le.2 (by exact_mod_cast h1)
  · calc v = v / 2 ^ c * 2 ^ c := (div_mul_cancel₀ _ p.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Int.le_ceil _) p.le
  · have h := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one (v / 2 ^ c)).le p.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ p.ne'] at h
    rwa [e]

/-- **`guardDD` is faithful** where `fixDD` is, for a pair within `2^-62` of `v` and less. -/
theorem guardDD_faithful {m : Mode} {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l) {v : ℝ}
    (e : |val h + val l - v| ≤ 11 / 2 ^ 66 * |v|) (el : |val l| ≤ |v| / 2 ^ 14)
    (v0 : 1 / 2 ^ 100 ≤ |v|) (v1 : |v| ≤ 4)
    (fix : Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - v| ≤ ulp v) :
    Fin64 (guardDD m h l) ∧ |val (guardDD m h l) - v| ≤ ulp v := by
  obtain ⟨fr, er⟩ := fix
  have big : (64 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have av : 0 < |v| := lt_of_lt_of_le (by positivity) v0
  have hh : |val h - v| ≤ |v| / 2 ^ 13 := by
    have := abs_sub_abs_le_abs_sub (val h - v) (-val l)
    rw [abs_neg, show val h - v - -val l = val h + val l - v by ring] at this
    linarith only [this, e, el, av]
  have hb : |val h| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val h) v
    linarith only [this, hh, v1]
  have lb : |val l| ≤ 1 := el.trans (by linarith only [v1])
  -- the factor `2^-62`
  obtain ⟨fk, vk⟩ : Fin64 (ExecFloat.Binary.ofNatBits 0x3c10000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3c10000000000000 : Binary64) = 1 / 2 ^ 62 := by
    have := of_decodes (w := 0x3c10000000000000) (q := 1 / 2 ^ 62) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  unfold guardDD
  dsimp only
  generalize (ExecFloat.Binary.ofNatBits 0x3c10000000000000 : Binary64) = k at *
  have hk : |val h * val k| ≤ 2 ^ (1023 : ℤ) := by
    rw [vk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 62)]
    exact le_trans (by linarith only [hb]) big
  obtain ⟨fw, vw⟩ := mulM_spec m fh fk hk
  have ew := roundAtM_err m (val h * val k)
  rw [← vw, vk] at ew
  generalize ExecFloat.Binary.mul h k m = w at *
  have hηv : 2 * η ≤ |v| / 2 ^ 200 := by
    refine le_trans (b := 1 / 2 ^ 100 / 2 ^ 200) (by unfold η; norm_num) ?_
    exact div_le_div_of_nonneg_right v0 (by positivity)
  have hu : ∀ z : ℝ, 2 * u * |z| = |z| / 2 ^ 52 := fun z => by rw [u_eq]; ring
  rw [hu] at ew
  have wb : |val w - val h / 2 ^ 62| ≤ |v| / 2 ^ 100 := by
    rw [show val h * (1 / 2 ^ 62) = val h / 2 ^ 62 by ring] at ew
    have : |val h / 2 ^ 62| ≤ |v| / 2 ^ 61 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
      have := abs_sub_abs_le_abs_sub (val h) v
      linarith only [this, hh, av]
    linarith only [ew, this, hηv, av]
  have wsize : |val w| ≤ |v| / 2 ^ 61 := by
    have := abs_sub_abs_le_abs_sub (val w) (val h / 2 ^ 62)
    have h' : |val h / 2 ^ 62| ≤ |v| / 2 ^ 62 * (1 + 1 / 2 ^ 12) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
      have := abs_sub_abs_le_abs_sub (val h) v
      linarith only [this, hh, av]
    linarith only [this, wb, h', av]
  have hs : |val l - val w| ≤ 2 ^ (1023 : ℤ) :=
    (abs_sub _ _).trans (le_trans (by linarith only [lb, wsize, v1]) big)
  obtain ⟨fs, vs⟩ := subM_spec m fl fw hs
  have es := roundAtM_err m (val l - val w)
  rw [← vs, hu] at es
  generalize ExecFloat.Binary.sub l w m = l2 at *
  have l2b : |val l2 - (val l - val w)| ≤ |v| / 2 ^ 65 := by
    have : |val l - val w| ≤ |v| / 2 ^ 13 * (3 / 4) := (abs_sub _ _).trans (by linarith only [el, wsize, av])
    linarith only [es, this, hηv, av]
  have ha : |val h + val l2| ≤ 2 ^ (1023 : ℤ) := by
    have : |val l2| ≤ 2 := by
      have t := abs_sub_abs_le_abs_sub (val l2) (val l - val w)
      have t2 : |val l - val w| ≤ 3 / 2 := (abs_sub _ _).trans (by linarith only [lb, wsize, v1])
      linarith only [t, t2, l2b, v1]
    exact (abs_add_le _ _).trans (le_trans (by linarith only [hb, this]) big)
  obtain ⟨f2, v2⟩ := addM_spec m fh fs ha
  generalize ExecFloat.Binary.add h l2 m = r2 at *
  split_ifs with c
  swap
  · exact ⟨fr, er⟩
  refine ⟨f2, ?_⟩
  -- `z = h + l2` is below `v` in magnitude
  have zb : |val h + val l2 - (v - val h / 2 ^ 62)| ≤ |v| / 2 ^ 62 * (14 / 16) := by
    have t := abs_add_le (val h + val l - v) (val l2 - (val l - val w))
    have t' := abs_sub_le (val h + val l2 - v) (-val w) (-(val h / 2 ^ 62))
    rw [show val h + val l2 - v - -val w = (val h + val l - v) + (val l2 - (val l - val w)) by ring,
      show -val w - -(val h / 2 ^ 62) = -(val w - val h / 2 ^ 62) by ring, abs_neg,
      show val h + val l2 - v - -(val h / 2 ^ 62) = val h + val l2 - (v - val h / 2 ^ 62) by ring] at t'
    linarith only [t, t', e, l2b, wb, av]
  have small : |v| ≤ 2 ^ 500 := v1.trans (by norm_num)
  have low : 1 / 2 ^ 500 ≤ |v| := le_trans (by norm_num) v0
  have ulpv : ulp v ≤ |v| / 2 := by
    have l1 := Int.zpow_log_le_self (b := 2) (R := ℝ) one_lt_two av
    have l2 := Int.lt_zpow_succ_log_self (b := 2) (R := ℝ) one_lt_two |v|
    push_cast at l1 l2
    generalize Int.log 2 |v| = E at l1 l2
    have hE : -1021 ≤ E + 1 := by
      by_contra hc
      have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      have s : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 500 := by norm_num
      exact absurd (l2.trans_le this |>.trans s) (not_lt.2 low)
    have := ulp_le_of_lt (abs_pos.1 av) hE l2
    rw [show E + 1 - 53 = E + -52 by ring, zpow_add₀ two_ne_zero] at this
    norm_num at this
    linarith only [this, l1, av]
  have hh2 := abs_le.1 hh
  have zz := abs_le.1 zb
  rcases lt_or_gt_of_ne (show v ≠ 0 from abs_pos.1 av) with vn | vp
  · rw [abs_of_neg vn] at hh2 zz av small low ulpv hηv
    obtain ⟨g, gg, g1, g2⟩ := grid_beyond av small low
    rw [ulp_neg] at g2
    have er' := abs_le.1 er
    have z1 : v ≤ val h + val l2 := by linarith only [zz.1, hh2.1, hh2.2, av]
    have z2 : val h + val l2 ≤ v / 2 := by linarith only [zz.2, hh2.1, hh2.2, av]
    have lo : -g ≤ val r2 := by
      rw [v2, ← roundAtM_of_onGrid m (onGrid_neg gg)]
      exact Model.roundAt_mono fmt (by linarith only [z1, g1]) m
    have neg2 : val r2 < 0 := by
      have : val r2 ≤ v / 4 := by
        have er2 := roundAtM_err m (val h + val l2)
        rw [← v2, hu, abs_of_neg (show val h + val l2 < 0 by linarith only [z2, av])] at er2
        have := (abs_le.1 er2).2
        linarith only [this, z1, z2, hηv, av]
      linarith only [this, av]
    have negr : val (fixDD m h l) < 0 := by linarith only [er'.2, ulpv, av]
    have normal : ∀ y : ℝ, y ≤ v / 4 → 2 ^ (-1022 : ℤ) ≤ |y| := fun y hy => by
      rw [abs_of_neg (by linarith only [hy, av])]
      refine le_trans (b := 1 / 2 ^ 100 / 4) (by norm_num) ?_
      linarith only [hy, v0, abs_of_neg vn]
    have mono := abs_le_of_word_lt fr f2 (.inr ⟨negr, neg2⟩)
      (normal _ (by linarith only [er'.2, ulpv, av]))
      (normal _ (by
        have er2 := roundAtM_err m (val h + val l2)
        rw [← v2, hu, abs_of_neg (show val h + val l2 < 0 by linarith only [z2, av])] at er2
        have := (abs_le.1 er2).2
        linarith only [this, z1, z2, hηv, av, abs_of_neg vn])) c
    rw [abs_of_neg negr, abs_of_neg neg2] at mono
    rw [abs_le]
    exact ⟨by linarith only [lo, g2], by linarith only [mono, er'.2]⟩
  · rw [abs_of_pos vp] at hh2 zz av small low ulpv hηv
    obtain ⟨g, gg, g1, g2⟩ := grid_beyond vp small low
    have er' := abs_le.1 er
    have z1 : val h + val l2 ≤ v := by linarith only [zz.2, hh2.1, hh2.2, vp]
    have z2 : v / 2 ≤ val h + val l2 := by linarith only [zz.1, hh2.1, hh2.2, vp]
    have hi : val r2 ≤ g := by
      rw [v2, ← roundAtM_of_onGrid m gg]
      exact Model.roundAt_mono fmt (z1.trans g1) m
    have p2 : v / 4 ≤ val r2 := by
      have er2 := roundAtM_err m (val h + val l2)
      rw [← v2, hu, abs_of_pos (show 0 < val h + val l2 by linarith only [z2, vp])] at er2
      have := (abs_le.1 er2).1
      linarith only [this, z1, z2, hηv, vp, abs_of_pos vp]
    have posr : v / 4 ≤ val (fixDD m h l) := by linarith only [er'.1, ulpv, vp]
    have normal : ∀ y : ℝ, v / 4 ≤ y → 2 ^ (-1022 : ℤ) ≤ |y| := fun y hy => by
      rw [abs_of_pos (by linarith only [hy, vp])]
      refine le_trans (b := 1 / 2 ^ 100 / 4) (by norm_num) ?_
      linarith only [hy, v0, abs_of_pos vp]
    have mono := abs_le_of_word_lt fr f2
      (.inl ⟨by linarith only [posr, vp], by linarith only [p2, vp]⟩)
      (normal _ posr) (normal _ p2) c
    rw [abs_of_pos (show 0 < val (fixDD m h l) by linarith only [posr, vp]),
      abs_of_pos (show 0 < val r2 by linarith only [p2, vp])] at mono
    rw [abs_le]
    exact ⟨by linarith only [mono, er'.1], by linarith only [hi, g2]⟩

end Mathri.F64
