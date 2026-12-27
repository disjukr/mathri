/-
The interval version `inBodyIR` of `Mathri.Log1p.F64.AnyMode.NoFma.Fn` on every input, in every mode
(`inBody_spec`), from what its accurate path encloses (`SlowOK`).
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Main
public import Mathri.Log.F64.AnyMode.NoFma.In
public import Mathri.Log1p.F64.IN.Spec
public import Mathri.F64.Interval
import Mathri.F64.EndsW
import Mathri.F64.Directed
import Mathri.F64.EndsX
import Mathri.F64.EndsSIR
import Mathri.F64.EndsZ
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Special
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN Mathri.NoFma
  Mathri.Log1p.AnyMode FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## Back by `2^-200` -/

private theorem le_max {r : ℝ} (h : r ≤ 2 ^ (900 : ℤ)) : r ≤ maxR := by
  refine h.trans ?_
  rw [maxR, posMax_eq]
  calc (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ ≤ _ := by norm_num

/-- **A strict enclosure of `v·2^200`, times `2^-200`**, is one of `v`. -/
theorem down_enclX (m : Mode) {lo hi : Binary64} {v : ℝ} (h : EnclX lo hi (v * 2 ^ 200))
    (h1 : 5 / 4 * 2 ^ (-1022 : ℤ) ≤ |v|) (h2 : |v| ≤ 1) :
    EnclX (ExecFloat.Binary.mul lo (d64 wLpDown) m) (ExecFloat.Binary.mul hi (d64 wLpDown) m) v := by
  obtain ⟨⟨e1, e2, e3⟩, hn, -, -⟩ := h
  obtain ⟨fdn, vdn⟩ := wLpDown_spec
  obtain ⟨fup, vup⟩ := wLpUp_spec
  have e200 : (2 : ℝ) ^ (200 : ℤ) = 2 ^ 200 := zpow_natCast _ _
  have p := two_zpow_pos (-1022)
  set V := v * 2 ^ 200 with hV
  set g := (2 : ℝ) ^ (-822 : ℤ) with hg
  have g0 : 0 < g := two_zpow_pos _
  have gg : g = 2 ^ (-1022 : ℤ) * 2 ^ 200 := by
    rw [hg, ← e200, ← zpow_add₀ (by norm_num)]; norm_num
  have aV : |V| = |v| * 2 ^ 200 := by
    rw [hV, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
  have Vlo : g < |V| := by
    have k := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
    rw [mul_assoc, ← gg] at k
    rw [aV]; exact lt_of_lt_of_le (by linarith only [g0]) k
  have Vhi : |V| ≤ 2 ^ 200 := by
    rw [aV]; exact mul_le_of_le_one_left (by positivity) h2
  -- grid points
  have pt : ∀ (n k : ℤ), |n| < 2 ^ 53 → -1074 ≤ k → k ≤ 800 →
      ∃ z : Binary64, Fin64 z ∧ val z = (n : ℝ) * 2 ^ k := fun n k hn hk hk' => by
    have big : |(n : ℝ) * 2 ^ k| ≤ 2 ^ (900 : ℤ) → ∃ z : Binary64, Fin64 z ∧ val z = (n : ℝ) * 2 ^ k :=
      fun h => exists_of_grid (onGrid_of_int n k hn hk) (le_max h)
    refine big ?_
    have a : |(n : ℝ)| ≤ 2 ^ (53 : ℤ) := by
      rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℤ) : ℝ) by norm_num, ← Int.cast_abs]
      exact_mod_cast hn.le
    rw [abs_mul, abs_of_pos (two_zpow_pos k)]
    refine (mul_le_mul a (zpow_le_zpow_right₀ (by norm_num) hk') (two_zpow_pos k).le
      (two_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨gp, fgp, vgp⟩ : ∃ z : Binary64, Fin64 z ∧ val z = g := by
    obtain ⟨z, f, v⟩ := pt 1 (-822) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨z, f, by rw [v, Int.cast_one, one_mul]⟩
  obtain ⟨gm, fgm, vgm⟩ : ∃ z : Binary64, Fin64 z ∧ val z = -g := by
    obtain ⟨z, f, v⟩ := pt (-1) (-822) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨z, f, by rw [v, Int.cast_neg, Int.cast_one, neg_one_mul]⟩
  obtain ⟨tp, ftp, vtp⟩ : ∃ z : Binary64, Fin64 z ∧ val z = 2 ^ 201 := by
    obtain ⟨z, f, v⟩ := pt 1 201 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨z, f, by rw [v, Int.cast_one, one_mul]; exact zpow_natCast _ _⟩
  obtain ⟨tm, ftm, vtm⟩ : ∃ z : Binary64, Fin64 z ∧ val z = -2 ^ 201 := by
    obtain ⟨z, f, v⟩ := pt (-1) 201 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨z, f, by rw [v, Int.cast_neg, Int.cast_one, neg_one_mul]; congr 1⟩
  have c201 : (2 : ℝ) ^ 201 = 2 ^ 200 * 2 := pow_succ 2 200
  have P200 : (0 : ℝ) < 2 ^ 200 := by positivity
  have hVa := abs_le.1 Vhi
  -- both ends are finite
  have fl : Fin64 lo ∧ val lo ≤ V := by
    rcases e1 with e | e
    swap
    · exact e
    exfalso
    refine e3 tm ftm (.inl e) ?_
    rcases e2 with k | k
    · exact .inl k
    · exact .inr ⟨k.1, by rw [vtm]; linarith only [k.2, hVa.1, c201, P200]⟩
  have fh : Fin64 hi ∧ V ≤ val hi := by
    rcases e2 with e | e
    swap
    · exact e
    exfalso
    exact e3 tp ftp (.inr ⟨fl.1, by rw [vtp]; linarith only [fl.2, hVa.2, c201, P200]⟩) (.inl e)
  have no : ∀ z : Binary64, Fin64 z → val lo < val z → val z < val hi → False := fun z fz a b =>
    e3 z fz (.inr ⟨fl.1, a⟩) (.inr ⟨fh.1, b⟩)
  -- their magnitudes
  have range : (g ≤ val lo ∧ val hi ≤ 2 ^ 201) ∨ (val hi ≤ -g ∧ -2 ^ 201 ≤ val lo) := by
    rcases lt_abs.1 Vlo with k | k
    · left
      constructor
      · by_contra c
        exact no gp fgp (by rw [vgp]; exact not_le.1 c) (by rw [vgp]; exact k.trans_le fh.2)
      · by_contra c
        exact no tp ftp (by rw [vtp]; linarith only [fl.2, hVa.2, c201, P200])
          (by rw [vtp]; exact not_le.1 c)
    · right
      constructor
      · by_contra c
        exact no gm fgm (by rw [vgm]; linarith only [fl.2, k]) (by rw [vgm]; exact not_le.1 c)
      · by_contra c
        exact no tm ftm (by rw [vtm]; exact not_le.1 c)
          (by rw [vtm]; linarith only [fh.2, hVa.1, c201, P200])
  have mags : g ≤ |val lo| ∧ |val lo| ≤ 2 ^ 201 ∧ g ≤ |val hi| ∧ |val hi| ≤ 2 ^ 201 := by
    have lh : val lo ≤ val hi := fl.2.trans fh.2
    rcases range with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_of_pos (g0.trans_le a), abs_of_pos (g0.trans_le (a.trans lh))]
      exact ⟨a, lh.trans b, a.trans lh, b⟩
    · have n : val hi < 0 := by linarith only [a, g0]
      rw [abs_of_neg (lh.trans_lt n), abs_of_neg n]
      exact ⟨by linarith only [lh, a], by linarith only [b], by linarith only [a],
        by linarith only [b, lh]⟩
  -- the scaled ends
  have scale : ∀ c : Binary64, Fin64 c → g ≤ |val c| → |val c| ≤ 2 ^ 201 →
      Fin64 (ExecFloat.Binary.mul c (d64 wLpDown) m) ∧
        val (ExecFloat.Binary.mul c (d64 wLpDown) m) = val c / 2 ^ 200 ∧
        (2 : ℝ) ^ (-1022 : ℤ) ≤ |val c / 2 ^ 200| ∧ |val c / 2 ^ 200| ≤ 2 := by
    intro c fc a b
    have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val c / 2 ^ 200| := by
      rw [abs_div, abs_of_pos P200, le_div_iff₀ P200]; rwa [← gg]
    have high : |val c / 2 ^ 200| ≤ 2 := by
      rw [abs_div, abs_of_pos P200, div_le_iff₀ P200]; linarith only [b, c201]
    have zv : val c * val (d64 wLpDown) = val c / 2 ^ 200 := by rw [vdn]; ring
    have two : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rwa [zpow_one] at this
    obtain ⟨f, vr⟩ := mulM_spec m fc fdn (by rw [zv]; exact high.trans two)
    have low' : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val c * 2 ^ (-200 : ℤ)| := by
      have : val c * 2 ^ (-200 : ℤ) = val c / 2 ^ 200 := by rw [zpow_neg, e200, div_eq_mul_inv]
      rwa [this]
    have zl : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val c| := by
      refine low.trans ?_
      rw [abs_div, abs_of_pos P200]
      exact div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
    have k := roundAtM_mul_two_zpow m (-200) zl low'
    rw [roundAtM_of_onGrid m (onGrid_val fc), zpow_neg, e200, ← div_eq_mul_inv] at k
    exact ⟨f, by rw [vr, zv, k], low, high⟩
  obtain ⟨gl, vl, ll, lu⟩ := scale lo fl.1 mags.1 mags.2.1
  obtain ⟨gh, vh, hl, hu⟩ := scale hi fh.1 mags.2.2.1 mags.2.2.2
  have dv : V / 2 ^ 200 = v := by rw [hV]; field_simp
  have a1 : val lo / 2 ^ 200 ≤ v := by
    rw [← dv]; exact div_le_div_of_nonneg_right fl.2 P200.le
  have a2 : v ≤ val hi / 2 ^ 200 := by
    rw [← dv]; exact div_le_div_of_nonneg_right fh.2 P200.le
  -- a binary64 between the scaled ends comes from one between the ends
  have up : ∀ z : Binary64, Fin64 z → |val z| ≤ 2 → ∃ Z : Binary64, Fin64 Z ∧ val Z = val z * 2 ^ 200 := by
    intro z fz hz
    have gZ : OnGrid (val z * 2 ^ 200) := by
      obtain ⟨n, e, h, hn, he⟩ := onGrid_val fz
      exact ⟨n, e + 200, by rw [h, zpow_add₀ (by norm_num), e200]; ring, hn, by omega⟩
    refine exists_of_grid gZ (le_max ?_)
    rw [abs_mul, abs_of_pos P200]
    refine (mul_le_mul_of_nonneg_right hz P200.le).trans ?_
    rw [show (2 : ℝ) * 2 ^ 200 = 2 ^ (201 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ne0 : ∀ {c : Binary64}, (2 : ℝ) ^ (-1022 : ℤ) ≤ |val c / 2 ^ 200| → val c / 2 ^ 200 ≠ 0 :=
    fun h k => by rw [k, abs_zero] at h; linarith only [h, p]
  refine ⟨⟨.inr ⟨gl, by rw [vl]; exact a1⟩, .inr ⟨gh, by rw [vh]; exact a2⟩, fun z fz k1 k2 => ?_⟩,
    fun hne z fz hz => ?_, fun _ _ h0 => absurd (vl ▸ h0) (ne0 ll),
    fun _ _ h0 => absurd (vh ▸ h0) (ne0 hl)⟩
  · replace k1 : val lo / 2 ^ 200 < val z := by
      rcases k1 with e | e
      · exact absurd (e ▸ gl) ninf_not_fin
      · rw [← vl]; exact e.2
    replace k2 : val z < val hi / 2 ^ 200 := by
      rcases k2 with e | e
      · exact absurd (e ▸ gh) pinf_not_fin
      · rw [← vh]; exact e.2
    have hz : |val z| ≤ 2 := by
      have x1 := abs_le.1 lu
      have x2 := abs_le.1 hu
      exact abs_le.2 ⟨by linarith only [x1.1, k1], by linarith only [x2.2, k2]⟩
    obtain ⟨Z, fZ, vZ⟩ := up z fz hz
    rw [div_lt_iff₀ P200] at k1
    rw [lt_div_iff₀ P200] at k2
    exact no Z fZ (by rw [vZ]; exact k1) (by rw [vZ]; exact k2)
  · have hz2 : |val z| ≤ 2 := by rw [hz]; exact h2.trans one_le_two
    obtain ⟨Z, fZ, vZ⟩ := up z fz hz2
    exact hn (fun e => hne (by rw [e])) Z fZ (by rw [vZ, hz])

/-! ## The accurate path -/

/-- `1 + x` is a power of two. -/
def Pow2 (x : Binary64) : Prop := ∃ n : ℤ, 1 + val x = 2 ^ n

/-- What the interval version needs of its accurate path `slow`, with value `sF` in the mode `m`, off
the inputs `Skip`. -/
structure SlowOK (A : LPN) (L : ℝ) (Skip : Binary64 → Prop) (m : Mode) (slow : SlowIR)
    (sF : Binary64 → Binary64 × Binary64) : Prop where
  eval : ∀ (Γ : List Ty) (x : Binary64) (ρ : Env Γ),
    (slow Γ).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) ρ) = ((sF x).1, (sF x).2, ())
  encl : ∀ x : Binary64, Fin64 x → -1 < val x → val x ≠ 0 → (A.p2 = true → ¬ Pow2 x) → ¬ Skip x →
    EnclX (sF x).1 (sF x).2 (Real.log (1 + val x) / L)
  p2 : A.p2 = true → L = Real.log 2

/-- The value `r` of an interval program at `x`. -/
def IsIn (L : ℝ) (Skip : Binary64 → Prop) (x : Binary64) (r : Binary64 × Binary64) : Prop :=
  (Fin64 x → -1 < val x → ¬ Skip x → EnclX r.1 r.2 (Real.log (1 + val x) / L)) ∧
  (x = inf64 → r = (inf64, inf64)) ∧
  (x = ExecFloat.Binary.ofNatBits 0xbff0000000000000 → r = (ninf64, ninf64)) ∧
  (¬ (Fin64 x ∧ -1 ≤ val x) → x ≠ inf64 →
    ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true) ∧
  (Fin64 x → val x = 0 → r = (x, x))

/-! ## The tiny arm -/

private theorem ite_evalM4 (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ = true then a.evalM m pool ρ
      else b.evalM m pool ρ := by rw [Exp.evalM]

private theorem ax_cond' (m : Mode) (pool : Nat → Binary32) (x : Binary64) (w : BitVec 64) :
    (Exp.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word w) :
      Exp [.f64] .bool).evalM m pool (.cons x .nil) = true ↔ AxLt x w := by
  simp only [Exp.evalM, Env.get, AxLt, decide_eq_true_eq]

private theorem endsSIR_free' {Γ : List Ty} : (endsSIR (Γ := Γ)).noRnd = true := rfl

private theorem both_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (bothIR a).evalM m pool ρ = (a.evalM m pool ρ, a.evalM m pool ρ, ()) := by
  simp only [bothIR, Exp.evalM, Env.get]

/-- The tiny arm, `|x| < 2^-56`. -/
theorem tinyIn_spec {A : LPN} {L : ℝ} (hA : LPNOK A L) {Skip : Binary64 → Prop} {m : Mode}
    {slow : SlowIR} {sF : Binary64 → Binary64 × Binary64} (hS : SlowOK A L Skip m slow sF)
    (hsub : A.e = false → ∀ x : Binary64, Fin64 x → |val x| ≤ 1 / 2 ^ 56 → ¬ AxLt x A.wSub →
      5 / 4 * 2 ^ (-1022 : ℤ) ≤ |Real.log (1 + val x) / L|) {x : Binary64} (hx : Fin64 x)
    (h1 : |val x| ≤ 1 / 2 ^ 56) :
    ∃ r : Binary64 × Binary64,
      (tinyInIR A slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (r.1, r.2, ()) ∧
        (¬ Skip x → EnclX r.1 r.2 (Real.log (1 + val x) / L)) ∧ (val x = 0 → r = (x, x)) := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hpool
  have xm1 : -1 < val x := by
    have := abs_le.1 h1
    linarith only [this.1, show (1 : ℝ) / 2 ^ 56 < 1 by norm_num]
  have notPow : val x ≠ 0 → ¬ Pow2 x := by
    rintro h0 ⟨n, hn⟩
    have a := abs_le.1 h1
    have s : (1 : ℝ) / 2 ^ 56 < 1 / 4 := by norm_num
    have l : (2 : ℝ) ^ (-1 : ℤ) < 2 ^ n := by
      rw [← hn, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [a.1, s]
    have u : (2 : ℝ) ^ n < 2 ^ (1 : ℤ) := by
      rw [← hn, zpow_one]; linarith only [a.2, s]
    have n0 : n = 0 := by
      have p := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 l
      have q := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 u
      omega
    rw [n0, zpow_zero] at hn
    exact h0 (by linarith only [hn])
  cases he : A.e
  swap
  · have hL := hA.base he
    subst hL
    have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000 := by
      by_contra c
      have := le_abs_of_ax hx (T := 969) (by norm_num) (by norm_num) (show 969 * 2 ^ 52 ≤
        ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega)
      have k := this.trans h1
      rw [show (((969 : ℕ) : ℤ) - 1023) = -54 by norm_num] at k
      norm_num at k
    obtain ⟨z, e⟩ := lpIn_tiny hx hw
    refine ⟨endsSF x (absW x + 0x8000000000000000#64), ?_, fun _ => by rwa [div_one], z⟩
    simp only [tinyInIR, he, ↓reduceIte, Exp.evalM, Env.get]
    rw [Exp.evalM_of_noRnd m _ _ endsSIR_free', endsSIR_eval]
  have ev : (tinyInIR A slow).evalM m pool (.cons x .nil) =
      if AxLt x 1#64 then (x, x, ())
      else if AxLt x A.wSub then ((sF x).1, (sF x).2, ())
      else (tinyInTestIR slow).evalM m pool
        (.cons (tinyL A m x) (.cons (tinyH A m x) (.cons (tinyXs m x) (.cons x .nil)))) := by
    simp only [tinyInIR, he, Bool.false_eq_true, ↓reduceIte]
    rw [Exp.evalM, ite_evalM4]
    by_cases a : AxLt x 1#64
    · rw [ite_eq_left ((ax_cond' m pool x _).2 a), ite_eq_left a, both_evalM]
      simp only [Exp.evalM, Env.get]
    rw [ite_eq_right (mt (ax_cond' m pool x _).1 a), ite_eq_right a]
    by_cases b : AxLt x A.wSub
    · rw [ite_eq_left ((ax_cond' m pool x _).2 b), ite_eq_left b]
      simp only [Exp.evalM, Env.get]
      exact hS.eval _ x _
    rw [ite_eq_right (mt (ax_cond' m pool x _).1 b), ite_eq_right b, tinyIR_evalM]
  have zero : AxLt x 1#64 → val x = 0 := by
    intro a
    unfold AxLt at a
    rw [ax_toNat] at a
    exact (zero_of_magword (Nat.lt_one_iff.1 a)).2
  have nz : ¬ AxLt x 1#64 → val x ≠ 0 := fun a h0 => a (by
    unfold AxLt
    rw [ax_toNat, word_zero hx h0]
    decide)
  rw [ev]
  by_cases a : AxLt x 1#64
  · rw [ite_eq_left a]
    obtain ⟨f, v⟩ := val_w0
    refine ⟨(x, x), rfl, fun _ => ?_, fun _ => rfl⟩
    have k := enclX_self hx
    rw [zero a] at k
    rw [zero a, add_zero, Real.log_one, zero_div]
    exact k
  rw [ite_eq_right a]
  have h0 := nz a
  by_cases b : AxLt x A.wSub
  · rw [ite_eq_left b]
    exact ⟨sF x, rfl, fun s => hS.encl x hx xm1 h0 (fun _ => notPow h0) s, fun k => absurd k h0⟩
  rw [ite_eq_right b]
  have hv := hsub he x hx h1 b
  obtain ⟨-, -, -, -, -, -, hL1, -⟩ := lp_consts hA.all.all
  have vhi := (tiny_value (x := val x) hL1 h1).1
  have H := tiny_near m hA hx h1 hv
  set h := tinyH A m x with hh
  set l := tinyL A m x with hl
  set E := d64 wE63 with hE
  by_cases hc : endsOKDD m (ExecFloat.Binary.mul h E m) h l
  · set c := lbDD m (ExecFloat.Binary.mul h E m) h l with hcd
    set ew := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (errDD m c h l)) with hew
    have ok := enclX_ends (endsDD_ok H hc)
    refine ⟨(ExecFloat.Binary.mul (endsSF c ew).1 (d64 wLpDown) m,
      ExecFloat.Binary.mul (endsSF c ew).2 (d64 wLpDown) m), ?_,
      fun _ => down_enclX m ok hv vhi, fun k => absurd k h0⟩
    obtain ⟨k1, k2⟩ := hc
    unfold zivEq at k1
    have cond : BitVec.ult (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.mul h E m)) &&&
          0x7fffffffffffffff#64)
        (if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lbDD m (ExecFloat.Binary.mul h E m) h l)) =
            BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ubDD m (ExecFloat.Binary.mul h E m) h l)) then
          BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (errDD m c h l)) &&& 0x7fffffffffffffff#64
          else 0#64) = true := by
      rw [ite_eq_left k1]
      exact decide_eq_true k2
    simp only [tinyInTestIR, Exp.evalM, Env.get, decide_eq_true_eq]
    unfold errDD lbDD ubDD at cond
    rw [ite_eq_left (by exact of_decide_eq_true cond)]
    simp only [Exp.evalM_of_noRnd m _ _ endsSIR_free', Env.pushT, Env.get,
      List.reverseAux]
    rfl
  refine ⟨sF x, ?_, fun s => hS.encl x hx xm1 h0 (fun _ => notPow h0) s, fun k => absurd k h0⟩
  have cond : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.mul h E m)) &&&
        0x7fffffffffffffff#64).toNat <
      (if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lbDD m (ExecFloat.Binary.mul h E m) h l)) =
          BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ubDD m (ExecFloat.Binary.mul h E m) h l)) then
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
          (errDD m (lbDD m (ExecFloat.Binary.mul h E m) h l) h l)) &&& 0x7fffffffffffffff#64
        else 0#64).toNat := by
    intro k
    split_ifs at k with j
    · exact hc ⟨j, k⟩
    · exact absurd k (Nat.not_lt_zero _)
  unfold errDD lbDD ubDD at cond
  simp only [tinyInTestIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rw [ite_eq_right (by exact cond)]
  exact hS.eval _ x _

end Mathri.Log1p.AnyMode.NoFma
