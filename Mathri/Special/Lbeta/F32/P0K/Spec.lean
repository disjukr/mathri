/-
**`lbeta` in binary32 within an ulp or `2^-51`** (`lbfFn_spec`): the program in binary64, rounded once. That is within an ulp, `2^-53`,
or `2^-26·|log B|` (`Near32`). Where `|log B| ≥ 2^-28`, `2^-53` is at most `2^-25·|log B|` and the result is within an ulp;
below that, the two errors are at most `2^-53 + 2^-24·|z|`, less than `2^-51`.
-/
module

public import Mathri.Special.Lbeta.Spec
public import Mathri.Special.Lbeta.F32.Fn
import Mathri.Special.Lbeta.F32.Small
import Mathri.Special.Lbeta.F64.P0K.Spec
import Mathri.Special.Digamma.F32.P0.Spec
import Mathri.Special.F32.RndClose26
import Mathri.Special.Erfinv.F64.Cast
import Mathri.F32.EFT
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Special.Lbeta.F32

open Mathri.IR Mathri.F64 Mathri.Special.Beta Mathri.Special.Beta.F64 Mathri.Special.Lbeta.F64 Mathri.Special.Erfinv Mathri.Pow.F64.Dd
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem small_rnd {y : Binary64} {v : ℝ} (f : Fin64 y) (h : |val y - v| ≤ 1 / 2 ^ 53) (h1 : |v| < 1 / 2 ^ 28) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - v| ≤ 1 / 2 ^ 51 := by
  have h2 := abs_le_of_abs_sub h
  have h3 : |val y| ≤ 5 / 4 / 2 ^ 28 := by norm_num at h1 h2 ⊢; linarith only [h1, h2]
  obtain ⟨g, e⟩ := rnd_spec f (h3.trans (by norm_num))
  refine ⟨g, ?_⟩
  have h4 := F32.round_err (val y)
  rw [← e, F32.u_eq, F32.η_eq] at h4
  have h5 := abs_sub_le (F32.val (rndF y)) (val y) v
  norm_num at h h3 h4 h5 ⊢
  linarith only [h, h3, h4, h5]
where
  abs_le_of_abs_sub {a b c : ℝ} (h : |a - b| ≤ c) : |a| ≤ |b| + c := by
    have := abs_sub_abs_le_abs_sub a b
    linarith only [this, h]

private theorem ext_pos {x : Binary32} (h : Pos32 x) : Pos64 (extF x) ∧ val (extF x) = F32.val x := by
  obtain ⟨f, e⟩ := ext_spec h.1
  exact ⟨⟨f, by rw [e]; exact h.2⟩, e⟩
private theorem ext_zero {x : Binary32} (h : Zero32 x) : Zero64 (extF x) := by
  obtain ⟨f, e⟩ := ext_spec h.1
  exact ⟨f, by rw [e]; exact h.2⟩
private theorem ext_neg {x : Binary32} (h : Neg32 x) : Neg64 (extF x) := by
  rcases h with rfl | ⟨f, h⟩
  · exact .inl ext_ninf
  · obtain ⟨g, e⟩ := ext_spec f
    exact .inr ⟨g, by rw [e]; exact h⟩

/-- What the rounding to binary32 needs of the program in binary64. -/
def Near32 (g : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ a b : Binary32, Pos32 a → Pos32 b → Close64 (g (extF a) (extF b)) (lbetaR (F32.val a) (F32.val b)) 0 ∨
    Fin64 (g (extF a) (extF b)) ∧ (|val (g (extF a) (extF b)) - lbetaR (F32.val a) (F32.val b)| ≤ 1 / 2 ^ 53 ∨
      |val (g (extF a) (extF b)) - lbetaR (F32.val a) (F32.val b)| ≤ 1 / 2 ^ 26 * |lbetaR (F32.val a) (F32.val b)|)) ∧ Ends64 ninf64 g

private theorem wM30_ok : Fin64 (d64 wM30) ∧ val (d64 wM30) = 1 / 2 ^ 30 := by
  have h := of_decodes (w := wM30) (q := 1 / 2 ^ 30) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by push_cast; norm_num)⟩

private theorem ext_range {x : Binary32} (h : Pos32 x) : 1 / 2 ^ 150 ≤ val (extF x) ∧ val (extF x) ≤ 2 ^ 128 := by
  rw [(ext_pos h).2]
  refine ⟨?_, ?_⟩
  · obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val h.1
    have p := h.2
    rw [hv] at p ⊢
    have pe := F32.two_zpow_pos e
    have hm : (0 : ℝ) < m := (mul_pos_iff_of_pos_right pe).1 p
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast hm : (0 : ℤ) < m)
    calc (1 : ℝ) / 2 ^ 150 ≤ 1 * 2 ^ (-149 : ℤ) := by norm_num
      _ ≤ m * 2 ^ e := mul_le_mul hm1 (zpow_le_zpow_right₀ (by norm_num) he) (by positivity) hm.le
  · have := F32.abs_val_lt x h.1
    rw [abs_of_pos h.2] at this
    exact_mod_cast this.le

/-- The program in binary64. -/
theorem lb32Fn_near (f : Bool) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true) : Near32 (lb32Fn f T Td).run := by
  rw [show (lb32Fn f T Td).run = shellF (lb32F f T Td) 0xfff0000000000000#64 from funext fun a => funext fun b => lb32Fn_run f T Td a b]
  refine ⟨fun a b ha hb => ?_, shell_ends _ _⟩
  obtain ⟨pa, va⟩ := ext_pos ha
  obtain ⟨pb, vb⟩ := ext_pos hb
  obtain ⟨x, y, o, hx, hy, hyx, e, e'⟩ := shell_pos (lb32F f T Td) 0xfff0000000000000#64 pa pb
  have r : (1 / 2 ^ 150 ≤ val y) ∧ val x ≤ 2 ^ 128 := by
    rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(ext_range hb).1, (ext_range ha).2⟩
    · exact ⟨(ext_range ha).1, (ext_range hb).2⟩
  rw [e, ← va, ← vb]
  unfold lbetaR
  rw [e', log_betaR hx.2 hy.2]
  have i1 := lt_iff hy.1 wM30_ok.1
  rw [wM30_ok.2] at i1
  by_cases h : y < d64 wM30
  · unfold lb32F
    rw [ite_eq_left h]
    obtain ⟨g, k⟩ := lSmall_spec f hTd hx.1 hy.1 r.1 hyx (i1.1 h).le r.2
    exact .inr ⟨g, .inr k⟩
  · have h' := not_lt.1 fun j => h (i1.2 j)
    have k := lbetaF_spec f hT hTd hx.1 hy.1 hy.2 hyx
    rw [show lbetaF f T Td x y = lb32F f T Td x y by
      unfold lb32F
      rw [ite_eq_right h, lbetaF_mid f T Td hy.1 (le_trans (by norm_num) h')]] at k
    rcases k with k | ⟨k1, k2⟩
    · exact .inl k
    · rw [zpow_zero, one_mul] at k2; exact .inr ⟨k1, .inl k2⟩

/-- **The promise.** -/
theorem lbfFn_spec (k : String) {f : Fn2D} (h : Near32 f.run) (name : String) : Strong32 (lbfFn k f name).run 0 := by
  rw [show (lbfFn k f name).run = fun a b => rndF (f.run (extF a) (extF b)) from funext fun a => funext fun b => lbfFn_run k f name a b]
  generalize f.run = g at h
  obtain ⟨p, e1, e2, e3, e4⟩ := h
  refine ⟨fun a b ha hb => ?_, fun a b h => rnd_nan (e1 _ _ ?_), fun a b h => rnd_nan (e2 _ _ ?_), fun a b h => ?_, fun a b h => ?_⟩
  · rcases p a b ha hb with q | ⟨q1, q2 | q2⟩
    · exact .inl (Digamma.F32.close_rnd q)
    · rw [zpow_zero, one_mul]
      rcases le_or_gt (1 / 2 ^ 28) |lbetaR (F32.val a) (F32.val b)| with j | j
      · exact .inl (Digamma.F32.abs_rnd q1 q2 j)
      · exact .inr (small_rnd q1 q2 j)
    · exact .inl (rnd_close26 q1 (q2.trans (le_add_of_nonneg_right (by positivity))))
  · rcases h with h | h | h | h
    exacts [.inl (ext_nan h), .inr (.inl (ext_nan h)), .inr (.inr (.inl (ext_neg h))), .inr (.inr (.inr (ext_neg h)))]
  · rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩
    exacts [.inl ⟨ext_zero h, ext_inf⟩, .inr ⟨ext_inf, ext_zero h⟩]
  · refine (congrArg rndF (e3 _ _ ?_)).trans rnd_inf64
    rcases h with ⟨h, h' | h'⟩ | ⟨h, h'⟩
    exacts [.inl ⟨ext_zero h, .inl (ext_zero h')⟩, .inl ⟨ext_zero h, .inr (ext_pos h').1⟩, .inr ⟨(ext_pos h).1, ext_zero h'⟩]
  · refine (congrArg rndF (e4 _ _ ?_)).trans rnd_ninf64
    rcases h with ⟨rfl, rfl | h'⟩ | ⟨h, rfl⟩
    exacts [.inl ⟨ext_inf, .inl ext_inf⟩, .inl ⟨ext_inf, .inr (ext_pos h').1⟩, .inr ⟨(ext_pos h).1, ext_inf⟩]

end Mathri.Special.Lbeta.F32
