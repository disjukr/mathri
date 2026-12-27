/-
The ends of the interval versions of `Mathri.Asinh.NF.Fn` from the kernel's `h + l` and width `w`
(`endsW_enclX`), and the shell around them (`shell_run`).
-/
module

public import Mathri.Asinh.F64.AnyMode.NoFma.Prom
public import Mathri.F64.InShellM
import Mathri.F64.ModeDD
import Mathri.F64.MagExact
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Log.F64.AnyMode.CrKer

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Asinh.NF

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log Mathri.NoFma

/-! ## The ends -/

/-- What `endsWIR` computes. -/
noncomputable def endsW (m : Mode) (h l w : Binary64) (slow : Binary64 × Binary64) :
    Binary64 × Binary64 :=
  let lb := ExecFloat.Binary.add h (ExecFloat.Binary.sub l w m) m
  let ub := ExecFloat.Binary.add h (ExecFloat.Binary.add l w m) m
  let d := ExecFloat.Binary.add (ExecFloat.Binary.sub h lb m) l m
  if (axw w).toNat < (if uxw lb = uxw ub then axw d else 0#64).toNat then endsSF lb (uxw d) else slow

/-- **The ends where the test passes**: strict ones. -/
theorem endsW_ok (m : Mode) {h l w : Binary64} {T : ℝ} (H : NK h l w T)
    (hc : (axw w).toNat < (if uxw (ExecFloat.Binary.add h (ExecFloat.Binary.sub l w m) m) =
        uxw (ExecFloat.Binary.add h (ExecFloat.Binary.add l w m) m) then
      axw (ExecFloat.Binary.add (ExecFloat.Binary.sub h
        (ExecFloat.Binary.add h (ExecFloat.Binary.sub l w m) m) m) l m) else 0#64).toNat) :
    EndsOK (ExecFloat.Binary.add h (ExecFloat.Binary.sub l w m) m)
      (uxw (ExecFloat.Binary.add (ExecFloat.Binary.sub h
        (ExecFloat.Binary.add h (ExecFloat.Binary.sub l w m) m) m) l m)) T := by
  set a := ExecFloat.Binary.sub l w m with had
  set lb := ExecFloat.Binary.add h a m with hlbd
  set d := ExecFloat.Binary.add (ExecFloat.Binary.sub h lb m) l m with hdd
  split_ifs at hc with heq
  swap
  · exact absurd hc (Nat.not_lt_zero _)
  -- `lb` is `T` rounded
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 13 → |x| ≤ 2 ^ (1023 : ℤ) := fun h => by
    refine h.trans ?_
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have bl := H.l1
  have bw : |val w| ≤ 1 := by rw [abs_of_nonneg H.w0]; exact H.w1
  have bh := H.hH
  have hlw : |val l - val w| ≤ 2 := by
    have := abs_sub (val l) (val w); linarith only [this, bl, bw]
  obtain ⟨fa, va⟩ := subM_spec m H.fl H.fw (big (hlw.trans (by norm_num)))
  rw [← had] at fa va
  have ra := lcr_rnd m (val l - val w)
  rw [← va] at ra
  have ba : |val a| ≤ 3 := by
    have := (ra.abs_le hlw).2
    exact this.trans (by norm_num)
  obtain ⟨flb, vlb⟩ := addM_spec m H.fh fa (big (by
    have := abs_add_le (val h) (val a); linarith only [this, bh, ba]))
  rw [← hlbd] at flb vlb
  have test : lcrTest m h l w = lb := by
    unfold lcrTest
    dsimp only
    rw [← had, ← hlbd, ite_eq_left heq]
  have vlbT : val lb = Model.roundAt fmt T m := by
    rcases H.cr m with h1 | h1
    · rw [test] at h1
      refine absurd flb ?_
      rw [h1]; decide
    · rw [test] at h1
      unfold IsRound at h1
      split_ifs at h1 with c1 c2 c3 c3
      · exact h1.2.1
      all_goals
        exfalso
        refine c1 ?_
        have g : OnGrid (2 ^ (900 : ℤ) : ℝ) := by
          simpa using onGrid_of_int 1 900 (by norm_num) (by norm_num)
        have hT : |T| ≤ 2 ^ (900 : ℤ) := H.hY2.trans (by
          rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_cast]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
        obtain ⟨t1, t2⟩ := abs_le.1 hT
        have u := Model.roundAt_mono fmt t2 m
        have v := Model.roundAt_mono fmt t1 m
        rw [roundAtM_of_onGrid m g] at u
        rw [roundAtM_of_onGrid m (onGrid_neg g)] at v
        refine (abs_le.2 ⟨v, u⟩).trans ?_
        rw [maxR, posMax_eq]
        have e : (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have p := two_zpow_pos (971)
        generalize (2 : ℝ) ^ (900 : ℤ) = A at e ⊢
        generalize (2 : ℝ) ^ (971 : ℤ) = B at e p ⊢
        linarith only [e, p]
  -- `d` has the sign of `T - lb`
  have hY := H.hY1
  have hhl := H.hl
  have h900 : (0 : ℝ) ≤ 1 / 2 ^ 900 := by positivity
  have hh : |T| / 2 ≤ |val h| := by
    have a1 := abs_sub_abs_le_abs_sub T (val h + val l)
    rw [abs_sub_comm] at a1
    have a2 := abs_add_le (val h) (val l)
    have a3 : (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T| ≤ 1 / 4 * |T| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [a1, a2, a3, H.hf, h900, hhl, abs_nonneg (val h)]
  have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h| := by
    have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-900 : ℤ) / 2 := by
      rw [le_div_iff₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact t1.trans (le_trans (div_le_div_of_nonneg_right hY (by norm_num)) hh)
  have bah : |val a| ≤ |val h| / 3 := by
    have r1 := (ra.abs_le (X := |val l| + |val w|) (abs_sub _ _)).2
    have w41 := H.hw
    rw [abs_of_nonneg H.w0] at r1
    have h2 : (1 : ℝ) / 2 ^ 199 ≤ val w := by
      have := H.hm
      have p : 0 ≤ (|val l| + val w) / 2 ^ 52 :=
        div_nonneg (add_nonneg (abs_nonneg _) H.w0) (by positivity)
      have q : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 197 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      linarith only [this, p, q, abs_nonneg (val h + val l - T)]
    linarith only [r1, w41, h2, hhl, abs_nonneg (val h), abs_nonneg (val l)]
  have gy : OnGrid (val h - val lb) := by
    rw [vlb]
    refine f2s_first_onGrid m (onGrid_val H.fh) (onGrid_val fa) ?_ h1000
    linarith only [bah, abs_nonneg (val h)]
  have hlbh : |val h - val lb| ≤ 2 ^ 11 := by
    have er := (lcr_rnd m (val h + val a)).abs_le (le_refl |val h + val a|)
    rw [← vlb] at er
    have h2 := abs_add_le (val h) (val a)
    have h3 := abs_sub_le (val h) (val h + val a) (val lb)
    rw [show val h - (val h + val a) = -val a by ring, abs_neg, abs_sub_comm (val h + val a)] at h3
    have q : (1 : ℝ) / 2 ^ 199 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith only [er.1, h2, h3, ba, bh, q]
  obtain ⟨fs, vs⟩ := subM_exact m H.fh flb (big (hlbh.trans (by norm_num))) gy
  have hD : |val h - val lb + val l| ≤ 2 ^ 12 := by
    have := abs_add_le (val h - val lb) (val l)
    linarith only [this, hlbh, bl]
  obtain ⟨fd, vd⟩ := addM_spec m fs H.fl (big (by rw [vs]; exact hD.trans (by norm_num)))
  rw [← hdd] at fd vd
  rw [vs] at vd
  set D := val h - val lb + val l with hDd
  have hwd : |val w| < |val d| := by
    refine abs_lt_of_mag H.fw fd ?_
    rw [word64_abs_toNat, word64_abs_toNat] at hc
    exact hc
  rw [abs_of_nonneg H.w0] at hwd
  have rd := (lcr_rnd m D).abs_le (le_refl |D|)
  rw [← vd] at rd
  have hDv : |val h + val l - T| < |D| := by
    by_contra hn
    rw [not_lt] at hn
    have hm := H.hm
    have s0 := abs_nonneg (val h + val l - T)
    have l0 := abs_nonneg (val l)
    have w0 := H.w0
    have p : 0 ≤ |val l| / 2 ^ 52 := div_nonneg l0 (by positivity)
    have e : (|val l| + val w) / 2 ^ 52 = |val l| / 2 ^ 52 + val w / 2 ^ 52 := add_div _ _ _
    have q : (1 : ℝ) / 2 ^ 199 < 1 / 2 ^ 197 :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
    have hsw : |val h + val l - T| ≤ val w := by
      have q0 : (0 : ℝ) ≤ 1 / 2 ^ 197 := by positivity
      have p2 : 0 ≤ val w / 2 ^ 52 := div_nonneg w0 (by positivity)
      linarith only [hm, e, p, p2, q0]
    have hsw' := div_le_div_of_nonneg_right hsw (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have hDs := div_le_div_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    linarith only [hwd, rd.2, hn, hm, e, p, q, hDs, hsw']
  have hd0 : val d ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hwd; exact absurd hwd (not_lt.2 H.w0)
  have hvD : |T - val lb - D| < |D| := by
    rw [show T - val lb - D = -(val h + val l - T) by rw [hDd]; ring, abs_neg]; exact hDv
  have hpos : 0 < val d → 0 < T - val lb := fun hp => by
    have hDp : 0 < D := by
      by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_pos hDp] at hvD
    linarith only [(abs_lt.1 hvD).1]
  have hneg : val d < 0 → T - val lb < 0 := fun hp => by
    have hDn : D < 0 := by
      by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_neg hDn] at hvD
    linarith only [(abs_lt.1 hvD).2]
  have hne : T ≠ val lb := fun h0 => by
    rcases lt_or_gt_of_ne hd0 with h | h
    · have := hneg h; linarith only [this, h0]
    · have := hpos h; linarith only [this, h0]
  refine ⟨flb, fun h0 => ?_, fun z fz => ⟨fun hz => ?_, fun hz => ?_⟩, signW_of_val fd hd0 hpos hneg,
    fun z fz hz => hne ?_⟩
  · have hT0 : (0 : ℝ) < (2 : ℝ) ^ (-900 : ℤ) := two_zpow_pos _
    have h1 : lb = lb := rfl
    have g : OnGrid (2 ^ (-900 : ℤ) : ℝ) := by
      simpa using onGrid_of_int 1 (-900) (by norm_num) (by norm_num)
    rcases le_total 0 T with s | s
    · rw [abs_of_nonneg s] at hY
      have := Model.roundAt_mono fmt hY m
      rw [roundAtM_of_onGrid m g, ← vlbT, h0] at this
      linarith only [this, hT0]
    · rw [abs_of_nonpos s] at hY
      have := Model.roundAt_mono fmt (show T ≤ -(2 : ℝ) ^ (-900 : ℤ) by linarith only [hY]) m
      rw [roundAtM_of_onGrid m (onGrid_neg g), ← vlbT, h0] at this
      linarith only [this, hT0]
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vlbT] at this
    linarith only [this, hz]
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vlbT] at this
    linarith only [this, hz]
  · rw [vlbT, ← hz, roundAtM_of_onGrid m (onGrid_val fz)]

theorem endsW_enclX (m : Mode) {h l w : Binary64} {T : ℝ} (H : NK h l w T)
    {slow : Binary64 × Binary64} (hs : EnclX slow.1 slow.2 T) :
    EnclX (endsW m h l w slow).1 (endsW m h l w slow).2 T := by
  unfold endsW
  dsimp only
  split_ifs with h1 h2 h2
  · exact enclX_ends (endsW_ok m H (by rwa [ite_eq_left h1]))
  · exact hs
  · exact enclX_ends (endsW_ok m H (by rwa [ite_eq_right h1]))
  · exact hs

/-! ## The shell -/

theorem endsWIR_evalM {Γ : List Ty} (m : Mode) {h l w : Binary64}
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])}
    (ρ : Env Γ) {S : Binary64 × Binary64}
    (hS : ∀ d ub lb : Binary64, slow.evalM m pool0
      (.cons d (.cons ub (.cons lb (.cons w (.cons l (.cons h ρ)))))) = (S.1, S.2, ())) :
    (endsWIR slow).evalM m pool0 (.cons w (.cons l (.cons h ρ))) =
      ((endsW m h l w S).1, (endsW m h l w S).2, ()) := by
  unfold endsWIR endsW
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs
  all_goals first
    | (rw [Exp.evalM_of_noRnd m _ _ rfl, endsSIR_eval])
    | (rw [hS])

/-- **The shell in the mode `m`**: `slow`, `rest` and `c` have no rounded operation. -/
theorem shell_run (m : Mode) (title : String) {c : Exp [.u64, .u64, .f64] .bool}
    {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])}
    {slow : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] (.tup [.f64, .f64])}
    {rest : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} (hc : c.noRnd = true)
    (hs : slow.noRnd = true) (hr : rest.noRnd = true) (name : String) (x : Binary64)
    {h l w : Binary64} (hhl : hl.evalM m pool0 (E3 x) = (h, l, w, ())) {S : Binary64 × Binary64}
    (hS : ∀ d ub lb : Binary64, slow.evalP pool0
      (.cons d (.cons ub (.cons lb (.cons w (.cons l (.cons h (E3 x))))))) = (S.1, S.2, ()))
    {R : Binary64 × Binary64} (hR : rest.evalP pool0 (E3 x) = (R.1, R.2, ())) :
    (Fn1DI.mk name (shellIR title c hl slow rest)).runM m x =
      if c.evalP pool0 (E3 x) = true then endsW m h l w S else R := by
  have key := endsWIR_evalM m (h := h) (l := l) (w := w) (slow := slow) (E3 x) (S := S)
    fun d ub lb => by rw [Exp.evalM_of_noRnd m _ _ hs]; exact hS d ub lb
  have hbody : (shellIR title c hl slow rest).evalM m pool0 (.cons x .nil) =
      if c.evalP pool0 (E3 x) = true then ((endsW m h l w S).1, (endsW m h l w S).2, ())
      else (R.1, R.2, ()) := by
    rw [← Exp.evalM_of_noRnd m pool0 c hc, ← hR, ← Exp.evalM_of_noRnd m pool0 rest hr]
    unfold shellIR
    simp only [Exp.evalM, Env.get]
    change (if c.evalM m pool0 (E3 x) = true then _ else _) = _
    split_ifs
    · rw [hhl]; exact key
    · rfl
  unfold Fn1DI.runM
  change (((shellIR title c hl slow rest).evalM m pool0 (.cons x .nil)).1,
    ((shellIR title c hl slow rest).evalM m pool0 (.cons x .nil)).2.1) = _
  rw [hbody]
  split_ifs <;> rfl

end Mathri.Asinh.NF
