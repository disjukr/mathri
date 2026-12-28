/-
`asinpi_in` without FMA on `2^-1018 ≤ |x| < 2^-32`, where `asinpi x` is `x/π` to `2^-65`, relatively,
in every rounding mode: the double-double of `X/π` for `X = x·2^K` in `[1, 2)` (`ivMulN`), the test of
`Mathri.F64.endsDD`, and `2^-K` by the word. Undecided inputs take `slow`.

`tnShellIR` is `Mathri.F64.inShellIR` with such an arm in front of it.
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.Spec
public import Mathri.Atanpi.F64.TnFn
public import Mathri.F64.InShellM
import all Mathri.Atanpi.F64.TnSpec
import Mathri.F64.EndsZ
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open _root_.Real Mathri.IR Mathri.Atanpi Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The ends on the tiny domain, or `s` if the test fails. -/
noncomputable def tnAny (m : Mode) (x : Binary64) (s : Binary64 × Binary64) : Binary64 × Binary64 :=
  let r := ivMulN m (tnX x) (ExecFloat.Binary.ofNatBits 0)
  let w := ExecFloat.Binary.mul r.1 (ExecFloat.Binary.ofNatBits wIvE) m
  if endsOKDD m w r.1 r.2 then
    let t := endsSF (lbDD m w r.1 r.2)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (errDD m (lbDD m w r.1 r.2) r.1 r.2)))
    (tnS x t.1, tnS x t.2)
  else s

/-- `tnAny`, on `[ax, ux, x]`; `slow` under the nine values that the test computed. -/
def tnAnyIR (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 ::
    [.u64, .u64, .f64]) (.tup [.f64, .f64])) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .let_ "K" (.note (.rem "2^-1018 <= |x| < 2^-32: asin(x)/pi is x/pi to 2^-65. X = x*2^K in [1, 2), \
        h + l = X/pi, and the ends are scaled back by 2^-K in the word, exact.")
      <| .isub (.word 0x3ff0000000000000#64) (.and (v# 1) (.word 0x7ff0000000000000#64)))
  (.let_ "X" (.ofBits64 (.iadd (v# 2) (v# 0)))
  (.let_ "zero" (.f64 0)
  (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) ivMulNIR
    (.let_ "w" (.mul64 (v# 1) (.f64 wIvE))
    (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
    (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.let_ "d" (.add64 (.sub64 (v# 4) (v# 1)) (v# 3))
    (.ite (.expect (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
          (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64))) true)
      (.let_ "c" (v# 2) (.let_ "e" (.bits64 (v# 1))
        (.unpack (ts := [.f64, .f64]) (names := ["lo", "hi"]) endsSIR
          (.tcons (.ofBits64 (.isub (.bits64 (v# 1)) (v# 12)))
            (.tcons (.ofBits64 (.isub (.bits64 (v# 0)) (v# 12))) .tnil)))))
      slow))))))))

theorem tnAnyIR_evalM (m : Mode)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 ::
      [.u64, .u64, .f64]) (.tup [.f64, .f64])) (x : Binary64) (s : Binary64 × Binary64)
    (hs : ∀ d ub lb w l h z X : Binary64, ∀ K : BitVec 64,
      slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons d (.cons ub (.cons lb (.cons w (.cons l (.cons h (.cons z (.cons X (.cons K
          (env3 x)))))))))) = (s.1, s.2, ())) :
    (tnAnyIR slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((tnAny m x s).1, (tnAny m x s).2, ()) := by
  have free : (endsSIR (Γ := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64,
      .u64, .f64])).noRnd = true := rfl
  have hX : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) +
      (0x3ff0000000000000#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
        0x7ff0000000000000#64))).toNat : Binary64) = tnX x := rfl
  have hS : ∀ y : Binary64, (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) -
      (0x3ff0000000000000#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
        0x7ff0000000000000#64))).toNat : Binary64) = tnS x y := fun _ => rfl
  have hiv : ∀ ρ : Env (.u64 :: [.u64, .u64, .f64]),
      ivMulNIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (ExecFloat.Binary.ofNatBits 0) (.cons (tnX x) ρ)) =
        ((ivMulN m (tnX x) (ExecFloat.Binary.ofNatBits 0)).1,
          (ivMulN m (tnX x) (ExecFloat.Binary.ofNatBits 0)).2, ()) := fun ρ => ivMulNIR_evalM _ _ _ _ _
  unfold tnAnyIR env3
  unfold env3 at hs
  simp only [Exp.evalM, Env.get]
  simp only [hX, hiv, Env.pushT, List.reverseAux, Env.get, hs, decide_eq_true_eq, hS]
  unfold tnAny endsOKDD zivEq lbDD ubDD errDD
  dsimp only
  generalize ivMulN m (tnX x) (ExecFloat.Binary.ofNatBits 0) = r
  generalize ExecFloat.Binary.mul r.1 (ExecFloat.Binary.ofNatBits wIvE) m = w
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add r.1
      (ExecFloat.Binary.sub r.2 w m) m)) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.add r.1 (ExecFloat.Binary.add r.2 w m) m))
  · simp only [h1, true_and, ite_true]
    split_ifs <;> rfl
  · simp only [h1, false_and, ite_false, show (0#64).toNat = 0 from rfl, Nat.not_lt_zero]

/-! ## The enclosure -/

/-- A strict enclosure of a value near `1/2` has ends near it, of one sign. -/
private theorem encl_near {lo hi : Binary64} {v : ℝ} (h : EnclX lo hi v) (v0 : 3 / 10 ≤ |v|)
    (v1 : |v| ≤ 7 / 10) : Fin64 lo ∧ Fin64 hi ∧ 1 / 4 ≤ |val lo| ∧ |val lo| ≤ 8 ∧ 1 / 4 ≤ |val hi| ∧
      |val hi| ≤ 8 ∧ 0 < val lo * val hi := by
  obtain ⟨⟨e1, e2, e3⟩, -, -, -⟩ := h
  have q := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
  have o := of_decodes (w := 0x3fe8000000000000) (q := 3 / 4) (by decide +kernel)
  have vq : val (ExecFloat.Binary.ofNatBits 0x3fd0000000000000 : Binary64) = 1 / 4 := by
    rw [q.2]; norm_num
  have vo : val (ExecFloat.Binary.ofNatBits 0x3fe8000000000000 : Binary64) = 3 / 4 := by
    rw [o.2]; norm_num
  -- a double on either side of `v` is outside the ends
  have below : ∀ z : Binary64, Fin64 z → val z < v → Fin64 lo ∧ val z ≤ val lo := by
    intro z fz hz
    have hg : GtR hi (val z) := by
      rcases e2 with e | e
      · exact .inl e
      · exact .inr ⟨e.1, hz.trans_le e.2⟩
    rcases e1 with e | e
    · exact (e3 z fz (.inl e) hg).elim
    · refine ⟨e.1, not_lt.1 fun c => e3 z fz (.inr ⟨e.1, c⟩) hg⟩
  have above : ∀ z : Binary64, Fin64 z → v < val z → Fin64 hi ∧ val hi ≤ val z := by
    intro z fz hz
    have hl : LtR lo (val z) := by
      rcases e1 with e | e
      · exact .inl e
      · exact .inr ⟨e.1, e.2.trans_lt hz⟩
    rcases e2 with e | e
    · exact (e3 z fz hl (.inl e)).elim
    · refine ⟨e.1, not_lt.1 fun c => e3 z fz hl (.inr ⟨e.1, c⟩)⟩
  rcases le_or_gt 0 v with s | s
  · rw [abs_of_nonneg s] at v0 v1
    obtain ⟨fl, hl⟩ := below _ q.1 (by rw [vq]; linarith only [v0])
    obtain ⟨fh, hh⟩ := above _ o.1 (by rw [vo]; linarith only [v1])
    rw [vq] at hl
    rw [vo] at hh
    have a : val lo ≤ v := by
      rcases e1 with e | e
      · exact absurd (e ▸ fl) ninf_not_fin
      · exact e.2
    have b : v ≤ val hi := by
      rcases e2 with e | e
      · exact absurd (e ▸ fh) pinf_not_fin
      · exact e.2
    have l0 : 0 < val lo := by linarith only [hl]
    have h0 : 0 < val hi := by linarith only [b, v0]
    rw [abs_of_pos l0, abs_of_pos h0]
    exact ⟨fl, fh, hl, by linarith only [a, v1], by linarith only [b, v0], by linarith only [hh],
      mul_pos l0 h0⟩
  · rw [abs_of_neg s] at v0 v1
    have nq : Fin64 (-(ExecFloat.Binary.ofNatBits 0x3fd0000000000000 : Binary64)) := neg_fin q.1
    have no : Fin64 (-(ExecFloat.Binary.ofNatBits 0x3fe8000000000000 : Binary64)) := neg_fin o.1
    obtain ⟨fl, hl⟩ := below _ no (by rw [val_neg o.1, vo]; linarith only [v1])
    obtain ⟨fh, hh⟩ := above _ nq (by rw [val_neg q.1, vq]; linarith only [v0])
    rw [val_neg o.1, vo] at hl
    rw [val_neg q.1, vq] at hh
    have a : val lo ≤ v := by
      rcases e1 with e | e
      · exact absurd (e ▸ fl) ninf_not_fin
      · exact e.2
    have b : v ≤ val hi := by
      rcases e2 with e | e
      · exact absurd (e ▸ fh) pinf_not_fin
      · exact e.2
    have l0 : val lo < 0 := by linarith only [a, v0]
    have h0 : val hi < 0 := by linarith only [hh]
    rw [abs_of_neg l0, abs_of_neg h0]
    exact ⟨fl, fh, by linarith only [a, v0], by linarith only [hl], by linarith only [hh],
      by linarith only [b, v1], mul_pos_of_neg_of_neg l0 h0⟩

/-- **`tnAny` encloses strictly** in every mode, if the slow path does. -/
theorem tnAny_encl (m : Mode) {x : Binary64} (hd : tnDom x) {s : Binary64 × Binary64}
    (hs : EnclX s.1 s.2 (asinpiR (val x))) :
    EnclX (tnAny m x s).1 (tnAny m x s).2 (asinpiR (val x)) := by
  unfold tnAny
  dsimp only
  split_ifs with hc
  swap
  · exact hs
  obtain ⟨-, K, -, hK, hD, fX, vX, hX1, hX2, hx⟩ := tnDom_spec hd
  have f0 : Fin64 (ExecFloat.Binary.ofNatBits 0 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
    have a := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  have hp := two_zpow_pos (K : ℤ)
  -- `R = arcsin x · 2^K` is next to `X`
  have key : |val (tnX x) - arcsin (val x) * 2 ^ (K : ℤ)| ≤ 32 / 10 / 2 ^ 66 * |val (tnX x)| := by
    have t := tnReal_asinpi (val x) hx
    have e : val x - arcsin (val x) = -((asinpiR (val x) - val x * (1 / π)) * π) := by
      unfold asinpiR; field_simp; ring
    have b : |val x - arcsin (val x)| ≤ 32 / 10 / 2 ^ 66 * |val x| := by
      rw [e, abs_neg, abs_mul, abs_of_pos pi_pos]
      have := mul_le_mul t (show π ≤ 32 / 10 by linarith only [pi_lt_d2]) pi_pos.le (by positivity)
      linarith only [this]
    have e2 : val (tnX x) - arcsin (val x) * 2 ^ (K : ℤ) =
        (val x - arcsin (val x)) * 2 ^ (K : ℤ) := by rw [vX]; ring
    rw [e2, vX, abs_mul, abs_mul (val x), abs_of_pos hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right b hp.le
  have hR1 := abs_sub_abs_le_abs_sub (val (tnX x)) (arcsin (val x) * 2 ^ (K : ℤ))
  have hR2 := abs_sub_abs_le_abs_sub (arcsin (val x) * 2 ^ (K : ℤ)) (val (tnX x))
  rw [abs_sub_comm] at hR2
  have R1 : 99 / 100 ≤ |arcsin (val x) * 2 ^ (K : ℤ)| := by linarith only [hR1, key, hX1, hX2]
  have R2 : |arcsin (val x) * 2 ^ (K : ℤ)| ≤ 201 / 100 := by linarith only [hR2, key, hX2]
  obtain ⟨p1, p2, er, el, -, -⟩ := ivMulN_spec m (h := tnX x) (l := ExecFloat.Binary.ofNatBits 0)
    (R := arcsin (val x) * 2 ^ (K : ℤ)) fX f0.1
    (by rw [f0.2, add_zero]; linarith only [key, hR1, R1, hX2])
    (by rw [f0.2, abs_zero]; positivity) (le_trans (by norm_num) R1) (R2.trans (by norm_num))
  have ev : arcsin (val x) * 2 ^ (K : ℤ) / π = asinpiR (val x) * 2 ^ (K : ℤ) := by
    unfold asinpiR; ring
  rw [ev] at er el
  have ea : |asinpiR (val x) * 2 ^ (K : ℤ)| = |arcsin (val x) * 2 ^ (K : ℤ)| / π := by
    rw [← ev, abs_div, abs_of_pos pi_pos]
  have v0 : 3 / 10 ≤ |asinpiR (val x) * 2 ^ (K : ℤ)| := by
    rw [ea, le_div_iff₀ pi_pos]; linarith only [R1, pi_lt_d2]
  have v1 : |asinpiR (val x) * 2 ^ (K : ℤ)| ≤ 7 / 10 := by
    rw [ea, div_le_iff₀ pi_pos]; linarith only [R2, pi_gt_three]
  have H := anp_dd p1 p2 er el (le_trans (by norm_num) v0) (v1.trans (by norm_num))
  have enc := enclX_ends (endsDD_ok H hc)
  obtain ⟨fl, fh, l1, l2, u1, u2, ss⟩ := encl_near enc v0 v1
  have r := enclX_scale hK hD fl fh l1 l2 u1 u2 ss enc
  rwa [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at r

/-! ## In front of the shell -/

/-- `tnDom`, on the word without the sign. -/
def tnCondIR : Exp [.u64, .u64, .f64] .bool :=
  .expect (.ult (.isub (v# 0) (.word 0x0050000000000000#64)) (.word 0x3da0000000000000#64)) true

/-- `inShellIR`, with `tiny` on the domain of `tnDom`. -/
def tnShellIR (title : String) (tiny : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]))
    (c : Exp [.u64, .u64, .f64] .bool) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (wE : Nat)
    (slow : Exp SlowCtx (.tup [.f64, .f64])) (rest : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem title) <|
    .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite tnCondIR
      tiny
      (.ite (.expect c true)
        (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) hl (endsDDIR wE slow)) rest)))

theorem tnShellIR_runM (m : Mode) (title name : String) (tiny : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]))
    (c : Exp [.u64, .u64, .f64] .bool) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (wE : Nat)
    (slow : Exp SlowCtx (.tup [.f64, .f64])) (rest : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]))
    (x : Binary64) :
    (⟨name, tnShellIR title tiny c hl wE slow rest⟩ : Fn1DI).runM m x =
      if tnDom x then
        ((tiny.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
          (tiny.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1)
      else (⟨name, inShellIR title c hl wE slow rest⟩ : Fn1DI).runM m x := by
  have d : tnCondIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = decide (tnDom x) := by
    rw [Exp.evalM_of_noRnd m _ _ (rfl : tnCondIR.noRnd = true)]
    rfl
  unfold env3 at d ⊢
  unfold Fn1DI.runM tnShellIR inShellIR
  simp only [Exp.evalM, Env.get]
  rw [d]
  by_cases h : tnDom x
  · rw [decide_eq_true h]
    simp only [ite_true, ite_eq_left h]
  · rw [decide_eq_false h]
    simp only [Bool.false_eq_true, ite_false, ite_eq_right h]

end Mathri.Atanpi.F64.AnyMode
