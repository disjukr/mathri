/-
`log X` as a pair `rh + d` on the kernel of the binary64 `log2_cr`, for a normal `X > 0`, with FMA
(`Mathri.Log2.l64Ker`, `Mathri.Log.lnHead`) or without (`l64dKer`, `lnHeadD`): within `2^-61·|log X|`, with
`|d| ≤ 2^-11·|log X|` (`lnPair_spec`).
-/
module

public import Mathri.Log.F64.NoFma.Core
public import Mathri.Log2.F64.NoFma.Kernel
public import Mathri.Log2.F64.Kernel
import Mathri.Asinh.F64.Kernel
import Mathri.Asinh.F64.CR.NoFma.Ziv
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(rh, d)`, with FMA (`b`) or without. -/
def lnPair (b : Bool) (W : L64Words) (X : Binary64) : Binary64 × Binary64 :=
  if b then
    let r := l64Ker W X (d64 w1024)
    let q := lnHead r.1
    (q.1, ExecFloat.Binary.fma r.2 (d64 wLnH) q.2)
  else
    let r := l64dKer W X (d64 w1024)
    lnHeadD r.1 r.2

/-- `lnPair` on `[X, …]`. -/
def lnPairIR (b : Bool) (W : L64Words) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [A, X, …], then [X, A, X, …]
  .note (.rem "log(X) = rh + d: log2(X) = h + l from log2's kernel (A = 1024 is its exponent offset), times log(2).")
  <| .let_ "A" (.f64 w1024) (.let_ "X" (v# 1)
  (if b then
    -- [l, h, X, A, X, …]
    .unpack (names := ["h", "l"]) (l64KerIR W)
    -- [rh, l, h, X, A, X, …]
    (.let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
    -- [t, rh, l, h, X, A, X, …]
    (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
    (.tcons (v# 1) (.tcons (.fma64 (v# 2) (.f64 wLnH) (v# 0)) .tnil))))
  else
    .unpack (names := ["h", "l"]) (l64dKerIR W)
    -- [h1, l, h, X, A, X, …]
    (.let_ "h1" (hiIR (v# 1) 27)
    (.tcons (.mul64 (v# 0) (.f64 wLnHa))
      (.tcons (.add64 (.mul64 (v# 1) (.f64 wLnH))
        (.add64 (.mul64 (v# 2) (.f64 wLnHb)) (.mul64 (.sub64 (v# 2) (v# 0)) (.f64 wLnHa)))) .tnil)))))

theorem lnPairIR_eval (b : Bool) (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (X : Binary64)
    (ρ : Env Γ) : (lnPairIR b W).evalP pool (.cons X ρ) = ((lnPair b W X).1, (lnPair b W X).2, ()) := by
  cases b
  · simp only [lnPairIR, lnPair, lnHeadD, hiIR, hi, hiWord, Exp.evalP, l64dKerIR_eval, Env.pushT,
      List.reverseAux, Env.get, Bool.false_eq_true, ite_false]
  · simp only [lnPairIR, lnPair, lnHead, Exp.evalP, l64KerIR_eval, Env.pushT, List.reverseAux, Env.get,
      ite_true]

/-- **The pair** against `log X`, off `X = 1`. -/
theorem lnPair_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (hL : 1 / 2 ^ 50 ≤ |Real.log (val X)|) :
    Fin64 (lnPair b W X).1 ∧ Fin64 (lnPair b W X).2 ∧
      |val (lnPair b W X).1 + val (lnPair b W X).2 - Real.log (val X)| ≤ |Real.log (val X)| / 2 ^ 61 ∧
      |val (lnPair b W X).2| ≤ |Real.log (val X)| / 2 ^ 11 := by
  have hy1 := Mathri.Asinh.abs_logb2_normal fX hlo
  have hlog : Real.log (val X) = Real.logb 2 (val X) * Real.log 2 := Mathri.Real.log_eq_logb2 _
  have hΛ0 := Mathri.Real.log2_pos
  have hΛ1 := Mathri.Real.log2_lt
  have hΛ2 := Mathri.Real.log2_gt
  have hya : |Real.log (val X)| = |Real.logb 2 (val X)| * Real.log 2 := by
    rw [hlog, abs_mul, abs_of_pos hΛ0]
  have hy0 := abs_nonneg (Real.logb 2 (val X))
  have hy : 1 / 2 ^ 54 ≤ |Real.logb 2 (val X)| := by nlinarith only [hya, hL, hΛ1, hy0]
  have hℓ0 := abs_nonneg (Real.log (val X))
  cases b
  · obtain ⟨g1, g2, k1, k2, -⟩ := Mathri.Asinh.lnKerD_spec hI fX hlo
    obtain ⟨f1, f2, s, d, -⟩ := lnHeadD_spec g1 g2 k1 k2 hy hy1
    rw [← hlog] at s
    simp only [lnPair, Bool.false_eq_true, ite_false]
    refine ⟨f1, f2, s.trans ?_, d.trans ?_⟩
    · linarith only [hℓ0]
    · nlinarith only [hya, hΛ2, hy0]
  · obtain ⟨g1, g2, k1, k2, -⟩ := Mathri.Asinh.lnKer_spec hI fX hlo
    obtain ⟨f1, f2, s1, s2, s3⟩ := lnTail g1 k1 k2 hy hy1
    obtain ⟨fH, -⟩ := lnw64_spec
    rw [← hlog] at s1 s2 s3
    simp only [lnPair, ite_true]
    set h := (l64Ker W X (d64 w1024)).1
    set l := (l64Ker W X (d64 w1024)).2
    set ℓ := Real.log (val X)
    have hℓ1 : |ℓ| ≤ 1074 := by rw [hya]; nlinarith only [hy1, hΛ1, hΛ0, hy0]
    have ht := abs_add_le (val l * val (d64 wLnH)) (val (lnHead h).2)
    have fd : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) :=
      fma_fin g2 fH f2 (big1023 (by linarith only [ht, s2, s3, hℓ1, hℓ0]))
    have ed := rn_err (val l * val (d64 wLnH) + val (lnHead h).2)
    rw [← fma_val fd] at ed
    have tiny : (1 : ℝ) / 2 ^ 200 ≤ |ℓ| / 2 ^ 150 := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [hL]
    refine ⟨f1, fd, ?_, ?_⟩
    · have e := abs_add_le (val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - ℓ)
        (val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) -
          (val l * val (d64 wLnH) + val (lnHead h).2))
      rw [show val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - ℓ +
        (val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) -
          (val l * val (d64 wLnH) + val (lnHead h).2)) =
        val (lnHead h).1 + val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) - ℓ by ring] at e
      linarith only [e, s1, s2, s3, ed, ht, tiny, hℓ0]
    · have e := abs_le_of_sub ed
      linarith only [e, s2, s3, ht, tiny, hℓ0]

end Mathri.Special.F64
