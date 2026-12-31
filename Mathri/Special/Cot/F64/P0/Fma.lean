/-
The kernel of the faithful binary64 `cot`, `csc` and `sec` (`Mathri.Special.Cot.Kind`), with FMA: the
numerator and the denominator as double-doubles, `(1, 0)` or the pair kernel of the first stage of the
correctly rounded `sin` (`Mathri.Special.Sin.sinKerF`, the C function `trig64_quick`), divided as
double-doubles with the two remainders by FMA (`quotF`) and rounded once. The quotient's error is that
of `Mathri.Tan.nfTanQ` (`Mathri.Tan.tqn_real`, whose products are exact here): within `2^-56`.
-/
module

public import Mathri.Special.Cot.F64.P0.Ker
public import Mathri.Special.Sin.F64.AbsPair
import Mathri.Sin.F64.CR.FastTable
import all Mathri.Tan.F64.NoFma.Quot

@[expose] public section

namespace Mathri.Special.Cot

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.Tan Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient of two double-doubles with FMA: `(q, ql)`. -/
def quotF (sh sl ch cl : Binary64) : Binary64 × Binary64 :=
  let q := sh / ch
  let t := ExecFloat.Binary.fma (-q) ch sh
  let t2 := ExecFloat.Binary.fma (-q) cl (t + sl)
  (q, t2 / (ch + cl))

set_option maxHeartbeats 1000000 in
/-- **The quotient with FMA is within `2^-56`.** -/
theorem quotF_spec : QuotOK quotF := by
  intro sh sl ch cl S C fsh fsl fch fcl hSlo hS1 hClo hC1 hs hsl hc hcl
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  -- crude bounds, for finiteness
  have bsl : |val sl| ≤ 1 := by linarith only [hS1, hsl]
  have bcl : |val cl| ≤ 1 := by linarith only [hC1, hcl]
  have bsh : |val sh| ≤ 3 := by
    have h1 := abs_sub_abs_le_abs_sub (val sh + val sl) S
    have h2 := abs_sub_abs_le_abs_sub (val sh) (-val sl)
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith only [h1, h2, hs, bsl, hS1]
  have bCv : 1 / 2 ^ 62 ≤ |val ch + val cl| := by
    have h1 := abs_sub_abs_le_abs_sub C (val ch + val cl)
    rw [abs_sub_comm] at h1
    linarith only [hClo, hc, h1]
  have bch : |val ch| ≤ 3 := by
    have h1 := abs_sub_abs_le_abs_sub (val ch + val cl) C
    have h2 := abs_sub_abs_le_abs_sub (val ch) (-val cl)
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith only [h1, h2, hc, bcl, hC1]
  have bch0 : 1 / 2 ^ 62 ≤ |val ch| := by
    have h1 := abs_sub_abs_le_abs_sub C (val ch + val cl)
    rw [abs_sub_comm] at h1
    have h2 := abs_add_le (val ch) (val cl)
    linarith only [h1, h2, hc, hcl, hClo]
  have hch0 : val ch ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bch0)
  have bQ : |val sh / val ch| ≤ 2 ^ 64 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bch0)]
    calc |val sh| ≤ 3 := bsh
      _ ≤ 2 ^ 64 * (1 / 2 ^ 62) := by norm_num
      _ ≤ 2 ^ 64 * |val ch| := by gcongr
  unfold quotF
  dsimp only
  -- `q`
  have fq : Fin64 (sh / ch) := div_fin fsh fch hch0 (big (bQ.trans (by norm_num)))
  have eq := tq_rnd (val sh / val ch)
  rw [← div_val fch fq] at eq
  have bq1 : |val (sh / ch)| ≤ 2 ^ 65 := by
    have := abs_sub_abs_le_abs_sub (val (sh / ch)) (val sh / val ch); linarith only [bQ, eq, this]
  set q := sh / ch with hqd
  have fnq : Fin64 (-q) := neg_fin fq
  have vnq : val (-q) = -val q := val_neg fq
  have bchq : |val ch * val q| ≤ 2 ^ 68 := by
    rw [abs_mul]
    calc |val ch| * |val q| ≤ 3 * 2 ^ 65 := mul_le_mul bch bq1 (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ 68 := by norm_num
  -- `t = sh - q·ch`
  have bt0 : |val (-q) * val ch + val sh| ≤ 2 ^ 70 := by
    rw [vnq, neg_mul, mul_comm]
    have := abs_add_le (-(val ch * val q)) (val sh)
    rw [abs_neg] at this; linarith only [this, bchq, bsh]
  have ft : Fin64 (ExecFloat.Binary.fma (-q) ch sh) := fma_fin fnq fch fsh (big (bt0.trans (by norm_num)))
  have et := tq_rnd (val (-q) * val ch + val sh)
  rw [← fma_val ft] at et
  have bt := rb et bt0
  have et' : |val (ExecFloat.Binary.fma (-q) ch sh) - ((val sh - val ch * val q) - 0)| ≤
      1 / 9007199254740992 * |(val sh - val ch * val q) - 0| + 1 / 2 ^ 200 := by
    rw [sub_zero, show val sh - val ch * val q = val (-q) * val ch + val sh by rw [vnq]; ring]
    exact et
  set t := ExecFloat.Binary.fma (-q) ch sh with htd
  -- `w = t + sl`
  have bw0 : |val t + val sl| ≤ 2 ^ 73 := by
    have := abs_add_le (val t) (val sl); linarith only [bsl, bt, this]
  have fw : Fin64 (t + sl) := add_fin ft fsl (big (bw0.trans (by norm_num)))
  have ew := tq_rnd (val t + val sl)
  rw [← add_val fw] at ew
  have bw := rb ew bw0
  set w := t + sl with hwd
  -- `t2 = w - q·cl`
  have bm0 : |val q * val cl| ≤ 2 ^ 65 := by
    rw [abs_mul]
    calc |val q| * |val cl| ≤ 2 ^ 65 * 1 := mul_le_mul bq1 bcl (abs_nonneg _) (by norm_num)
      _ = 2 ^ 65 := mul_one _
  have bu0 : |val (-q) * val cl + val w| ≤ 2 ^ 76 := by
    rw [vnq, neg_mul]
    have := abs_add_le (-(val q * val cl)) (val w)
    rw [abs_neg] at this; linarith only [this, bm0, bw]
  have fu : Fin64 (ExecFloat.Binary.fma (-q) cl w) := fma_fin fnq fcl fw (big (bu0.trans (by norm_num)))
  have eu := tq_rnd (val (-q) * val cl + val w)
  rw [← fma_val fu] at eu
  have bu := rb eu bu0
  have eu' : |val (ExecFloat.Binary.fma (-q) cl w) - (val w - val q * val cl)| ≤
      1 / 9007199254740992 * |val w - val q * val cl| + 1 / 2 ^ 200 := by
    rw [show val w - val q * val cl = val (-q) * val cl + val w by rw [vnq]; ring]
    exact eu
  set t2 := ExecFloat.Binary.fma (-q) cl w with ht2d
  -- `d = ch + cl`
  have bd0 : |val ch + val cl| ≤ 2 ^ 2 := by
    have := abs_add_le (val ch) (val cl); linarith only [bch, bcl, this]
  have fd : Fin64 (ch + cl) := add_fin fch fcl (big (bd0.trans (by norm_num)))
  have ed := tq_rnd (val ch + val cl)
  rw [← add_val fd] at ed
  have bd1 : 1 / 2 ^ 63 ≤ |val (ch + cl)| := by
    have := abs_sub_abs_le_abs_sub (val ch + val cl) (val (ch + cl))
    rw [abs_sub_comm] at this
    linarith only [bCv, ed, this, bd0]
  have hd0 : val (ch + cl) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bd1)
  set d := ch + cl with hdd
  -- `ql`
  have bql0 : |val t2 / val d| ≤ 2 ^ 150 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bd1)]
    calc |val t2| ≤ 2 * 2 ^ 76 + 1 := bu
      _ ≤ 2 ^ 150 * (1 / 2 ^ 63) := by norm_num
      _ ≤ 2 ^ 150 * |val d| := by gcongr
  have fql : Fin64 (t2 / d) := div_fin fu fd hd0 (big (bql0.trans (by norm_num)))
  have eql := tq_rnd (val t2 / val d)
  rw [← div_val fd fql] at eql
  refine ⟨fq, fql, tqn_real (p := val ch * val q) (pe := 0) (t0 := val sh - val ch * val q)
    (m := val q * val cl) hSlo hClo hC1 hs hsl hc hcl eq ?_ ?_ ?_ et' ew ?_ eu' ed eql⟩
  · rw [sub_self, abs_zero]; positivity
  · rw [sub_self, sub_self, abs_zero]; positivity
  · rw [sub_self, abs_zero]; positivity
  · rw [sub_self, abs_zero]; positivity

/-- The pair kernel with FMA keeps the promise. -/
theorem sinKerF_pair : PairOK (1 / 2 ^ 128) Mathri.Special.Sin.sinKerF := Mathri.Special.Sin.sinKerF_ok

/-! ## The program -/

/-- `RN(q + ql)` of `quotF`, in the context `[dl, dh, nl, nh, …]`. -/
def quotFIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "q + ql ~ (nh + nl)/(dh + dl): the remainder of q by FMA.") <|
  .let_ "q" (.div64 (v# 3) (v# 1))
  (.let_ "t" (.fma64 (.neg64 (v# 0)) (v# 2) (v# 4))
  (.let_ "t2" (.fma64 (.neg64 (v# 1)) (v# 2) (.add64 (v# 0) (v# 4)))
    (.add64 (v# 2) (.div64 (v# 0) (.add64 (v# 4) (v# 3))))))

/-- The kernel as a program, in the context `[rl, rh, i, …]`. -/
def fdKerIR (k : Kind) (ws : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  match k with
  | .cot =>
    .unpack (names := ["ch", "cl"])
      (qkCall ws (.iadd (v# 2) (.word 64#32)) (v# 1) (v# 0) (.add64 (v# 1) (v# 0)))
    (.unpack (names := ["sh", "sl"]) (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
      (qkCall ws (v# 4) (v# 3) (v# 2) (.add64 (v# 3) (v# 2))) quotFIR)
  | .csc =>
    .let_ "" (.f64 w1) (.let_ "" (.f64 0)
    (.unpack (names := ["sh", "sl"]) (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
      (qkCall ws (v# 4) (v# 3) (v# 2) (.add64 (v# 3) (v# 2))) quotFIR))
  | .sec =>
    .let_ "" (.f64 w1) (.let_ "" (.f64 0)
    (.unpack (names := ["ch", "cl"]) (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
      (qkCall ws (.iadd (v# 4) (.word 64#32)) (v# 3) (v# 2) (.add64 (v# 3) (v# 2))) quotFIR))

/-- The kernel with FMA, on the table `ws`. -/
def fdKer (k : Kind) (ws : List (BitVec 64)) : BitVec 32 → Binary64 → Binary64 → Binary64 :=
  ndKer k quotF (fun i rh rl => qkKer ws i rh rl (rh + rl))

set_option maxRecDepth 100000 in
theorem fdKerIR_eval (k : Kind) (ws : List (BitVec 64)) : D1KerIR (fdKerIR k ws) (fdKer k ws) := by
  intro Γ i rh rl ρ
  cases k <;>
    (simp only [fdKerIR, quotFIR, Exp.evalP, qkCall_eval, Env.get, Env.pushT, fdKer, ndKer, ndPair,
      quotF]
     rfl)

end Mathri.Special.Cot
