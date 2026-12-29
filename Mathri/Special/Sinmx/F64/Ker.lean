/-
The kernels of `sinmx` up to `|x| = 2` as programs, `x³·S(x²)` with `S` near `(sin x - x)/x³`: the coefficient
as a head `s` and a tail, the cube times the head exactly in two parts, and one last rounding.

* `fmaK`: the rounding errors of `x²` and of `x²·s` by FMA;
* `nfK`: without FMA, from the head `xh` of 14 bits: `xh³·s` is exact, `s` a multiple of `2^-13`.
-/
module

public import Mathri.F64.MulAdd
public import Mathri.F64.Split
public import Mathri.Special.Sinmx.Data
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Sinmx.Data

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-- `polyQ z`, by Estrin's scheme. -/
def pQ (b : Bool) (z : Binary64) : Binary64 :=
  ma b (z * z * (z * z)) (ma b (z * z) (ma b (d64 wQ7) z (d64 wQ6)) (ma b (d64 wQ5) z (d64 wQ4)))
    (ma b (z * z) (ma b (d64 wQ3) z (d64 wQ2)) (ma b (d64 wQ1) z (d64 wQ0)))

/-- `pQ`, `z2 = z²`. -/
def pQIR {Γ : List Ty} (b : Bool) (z z2 : Exp Γ .f64) : Exp Γ .f64 :=
  maIR b (.mul64 z2 z2)
    (maIR b z2 (maIR b (.f64 wQ7) z (.f64 wQ6)) (maIR b (.f64 wQ5) z (.f64 wQ4)))
    (maIR b z2 (maIR b (.f64 wQ3) z (.f64 wQ2)) (maIR b (.f64 wQ1) z (.f64 wQ0)))

/-! ## With FMA -/

/-- The head of the coefficient. -/
def kS (z : Binary64) : Binary64 := ExecFloat.Binary.fma (d64 wC1) z (d64 wC0h)

/-- Its tail. -/
def kL (z : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (z * z) (pQ true z)
    (ExecFloat.Binary.fma (d64 wC1) z (d64 wC0h - kS z) + d64 wC0l)

/-- The small part of `z·(s + sl) + ze·…`. -/
def kG (z ze : Binary64) : Binary64 :=
  ExecFloat.Binary.fma z (kL z)
    (ExecFloat.Binary.fma ze (kS z - (d64 wC0h - kS z)) (ExecFloat.Binary.fma z (kS z) (-(z * kS z))))

/-- The kernel. -/
def fmaK (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma x (x * x * kS (x * x)) (x * kG (x * x) (ExecFloat.Binary.fma x x (-(x * x))))

/-- `fmaK` in the context `[x, …]`. -/
def fmaKIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "z" (.note (.rem "z + ze = x^2 exactly.") (.mul64 (v# 0) (v# 0)))
  (.let_ "ze" (.fma64 (v# 1) (v# 1) (.neg64 (v# 0)))
  -- s: [s, ze, z, x]
  (.let_ "s" (.note (.rem "s + sl ~ (sin x - x)/x^3 = -1/6 + z/120 - ..., d = -1/6 - s exactly.")
    (.fma64 (.f64 wC1) (v# 1) (.f64 wC0h)))
  (.let_ "d" (.sub64 (.f64 wC0h) (v# 0))
  -- z2: [z2, d, s, ze, z, x]
  (.let_ "z2" (.mul64 (v# 3) (v# 3))
  (.let_ "q" (pQIR true (v# 4) (v# 0))
  -- sl: [sl, q, z2, d, s, ze, z, x]
  (.let_ "sl" (.fma64 (v# 1) (v# 0) (.add64 (.fma64 (.f64 wC1) (v# 5) (v# 2)) (.f64 wC0l)))
  -- p: [p, sl, q, z2, d, s, ze, z, x]
  (.let_ "p" (.note (.rem "p + pe = z*s exactly.") (.mul64 (v# 6) (v# 4)))
  -- pe: [pe, p, sl, q, z2, d, s, ze, z, x]
  (.let_ "pe" (.fma64 (v# 7) (v# 5) (.neg64 (v# 0)))
  (.let_ "g" (.fma64 (v# 8) (v# 2) (.fma64 (v# 7) (.sub64 (v# 6) (v# 5)) (v# 0)))
    (.fma64 (v# 10) (v# 2) (.mul64 (v# 10) (v# 0))))))))))))

theorem fmaKIR_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    fmaKIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = fmaK x := by
  simp only [fmaKIR, pQIR, maIR, Exp.evalP, Env.get]
  rfl

/-! ## Without FMA -/

/-- The head of the coefficient, a multiple of `2^-13`. -/
def nS (zh : Binary64) : Binary64 := d64 wC1h * zh + d64 wMc - d64 wM

/-- Its tail. -/
def nL (z zh zl : Binary64) : Binary64 :=
  d64 wC0h - nS zh + d64 wC1h * zh +
    (z * z * pQ false z + (d64 wC1 * zl + (d64 wC1l * zh + d64 wC0l)))

/-- The sum, from the parts of `x²` and `x³` and the coefficient. -/
def nC (ch d s sl : Binary64) : Binary64 := ch * s + (ch * sl + d * (s + sl))

/-- The kernel from `x` and its head. -/
def nfA (x xh : Binary64) : Binary64 :=
  nC (xh * (xh * xh)) (xh * ((x - xh) * (x + xh)) + (x - xh) * (x * x)) (nS (xh * xh))
    (nL (x * x) (xh * xh) ((x - xh) * (x + xh)))

/-- The kernel. -/
def nfK (x : Binary64) : Binary64 := nfA x (hi x 39)

/-- `nfK` in the context `[x, …]`. -/
def nfKIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "xh" (.note (.rem "xh, the top 14 bits of x: zh = xh^2 is exact, zh + zl ~ x^2.") (hiIR (v# 0) 39))
  (.let_ "xl" (.sub64 (v# 1) (v# 0))
  (.let_ "z" (.mul64 (v# 2) (v# 2))
  -- zh: [zh, z, xl, xh, x]
  (.let_ "zh" (.mul64 (v# 2) (v# 2))
  (.let_ "zl" (.mul64 (v# 2) (.add64 (v# 4) (v# 3)))
  -- tt: [tt, zl, zh, z, xl, xh, x]
  (.let_ "tt" (.note (.rem "s + sl ~ (sin x - x)/x^3 = -1/6 + z/120 - ..., s a multiple of 2^-13.")
    (.mul64 (.f64 wC1h) (v# 1)))
  (.let_ "s" (.sub64 (.add64 (v# 0) (.f64 wMc)) (.f64 wM))
  -- z2: [z2, s, tt, zl, zh, z, xl, xh, x]
  (.let_ "z2" (.mul64 (v# 4) (v# 4))
  (.let_ "q" (pQIR false (v# 5) (v# 0))
  -- sl: [sl, q, z2, s, tt, zl, zh, z, xl, xh, x]
  (.let_ "sl" (.add64 (.add64 (.sub64 (.f64 wC0h) (v# 2)) (v# 3))
    (.add64 (.mul64 (v# 1) (v# 0)) (.add64 (.mul64 (.f64 wC1) (v# 4))
      (.add64 (.mul64 (.f64 wC1l) (v# 5)) (.f64 wC0l)))))
  (.let_ "ch" (.note (.rem "ch + d ~ x^3, ch*s exact.") (.mul64 (v# 9) (v# 6)))
  -- d: [d, ch, sl, q, z2, s, tt, zl, zh, z, xl, xh, x]
  (.let_ "d" (.add64 (.mul64 (v# 10) (v# 6)) (.mul64 (v# 9) (v# 8)))
    (.add64 (.mul64 (v# 1) (v# 5)) (.add64 (.mul64 (v# 1) (v# 2))
      (.mul64 (v# 0) (.add64 (v# 5) (v# 2))))))))))))))))

theorem nfKIR_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    nfKIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = nfK x := by
  simp only [nfKIR, pQIR, maIR, hiIR, Exp.evalP, Env.get]
  rfl

/-! ## The polynomial -/

private theorem coef {w : ℕ} {q : ℚ} (h : decodes w q = true) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := of_decodes h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  exact_mod_cast hB

/-- The roundings of `polyQ`. -/
theorem pQ_err (b : Bool) {z : Binary64} (fz : Fin64 z) (h0 : 0 ≤ val z) (h4 : val z ≤ 4) :
    Fin64 (pQ b z) ∧ |val (pQ b z) - polyQ (val z)| ≤ 1 / 2 ^ 53 * (68 / 100000) := by
  obtain ⟨f0, e0, b0⟩ := coef qQ0_ok (1 / 5000) (by unfold qQ0; norm_num [abs_le])
  obtain ⟨f1, e1, b1⟩ := coef qQ1_ok (28 / 10 ^ 7) (by unfold qQ1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef qQ2_ok (3 / 10 ^ 8) (by unfold qQ2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef qQ3_ok (2 / 10 ^ 10) (by unfold qQ3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef qQ4_ok (1 / 10 ^ 12) (by unfold qQ4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef qQ5_ok (1 / 10 ^ 14) (by unfold qQ5; norm_num [abs_le])
  obtain ⟨f6, e6, b6⟩ := coef qQ6_ok (1 / 10 ^ 16) (by unfold qQ6; norm_num [abs_le])
  obtain ⟨f7, e7, b7⟩ := coef qQ7_ok (1 / 10 ^ 18) (by unfold qQ7; norm_num [abs_le])
  push_cast at b0 b1 b2 b3 b4 b5 b6 b7
  have bz : |val z| ≤ 4 := by rw [abs_of_nonneg h0]; exact h4
  have ez : |val z - val z| ≤ 0 := by rw [sub_self, abs_zero]
  obtain ⟨g2, h2, -⟩ := rn_mul fz fz bz bz (by norm_num)
  have k2 : |val z * val z| ≤ 16 := (pm bz bz).trans (by norm_num)
  replace h2 : |val (z * z) - val z * val z| ≤ 1 / 2 ^ 48 :=
    h2.trans ((add_le_add_left (mul_le_mul_of_nonneg_left k2 (by norm_num [u])) _).trans (by norm_num [u, η]))
  have c2 : |val (z * z)| ≤ 17 := (abs_le_of_sub h2).trans ((add_le_add_left k2 _).trans (by norm_num))
  obtain ⟨g4, h4', -⟩ := rn_mul g2 g2 c2 c2 (by norm_num)
  have k4 : |val z * val z * (val z * val z)| ≤ 256 := (pm k2 k2).trans (by norm_num)
  replace h4' : |val (z * z * (z * z)) - val z * val z * (val z * val z)| ≤ 1 / 2 ^ 42 := by
    rw [show val (z * z * (z * z)) - val z * val z * (val z * val z) =
      (val (z * z * (z * z)) - val (z * z) * val (z * z)) + (val (z * z) * (val (z * z) - val z * val z) +
        val z * val z * (val (z * z) - val z * val z)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h4' (abs_add_le _ _)).trans ?_)
    exact (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left (pm c2 c2) (by norm_num [u])) _)
      (add_le_add (pm c2 h2) (pm k2 h2))).trans (by norm_num [u, η])
  unfold pQ
  obtain ⟨p1, q1⟩ := maE b f1 fz f0 e1 ez e0 b1 bz b0 (by norm_num)
  have r1 := (abs_add_le _ _).trans (add_le_add (pm b1 bz) b0)
  obtain ⟨p3, q3⟩ := maE b f3 fz f2 e3 ez e2 b3 bz b2 (by norm_num)
  have r3 := (abs_add_le _ _).trans (add_le_add (pm b3 bz) b2)
  obtain ⟨p5, q5⟩ := maE b f5 fz f4 e5 ez e4 b5 bz b4 (by norm_num)
  have r5 := (abs_add_le _ _).trans (add_le_add (pm b5 bz) b4)
  obtain ⟨p7, q7⟩ := maE b f7 fz f6 e7 ez e6 b7 bz b6 (by norm_num)
  have r7 := (abs_add_le _ _).trans (add_le_add (pm b7 bz) b6)
  replace q1 := q1.trans (show _ ≤ (1 / 2 ^ 53 * (24 / 100000) : ℝ) by norm_num)
  replace q3 := q3.trans (show _ ≤ (1 / 2 ^ 76 : ℝ) by norm_num)
  replace q5 := q5.trans (show _ ≤ (1 / 2 ^ 90 : ℝ) by norm_num)
  replace q7 := q7.trans (show _ ≤ (1 / 2 ^ 100 : ℝ) by norm_num)
  replace r1 := r1.trans (show _ ≤ (212 / 1000000 : ℝ) by norm_num)
  replace r3 := r3.trans (show _ ≤ (4 / 10 ^ 8 : ℝ) by norm_num)
  replace r5 := r5.trans (show _ ≤ (2 / 10 ^ 12 : ℝ) by norm_num)
  replace r7 := r7.trans (show _ ≤ (2 / 10 ^ 16 : ℝ) by norm_num)
  obtain ⟨p8, q8⟩ := maE b g2 p3 p1 h2 q3 q1 k2 r3 r1 (by norm_num)
  have r8 := (abs_add_le _ _).trans (add_le_add (pm k2 r3) r1)
  obtain ⟨p9, q9⟩ := maE b g2 p7 p5 h2 q7 q5 k2 r7 r5 (by norm_num)
  have r9 := (abs_add_le _ _).trans (add_le_add (pm k2 r7) r5)
  replace q8 := q8.trans (show _ ≤ (1 / 2 ^ 53 * (46 / 100000) : ℝ) by norm_num)
  replace q9 := q9.trans (show _ ≤ (1 / 2 ^ 88 : ℝ) by norm_num)
  replace r8 := r8.trans (show _ ≤ (213 / 1000000 : ℝ) by norm_num)
  replace r9 := r9.trans (show _ ≤ (1 / 10 ^ 11 : ℝ) by norm_num)
  obtain ⟨p10, q10⟩ := maE b g4 p9 p8 h4' q9 q8 k4 r9 r8 (by norm_num)
  refine ⟨p10, ?_⟩
  rw [show polyQ (val z) = val z * val z * (val z * val z) * (val z * val z * ((qQ7 : ℝ) * val z + qQ6) +
    ((qQ5 : ℝ) * val z + qQ4)) + (val z * val z * ((qQ3 : ℝ) * val z + qQ2) + ((qQ1 : ℝ) * val z + qQ0)) by
    unfold polyQ; ring]
  exact q10.trans (by norm_num)

end Mathri.Special.Sinmx.F64
