/-
The faithful binary64 `sincos` for `2^-26 ≤ |x| < 2^20` with FMA: one reduction, one row of the table and one
pair of polynomials, as `mathri_sin_p0` (`Mathri.Sin.F64.P0.ShortFn`) has them, then two sums:

    sin x = sh0Row(s, sl, c, cl),    cos x = sh0Row(c, cl, -s, -sl).

Any other input goes to a `sin` and a `cos` on the whole range.
-/
module

public import Mathri.Sin.F64.P0.SinCosSpec
public import Mathri.Sin.F64.P0.ShortFn
import Mathri.Sin.F64.P0.SinCosRow
import Mathri.Sin.F64.P0.Short
import Mathri.Sin.F64.ShortLow
import Mathri.Cos.F64.Lower
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option maxRecDepth 20000

/-! ## The program -/

/-- The cosine on the reduction of `sh0Ker`. -/
def cosKer (ws : List (BitVec 64)) (i : BitVec 32) (kf rh : Binary64) : Binary64 :=
  sh0Row (shWord ws i 2#32) (shWord ws i 3#32) (-shWord ws i 0#32) (-shWord ws i 1#32) (sh0P kf rh).1
    (sh0P kf rh).2.1 (sh0P kf rh).2.2.1 (sh0P kf rh).2.2.2

/-- The Lean model. -/
def sinCosF (ws : List (BitVec 64)) (sinS cosS : Binary64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  (shF 0x3e50000000000000#64 0#32 (sh0Ker ws) sinS x, shF 0x3e50000000000000#64 0#32 (cosKer ws) cosS x)

/-- Both kernels, over `[rh, kf, i, …]`. -/
def sinCosKerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Row i mod 256: s + sl ~ sin a and c + cl ~ cos a, a = i*pi/128.") <|
  .let_ "j" (.shl (v# 2) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  (.note (.rem "r = RN(rh - kf*P2), kf*P2 exact; sn holds its rounding error, kf*P3 and sin r - r.") <|
   .let_ "p2" (.mul64 (v# 6) (.f64 wP2H))
  (.let_ "r" (.sub64 (v# 6) (v# 0))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  -- sn: [z, r, p2, cl, c, sl, s, j, rh, kf, i]
  (.let_ "sn" (.fma64 (.mul64 (v# 1) (v# 0)) (.fma64 (v# 0) (.f64 wsS5) (.f64 wsS3))
    (.fma64 (v# 9) (.f64 wNP3H) (.sub64 (.sub64 (v# 8) (v# 1)) (v# 2))))
  (.note (.rem "q ~ (cos r - 1)/r^2.") <|
   .let_ "q" (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wqC6) (.f64 wqC4)) (.f64 wNH))
  -- [q, sn, z, r, p2, cl, c, sl, s, …]
  (.note (.rem "s + (c*r + small terms), and the same a quarter turn on: (s, c) becomes (c, -s).") <|
   .let_ "sinx" (.add64 (v# 8) (.fma64 (v# 6) (v# 3) (.fma64 (v# 6) (v# 1) (.fma64 (.mul64 (v# 8) (v# 2)) (v# 0)
      (.fma64 (v# 5) (v# 3) (v# 7))))))
  (.let_ "cosx" (.add64 (v# 7) (.fma64 (.neg64 (v# 9)) (v# 4) (.fma64 (.neg64 (v# 9)) (v# 2)
      (.fma64 (.mul64 (v# 7) (v# 3)) (v# 1) (.fma64 (.neg64 (v# 8)) (v# 4) (v# 6))))))
    (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))))))

/-- The program. -/
def sinCosIR (ws : List (BitVec 64)) (sname cname : String) (sinS cosS : Exp [.f64] .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "One short path for 2^-26 <= |x| < 2^20, a whole sin and cos for any other x.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e50000000000000#64)) (.word (wShHi - 0x3e50000000000000#64))) true)
    (.note (.rem "kf = round(x*128/pi), its low bits in kf0; rh = x - kf*P1, exactly, P1 the head of pi/128.") <|
     .let_ "kf0" (.fma64 (v# 1) (.f64 wMK) (.f64 wC))
    (.let_ "i" (.trunc (.bits64 (v# 0)))
    (.let_ "kf" (.sub64 (v# 1) (.f64 wC))
    (.let_ "rh" (.fma64 (v# 0) (.f64 wNP1) (v# 4)) (sinCosKerIR ws)))))
    (.tcons (.call (ps := [.f64]) sname .dontCare sinS (.tcons (v# 1) .tnil) (params := ["x"]))
      (.tcons (.call (ps := [.f64]) cname .dontCare cosS (.tcons (v# 1) .tnil) (params := ["x"])) .tnil)))

def sinCosFn (name : String) (ws : List (BitVec 64)) (sname cname : String) (sinS cosS : Fn1D) : Fn1DI :=
  ⟨name, sinCosIR ws sname cname sinS.body cosS.body⟩

private theorem run1 (f : Fn1D) (x : Binary64) :
    f.run x = f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := (rfl)

private theorem run2 (f : Fn1DI) (x : Binary64) :
    f.run x = ((f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
      (f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) := (rfl)

theorem sinCosFn_run (name : String) (ws : List (BitVec 64)) (sname cname : String) (sinS cosS : Fn1D)
    (x : Binary64) : (sinCosFn name ws sname cname sinS cosS).run x = sinCosF ws sinS.run cosS.run x := by
  rw [sinCosFn, run2, sinCosIR, sinCosF, shF, shF, shKF, shKF, run1, run1]
  simp only [sinCosKerIR, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  split_ifs
  · simp only [shRed, sh0Ker, cosKer, sh0P, sh0Row, shWord, shRH, BitVec.add_zero]
  · rfl

/-! ## The promise -/

/-- **The cosine is faithful** on the reduction of the sine. -/
theorem cosKer_ok {T : D1Tab} (hT : ShTab T) {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}
    (h : ShIn i kf rh K k ρ) (hY : 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + ρ)|) :
    Fin64 (cosKer T.ws i kf rh) ∧ |val (cosKer T.ws i kf rh) - Real.cos (K * Real.pi / 128 + ρ)| ≤
      ulp (Real.cos (K * Real.pi / 128 + ρ)) := by
  obtain ⟨g1, g2⟩ := sh_rel (K + 64) h.hρ
  rw [sin_turn] at g1 g2
  rw [sin_turn0] at g2
  have g3 := h.rel.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
    (Real.abs_sin_le_one _)) (by positivity))
  rw [cos_split] at hY g1 g2 g3 ⊢
  exact sh0Row_spec (cos_row hT h.idx) (sq_turn _) h.bρ (sh0P_ok h) hY g1 g2 g3 h.bk

theorem sinCosF_spec {T : D1Tab} (hT : ShTab T) {sinS cosS : Binary64 → Binary64}
    (hs : SinSpec64 sinS 0) (hc : Cos.CosSpec64 cosS 0) : SinCosSpec64 (sinCosF T.ws sinS cosS) 0 := by
  refine ⟨shSin_spec (sh0Ker_ok hT) hs, fun x hx => ?_, fun x hx => ?_⟩ <;> unfold sinCosF <;> dsimp only <;>
    rcases shF_or (lo := 0x3e50000000000000#64) (T0 := 997) rfl (by norm_num) (by norm_num) 0#32 (.inl rfl)
      (cosKer T.ws) cosS x with h | ⟨h1, -, i, kf, rh, k, hin, h⟩
  · rw [h]; exact hc.1 x hx
  · rw [h, zpow_zero, one_mul]
    have e : ((k + ((0#32).toNat : ℤ) : ℤ) : ℝ) * Real.pi / 128 + (val x - k * Real.pi / 128) = val x := by
      simp
    have := cosKer_ok hT hin
    rw [e] at this
    exact this (Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
  · rw [h]; exact hc.2 x hx
  · exact absurd h1 hx

end Mathri.Sin
