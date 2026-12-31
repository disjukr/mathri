/-
The faithful binary64 `sincos` without FMA, for `2^-26 ≤ |x| < 2^11`: `Mathri.Sin.F64.P0.SinCos` on the
reduction and the row of `mathri_sin_p0` without FMA (`Mathri.Sin.F64.P0.NoFma.Short`).
-/
module

public import Mathri.Sin.F64.P0.SinCosSpec
public import Mathri.Sin.F64.P0.NoFma.Short
import Mathri.Sin.F64.P0.SinCosRow
import Mathri.Sin.F64.ShortLow
import Mathri.Cos.F64.Lower
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option maxRecDepth 20000

/-! ## The program -/

/-- The cosine on the reduction of `shn0Ker`. -/
def cosKerN (ws : List (BitVec 64)) (i : BitVec 32) (kf r1 : Binary64) : Binary64 :=
  shn0Row (shWord ws i 2#32) (shWord ws i 3#32) (-shWord ws i 0#32) (-shWord ws i 1#32) (shn0P kf r1).1
    (shn0P kf r1).2.1 (shn0P kf r1).2.2.1 (shn0P kf r1).2.2.2

/-- The Lean model. -/
def sinCosNF (ws : List (BitVec 64)) (sinS cosS : Binary64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  (shnF 0x3e50000000000000#64 0#32 (shn0Ker ws) sinS x, shnF 0x3e50000000000000#64 0#32 (cosKerN ws) cosS x)

/-- One sum (`shn0Row`), over `[q, z, v, r, cl, c, sl, s]`. -/
def rowNIR {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "c0 is c to the nearest integer, 0 or +-1, so p = c0*r is exact; h + ((s - h) + p) = s + p.") <|
  .let_ "c0" (.sub64 (.add64 (v# 5) (.f64 wC)) (.f64 wC))
  (.let_ "p" (.mul64 (v# 0) (v# 4))
  -- h: [h, p, c0, q, z, v, r, cl, c, sl, s, …]
  (.let_ "h" (.add64 (v# 9) (v# 0))
    (.note (.rem "Only this last sum rounds at the size of the result.") <|
     .add64 (v# 0) (.add64 (.add64 (.mul64 (v# 8) (v# 5)) (.mul64 (.mul64 (v# 10) (v# 4)) (v# 3)))
      (.add64 (.mul64 (.add64 (.sub64 (v# 8) (v# 2)) (v# 7)) (v# 6))
        (.add64 (v# 9) (.add64 (.sub64 (v# 10) (v# 0)) (v# 1))))))))

theorem rowNIR_eval {Γ : List Ty} (s sl c cl r v z q : Binary64) (ρ : Env Γ) :
    rowNIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons q (.cons z (.cons v (.cons r (.cons cl (.cons c (.cons sl (.cons s ρ)))))))) =
      shn0Row s sl c cl r v z q := by
  simp only [rowNIR, Exp.evalP, Env.get, shn0Row, shn0Lo, shnC0]

/-- `rowNIR` as a function. -/
def rowNCall {Γ : List Ty} (s sl c cl r v z q : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) "sincos_p0_nf_row" .hot (rowNIR (Γ := []))
    (.tcons s (.tcons sl (.tcons c (.tcons cl (.tcons r (.tcons v (.tcons z (.tcons q .tnil))))))))
    (params := ["s", "sl", "c", "cl", "r", "v", "z", "q"])

theorem rowNCall_eval {Γ : List Ty} (s sl c cl r v z q : Exp Γ .f64) (ρ : Env Γ) :
    (rowNCall s sl c cl r v z q).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      let e : Exp Γ .f64 → Binary64 := fun a => a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
      shn0Row (e s) (e sl) (e c) (e cl) (e r) (e v) (e z) (e q) :=
  rowNIR_eval _ _ _ _ _ _ _ _ .nil

/-- Both kernels, over `[r1, kf, i, …]`. -/
def sinCosNKerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Row i mod 256: s + sl ~ sin a and c + cl ~ cos a, a = i*pi/128.") <|
  .let_ "j" (.shl (v# 2) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  -- w: [cl, c, sl, s, j, r1, kf, i]
  (.note (.rem "r = RN(rh - kf*M2); v holds its rounding error, kf*M3 and sin r - r.") <|
   .let_ "w" (.mul64 (v# 6) (.f64 wM2))
  (.let_ "r" (.sub64 (v# 6) (v# 0))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  -- v: [z, r, w, cl, c, sl, s, j, r1, kf, i]
  (.let_ "v" (.add64 (.mul64 (.mul64 (v# 1) (v# 0)) (.add64 (.mul64 (v# 0) (.f64 wsS5)) (.f64 wsS3)))
    (.sub64 (.sub64 (.sub64 (v# 8) (v# 1)) (v# 2)) (.mul64 (v# 9) (.f64 wM3))))
  (.note (.rem "q ~ (cos r - 1)/r^2.") <|
   .let_ "q" (.add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.f64 wqC6)) (.f64 wqC4))) (.f64 wNH))
  -- [q, v, z, r, w, cl, c, sl, s, …]
  (.note (.rem "The same sum a quarter turn on: (s, c) becomes (c, -s).") <|
   .let_ "sinx" (rowNCall (v# 8) (v# 7) (v# 6) (v# 5) (v# 3) (v# 1) (v# 2) (v# 0))
  (.let_ "cosx" (rowNCall (v# 7) (v# 6) (.neg64 (v# 9)) (.neg64 (v# 8)) (v# 4) (v# 2) (v# 3) (v# 1))
    (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))))))

/-- The program. -/
def sinCosNIR (ws : List (BitVec 64)) (sname cname : String) (sinS cosS : Exp [.f64] .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Without FMA: a short path for 2^-26 <= |x| < 2^11, a whole sin and cos for any other x.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e50000000000000#64)) (.word (wShnHi - 0x3e50000000000000#64))) true)
    (.note (.rem "kf = round(x*128/pi), its low bits in kf0; rh = x - kf*M1, exactly: pi/128 = M1 + M2 + M3.") <|
     .let_ "kf0" (.add64 (.mul64 (v# 1) (.f64 wMK)) (.f64 wC))
    (.let_ "i" (.trunc (.bits64 (v# 0)))
    (.let_ "kf" (.sub64 (v# 1) (.f64 wC))
    (.let_ "rh" (.sub64 (v# 4) (.mul64 (v# 0) (.f64 wM1))) (sinCosNKerIR ws)))))
    (.tcons (.call (ps := [.f64]) sname .dontCare sinS (.tcons (v# 1) .tnil) (params := ["x"]))
      (.tcons (.call (ps := [.f64]) cname .dontCare cosS (.tcons (v# 1) .tnil) (params := ["x"])) .tnil)))

def sinCosNFn (name : String) (ws : List (BitVec 64)) (sname cname : String) (sinS cosS : Fn1D) : Fn1DI :=
  ⟨name, sinCosNIR ws sname cname sinS.body cosS.body⟩

private theorem run1 (f : Fn1D) (x : Binary64) :
    f.run x = f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := (rfl)

private theorem run2 (f : Fn1DI) (x : Binary64) :
    f.run x = ((f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
      (f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) := (rfl)

theorem sinCosNFn_run (name : String) (ws : List (BitVec 64)) (sname cname : String) (sinS cosS : Fn1D)
    (x : Binary64) : (sinCosNFn name ws sname cname sinS cosS).run x = sinCosNF ws sinS.run cosS.run x := by
  rw [sinCosNFn, run2, sinCosNIR, sinCosNF, shnF, shnF, shnKF, shnKF, run1, run1]
  simp only [sinCosNKerIR, rowNCall_eval, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  split_ifs
  · simp only [shnRed, shn0Ker, cosKerN, shn0P, shWord, shnRH, shnHiS,
      shnHiQ, BitVec.add_zero]
  · rfl

/-! ## The promise -/

/-- **The cosine is faithful** on the reduction of the sine. -/
theorem cosKerN_ok {T : D1Tab} (hT : ShTab T) {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}
    (h : ShInN i kf rh K k ρ) (hY : 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + ρ)|) :
    Fin64 (cosKerN T.ws i kf rh) ∧ |val (cosKerN T.ws i kf rh) - Real.cos (K * Real.pi / 128 + ρ)| ≤
      ulp (Real.cos (K * Real.pi / 128 + ρ)) := by
  obtain ⟨g1, g2⟩ := sh_rel (K + 64) h.hρ
  rw [sin_turn] at g1 g2
  rw [sin_turn0] at g2
  have g3 := h.rel.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
    (Real.abs_sin_le_one _)) (by positivity))
  rw [cos_split] at hY g1 g2 g3 ⊢
  obtain ⟨hp, hq⟩ := shn0P_ok h
  obtain ⟨f, t, hv, e⟩ := shn0Row_spec (cos_row hT h.idx) (sq_turn _) h.bρ hp hq hY g1 g2 g3 h.bk
  refine ⟨f, ?_⟩
  rw [cosKerN, hv]
  refine faithful (e.trans (le_trans ?_ (half_ulp64 _)))
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

theorem sinCosNF_spec {T : D1Tab} (hT : ShTab T) {sinS cosS : Binary64 → Binary64}
    (hs : SinSpec64 sinS 0) (hc : Cos.CosSpec64 cosS 0) : SinCosSpec64 (sinCosNF T.ws sinS cosS) 0 := by
  refine ⟨shnSin_spec (shn0Ker_ok hT) hs, fun x hx => ?_, fun x hx => ?_⟩ <;> unfold sinCosNF <;> dsimp only <;>
    rcases shnF_or (lo := 0x3e50000000000000#64) (T0 := 997) rfl (by norm_num) (by norm_num) 0#32 (.inl rfl)
      (cosKerN T.ws) cosS x with h | ⟨h1, -, i, kf, rh, k, hin, h⟩
  · rw [h]; exact hc.1 x hx
  · rw [h, zpow_zero, one_mul]
    have e : ((k + ((0#32).toNat : ℤ) : ℤ) : ℝ) * Real.pi / 128 + (val x - k * Real.pi / 128) = val x := by
      simp
    have := cosKerN_ok hT hin
    rw [e] at this
    exact this (Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
  · rw [h]; exact hc.2 x hx
  · exact absurd h1 hx

end Mathri.Sin
