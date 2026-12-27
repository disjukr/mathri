/-
The shell of an interval version of one binary64 argument that runs in every rounding mode without FMA:

* where the condition `c` holds, a double-double `h + l` close to the value and `Mathri.F64.endsDD`, whose
  undecided inputs take `slow`;
* elsewhere `rest`: the tiny and the huge inputs, infinities and NaN.

`c`, `slow` and `rest` have no rounded operation (`Mathri.IR.Exp.noRnd`), so they are what they are in
round-to-nearest, and their proofs are those of the program in round-to-nearest.
-/
module

public import Mathri.F64.ExcIR
public import Mathri.F64.ModeEnds
public import Mathri.IR.LinMode
public import Mathri.IR.ModeIn
import Mathri.F64.EndsZ
import Mathri.F64.Word
import all Mathri.F64.ModeEnds

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR

/-- `x` in a program's context `[ax, ux, x]`: its word without the sign, its word, itself. -/
def env3 (x : Binary64) : Env [.u64, .u64, .f64] :=
  .cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))

/-- The slow path from a strict truncation `z` of the value: `z` and the next double away from zero. -/
def truncEndsIR {Γ : List Ty} (z : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "z is the result rounded toward zero, and not exact: the ends are z and the next double away \
      from zero.") <|
    .let_ "z" z (.let_ "e" (.bits64 (v# 0)) endsSIR)

/-- `endsSF` of a truncation. -/
def truncEnds (z : Binary64) : Binary64 × Binary64 :=
  endsSF z (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))

theorem truncEndsIR_eval {Γ : List Ty} (z : Exp Γ .f64) (ρ : Env Γ) {y : Binary64}
    (hz : z.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = y) :
    (truncEndsIR z).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((truncEnds y).1, (truncEnds y).2, ()) := by
  subst hz
  simp only [truncEndsIR, Exp.evalP, Env.get, endsSIR_eval, truncEnds]

/-- The context of the slow path: what `endsDDIR` computed, above `[ax, ux, x]`. -/
abbrev SlowCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]

/-! ## The usual condition and special values -/

/-- `lo ≤ |x| < 2^1024` on the words, `n = 0x7ff0000000000000 - lo`; in the context `[ax, ux, x]`. -/
def midIR (lo n : BitVec 64) : Exp [.u64, .u64, .f64] .bool :=
  .ult (.isub (v# 0) (.word lo)) (.word n)

theorem midIR_eval (T : Nat) (hT : T < 2047) (x : Binary64) :
    (midIR (BitVec.ofNat 64 (T * 2 ^ 52)) (BitVec.ofNat 64 ((2047 - T) * 2 ^ 52))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔
      T * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
  simp only [midIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [BitVec.toNat_sub, F64.word64_abs_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `(NaN, NaN)`, for the infinities and NaN, in the context `[ax, ux, x]`. -/
def nanEndsIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Infinity or NaN: both ends are NaN.") <|
    .flag .invalid (v# 2)
      (.tcons (.ofBits64 (.word (0x7ff8000000000000#64)))
        (.tcons (.ofBits64 (.word (0x7ff8000000000000#64))) .tnil))

/-- A list of exceptions rounds nothing. -/
theorem excIR_noRnd {Γ : List Ty} {sg : Exp (.u64 :: .u64 :: Γ) .u64} (hs : sg.noRnd = true)
    {d : Exp (.u64 :: .u64 :: Γ) .f64} (hd : d.noRnd = true) (l : List (ℕ × ℕ)) :
    (excIR sg l d).noRnd = true := by
  induction l with
  | nil => exact hd
  | cons p t ih => simp only [excIR, Exp.noRnd, hs, ih, Bool.and_self]

/-! ## The shell -/

/-- The program. -/
def inShellIR (title : String) (c : Exp [.u64, .u64, .f64] .bool)
    (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (wE : Nat) (slow : Exp SlowCtx (.tup [.f64, .f64]))
    (rest : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem title) <|
    .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect c true)
      (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) hl (endsDDIR wE slow)) rest))

/-- **The shell encloses in every mode**: on the inputs of `c`, by a double-double near the value and a slow
path that encloses; on the others, as `rest`. -/
theorem inShellIR_cases (m : Mode) {title : String} {c : Exp [.u64, .u64, .f64] .bool}
    {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} {wE : Nat} {slow : Exp SlowCtx (.tup [.f64, .f64])}
    {rest : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} (hc : c.noRnd = true)
    (hs : slow.noRnd = true) (hr : rest.noRnd = true) (name : String) (x : Binary64)
    {h l : Binary64} (hhl : hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = (h, l, ()))
    {S : Binary64 × Binary64} (hS : ∀ d ub lb w : Binary64,
      slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons d (.cons ub (.cons lb (.cons w (.cons l (.cons h (env3 x))))))) = (S.1, S.2, ())) :
    (⟨name, inShellIR title c hl wE slow rest⟩ : Fn1DI).runM m x =
      if c.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true then
        endsDD m (ExecFloat.Binary.ofNatBits wE) h l S
      else ((rest.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
        (rest.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) := by
  have key := endsDDIR_evalM m wE slow h l (env3 x) S fun d ub lb w => by
    rw [Exp.evalM_of_noRnd m _ _ hs]; exact hS d ub lb w
  unfold Fn1DI.runM inShellIR
  simp only [Exp.evalM, Env.get]
  change ((if c.evalM m _ (env3 x) = true then _ else rest.evalM m _ (env3 x)).1,
    (if c.evalM m _ (env3 x) = true then _ else rest.evalM m _ (env3 x)).2.1) = _
  rw [Exp.evalM_of_noRnd m _ _ hc, Exp.evalM_of_noRnd m _ _ hr]
  split_ifs
  · erw [hhl, key]
  · rfl

/-! ## For a slow path that reads `ub` -/

set_option exponentiation.threshold 1100

/-- The upper end of the rounding test is within `2^-50` of the value. -/
theorem NearDD.ub_near {m : Mode} {E h l : Binary64} {v e B : ℝ} (H : NearDD E h l v e B) :
    Fin64 (ubDD m (ExecFloat.Binary.mul h E m) h l) ∧
      |val (ubDD m (ExecFloat.Binary.mul h E m) h l) - v| ≤ 1 / 2 ^ 50 * |v| := by
  obtain ⟨hy0, he0, -, hBy, hη, -, hHhi⟩ := H.bounds
  obtain ⟨fw, ew, hHe⟩ := H.width m
  set w := ExecFloat.Binary.mul h E m
  unfold ubDD
  have bw : |val w| ≤ 1 / 2 ^ 52 * |v| := by
    have := abs_le_of_sub ew; linarith only [this, hHe, hy0]
  have big := big900
  have h2 := H.h2
  have small : |val l| + |val w| ≤ 2 ^ (1023 : ℤ) := by
    generalize (2 : ℝ) ^ (900 : ℤ) = T at h2 big
    linarith only [H.hl, bw, h2, big, hy0]
  obtain ⟨fb, vb⟩ := addM_spec m H.fl fw ((abs_add_le _ _).trans small)
  obtain ⟨f2, v2, r2⟩ := H.shift m fb vb bw
  set b := ExecFloat.Binary.add l w m
  refine ⟨f2, ?_⟩
  have er := roundAtM_err m (val h + val b)
  rw [← v2, u_eq] at er
  have ew2 : |val w| ≤ 1 / 2 ^ 53 * |v| + 1 / 2 ^ 79 * |v| := by
    have := abs_le_of_sub ew; linarith only [this, hHe]
  have d : |val h + val b - v| ≤ B * |v| + (1 / 2 ^ 53 * |v| + 1 / 2 ^ 79 * |v|) + 33 / 2 ^ 69 * |v| := by
    have e : val h + val b - v = (val h + val l - v) + val w + (val b - (val l + val w)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add H.hv ew2)) r2)
  have hs : |val h + val b| ≤ |v| + |val h + val b - v| := by
    have := abs_add_le v (val h + val b - v); rwa [add_sub_cancel] at this
  have t := abs_sub_le (val (ExecFloat.Binary.add h b m)) (val h + val b) v
  linarith only [t, er, d, hs, hBy, hη, hy0]

/-- `endsDDIR_evalM` for a slow path that depends on `ub`. -/
theorem endsDDIR_evalM_ub {Γ : List Ty} (m : Mode) (wE : Nat)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]))
    (h l : Binary64) (ρ : Env Γ) (s : Binary64 × Binary64)
    (hs : ∀ d lb : Binary64, slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d (.cons (ubDD m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m) h l)
        (.cons lb (.cons (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m)
          (.cons l (.cons h ρ)))))) = (s.1, s.2, ())) :
    (endsDDIR wE slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h ρ)) =
      ((endsDD m (ExecFloat.Binary.ofNatBits wE) h l s).1,
        (endsDD m (ExecFloat.Binary.ofNatBits wE) h l s).2, ()) := by
  unfold ubDD at hs
  have free : ∀ Γ' : List Ty, (endsSIR (Γ := Γ')).noRnd = true := fun _ => rfl
  simp only [endsDDIR, Exp.evalM, Env.get, hs, decide_eq_true_eq, Exp.evalM_of_noRnd m _ _ (free _),
    endsSIR_eval]
  unfold endsDD endsOKDD zivEq lbDD ubDD errDD
  dsimp only
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add h (ExecFloat.Binary.sub l
      (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m) m) m)) = BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add h (ExecFloat.Binary.add l
          (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m) m) m))
  · simp only [h1, true_and, ite_true]
    split_ifs <;> rfl
  · simp only [h1, false_and, ite_false, show (0#64).toNat = 0 from rfl, Nat.not_lt_zero]

/-- **`inShellIR_cases` for a slow path that reads `ub`**, which is within `2^-50` of the value
(`NearDD.ub_near`). The program is `inShellIR`, whose slow path has `[d, ub, lb, w, l, h, …]`. -/
theorem inShellIR_cases_ub (m : Mode) {title : String} {c : Exp [.u64, .u64, .f64] .bool}
    {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} {wE : Nat} {slow : Exp SlowCtx (.tup [.f64, .f64])}
    {rest : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} (hc : c.noRnd = true)
    (hs : slow.noRnd = true) (hr : rest.noRnd = true) (name : String) (x : Binary64)
    {h l : Binary64} (hhl : hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = (h, l, ()))
    {S : Binary64 × Binary64} (hS : ∀ d lb : Binary64,
      slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons d (.cons (ubDD m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m) h l)
          (.cons lb (.cons (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m)
            (.cons l (.cons h (env3 x))))))) = (S.1, S.2, ())) :
    (⟨name, inShellIR title c hl wE slow rest⟩ : Fn1DI).runM m x =
      if c.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true then
        endsDD m (ExecFloat.Binary.ofNatBits wE) h l S
      else ((rest.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
        (rest.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) := by
  have key := endsDDIR_evalM_ub m wE slow h l (env3 x) S fun d lb => by
    rw [Exp.evalM_of_noRnd m _ _ hs]; exact hS d lb
  unfold Fn1DI.runM inShellIR
  simp only [Exp.evalM, Env.get]
  change ((if c.evalM m _ (env3 x) = true then _ else rest.evalM m _ (env3 x)).1,
    (if c.evalM m _ (env3 x) = true then _ else rest.evalM m _ (env3 x)).2.1) = _
  rw [Exp.evalM_of_noRnd m _ _ hc, Exp.evalM_of_noRnd m _ _ hr]
  split_ifs
  · erw [hhl, key]
  · rfl

end Mathri.F64
