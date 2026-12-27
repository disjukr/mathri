/-
`mathri_lgammaf_cr` without FMA (docs/lgamma.md): the cells of `Mathri.Lgamma.F32.CR.Estrin` in every
rounding mode, each step of the schemes a product and a sum, and a cell's index that no mode changes:

    s = x + 1.5·2^19             a multiple of 1/16 within 1/16 of x, in any mode
    k = bits(s) - base,  i = (k + (s - M < x)) >> 1      the cell centred on (i - 19)/8, |h| ≤ 1/16
    q = (((i + 16 + ((i + 13) >> 3 & 1)) >> 3) - 4,  t = x - q              the pole next to x
    (float)(L - log v),   v = i < 24 ? |t| : 1

A word test comes first: `|x| ≥ 2^19` and NaN take no operation on floats, `x ≤ -2^23` is `+inf`
there. `lgmKer` is the model in the mode `m`; `lgmFn_runM`: the program runs it where `lgmIn` (the
smallest normal `|t|` up, but for the words `lgmHard`), else `g`.
-/
module

public import Mathri.Erf.EstrinM
public import Mathri.Lgamma.F32.CR.Estrin.Fn
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Tgamma FloatLib.Floats

/-! ## The model -/

/-- The word `w` as a binary32. -/
abbrev lgmW (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-- `M = 1.5·2^19`, and the word of `M - 38/16`. -/
def lgmM : BitVec 32 := 0x49400000#32
def lgmB : BitVec 32 := 0x493fffda#32

/-- `s = x + M`. -/
def lgmS (m : Mode) (x : Binary32) : Binary32 := ExecFloat.Binary.add x (lgmW lgmM) m

/-- The cell of `x`. -/
def lgmI (m : Mode) (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (lgmS m x)) - lgmB +
    if ExecFloat.Binary.sub (lgmS m x) (lgmW lgmM) m < x then 1#32 else 0#32) >>> 1

/-- The center `(i - 19)/8`. -/
def lgmC (m : Mode) (i : BitVec 32) : Binary32 :=
  ExecFloat.Binary.sub (lgmW (lgmB + (i + i))) (lgmW lgmM) m

/-- The integer nearest to `(i - 19)/8`, ties to even, plus `4`. -/
def lgmQn (i : BitVec 32) : BitVec 32 :=
  (i + 13#32 + 3#32 + (((i + 13#32) >>> 3) &&& 1#32)) >>> 3

/-- It as a binary32. -/
def lgmQ (m : Mode) (i : BitVec 32) : Binary32 :=
  ExecFloat.Binary.sub (lgmW (0x4b400000#32 + lgmQn i)) (lgmW 0x4b400004#32) m

/-- `x - n`. -/
def lgmT (m : Mode) (x : Binary32) : Binary32 := ExecFloat.Binary.sub x (lgmQ m (lgmI m x)) m

/-- The largest subnormal word: in a cell `|x - n|` is above it, so the logarithm takes it. -/
def lgmTm : BitVec 32 := 0x007fffff#32

/-- The word of `x`. -/
def lgmWd (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

/-- The listed tiny inputs that the cell's sum in binary64 does not decide in every mode: the
program of every input takes them. -/
def lgmHard (x : Binary32) : Prop :=
  lgmWd x = 0xb0d6f2ca#32 ∨ lgmWd x = 0xa77a8e47#32 ∨ lgmWd x = 0xb0e17820#32 ∨
    lgmWd x = 0x2ad345de#32 ∨ lgmWd x = 0xb2e0e260#32

instance (x : Binary32) : Decidable (lgmHard x) := by unfold lgmHard; infer_instance

/-- Whether `|t|` is above every subnormal, on its word. -/
def lgmNormal (t : Binary32) : Prop := lgmTm.toNat < (lgmWd t &&& 0x7fffffff#32).toNat

instance (t : Binary32) : Decidable (lgmNormal t) := by unfold lgmNormal; infer_instance

/-- Whether the cells run. -/
def lgmIn (m : Mode) (x : Binary32) : Prop :=
  (lgmI m x).toNat < 44 ∧ lgmNormal (lgmT m x) ∧ ¬ lgmHard x

instance (m : Mode) (x : Binary32) : Decidable (lgmIn m x) := by unfold lgmIn; infer_instance

/-- `h`. -/
def lgmH (m : Mode) (x : Binary32) : Binary64 :=
  extM m (ExecFloat.Binary.sub x (lgmC m (lgmI m x)) m)

/-- The argument of the logarithm. -/
def lgmV (m : Mode) (x : Binary32) : Binary32 :=
  if (lgmI m x).toNat < 24 then ExecFloat.Binary.abs (lgmT m x) else lgmW 0x3f800000#32

/-- `log v`'s `r`. -/
def lgmR (m : Mode) (U : List (BitVec 64)) (w : BitVec 32) : Binary64 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.mul (extM m (lgZ w)) (f64w (lgTab U w 0)) m)
    (f64w 0x3ff0000000000000) m

/-- `L - log v` in the mode `m`. -/
noncomputable def lgmOut (m : Mode) (U : List (BitVec 64)) (Q : List ℕ) (w : BitVec 32) (L : Binary64) : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.mul (-(ExecFloat.Binary.mul (lgmR m U w) (lgmR m U w) m))
      (lgQ.fltM m (lgmR m U w) Q) m)
    (ExecFloat.Binary.sub L
      (ExecFloat.Binary.add
        (ExecFloat.Binary.add
          (ExecFloat.Binary.mul
            (ExecFloat.Binary.sub
              (ExecFloat.Binary.ofNatBits
                (((lgfE w >>> 23).setWidth 64) + 0x4330000000000000#64).toNat : Binary64)
              (f64w 0x4330000000000100) m)
            (f64w wLN2) m)
          (f64w (lgTab U w 1)) m)
        (lgmR m U w) m) m) m

/-- The kernel. -/
noncomputable def lgmKer (m : Mode) (T U : List (BitVec 64)) (Q : List ℕ) (x : Binary32) : Binary64 :=
  lgmOut m U Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (lgmV m x)))
    (est12.fltM m (lgmH m x) (row16 T 12 (lgmI m x)))

/-! ## The program -/

/-- The scheme, in the context `[h, i, …]`. -/
def lgmEstIR {Γ : List Ty} (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Estrin's scheme: 12 coefficients of row i in h, for log |Gamma(x) * (x - n)|.") <|
  .let_ "row" (.shl (v# 1) 4) <|
  .let_ "h2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "h4" (.mul64 (v# 0) (v# 0)) <|
  -- [h4, h2, r, h, i, …]
  let c (n : ℕ) : Exp (.f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64 :=
    .ofBits64 (.table "" T (.iadd (v# 2) (.word (BitVec.ofNat 32 n))))
  let q (n : ℕ) : Exp (.f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64 :=
    .add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 3) (c (n + 3))) (c (n + 2))))
      (.add64 (.mul64 (v# 3) (c (n + 1))) (c n))
  .add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (q 8)) (q 4))) (q 0)

theorem lgmEstIR_evalM (T : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (h : Binary64) (i : BitVec 32) (ρ : Env Γ) :
    (lgmEstIR T).evalM m pool (.cons h (.cons i ρ)) = est12.fltM m h (row16 T 12 i) := by
  simp only [est12, Tr.quad, Tr.h4, Tr.h2, Tr.fltM, Nat.reduceAdd,
    row16_getD T i (show 0 < 12 by norm_num), row16_getD T i (show 1 < 12 by norm_num),
    row16_getD T i (show 2 < 12 by norm_num), row16_getD T i (show 3 < 12 by norm_num),
    row16_getD T i (show 4 < 12 by norm_num), row16_getD T i (show 5 < 12 by norm_num),
    row16_getD T i (show 6 < 12 by norm_num), row16_getD T i (show 7 < 12 by norm_num),
    row16_getD T i (show 8 < 12 by norm_num), row16_getD T i (show 9 < 12 by norm_num),
    row16_getD T i (show 10 < 12 by norm_num), row16_getD T i (show 11 < 12 by norm_num)]
  simp only [lgmEstIR, Exp.evalM, Env.get, Nat.reduceAdd, f64w]

/-- `L - log v`, in the context `[L, w, …]` with `w` the word of `v`. -/
def lgmOutIR {Γ : List Ty} (U : List (BitVec 64)) (Q : List ℕ) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "\nL - log v: write v = 2^k * z and take ic ~ 1/z from a table, r = z * ic - 1.") <|
  .note (.rem "Then log v = k * log 2 - log ic + log1p(r).") <|
  .let_ "e" (.iadd (v# 1) (.word 0x40ce0000#32)) <|
  .let_ "m" (.and (.shr (v# 0) 17) (.word 62#32)) <|
  .let_ "r" (.sub64 (.mul64
      (.ext (.ofBits (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x3f320000#32))))
      (.ofBits64 (.table "" U (.iadd (v# 0) (.word (BitVec.ofNat 32 0))))))
    (.f64 0x3ff0000000000000)) <|
  .let_ "r2" (.mul64 (v# 0) (v# 0)) <|
  -- [r2, r, m, e, L, w, …]
  let c (n : ℕ) : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .f64 :: .u32 :: Γ) .f64 := .f64 (Q.getD n 0)
  .note (.rem "Subtract log1p(r) = r - r^2 * q(r), q of degree 5.") <|
  .add64 (.mul64 (.neg64 (v# 0))
      (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 1) (c 5)) (c 4)))
          (.add64 (.mul64 (v# 1) (c 3)) (c 2))))
        (.add64 (.mul64 (v# 1) (c 1)) (c 0))))
    (.sub64 (v# 4) (.add64 (.add64 (.mul64
      (.sub64 (.ofBits64 (.iadd (.zext (.shr (v# 3) 23)) (.word 0x4330000000000000#64)))
        (.f64 0x4330000000000100)) (.f64 wLN2))
      (.ofBits64 (.table "" U (.iadd (v# 2) (.word (BitVec.ofNat 32 1)))))) (v# 1)))

theorem lgmOutIR_evalM (U : List (BitVec 64)) (Q : List ℕ) (m : Mode) (pool : Nat → Binary32)
    {Γ : List Ty} (L : Binary64) (w : BitVec 32) (ρ : Env Γ) :
    (lgmOutIR U Q).evalM m pool (.cons L (.cons w ρ)) = lgmOut m U Q w L := by
  simp only [lgmOutIR, lgmOut, lgmR, lgZ, lgTab, lgIx, lgfE, lgQ, Tr.h2, Tr.fltM, Exp.evalM, Env.get,
    f64w, extM]

/-- The fast path, in the context `[t, i, x]`. -/
def lgmFast (T U : List (BitVec 64)) (Q : List ℕ) : Exp [.f32, .u32, .f32] .f32 :=
  .note (.rem "v = |t| next to a pole (cells i < 24, t = x - n), else 1.") <|
  .let_ "w" (.bits (.ite (.ult (v# 1) (.word 24#32)) (.abs (v# 0))
    (.ofBits (.word 0x3f800000#32)))) <|
  -- [w, t, i, x]
  .note (.rem "h = x - (i - 19)/8 is the offset in the cell.") <|
  .let_ "L" (.let_ "c" (.sub (.ofBits (.iadd (.word lgmB) (.iadd (v# 2) (v# 2)))) (.ofBits (.word lgmM)))
    (.let_ "i" (v# 3) (.let_ "h" (.ext (.sub (v# 5) (v# 1))) (lgmEstIR T)))) <|
  .rnd (lgmOutIR U Q)

theorem lgmFast_evalM (T U : List (BitVec 64)) (Q : List ℕ) (m : Mode) (pool : Nat → Binary32)
    (t x : Binary32) (i : BitVec 32) :
    (lgmFast T U Q).evalM m pool (.cons t (.cons i (.cons x .nil))) =
      rndM m (lgmOut m U Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
          (if i.toNat < 24 then ExecFloat.Binary.abs t else lgmW 0x3f800000#32)))
        (est12.fltM m (extM m (ExecFloat.Binary.sub x (lgmC m i) m)) (row16 T 12 i))) := by
  simp only [lgmFast, Exp.evalM, Env.get, lgmEstIR_evalM, lgmOutIR_evalM, decide_eq_true_eq, rndM, extM,
    lgmC]
  rfl

/-- Whether `|x| ≥ 2^19` or `x` is a NaN, on its word. -/
def lgmBig (x : Binary32) : Prop :=
  (0x48ffffff#32 : BitVec 32).toNat <
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat

instance (x : Binary32) : Decidable (lgmBig x) := by unfold lgmBig; infer_instance

/-- Whether `x` is finite and at most `-2^23`, so a negative integer. -/
def lgmPole (x : Binary32) : Prop := (lgmWd x - 0xcb000000#32).toNat < (0x34800000#32 : BitVec 32).toNat

instance (x : Binary32) : Decidable (lgmPole x) := by unfold lgmPole; infer_instance

/-- Whether the word `v# 0` is `w`, as a word, else `e`. -/
def lgmEqW {Γ : List Ty} (w : BitVec 32) (e : Exp Γ .u32) (x : Exp Γ .u32) : Exp Γ .u32 :=
  .ite (.eq x (.word w)) (.word 1#32) e

/-- The program's body. Huge inputs and NaNs take the cold path before any operation on floats: in C
the comparison would raise invalid on a NaN, and `(x + M) - M` can overflow. -/
def lgmBody (fast : Exp [.f32, .u32, .f32] .f32) (cold : String) (g : Exp [.f32] .f32) :
    Exp [.f32] .f32 :=
  .note (.rem "|x| >= 2^19 or NaN: no cell, and the operations below could raise flags.") <|
  .ite (.expect (.ult (.word 0x48ffffff#32) (.and (.bits (v# 0)) (.word 0x7fffffff#32))) false)
    (.ite (.ult (.isub (.bits (v# 0)) (.word 0xcb000000#32)) (.word 0x34800000#32))
      (.note (.rem "x <= -2^23 is a negative integer, a pole.") <|
      .flag .divByZero (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32)))
      (.call (ps := [.f32]) (params := ["x"]) cold .cold g (.tcons (v# 0) .tnil))) <|
  .note (.rem "s = x + 1.5*2^19 is a multiple of 1/16 within 1/16 of x, in any rounding mode.") <|
  .let_ "s" (.add (v# 0) (.ofBits (.word lgmM))) <|
  .note (.rem "i: the cell of width 1/8 centred on (i - 19)/8 that holds x.") <|
  .let_ "i" (.shr (.iadd (.isub (.bits (v# 0)) (.word lgmB))
    (.ite (.lt (.sub (v# 0) (.ofBits (.word lgmM))) (v# 1)) (.word 1#32) (.word 0#32))) 1) <|
  -- [i, s, x]
  .ite (.expect (.ult (v# 0) (.word 44#32)) true)
    (.note (.rem "n = (i - 19)/8 rounded to an integer, ties to even; t = x - n.") <|
    .let_ "qn" (.shr (.iadd (.iadd (.iadd (v# 0) (.word 13#32)) (.word 3#32))
      (.and (.shr (.iadd (v# 0) (.word 13#32)) 3) (.word 1#32))) 3) <|
    .let_ "t" (.sub (v# 3) (.sub (.ofBits (.iadd (.word 0x4b400000#32) (v# 0)))
      (.ofBits (.word 0x4b400004#32)))) <|
    -- [t, qn, i, s, x]
    .note (.rem "A few listed tiny inputs need the program of every input.") <|
    .let_ "w" (.bits (v# 4)) <|
    .let_ "hard" (lgmEqW 0xb0d6f2ca#32 (lgmEqW 0xa77a8e47#32 (lgmEqW 0xb0e17820#32
      (lgmEqW 0x2ad345de#32 (lgmEqW 0xb2e0e260#32 (.word 0#32) (v# 0)) (v# 0)) (v# 0)) (v# 0))
      (v# 0)) <|
    -- [hard, w, t, qn, i, s, x]
    .ite (.expect (.ult (.ite (.ult (.word lgmTm) (.and (.bits (v# 2)) (.word 0x7fffffff#32))) (v# 0)
        (.word 1#32))
        (.word 1#32)) true)
      (.call (ps := [.f32, .u32, .f32]) (params := ["x", "i", "t"]) "lgammaf_cr_cells" .hot
        fast (.tcons (v# 6) (.tcons (v# 4) (.tcons (v# 2) .tnil))))
      (.call (ps := [.f32]) (params := ["x"]) cold .cold g (.tcons (v# 6) .tnil)))
    (.call (ps := [.f32]) (params := ["x"]) cold .cold g (.tcons (v# 2) .tnil))

/-- The program: the cells where `lgmIn` and `|x| < 2^19`, else `g`. -/
def lgmFn (T U : List (BitVec 64)) (Q : List ℕ) (cold : String) (g : Fn1) (name : String) : Fn1 :=
  ⟨name, lgmBody (lgmFast T U Q) cold g.body⟩

private theorem lgmHard_eq (x : Binary32) :
    (if lgmWd x = 0xb0d6f2ca#32 then (1#32 : BitVec 32) else if lgmWd x = 0xa77a8e47#32 then 1#32
      else if lgmWd x = 0xb0e17820#32 then 1#32 else if lgmWd x = 0x2ad345de#32 then 1#32
      else if lgmWd x = 0xb2e0e260#32 then 1#32 else 0#32) =
      if lgmHard x then 1#32 else 0#32 := by
  unfold lgmHard
  split_ifs <;> first | rfl | (exfalso; tauto)

private theorem lgmBody_evalM (fast : Exp [.f32, .u32, .f32] .f32) (cold : String)
    (g : Exp [.f32] .f32) (m : Mode) (pool : Nat → Binary32) (x : Binary32) :
    (lgmBody fast cold g).evalM m pool (.cons x .nil) =
      if lgmBig x then
        if lgmPole x then ExecFloat.Binary.ofNatBits (0x7f800000#32 : BitVec 32).toNat
        else g.evalM m pool (.cons x .nil)
      else if (lgmI m x).toNat < 44 then
        if lgmNormal (lgmT m x) ∧ ¬ lgmHard x then
          fast.evalM m pool (.cons (lgmT m x) (.cons (lgmI m x) (.cons x .nil)))
        else g.evalM m pool (.cons x .nil)
      else g.evalM m pool (.cons x .nil) := by
  have h44 : (44#32 : BitVec 32).toNat = 44 := rfl
  have h1 : ∀ (p : Prop) [Decidable p] (b : Prop) [Decidable b],
      ((if p then (if b then (1#32 : BitVec 32) else 0#32) else 1#32).toNat < (1#32 : BitVec 32).toNat) ↔
        (p ∧ ¬ b) := fun p _ b _ => by
    by_cases hp : p <;> by_cases hb : b <;> simp [hp, hb]
  simp only [lgmBody, lgmEqW, Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, lgmT, lgmQ, lgmQn,
    lgmI, lgmS, lgmW, h44, lgmBig, lgmPole, lgmNormal]
  simp only [← lgmWd.eq_1, lgmHard_eq, h1]
  rfl

/-- **The program** in every mode. -/
theorem lgmFn_runM (T U : List (BitVec 64)) (Q : List ℕ) (cold : String) (g : Fn1) (name : String)
    (m : Mode) (x : Binary32) :
    (lgmFn T U Q cold g name).runM m x =
      if lgmPole x then ExecFloat.Binary.ofNatBits (0x7f800000#32 : BitVec 32).toNat
      else if lgmIn m x ∧ ¬ lgmBig x then rndM m (lgmKer m T U Q x) else g.runM m x := by
  unfold lgmFn Fn1.runM
  simp only
  rw [lgmBody_evalM, lgmFast_evalM]
  have pb : lgmPole x → lgmBig x := fun h => by
    unfold lgmPole at h; unfold lgmBig
    have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = lgmWd x := rfl
    rw [e]
    generalize lgmWd x = w at h ⊢
    have hw := w.isLt
    rw [BitVec.toNat_and]
    have e7 : w.toNat &&& (0x7fffffff#32 : BitVec 32).toNat = w.toNat % 2 ^ 31 :=
      Nat.and_two_pow_sub_one_eq_mod w.toNat 31
    have a : (0xcb000000#32 : BitVec 32).toNat = 0xcb000000 := rfl
    have b : (0x34800000#32 : BitVec 32).toNat = 0x34800000 := rfl
    have c : (0x48ffffff#32 : BitVec 32).toNat = 0x48ffffff := rfl
    rw [BitVec.toNat_sub, a, b] at h
    rw [e7, c]; omega
  by_cases hp : lgmPole x
  · rw [ite_eq_left (pb hp), ite_eq_left hp, ite_eq_left hp]
  have off : ∀ a b : Binary32, (if lgmPole x then a else b) = b := fun a b => ite_eq_right hp
  simp only [off]
  by_cases h0 : lgmBig x
  · rw [ite_eq_left h0, ite_eq_right (c := lgmIn m x ∧ ¬ lgmBig x) fun h => h.2 h0]
  rw [ite_eq_right h0]
  unfold lgmIn lgmKer lgmV lgmH
  by_cases h1 : (lgmI m x).toNat < 44
  · by_cases h2 : lgmNormal (lgmT m x) ∧ ¬ lgmHard x
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (c := _ ∧ _) ⟨⟨h1, h2⟩, h0⟩]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (c := _ ∧ _) fun h => h2 h.1.2]
  · rw [ite_eq_right h1, ite_eq_right (c := _ ∧ _) fun h => h1 h.1.1]

end Mathri.Lgamma
