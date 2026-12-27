/-
Straight-line binary64 kernels (`Mathri.IR.SL`) in any rounding mode: `SL.runM m`, the values of the
operations when each rounds in `m`, `SL.compile_evalM`, that the program computes them, and
`SL.absRunM`, bounds that hold in every mode (`absRunM_good`).

The bounds are those of `Mathri.IR.SL.Bound` but for two things:

* a rounding moves a value by up to an ulp, not half of one (`AV.deltaM`);
* the second value of `Op.sum2`, `RM(b - RM(s - a))`, is not the exact error of the sum: `s - a` is exact,
  as in round-to-nearest, but the error itself need not be a binary64, and is rounded once.

The error of `Op.prod2` stays exact. The ideals (`SL.irunM`) are those of `irun` on the values of `runM`.
-/
module

public import Mathri.IR.SL.Bound
public import Mathri.IR.Mode
import Mathri.IR.SL.Exact
import Mathri.IR.SL.Sound
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
public import Mathri.F64.TwoProdM
import Mathri.F64.Err

@[expose] public section

namespace Mathri.IR.SL

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000

/-! ## The values -/

/-- The values of an operation in the mode `m`, the latest first. -/
def Op.evalM (m : Mode) : Op → List Binary64 → List Binary64
  | .mul a b, xs => [ExecFloat.Binary.mul (a.get xs) (b.get xs) m]
  | .add a b, xs => [ExecFloat.Binary.add (a.get xs) (b.get xs) m]
  | .sub a b, xs => [ExecFloat.Binary.sub (a.get xs) (b.get xs) m]
  | .fma a b c, xs => [ExecFloat.Binary.fma (a.get xs) (b.get xs) (c.get xs) m]
  | .div a b, xs => [ExecFloat.Binary.div (a.get xs) (b.get xs) m]
  | .sum2 a b, xs =>
    [ExecFloat.Binary.sub (b.get xs)
        (ExecFloat.Binary.sub (ExecFloat.Binary.add (a.get xs) (b.get xs) m) (a.get xs) m) m,
      ExecFloat.Binary.add (a.get xs) (b.get xs) m]
  | .prod2 a b, xs =>
    [ExecFloat.Binary.fma (a.get xs) (b.get xs) (-(ExecFloat.Binary.mul (a.get xs) (b.get xs) m)) m,
      ExecFloat.Binary.mul (a.get xs) (b.get xs) m]
  | .dek2 a b, xs =>
    [dkPM m (a.get xs) (b.get xs) (ExecFloat.Binary.mul (a.get xs) (b.get xs) m),
      ExecFloat.Binary.mul (a.get xs) (b.get xs) m]

/-- The values after the operations in the mode `m`, the latest first. -/
def runM (m : Mode) : List Op → List Binary64 → List Binary64
  | [], xs => xs
  | o :: os, xs => runM m os (o.evalM m xs ++ xs)

/-! ## The program -/

/-- The environment after an operation in the mode `m`. -/
def Op.envM {Γ : List Ty} (m : Mode) (n : Nat) (ρ : Env (Ctx Γ n)) :
    (o : Op) → Env (Ctx Γ (bump o.outs n))
  | .mul a b => .cons (ExecFloat.Binary.mul (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ
  | .add a b => .cons (ExecFloat.Binary.add (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ
  | .sub a b => .cons (ExecFloat.Binary.sub (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ
  | .fma a b c => .cons (ExecFloat.Binary.fma (a.get (vals n ρ)) (b.get (vals n ρ)) (c.get (vals n ρ)) m) ρ
  | .div a b => .cons (ExecFloat.Binary.div (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ
  | .sum2 a b => .cons (ExecFloat.Binary.sub (b.get (vals n ρ)) (ExecFloat.Binary.sub
        (ExecFloat.Binary.add (a.get (vals n ρ)) (b.get (vals n ρ)) m) (a.get (vals n ρ)) m) m)
      (.cons (ExecFloat.Binary.add (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ)
  | .prod2 a b => .cons (ExecFloat.Binary.fma (a.get (vals n ρ)) (b.get (vals n ρ))
        (-(ExecFloat.Binary.mul (a.get (vals n ρ)) (b.get (vals n ρ)) m)) m)
      (.cons (ExecFloat.Binary.mul (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ)
  | .dek2 a b => .cons (dkPM m (a.get (vals n ρ)) (b.get (vals n ρ))
        (ExecFloat.Binary.mul (a.get (vals n ρ)) (b.get (vals n ρ)) m))
      (.cons (ExecFloat.Binary.mul (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ)

/-- The environment after the operations in the mode `m`. -/
def runEnvM {Γ : List Ty} (m : Mode) : (os : List Op) → (n : Nat) → Env (Ctx Γ n) →
    Env (Ctx Γ (after os n))
  | [], _, ρ => ρ
  | o :: os, n, ρ => runEnvM m os (bump o.outs n) (o.envM m n ρ)

private theorem varAt_getM {Γ : List Ty} : ∀ (n i : Nat) (ρ : Env (Ctx Γ n)),
    (match varIR.varAt (Γ := Γ) n i with
      | some x => ρ.get x
      | none => word 0) = (vals n ρ).getD i (word 0)
  | 0, _, _ => rfl
  | _ + 1, 0, .cons _ _ => rfl
  | n + 1, i + 1, .cons x ρ => by
    have h := varAt_getM n i ρ
    simp only [varIR.varAt, vals, List.getD_cons_succ]
    rw [← h]
    cases varIR.varAt (Γ := Γ) n i <;> rfl

theorem varIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (n i : Nat)
    (ρ : Env (Ctx Γ n)) : (varIR n i).evalM m pool ρ = (vals n ρ).getD i (word 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [← varAt_getM]
    simp only [varIR]
    cases varIR.varAt (Γ := Γ) (n + 1) i <;> rfl

private theorem Arg.ir_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (n : Nat) (a : Arg)
    (ρ : Env (Ctx Γ n)) : (a.ir n).evalM m pool ρ = a.get (vals n ρ) := by
  cases a with
  | v i => exact varIR_evalM m pool n i ρ
  | n i => simp only [Arg.ir, Exp.evalM, varIR_evalM, Arg.get]
  | c w => rfl

private theorem Arg.up_getM (a : Arg) (x : Binary64) (xs : List Binary64) :
    a.up.get (x :: xs) = a.get xs := by
  cases a <;> rfl

private theorem Arg.up_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (n : Nat) (a : Arg)
    (ρ : Env (Ctx Γ n)) (x : Binary64) :
    (a.up.ir (n + 1)).evalM m pool (Env.cons x ρ : Env (Ctx Γ (n + 1))) = a.get (vals n ρ) :=
  (Arg.ir_evalM m pool (n + 1) a.up (Env.cons x ρ : Env (Ctx Γ (n + 1)))).trans (a.up_getM x _)

private theorem Op.ir_evalM {Γ : List Ty} {t : Ty} (m : Mode) (pool : Nat → Binary32) (n : Nat)
    (o : Op) (k : Exp (Ctx Γ (bump o.outs n)) t) (ρ : Env (Ctx Γ n)) :
    (o.ir n k).evalM m pool ρ = k.evalM m pool (o.envM m n ρ) := by
  cases o with
  | sum2 a b =>
    simp only [Op.ir, Exp.evalM, Arg.ir_evalM, Op.envM]
    exact congrArg₂ (fun p q : Binary64 => k.evalM m pool
      (.cons (ExecFloat.Binary.sub p (ExecFloat.Binary.sub
          (ExecFloat.Binary.add (a.get (vals n ρ)) (b.get (vals n ρ)) m) q m) m)
        (.cons (ExecFloat.Binary.add (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ)))
      (b.up_evalM m pool n ρ _) (a.up_evalM m pool n ρ _)
  | prod2 a b =>
    simp only [Op.ir, Exp.evalM, Arg.ir_evalM, Op.envM]
    exact congrArg₂ (fun p q : Binary64 => k.evalM m pool
      (.cons (ExecFloat.Binary.fma p q
          (-(ExecFloat.Binary.mul (a.get (vals n ρ)) (b.get (vals n ρ)) m)) m)
        (.cons (ExecFloat.Binary.mul (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ)))
      (a.up_evalM m pool n ρ _) (b.up_evalM m pool n ρ _)
  | dek2 a b =>
    simp only [Op.ir, Exp.evalM, Arg.ir_evalM, Op.envM]
    refine congrArg (fun z : Binary64 => k.evalM m pool
      (.cons z (.cons (ExecFloat.Binary.mul (a.get (vals n ρ)) (b.get (vals n ρ)) m) ρ))) ?_
    refine (dkPCall_evalM m _ _ _ pool _).trans ?_
    exact congrArg₂ (fun p q : Binary64 =>
        dkPM m p q (ExecFloat.Binary.mul (a.get (vals n ρ)) (b.get (vals n ρ)) m))
      (a.up_evalM m pool n ρ _) (b.up_evalM m pool n ρ _)
  | _ => simp only [Op.ir, Exp.evalM, Arg.ir_evalM, Op.envM]; rfl

/-- **The program computes in the mode `m` what `runM m` computes.** -/
theorem compile_evalM {Γ : List Ty} {t : Ty} (m : Mode) (pool : Nat → Binary32) :
    ∀ (os : List Op) (n : Nat) (body : Exp (Ctx Γ (after os n)) t) (ρ : Env (Ctx Γ n)),
      (compile os n body).evalM m pool ρ = body.evalM m pool (runEnvM m os n ρ)
  | [], _, _, _ => rfl
  | o :: os, n, body, ρ => by
    simp only [compile, Op.ir_evalM, runEnvM]
    exact compile_evalM m pool os (bump o.outs n) body _

private theorem Op.vals_envM {Γ : List Ty} (m : Mode) (n : Nat) (ρ : Env (Ctx Γ n)) (o : Op) :
    vals (bump o.outs n) (o.envM m n ρ) = o.evalM m (vals n ρ) ++ vals n ρ := by
  cases o <;> rfl

theorem vals_runEnvM {Γ : List Ty} (m : Mode) : ∀ (os : List Op) (n : Nat) (ρ : Env (Ctx Γ n)),
    vals (after os n) (runEnvM m os n ρ) = runM m os (vals n ρ)
  | [], _, _ => rfl
  | o :: os, n, ρ => by
    simp only [after, runEnvM, runM]
    rw [vals_runEnvM m os _ _, Op.vals_envM]

/-- The variable `i` after the operations in the mode `m`. -/
theorem varIR_runM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (os : List Op) (n i : Nat)
    (ρ : Env (Ctx Γ n)) :
    (varIR (after os n) i).evalM m pool (runEnvM m os n ρ) =
      (runM m os (vals n ρ)).getD i (word 0) := by
  rw [varIR_evalM, vals_runEnvM]

/-! ## The ideals and the bounds -/

/-- The ideals of the values of an operation in the mode `m`, the latest first. -/
noncomputable def Op.idealM (m : Mode) : Op → List Binary64 → List ℝ → List ℝ
  | .sum2 a b, xs, Xs =>
    [a.ideal Xs + b.ideal Xs - val (ExecFloat.Binary.add (a.get xs) (b.get xs) m),
      val (ExecFloat.Binary.add (a.get xs) (b.get xs) m)]
  | .prod2 a b, xs, Xs =>
    [a.ideal Xs * b.ideal Xs - val (ExecFloat.Binary.mul (a.get xs) (b.get xs) m),
      val (ExecFloat.Binary.mul (a.get xs) (b.get xs) m)]
  | .dek2 a b, xs, Xs =>
    [a.ideal Xs * b.ideal Xs - val (ExecFloat.Binary.mul (a.get xs) (b.get xs) m),
      val (ExecFloat.Binary.mul (a.get xs) (b.get xs) m)]
  | .mul a b, _, Xs => [a.ideal Xs * b.ideal Xs]
  | .add a b, _, Xs => [a.ideal Xs + b.ideal Xs]
  | .sub a b, _, Xs => [a.ideal Xs - b.ideal Xs]
  | .fma a b c, _, Xs => [a.ideal Xs * b.ideal Xs + c.ideal Xs]
  | .div a b, _, Xs => [a.ideal Xs / b.ideal Xs]

/-- The ideals after the operations in the mode `m`, the latest first. -/
noncomputable def irunM (m : Mode) : List Op → List Binary64 → List ℝ → List ℝ
  | [], _, Xs => Xs
  | o :: os, xs, Xs => irunM m os (o.evalM m xs ++ xs) (o.idealM m xs Xs ++ Xs)

/-- What rounding in any mode adds to the error. -/
def AV.deltaM (a : AV) : Nat :=
  if a.p = 0 then (2 ^ Nat.log2 (a.m + a.e)) >>> 52 + 2 else (a.m + a.e) >>> 52 + 3

/-- The bounds of a value rounded in any mode from those of the real that is rounded. -/
def AV.rndM (c : Cfg) (a : AV) : Option AV :=
  if a.zero ∨ (a.g < 1074 ∧ ((a.lower c 0).m + (a.lower c 0).e) <<< a.g ≤ 2 ^ 309) then
    some { a with g := min a.g 1074 }
  else if a.m + a.e ≤ 2 ^ 1200 ∧ 256 + c.L * a.p ≤ 900 then
    some { a with e := a.e + a.deltaM, g := min a.g 1074 }
  else none

/-- The bounds of the values of an operation in any mode, the latest first. -/
def Op.avM (c : Cfg) (as : List AV) : Op → Option (List AV)
  | .mul a b => do return [← ((← a.av as).mulX (← b.av as)).rndM c]
  | .add a b | .sub a b => do return [← ((← a.av as).addX c (← b.av as)).rndM c]
  | .fma x y z => do return [← (((← x.av as).mulX (← y.av as)).addX c (← z.av as)).rndM c]
  | .div a b => do return [← (← (← a.av as).divX (← b.av as)).rndM c]
  | .sum2 x y => do
    let a ← x.av as
    let b ← y.av as
    let a' := a.lower c (a.com b)
    let b' := b.lower c (a.com b)
    let s := a.addX c b
    let r ← s.rndM c
    let t ← (AV.mk r.e 0 s.e s.p r.g).rndM c
    if (a.zero ∨ b.zero ∨ b'.m + b'.e + a'.e + 1 ≤ a'.l) ∧ a'.m + a'.e + b'.m + b'.e ≤ 2 ^ 1200 ∧
      256 + c.L * a.com b ≤ 900 then
      some [t, { m := s.m + r.e, l := s.l - r.e, e := 0, p := s.p, g := r.g }] else none
  | .prod2 x y => do
    let a ← x.av as
    let b ← y.av as
    let r ← (a.mulX b).rndM c
    if (a.mulX b).m + (a.mulX b).e ≤ 2 ^ 1200 ∧ (a.zero ∨ b.zero ∨ a.low c + b.low c ≤ 900) then
      some ((a.mulX b).split r) else none
  | .dek2 x y => do
    let a ← x.av as
    let b ← y.av as
    let r ← (a.mulX b).rndM c
    if a.dekOK c ∧ b.dekOK c then some ((a.mulX b).split r) else none

/-- The bounds after the operations in any mode, the latest first. -/
def absRunM (c : Cfg) : List Op → List AV → Option (List AV)
  | [], as => some as
  | o :: os, as => do absRunM c os ((← o.avM c as) ++ as)

/-! ## Rounding -/

section

variable {c : Cfg} {ρ : ℝ} {a b r : AV} {z w Z W : ℝ} (m : Mode)

/-- A multiple of `2^-g` rounded in any mode is a multiple of `2^-g`. -/
private theorem rnM_grid {z : ℝ} {g : Nat} (hg : g < 1074) (h : ∃ k : ℤ, z * 2 ^ g = k) :
    ∃ k : ℤ, Model.roundAt fmt z m * 2 ^ g = k := by
  obtain ⟨k, hk⟩ := h
  have hg0 : (0 : ℝ) < 2 ^ g := by positivity
  have hz : z = k * 2 ^ (-(g : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, eq_div_iff hg0.ne', hk]
  by_cases hk' : |k| < 2 ^ 53
  · exact ⟨k, by rw [roundAtM_of_onGrid m (hz ▸ onGrid_of_int k _ hk' (by omega)), hk]⟩
  · -- the exponent of `z`'s rounding is above `-g`
    push Not at hk'
    have h1 : (2 : ℝ) ^ (53 : ℤ) ≤ |z| * 2 ^ g := by
      rw [← abs_of_pos hg0, ← abs_mul, hk, ← Int.cast_abs]; exact_mod_cast hk'
    have h2 := abs_lt_bpow_magnitude binaryRadix z
    rw [bpow_two] at h2
    have h3 : (2 : ℝ) ^ (53 : ℤ) < 2 ^ (magnitude binaryRadix z + g) := by
      rw [zpow_add₀ (by norm_num), zpow_natCast]
      exact h1.trans_lt (mul_lt_mul_of_pos_right h2 hg0)
    have h4 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    have h5 : magnitude binaryRadix z - 53 ≤ cexp binaryRadix (Model.fexpOf fmt) z := by
      unfold cexp Model.fexpOf fltExp
      rw [fmt_minSub, fmt_frac]; push_cast; exact le_max_left _ _
    rw [Model.roundAt_eq_round]
    unfold Formats.Flocq.round FloatLib.Floats.Formats.Flocq.toReal
    simp only
    set e := cexp binaryRadix (Model.fexpOf fmt) z
    rw [bpow_two]
    generalize roundingFunction m (scaledMantissa binaryRadix (Model.fexpOf fmt) z) = N
    refine ⟨N * 2 ^ (e + g).toNat, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) g, ← zpow_natCast (2 : ℝ) (e + g).toNat,
      ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]

/-- A real below `2^(k-255)` moves by at most `2^(k-52)` units. -/
private theorem rnM_abs {z : ℝ} {k : Nat} (h : |z| * S < 2 ^ (k + 1)) :
    |Model.roundAt fmt z m - z| * S ≤ 2 ^ ((k : ℤ) - 52) + 1 := by
  have hS := S_pos
  have p0 := two_zpow_pos ((k : ℤ) - 52)
  rcases eq_or_ne z 0 with h0 | h0
  · rw [h0, roundAtM_of_onGrid m onGrid_zero, sub_zero, abs_zero, zero_mul]; linarith only [p0]
  obtain ⟨E, h1, h2⟩ := exists_binade h0
  have hE : E ≤ (k : ℤ) - 256 := by
    have h3 : (2 : ℝ) ^ (E + 256) < 2 ^ ((k : ℤ) + 1) := by
      rw [zpow_add₀ (by norm_num), ← S_zpow]
      refine (mul_le_mul_of_nonneg_right h1 hS.le).trans_lt ?_
      exact_mod_cast h
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega
  by_cases hE' : -1021 ≤ E
  · -- between two neighbouring multiples of `2^(E-52)`
    have hG := two_zpow_pos (E - 52)
    set G : ℝ := 2 ^ (E - 52) with hGd
    set n := ⌊z / G⌋
    have n1 : (n : ℝ) * G ≤ z := (le_div_iff₀ hG).1 (Int.floor_le _)
    have n2 : z ≤ ((n + 1 : ℤ) : ℝ) * G := by
      push_cast; exact (div_le_iff₀ hG).1 (Int.lt_floor_add_one _).le
    have hEG : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * G := by
      rw [hGd, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    have b := abs_lt.1 h2
    rw [hEG] at b
    have n3 : -(2 ^ 53 : ℤ) ≤ n := Int.le_floor.2 (by
      rw [le_div_iff₀ hG]; push_cast; linarith only [b.1])
    have n4 : n < 2 ^ 53 := Int.floor_lt.2 (by rw [div_lt_iff₀ hG]; push_cast; linarith only [b.2])
    have g1 := onGrid_of_int_le n (E - 52) (abs_le.2 ⟨n3, n4.le⟩) (by omega)
    have g2 := onGrid_of_int_le (n + 1) (E - 52) (abs_le.2 ⟨by omega, by omega⟩) (by omega)
    obtain ⟨r1, r2⟩ := roundAtM_between m g1 g2 n1 n2
    have h3 : |Model.roundAt fmt z m - z| ≤ G := by
      push_cast at n2 r2
      rw [abs_le]; constructor <;> linarith only [n1, n2, r1, r2]
    have h4 := mul_le_mul_of_nonneg_right h3 hS.le
    have h5 : G * S ≤ 2 ^ ((k : ℤ) - 52) := by
      rw [hGd, S_zpow, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [h4, h5]
  · have h3 := roundAtM_err m z
    have h4 : |z| ≤ 2 ^ (-1021 : ℤ) :=
      h2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have h5 : |Model.roundAt fmt z m - z| ≤ 2 ^ (-256 : ℤ) := by
      have a1 : 2 * u * |z| ≤ 2 ^ (-1021 : ℤ) := by
        have : 2 * u ≤ 1 := by rw [u_eq]; norm_num
        exact (mul_le_of_le_one_left (abs_nonneg z) this).trans h4
      have a2 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-258 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have a3 : η ≤ 2 ^ (-258 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have a4 : (2 : ℝ) ^ (-256 : ℤ) = 4 * 2 ^ (-258 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
      have := two_zpow_pos (-258)
      linarith only [h3, a1, a2, a3, a4, this]
    have h6 := mul_le_mul_of_nonneg_right h5 hS.le
    rw [S_zpow, ← zpow_add₀ (by norm_num), show (-256 : ℤ) + 256 = 0 by norm_num, zpow_zero,
      ← S_zpow] at h6
    linarith only [h6, p0]

private theorem deltaM_spec (ok : c.Ok ρ) (h : a.Holds ρ z Z) (hL : 256 + c.L * a.p ≤ 900) :
    |Model.roundAt fmt z m - z| * S ≤ a.deltaM * ρ ^ a.p := by
  have hS := S_pos
  have hv := h.val_le
  unfold AV.deltaM
  split_ifs with hp
  · rw [hp, pow_zero, mul_one] at hv ⊢
    have h3 : |z| * S < 2 ^ (Nat.log2 (a.m + a.e) + 1) := by
      have : a.m + a.e < 2 ^ (Nat.log2 (a.m + a.e) + 1) := Nat.lt_log2_self
      exact hv.trans_lt (by exact_mod_cast this)
    have h4 := rnM_abs m h3
    have h5 := le_div (2 ^ Nat.log2 (a.m + a.e)) (d := 2 ^ 52) (by norm_num)
    rw [← Nat.shiftRight_eq_div_pow] at h5
    have h6 : (2 : ℝ) ^ ((Nat.log2 (a.m + a.e) : ℤ) - 52) =
        ((2 ^ Nat.log2 (a.m + a.e) : ℕ) : ℝ) / 2 ^ 52 := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast]; push_cast; norm_num
    rw [h6] at h4
    generalize ((2 ^ Nat.log2 (a.m + a.e) : ℕ) : ℝ) = A at h4 h5
    push_cast at h5 ⊢
    linarith only [h4, h5]
  · rcases pow_low ok hL with h0 | h0
    · rw [h0, mul_zero] at hv ⊢
      have hz : z = 0 := by
        by_contra hz
        exact absurd (mul_pos (abs_pos.2 hz) hS) (not_lt.2 hv)
      rw [hz, roundAtM_of_onGrid m onGrid_zero]; simp
    · have h1 := mul_le_mul_of_nonneg_right (roundAtM_err m z) hS.le
      have h2 : η * S ≤ 2 ^ (-644 : ℤ) := by
        rw [S_zpow, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h5 := le_div (a.m + a.e) (d := 2 ^ 52) (by norm_num)
      rw [← Nat.shiftRight_eq_div_pow] at h5
      have h7 := mul_le_mul_of_nonneg_right h5 (pow_nonneg ok.nonneg a.p)
      rw [u_eq] at h1
      push_cast at h7 ⊢
      generalize η = t at h1 h2
      generalize (2 : ℝ) ^ (-644 : ℤ) = t' at h0 h2
      generalize (((a.m + a.e) >>> 52 : ℕ) : ℝ) = q at h7 ⊢
      generalize ρ ^ a.p = y at *
      have h8 : |z| * S ≤ (q + 1) * 4503599627370496 * y := hv.trans h7
      linarith only [h0, h1, h2, h8]

theorem rndM_holds (ok : c.Ok ρ) (h : a.Holds ρ z Z) (hr : a.rndM c = some r) :
    |z| ≤ 2 ^ (944 : ℤ) ∧ r.Holds ρ (Model.roundAt fmt z m) Z ∧
      r.p = a.p ∧ r.m = a.m ∧ r.l = a.l ∧ r.g = min a.g 1074 := by
  have hS := S_pos
  have grid : min a.g 1074 < 1074 →
      ∃ k : ℤ, Model.roundAt fmt z m * 2 ^ (min a.g 1074) = k := fun hg => by
    have hg' : a.g < 1074 := by omega
    rw [min_eq_left hg'.le]; exact rnM_grid m hg' (h.g hg')
  unfold AV.rndM at hr
  split_ifs at hr with h1 h2
  · -- exact: in round-to-nearest it is a grid point
    obtain rfl := Option.some.inj hr
    obtain ⟨hz, -⟩ := rnd_holds ok h (r := { a with g := min a.g 1074 }) (by
      unfold AV.rnd; rw [ite_eq_left h1])
    have key : Model.roundAt fmt z m = z := by
      rcases h1 with h1 | ⟨hg, h1⟩
      · obtain ⟨rfl, -⟩ := h.of_zero h1
        exact roundAtM_of_onGrid m onGrid_zero
      · obtain ⟨k, hk⟩ := h.g hg
        have h3 := (lower_holds ok (.inr (Nat.zero_le _)) h).val_le
        rw [lower_p, pow_zero, mul_one] at h3
        have h4 : (((a.lower c 0).m : ℝ) + (a.lower c 0).e) * 2 ^ a.g ≤ 2 ^ 53 * S := by
          rw [Nat.shiftLeft_eq] at h1
          have : (((a.lower c 0).m : ℝ) + (a.lower c 0).e) * 2 ^ a.g ≤ 2 ^ (53 + 256) := by
            exact_mod_cast h1
          rwa [pow_add, ← S_eq] at this
        have hg0 : (0 : ℝ) < 2 ^ a.g := by positivity
        have h5 : |z| * 2 ^ a.g ≤ 2 ^ 53 := by
          refine le_of_mul_le_mul_right ?_ hS
          have := mul_le_mul_of_nonneg_right h3 hg0.le
          linarith only [this, h4]
        have hz : z = k * 2 ^ (-(a.g : ℤ)) := by
          rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, eq_div_iff hg0.ne', hk]
        have hk' : |k| ≤ 2 ^ 53 := by
          have : |(k : ℝ)| ≤ 2 ^ 53 := by rw [← hk, abs_mul, abs_of_pos hg0]; exact h5
          rw [← Int.cast_abs] at this; exact_mod_cast this
        rw [hz]; exact roundAtM_of_onGrid m (onGrid_of_int_le k _ hk' (by omega))
    refine ⟨hz, ⟨h.m, h.l, ?_, grid⟩, rfl, rfl, rfl, rfl⟩
    rw [key]; exact h.e
  · obtain rfl := Option.some.inj hr
    obtain ⟨hB, hL⟩ := h2
    refine ⟨size_le ok h hB, ⟨h.m, h.l, ?_, grid⟩, rfl, rfl, rfl, rfl⟩
    have he := h.e
    have tri : |Model.roundAt fmt z m - Z| * S ≤
        |Model.roundAt fmt z m - z| * S + |z - Z| * S := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hS.le
      simpa using abs_add_le (Model.roundAt fmt z m - z) (z - Z)
    have := deltaM_spec m ok h hL
    dsimp only
    push_cast
    linarith only [he, tri, this]

/-! ## Error-free transformations -/

private theorem errM_le {z : ℝ} {T : ℝ} (hz : |z| ≤ T) (one : 1 ≤ T) :
    |Model.roundAt fmt z m - z| ≤ T := by
  have h1 := roundAtM_err m z
  have h2 := η_le
  rw [u_eq] at h1
  linarith only [h1, h2, hz, one]

private theorem T_facts : 8 * (2 : ℝ) ^ (944 : ℤ) ≤ 2 ^ (1023 : ℤ) ∧ (1 : ℝ) ≤ 2 ^ (944 : ℤ) := by
  constructor
  · rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact one_le_zpow₀ (by norm_num) (by norm_num)

/-- Fast2Sum in any mode: the second value is the rounding of the error of the sum. -/
private theorem fast2sumM {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (h : val x = 0 ∨ val y = 0 ∨ (|val y| ≤ |val x| ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val x|))
    (hx : |val x| ≤ 2 ^ (944 : ℤ)) (hy : |val y| ≤ 2 ^ (944 : ℤ)) :
    Fin64 (ExecFloat.Binary.add x y m) ∧
      val (ExecFloat.Binary.add x y m) = Model.roundAt fmt (val x + val y) m ∧
      Fin64 (ExecFloat.Binary.sub y (ExecFloat.Binary.sub (ExecFloat.Binary.add x y m) x m) m) ∧
      val (ExecFloat.Binary.sub y (ExecFloat.Binary.sub (ExecFloat.Binary.add x y m) x m) m) =
        Model.roundAt fmt (val x + val y - val (ExecFloat.Binary.add x y m)) m := by
  obtain ⟨big, one⟩ := T_facts
  generalize (2 : ℝ) ^ (944 : ℤ) = T at hx hy big one
  have t0 := abs_add_le (val x) (val y)
  obtain ⟨fs, vs⟩ := addM_spec m fx fy (by linarith only [t0, hx, hy, big, one])
  have hs : |val (ExecFloat.Binary.add x y m) - (val x + val y)| ≤ 2 * T := by
    rw [vs]; exact errM_le m (by linarith only [t0, hx, hy]) (by linarith only [one])
  have gx := onGrid_val fx
  have g1 : OnGrid (val (ExecFloat.Binary.add x y m) - val x) := by
    rcases h with h | h | ⟨h1, h2⟩
    · rw [h, sub_zero]; exact onGrid_val fs
    · rw [vs, h, add_zero, roundAtM_of_onGrid m gx, sub_self]; exact onGrid_zero
    · have := onGrid_neg (f2s_first_onGrid m gx (onGrid_val fy) h1 h2)
      rw [neg_sub] at this; rw [vs]; exact this
  have a1 := abs_le.1 hs
  have a3 := abs_le.1 hy
  obtain ⟨f1, v1⟩ := subM_exact m fs fx (by
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a3.1, a3.2, big, one]) g1
  obtain ⟨f2, v2⟩ := subM_spec m fy f1 (by
    rw [v1, abs_le]; constructor <;> linarith only [a1.1, a1.2, big, one])
  exact ⟨fs, vs, f2, by rw [v2, v1]; congr 1; ring⟩

private theorem dek_size {x y : ℝ} (hx : |x| ≤ 2 ^ (500 : ℤ)) (hy : |y| ≤ 2 ^ (500 : ℤ)) :
    |x * y| ≤ 2 ^ (1023 : ℤ) := by
  rw [abs_mul]
  refine (mul_le_mul hx hy (abs_nonneg _) (two_zpow_pos _).le).trans ?_
  rw [← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- TwoProd in any mode, of zeros or of values whose exponents add up to at least `-900`. -/
private theorem twoProdMx {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {i j : Nat}
    (hij : i + j ≤ 900) (hx : val x = 0 ∨ (2 : ℝ) ^ (-(i : ℤ)) ≤ |val x|)
    (hy : val y = 0 ∨ (2 : ℝ) ^ (-(j : ℤ)) ≤ |val y|) (hp : |val x * val y| ≤ 2 ^ (944 : ℤ)) :
    Fin64 (ExecFloat.Binary.mul x y m) ∧
      val (ExecFloat.Binary.mul x y m) = Model.roundAt fmt (val x * val y) m ∧
      Fin64 (ExecFloat.Binary.fma x y (-(ExecFloat.Binary.mul x y m)) m) ∧
      val (ExecFloat.Binary.fma x y (-(ExecFloat.Binary.mul x y m)) m) =
        val x * val y - val (ExecFloat.Binary.mul x y m) := by
  obtain ⟨big, one⟩ := T_facts
  generalize (2 : ℝ) ^ (944 : ℤ) = T at hp big one
  obtain ⟨fp, vp⟩ := mulM_spec m fx fy (by linarith only [hp, big, one])
  have nv := val_neg fp
  have hs : |val (ExecFloat.Binary.mul x y m) - val x * val y| ≤ T := by
    rw [vp]; exact errM_le m hp one
  have g : OnGrid (val x * val y + val (-(ExecFloat.Binary.mul x y m))) := by
    rw [nv, vp, ← sub_eq_add_neg]
    by_cases h0 : val x * val y = 0
    · rw [h0, roundAtM_of_onGrid m onGrid_zero, sub_zero]; exact onGrid_zero
    · have := onGrid_neg (mul_err_onGridM m (onGrid_val fx) (onGrid_val fy)
        (hx.resolve_left (left_ne_zero_of_mul h0)) (hy.resolve_left (right_ne_zero_of_mul h0))
        (by omega))
      rwa [neg_sub] at this
  obtain ⟨ff, vf⟩ := fmaM_val m fx fy (neg_fin fp) (by
    rw [nv, ← sub_eq_add_neg, abs_sub_comm]; linarith only [hs, big, one])
  exact ⟨fp, vp, ff, by rw [vf, roundAtM_of_onGrid m g, nv]; ring⟩

private theorem twoProdM0 {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x * val y = 0) :
    Fin64 (ExecFloat.Binary.mul x y m) ∧
      val (ExecFloat.Binary.mul x y m) = Model.roundAt fmt (val x * val y) m ∧
      Fin64 (ExecFloat.Binary.fma x y (-(ExecFloat.Binary.mul x y m)) m) ∧
      val (ExecFloat.Binary.fma x y (-(ExecFloat.Binary.mul x y m)) m) =
        val x * val y - val (ExecFloat.Binary.mul x y m) := by
  have p : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := (two_zpow_pos _).le
  obtain ⟨fp, vp⟩ := mulM_spec m fx fy (by rw [h, abs_zero]; exact p)
  have v0 : val (ExecFloat.Binary.mul x y m) = 0 := by
    rw [vp, h, roundAtM_of_onGrid m onGrid_zero]
  have e : val x * val y + val (-(ExecFloat.Binary.mul x y m)) = 0 := by
    rw [val_neg fp, v0, h]; ring
  obtain ⟨ff, vf⟩ := fmaM_val m fx fy (neg_fin fp) (by rw [e, abs_zero]; exact p)
  exact ⟨fp, vp, ff, by rw [vf, e, roundAtM_of_onGrid m onGrid_zero, h, v0, sub_zero]⟩

/-- The exact error of a rounded value and that value, against their ideals. -/
private theorem splitM_holds (ok : c.Ok ρ) (h : a.Holds ρ z Z) (hr : a.rndM c = some r) {s : ℝ}
    (hs : s = Model.roundAt fmt z m) :
    (AV.mk r.e 0 a.e a.p r.g).Holds ρ (z - s) (Z - s) ∧
      (AV.mk (a.m + r.e) (a.l - r.e) 0 a.p r.g).Holds ρ s s := by
  obtain ⟨-, hR, hp, -, -, hg⟩ := rndM_holds m ok h hr
  rw [← hs] at hR
  have hS := S_pos
  have he := hR.e
  rw [hp] at he
  have tri1 : |s| * S ≤ |s - Z| * S + |Z| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    simpa using abs_add_le (s - Z) Z
  have tri2 : |Z| * S ≤ |s - Z| * S + |s| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    have := abs_add_le (Z - s) s
    rwa [sub_add_cancel, abs_sub_comm] at this
  refine ⟨⟨?_, ?_, ?_, fun hg' => ?_⟩, ⟨?_, ?_, ?_, hR.g⟩⟩
  · rw [abs_sub_comm]; exact he
  · dsimp only; rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) hS.le
  · rw [sub_sub_sub_cancel_right]; exact h.e
  · obtain ⟨i, hi⟩ := hR.g hg'
    dsimp only at hg' ⊢
    have ha : a.g < 1074 := by omega
    have e : r.g = a.g := by omega
    obtain ⟨j, hj⟩ := h.g ha
    exact ⟨j - i, by rw [sub_mul, hi, e, hj]; push_cast; rfl⟩
  · dsimp only; push_cast; linarith only [tri1, he, h.m]
  · exact sub_mul_le (by linarith only [tri2, he, h.l]) (mul_nonneg (abs_nonneg _) hS.le)
  · simp

/-! ## Operations -/

theorem op_goodM (ok : c.Ok ρ) {as rs : List AV} {xs : List Binary64} {Xs : List ℝ}
    (h : Goods ρ as xs Xs) (o : Op) (hr : o.avM c as = some rs) :
    Goods ρ rs (o.evalM m xs) (o.idealM m xs Xs) := by
  cases o <;> simp only [Op.avM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hr
  case mul x y =>
    obtain ⟨a, ha, b, hb, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨hz, H, -⟩ := rndM_holds m ok (mulX_holds ok Ha Hb) hr
    obtain ⟨f, v⟩ := mulM_spec m fa fb (hz.trans pow944)
    exact ⟨⟨f, by rw [v]; exact H⟩, trivial⟩
  case add x y =>
    obtain ⟨a, ha, b, hb, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨hz, H, -⟩ := rndM_holds m ok (addX_holds ok Ha Hb) hr
    obtain ⟨f, v⟩ := addM_spec m fa fb (hz.trans pow944)
    exact ⟨⟨f, by rw [v]; exact H⟩, trivial⟩
  case sub x y =>
    obtain ⟨a, ha, b, hb, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨hz, H, -⟩ := rndM_holds m ok (addX_holds ok Ha Hb.neg) hr
    rw [← sub_eq_add_neg] at hz
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at H
    obtain ⟨f, v⟩ := subM_spec m fa fb (hz.trans pow944)
    exact ⟨⟨f, by rw [v]; exact H⟩, trivial⟩
  case fma x y z =>
    obtain ⟨a, ha, b, hb, d, hd, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨fd, Hd⟩ := arg_good h hd
    obtain ⟨hz, H, -⟩ := rndM_holds m ok (addX_holds ok (mulX_holds ok Ha Hb) Hd) hr
    obtain ⟨f, v⟩ := fmaM_val m fa fb fd (hz.trans pow944)
    exact ⟨⟨f, by rw [v]; exact H⟩, trivial⟩
  case div x y =>
    obtain ⟨a, ha, b, hb, q, hq, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨h0, Hq⟩ := divX_holds ok Ha Hb hq
    obtain ⟨hz, H, -⟩ := rndM_holds m ok Hq hr
    obtain ⟨f, v⟩ := divM_spec m fa fb h0 (hz.trans pow944)
    exact ⟨⟨f, by rw [v]; exact H⟩, trivial⟩
  case sum2 x y =>
    obtain ⟨a, ha, b, hb, r, hr, t, ht, hc⟩ := hr
    split_ifs at hc with hc'
    obtain rfl := Option.some.inj hc
    obtain ⟨hc, hB, hL⟩ := hc'
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    have La := lower_holds ok (com_left a b) Ha
    have Lb := lower_holds ok (com_right a b) Hb
    obtain ⟨fs, vs, ft, vt⟩ := fast2sumM m fa fb (sum2_cond ok Ha Hb hc hL)
      (size_le ok La (by omega)) (size_le ok Lb (by omega))
    obtain ⟨H1, H2⟩ := splitM_holds m ok (addX_holds ok Ha Hb) hr vs
    obtain ⟨-, H3, -⟩ := rndM_holds m ok H1 ht
    exact ⟨⟨ft, by rw [vt]; exact H3⟩, ⟨fs, H2⟩, trivial⟩
  case prod2 x y =>
    obtain ⟨a, ha, b, hb, r, hr, hc⟩ := hr
    split_ifs at hc with hc'
    obtain rfl := Option.some.inj hc
    obtain ⟨hB, hc⟩ := hc'
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    have Hp := mulX_holds ok Ha Hb
    have hz := size_le ok Hp hB
    obtain ⟨fs, vs, ft, vt⟩ := (show _ ∧ _ ∧ _ ∧ _ from by
      rcases hc with h0 | h0 | hl
      · exact twoProdM0 m fa fb (by rw [(Ha.of_zero h0).1, zero_mul])
      · exact twoProdM0 m fa fb (by rw [(Hb.of_zero h0).1, mul_zero])
      · exact twoProdMx m fa fb hl (low_holds ok Ha (by omega)) (low_holds ok Hb (by omega)) hz)
    obtain ⟨H1, H2⟩ := splitM_holds m ok Hp hr vs
    exact ⟨⟨ft, by rw [vt]; exact H1⟩, ⟨fs, H2⟩, trivial⟩
  case dek2 x y =>
    obtain ⟨a, ha, b, hb, r, hr, hc⟩ := hr
    split_ifs at hc with hc'
    obtain rfl := Option.some.inj hc
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨a0, a1⟩ := dekOK_holds ok Ha hc'.1
    obtain ⟨b0, b1⟩ := dekOK_holds ok Hb hc'.2
    obtain ⟨fs, ft, vt⟩ := dkPM_spec m fa fb a0 a1 b0 b1
    have Hp := mulX_holds ok Ha Hb
    have vs := (mulM_spec m fa fb (dek_size a1 b1)).2
    obtain ⟨H1, H2⟩ := splitM_holds m ok Hp hr vs
    exact ⟨⟨ft, by rw [vt]; exact H1⟩, ⟨fs, H2⟩, trivial⟩

/-- **The computed bounds hold in every mode.** -/
theorem absRunM_good (ok : c.Ok ρ) : ∀ (os : List Op) {as rs : List AV} {xs : List Binary64}
    {Xs : List ℝ}, Goods ρ as xs Xs → absRunM c os as = some rs →
      Goods ρ rs (runM m os xs) (irunM m os xs Xs)
  | [], _, _, _, _, h, hr => by
    obtain rfl := Option.some.inj hr; exact h
  | o :: os, as, rs, xs, Xs, h, hr => by
    simp only [absRunM, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨bs, hb, hr⟩ := hr
    exact absRunM_good ok os (goods_append (op_goodM m ok h o hb) h) hr

end

end Mathri.IR.SL
