/-
The kernel `LK` of the binary32 logarithms (docs/logf.md), in any rounding mode: for a normal
binary64 `v > 0` of word `iv` and `λ = 1 / log b`,

    E = iv >> 52,  j = (iv >> 44) & 255,  z = the significand of v in [1, 2)
    w = fma(z, P[j], -λ)                          λ·(z·R[j] - 1), R[j] ≈ 1/z short, P[j] = λ·R[j]
    T = fma(E, λ·log 2, L[j])                     L[j] = -λ·log R[j] - 1023·λ·log 2 - 2^-39
    r = T + fma(w·w, fma(w, q1, q0), w)

so that `r ≤ log_b v ≤ r + 2^-38` (`Mathri.Log.LK.lkKerM_spec`). The rows `(P[j], L[j])` lie next to
each other in one table of 512 words.

`lkFn`: a program that runs the kernel at an argument `a(x)` where a test `t(x)` holds, and returns
`rnd r` if `rnd r` and `rnd (r + 2^-38)` agree, else the slow program `f`; where the test fails it
returns `rest(x)` (`lkShell`). `lkPos` is the test of the logarithms: `x` positive and finite. Their
programs (`logFn`) run the kernel on the normal ones (`lkNorm`), whose binary64 word they compute from
that of `x`, with no conversion and one move between the register files (`lkWide_eval`), and `f` on the
subnormal ones. `logFnV` is the program of the SPMD versions, which converts.
-/
module

public import Mathri.Log.F32.CR.LK.Frame
import Mathri.F32.Bits
import Mathri.F64.Bits
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of one base: `-λ`, `λ·log 2`, the coefficients, and the rows `P[j], L[j]`. -/
structure Words where
  nlam : Nat
  k : Nat
  q0 : Nat
  q1 : Nat
  tab : List (BitVec 64)

/-- The width `2^-38` of the bracket. -/
def wBr : Nat := 0x3d90000000000000

/-- The entry of a table at the word `i`. -/
def tabAt (T : List (BitVec 64)) (i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD (i.toNat % T.length) 0).toNat

/-- The index `2·j` of the row. -/
def rowIx (iv : BitVec 64) : BitVec 32 := (iv >>> 43).setWidth 32 &&& 510#32

/-- The significand `z` in `[1, 2)`. -/
def sigF (iv : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((iv &&& 0x000fffffffffffff#64) ||| 0x3ff0000000000000#64).toNat

section
variable (m : Mode) (W : Words)

/-- `T`, the part of the exponent and the table. -/
def lkTM (iv : BitVec 64) : Binary64 :=
  fma64M m (cvt64M m (iv >>> 52)) (f64w W.k) (tabAt W.tab (rowIx iv ||| 1#32))

/-- The polynomial `w + w²·(q0 + w·q1)`. -/
def lkPM (w : Binary64) : Binary64 :=
  fma64M m (mul64M m w w) (fma64M m w (f64w W.q1) (f64w W.q0)) w

/-- **The kernel.** -/
def lkKerM (v : Binary64) : Binary64 :=
  add64M m (lkTM m W (bits64 v))
    (lkPM m W (fma64M m (sigF (bits64 v)) (tabAt W.tab (rowIx (bits64 v))) (f64w W.nlam)))

/-- The upper end `r + 2^-38`. -/
def lkHiM (r : Binary64) : Binary64 := add64M m r (f64w wBr)

/-- The program: where `t x` holds, the kernel at `a x` with the bracket test, else `f`; `rest` where
it does not. -/
def lkShell (t : Binary32 → Bool) (a : Binary32 → Binary64) (f rest : Binary32 → Binary32)
    (x : Binary32) : Binary32 :=
  if t x = true then
    if rndM m (lkKerM m W (a x)) < rndM m (lkHiM m (lkKerM m W (a x))) then f x
    else rndM m (lkKerM m W (a x))
  else rest x

end

/-! ## The programs -/

/-- The kernel at the `v` of the word `iv`. -/
def lkKerVIR (W : Words) {Γ : List Ty} (iv : Exp Γ .u64) : Exp Γ .f64 :=
  .note (.rem "v = 2^e * z, z in [1, 2): 2j picks the table row of z's top 8 fraction bits") <|
  .let_ "iv" iv
  (.let_ "ix" (.and (.trunc (.shr (v# 0) 43)) (.word 510#32))
  (.note (.rem "w = z * P[j] - lambda, a small argument near 0") <|
   .let_ "w" (.fma64
      (.ofBits64 (.or (.and (v# 1) (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64)))
      (.ofBits64 (.table "" W.tab (v# 0))) (.f64 W.nlam))
    (.note (.rem "result = (e*k + L[j]) + (w + w^2*(q0 + w*q1)); e is the biased exponent of v") <|
     .add64
      (.fma64 (.cvt64 (.shr (v# 2) 52)) (.f64 W.k) (.ofBits64 (.table "" W.tab (.or (v# 1) (.word 1#32)))))
      (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 W.q1) (.f64 W.q0)) (v# 0)))))

theorem lkKerVIR_evalM (m : Mode) (W : Words) {Γ : List Ty} (iv : Exp Γ .u64) (ρ : Env Γ) {V : Binary64}
    (h : iv.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = bits64 V) :
    (lkKerVIR W iv).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = lkKerM m W V := by
  simp only [lkKerVIR, Exp.evalM, Env.get, h]
  rfl

/-- The kernel at `v`. -/
def lkKerIR (W : Words) {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ .f64 := lkKerVIR W (.bits64 v)

theorem lkKerIR_evalM (m : Mode) (W : Words) {Γ : List Ty} (v : Exp Γ .f64) (ρ : Env Γ) :
    (lkKerIR W v).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lkKerM m W (v.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) :=
  lkKerVIR_evalM m W _ ρ rfl

/-- The upper end, with `r` at `v# 1`. -/
def lkHiIR {Γ : List Ty} : Exp (.f32 :: .f64 :: Γ) .f64 := .add64 (v# 1) (.f64 wBr)

/-- The word of a binary32. -/
def wordF (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

/-- The program around the kernel, in the context `[ux, x]`; `slow` names the function that runs
`f`. -/
def lkFn (W : Words) (t : Exp [.u32, .f32] .bool) (a : Exp [.u32, .f32] .f64) (f : Fn1)
    (slow : String) (rest : Exp [.u32, .f32] .f32) (name : String) : Fn1 where
  name := name
  body := .let_ "ux" (.bits (v# 0))
    (.note (.rem "fast path where the range test holds: kernel, then a rounding test") <|
     .ite (.expect t true) (bracketIR (lkKerIR W a) lkHiIR (slowIR slow f (v# 3))) rest)

/-- **The program in the mode `m` is the model.** -/
theorem lkFn_runM (m : Mode) (W : Words) {t : Exp [.u32, .f32] .bool} {a : Exp [.u32, .f32] .f64}
    (f : Fn1) (slow : String) {rest : Exp [.u32, .f32] .f32} (name : String)
    {T : Binary32 → Bool} {A : Binary32 → Binary64} {R : Binary32 → Binary32}
    (ht : ∀ x, t.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = T x)
    (ha : ∀ x, a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = A x)
    (hr : ∀ x, rest.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = R x) :
    (lkFn W t a f slow rest name).runM m = lkShell m W T A (f.runM m) R := by
  funext x
  have hb := bracketIR_evalM m (Γ := [.u32, .f32]) (r := lkKerIR W a) (h := lkHiIR)
    (slow := slowIR slow f (v# 3)) (ρ := .cons (wordF x) (.cons x .nil))
    (lkKerIR_evalM m W _ _) rfl (slowIR_evalM m slow f _ _)
  have e : (lkFn W t a f slow rest name).runM m x =
      if t.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) then
        (bracketIR (lkKerIR W a) lkHiIR (slowIR slow f (v# 3))).evalM m
          (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil))
      else rest.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) := rfl
  rw [e, hb, ht, hr, ha]
  rfl

/-! ## The logarithms -/

/-- `0 < x < ∞`. -/
def lkPos (x : Binary32) : Bool := decide ((wordF x - 1#32).toNat < (0x7f7fffff#32).toNat)

def lkPosIR : Exp [.u32, .f32] .bool := .ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)

/-- The results off the positive finite inputs: `-∞` at `±0`, `+∞` at `+∞`, else NaN. -/
def lkEnd (x : Binary32) : Binary32 :=
  if (wordF x &&& 0x7fffffff#32).toNat < (1#32).toNat then ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else if wordF x = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- `lkEnd` on `[ux, x]`, in line: a cold function runs lane by lane in SPMD code. -/
def lkEndIR : Exp [.u32, .f32] .f32 :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
    (.flag .divByZero (v# 1) (.ofBits (.word 0xff800000#32)))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))

theorem lkEndIR_evalM (m : Mode) (x : Binary32) :
    lkEndIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = lkEnd x := by
  simp only [lkEndIR, lkEnd, Exp.evalM, Env.get, decide_eq_true_eq]

/-- `x` is positive and normal. -/
def lkNorm (x : Binary32) : Bool := decide ((wordF x - 0x800000#32).toNat < (0x7f000000#32).toNat)

def lkNormIR : Exp [.u32, .f32] .bool := .ult (.isub (v# 0) (.word 0x800000#32)) (.word 0x7f000000#32)

private theorem wordF_toNat (x : Binary32) : (wordF x).toNat = ExecFloat.Binary.toNatBits x :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (F32.bits32_lt x))

private theorem lkNorm_word {x : Binary32} (h : lkNorm x = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 := by
  have hw := F32.bits32_lt x
  have h := of_decide_eq_true h
  rw [BitVec.toNat_sub, wordF_toNat,
    show (0x800000#32).toNat = 2 ^ 23 from rfl, show (0x7f000000#32).toNat = 254 * 2 ^ 23 from rfl] at h
  omega

theorem lkPos_of_norm {x : Binary32} (h : lkNorm x = true) : lkPos x = true := by
  obtain ⟨h1, h2⟩ := lkNorm_word h
  refine decide_eq_true ?_
  have hw := F32.bits32_lt x
  rw [BitVec.toNat_sub, wordF_toNat,
    show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 255 * 2 ^ 23 - 1 from rfl]
  omega

/-- The word of `x` in binary64, on `[ux, x]`. -/
def lkWideIR : Exp [.u32, .f32] .u64 := .iadd (.shl (.zext (v# 0)) 29) (.word 0x3800000000000000#64)

/-- The exponent and the fraction moved, the bias changed: the word of a normal `x` in binary64. -/
theorem lkWide_eval (m : Mode) {x : Binary32} (h : lkNorm x = true) :
    lkWideIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) =
      bits64 (extM m x) := by
  obtain ⟨h1, h2⟩ := lkNorm_word h
  have fx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨fv, vv⟩ := extM_spec m fx
  have hx := F32.val_of_word x fx (by omega)
  have hw := F32.bits32_lt x
  change (wordF x).setWidth 64 <<< 29 + 0x3800000000000000#64 = _
  have hz : ((wordF x).setWidth 64 <<< 29 + 0x3800000000000000#64).toNat =
      (ExecFloat.Binary.toNatBits x / 2 ^ 23 + 896) * 2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 23 * 2 ^ 29 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, wordF_toNat,
      Nat.shiftLeft_eq, show (0x3800000000000000#64).toNat = 896 * 2 ^ 52 from rfl]
    omega
  generalize ExecFloat.Binary.toNatBits x = n at h1 h2 hw hx hz
  obtain ⟨-, v⟩ := val_ofNatBits_normal false (n / 2 ^ 23 + 896) (n % 2 ^ 23 * 2 ^ 29) (by omega) (by omega)
    (by omega)
  simp only [Bool.false_eq_true, ite_false, one_mul, zero_add] at v
  rw [show n / 2 ^ 31 = 0 by omega, show n / 2 ^ 23 % 256 = n / 2 ^ 23 by omega,
    ite_eq_right (by norm_num), one_mul] at hx
  have hv : val (ExecFloat.Binary.ofNatBits ((n / 2 ^ 23 + 896) * 2 ^ 52 + n % 2 ^ 23 * 2 ^ 29) : Binary64) =
      val (extM m x) := by
    rw [v, vv, hx, show (((n / 2 ^ 23 + 896 : ℕ) : ℤ) - 1075) = ((n / 2 ^ 23 : ℕ) : ℤ) - 150 - 29 by
      push_cast; ring, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    norm_num
    ring
  have h0 : val (extM m x) ≠ 0 := by
    rw [vv, hx]; positivity
  have e := Formats.BinaryInterchange.Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel _)
    (y := ExecFloat.Binary.toModel (extM m x)) hv (fun h => h0 (by rw [← hv]; exact h))
  have e' : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      ((n / 2 ^ 23 + 896) * 2 ^ 52 + n % 2 ^ 23 * 2 ^ 29) : Binary64) =
        ExecFloat.Binary.toNatBits (extM m x) := by
    show (ExecFloat.Binary.toModel _).bits.toNat = (ExecFloat.Binary.toModel (extM m x)).bits.toNat
    rw [e]
  rw [toNatBits_ofNatBits64 _ (by omega)] at e'
  refine BitVec.eq_of_toNat_eq ?_
  rw [hz, e', bits64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]

/-- `s` on the normal inputs, `f` on the subnormal ones, `lkEnd` off the positive finite ones. -/
def normShell (s f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if lkNorm x = true then s x else if lkPos x = true then f x else lkEnd x

/-- The program of `normShell`, its fast path on `[ux, x]`. -/
def normFn (fast : Exp [.u32, .f32] .f32) (f : Fn1) (slow name : String) : Fn1 where
  name := name
  body := .let_ "ux" (.bits (v# 0))
    (.note (.rem "fast path on positive normal x: kernel, then a rounding test") <|
     .ite (.expect lkNormIR true) fast
      (.note (.rem "a subnormal x, else the special values") <| .ite lkPosIR (slowIR slow f (v# 1)) lkEndIR))

theorem normFn_runM (m : Mode) {fast : Exp [.u32, .f32] .f32} (f : Fn1) (slow name : String)
    {s : Binary32 → Binary32} (h : ∀ x, lkNorm x = true →
      fast.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = s x) :
    (normFn fast f slow name).runM m = normShell s (f.runM m) := by
  funext x
  have e : (normFn fast f slow name).runM m x =
      if lkNorm x then fast.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil))
      else if lkPos x then f.runM m x
      else lkEndIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) := rfl
  rw [e, lkEndIR_evalM]
  unfold normShell
  split_ifs with h1
  · exact h x h1
  all_goals rfl

/-- The logarithm of base `W`, with the slow program `f`. -/
def logFn (W : Words) (f : Fn1) (slow name : String) : Fn1 :=
  normFn (bracketIR (lkKerVIR W lkWideIR) lkHiIR (slowIR slow f (v# 3))) f slow name

theorem logFn_runM (m : Mode) (W : Words) (f : Fn1) (slow name : String) :
    (logFn W f slow name).runM m = normShell (lkShell m W lkPos (extM m) (f.runM m) lkEnd) (f.runM m) :=
  normFn_runM m f slow name fun x hx => by
    rw [bracketIR_evalM m (lkKerVIR_evalM m W _ _ (lkWide_eval m hx)) rfl (slowIR_evalM m slow f _ _)]
    unfold lkShell
    rw [ite_eq_left (lkPos_of_norm hx)]
    rfl

/-- The program for the lanes of SPMD code: the kernel on every positive finite input, so that a
subnormal lane sends no vector to `f`, on a conversion, which costs lanes no moves. -/
def logFnV (W : Words) (f : Fn1) (slow name : String) : Fn1 :=
  lkFn W lkPosIR (.ext (v# 1)) f slow lkEndIR name

theorem logFnV_runM (m : Mode) (W : Words) (f : Fn1) (slow name : String) :
    (logFnV W f slow name).runM m = lkShell m W lkPos (extM m) (f.runM m) lkEnd :=
  lkFn_runM m W f slow name (fun _ => rfl) (fun _ => rfl) (lkEndIR_evalM m)

end Mathri.Log.LK
