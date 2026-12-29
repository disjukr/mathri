/-
The binary32 program of an incomplete elliptic integral (`ellFn`) from its core, for `ellint_1f` and `ellint_2f`, and what it is worth
(`ellF_reg`, `ellF_one`, `ellF_tiny`, `ellF_id`, `ellF_nan`).

With FMA the sine and the cosine come from one reduction and two rows of `mathri_sinf_cr`'s table for `2^-12 ≤ |φ| < 2^20`, `|k| < 1`;
every other input, and every input without FMA, takes a binary64 `sin` and `cos`. Below `2^-12` the result is `φ`.
-/
module

public import Mathri.Special.Ellint1.F32.ShellIR
public import Mathri.F32.Special
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.Real.PiBounds
import Mathri.Special.F32.Via64
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Ellint1.F32

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.Sin.Row Mathri.Special.Sincos FloatLib.Floats

/-! ## The program -/

/-- What `|k| = 1` gives: a function of `x, s, c, m, m1`. -/
abbrev One := Binary32 → Binary64 → Binary64 → Binary64 → Binary64 → Binary32

def sqK (k : Binary32) : Binary64 := extF k * extF k

def othF (cor : Cor) (one : One) (sinD cosD : Binary64 → Binary64) (k x : Binary32) : Binary32 :=
  if 0x3f800000#32 < ax k then F32.nan32
  else if 0x7f800000#32 < ax x then F32.nan32
  else if ax x < 0x39800000#32 then x
  else if 0x7f7fffff#32 < ax x then x
  else if 0x3f7fffff#32 < ax k then
    one x (sinD (extF x)) (cosD (extF x)) (sqK k) (d64 0x3ff0000000000000 - sqK k)
  else shF cor x (sinD (extF x)) (cosD (extF x)) (sqK k) (d64 0x3ff0000000000000 - sqK k)

def ellF (b : Bool) (cor : Cor) (one : One) (sinD cosD : Binary64 → Binary64) (k x : Binary32) : Binary32 :=
  if b = true ∧ ax k < 0x3f800000#32 ∧ rwIn false x then shF cor x (rowS x) (rowC x) (sqK k) (d64 0x3ff0000000000000 - sqK k)
  else othF cor one sinD cosD k x

section IR

variable {Γ : List Ty} {cor : Cor} {one : One}

/-- `one` as a program on `[m1, m, c, s, x]`. -/
structure OneIR (one : One) where
  body : Exp [.f64, .f64, .f64, .f64, .f32] .f32
  ok : ∀ (pool : ℕ → Binary32) (x : Binary32) (s c m m1 : Binary64),
    body.evalP pool (.cons m1 (.cons m (.cons c (.cons s (.cons x .nil))))) = one x s c m m1

def OneIR.at (O : OneIR one) (nm : String) (x : Exp Γ .f32) (s c m m1 : Exp Γ .f64) : Exp Γ .f32 :=
  .call (ps := [.f32, .f64, .f64, .f64, .f64]) (params := ["x", "s", "c", "m", "m1"]) (nm ++ "_k1") .cold O.body
    (.tcons x (.tcons s (.tcons c (.tcons m (.tcons m1 .tnil)))))

theorem OneIR.at_eval (O : OneIR one) (nm : String) (pool : ℕ → Binary32) (x : Exp Γ .f32) (s c m m1 : Exp Γ .f64) (ρ : Env Γ) :
    (O.at nm x s c m m1).evalP pool ρ =
      one (x.evalP pool ρ) (s.evalP pool ρ) (c.evalP pool ρ) (m.evalP pool ρ) (m1.evalP pool ρ) :=
  O.ok pool _ _ _ _ _

/-- The top bit of `a | b`. -/
private theorem top_or (a b : BitVec 32) : 0x7fffffff#32 < a ||| b ↔ 0x7fffffff#32 < a ∨ 0x7fffffff#32 < b := by
  simp only [BitVec.lt_def, BitVec.toNat_or, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl]
  have l : a.toNat ≤ a.toNat ||| b.toNat := Nat.left_le_or
  have r : b.toNat ≤ a.toNat ||| b.toNat := Nat.right_le_or
  have u : a.toNat < 2 ^ 31 → b.toNat < 2 ^ 31 → a.toNat ||| b.toNat < 2 ^ 31 := Nat.or_lt_two_pow
  omega

/-- The top bit of a difference. -/
private theorem top_sub {a b : BitVec 32} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) : 0x7fffffff#32 < a - b ↔ a < b := by
  simp only [BitVec.lt_def, BitVec.toNat_sub, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl]
  omega

private theorem ax_31 (x : Binary32) : (ax x).toNat < 2 ^ 31 := by
  rw [ax, BitVec.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The merged tests of `othIR`. -/
private theorem triv_ite {α : Type} {ak ay : BitVec 32} (hk : ak.toNat < 2 ^ 31) (hy : ay.toNat < 2 ^ 31) (N X R : α) :
    (if 0x7fffffff#32 < 0x3f800000#32 - ak ||| (ay - 0x39800000#32) ||| (0x7f7fffff#32 - ay) then
      (if 0x3f800000#32 < ak then N else if 0x7f800000#32 < ay then N else X) else R) =
    if 0x3f800000#32 < ak then N else if 0x7f800000#32 < ay then N else if ay < 0x39800000#32 then X
      else if 0x7f7fffff#32 < ay then X else R := by
  have e : 0x7fffffff#32 < 0x3f800000#32 - ak ||| (ay - 0x39800000#32) ||| (0x7f7fffff#32 - ay) ↔
      (0x3f800000#32 < ak ∨ ay < 0x39800000#32) ∨ 0x7f7fffff#32 < ay := by
    rw [top_or, top_or, top_sub (by decide) hk, top_sub hy (by decide), top_sub (by decide) hy]
  have i : 0x7f800000#32 < ay → 0x7f7fffff#32 < ay := by
    simp only [BitVec.lt_def, show (0x7f800000#32).toNat = 0x7f800000 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
    omega
  simp only [e]
  by_cases h1 : 0x3f800000#32 < ak
  · simp only [h1, true_or, ite_true]
  · by_cases h2 : 0x7f800000#32 < ay
    · simp only [h1, h2, i h2, or_true, ite_true, ite_false]
    · by_cases h3 : ay < 0x39800000#32
      · simp only [h1, h2, h3, or_true, true_or, ite_true, ite_false]
      · simp only [h1, h2, h3, or_false, false_or, ite_false]

/-- The merged test of the row path. -/
private theorem row_iff {ak ay : BitVec 32} (hk : ak.toNat < 2 ^ 31) (hy : ay.toNat < 2 ^ 31) :
    0x3f7fffff#32 - ak ||| (ay - 0x39800000#32) ||| (0x497fffff#32 - ay) < 0x80000000#32 ↔
      ak < 0x3f800000#32 ∧ (ay - 0x39800000#32).toNat < (0x49800000#32 - 0x39800000#32).toNat := by
  have t : ∀ w : BitVec 32, w < 0x80000000#32 ↔ ¬ 0x7fffffff#32 < w := fun w => by
    simp only [BitVec.lt_def, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    omega
  rw [t, top_or, top_or, top_sub (by decide) hk, top_sub hy (by decide), top_sub (by decide) hy]
  simp only [BitVec.lt_def, BitVec.toNat_sub, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl, show (0x39800000#32).toNat = 0x39800000 from rfl,
    show (0x497fffff#32).toNat = 0x497fffff from rfl, show (0x49800000#32).toNat = 0x49800000 from rfl, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
  omega

/-- On `[x, k]`. -/
def othIR (C : CorIR cor) (O : OneIR one) (nm sn cn : String) (S Cs : Fn1D) : Exp [.f32, .f32] .f32 :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32)) <| .let_ "ak" (.and (.bits (v# 2)) (.word 0x7fffffff#32)) <|
  -- [ak, ax, x, k]
  .note (.rem "The top bits: |k| > 1, |phi| < 2^-12, |phi| infinite or NaN. One test, as each is as good as random.") <|
  .ite (.ult (.word 0x7fffffff#32) (.or (.or (.isub (.word 0x3f800000#32) (v# 0)) (.isub (v# 1) (.word 0x39800000#32)))
      (.isub (.word 0x7f7fffff#32) (v# 1))))
    (.flag .invalid (.ite (.ult (.word 0x7f800000#32) (v# 1)) (v# 2) (.ite (.ult (.word 0x3f800000#32) (v# 0)) (v# 3) (.ofBits (.word 0x7fc00000#32))))
      (.ite (.ult (.word 0x3f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32))
        (.ite (.ult (.word 0x7f800000#32) (v# 1)) (.ofBits (.word 0x7fc00000#32)) (v# 2)))) <|
  .let_ "K" (.ext (v# 3)) <| .let_ "X" (.ext (v# 3)) <|
  .let_ "s" (callD sn S (v# 0)) <| .let_ "c" (callD cn Cs (v# 1)) <|
  .let_ "m" (.mul64 (v# 3) (v# 3)) <| .let_ "m1" (.sub64 (.f64 0x3ff0000000000000) (v# 0)) <|
  -- [m1, m, c, s, X, K, ak, ax, x, k]
  .ite (.ult (.word 0x3f7fffff#32) (v# 6))
    (O.at nm (v# 8) (v# 3) (v# 2) (v# 1) (v# 0))
    (shCall nm C (v# 8) (v# 3) (v# 2) (v# 1) (v# 0))

theorem othIR_eval (C : CorIR cor) (O : OneIR one) (nm sn cn : String) (S Cs : Fn1D) (k x : Binary32) :
    (othIR C O nm sn cn S Cs).eval (.cons x (.cons k .nil)) = othF cor one S.run Cs.run k x := by
  unfold othF
  rw [← triv_ite (ax_31 k) (ax_31 x)]
  unfold othIR callD sqK ax Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, shCall_eval, OneIR.at_eval, decide_eq_true_eq, ← BitVec.lt_def]
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffff#32 = ak
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = ay
  refine ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => rfl) fun _ => ?_
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

/-- The two rows and what follows, on `[x, k]`. -/
def rowIR (C : CorIR cor) (nm : String) : Exp [.f32, .f32] .f32 :=
  .let_ "xd" (.ext (v# 0)) <| .let_ "kd" (.ext (v# 2)) <|
  .note (.rem "phi/pi = (k0 - C) + r, k0 - C in steps of 1/64.") <|
  .let_ "k0" (.fma64 (v# 1) (.f64 0x3fd45f306dc9c883) (.f64 (rwC false))) <|
  .let_ "r" (.fma64 (v# 2) (.f64 0xbc76b01ec5417056) (.fma64 (v# 2) (.f64 0x3fd45f306dc9c883) (.sub64 (.f64 (rwC false)) (v# 0)))) <|
  .note (.rem "The kernel on row k0 mod 128, eight words each, and for cos a quarter turn on.") <|
  .let_ "j" (.trunc (.bits64 (v# 1))) <|
  .let_ "s" (.let_ "i8" (.shl (.and (v# 0) (.word 127#32)) 3) (.let_ "rs" (v# 2) (.let_ "is" (v# 1) ksinIR))) <|
  .let_ "c" (.let_ "j8" (.shl (.and (.iadd (v# 1) (.word 32#32)) (.word 127#32)) 3) (.let_ "rc" (v# 3) (.let_ "ic" (v# 1) ksinIR))) <|
  -- [c, s, j, r, k0, kd, xd, x, k]
  .note (.rem "m = k^2 is exact.") <|
  .let_ "m" (.mul64 (v# 5) (v# 5)) <| .let_ "m1" (.sub64 (.f64 0x3ff0000000000000) (v# 0)) <|
  shCall nm C (v# 9) (v# 3) (v# 2) (v# 1) (v# 0)

theorem rowIR_eval (C : CorIR cor) (nm : String) (pool : ℕ → Binary32) (k x : Binary32) :
    (rowIR C nm).evalP pool (.cons x (.cons k .nil)) = shF cor x (rowS x) (rowC x) (sqK k) (d64 0x3ff0000000000000 - sqK k) := by
  unfold rowIR
  simp only [Exp.evalP, Env.get, shCall_eval]
  rfl

/-- The function: `b` with FMA. `nm` names its parts in the C. -/
def ellFn (b : Bool) (C : CorIR cor) (O : OneIR one) (nm sn cn : String) (S Cs : Fn1D) (name : String) : Fn2 := ⟨name,
  if b then
    .ite (.expect (.ult (.or (.or (.isub (.word 0x3f7fffff#32) (.and (.bits (v# 1)) (.word 0x7fffffff#32)))
        (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32)))
        (.isub (.word 0x497fffff#32) (.and (.bits (v# 0)) (.word 0x7fffffff#32)))) (.word 0x80000000#32)) true)
      (.note (.rem "|k| < 1 and 2^-12 <= |phi| < 2^20.") (rowIR C nm)) (far (Γ := [.f32, .f32]) (v# 1) (v# 0))
  else othIR C O nm sn cn S Cs⟩
where
  far {Γ : List Ty} (k x : Exp Γ .f32) : Exp Γ .f32 :=
    .call (ps := [.f32, .f32]) (params := ["k", "phi"]) (nm ++ "_far") .cold (othIR C O nm sn cn S Cs) (.tcons k (.tcons x .tnil))

theorem ellFn_run (b : Bool) (C : CorIR cor) (O : OneIR one) (nm sn cn : String) (S Cs : Fn1D) (name : String) (k x : Binary32) :
    (ellFn b C O nm sn cn S Cs name).run k x = ellF b cor one S.run Cs.run k x := by
  unfold ellFn ellF Fn2.run Exp.eval
  cases b
  · simp only [Bool.false_eq_true, ite_false, false_and]
    exact othIR_eval C O nm sn cn S Cs k x
  · simp only [ite_true, true_and]
    unfold ellFn.far
    simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
    have r := row_iff (ax_31 k) (ax_31 x)
    by_cases h : ax k < 0x3f800000#32 ∧ rwIn false x
    · exact (ite_eq_left (r.2 h)).trans ((rowIR_eval C nm _ k x).trans (ite_eq_left h).symm)
    · exact (ite_eq_right (fun g => h (r.1 g))).trans ((othIR_eval C O nm sn cn S Cs k x).trans (ite_eq_right h).symm)

end IR

/-! ## The words -/

theorem ax_toNat (x : Binary32) : (ax x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  rw [ax, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x), show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem ax_lt {x : Binary32} {w : BitVec 32} : ax x < w ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 < w.toNat := by
  rw [BitVec.lt_def, ax_toNat]

theorem lt_ax {x : Binary32} {w : BitVec 32} : w < ax x ↔ w.toNat < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  rw [BitVec.lt_def, ax_toNat]

/-- `|k|` against 1. -/
theorem ax_one {k : Binary32} (hk : F32.Fin32 k) :
    (|F32.val k| < 1 → ax k < 0x3f800000#32) ∧ (|F32.val k| = 1 → ExecFloat.Binary.toNatBits k % 2 ^ 31 = 0x3f800000) ∧
      (1 < |F32.val k| → 0x3f800000#32 < ax k) := by
  obtain ⟨a, b, c⟩ := F32.word_cmp32 hk (c := 0x3f800000) (by norm_num)
  have e : F32.wordAbs32 0x3f800000 = 1 := by norm_num [F32.wordAbs32]
  rw [e] at a b c
  rw [ax_lt, lt_ax, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rcases lt_trichotomy (ExecFloat.Binary.toNatBits k % 2 ^ 31) 0x3f800000 with t | t | t
  · exact t
  · exact absurd (b t) h.ne
  · exact absurd (c t) h.not_gt
  · exact absurd (a t) (by rw [h]; exact lt_irrefl _)
  · exact t
  · exact absurd (c t) (by rw [h]; exact lt_irrefl _)
  · exact absurd (a t) h.not_gt
  · exact absurd (b t) h.ne'
  · exact t

theorem ax_tiny {x : Binary32} (hx : F32.Fin32 x) : ax x < 0x39800000#32 ↔ |F32.val x| < 1 / 2 ^ 12 := by
  obtain ⟨a, b, c⟩ := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have e : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by norm_num [F32.wordAbs32]
  rw [e] at a b c
  rw [ax_lt, show (0x39800000#32).toNat = 0x39800000 from rfl]
  refine ⟨a, fun h => ?_⟩
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x39800000 with t | t | t
  · exact t
  · exact absurd (b t) h.ne
  · exact absurd (c t) h.not_gt

/-- `|x|` against `π/2`: the largest binary32 below it is `7.5·10^-8` away. -/
theorem ax_pi {x : Binary32} (hx : F32.Fin32 x) :
    (ax x < 0x3fc90fdb#32 → |F32.val x| ≤ Real.pi / 2 - 75 / 10 ^ 9) ∧ (¬ax x < 0x3fc90fdb#32 → Real.pi / 2 < |F32.val x|) := by
  obtain ⟨a, b, -⟩ := F32.word_cmp32 hx (c := 0x3fc90fda) (by norm_num)
  obtain ⟨-, b', c'⟩ := F32.word_cmp32 hx (c := 0x3fc90fdb) (by norm_num)
  have e : F32.wordAbs32 0x3fc90fda = 13176794 / 8388608 := by norm_num [F32.wordAbs32]
  have e' : F32.wordAbs32 0x3fc90fdb = 13176795 / 8388608 := by norm_num [F32.wordAbs32]
  rw [e] at a b
  rw [e'] at b' c'
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  rw [ax_lt, show (0x3fc90fdb#32).toNat = 0x3fc90fdb from rfl]
  constructor <;> intro h
  · have : |F32.val x| ≤ 13176794 / 8388608 := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3fc90fda ∨ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3fc90fda) with t | t
      · exact (a t).le
      · exact (b t).le
    norm_num at p1 this ⊢; linarith only [this, p1]
  · have : 13176795 / 8388608 ≤ |F32.val x| := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3fc90fdb ∨ 0x3fc90fdb < ExecFloat.Binary.toNatBits x % 2 ^ 31) with t | t
      · exact (b' t).ge
      · exact (c' t).le
    norm_num at p2 this ⊢; linarith only [this, p2]

/-! ## The value -/

/-- `cos X ≥ 2^-24` for `|X| ≤ π/2 - 7.5·10^-8`. -/
theorem cos_low {X : ℝ} (h : |X| ≤ Real.pi / 2 - 75 / 10 ^ 9) : 1 / 2 ^ 24 ≤ Real.cos X := by
  have p := Real.pi_pos
  have a : Real.cos (Real.pi / 2 - 75 / 10 ^ 9) ≤ Real.cos |X| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg X) (by linarith only [p]) h
  rw [Real.cos_abs, Real.cos_pi_div_two_sub] at a
  have b := Real.sin_gt_sub_cube (x := 75 / 10 ^ 9) (by norm_num)
  refine le_trans ?_ (b.le.trans a)
  norm_num

/-- What the core promises, on `CorIn`. -/
def CorOK (G : ℝ → ℝ → ℝ) (cor : Cor) : Prop :=
  ∀ (m σ : ℝ) (c q s2 mf m1 : Binary64), CorIn m σ c q s2 mf m1 → 0 < σ →
    ∃ F, G m (Real.arcsin √σ) = √σ * F ∧ Cl (cor c q s2 mf m1) F

variable {G : ℝ → ℝ → ℝ} {cor : Cor} {one : One} {sinD cosD : Binary64 → Binary64}

theorem SC.sin2 {s c : Binary64} {X : ℝ} (h : SC s c X) : 0 < Real.sin X ^ 2 := by
  have : Real.sin X ≠ 0 := fun h0 => by have := h.ls; rw [h0, abs_zero] at this; norm_num at this
  positivity

/-- `|X| < π/2`, `|k| ≤ 1`. -/
theorem shF_small (hC : CorOK G cor) {m : ℝ} (hneg : ∀ r, G m (-r) = -G m r) {x : Binary32} (hx : F32.Fin32 x) {s c mf m1 : Binary64}
    (h : SC s c (F32.val x)) (hm : MM mf m1 m) (hp : ax x < 0x3fc90fdb#32) : Pow.Close32 (shF cor x s c mf m1) (G m (F32.val x)) 0 := by
  have hX := (ax_pi hx).1 hp
  have hc := cos_low hX
  have c0 : 0 < Real.cos (F32.val x) := lt_of_lt_of_le (by positivity) hc
  have cs := Real.sin_sq_add_cos_sq (F32.val x)
  have q0 : 1 / 2 ^ 48 ≤ 1 - m * Real.sin (F32.val x) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hm.h1 (sq_nonneg (Real.sin (F32.val x)))
    have c2 := pow_le_pow_left₀ (by positivity) hc 2
    norm_num at c2 ⊢; linarith only [this, c2, cs]
  have hcA := ((abs_ap h.fc h.ec h.lc (Real.abs_cos_le_one _)).1 c0).1
  obtain ⟨F, hF, hA⟩ := hC m _ _ _ _ _ _ (corIn_of h hm q0 (by rwa [abs_of_pos c0])) h.sin2
  unfold shF
  rw [ite_eq_left hp]
  exact smF_spec hneg h (by linarith only [hX]) hF hA

/-- `|X| > π/2`, `|k| < 1`. -/
theorem shF_big (hC : CorOK G cor) {m : ℝ} (hG : Amp (G m)) (hm1 : 1 / 2 ^ 24 ≤ 1 - m) {x : Binary32} (hx : F32.Fin32 x) {s c mf m1 : Binary64}
    (h : SC s c (F32.val x)) (hm : MM mf m1 m) (hp : ¬ax x < 0x3fc90fdb#32) : Pow.Close32 (shF cor x s c mf m1) (G m (F32.val x)) 0 := by
  have hX := (ax_pi hx).2 hp
  obtain ⟨fX, eX⟩ := ext_spec hx
  have q0 : 1 / 2 ^ 48 ≤ 1 - m * Real.sin (F32.val x) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (F32.val x)) hm.m0
    norm_num at hm1 ⊢; linarith only [this, hm1]
  obtain ⟨p, n⟩ := abs_ap h.fc h.ec h.lc (Real.abs_cos_le_one _)
  have hcA : Ap 1024 64 (if c < d64 0 then -c else c) |Real.cos (F32.val x)| := by
    obtain ⟨f0, e0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    have e0' : val (d64 0) = 0 := by exact_mod_cast e0
    have c0 : Real.cos (F32.val x) ≠ 0 := fun h0 => by have := h.lc; rw [h0, abs_zero] at this; norm_num at this
    rcases lt_or_gt_of_ne c0 with t | t
    · rw [ite_eq_left ((lt_iff h.fc f0).2 (by rw [e0']; exact (n t).2)), abs_of_neg t]; exact (n t).1
    · rw [ite_eq_right (fun u => absurd ((lt_iff h.fc f0).1 u) (by rw [e0']; exact (p t).2.not_gt)), abs_of_pos t]; exact (p t).1
  obtain ⟨F, hF, hA⟩ := hC m _ _ _ _ _ _ (corIn_of h hm q0 hcA) h.sin2
  obtain ⟨Fk, hFk, hK⟩ := hC m _ _ _ _ _ _ (corIn_K hm hm1) one_pos
  rw [Real.sqrt_one, Real.arcsin_one, one_mul] at hFk
  unfold shF
  rw [ite_eq_right hp]
  have b : |val (extF x)| ≤ 2 ^ 128 := by
    rw [eX]; have := (F32.abs_val_lt x hx).le; rwa [show (128 : ℤ) = ((128 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
  rw [← eX] at h hF ⊢
  exact bgF_spec hG fX h (by rw [eX]; exact hX) b hF hA hFk hK

/-- `|k| < 1`, at a sine and cosine. -/
theorem shF_spec (hC : CorOK G cor) (hG : ∀ m, 0 ≤ m → m < 1 → Amp (G m)) {k x : Binary32} (hk : F32.Fin32 k) (hk1 : |F32.val k| < 1)
    (hx : F32.Fin32 x) {s c : Binary64} (h : SC s c (F32.val x)) :
    Pow.Close32 (shF cor x s c (sqK k) (d64 0x3ff0000000000000 - sqK k)) (G (F32.val k ^ 2) (F32.val x)) 0 := by
  obtain ⟨hm, l⟩ := mm_of hk hk1.le
  have l := l hk1
  have ha := hG (F32.val k ^ 2) (sq_nonneg _) (by linarith only [l, show (0 : ℝ) < 1 / 2 ^ 24 by positivity])
  by_cases hp : ax x < 0x3fc90fdb#32
  · exact shF_small hC ha.neg hx h hm hp
  · exact shF_big hC ha l hx h hm hp

private theorem far_word {x : Binary32} (hx : F32.Fin32 x) : ¬0x7f800000#32 < ax x ∧ ¬0x7f7fffff#32 < ax x := by
  have := F32.word_fin hx
  rw [lt_ax, lt_ax, show (0x7f800000#32).toNat = 0x7f800000 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  omega

section

variable {p q : ℤ} (hs : SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9)
include hs hc hp hq

/-- **`|k| < 1`, `|φ| ≥ 2^-12`.** -/
theorem ellF_reg (b : Bool) (hC : CorOK G cor) (hG : ∀ m, 0 ≤ m → m < 1 → Amp (G m)) {k x : Binary32} (hk : F32.Fin32 k) (hk1 : |F32.val k| < 1)
    (hx : F32.Fin32 x) (hx1 : 1 / 2 ^ 12 ≤ |F32.val x|) :
    Pow.Close32 (ellF b cor one sinD cosD k x) (G (F32.val k ^ 2) (F32.val x)) 0 := by
  have w1 := (ax_one hk).1 hk1
  have w1' := ax_lt.1 w1
  rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at w1'
  unfold ellF
  by_cases h : b = true ∧ ax k < 0x3f800000#32 ∧ rwIn false x
  · rw [ite_eq_left h]; exact shF_spec hC hG hk hk1 hx (row_SC h.2.2)
  · rw [ite_eq_right h]; unfold othF
    obtain ⟨f1, f2⟩ := far_word hx
    rw [ite_eq_right (by rw [lt_ax, show (0x3f800000#32).toNat = 0x3f800000 from rfl]; omega), ite_eq_right f1,
      ite_eq_right (by rw [ax_tiny hx]; exact hx1.not_gt), ite_eq_right f2,
      ite_eq_right (by rw [lt_ax, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl]; omega)]
    exact shF_spec hC hG hk hk1 hx (sc_of_p9 hs hc hp hq hx (le_trans (by norm_num) hx1))

/-- **`|k| = 1`, `|φ| ≥ 2^-12`.** -/
theorem ellF_one (b : Bool) {k x : Binary32} (hk : F32.Fin32 k) (hk1 : |F32.val k| = 1) (hx : F32.Fin32 x) (hx1 : 1 / 2 ^ 12 ≤ |F32.val x|) :
    ∃ s c : Binary64, SC s c (F32.val x) ∧
      ellF b cor one sinD cosD k x = one x s c (sqK k) (d64 0x3ff0000000000000 - sqK k) := by
  have w1 := (ax_one hk).2.1 hk1
  refine ⟨_, _, sc_of_p9 hs hc hp hq hx (le_trans (by norm_num) hx1), ?_⟩
  unfold ellF
  rw [ite_eq_right (fun h => by have := ax_lt.1 h.2.1; rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega)]
  unfold othF
  obtain ⟨f1, f2⟩ := far_word hx
  rw [ite_eq_right (by rw [lt_ax, show (0x3f800000#32).toNat = 0x3f800000 from rfl]; omega), ite_eq_right f1,
    ite_eq_right (by rw [ax_tiny hx]; exact hx1.not_gt), ite_eq_right f2,
    ite_eq_left (by rw [lt_ax, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl]; omega)]

end

/-- **`|k| ≤ 1`, `|φ| < 2^-12` or infinite**: `φ`. -/
theorem ellF_id (b : Bool) {k x : Binary32} (hk : F32.Fin32 k) (hk1 : |F32.val k| ≤ 1)
    (hx : F32.Fin32 x ∧ |F32.val x| < 1 / 2 ^ 12 ∨ x = F32.inf32 ∨ x = F32.ninf32) : ellF b cor one sinD cosD k x = x := by
  have w1 : ExecFloat.Binary.toNatBits k % 2 ^ 31 ≤ 0x3f800000 := by
    rcases hk1.lt_or_eq with h | h
    · exact (ax_lt.1 ((ax_one hk).1 h)).le
    · exact ((ax_one hk).2.1 h).le
  have w2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 ∨ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by
    rcases hx with ⟨hx, h⟩ | rfl | rfl
    · exact .inl (ax_lt.1 ((ax_tiny hx).2 h))
    · exact .inr (by decide +kernel)
    · exact .inr (by decide +kernel)
  unfold ellF
  rw [ite_eq_right (fun h => by
    have hx := rwW_in h.2.2
    have l := F32.word_fin hx.1
    have := ax_tiny hx.1
    rcases w2 with w2 | w2
    · have t := this.1 (ax_lt.2 w2)
      have := hx.2.1 rfl
      norm_num at t this; linarith only [t, this]
    · omega)]
  unfold othF
  rw [ite_eq_right (by rw [lt_ax, show (0x3f800000#32).toNat = 0x3f800000 from rfl]; omega),
    ite_eq_right (by rw [lt_ax, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega)]
  rcases w2 with w2 | w2
  · rw [ite_eq_left (ax_lt.2 w2)]
  · rw [ite_eq_right (by rw [ax_lt, show (0x39800000#32).toNat = 0x39800000 from rfl]; omega),
      ite_eq_left (by rw [lt_ax, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]; omega)]

/-- **`|k| > 1` or a NaN.** -/
theorem ellF_nan (b : Bool) {k x : Binary32} (h : ¬(F32.Fin32 k ∧ |F32.val k| ≤ 1) ∨ ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (ellF b cor one sinD cosD k x) = true := by
  have w : 0x3f800000 < ExecFloat.Binary.toNatBits k % 2 ^ 31 ∨ ¬F32.Fin32 x := by
    rcases h with h | h
    · left
      by_cases hk : F32.Fin32 k
      · have := (ax_one hk).2.2 (not_le.1 fun h1 => h ⟨hk, h1⟩)
        exact lt_ax.1 this
      · have := mt (F32.fin_of_magword (x := k)) hk
        omega
    · exact .inr (F32.nan_not_fin h)
  unfold ellF
  rw [ite_eq_right (fun t => by
    rcases w with w | w
    · have := ax_lt.1 t.2.1; rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega
    · exact w (rwW_in t.2.2).1)]
  unfold othF
  by_cases w1 : 0x3f800000#32 < ax k
  · rw [ite_eq_left w1]; exact F32.nan32_isNaN
  · rw [ite_eq_right w1]
    have hx : ExecFloat.Binary.isNaN x = true := by
      rcases h with h | h
      · exfalso; apply w1; rw [lt_ax]
        rcases w with w | w
        · exact w
        · by_cases hk : F32.Fin32 k
          · exact lt_ax.1 ((ax_one hk).2.2 (not_le.1 fun h1 => h ⟨hk, h1⟩))
          · have := mt (F32.fin_of_magword (x := k)) hk
            rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl]; omega
      · exact h
    have : 0x7f800000#32 < ax x := by
      rw [lt_ax, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
      by_contra hc
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∨ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000) with t | t
      · exact F32.nan_not_fin hx (F32.fin_of_magword t)
      · rw [(F32.inf_of_magword t).2] at hx; exact Bool.noConfusion hx
    rw [ite_eq_left this]; exact F32.nan32_isNaN

/-- `φ` for a tiny one. -/
theorem close_id {x : Binary32} (hx : F32.Fin32 x) {v : ℝ} (h : |F32.val x - v| ≤ 1 / 2 ^ 24 * |v|) : Pow.Close32 x v 0 := by
  refine .inl ⟨hx, ?_⟩
  have := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this
  rw [zpow_zero, one_mul]; exact h.trans this

end Mathri.Special.Ellint1.F32
