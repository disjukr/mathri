/-
What the binary64 `beta` and `lbeta` (docs/beta64.md) have in common around their kernels: the special inputs by the words, the
order of the arguments (`shellIR`, `shell_spec`).
-/
module

public import Mathri.Special.Beta.Spec64
public import Mathri.Special.Beta.F64.IRPart
import Mathri.F64.Interval

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats

variable {Γ : List Ty}

/-- The word, `0` for `-0`: above that of `+∞` for NaN, a negative number and `-∞`. -/
def magW (u : BitVec 64) : BitVec 64 := if u = 0x8000000000000000#64 then 0#64 else u

/-- Finite and positive, by the word. -/
def goodW (u : BitVec 64) : Bool := decide ((u - 1#64).toNat < (0x7fefffffffffffff#64).toNat)

def nanW : ℕ := (0x7ff8000000000000#64).toNat

/-- The arguments that are not both finite and positive, by the larger word `m` and the smaller `n`; `r` for `+∞`. -/
def endsM (r m n : BitVec 64) : Binary64 :=
  if (0x7ff0000000000000#64).toNat < m.toNat then ExecFloat.Binary.ofNatBits nanW
  else if n = 0#64 then
    (if m = 0x7ff0000000000000#64 then ExecFloat.Binary.ofNatBits nanW else ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)
  else ExecFloat.Binary.ofNatBits r.toNat

/-- `endsM` of the two words. -/
def endsF (r : BitVec 64) (ua ub : BitVec 64) : Binary64 :=
  if (magW ua).toNat < (magW ub).toNat then endsM r (magW ub) (magW ua) else endsM r (magW ua) (magW ub)

/-- The function with the kernel `core` on `a ≥ b > 0`. -/
def shellF (core : Binary64 → Binary64 → Binary64) (r : BitVec 64) (a b : Binary64) : Binary64 :=
  if (if goodW (bits64 a) = true then goodW (bits64 b) else false) = true then core (if a < b then b else a) (if a < b then a else b)
  else endsF r (bits64 a) (bits64 b)

/-! ## The program -/

def magIR (u : Var Γ .u64) : Exp Γ .u64 := .ite (.eq (.var u) (.word 0x8000000000000000#64)) (.word 0#64) (.var u)
def nan64IR : Exp Γ .f64 := .ofBits64 (.word 0x7ff8000000000000#64)
def inf64IR : Exp Γ .f64 := .ofBits64 (.word 0x7ff0000000000000#64)

/-- `endsF`, on `[ub, ua]`. -/
def endsIR (r : BitVec 64) : Exp [.u64, .u64] .f64 :=
  .let_ "wa" (magIR (.succ .zero)) <| .let_ "wb" (magIR (.succ .zero)) <|
  .let_ "m" (.ite (.ult (v# 1) (v# 0)) (v# 0) (v# 1)) <| .let_ "n" (.ite (.ult (v# 2) (v# 1)) (v# 2) (v# 1)) <|
  .ite (.ult (.word 0x7ff0000000000000#64) (v# 1)) nan64IR
    (.ite (.eq (v# 0) (.word 0#64)) (.ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) nan64IR inf64IR) (.ofBits64 (.word r)))

theorem endsIR_eval (r ua ub : BitVec 64) : (endsIR r).evalP rwPool (.cons ub (.cons ua .nil)) = endsF r ua ub := by
  unfold endsIR endsF
  refine (let1 (x := magW ua) (by simp only [magIR, magW, Exp.evalP, Env.get, decide_eq_true_eq])).trans
    ((let1 (x := magW ub) (by simp only [magIR, magW, Exp.evalP, Env.get, decide_eq_true_eq])).trans ?_)
  generalize magW ua = a
  generalize magW ub = b
  unfold endsM nan64IR inf64IR nanW
  by_cases h : a.toNat < b.toNat <;> simp only [Exp.evalP, Env.get, h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, decide_eq_true_eq]

/-- `shellF`, on `[b, a]`; the kernel on `[y, x, …]`. -/
def shellIR (name : String) (core : Exp [.f64, .f64, .bool, .u64, .u64, .f64, .f64] .f64) (r : BitVec 64) : Exp [.f64, .f64] .f64 :=
  .let_ "ua" (.bits64 (v# 1)) <| .let_ "ub" (.bits64 (v# 1)) <|
  .ite (.expect (.ite (.ult (.isub (v# 1) (.word 1#64)) (.word 0x7fefffffffffffff#64))
      (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64)) (.bconst false)) true)
    (.let_ "less" (.lt64 (v# 3) (v# 2)) <|
     .let_ "x" (.ite (v# 0) (v# 3) (v# 4)) <| .let_ "y" (.ite (v# 1) (v# 5) (v# 4)) core)
    (.note (.rem "\nA zero, a negative argument, an infinity, NaN.") <|
     .call (ps := [.u64, .u64]) (params := ["ua", "ub"]) name .cold (endsIR r) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem shellIR_eval {name : String} {core : Exp [.f64, .f64, .bool, .u64, .u64, .f64, .f64] .f64} {r : BitVec 64}
    {F : Binary64 → Binary64 → Binary64} (h : ∀ x y ρ, core.evalP rwPool (.cons y (.cons x ρ)) = F x y) (a b : Binary64) :
    (shellIR name core r).evalP rwPool (.cons b (.cons a .nil)) = shellF F r a b := by
  unfold shellIR shellF goodW
  refine (let1 (x := bits64 a) rfl).trans ((let1 (x := bits64 b) rfl).trans ?_)
  have e := endsIR_eval r (bits64 a) (bits64 b)
  have c : ∀ ρ : Env [.bool, .u64, .u64, .f64, .f64], ∀ x y, core.evalP rwPool (.cons y (.cons x ρ)) = F x y := fun ρ x y => h x y ρ
  by_cases ha : (bits64 a - 1#64).toNat < (0x7fefffffffffffff#64).toNat <;>
    by_cases hb : (bits64 b - 1#64).toNat < (0x7fefffffffffffff#64).toNat <;>
      simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, ha, hb, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, c, e, decide_eq_true_eq]

/-! ## The special inputs -/

private theorem bw (x : Binary64) : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x

private theorem eqW (x : Binary64) (c : BitVec 64) : bits64 x = c ↔ ExecFloat.Binary.toNatBits x = c.toNat := by
  rw [← BitVec.toNat_inj, bw]

private theorem mag_w (x : Binary64) :
    (magW (bits64 x)).toNat = if ExecFloat.Binary.toNatBits x = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits x := by
  unfold magW
  have e := eqW x 0x8000000000000000#64
  rw [show (0x8000000000000000#64).toNat = 2 ^ 63 by decide] at e
  by_cases h : bits64 x = 0x8000000000000000#64
  · rw [ite_eq_left h, ite_eq_left (e.1 h)]; rfl
  · rw [ite_eq_right h, ite_eq_right fun k => h (e.2 k), bw]

/-- `endsF` by the values of the words. -/
private theorem ends_cases (r ua ub : BitVec 64) :
    ((2047 * 2 ^ 52 < (magW ua).toNat ∨ 2047 * 2 ^ 52 < (magW ub).toNat ∨ (magW ua).toNat = 0 ∧ (magW ub).toNat = 2047 * 2 ^ 52 ∨
      (magW ua).toNat = 2047 * 2 ^ 52 ∧ (magW ub).toNat = 0) → endsF r ua ub = ExecFloat.Binary.ofNatBits nanW) ∧
    ((magW ua).toNat < 2047 * 2 ^ 52 → (magW ub).toNat < 2047 * 2 ^ 52 → ((magW ua).toNat = 0 ∨ (magW ub).toNat = 0) →
      endsF r ua ub = inf64) ∧
    (0 < (magW ua).toNat → 0 < (magW ub).toNat → (magW ua).toNat ≤ 2047 * 2 ^ 52 → (magW ub).toNat ≤ 2047 * 2 ^ 52 →
      endsF r ua ub = ExecFloat.Binary.ofNatBits r.toNat) := by
  unfold endsF
  generalize magW ua = a
  generalize magW ub = b
  have key : ∀ m n : BitVec 64, n.toNat ≤ m.toNat →
      ((2047 * 2 ^ 52 < m.toNat ∨ n.toNat = 0 ∧ m.toNat = 2047 * 2 ^ 52) → endsM r m n = ExecFloat.Binary.ofNatBits nanW) ∧
      (m.toNat < 2047 * 2 ^ 52 → n.toNat = 0 → endsM r m n = inf64) ∧
      (0 < n.toNat → m.toNat ≤ 2047 * 2 ^ 52 → endsM r m n = ExecFloat.Binary.ofNatBits r.toNat) := by
    intro m n hmn
    unfold endsM
    have I : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := by decide
    have em : m = 0x7ff0000000000000#64 ↔ m.toNat = 2047 * 2 ^ 52 := by rw [← BitVec.toNat_inj, I]
    have en : n = 0#64 ↔ n.toNat = 0 := by rw [← BitVec.toNat_inj]; rfl
    refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
    · by_cases c : 2047 * 2 ^ 52 < m.toNat
      · exact ite_eq_left (by rw [I]; exact c)
      · have h := h.resolve_left c
        rw [ite_eq_right (by rw [I]; exact c), ite_eq_left (en.2 h.1), ite_eq_left (em.2 h.2)]
    · rw [ite_eq_right (by rw [I]; omega), ite_eq_left (en.2 h'), ite_eq_right (by rw [em]; omega)]; rfl
    · rw [ite_eq_right (by rw [I]; omega), ite_eq_right (by rw [en]; omega)]
  by_cases h : a.toNat < b.toNat
  · rw [ite_eq_left h]
    obtain ⟨k1, k2, k3⟩ := key b a h.le
    exact ⟨fun j => k1 (by omega), fun _ j2 j3 => k2 j2 (by omega), fun j1 _ _ j4 => k3 j1 j4⟩
  · rw [ite_eq_right h]
    obtain ⟨k1, k2, k3⟩ := key a b (not_lt.1 h)
    exact ⟨fun j => k1 (by omega), fun j1 _ j3 => k2 j1 (by omega), fun _ j2 j3 _ => k3 j2 j3⟩

private theorem good_iff (x : Binary64) : goodW (bits64 x) = true ↔
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by
  have hw := toNatBits_lt64 x
  unfold goodW
  rw [decide_eq_true_eq, BitVec.toNat_sub, bw, show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff by decide, show (1#64).toNat = 1 by decide]
  omega

private theorem pos_w {x : Binary64} (h : Pos64 x) :
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := word_pos h.1 h.2

private theorem zero_w {x : Binary64} (h : Zero64 x) : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by
  have h1 := sp64_zero h.1 h.2
  have h2 := toNatBits_lt64 x
  omega

private theorem bad_w {x : Binary64} (h : ExecFloat.Binary.isNaN x = true ∨ Neg64 x) :
    ExecFloat.Binary.toNatBits x ≠ 2 ^ 63 ∧ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x := by
  rcases h with h | rfl | ⟨f, h⟩
  · have := sp64_nan_word h; omega
  · rw [show ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 from sp64_ninf_val]; norm_num
  · obtain ⟨h1, -, -, h4⟩ := val_word_sign x f
    have a : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := fun j => absurd (h1 j) (not_le.2 h)
    have b : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := fun j => absurd (h4 j) h.ne
    omega

private theorem inf_w : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val

private theorem nan_ok : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits nanW : Binary64) = true := by decide

theorem shell_ends (core : Binary64 → Binary64 → Binary64) (r : BitVec 64) :
    Ends64 (ExecFloat.Binary.ofNatBits r.toNat) (shellF core r) := by
  have go : ∀ {a b : Binary64}, (goodW (bits64 a) = true → ¬ goodW (bits64 b) = true) → shellF core r a b = endsF r (bits64 a) (bits64 b) :=
    fun {a b} h => by
      unfold shellF
      refine ite_eq_right ?_
      by_cases c : goodW (bits64 a) = true
      · rw [ite_eq_left c]; exact h c
      · rw [ite_eq_right c]; exact Bool.false_ne_true
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩ <;>
    obtain ⟨k1, k2, k3⟩ := ends_cases r (bits64 a) (bits64 b) <;> rw [mag_w, mag_w] at k1 k2 k3
  · have h' : (ExecFloat.Binary.toNatBits a ≠ 2 ^ 63 ∧ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits a) ∨
        (ExecFloat.Binary.toNatBits b ≠ 2 ^ 63 ∧ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits b) := by
      rcases h with h | h | h | h
      exacts [.inl (bad_w (.inl h)), .inr (bad_w (.inl h)), .inl (bad_w (.inr h)), .inr (bad_w (.inr h))]
    rw [go (by rw [good_iff, good_iff]; omega), k1 (by
      rcases h' with h' | h'
      · rw [ite_eq_right h'.1]; exact .inl h'.2
      · rw [ite_eq_right (c := ExecFloat.Binary.toNatBits b = 2 ^ 63) h'.1]; exact .inr (.inl h'.2))]
    exact nan_ok
  · have z : ∀ {x : Binary64}, Zero64 x → (if ExecFloat.Binary.toNatBits x = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits x) = 0 :=
      fun h => by have := zero_w h; split_ifs <;> omega
    rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩ <;> have w := zero_w h
    · rw [go (by rw [good_iff, good_iff, inf_w]; omega), k1 (.inr (.inr (.inl ⟨z h, by rw [inf_w]; rfl⟩)))]; exact nan_ok
    · rw [go (by rw [good_iff, good_iff, inf_w]; omega), k1 (.inr (.inr (.inr ⟨by rw [inf_w]; rfl, z h⟩)))]; exact nan_ok
  · have w : ∀ {x : Binary64}, (Zero64 x ∨ Pos64 x) →
        (if ExecFloat.Binary.toNatBits x = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits x) < 2047 * 2 ^ 52 := fun h => by
      rcases h with h | h
      · have := zero_w h; split_ifs <;> omega
      · have := pos_w h; split_ifs <;> omega
    have z : ∀ {x : Binary64}, Zero64 x → (if ExecFloat.Binary.toNatBits x = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits x) = 0 :=
      fun h => by have := zero_w h; split_ifs <;> omega
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [go (by have := zero_w h; rw [good_iff]; omega)]; exact k2 (w (.inl h)) (w h') (.inl (z h))
    · rw [go (by have := zero_w h'; rw [good_iff, good_iff]; omega)]; exact k2 (w (.inr h)) (w (.inl h')) (.inr (z h'))
  · have w : ∀ {x : Binary64}, (x = inf64 ∨ Pos64 x) →
        0 < (if ExecFloat.Binary.toNatBits x = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits x) ∧
        (if ExecFloat.Binary.toNatBits x = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits x) ≤ 2047 * 2 ^ 52 := fun h => by
      rcases h with rfl | h
      · rw [inf_w]; norm_num
      · have := pos_w h; split_ifs <;> omega
    rcases h with ⟨rfl, h'⟩ | ⟨h, rfl⟩
    · rw [go (by rw [good_iff, inf_w]; omega)]; exact k3 (w (.inl rfl)).1 (w h').1 (w (.inl rfl)).2 (w h').2
    · rw [go (by rw [good_iff, good_iff, inf_w]; omega)]; exact k3 (w (.inr h)).1 (w (.inl rfl)).1 (w (.inr h)).2 (w (.inl rfl)).2

/-- Finite positive arguments, in order: the two of them. -/
theorem shell_pos (core : Binary64 → Binary64 → Binary64) (r : BitVec 64) {a b : Binary64} (ha : Pos64 a) (hb : Pos64 b) :
    ∃ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ Pos64 x ∧ Pos64 y ∧ val y ≤ val x ∧ shellF core r a b = core x y ∧
      betaR (val a) (val b) = betaR (val x) (val y) := by
  have e : shellF core r a b = core (if a < b then b else a) (if a < b then a else b) := by
    unfold shellF
    refine ite_eq_left ?_
    rw [ite_eq_left ((good_iff a).2 (pos_w ha))]; exact (good_iff b).2 (pos_w hb)
  have io := lt_iff ha.1 hb.1
  by_cases h : a < b
  · rw [ite_eq_left h, ite_eq_left h] at e
    exact ⟨b, a, .inr ⟨rfl, rfl⟩, hb, ha, (io.1 h).le, e, betaR_comm _ _⟩
  · rw [ite_eq_right h, ite_eq_right h] at e
    exact ⟨a, b, .inl ⟨rfl, rfl⟩, ha, hb, not_lt.1 fun j => h (io.2 j), e, rfl⟩

end Mathri.Special.Beta.F64
