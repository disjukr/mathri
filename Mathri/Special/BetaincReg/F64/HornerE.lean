/-
Horner's scheme for the tables of the binary64 `betainc_reg`: its values (`hF`, `hF0`), a bound of their rounding errors that the kernel
computes (`hA`, `hA0`, on the bounds `Mathri.IR.SL.AV`), and the coefficients as integers over `2^130` (`iv`).
-/
module

public import Mathri.Special.BetaincReg.Dual
public import Mathri.Special.F64.DqPr
public import Mathri.Special.F64.SlPoly
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Values -/

section
variable {β : Type}

/-- `Σ_k (r l_k)·x^k`. -/
noncomputable def hR (x : ℝ) (r : β → ℝ) (l : List β) : ℝ := l.foldr (fun a q => r a + x * q) 0

/-- `hR` in doubles, from the last term. -/
def hF (b : Bool) (s : Binary64) (F : β → Binary64) : List β → Binary64
  | [] => d64 0
  | [a] => F a
  | a :: l => pFm b (hF b s F l) s (F a)

/-- `hR` in doubles, from `0`. -/
def hF0 (b : Bool) (s : Binary64) (F : β → Binary64) (l : List β) : Binary64 := l.foldr (fun a q => pFm b q s (F a)) (d64 0)

/-! ## Bounds -/

/-- The bounds of `u·s + c`. -/
def stA (b : Bool) (u s c : SL.AV) : Option SL.AV :=
  (SL.absRun polyCfg (if b then [.fma (.v 0) (.v 1) (.v 2)] else [.mul (.v 0) (.v 1), .add (.v 0) (.v 3)]) [u, s, c]).bind List.head?

def hA (b : Bool) (s : SL.AV) (F : β → Option SL.AV) : List β → Option SL.AV
  | [] => some ⟨0, 0, 0, 0, 0⟩
  | [a] => F a
  | a :: l => (hA b s F l).bind fun u => (F a).bind fun c => stA b u s c

def hA0 (b : Bool) (s : SL.AV) (F : β → Option SL.AV) (l : List β) : Option SL.AV :=
  l.foldr (fun a q => q.bind fun u => (F a).bind fun c => stA b u s c) (some ⟨0, 0, 0, 0, 0⟩)

theorem cfg_ok : polyCfg.Ok 1 :=
  ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold polyCfg; push_cast; norm_num, .inr (by simp [polyCfg])⟩

variable {u s c : SL.AV} {x y z : Binary64} {X Y Z : ℝ}

theorem stA_good {b : Bool} {v : SL.AV} (hu : u.Good 1 x X) (hs : s.Good 1 y Y) (hc : c.Good 1 z Z) (h : stA b u s c = some v) :
    v.Good 1 (pFm b x y z) (Z + Y * X) := by
  obtain ⟨rs, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t, rfl⟩ : ∃ t, rs = v :: t := by
    cases rs with
    | nil => simp at h2
    | cons a t => exact ⟨t, by simp at h2; rw [h2]⟩
  have g : SL.Goods 1 [u, s, c] [x, y, z] [X, Y, Z] := ⟨hu, hs, hc, trivial⟩
  cases b
  · have k := SL.absRun_last cfg_ok g h1
    simp only [Bool.false_eq_true, ite_false, SL.run, SL.irun, SL.Op.eval, SL.Op.ideal, SL.Arg.get, SL.Arg.ideal] at k
    have e : X * Y + Z = Z + Y * X := by ring
    simpa [pFm, e] using k
  · have k := SL.absRun_last cfg_ok g h1
    simp only [ite_true, SL.run, SL.irun, SL.Op.eval, SL.Op.ideal, SL.Arg.get, SL.Arg.ideal] at k
    have e : X * Y + Z = Z + Y * X := by ring
    simpa [pFm, e] using k

theorem zero_good : (⟨0, 0, 0, 0, 0⟩ : SL.AV).Good 1 (d64 0) 0 := by
  have h := SL.cst_good (ρ := 1) (a := ⟨0, 0, 0, 0, 0⟩) 0 rfl
  rwa [SL.word_zero.2] at h

theorem hA_good {b : Bool} {F : β → Option SL.AV} {f : β → Binary64} {r : β → ℝ} (hs : s.Good 1 y Y)
    (hF' : ∀ a v, F a = some v → v.Good 1 (f a) (r a)) :
    ∀ (l : List β) {v : SL.AV}, hA b s F l = some v → v.Good 1 (hF b y f l) (hR Y r l)
  | [], v, h => by
    obtain rfl := Option.some.inj h
    exact zero_good
  | [a], v, h => by
    have := hF' a v h
    simpa [hF, hR] using this
  | a :: c :: l, v, h => by
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    exact stA_good (hA_good hs hF' (c :: l) h1) hs (hF' a w h3) h4

theorem hA0_good {b : Bool} {F : β → Option SL.AV} {f : β → Binary64} {r : β → ℝ} (hs : s.Good 1 y Y)
    (hF' : ∀ a v, F a = some v → v.Good 1 (f a) (r a)) :
    ∀ (l : List β) {v : SL.AV}, hA0 b s F l = some v → v.Good 1 (hF0 b y f l) (hR Y r l)
  | [], v, h => by
    obtain rfl := Option.some.inj h
    exact zero_good
  | a :: l, v, h => by
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    exact stA_good (hA0_good hs hF' l h1) hs (hF' a w h3) h4

/-! ## Tables of integers -/

theorem hR_tab (x : ℝ) (r : β → ℝ) : ∀ l : List β, tab Alg.re x r l = hR x r l
  | [] => by simp [tab, hR, Alg.re]
  | [a] => by simp [tab, hR]
  | a :: c :: l => by
    have := hR_tab x r (c :: l)
    simp only [tab, Alg.re] at this ⊢
    rw [this]; rfl

/-- A common factor. -/
theorem hR_smul (x k : ℝ) {r r' : β → ℝ} : ∀ {l : List β}, (∀ a ∈ l, r a = k * r' a) → hR x r l = k * hR x r' l
  | [], _ => by simp [hR]
  | a :: l, h => by
    have := hR_smul x k (l := l) fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [hR, List.foldr_cons] at this ⊢
    rw [this, h a List.mem_cons_self]; ring

theorem hR_map {γ : Type} (x : ℝ) (r : γ → ℝ) (g : β → γ) (l : List β) : hR x r (l.map g) = hR x (fun a => r (g a)) l := by
  simp [hR, List.foldr_map]

end

/-- `2^130` times the value of a word. -/
def iv (w : BitVec 64) : ℤ :=
  let n := w.toNat
  let M : ℕ := (2 ^ 52 + n % 2 ^ 52) * 2 ^ (n / 2 ^ 52 % 2048 - 945)
  if n = 0 then 0 else if n < 2 ^ 63 then (M : ℤ) else -(M : ℤ)

/-- `iv` is right. -/
def ivOK (w : BitVec 64) : Bool := decodes w.toNat (iv w / 2 ^ 130)

theorem ivOK_spec {w : BitVec 64} (h : ivOK w = true) : (iv w : ℝ) = 2 ^ 130 * val (d64 w.toNat) := by
  have := (of_decodes h).2
  rw [show val (d64 w.toNat) = _ from this]; push_cast; ring

/-- The bounds of a word. -/
def cA (w : BitVec 64) : Option SL.AV := SL.cst w.toNat

theorem cA_good (w : BitVec 64) (v : SL.AV) (h : cA w = some v) : v.Good 1 (d64 w.toNat) (val (d64 w.toNat)) := SL.cst_good _ h

end Mathri.Special.BetaincReg.F64
