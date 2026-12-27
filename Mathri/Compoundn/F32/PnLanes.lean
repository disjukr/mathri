/-
The core of the binary32 `compoundnf_pN` (`Mathri.Compoundn.czCore`) as a program for lanes, as
`Mathri.Pow.pzIR1`: one call of the fallback, as a function of vectors. The fallback is a whole
`compoundnf` of binary32 results, whose magnitude the core takes; it need only keep the promise at
the program's accuracy.
-/
module

public import Mathri.Compoundn.F32.PnFn
public import Mathri.Compoundn.F32.PnSpec
import Mathri.F32.Word
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.F32 Mathri.Pow Mathri.Log1p FloatLib.Floats

/-- The magnitude of what `slow` returns on `(x, n)`. -/
def czMag (slow : Binary32 → BitVec 64 → Binary32) (x : Binary32) (n : BitVec 64) : BitVec 32 :=
  wordOf (ExecFloat.Binary.abs (slow x n))

/-- `czCoreIR` with one call of the fallback: `t = 128`, which the gate rejects, off the fast
test. -/
def czCoreIR1 (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String)
    (slow : Exp [.u64, .f32] .f32) : Exp [.u64, .f32] .u32 :=
  .note (.rem "Fast path in binary32, for 2^-24 <= |x| < 2^23. t = (float)n * log2(1 + x), two") <|
  .note (.rem "roundings, and 128 for every other x.") <|
  .let_ "t" (.ite (.let_ "" (v# 1) l1p32TestIR) (.mul (.cvt (v# 0)) (.let_ "" (v# 1) lg))
    (.f32 0x43000000))
  -- [t, n, x]
  (.note (.rem "2^t by the fast path of exp2f while |t| < 125, else the other program.") <|
   .ite (pzGateIR (v# 0)) (.bits (Exp2.e2pFastIR ker))
     (.bits (.abs (.call (ps := [.f32, .u64]) (params := ["x", "n"]) name .dontCare slow
       (.tcons (v# 2) (.tcons (v# 1) .tnil))))))

/-- The call of the core on `(x, n)`, as the C function `cname`. -/
def czCallIR1 (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (cname name : String)
    (slow : Exp [.u64, .f32] .f32) {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) :
    Exp Γ .u32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) cname .hot (czCoreIR1 lg ker name slow)
    (.tcons x (.tcons n .tnil))

private theorem gate_off : pzGate (ExecFloat.Binary.ofNatBits 0x43000000) = false := by decide

theorem czCallIR1_ok {lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {Lg K : Binary32 → Binary32}
    (hl : PzOK lg Lg) (hk : PzOK ker K) (cname name : String) {slow : Exp [.u64, .f32] .f32}
    {slowF : Binary32 → BitVec 64 → Binary32}
    (hs : ∀ x n, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      slowF x n) :
    CmMagOK (fun x n => czCallIR1 lg ker cname name slow x n) (czCore Lg K (czMag slowF)) := by
  intro Γ' x n ρ
  have he : ∀ {Δ : List Ty} (a : Binary32) (ρ : Env Δ),
      (Exp2.e2pFastIR (Γ := Δ) ker).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
        Exp2.e2pFast K a := fun a ρ => e2pFastIR_ok hk a ρ
  have hb : ∀ (a : Binary32) (m : BitVec 64),
      (czCoreIR1 lg ker name slow).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons m (.cons a .nil)) = czCore Lg K (czMag slowF) a m := by
    intro a m
    have hg : ∀ {Γ : List Ty} (ρ : Env Γ) (b : Exp Γ .f32),
        (pzGateIR b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
          pzGate (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ b => rfl
    have ht : (l1p32TestIR (Γ := [.u64, .f32])).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons a (.cons m (.cons a .nil))) = decide (l1p32Test a = 1#32) := by
      simp only [l1p32TestIR, Exp.evalP, Env.get, l1p32Test, decide_eq_true_eq]
      rfl
    simp only [czCoreIR1, Exp.evalP, Env.get, hg, hl, he, ht]
    unfold czCore czMag
    rw [← hs]
    by_cases h : l1p32Test a = 1#32
    · simp only [h, decide_true, ite_true]
      rfl
    · simp only [h, decide_false, ite_false, Bool.false_eq_true, gate_off]
      rfl
  exact hb _ _

/-- The magnitude of a result close to a non-negative value is close to it. -/
theorem close32_abs {z : Binary32} {r : ℝ} {p : ℤ} (h : Close32 z r p) (hr : 0 ≤ r) :
    (wordOf (ExecFloat.Binary.abs z)).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (wordOf (ExecFloat.Binary.abs z))) r p := by
  refine ⟨by rw [wordOf_toNat, F32.toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num), ?_⟩
  rw [ofW32_wordOf]
  rcases h with ⟨hf, hb⟩ | ⟨e, hm⟩
  · refine Or.inl ⟨abs_fin hf, ?_⟩
    rw [val_abs hf]
    have := abs_abs_sub_abs_le_abs_sub (val z) r
    rw [abs_of_nonneg hr] at this
    exact this.trans hb
  · refine Or.inr ⟨?_, hm⟩
    have e' : infOf32 r = ExecFloat.Binary.ofNatBits 0x7f800000 := by
      unfold infOf32; rw [ite_eq_right (not_lt.2 hr)]
    rw [e, e']
    decide

/-- **`compoundnf` with the fallback of `czCoreIR1`** keeps the promise that the program around a
faithful core keeps, when the fallback `s` keeps it too. -/
theorem compoundnSpec32_czMag {Lg K : Binary32 → Binary32} {slow0 : Binary32 → BitVec 64 → BitVec 32}
    {s : Binary32 → BitVec 64 → Binary32} {N : ℤ}
    (h0 : ∀ x n, CompoundnDom32 x n → (czCore Lg K slow0 x n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (czCore Lg K slow0 x n)) ((1 + val x) ^ n.toInt) N)
    (hs : CompoundnSpec32 s N) : CompoundnSpec32 (cmfG (czCore Lg K (czMag s))) N := by
  refine ⟨fun x n hd => ?_, cmfG_ends _⟩
  rw [cmfG_dom _ hd]
  have e : czCore Lg K (czMag s) x n = czCore Lg K slow0 x n ∨
      czCore Lg K (czMag s) x n = czMag s x n := by
    unfold czCore
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl]
  rcases e with e | e <;> rw [e]
  · exact (h0 x n hd).2
  · have h1 := hd.2.1
    exact (close32_abs (hs.1 x n hd) (zpow_nonneg (by linarith only [h1]) _)).2

end Mathri.Compoundn
