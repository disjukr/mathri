/-
The kernels of `powB` as programs (`kj_eval`, `ky_eval`, `call_pow`), read by `Mathri.Special.BesselN.F64.Run`.
-/
module

public import Mathri.Special.BesselN.F64.SmallSum
public import Mathri.Special.BesselN.F64.SmallFn

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Special.BesselJ.F64
open Mathri.IR.SL (word Ctx)
open Mathri.Special.Expint.F64 (bw)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

private theorem kj_ok (b : Bool) : kerOk 3 pjLd (pjK b) = true := by cases b <;> decide +kernel
private theorem ky_ok (b : Bool) : kerOk 3 pyLd (pyK b) = true := by cases b <;> decide +kernel
private theorem kp_ok (b : Bool) : kerOk 5 [] (fun a _ => powK b a) = true := by cases b <;> decide +kernel

private theorem ldj : ∀ n < 16, 2 ≤ n → (List.range 23).map (fun k => (ProgData.SmallJ.getD ((((BitVec.ofNat 32 n - 2#32) <<< 5) + BitVec.ofNat 32 k).toNat % ProgData.SmallJ.length) 0).toNat) =
    (List.range 23).map (smJ n) := by decide +kernel
private theorem ldy : ∀ n < 16, 2 ≤ n → (List.range 16).map (fun k => (ProgData.SmallY.getD ((((BitVec.ofNat 32 n - 2#32) <<< 4) + BitVec.ofNat 32 k).toNat % ProgData.SmallY.length) 0).toNat) =
    (List.range 16).map (smY n) := by decide +kernel
private theorem ldy' : ∀ n < 16, 2 ≤ n → [23, 24].map (fun k => (ProgData.SmallJ.getD ((((BitVec.ofNat 32 n - 2#32) <<< 5) + BitVec.ofNat 32 k).toNat % ProgData.SmallJ.length) 0).toNat) =
    [23, 24].map (smJ n) := by decide +kernel

private theorem ldW_j {n : ℕ} (h : n ≤ 15) (h2 : 2 ≤ n) : ldW pjLd (BitVec.ofNat 32 n - 2#32) = ((List.range 23).map (smJ n)).map word := by
  rw [← ldj n (by omega) h2]; rfl
private theorem ldW_y {n : ℕ} (h : n ≤ 15) (h2 : 2 ≤ n) : ldW pyLd (BitVec.ofNat 32 n - 2#32) = ((List.range 16).map (smY n)).map word ++ ([23, 24].map (smJ n)).map word := by
  rw [← ldy n (by omega) h2, ← ldy' n (by omega) h2]; rfl

/-- The environment of the kernels of the rows. -/
abbrev renv (n : ℕ) (x : Binary64) (P : Binary64 × Binary64) : Env (Ctx [.u32] 3) :=
  .cons P.2 (.cons P.1 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n - 2#32) .nil)))

theorem kj_eval (b : Bool) {n : ℕ} (h : n ≤ 15) (h2 : 2 ≤ n) (x : Binary64) (P : Binary64 × Binary64) :
    (kerE 3 2 pjLd (pjK b)).evalP rw32 (renv n x P) = tP (jkV b n x P) := by
  obtain ⟨r, hr, e⟩ := kerE_eval (k := 2) (kj_ok b) rfl (ρ := renv n x P) (as := [x, P.1, P.2]) rfl rfl (P := fun r => r = two2 (jkV b n x P)) fun g ts h1 h3 => by
    have k := pjK_w (g := g) (b := b) (.v 0) (.v 1) (.v 2) ts
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 3 = [0, 1, 2] from rfl] at h1
    obtain ⟨g0, g1, g2⟩ := h1
    rw [h3, show ixV 3 (renv n x P) = BitVec.ofNat 32 n - 2#32 from rfl, ldW_j h h2, g0, g1, g2] at k
    exact k
  rw [e, hr]; rfl

theorem ky_eval (b : Bool) {n : ℕ} (h : n ≤ 15) (h2 : 2 ≤ n) (x : Binary64) (P : Binary64 × Binary64) :
    (kerE 3 2 pyLd (pyK b)).evalP rw32 (renv n x P) = tP (ykV b n x P) := by
  obtain ⟨r, hr, e⟩ := kerE_eval (k := 2) (ky_ok b) rfl (ρ := renv n x P) (as := [x, P.1, P.2]) rfl rfl (P := fun r => r = two2 (ykV b n x P)) fun g ts h1 h3 => by
    have k := pyK_w (g := g) b (.v 0) (.v 1) (.v 2) ts
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 3 = [0, 1, 2] from rfl] at h1
    obtain ⟨g0, g1, g2⟩ := h1
    rw [h3, show ixV 3 (renv n x P) = BitVec.ofNat 32 n - 2#32 from rfl, ldW_y h h2, g0, g1, g2] at k
    exact k
  rw [e, hr]; rfl

/-- 2 for a bit of `n`, else 0. -/
def bV (n i : ℕ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((((if i = 0 then BitVec.ofNat 32 n else BitVec.ofNat 32 n >>> i) : BitVec 32) &&& 1#32).setWidth 64) <<< 62).toNat

private theorem bits_ok : ∀ n < 16, n = (if word 0 < bV n 0 then 1 else 0) + (if word 0 < bV n 1 then 2 else 0) + (if word 0 < bV n 2 then 4 else 0) + (if word 0 < bV n 3 then 8 else 0) := by
  decide +kernel

/-- `t^n`. -/
def ptV (b : Bool) (n : ℕ) (t : Binary64) : Binary64 × Binary64 := powV b t (word 0 < bV n 0) (word 0 < bV n 1) (word 0 < bV n 2) (word 0 < bV n 3)

theorem ptV_ok (b : Bool) {n : ℕ} (hn : n ≤ 15) {t : Binary64} (ft : Fin64 t) (h1 : 1 ≤ val t) (h2 : val t ≤ 2) : RelP (ptV b n t) (val t ^ n) 40 :=
  powV_ok b ft h1 h2 (bits_ok n (by omega))

private theorem kp_eval (b : Bool) (n : ℕ) (t : Binary64) :
    (kerP 5 2 (powK b)).evalP rw32 (.cons (bV n 3) (.cons (bV n 2) (.cons (bV n 1) (.cons (bV n 0) (.cons t .nil))))) = tP (ptV b n t) := by
  obtain ⟨r, hr, e⟩ := kerP_eval (k := 2) (kp_ok b) (ρ := .cons (bV n 3) (.cons (bV n 2) (.cons (bV n 1) (.cons (bV n 0) (.cons t .nil))))) (as := [t, bV n 0, bV n 1, bV n 2, bV n 3])
    rfl rfl (P := fun r => r = two2 (ptV b n t)) fun g h1 => by
    have k := powK_w (g := g) (b := b) (.v 0) (.v 1) (.v 2) (.v 3) (.v 4)
    simp only [List.cons.injEq, and_true, List.map_cons, List.map_nil, show List.range 5 = [0, 1, 2, 3, 4] from rfl] at h1
    obtain ⟨g0, g1, g2, g3, g4⟩ := h1
    rw [g0, g1, g2, g3, g4] at k
    exact k
  rw [e, hr]; rfl

private theorem bitE_ev {Γ : List Ty} (m : Exp Γ .u32) (i : ℕ) (ρ : Env Γ) {n : ℕ} (h : m.evalP rw32 ρ = BitVec.ofNat 32 n) : (bitE m i).evalP rw32 ρ = bV n i := by
  have e : (bitE m i).evalP rw32 ρ = ExecFloat.Binary.ofNatBits ((((if i = 0 then m.evalP rw32 ρ else (m.evalP rw32 ρ : BitVec 32) >>> i : BitVec 32) &&& 1#32).setWidth 64) <<< 62).toNat := by
    unfold bitE; split_ifs <;> rfl
  rw [e, h]; rfl

/-- The call of `powK`, on `[i, ne, t, …]` with `n` as the value 7. -/
theorem call_pow (b : Bool) (n : ℕ) (t x : Binary64) (i : BitVec 32) (N e u : BitVec 64) (s : Bool) (nm : String) (h : Inline) (p : List String) :
    (Exp.call (Γ := [.u32, .u64, .f64, .u64, .u64, .bool, .f64, .u32]) (ps := f64s 5) nm h (kerP 5 2 (powK b))
      (.tcons (v# 2) (.tcons (bitE (v# 7) 0) (.tcons (bitE (v# 7) 1) (.tcons (bitE (v# 7) 2) (.tcons (bitE (v# 7) 3) .tnil))))) p).evalP rw32
      (.cons (t := .u32) i (.cons (t := .u64) N (.cons t (.cons (t := .u64) e (.cons (t := .u64) u (.cons (t := .bool) s (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil)))))))) =
      tP (ptV b n t) := by
  refine (call_ev (ps := [.f64, .f64, .f64, .f64, .f64]) _ _ _ _ _ _).trans ?_
  refine Eq.trans (congrArg (fun ρ : Env (Ctx [] 5) => (kerP 5 2 (powK b)).evalP rw32 ρ) ?_) (kp_eval b n t)
  have c : ∀ {a a' b b' c c' d d' : Binary64}, a = a' → b = b' → c = c' → d = d' →
      (Env.cons (t := .f64) a (.cons (t := .f64) b (.cons (t := .f64) c (.cons (t := .f64) d (.cons (t := .f64) t .nil)))) : Env (Ctx [] 5)) = .cons a' (.cons b' (.cons c' (.cons d' (.cons t .nil)))) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  exact c (bitE_ev _ 3 _ rfl) (bitE_ev _ 2 _ rfl) (bitE_ev _ 1 _ rfl) (bitE_ev _ 0 _ rfl)

end Mathri.Special.BesselN.F64
