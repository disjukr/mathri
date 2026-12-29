/-
The halvings of `ellint_1f` in binary64: from `(x, y, z) ≈ (z - σ, z - mσ, z)` to the next, by three square roots, three
sums and three products (`stp`), and `n` of them (`tri`). `tri_spec`: relatively within `8n` units of `2^-52` more than
the first.
-/
module

public import Mathri.Special.Real.EllCarl
public import Mathri.Special.F64.Ap
public import Mathri.IR
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint1.F32

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats

/-- One halving: `√z` and the next `x`, `y`, `z`. -/
def stp (x y z : Binary64) : Binary64 × Binary64 × Binary64 × Binary64 :=
  let X := ExecFloat.Binary.sqrt x
  let Y := ExecFloat.Binary.sqrt y
  let Z := ExecFloat.Binary.sqrt z
  (Z, (X + Y) * (X + Z), (X + Y) * (Y + Z), (X + Z) * (Y + Z))

/-- On `[z, y, x]`. -/
def stpIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64, .f64]) :=
  .let_ "rx" (.sqrt64 (v# 2)) <| .let_ "ry" (.sqrt64 (v# 2)) <| .let_ "rz" (.sqrt64 (v# 2)) <|
  .let_ "a" (.add64 (v# 2) (v# 1)) <| .let_ "b" (.add64 (v# 3) (v# 1)) <| .let_ "c" (.add64 (v# 3) (v# 2)) <|
  .tcons (v# 3) (.tcons (.mul64 (v# 2) (v# 1)) (.tcons (.mul64 (v# 2) (v# 0)) (.tcons (.mul64 (v# 1) (v# 0)) .tnil)))

/-- `n` halvings: the last `x`, `y`, `z`. -/
def tri : ℕ → Binary64 → Binary64 → Binary64 → Binary64 × Binary64 × Binary64
  | 0, x, y, z => (x, y, z)
  | n + 1, x, y, z => let r := stp x y z; tri n r.2.1 r.2.2.1 r.2.2.2

def triIR : ℕ → {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64])
  | 0, _ => .tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))
  | n + 1, Γ => .unpack (Γ := .f64 :: .f64 :: .f64 :: Γ) (ts := [.f64, .f64, .f64, .f64]) (names := ["rz", "x", "y", "z"]) stpIR (triIR n)

theorem triIR_eval (pool : ℕ → Binary32) : ∀ (n : ℕ) {Γ : List Ty} (x y z : Binary64) (ρ : Env Γ),
    (triIR n).evalP pool (.cons z (.cons y (.cons x ρ))) = ((tri n x y z).1, (tri n x y z).2.1, (tri n x y z).2.2, ())
  | 0, _, _, _, _, _ => rfl
  | n + 1, Γ, x, y, z, ρ => by
    have h := triIR_eval pool n (Γ := .f64 :: .f64 :: .f64 :: .f64 :: Γ) (stp x y z).2.1 (stp x y z).2.2.1 (stp x y z).2.2.2
      (.cons (stp x y z).1 (.cons z (.cons y (.cons x ρ))))
    exact h

/-- The halvings, bound. -/
theorem tri_unpack (pool : ℕ → Binary32) (n : ℕ) {Γ : List Ty} {t : Ty} (x y z : Binary64) (ρ : Env Γ) (nms : List String)
    (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    (Exp.unpack (Γ := .f64 :: .f64 :: .f64 :: Γ) (ts := [.f64, .f64, .f64]) (triIR n) e nms).evalP pool
        (.cons z (.cons y (.cons x ρ))) =
      e.evalP pool (.cons (tri n x y z).2.2 (.cons (tri n x y z).2.1 (.cons (tri n x y z).1 (.cons z (.cons y (.cons x ρ)))))) := by
  show e.evalP pool (Env.pushT (ts := [.f64, .f64, .f64]) ((triIR n).evalP pool (.cons z (.cons y (.cons x ρ))))
    (.cons z (.cons y (.cons x ρ)))) = _
  rw [triIR_eval]; rfl

variable {m σ : ℝ} {k : ℝ} {j : ℕ} {x y z : Binary64}

/-- `x`, `y`, `z` approximate `ζ - σ`, `ζ - mσ`, `ζ`. -/
structure Tri (m σ ζ k : ℝ) (j : ℕ) (x y z : Binary64) : Prop where
  st : StZ m σ ζ
  hx : Ap k (2 * j) x (ζ - σ)
  hy : Ap k (2 * j) y (ζ - m * σ)
  hz : Ap k (2 * j) z ζ

theorem next_eq {ζ : ℝ} (h : StZ m σ ζ) :
    nextZ m σ ζ - σ = (√(ζ - σ) + √(ζ - m * σ)) * (√(ζ - σ) + √ζ) ∧
      nextZ m σ ζ - m * σ = (√(ζ - σ) + √(ζ - m * σ)) * (√(ζ - m * σ) + √ζ) ∧
      nextZ m σ ζ = (√(ζ - σ) + √ζ) * (√(ζ - m * σ) + √ζ) := by
  have a := Real.sq_sqrt (sub_nonneg.2 h.x)
  have b := Real.sq_sqrt h.y.le
  have c := Real.sq_sqrt h.z0.le
  unfold nextZ
  refine ⟨?_, ?_, by ring⟩ <;> [linear_combination c - a; linear_combination c - b]

/-- **One halving.** -/
theorem stp_spec {ζ : ℝ} (h : Tri m σ ζ k j x y z) (hk0 : 0 ≤ k) (hk : k ≤ 2 ^ 18) (hj : j ≤ 90) :
    Ap (k / 2 + 2) j (stp x y z).1 (√ζ) ∧
      Tri m σ (nextZ m σ ζ) (k + 8) (j + 1) (stp x y z).2.1 (stp x y z).2.2.1 (stp x y z).2.2.2 := by
  have hk' : k ≤ 2 ^ 20 := hk.trans (by norm_num)
  have rx := h.hx.sqrt hk' (by omega)
  have ry := h.hy.sqrt hk' (by omega)
  have rz := h.hz.sqrt hk' (by omega)
  have l0 : k / 2 + 2 ≤ 2 ^ 20 := by norm_num at hk ⊢; linarith only [hk]
  have l1 : k / 2 + 2 + 1 ≤ 2 ^ 20 := by norm_num at hk ⊢; linarith only [hk]
  have p1 : 0 ≤ k / 2 + 2 + 1 := by linarith only [hk0]
  have a := rx.add ry l0 (by omega)
  have b := rx.add rz l0 (by omega)
  have c := ry.add rz l0 (by omega)
  obtain ⟨e1, e2, e3⟩ := next_eq h.st
  have m1 := a.mul b p1 p1 l1 l1 (by omega)
  have m2 := a.mul c p1 p1 l1 l1 (by omega)
  have m3 := b.mul c p1 p1 l1 l1 (by omega)
  rw [← e1] at m1; rw [← e2] at m2; rw [← e3] at m3
  have ek : k / 2 + 2 + 1 + (k / 2 + 2 + 1) + 2 ≤ k + 8 := by linarith only []
  exact ⟨rz, h.st.next, m1.mono ek (by omega), m2.mono ek (by omega), m3.mono ek (by omega)⟩

/-- **The halvings.** -/
theorem tri_spec : ∀ (n i : ℕ) {k : ℝ} {j : ℕ} {x y z : Binary64}, Tri m σ (zs m σ i) k j x y z → 0 ≤ k → k + 8 * n ≤ 2 ^ 18 →
    j + n ≤ 90 → Tri m σ (zs m σ (i + n)) (k + 8 * n) (j + n) (tri n x y z).1 (tri n x y z).2.1 (tri n x y z).2.2
  | 0, i, k, j, x, y, z, h, _, _, _ => by simpa [tri] using h
  | n + 1, i, k, j, x, y, z, h, h0, hk, hj => by
    push_cast at hk
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have s := (stp_spec h h0 (by linarith only [hk, n0]) (by omega)).2
    have r := tri_spec n (i + 1) s (by linarith only [h0]) (by linarith only [hk]) (by omega)
    rw [show i + (n + 1) = i + 1 + n by omega, show j + (n + 1) = j + 1 + n by omega,
      show k + 8 * ((n + 1 : ℕ) : ℝ) = k + 8 + 8 * n by push_cast; ring]
    exact r

/-- The first halving, from `z = 1`: `c ≈ √(1 - σ)` and `D ≈ √(1 - mσ)`. -/
def fst (c D : Binary64) : Binary64 × Binary64 × Binary64 :=
  let o := d64 0x3ff0000000000000
  ((c + D) * (c + o), (c + D) * (D + o), (c + o) * (D + o))

theorem one_ap {k : ℝ} (hk : 0 ≤ k) (n : ℕ) : Ap k n (d64 0x3ff0000000000000) 1 := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have p : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  exact (Ap.exact (n := n) f (by exact_mod_cast e) zero_le_one (.inr ((div_le_one (by positivity)).2 p)) p).mono hk le_rfl

theorem fst_spec (h : StZ m σ 1) {c D : Binary64} (hc : Ap k (j + 1) c √(1 - σ)) (hD : Ap k (j + 1) D √(1 - m * σ)) (hk0 : 0 ≤ k)
    (hk : k ≤ 2 ^ 18) (hj : j ≤ 90) : Tri m σ (zs m σ 1) (2 * k + 4) (j + 2) (fst c D).1 (fst c D).2.1 (fst c D).2.2 := by
  have o := one_ap hk0 (j + 1)
  have hk' : k ≤ 2 ^ 20 := hk.trans (by norm_num)
  have l1 : k + 1 ≤ 2 ^ 20 := by norm_num at hk ⊢; linarith only [hk]
  have p1 : 0 ≤ k + 1 := by linarith only [hk0]
  have a := hc.add hD hk' (by omega)
  have b := hc.add o hk' (by omega)
  have d := hD.add o hk' (by omega)
  obtain ⟨e1, e2, e3⟩ := next_eq h
  rw [Real.sqrt_one] at e1 e2 e3
  have m1 := a.mul b p1 p1 l1 l1 (by omega)
  have m2 := a.mul d p1 p1 l1 l1 (by omega)
  have m3 := b.mul d p1 p1 l1 l1 (by omega)
  rw [← e1] at m1; rw [← e2] at m2; rw [← e3] at m3
  have ek : k + 1 + (k + 1) + 2 ≤ 2 * k + 4 := by linarith only []
  exact ⟨h.next, m1.mono ek (by omega), m2.mono ek (by omega), m3.mono ek (by omega)⟩

end Mathri.Special.Ellint1.F32
