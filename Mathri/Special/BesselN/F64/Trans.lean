/-
The form near `x = n`, end to end: for every order from 16 on, `J` for `t` from 0 and `Y` for `t` from `-81/16`, up to the edge `top n` with the
oscillating region (`trans_j`, `trans_y`). `J` below 0 needs its start at the lower edge, from the
region of small `x`: `TransChain.chainUp` carries it up.

With `σ = t/θ`, `θ³ = 2n²`, `x = TF.x n σ`: `√θ·J_n x = √(2/π)·√(TF.S σ)·(TF.f θ Q Q₁ t + tE)`, `Q` and `Q₁` the polynomials of `√π·Ai(-t)` and its
derivative (`value`).
-/
module

public import Mathri.Special.BesselN.F64.Cert.ChainJ
public import Mathri.Special.BesselN.F64.Cert.ChainY
import Mathri.Special.BesselN.F64.Cert.Start
import Mathri.Special.BesselN.F64.TransCell
import Mathri.Special.BesselN.F64.Cert.TransZ
import Mathri.Special.BesselN.TransEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.Trans

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransErr
  Mathri.Special.BesselN.F64.TransChain Mathri.Special.BesselN.F64.TransCell Mathri.Special.BesselN.F64.Cert

/-- The edge with the oscillating region. -/
def top (n : ℕ) : ℚ := if n ≤ 20 then (3 / 2) ^ 4 else if n ≤ 30 then (25 / 16) ^ 4 else (83 / 50) ^ 4

private theorem run {f₀ f₁ : ℝ → ℝ} (hf : Sol f₀ f₁) {a : List ℤ} (ha : Mathri.Poly.l1 (aR a) ≤ 2 ^ 20) {T : List Pc} (H : T.all Pc.ok = true)
    (A : T.all (Pc.air a) = true) (k : ℕ) {p : Pc} {L : List Pc} (e : T.drop k = p :: L) (K : links (p :: L) = true) {lo : ℚ}
    (hl : ((p :: L).getLast (List.cons_ne_nil _ _)).l = lo) {n n₀ : ℕ} (hn : 16 ≤ n) (h0 : n₀ ≤ n) {r : ℚ} (r0 : 0 < r) (h : p.h = r ^ 4)
    (hr : r ^ 12 ≤ (133 / 200) ^ 3 * (2 * (n₀ : ℚ) ^ 2)) (k' : p.μ ^ 2 / r ^ 2 + r ^ 2 ≤ p.i)
    (S : |(r : ℝ) * tE f₀ f₁ a n ((r : ℝ) ^ 4)| ≤ 1 / 2 ^ 62 ∧ |tV f₀ f₁ a n ((r : ℝ) ^ 4) / r| ≤ 1 / 2 ^ 62) {t : ℝ} (t0 : lo ≤ t)
    (t1 : t ≤ (r : ℝ) ^ 4) : ∃ q ∈ T, (q.l : ℝ) ≤ t ∧ t ≤ q.h ∧ TSt (tE f₀ f₁ a n) (tV f₀ f₁ a n) q.μ (q.s / 2 ^ 124) t := by
  have M : ∀ q ∈ p :: L, q ∈ T := fun q m => by rw [← e] at m; exact List.mem_of_mem_drop m
  have h' : (p.h : ℝ) = (r : ℝ) ^ 4 := by exact_mod_cast h
  have p0 : 0 < θn n := by linarith only [θn_ge hn]
  have hh : (p.h : ℝ) ≤ 133 / 200 * θn n := by
    rw [h', ← div_le_iff₀ p0]
    exact sig_le hn h0 (by norm_num) (by have := (Rat.cast_le (K := ℝ)).2 hr; push_cast at this; exact this)
  obtain ⟨q, m, z⟩ := cov_mem (chain hf ha hn L p (List.all_eq_true.2 fun q m => List.all_eq_true.1 H q (M q m))
    (List.all_eq_true.2 fun q m => List.all_eq_true.1 A q (M q m)) K hh (start r0 h k' S) t (by rw [hl]; exact t0) (by rw [h']; exact t1))
  exact ⟨q, M q m, z⟩

/-- `J` from the turning point to the edge. -/
theorem trans_j {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (t0 : ((0 : ℚ) : ℝ) ≤ t) (t1 : t ≤ top n) :
    ∃ q ∈ ChainJ.t, (q.l : ℝ) ≤ t ∧ t ≤ q.h ∧ TSt (tE (jR 0) (jR 1) aJ n) (tV (jR 0) (jR 1) aJ n) q.μ (q.s / 2 ^ 124) t := by
  rw [top] at t1
  split_ifs at t1 with h1 h2
  · exact (run sol_j ChainJ.res ChainJ.ok ChainJ.air 11 (r := 3 / 2) (n₀ := 16) (by rfl) (by decide +kernel) (by rfl) hn (by omega) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by
        have h := (Start.s3 (n := n) (hn) (by omega)).1
        simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using h) t0 (t1.trans (by norm_num)))
  · exact (run sol_j ChainJ.res ChainJ.ok ChainJ.air 7 (r := 25 / 16) (n₀ := 21) (by rfl) (by decide +kernel) (by rfl) hn (by omega) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by
        have h := (Start.s25 (n := n) (by omega) (by omega)).1
        simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using h) t0 (t1.trans (by norm_num)))
  · exact (run sol_j ChainJ.res ChainJ.ok ChainJ.air 0 (r := 83 / 50) (n₀ := 31) (by rfl) (by decide +kernel) (by rfl) hn (by omega) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by
        have h := (Start.s83 (n := n) (by omega)).1
        simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using h) t0 (t1.trans (by norm_num)))

/-- `Y` from `t = -81/16` to the edge. -/
theorem trans_y {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (t0 : ((-81 / 16 : ℚ) : ℝ) ≤ t) (t1 : t ≤ top n) :
    ∃ q ∈ ChainY.t, (q.l : ℝ) ≤ t ∧ t ≤ q.h ∧ TSt (tE (yR 0) (yR 1) aY n) (tV (yR 0) (yR 1) aY n) q.μ (q.s / 2 ^ 124) t := by
  rw [top] at t1
  split_ifs at t1 with h1 h2
  · exact (run sol_y ChainY.res ChainY.ok ChainY.air 11 (r := 3 / 2) (n₀ := 16) (by rfl) (by decide +kernel) (by rfl) hn (by omega) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by
        have h := (Start.s3 (n := n) (hn) (by omega)).2
        simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using h) t0 (t1.trans (by norm_num)))
  · exact (run sol_y ChainY.res ChainY.ok ChainY.air 7 (r := 25 / 16) (n₀ := 21) (by rfl) (by decide +kernel) (by rfl) hn (by omega) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by
        have h := (Start.s25 (n := n) (by omega) (by omega)).2
        simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using h) t0 (t1.trans (by norm_num)))
  · exact (run sol_y ChainY.res ChainY.ok ChainY.air 0 (r := 83 / 50) (n₀ := 31) (by rfl) (by decide +kernel) (by rfl) hn (by omega) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by
        have h := (Start.s83 (n := n) (by omega)).2
        simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using h) t0 (t1.trans (by norm_num)))

private theorem abs_of {E V : ℝ → ℝ} {t : ℝ} {q : Pc} {e : ℚ} (he : 0 ≤ e) (h : q.ok = true) (k : q.s ≤ (e * q.μ) ^ 2) (t0 : q.l ≤ t) (t1 : t ≤ q.h)
    (S : TSt E V q.μ (q.s / 2 ^ 124) t) : |E t| ≤ e / 2 ^ 62 :=
  cov_abs (L := [q]) he (by rw [List.all_cons, h]; rfl) (by rw [List.all_cons, decide_eq_true k]; rfl) (.inl ⟨t0, t1, S⟩)

/-- One bound for all of `trans_j`. -/
theorem abs_j {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (t0 : ((0 : ℚ) : ℝ) ≤ t) (t1 : t ≤ top n) : |tE (jR 0) (jR 1) aJ n t| ≤ (73 : ℚ) / 2 ^ 62 := by
  obtain ⟨q, m, a, b, S⟩ := trans_j hn t0 t1
  exact abs_of (by norm_num) (List.all_eq_true.1 ChainJ.ok q m)
    (of_decide_eq_true (List.all_eq_true.1 (by decide +kernel : (ChainJ.t.all fun q => decide (q.s ≤ (73 * q.μ) ^ 2)) = true) q m)) a b S

/-- One bound for `trans_y` above the turning point. -/
theorem abs_y {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (t0 : ((0 : ℚ) : ℝ) < t) (t1 : t ≤ top n) : |tE (yR 0) (yR 1) aY n t| ≤ (73 : ℚ) / 2 ^ 62 := by
  obtain ⟨q, m, a, b, S⟩ := trans_y hn ((Rat.cast_le (K := ℝ)).2 (by norm_num) |>.trans t0.le) t1
  have k := of_decide_eq_true (List.all_eq_true.1 (by decide +kernel : (ChainY.t.all fun q => decide (0 < q.h → q.s ≤ (73 * q.μ) ^ 2)) = true) q m)
  exact abs_of (by norm_num) (List.all_eq_true.1 ChainY.ok q m) (k (by exact_mod_cast t0.trans_le b)) a b S

/-- The value from the form and its error. -/
theorem value (f₀ f₁ : ℝ → ℝ) (a : List ℤ) {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (t0 : -(129 / 25) ≤ t) (t1 : t ≤ 133 / 200 * θn n) :
    √(θn n) * sN f₀ f₁ n (TF.x n (t / θn n)) =
      √(2 / Real.pi) * √(TF.S (t / θn n)) * (TF.f (θn n) (aQ 100 a) (aQ₁ 100 a) t + tE f₀ f₁ a n t) := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have hS : 0 < TF.S (t / θn n) := Mathri.Special.BesselN.S_pos (T := TF) (TransZ.ok (range hn t0 t1).1 (range hn t0 t1).2)
  have a0 : 0 < √(2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have b0 := Real.sqrt_pos.2 hS
  rw [tE, TPol.E, add_sub_cancel]; field_simp

end Mathri.Special.BesselN.F64.Trans
