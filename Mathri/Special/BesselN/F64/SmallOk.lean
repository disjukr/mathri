/-
`small_ok`: `J_n(x)` and `Y_n(x)`, `2 ≤ n ≤ 15`, `0 < x ≤ 55/2`, by `smallE`: the promise of `powB` below the switch of the order, that of
`lomB` from there on.
-/
module

public import Mathri.Special.BesselN.F64.SmallWord
import Mathri.Special.BesselN.F64.LomEval
import Mathri.Special.BesselN.F64.SmallCellY
import Mathri.F64.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Poly Mathri.Special.F64 Mathri.Special.BesselN Mathri.Special.BesselJ Mathri.Special.RiemannZeta FloatLib.Floats
open Mathri.IR.SL (word)
open Mathri.Special.Expint.F64 (nm)
open Mathri.Special.BesselJ.F64 (call_ev)

set_option exponentiation.threshold 700

/-- The word `w` is `wz 200 w/2^200`, positive. -/
private def posW (w : ℕ) : Bool := decodes w (mkRat (wz 200 w) (2 ^ 200)) && decide (0 < wz 200 w) && decide (w < 2 ^ 63)

/-- What the switch word `s` gives: below it `x²·c ≤ m` for the scale `c`, from it on `X/64 ≤ x`. -/
private def swOK (s c m X : ℕ) : Bool :=
  posW s && posW (s - 1) && posW c && decide (wz 200 (s - 1) ^ 2 * wz 200 c ≤ m * 2 ^ 600) && decide ((X : ℤ) * 2 ^ 200 ≤ 64 * wz 200 s)

private theorem posW_ok {w : ℕ} (h : posW w = true) : Fin64 (word w) ∧ val (word w) = (wz 200 w : ℝ) / 2 ^ 200 ∧ (0 : ℝ) < wz 200 w ∧ w < 2 ^ 63 := by
  unfold posW at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have k := of_decodes h1
  refine ⟨k.1, k.2.trans ?_, by exact_mod_cast h2, h3⟩
  rw [Rat.mkRat_eq_div]; push_cast; norm_num

private theorem sw_ok {s c m X : ℕ} (h : swOK s c m X = true) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) :
    (x < word s → val x ^ 2 * val (word c) ≤ m) ∧ (¬ x < word s → (X : ℝ) / 64 ≤ val x) := by
  unfold swOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨fs, vs, ps, ls⟩ := posW_ok h1
  obtain ⟨fp, vp, pp, lp⟩ := posW_ok h2
  obtain ⟨fc, vc, pc, lc⟩ := posW_ok h3
  have q : (0 : ℝ) < 2 ^ 200 := by positivity
  rw [lt_iff fx fs]
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have k := (prev_spec (c := word s) (.inl ⟨fs, by rw [vs]; exact div_pos ps q⟩)).2.2.2 x fx (.inr l)
    rw [show ExecFloat.Binary.toNatBits (word s) = s from toNatBits_ofNatBits_lt s (by omega)] at k
    have k' : val x ≤ (wz 200 (s - 1) : ℝ) / 2 ^ 200 := k.trans (le_of_eq vp)
    have h4' : (wz 200 (s - 1) : ℝ) ^ 2 * wz 200 c ≤ m * 2 ^ 600 := by exact_mod_cast h4
    rw [vc]
    calc val x ^ 2 * ((wz 200 c : ℝ) / 2 ^ 200) ≤ ((wz 200 (s - 1) : ℝ) / 2 ^ 200) ^ 2 * ((wz 200 c : ℝ) / 2 ^ 200) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le k' 2) (div_pos pc q).le
      _ = (wz 200 (s - 1) : ℝ) ^ 2 * wz 200 c / 2 ^ 600 := by rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_add]
      _ ≤ m := by rw [div_le_iff₀ (by positivity)]; exact h4'
  · have h5' : (X : ℝ) * 2 ^ 200 ≤ 64 * wz 200 s := by exact_mod_cast h5
    refine le_trans ?_ (not_lt.1 l)
    rw [vs, div_le_div_iff₀ (by norm_num) q]
    linarith only [h5']

private theorem swJ : ∀ n < 16, 2 ≤ n → swOK (smJ n 25) (smJ n 21) 2 (4 * XJ n) = true := by decide +kernel
private theorem swY : ∀ n < 16, 2 ≤ n → (swOK (smJ n 26) (smJ n 21) 2 (4 * XY n) && swOK (smJ n 26) (smJ n 23) 1 57) = true := by decide +kernel

private theorem ix : ∀ n < 16, 2 ≤ n → ∀ y : Bool, ((BitVec.ofNat 32 n - 2#32) <<< 5 + (if y then 26#32 else 25#32)).toNat % ProgData.SmallJ.length = 32 * (n - 2) + (if y then 26 else 25) := by
  decide +kernel

/-- The switch as the program reads it. -/
private theorem sw_eval {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) (y : Bool) {Γ : List Ty} (m : Exp Γ .u32) (ρ : Env Γ) (hm : m.evalP F64.rw32 ρ = BitVec.ofNat 32 n) :
    (Exp.ofBits64 (.table "jn_small" ProgData.SmallJ (.iadd (.shl (.isub m (.word 2#32)) 5) (.word (if y then 26#32 else 25#32))))).evalP F64.rw32 ρ =
      word (smJ n (if y then 26 else 25)) := by
  have e : (Exp.ofBits64 (.table "jn_small" ProgData.SmallJ (.iadd (.shl (.isub m (.word 2#32)) 5) (.word (if y then 26#32 else 25#32))))).evalP F64.rw32 ρ =
      ExecFloat.Binary.ofNatBits (ProgData.SmallJ.getD ((((m.evalP F64.rw32 ρ : BitVec 32) - 2#32) <<< 5 + (if y then 26#32 else 25#32)).toNat % ProgData.SmallJ.length) 0).toNat := rfl
  rw [e, hm, ix n (by omega) h2 y]
  rfl

private theorem call2 {Γ : List Ty} (nm : String) (hh : Inline) (p : List String) (K : Exp [.f64, .u32] .f64) (m : Exp Γ .u32) (x : Exp Γ .f64) (ρ : Env Γ) {n : ℕ} {X : Binary64}
    (hm : m.evalP F64.rw32 ρ = BitVec.ofNat 32 n) (hx : x.evalP F64.rw32 ρ = X) :
    (Exp.call (ps := [.u32, .f64]) nm hh K (.tcons m (.tcons x .tnil)) p).evalP F64.rw32 ρ = K.evalP F64.rw32 (.cons X (.cons (t := .u32) (BitVec.ofNat 32 n) .nil)) := by
  refine (call_ev (ps := [.u32, .f64]) _ _ _ _ _ _).trans (congrArg (fun ρ : Env [.f64, .u32] => K.evalP F64.rw32 ρ) ?_)
  show (Env.cons (t := .f64) (x.evalP F64.rw32 ρ) (.cons (t := .u32) (m.evalP F64.rw32 ρ) .nil) : Env [.f64, .u32]) = _
  rw [hm, hx]

/-- The value of `smallE`. -/
private theorem small_eval (b y : Bool) (W : L64Words) {Γ : List Ty} (ex : Exp Γ .f64) (em : Exp Γ .u32) (ρ : Env Γ) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64}
    (hx : ex.evalP F64.rw32 ρ = x) (hm : em.evalP F64.rw32 ρ = BitVec.ofNat 32 n) :
    (smallE b y W ex em).evalP F64.rw32 ρ = if x < word (smJ n (if y then 26 else 25)) then (powB b y W).evalP F64.rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil))
      else (lomB b y).evalP F64.rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil)) := by
  have s := sw_eval h2 h15 y em ρ hm
  rw [← call2 (nm b (if y then "yn_power" else "jn_power")) .dontCare ["n", "x"] (powB b y W) em ex ρ hm hx,
    ← call2 (nm b (if y then "yn_lommel" else "jn_lommel")) .dontCare ["n", "x"] (lomB b y) em ex ρ hm hx, ← s, ← hx]
  unfold smallE
  exact lt_ite

/-- **`J_n` and `Y_n` for `2 ≤ n ≤ 15` up to `55/2`.** -/
theorem small_ok (b y : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 55 / 2) {Γ : List Ty} {ex : Exp Γ .f64} {em : Exp Γ .u32} {ρ : Env Γ}
    (hx : ex.evalP F64.rw32 ρ = x) (hm : em.evalP F64.rw32 ρ = BitVec.ofNat 32 n) :
    F64.CondClose ((smallE b y W ex em).evalP F64.rw32 ρ) ((if y then yR else jR) n (val x)) |val x * deriv ((if y then yR else jR) n) (val x)| 0 := by
  rw [small_eval b y W ex em ρ h2 h15 hx hm]
  cases y with
  | false =>
    obtain ⟨s1, s2⟩ := sw_ok (swJ n (by omega) h2) fx h0
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    split_ifs with c
    · exact powJ_spec b W h2 h15 fx h0 h1 (by exact_mod_cast s1 c)
    · exact lomJ_spec b h2 h15 fx (by have := s2 c; push_cast at this; linarith only [this]) h1
  | true =>
    have t := swY n (by omega) h2
    rw [Bool.and_eq_true] at t
    obtain ⟨s1, s2⟩ := sw_ok t.1 fx h0
    obtain ⟨s3, s4⟩ := sw_ok t.2 fx h0
    rw [ite_eq_left rfl, ite_eq_left rfl]
    split_ifs with c
    · exact powY_spec b hI h2 h15 fx h0 h1 (by exact_mod_cast s1 c) (by exact_mod_cast s3 c)
    · exact lomY_spec b h2 h15 fx (by have := s2 c; push_cast at this; linarith only [this]) (by have := s4 c; norm_num at this; linarith only [this]) h1

end Mathri.Special.BesselN.F64
