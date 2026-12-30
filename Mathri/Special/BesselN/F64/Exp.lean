/-
The forms below the transition, end to end, for every order `n ≥ 16`: `J` for all `x` with `gE n x ≤ 1/10` (`exp_j`), `Y` for all `x` up to its edge
`xe n (rY n)` (`exp_y`); and the form of `J` near `x = n` from its lower edge up to `t = 0` (`trans_jd`).
-/
module

public import Mathri.Special.BesselN.F64.Cert.ExpStart
public import Mathri.Special.BesselN.F64.Cert.ChainJd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.Exp

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.ExpData Mathri.Special.BesselN.F64.ExpWalk
  Mathri.Special.BesselN.F64.ExpEdge Mathri.Special.BesselN.F64.ExpStart Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransErr
  Mathri.Special.BesselN.F64.TransChain Mathri.Special.BesselN.F64.Cert

/-- The edge of `Y`, at `t = -r⁴`. -/
noncomputable def rY (n : ℕ) : ℝ := if n ≤ 16 then 37 / 25 else if n ≤ 20 then 73 / 50 else if n ≤ 33 then 36 / 25 else 139 / 100

private theorem at_y {n : ℕ} (hn : 16 ≤ n) : AtY wY n (rY n) ((833 / 1000 / 2 ^ 53 : ℚ) : ℝ) ((1787 / 1000 / 2 ^ 53 : ℚ) : ℝ) := by
  rw [rY]
  split_ifs with h1 h2 h3
  · simpa only [Nat.cast_ofNat] using ExpStart.y37 hn h1
  · simpa only [Nat.cast_ofNat] using ExpStart.y73 (by omega) h2
  · simpa only [Nat.cast_ofNat] using ExpStart.y36 (by omega) h3
  · simpa only [Nat.cast_ofNat] using ExpStart.y139 (n := n) (by omega)

private theorem rel {f C a w : ℝ} {b : ℝ} (hC : C ≠ 0) (ha : 0 < a) (hw : 0 < w) (h : |f / C / (a * w) - 1| ≤ b) : |f - C * (a * w)| ≤ b * |C * (a * w)| := by
  have p : 0 < a * w := mul_pos ha hw
  have p' : 0 < |C * (a * w)| := abs_pos.2 (mul_ne_zero hC p.ne')
  rw [← div_le_iff₀ p', ← abs_div]
  refine (le_of_eq (congrArg _ ?_)).trans h
  field_simp

/-- **`Y` below the transition.** -/
theorem exp_y {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (x0 : 0 < x) (hx : x ≤ xe n (rY n)) :
    x < n ∧ gE n x ≤ 1 / 10 ∧ ∃ j k : ℕ, j ≤ 3 ∧ k ≤ 2 ∧ InQ 4 j 30 k n x ∧ |wQ 100 4 j 30 k (wY j k) n x - 1| ≤ 1 / 32 ∧
      |sN (yR 0) (yR 1) n x - -√(2 / Real.pi) * (aE 1 n x * wQ 100 4 j 30 k (wY j k) n x)| ≤
        201 / 100 / 2 ^ 53 * |-√(2 / Real.pi) * (aE 1 n x * wQ 100 4 j 30 k (wY j k) n x)| := by
  obtain ⟨p0, pn, hg, j, hj, c, S⟩ := at_y hn
  have xn := hx.trans_lt pn
  obtain ⟨j', k', hj', hk', c', S'⟩ := walk sol_y ExpJoin.grid (e := 45 / 2000 / 2 ^ 53) (z := 1 / 100 / 2 ^ 53) (Φ := 833 / 1000 / 2 ^ 53 + 57 / 100 * (1787 / 1000 / 2 ^ 53))
    (Z := 1787 / 1000 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (3 - j + 2) j 2 0 hj le_rfl rfl (by omega) _ x x0 hx pn hg c _ _ S
    (by push_cast; norm_num) (by push_cast; norm_num)
  have W := (ExpJoin.grid.ok j' k' hj' hk').w n x x0 xn c'
  have a0 : 0 < √(2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  refine ⟨xn, (gE_mono x0 hx pn).1.trans hg, j', k', hj', hk', c', W, rel (neg_ne_zero.2 a0.ne') (aE_pos 1 x0 xn) (by linarith only [(abs_le.1 W).1]) ?_⟩
  have q := S'.1
  rw [show (1 / ((-1 : ℤ) : ℝ) * √(2 / Real.pi)) = -√(2 / Real.pi) by push_cast; ring] at q
  exact q.trans (by norm_num)

/-- `|x·Y_n'| ≥ 0.93·r·|Y_n|`. -/
theorem exp_yd {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (x0 : 0 < x) (hx : x ≤ xe n (rY n)) :
    93 / 100 * rE n x * |sN (yR 0) (yR 1) n x| ≤ |dN (yR 0) (yR 1) n x| := by
  obtain ⟨p0, pn, hg, j, hj, c, S⟩ := at_y hn
  have xn := hx.trans_lt pn
  obtain ⟨j', k', hj', hk', c', S'⟩ := walk sol_y ExpJoin.grid (e := 45 / 2000 / 2 ^ 53) (z := 1 / 100 / 2 ^ 53) (Φ := 833 / 1000 / 2 ^ 53 + 57 / 100 * (1787 / 1000 / 2 ^ 53))
    (Z := 1787 / 1000 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (3 - j + 2) j 2 0 hj le_rfl rfl (by omega) _ x x0 hx pn hg c _ _ S
    (by push_cast; norm_num) (by push_cast; norm_num)
  have K := ExpJoin.grid.ok j' k' hj' hk'
  have W := K.w n x x0 xn c'
  have a0 : 0 < √(2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have r := St.d_ge S' x0 xn (m := 31 / 32) (M₁ := 1 / 8) (G := 1 / 10) (ρ := 93 / 100) (by norm_num) (by linarith only [(abs_le.1 W).1]) (K.w₁ n x x0 xn c')
    ((gE_mono x0 hx pn).1.trans hg) (by norm_num) (by norm_num)
  have c0 : (0 : ℝ) < |1 / ((-1 : ℤ) : ℝ) * √(2 / Real.pi)| := abs_pos.2 (mul_ne_zero (by norm_num) a0.ne')
  rw [abs_div, abs_div, ← mul_div_assoc] at r
  exact (div_le_div_iff_of_pos_right c0).1 r

/-- **`J` below the transition.** -/
theorem exp_j {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (x0 : 0 < x) (xn : x < n) (hg : gE n x ≤ 1 / 10) :
    |wQ 100 1 0 10 0 wJ n x - 1| ≤ 1 / 32 ∧ |sN (jR 0) (jR 1) n x - 1 / √(2 * Real.pi) * (aE (-1) n x * wQ 100 1 0 10 0 wJ n x)| ≤
      1 / 32 / 2 ^ 53 * |1 / √(2 * Real.pi) * (aE (-1) n x * wQ 100 1 0 10 0 wJ n x)| := by
  have a := wE_pos x0 xn; have d := wE_lt x0 xn; have e := gE_pos x0 xn
  have W := ExpRJ00.ok.w n x x0 xn (by refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith only [a, d, e, hg])
  have a0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  exact ⟨W, rel (by positivity) (aE_pos (-1) x0 xn) (by linarith only [(abs_le.1 W).1]) ((ExpStart.quot_j hn x0 xn hg).trans (by norm_num))⟩

/-- **`J` near `x = n`, up to the turning point.** -/
theorem trans_jd {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (t0 : ((-81 / 16 : ℚ) : ℝ) ≤ t) (t1 : t ≤ ((0 : ℚ) : ℝ)) :
    ∃ q ∈ ChainJd.t, (q.l : ℝ) ≤ t ∧ t ≤ q.h ∧ TSt (tE (jR 0) (jR 1) aJ n) (tV (jR 0) (jR 1) aJ n) q.μ (q.s / 2 ^ 124) t := by
  have S := ExpStart.j3 hn
  have p : 0 < θn n := by linarith only [θn_ge hn]
  refine cov_mem (chainUp sol_j ChainJd.res hn _ _ ChainJd.ok ChainJd.air ChainJd.link (fun q m => ?_) ?_ t t0 t1)
  · have : q.h ≤ 0 := of_decide_eq_true (List.all_eq_true.1 (by decide +kernel : (ChainJd.t.all fun q => decide (q.h ≤ 0)) = true) q m)
    have : (q.h : ℝ) ≤ 0 := by exact_mod_cast this
    exact this.trans (by positivity)
  · refine cast (congrArg _ ?_) S
    norm_num

end Mathri.Special.BesselN.F64.Exp
