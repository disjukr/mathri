/-
The binary64 `dilog` for `|1 - x| ≥ 16` (docs/dilog.md): `Li₂(x) = C - log²|x|/2 - Li₂(1/x)`, `C = π²/3` for `x > 0`
and `-π²/6` for `x < 0` (`far_spec`), with the logarithm as a pair.
-/
module

public import Mathri.Special.Dilog.F64.Small
import Mathri.Special.Dilog.Bounds
import Mathri.Special.F64.SLRun
import Mathri.Special.Dilog.F64.Cert.Runs
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.Ovf
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Dilog.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Real FloatLib.Floats Finset

set_option exponentiation.threshold 2000

/-! ## The function -/

/-- `C`. -/
noncomputable def farC (pos : Bool) : ℝ := if pos then Real.pi ^ 2 / 3 else -(Real.pi ^ 2 / 6)

private theorem dilog_far {pos : Bool} {x : ℝ} (h1 : pos = true → 1 < x) (h0 : pos = false → x < 0) :
    dilog x = farC pos - 1 / 2 * Real.log |x| ^ 2 - dilog (1 / x) := by
  cases pos
  · have := h0 rfl
    rw [dilog_inv_neg this, abs_of_neg this]; rfl
  · have := h1 rfl
    rw [dilog_inv this, abs_of_pos (by linarith only [this])]; rfl

/-! ## The kernel -/

set_option maxRecDepth 4000 in
private theorem farIdeal (q r h d ch cl : Binary64) (Q R D CH CL : ℝ) :
    (SL.irun farOps [q, r, h, d, ch, cl] [Q, R, -R / 2, D, CH, CL]).getD 0 0 +
        (SL.irun farOps [q, r, h, d, ch, cl] [Q, R, -R / 2, D, CH, CL]).getD 4 0 =
      CH + CL - (R + D) * (R + D * val (SL.word 0x3fe0000000000000)) + R ^ 2 / 2 + R * D * (val (SL.word 0x3fe0000000000000)) -
        Q - Q ^ 2 * evw farW Q := by
  simp only [farOps, farW, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, evw]
  ring

set_option maxRecDepth 4000 in
private theorem farIdealN (q r h d ch cl : Binary64) (Q R D CH CL : ℝ) :
    (SL.irun farOpsN [q, r, h, d, ch, cl] [Q, R, -R / 2, D, CH, CL]).getD 0 0 +
        (SL.irun farOpsN [q, r, h, d, ch, cl] [Q, R, -R / 2, D, CH, CL]).getD 4 0 =
      CH + CL - (R + D) * (R + D * val (SL.word 0x3fe0000000000000)) + R ^ 2 / 2 + R * D * (val (SL.word 0x3fe0000000000000)) -
        Q - Q ^ 2 * evw farW Q := by
  simp only [farOpsN, farW, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, evw]
  ring

private theorem far_poly : polyNear 100 bC 20 farW 20 70000 (11 * 2 ^ 47) = true := by decide +kernel

private theorem cst_some (pos : Bool) : (SL.cst (cW pos).1).isSome = true ∧ (SL.cstE (cW pos).2 (2 ^ 152)).isSome = true := by
  revert pos; decide +kernel

private theorem c_near (pos : Bool) : |farC pos - (val (SL.word (cW pos).1) + val (SL.word (cW pos).2))| ≤ 1 / 2 ^ 104 := by
  have p0 : (0 : ℝ) ≤ piLo270 := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ piLo270)
  have t1 := pow_le_pow_left₀ p0 piLo270_lt.le 2
  have t2 := pow_le_pow_left₀ Real.pi_pos.le lt_piHi270.le 2
  cases pos
  · obtain ⟨-, v1⟩ := of_decodes (decodes_dq (w := wM6h) (by decide +kernel))
    obtain ⟨-, v2⟩ := of_decodes (decodes_dq (w := wM6l) (by decide +kernel))
    have h1 : ((-(dq wM6h + dq wM6l) - 1 / 2 ^ 104 : ℚ) : ℝ) ≤ ((piLo270 ^ 2 / 6 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
    have h2 : ((piHi270 ^ 2 / 6 : ℚ) : ℝ) ≤ ((-(dq wM6h + dq wM6l) + 1 / 2 ^ 104 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
    push_cast at h1 h2
    show |-(Real.pi ^ 2 / 6) - (val (SL.word wM6h) + val (SL.word wM6l))| ≤ _
    rw [show val (SL.word wM6h) = _ from v1, show val (SL.word wM6l) = _ from v2, abs_le]
    constructor <;> linarith only [t1, t2, h1, h2]
  · obtain ⟨-, v1⟩ := of_decodes (decodes_dq (w := wP3h) (by decide +kernel))
    obtain ⟨-, v2⟩ := of_decodes (decodes_dq (w := wP3l) (by decide +kernel))
    have h1 : ((dq wP3h + dq wP3l - 1 / 2 ^ 104 : ℚ) : ℝ) ≤ ((piLo270 ^ 2 / 3 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
    have h2 : ((piHi270 ^ 2 / 3 : ℚ) : ℝ) ≤ ((dq wP3h + dq wP3l + 1 / 2 ^ 104 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
    push_cast at h1 h2
    show |Real.pi ^ 2 / 3 - (val (SL.word wP3h) + val (SL.word wP3l))| ≤ _
    rw [show val (SL.word wP3h) = _ from v1, show val (SL.word wP3l) = _ from v2, abs_le]
    constructor <;> linarith only [t1, t2, h1, h2]

private theorem half64 : val (SL.word 0x3fe0000000000000) = 1 / 2 ∧ Fin64 (d64 0xbfe0000000000000) ∧ val (d64 0xbfe0000000000000) = -1 / 2 := by
  have h1 := (of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)).2
  have h2 := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  push_cast at h1 h2; exact ⟨h1, h2⟩

private theorem up (n m : ℕ) (hm : 0 < m) : (n : ℝ) / m ≤ ((n / m + 1 : ℕ) : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm']
  have := (Nat.lt_div_mul_add (a := n) hm).le
  have h : n ≤ (n / m + 1) * m := by linarith only [this]
  exact_mod_cast h

/-- The inputs keep their bounds. -/
private theorem far_goods {pos : Bool} {j : ℕ} {x rh d : Binary64} {L : ℝ} (fx : Fin64 x) (fr : Fin64 rh) (fd : Fin64 d)
    (hx : 1499 / 100 ≤ |val x|) (h1 : (farLo pos j : ℝ) / 1000 ≤ L) (h2 : L ≤ (farHi j : ℝ) / 1000) (h3 : 27 / 10 ≤ L) (h4 : L ≤ 1024)
    (e1 : |val rh + val d - L| ≤ L / 2 ^ 61) (e2 : |val d| ≤ L / 2 ^ 11) :
    SL.Goods 1 (farAV pos j) (farIn pos x rh d)
      [1 / val x, val rh, -val rh / 2, L - val rh, val (SL.word (cW pos).1), farC pos - val (SL.word (cW pos).1)] := by
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have r3 : |L - val rh| ≤ L / 2 ^ 11 + L / 2 ^ 61 := by
    rw [show L - val rh = val d - (val rh + val d - L) by ring]
    exact (abs_sub _ _).trans (add_le_add e2 e1)
  obtain ⟨r4, r5⟩ := abs_le.1 r3
  have rl : L * (999 / 1000) ≤ val rh := by norm_num at r5; linarith only [r5, h3]
  have ru : val rh ≤ L * (1001 / 1000) := by norm_num at r4; linarith only [r4, h3]
  have r0 : |val rh| = val rh := abs_of_nonneg (by linarith only [rl, h3])
  -- the quotient
  have hx0 : 0 < |val x| := by linarith only [hx]
  have q1 : |1 / val x| ≤ 100 / 1499 := by
    rw [abs_div, abs_one, div_le_div_iff₀ hx0 (by norm_num)]; linarith only [hx]
  obtain ⟨o1, o2⟩ := wOne64_spec
  obtain ⟨fq, vq⟩ := div_ok o1 fx (abs_pos.1 hx0) (by rw [o2]; exact q1.trans (by norm_num))
  rw [o2] at vq
  have eq := rn_err (1 / val x)
  rw [← vq] at eq
  -- the half
  obtain ⟨-, f5, v5⟩ := half64
  have hhalf : val rh * (-1 / 2) = -(val rh / 2) := by ring
  have gh : OnGrid (val rh * (-1 / 2)) := by
    rw [hhalf]
    refine onGrid_neg (onGrid_half (onGrid_val fr) ?_)
    rw [r0]
    refine le_trans ?_ (show (1 : ℝ) ≤ _ by linarith only [rl, h3])
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hH : (farHi j : ℝ) = 1000 * 2 ^ (j + 2) := by unfold farHi; push_cast; rfl
  have fh : Fin64 (rh * d64 0xbfe0000000000000) := by
    refine mul_fin fr f5 ?_
    rw [v5, hhalf, abs_neg]
    refine big64 ?_
    rw [abs_of_nonneg (by linarith only [rl, h3] : 0 ≤ val rh / 2)]
    norm_num; linarith only [ru, h4]
  have vh : val (rh * d64 0xbfe0000000000000) = -val rh / 2 := by
    rw [mul_val fh, v5, roundAt_of_onGrid gh]; ring
  have ah : |-val rh / 2| = val rh / 2 := by rw [neg_div, abs_neg, abs_div, r0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨c1, c2⟩ := cst_some pos
  obtain ⟨a1, ha1⟩ := Option.isSome_iff_exists.1 c1
  obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.1 c2
  unfold farAV farIn
  rw [ha1, ha2, Option.getD_some, Option.getD_some]
  have mS : ∀ {a b : ℝ}, a ≤ b → a * 2 ^ 256 ≤ b * 2 ^ 256 := fun h => mul_le_mul_of_nonneg_right h S0.le
  refine ⟨good_of fq ?_ ?_ ?_ (fun h => absurd h (lt_irrefl _)), good_of fr ?_ ?_ ?_ (fun h => absurd h (lt_irrefl _)),
    good_of fh ?_ ?_ ?_ (fun h => absurd h (lt_irrefl _)), good_of fd ?_ ?_ ?_ (fun h => absurd h (lt_irrefl _)),
    SL.cst_good _ ha1, SL.cstE_good ha2 ?_, trivial⟩
  · refine le_trans ((mS q1).trans ?_) (up _ _ (by norm_num)); push_cast; norm_num
  · rw [Nat.cast_zero]; positivity
  · refine le_trans ((mS eq).trans ?_) (up _ _ (by norm_num)); push_cast
    norm_num at q1 ⊢; linarith only [q1]
  · rw [r0]; refine le_trans ((mS (ru.trans (mul_le_mul_of_nonneg_right h2 (by norm_num)))).trans (le_of_eq ?_)) (up _ _ (by norm_num))
    push_cast; ring
  · rw [r0]; refine Nat.cast_div_le.trans (le_trans (le_of_eq ?_) (mS ((mul_le_mul_of_nonneg_right h1 (by norm_num)).trans rl)))
    push_cast; ring
  · rw [sub_self, abs_zero, zero_mul, Nat.cast_zero]
  · rw [ah]
    refine le_trans ((mS (div_le_div_of_nonneg_right (ru.trans (mul_le_mul_of_nonneg_right h2 (by norm_num))) (by norm_num))).trans
      (le_of_eq ?_)) (up _ _ (by norm_num))
    push_cast; ring
  · rw [ah]
    refine Nat.cast_div_le.trans (le_trans (le_of_eq ?_)
      (mS (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right h1 (by norm_num)).trans rl) (by norm_num))))
    push_cast; ring
  · rw [vh, sub_self, abs_zero, zero_mul, Nat.cast_zero]
  · have : |L - val rh| ≤ (farHi j : ℝ) / 1000 / 2000 := by norm_num at r3; linarith only [r3, h2, h3]
    refine le_trans ((mS this).trans (le_of_eq ?_)) (up _ _ (by norm_num))
    push_cast; ring
  · rw [Nat.cast_zero]; positivity
  · have : |val d - (L - val rh)| ≤ (farHi j : ℝ) / 1000 / 2 ^ 61 := by
      rw [show val d - (L - val rh) = val rh + val d - L by ring]
      exact e1.trans (div_le_div_of_nonneg_right h2 (by positivity))
    refine le_trans ((mS this).trans (le_of_eq ?_)) (up _ _ (by norm_num))
    push_cast; ring
  · have := c_near pos
    rw [SL.S_eq, show val (SL.word (cW pos).2) - (farC pos - val (SL.word (cW pos).1)) =
      -(farC pos - (val (SL.word (cW pos).1) + val (SL.word (cW pos).2))) by ring, abs_neg]
    refine (mS this).trans (le_of_eq ?_); push_cast; norm_num

/-- The range of `log|x|`. -/
private theorem range_ex {pos : Bool} {L : ℝ} (h1 : (farLo pos 0 : ℝ) / 1000 ≤ L) (h2 : L ≤ 1024) :
    ∃ j < 9, (farLo pos j : ℝ) / 1000 ≤ L ∧ L ≤ (farHi j : ℝ) / 1000 := by
  have hi : ∀ j, (farHi j : ℝ) / 1000 = 2 ^ (j + 2) := fun j => by unfold farHi; push_cast; field_simp
  have lo : ∀ j, (farLo pos (j + 1) : ℝ) / 1000 = 2 ^ (j + 2) := fun j => by
    unfold farLo; rw [ite_eq_right (Nat.succ_ne_zero j)]; push_cast; field_simp
  classical
  have ex : ∃ j, L ≤ (farHi j : ℝ) / 1000 := ⟨8, by rw [hi]; norm_num; exact h2⟩
  refine ⟨Nat.find ex, lt_of_le_of_lt (Nat.find_min' ex (m := 8) (by rw [hi]; norm_num; exact h2)) (by norm_num), ?_, Nat.find_spec ex⟩
  rcases h : Nat.find ex with _ | j
  · exact h1
  · rw [lo, ← hi]; exact (not_le.1 (Nat.find_min ex (m := j) (by omega))).le

/-- `-V`, with `V = Li₂(x)`. -/
private theorem neg_low {pos : Bool} {x L D : ℝ} (hD0 : pos = true → 0 ≤ D) (hD : |D| ≤ 1 / 4) (hx : x = farC pos - 1 / 2 * L ^ 2 - D) :
    L ^ 2 / 2 - 329 / 100 ≤ -x ∧ (pos = false → L ^ 2 / 2 + 139 / 100 ≤ -x) ∧ -x ≤ L ^ 2 / 2 + 2 := by
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  norm_num at p1 p2
  cases pos
  · rw [show farC false = -(Real.pi ^ 2 / 6) from rfl] at hx
    refine ⟨?_, fun _ => ?_, ?_⟩ <;> linarith only [p1, p2, d1, d2, hx]
  · rw [show farC true = Real.pi ^ 2 / 3 from rfl] at hx
    have := hD0 rfl
    refine ⟨?_, fun h => absurd h (by decide), ?_⟩ <;> linarith only [p1, p2, d1, d2, hx, this]

/-- The logarithm's range. -/
private theorem log_range {pos : Bool} {x : Binary64} (fx : Fin64 x) (hx : 1499 / 100 ≤ |val x|)
    (hp : pos = true → 169 / 10 ≤ val x) :
    (farLo pos 0 : ℝ) / 1000 ≤ Real.log (|val x|) ∧ 27 / 10 ≤ Real.log (|val x|) ∧ Real.log (|val x|) ≤ 1024 := by
  have g1 := Real.log_two_gt_d9
  have g2 := Real.log_two_lt_d9
  have h0 : 0 < |val x| := by linarith only [hx]
  have l1 : 27 / 10 ≤ Real.log (|val x|) := by
    have a : Real.log (2 ^ 39) ≤ Real.log (|val x| ^ 10) := Real.log_le_log (by positivity)
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 10))
    rw [Real.log_pow, Real.log_pow] at a; push_cast at a; linarith only [a, g1]
  refine ⟨?_, l1, ?_⟩
  · cases pos
    · refine le_trans (le_of_eq ?_) l1; unfold farLo; norm_num
    · have a : Real.log (2 ^ 4) ≤ Real.log (|val x|) := Real.log_le_log (by positivity)
        (le_trans (by norm_num) ((hp rfl).trans (le_abs_self _)))
      rw [Real.log_pow] at a; push_cast at a
      refine le_trans ?_ (show 277 / 100 ≤ Real.log (|val x|) by linarith only [a, g1])
      unfold farLo; norm_num
  · have a : Real.log (|val x|) ≤ Real.log (2 ^ 1024) := by
      refine Real.log_le_log h0 ((abs_val_le_max fx).trans ?_)
      rw [posMax_eq]
      calc (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) ≤ 2 ^ (53 : ℤ) * 2 ^ (971 : ℤ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 2 ^ 1024 := by rw [← zpow_add₀ (by norm_num), ← zpow_natCast]; norm_num
    rw [Real.log_pow] at a; push_cast at a; linarith only [a, g2]

/-- **`Li₂(x)`** for `|x| ≥ 14.99`. -/
theorem far_spec (b pos : Bool) {x rh d : Binary64} (fx : Fin64 x) (fr : Fin64 rh) (fd : Fin64 d) (hx : 1499 / 100 ≤ |val x|)
    (hp : pos = true → 169 / 10 ≤ val x) (hn : pos = false → val x < 0)
    (e1 : |val rh + val d - Real.log (|val x|)| ≤ |Real.log (|val x|)| / 2 ^ 61) (e2 : |val d| ≤ |Real.log (|val x|)| / 2 ^ 11) :
    Fin64 (farF b pos x rh d) ∧ |val (farF b pos x rh d) - dilog (val x)| ≤ ulp (dilog (val x)) := by
  obtain ⟨l0, l1, l2⟩ := log_range fx hx hp
  have hV := dilog_far (pos := pos) (x := val x) (fun h => by linarith only [hp h]) hn
  have hx0 : 0 < |val x| := by linarith only [hx]
  have hQ : |1 / val x| ≤ 100 / 1499 := by
    rw [abs_div, abs_one, div_le_div_iff₀ hx0 (by norm_num)]; linarith only [hx]
  have hQ0 : pos = true → 0 ≤ 1 / val x := fun h => by have := hp h; positivity
  generalize Real.log (|val x|) = L at l0 l1 l2 hV e1 e2
  have hLa : |L| = L := abs_of_nonneg (by linarith only [l1])
  rw [hLa] at e1 e2
  obtain ⟨j, hj, r1, r2⟩ := range_ex l0 l2
  have G := far_goods fx fr fd hx r1 r2 l1 l2 e1 e2
  set Q := 1 / val x
  have hpo := polyNear_spec far_poly (t := Q) (hQ.trans (by push_cast; norm_num))
  have hse := dilog_bC 20 (t := Q) (r := 1 / 14) (hQ.trans (by norm_num)) (by norm_num)
  have hD0 : pos = true → 0 ≤ dilog Q := fun h => (hQ0 h).trans (dilog_ge ((le_abs_self Q).trans (hQ.trans (by norm_num))))
  have hD : |dilog Q| ≤ 1 / 4 := (dilog_abs_le (hQ.trans (by norm_num))).trans (by linarith only [hQ])
  obtain ⟨n1, n2, n3⟩ := neg_low hD0 hD hV
  set V := dilog (val x)
  -- the polynomial
  have hP : |Q + Q ^ 2 * evw farW Q - dilog Q| ≤ 99 / 1000 / 2 ^ 54 := by
    set B := ∑ j ∈ range 20, (bC j : ℝ) * Q ^ j
    have a : |Q ^ 2 * (evw farW Q - B)| ≤ (100 / 1499) ^ 2 * (11 / 2 ^ 53) := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hQ 2) (hpo.trans (by push_cast; norm_num)) (abs_nonneg _) (by norm_num)
    rw [show Q + Q ^ 2 * evw farW Q - dilog Q = Q ^ 2 * (evw farW Q - B) - (dilog Q - (Q + Q ^ 2 * B)) by ring]
    refine (abs_sub _ _).trans ((add_le_add a hse).trans ?_)
    norm_num; linarith only [hQ]
  have low : 1 / 2 ≤ -V := by
    cases pos
    · have := n2 rfl; nlinarith only [this, l1]
    · have : (277 / 100 : ℝ) ≤ L := by refine le_trans (le_of_eq ?_) l0; unfold farLo; norm_num
      nlinarith only [this, n1]
  have hneg : 0 < -V := by linarith only [low]
  -- the budget
  have key : (farE j : ℝ) / 2 ^ 256 + 99 / 1000 / 2 ^ 54 ≤ ulp V / 2 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have v : 1 / 2 ≤ |V| := by
        rw [abs_of_neg (by linarith only [hneg])]; exact low
      have u := ulp_ge_pow (v := V) (E := -1) (by rw [zpow_neg_one]; norm_num at v ⊢; exact v)
      unfold farE; norm_num at u ⊢; linarith only [u]
    · have p : (4 : ℝ) ≤ 2 ^ (2 * j) := by
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 2 ≤ 2 * j by omega); norm_num at this; exact this
      have v : (2 : ℝ) ^ ((2 * j : ℕ) : ℤ) ≤ |V| := by
        rw [abs_of_neg (by linarith only [hneg]), zpow_natCast]
        have h : (2 : ℝ) ^ (j + 1) ≤ L := by
          refine le_trans (le_of_eq ?_) r1; unfold farLo; rw [ite_eq_right (by omega)]; push_cast; field_simp
        have h' := pow_le_pow_left₀ (by positivity) h 2
        rw [← pow_mul, show (j + 1) * 2 = 2 * j + 2 by ring, pow_add] at h'
        linarith only [h', n1, p]
      have u := ulp_ge_pow v
      rw [show ((2 * j : ℕ) : ℤ) - 52 = ((2 * j : ℕ) : ℤ) + (-52) by ring, zpow_add₀ (by norm_num), zpow_natCast] at u
      have e : (farE j : ℝ) = 2 ^ (2 * j) * 2 ^ 202 := by
        unfold farE; rw [ite_eq_right (by omega), show 2 ^ (2 * j + 203) = 2 ^ (2 * j) * 2 ^ 202 * 2 by rw [pow_add]; ring,
          Nat.mul_div_cancel _ (by norm_num)]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [e]
      generalize (2 : ℝ) ^ (2 * j) = Z at p u
      norm_num at u ⊢; linarith only [u, p]
  have bigV : |V| ≤ 2 ^ 20 := by
    rw [abs_of_neg (by linarith only [hneg])]; nlinarith only [n3, l1, l2]
  have bigE : ulp V / 2 ≤ 1 := by
    have := ulp_le_of_lt (v := V) (E := 21) (by linarith only [hneg]) (by norm_num) (bigV.trans_lt (by norm_num))
    norm_num at this; linarith only [this]
  have fin : ∀ ops : List SL.Op, outOK ops (farAV pos j) 4 (farE j) = true →
      (SL.irun ops (farIn pos x rh d) [Q, val rh, -val rh / 2, L - val rh, val (SL.word (cW pos).1), farC pos - val (SL.word (cW pos).1)]).getD 0 0 +
          (SL.irun ops (farIn pos x rh d) [Q, val rh, -val rh / 2, L - val rh, val (SL.word (cW pos).1), farC pos - val (SL.word (cW pos).1)]).getD 4 0 =
        val (SL.word (cW pos).1) + (farC pos - val (SL.word (cW pos).1)) -
          (val rh + (L - val rh)) * (val rh + (L - val rh) * val (SL.word 0x3fe0000000000000)) + val rh ^ 2 / 2 +
          val rh * (L - val rh) * (val (SL.word 0x3fe0000000000000)) - Q - Q ^ 2 * evw farW Q →
      Fin64 ((SL.run ops (farIn pos x rh d)).getD 4 (SL.word 0) + (SL.run ops (farIn pos x rh d)).getD 0 (SL.word 0)) ∧
        |val ((SL.run ops (farIn pos x rh d)).getD 4 (SL.word 0) + (SL.run ops (farIn pos x rh d)).getD 0 (SL.word 0)) - V| ≤ ulp V := by
    intro ops ho hi
    obtain ⟨f0, f4, a1, a2⟩ := out_spec ho G
    replace a2 := a2.resolve_left (by norm_num)
    rw [half64.1] at hi
    set r0 := (SL.run ops (farIn pos x rh d)).getD 0 (SL.word 0)
    set r4 := (SL.run ops (farIn pos x rh d)).getD 4 (SL.word 0)
    have e : |val r4 + val r0 - V| ≤ ulp V / 2 := by
      refine le_trans ?_ key
      rw [a2, hV]
      generalize (SL.irun ops _ _).getD 0 0 = I0 at hi a1 ⊢
      generalize (SL.irun ops _ _).getD 4 0 = I4 at hi ⊢
      rw [show I4 + val r0 - (farC pos - 1 / 2 * L ^ 2 - dilog Q) = (val r0 - I0) - (Q + Q ^ 2 * evw farW Q - dilog Q) by linear_combination hi]
      exact (abs_sub _ _).trans (add_le_add a1 hP)
    obtain ⟨f, v⟩ := add_ok f4 f0 (by
      have := abs_sub_abs_le_abs_sub (val r4 + val r0) V
      norm_num at bigV ⊢; linarith only [this, e, bigV, bigE])
    exact ⟨f, by rw [v]; exact faithful e⟩
  unfold farF
  cases b
  · exact fin _ (far_run j hj pos).2 (farIdealN _ _ _ _ _ _ _ _ _ _ _)
  · exact fin _ (far_run j hj pos).1 (farIdeal _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.Dilog.F64
