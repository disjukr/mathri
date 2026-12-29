/-
`R_C(1, 1 + e)` in the halvings of `ellint_3f`: the series `rc` for `|e| ≤ 0.172` (`rcH_ok`), and for the slow arm (`rcG_ok`), where `e`
comes near `-1`, also a logarithm of `1 + 2r(1 + r)/(1 + e)`, `r = √(-e)`, with `1 + e` computed without a cancellation.
-/
module

public import Mathri.Special.Ellint3.F32.Step
public import Mathri.Special.Ellint3.F32.Log
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats

/-- The series. -/
def rcH (b : Bool) (e _ : Binary64) : Binary64 := rc b e

/-- The logarithm. -/
def rcL (e f : Binary64) : Binary64 :=
  let r := ExecFloat.Binary.sqrt (-e)
  let r2 := d64 0x4000000000000000 * r
  lg (r2 * (d64 0x3ff0000000000000 + r) / f) / r2

def rcG (b : Bool) (e f : Binary64) : Binary64 := if e < d64 0xbfc0000000000000 then rcL e f else rc b e

theorem rcI_ge {e : ℝ} (h : |e| ≤ 172 / 1000) : 3 / 4 ≤ rcI e ∧ rcI e ≤ 5 / 4 := by
  have s := abs_le.1 (rcI_ser h)
  have p : |rcP e - 1| ≤ 1 / 10 := by
    obtain ⟨a, b⟩ := abs_le.1 h
    have q : ∀ n, |e| ^ n ≤ (172 / 1000) ^ n := fun n => pow_le_pow_left₀ (abs_nonneg _) h n
    have r : rcP e - 1 = e * (-1/3 + 1/5 * e + (-1/7) * e ^ 2 + 1/9 * e ^ 3 + (-1/11) * e ^ 4 + 1/13 * e ^ 5 + (-1/15) * e ^ 6 + 1/17 * e ^ 7 +
      (-1/19) * e ^ 8 + 1/21 * e ^ 9 + (-1/23) * e ^ 10) := by unfold rcP; ring
    have t : ∀ n, |e ^ (n + 1)| ≤ 172 / 1000 := fun n => by
      rw [abs_pow]; exact (q (n + 1)).trans ((pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)))
    have b2 : |-1/3 + 1/5 * e + (-1/7) * e ^ 2 + 1/9 * e ^ 3 + (-1/11) * e ^ 4 + 1/13 * e ^ 5 + (-1/15) * e ^ 6 + 1/17 * e ^ 7 +
      (-1/19) * e ^ 8 + 1/21 * e ^ 9 + (-1/23) * e ^ 10| ≤ 58 / 100 := by
      have h2 := abs_le.1 (t 1); have h3 := abs_le.1 (t 2); have h4 := abs_le.1 (t 3); have h5 := abs_le.1 (t 4)
      have h6 := abs_le.1 (t 5); have h7 := abs_le.1 (t 6); have h8 := abs_le.1 (t 7); have h9 := abs_le.1 (t 8); have h10 := abs_le.1 (t 9)
      rw [abs_le]
      constructor
      · linarith only [a, b, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2]
      · linarith only [a, b, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2]
    rw [r, abs_mul]
    exact (mul_le_mul h b2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have p := abs_le.1 p
  norm_num at s ⊢
  constructor <;> linarith only [s.1, s.2, p.1, p.2]

theorem rcH_ok (b : Bool) {E : ℝ} (h : |E| ≤ 172 / 1000) : RcOK (rcH b) E := by
  intro e f fe he _ _
  obtain ⟨fr, er⟩ := rc_spec b fe h (he.trans (by norm_num; linarith only [h]))
  obtain ⟨l, u⟩ := rcI_ge h
  refine ⟨fr, by linarith only [l], .inr (le_trans (by norm_num) l), u.trans (by norm_num), er.trans ?_⟩
  norm_num; linarith only [l]

private theorem val_c : val (d64 0xbfc0000000000000) = -(1 / 8) ∧ Fin64 (d64 0xbfc0000000000000) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0xbfc0000000000000) (q := -1 / 8) (by decide +kernel)
  refine ⟨?_, f⟩
  rw [show val (d64 0xbfc0000000000000) = val (ExecFloat.Binary.ofNatBits 0xbfc0000000000000) from rfl, e]; norm_num

/-- The logarithm for `E ≤ -1/10`. -/
private theorem rcL_ap {E : ℝ} (h : E ≤ -(1 / 10)) (hE : 1 / 2 ^ 98 ≤ 1 + E) {e f : Binary64} (fe : Fin64 e) (he : |val e - E| ≤ 1 / 2 ^ 37 * |E| + 1 / 2 ^ 60)
    (hf : Ap 40000 424 f (1 + E)) : Ap (2 ^ 19) 64 (rcL e f) (rcI E) := by
  have pE : 0 < 1 + E := lt_of_lt_of_le (by positivity) hE
  have n0 : 0 < -E := by linarith only [h]
  have n1 : -E < 1 := by linarith only [pE]
  rw [abs_of_neg (by linarith only [h] : E < 0)] at he
  have ne : Ap (2 ^ 15 + 1) (2 * 5) (-e) (-E) := by
    refine ⟨neg_fin fe, n0.le, .inr (by norm_num; linarith only [h]), by norm_num; linarith only [n1], ?_⟩
    rw [val_neg fe, show -val e - -E = -(val e - E) by ring, abs_neg]
    refine he.trans ?_
    norm_num; linarith only [h]
  have r := ne.sqrt (by norm_num) (by norm_num)
  have hr := Real.sq_sqrt n0.le
  set ρ := √(-E)
  have ρ0 : 0 < ρ := Real.sqrt_pos.2 n0
  have ρ1 : ρ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt n0.le n1
  have e1 : E = -(ρ * ρ) := by linarith only [hr]
  have o := (one_ap (show (0 : ℝ) ≤ (2 ^ 15 + 1) / 2 + 2 by norm_num) 5).add r (by norm_num) (by norm_num)
  have r2 := two_ap.mul r le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g := r2.mul o (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f' : Ap 40000 98 f (1 + E) := hf.range hE (by norm_num; linarith only [n1, h])
  have q := g.div f' pE (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q0 : 0 < 2 * ρ * (1 + ρ) / (1 + E) := by positivity
  have l := lg_ap q q0 (by norm_num) (by norm_num) (by norm_num)
  have d := l.div r2 (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have eq : rcI E = Real.log (1 + 2 * ρ * (1 + ρ) / (1 + E)) / (2 * ρ) := by
    rw [e1, rcI_neg ρ0 ρ1]; congr 4; ring
  rw [← eq] at d
  have ρ2 : 3 / 10 ≤ ρ := Real.le_sqrt_of_sq_le (by linarith only [h])
  have lo : 1 / 2 ≤ rcI E := by
    rw [eq, le_div_iff₀ (by positivity)]
    have t := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 2 * ρ * (1 + ρ) / (1 + E) by linarith only [q0])
    refine le_trans ?_ t
    have pm : 0 < 1 - ρ := by linarith only [ρ1]
    have : 1 + 2 * ρ * (1 + ρ) / (1 + E) = (1 + ρ) / (1 - ρ) := by
      rw [show 1 + E = (1 - ρ) * (1 + ρ) by rw [e1]; ring]; field_simp; ring
    rw [this, inv_div, show 1 - (1 - ρ) / (1 + ρ) = 2 * ρ / (1 + ρ) by field_simp; ring, le_div_iff₀ (by positivity)]
    nlinarith only [ρ0, ρ1]
  have hi : rcI E ≤ 2 ^ 64 := by
    rw [eq, div_le_iff₀ (by positivity)]
    have a : 2 * ρ * (1 + ρ) / (1 + E) ≤ 4 * 2 ^ 98 := by
      rw [div_le_iff₀ pE]
      have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 4 * 2 ^ 98)
      have k : (4 * 2 ^ 98 : ℝ) * (1 / 2 ^ 98) = 4 := by norm_num
      nlinarith only [ρ0, ρ1, this, k]
    have b : Real.log (1 + 2 * ρ * (1 + ρ) / (1 + E)) ≤ Real.log (2 ^ 101) := Real.log_le_log (by linarith only [q0]) (by norm_num at a ⊢; linarith only [a])
    rw [Real.log_pow] at b
    have c := Real.log_two_lt_d9
    push_cast at b
    norm_num at b c ⊢
    linarith only [b, c, ρ2]
  have d := d.range (l := 64) (le_trans (by norm_num) lo) hi
  exact d.mono (by norm_num) le_rfl

theorem rcG_ok (b : Bool) {E : ℝ} (h : E ≤ 172 / 1000) : RcOK (rcG b) E := by
  intro e f fe he hf hE
  obtain ⟨vc, fc⟩ := val_c
  unfold rcG
  have E1 : |E| ≤ 1 := by rw [abs_le]; constructor <;> [linarith only [hE, show (0 : ℝ) < 1 / 2 ^ 98 by positivity]; linarith only [h]]
  have he' := abs_le.1 (he.trans (show 1 / 2 ^ 37 * |E| + 1 / 2 ^ 60 ≤ 1 / 1000 by norm_num; linarith only [E1]))
  split_ifs with c
  · rw [lt_iff fe fc, vc] at c
    exact rcL_ap (by linarith only [c, he'.1]) hE fe he hf
  · rw [lt_iff fe fc, vc, not_lt] at c
    exact rcH_ok b (by rw [abs_le]; constructor <;> linarith only [c, h, he'.2]) e f fe he hf hE

end Mathri.Special.Ellint3.F32
