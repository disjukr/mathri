/-
`1/a` and `1/a²` to twice the precision, with FMA (`b`) or without: `q = RN(1/a)`, the rest `e = 1 - q·a` (`resP`,
`resP_spec`), and the pair `(h, l)` of `1/a²` (`invSq`, `invSq_spec`), `h = RN(q²)`, `l` the error of the square plus `2e·h`.
-/
module

public import Mathri.Special.F64.PairSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `1`. -/
def w1P : ℕ := 0x3ff0000000000000

/-- `1 - q·a`. -/
def resP (b : Bool) (q a : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma (-q) a (d64 w1P) else (d64 w1P - q * a) - mulE b q a (q * a)

/-- The pair of `1/a²`. -/
def invSq (b : Bool) (a : Binary64) : Binary64 × Binary64 :=
  let q := d64 w1P / a
  let e := resP b q a
  (q * q, mulE b q q (q * q) + (e + e) * (q * q))

section
variable {Γ : List Ty}

/-- `resP`, on `[q, …]`. -/
def resPIR (b : Bool) (a : Var Γ .f64) : Exp (.f64 :: Γ) .f64 :=
  if b then .fma64 (.neg64 (v# 0)) (.var a.succ) (.f64 w1P)
  else .let_ "p" (.mul64 (v# 0) (.var a.succ)) <|
    .sub64 (.sub64 (.f64 w1P) (v# 0)) (mulEIR b (v# 1) (.var a.succ.succ) (v# 0))

theorem resPIR_eval (b : Bool) (a : Var Γ .f64) (q : Binary64) (ρ : Env Γ) :
    (resPIR b a).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ) = resP b q (ρ.get a) := by
  cases b
  · simp only [resPIR, resP, Bool.false_eq_true, ite_false, Exp.evalP, mulEIR_eval, Env.get]
  · simp only [resPIR, resP, ite_true, Exp.evalP, Env.get]

/-- `invSq`. -/
def invSqIR (b : Bool) (a : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "1/a^2 as h + l: q = 1/a rounded, e = 1 - q*a, 1/a^2 = q^2*(1 + 2*e + ...).") <|
  .let_ "q" (.div64 (.f64 w1P) (.var a)) <|
  .let_ "e" (resPIR b a) <|
  .let_ "h" (.mul64 (v# 1) (v# 1)) <|
  .tcons (v# 0) (.tcons (.add64 (mulEIR b (v# 2) (v# 2) (v# 0)) (.mul64 (.add64 (v# 1) (v# 1)) (v# 0))) .tnil)

theorem invSqIR_eval (b : Bool) (a : Var Γ .f64) (ρ : Env Γ) :
    (invSqIR b a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = ((invSq b (ρ.get a)).1, (invSq b (ρ.get a)).2, ()) := by
  simp only [invSqIR, invSq, Exp.evalP, resPIR_eval, mulEIR_eval, Env.get]
end

private theorem one_ok : Fin64 (d64 w1P) ∧ val (d64 w1P) = 1 := by
  have := of_decodes (w := w1P) (q := 1) (by decide +kernel); push_cast at this; exact this

/-- **The quotient and its rest**, for `a` from `2^-60` to `2^60`. -/
theorem resP_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 60 ≤ val a) (h1 : val a ≤ 2 ^ 60) :
    Fin64 (d64 w1P / a) ∧ |val (d64 w1P / a) - 1 / val a| ≤ 1 / val a / 2 ^ 53 + 1 / 2 ^ 200 ∧
      Fin64 (resP b (d64 w1P / a) a) ∧
        |val (resP b (d64 w1P / a) a) - (1 - val (d64 w1P / a) * val a)| ≤ 1 / 2 ^ 101 ∧
          |1 - val (d64 w1P / a) * val a| ≤ 9 / 8 / 2 ^ 53 := by
  obtain ⟨f1, v1⟩ := one_ok
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have Q0 : 0 < 1 / val a := by positivity
  have Q1 : 1 / val a ≤ 2 ^ 60 := by
    rw [div_le_iff₀ a0]; norm_num at h0 ⊢; linarith only [h0]
  have Q2 : 1 / 2 ^ 60 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  have hQa : 1 / val a * val a = 1 := by field_simp
  have eQ : val (d64 w1P) / val a = 1 / val a := by rw [v1]
  obtain ⟨fq, vq⟩ := div_ok f1 fa a0.ne' (by rw [eQ, abs_of_pos Q0]; linarith only [Q1])
  have eq := rn_err (val (d64 w1P) / val a)
  rw [← vq, eQ, abs_of_pos Q0] at eq
  refine ⟨fq, eq, ?_⟩
  set q := d64 w1P / a
  have eq' := abs_le.1 eq
  have E1 : |1 - val q * val a| ≤ 9 / 8 / 2 ^ 53 := by
    rw [show 1 - val q * val a = -((val q - 1 / val a) * val a) by rw [sub_mul, hQa]; ring, abs_neg, abs_mul, abs_of_pos a0]
    have := mul_le_mul_of_nonneg_right eq a0.le
    rw [add_mul, div_mul_eq_mul_div, hQa] at this
    linarith only [this, h1]
  have E1' := abs_le.1 E1
  have hqa : |val q * val a| ≤ 1 + 1 / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [E1'.1, E1'.2]
  suffices h : Fin64 (resP b q a) ∧ |val (resP b q a) - (1 - val q * val a)| ≤ 1 / 2 ^ 101 from ⟨h.1, h.2, E1⟩
  unfold resP
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have q0 : 0 < val q := by linarith only [eq'.1, Q2]
    obtain ⟨fp, fe, ep, ee⟩ := mulE_spec false fq fa (by rw [abs_of_pos q0]; linarith only [eq'.1, Q2])
        (by rw [abs_of_pos q0]; linarith only [eq'.2, Q1]) (by rw [abs_of_pos a0]; linarith only [h0])
        (by rw [abs_of_pos a0]; linarith only [h1]) (by linarith only [hqa])
    have ep' := abs_le.1 ep
    have s1 : |val (d64 w1P) - val (q * a)| ≤ 3 / 2 ^ 53 := by
      rw [v1, abs_le]; constructor <;> linarith only [ep'.1, ep'.2, hqa, E1'.1, E1'.2]
    obtain ⟨g1, k1⟩ := sub_ok f1 fp (by linarith only [s1])
    have r1 := rn_err (val (d64 w1P) - val (q * a))
    rw [← k1, v1] at r1
    rw [v1] at s1
    have r1' := abs_le.1 r1
    have ee' := abs_le.1 ee
    have hb1 : |val (d64 w1P - q * a) - val (mulE false q a (q * a)) - (1 - val q * val a)| ≤ 1 / 2 ^ 103 := by
      rw [abs_le]; constructor <;> linarith only [r1'.1, r1'.2, ee'.1, ee'.2, s1, hqa]
    have hb1' := abs_le.1 hb1
    have s2 : |val (d64 w1P - q * a) - val (mulE false q a (q * a))| ≤ 2 / 2 ^ 53 := by
      rw [abs_le]; constructor <;> linarith only [hb1'.1, hb1'.2, E1'.1, E1'.2]
    obtain ⟨g2, k2⟩ := sub_ok g1 fe (by linarith only [s2])
    have r2 := abs_le.1 (rn_err (val (d64 w1P - q * a) - val (mulE false q a (q * a))))
    rw [← k2] at r2
    refine ⟨g2, ?_⟩
    rw [abs_le]; constructor <;> linarith only [r2.1, r2.2, s2, hb1'.1, hb1'.2]
  · simp only [ite_true]
    have fn : Fin64 (-q) := neg_fin fq
    have vn : val (-q) = -val q := val_neg fq
    have s : |val (-q) * val a + val (d64 w1P)| ≤ 9 / 8 / 2 ^ 53 := by
      rw [vn, v1, show -val q * val a + 1 = 1 - val q * val a by ring]; exact E1
    have g := fma_fin fn fa f1 (s.trans (by norm_num))
    have r := rn_err (val (-q) * val a + val (d64 w1P))
    rw [← fma_val g] at r
    refine ⟨g, ?_⟩
    rw [show 1 - val q * val a = val (-q) * val a + val (d64 w1P) by rw [v1, vn]; ring]
    linarith only [r, s]

/-- **`1/a²`** for `a` from `2^-30` to `2`. -/
theorem invSq_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 30 ≤ val a) (h1 : val a ≤ 2) :
    Fin64 (invSq b a).1 ∧ Fin64 (invSq b a).2 ∧
      |val (invSq b a).1 + val (invSq b a).2 - 1 / val a ^ 2| ≤ 1 / val a ^ 2 / 2 ^ 98 ∧
      |val (invSq b a).2| ≤ 1 / val a ^ 2 / 2 ^ 50 := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨fq, eq, fe, ee, E1⟩ := resP_spec b fa (by linarith only [h0]) (by linarith only [h1])
  unfold invSq
  dsimp only
  set q := d64 w1P / a
  set e := resP b q a
  have hQa : 1 / val a * val a = 1 := by field_simp
  have hV : 1 / val a ^ 2 = 1 / val a * (1 / val a) := by field_simp
  have Q1 : 1 / val a ≤ 2 ^ 30 := by rw [div_le_iff₀ a0]; norm_num at h0 ⊢; linarith only [h0]
  have Q2 : 1 / 2 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  rw [hV]
  set Q := 1 / val a
  -- `δ = 1 - q·a`, `q = Q·(1 - δ)`
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - val q * val a := ⟨_, rfl⟩
  have hq : val q = Q * (1 - δ) := by rw [hδ, sub_sub_cancel, mul_comm (val q), ← mul_assoc, hQa, one_mul]
  rw [← hδ] at ee E1
  have d1 := abs_le.1 E1
  have d2 : δ * δ ≤ 2 / 2 ^ 106 := by
    have := mul_le_mul E1 E1 (abs_nonneg _) (by positivity); rw [abs_mul_abs_self] at this; linarith only [this]
  have d20 := mul_self_nonneg δ
  set V := Q * Q with hVd
  have V1 : V ≤ 2 ^ 60 := (mul_le_mul Q1 Q1 (by linarith only [Q2]) (by positivity)).trans (by norm_num)
  have V0 : 1 / 4 ≤ V := le_trans (by norm_num) (mul_le_mul Q2 Q2 (by norm_num) (by linarith only [Q2]))
  have Vp : 0 < V := by linarith only [V0]
  have hqq : val q * val q = V * (1 - 2 * δ + δ * δ) := by rw [hq, hVd]; ring
  have w0 : |2 * δ - δ * δ| ≤ 5 / 2 / 2 ^ 53 := by rw [abs_le]; constructor <;> linarith only [d1.1, d1.2, d2, d20]
  have w1 : |val q * val q - V| ≤ V * (5 / 2 / 2 ^ 53) := by
    rw [hqq, show V * (1 - 2 * δ + δ * δ) - V = -(V * (2 * δ - δ * δ)) by ring, abs_neg, abs_mul, abs_of_pos Vp]
    exact mul_le_mul_of_nonneg_left w0 Vp.le
  have w1' := abs_le.1 w1
  have hq0 : 0 < val q := by rw [hq]; exact mul_pos (by linarith only [Q2]) (by linarith only [d1.2])
  have hq1 : 1 / 4 ≤ val q := by
    rw [hq]; exact le_trans (by norm_num) (mul_le_mul Q2 (show 1 / 2 ≤ 1 - δ by linarith only [d1.2]) (by norm_num) (by linarith only [Q2]))
  have hq2 : val q ≤ 2 ^ 31 := by
    rw [hq]
    exact (mul_le_mul Q1 (show 1 - δ ≤ 2 by linarith only [d1.1]) (by linarith only [d1.2]) (by positivity)).trans (by norm_num)
  have pq : 0 < val q * val q := mul_pos hq0 hq0
  obtain ⟨fh, fm, eh, em⟩ := mulE_spec b fq fq (by rw [abs_of_pos hq0]; linarith only [hq1]) (by rw [abs_of_pos hq0]; linarith only [hq2])
    (by rw [abs_of_pos hq0]; linarith only [hq1]) (by rw [abs_of_pos hq0]; linarith only [hq2])
    (by rw [abs_of_pos pq]; linarith only [w1'.2, V1])
  rw [abs_of_pos pq] at eh em
  set h := q * q
  set m := mulE b q q h
  have eh' := abs_le.1 eh
  have em' := abs_le.1 em
  have ee' := abs_le.1 ee
  -- `h ≈ V`
  have hh : |val h - V| ≤ V * (4 / 2 ^ 53) := by
    rw [abs_le]; constructor <;> linarith only [eh'.1, eh'.2, w1'.1, w1'.2, V0]
  have hh' := abs_le.1 hh
  have hm : |val m| ≤ V * (9 / 8 / 2 ^ 53) := by
    rw [abs_le]; constructor <;> linarith only [em'.1, em'.2, eh'.1, eh'.2, w1'.1, w1'.2, V0]
  -- `2e`
  have he : |val e| ≤ 5 / 4 / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [ee'.1, ee'.2, d1.1, d1.2]
  obtain ⟨f2, k2⟩ := add_ok fe fe (by rw [← two_mul, abs_mul, abs_two]; linarith only [he])
  have r2 := rn_err (val e + val e)
  rw [← k2, ← two_mul, abs_mul, abs_two] at r2
  have r2' := abs_le.1 r2
  have h2 : |val (e + e) - 2 * δ| ≤ 1 / 2 ^ 99 := by
    rw [abs_le]; constructor <;> linarith only [r2'.1, r2'.2, he, ee'.1, ee'.2]
  have h2' := abs_le.1 h2
  have h3 : |val (e + e)| ≤ 11 / 4 / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [h2'.1, h2'.2, d1.1, d1.2]
  -- the product
  have p1 : |val (e + e) * val h - 2 * δ * V| ≤ V / 2 ^ 98 * (3 / 4) := by
    rw [show val (e + e) * val h - 2 * δ * V = (val (e + e) - 2 * δ) * V + val (e + e) * (val h - V) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul _ V, abs_mul _ (val h - V), abs_of_pos Vp]
    have t1 := mul_le_mul_of_nonneg_right h2 Vp.le
    have t2 := mul_le_mul h3 hh (abs_nonneg _) (by positivity)
    linarith only [t1, t2, Vp]
  have p1' := abs_le.1 p1
  have p2 : |val (e + e) * val h| ≤ V * (3 / 2 ^ 53) := by
    have a1 := mul_le_mul_of_nonneg_right d1.1 Vp.le
    have a2 := mul_le_mul_of_nonneg_right d1.2 Vp.le
    rw [abs_le]; constructor <;> linarith only [p1'.1, p1'.2, a1, a2, Vp]
  obtain ⟨fp, kp⟩ := mul_ok f2 fh (by linarith only [p2, V1])
  have rp := rn_err (val (e + e) * val h)
  rw [← kp] at rp
  have rp' := abs_le.1 rp
  have p3 : |val ((e + e) * h)| ≤ V * (4 / 2 ^ 53) := by
    have := abs_le.1 p2
    rw [abs_le]; constructor <;> linarith only [rp'.1, rp'.2, p2, this.1, this.2, V0]
  have p4 := abs_add_le (val m) (val ((e + e) * h))
  obtain ⟨fl, kl⟩ := add_ok fm fp (by linarith only [p4, hm, p3, V1])
  have rl := rn_err (val m + val ((e + e) * h))
  rw [← kl] at rl
  have rl' := abs_le.1 rl
  have a4 := abs_le.1 (p4.trans (add_le_add hm p3))
  refine ⟨fh, fl, ?_, ?_⟩
  · have e1 : V = val q * val q + 2 * δ * V - V * (δ * δ) := by rw [hqq]; ring
    have t := mul_le_mul_of_nonneg_left d2 Vp.le
    have t0 := mul_nonneg Vp.le d20
    rw [abs_le]
    constructor <;> linarith only [rl'.1, rl'.2, p4, hm, p3, rp'.1, rp'.2, p2, p1'.1, p1'.2, em'.1, em'.2, w1'.1, w1'.2, V0, e1, t, t0]
  · rw [abs_le]
    constructor <;> linarith only [rl'.1, rl'.2, p4, hm, p3, a4.1, a4.2, V0]

end Mathri.Special.F64
