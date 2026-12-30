/-
The denominators of the fraction up to the mean, for at most `b` steps: positive (`qn_pos`) and falling in `x` (`qn_anti`), so that the comparison at the
edge is enough (`fr_edge`).
-/
module

public import Mathri.Special.BetaincReg.F64.FrBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Set Mathri.Special.BetaincReg PE

variable {a b x x0 : ℝ}

private theorem bt_pos (ha : 0 < a) (h0 : 0 < x) (h1 : x < 1) (hm : (a + b) * x ≤ a) {n : ℕ} (hn : (n : ℝ) ≤ b) : 0 < bt a b x n := by
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t1 : 0 ≤ n * (b - n) * x / (a + 2 * n - 1) := by
    rcases Nat.eq_zero_or_pos n with e | e
    · rw [e]; simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast e
      exact div_nonneg (mul_nonneg (mul_nonneg n0 (by linarith)) h0.le) (by linarith)
  have t2 : 0 < (a + n) / (a + 2 * n + 1) * (a - (a + b) * x + 1 + n * (2 - x)) :=
    mul_pos (by positivity) (by have := mul_nonneg n0 (show 0 ≤ 2 - x by linarith); linarith)
  unfold bt; linarith

private theorem al_nn (ha : 0 < a) (hb : 0 < b) (x : ℝ) {n : ℕ} (h1 : 1 ≤ n) (hn : (n : ℝ) ≤ b) : 0 ≤ al a b x n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast h1
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)) (sq_nonneg _)) (sq_nonneg _)

theorem qn_pos (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hm : (a + b) * x ≤ a) : ∀ n : ℕ, (n : ℝ) ≤ b + 1 → 0 < qn a b x n
  | 0, _ => by rw [qn_zero]; exact one_pos
  | 1, _ => by have := bt_pos (n := 0) ha h0 h1 hm (by push_cast; linarith); rw [Nat.cast_zero] at this; rw [qn_one]; exact this
  | n + 2, hn => by
    push_cast at hn
    have p1 := qn_pos ha hb h0 h1 hm (n + 1) (by push_cast; linarith)
    have p0 := qn_pos ha hb h0 h1 hm n (by linarith)
    have b1 := bt_pos (n := n + 1) ha h0 h1 hm (by push_cast; linarith)
    have a1 := al_nn (n := n + 1) ha hb x (by omega) (by push_cast; linarith)
    push_cast at b1 a1
    rw [qn_two]
    have := mul_pos b1 p1
    have := mul_nonneg a1 p0.le
    linarith

theorem qn_anti (ha : 0 < a) (hb : 0 < b) (h1 : x0 < 1) (hm : (a + b) * x0 ≤ a) {n : ℕ} (hn : ((n + 1 : ℕ) : ℝ) ≤ b) {t : ℝ} (ht : 0 < t) (htx : t ≤ x0) :
    qn a b x0 (n + 1) ≤ qn a b t (n + 1) := by
  choose d hd e using fun x => qn_der ha b x (n + 1)
  refine antitoneOn_of_deriv_nonpos (convex_Icc t x0) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) (left_mem_Icc.2 htx) (right_mem_Icc.2 htx) htx
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  have x0' : 0 < x := ht.trans hx.1
  have x1' : x < 1 := hx.2.trans h1
  have hm' : (a + b) * x ≤ a := (mul_le_mul_of_nonneg_left hx.2.le (by linarith)).trans hm
  have E := e x
  rw [qn_two] at E
  have p1 := qn_pos ha hb x0' x1' hm' (n + 1) (by linarith)
  have p0 := qn_pos ha hb x0' x1' hm' n (by push_cast at hn; linarith)
  have a1 := al_nn (n := n + 1) ha hb x (by omega) hn
  have s : sn a b x (n + 1 : ℕ) ≤ 0 := by
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    unfold sn
    push_cast
    exact neg_nonpos.2 (mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) x0'.le)
  push_cast at a1 s E
  by_contra h
  have := mul_pos (mul_pos x0' (by linarith : 0 < 1 - x)) (not_le.1 h)
  have := mul_nonneg a1 p0.le
  have := mul_nonneg (neg_nonneg.2 s) p1.le
  linarith

/-- **The comparison at the edge is enough** where `x^n·q_n` does not fall. -/
theorem fr_edge {q : BE} {B' D' n e : ℕ} (hB' : 0 < B') (hc : frC B' D' q n e = true) {w v α β : ℝ} (hu : 0 ≤ w) (hv : 0 ≤ v) (hα : 0 < α)
    (hK : 0 < q.K.r w v) (hZ : 0 < q.Z.r w v) (h0 : 0 < x0) (q0 : 0 < qn α β x0 n) (hq : ∀ s : ℝ, 0 ≤ s → qn α β x0 n ≤ (1 + s) ^ n * qn α β (x0 / (1 + s)) n)
    (eA : q.A.r w v = α * q.K.r w v) (eB : q.B.r w v = β * q.K.r w v) (eX : q.X.r w v = x0 * q.Z.r w v) {t : ℝ} (ht : 0 < t) (htx : t ≤ x0) :
    0 < qn α β t n ∧ |cn α β t n| ≤ 1 / 2 ^ e * qn α β t n ^ 2 := by
  unfold frC at hc
  rw [cmpS_eq] at hc
  have g3 := cmpOK_spec (q.isBox B' D' D') hB' hc hu hv
  have hR : q.A.r w v + q.B.r w v = (α + β) * q.K.r w v := by rw [eA, eB]; ring
  rw [hR, eA, eX, eB] at g3
  have ka := ka_pos hα n
  have dp := dr_pos (mul_pos hα hK) hK hZ n n le_rfl
  have g := fun (s : ℝ) (hs : 0 < s) => qn_gr (K := q.K.r w v) hα β x0 (q.Z.r w v) hs n
  have G1 := g 1 one_pos
  rw [one_pow, one_mul, div_one] at G1
  have h := tail_ok (m := 0) (ε := 1 / 2 ^ e) hα hK hZ h0 (n := n)
    ((mul_pos_iff_of_pos_left ka).1 (by rw [← G1]; exact mul_pos dp q0)) (fun s s0 => ?_) ?_ ht htx
  · simpa using h
  · have Gs := g (1 + s) (by linarith)
    rw [pow_zero, one_mul]
    refine le_of_mul_le_mul_left ?_ ka
    rw [← G1, ← Gs]
    exact (mul_le_mul_of_nonneg_left (hq s s0) dp.le).trans (le_of_eq (by ring))
  · have hp : (0 : ℝ) < 2 ^ e := by positivity
    simp only [Bool.cond_false] at g3
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp]; linarith only [g3]

/-- `x^n·q_n` does not fall: at most `b` steps, up to the mean. -/
theorem fr_sign (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x0) (h1 : x0 < 1) (hm : (a + b) * x0 ≤ a) {n : ℕ} (hn : ((n + 1 : ℕ) : ℝ) ≤ b) :
    0 < qn a b x0 (n + 1) ∧ ∀ s : ℝ, 0 ≤ s → qn a b x0 (n + 1) ≤ (1 + s) ^ (n + 1) * qn a b (x0 / (1 + s)) (n + 1) := by
  have q0 := qn_pos ha hb h0 h1 hm (n + 1) (by linarith)
  refine ⟨q0, fun s s0 => ?_⟩
  have w1 : 1 ≤ 1 + s := by linarith
  have an := qn_anti ha hb h1 hm hn (t := x0 / (1 + s)) (by positivity) (div_le_self h0.le w1)
  exact an.trans (le_mul_of_one_le_left (q0.le.trans an) (one_le_pow₀ w1))

/-- The same from a certificate. -/
theorem fr_mono {q : BE} {B D n : ℕ} (hB : 0 < B) (hc : frM B D q n = true) {w v α β : ℝ} (hu : 0 ≤ w) (hv : 0 ≤ v) (hα : 0 < α)
    (hK : 0 < q.K.r w v) (hZ : 0 < q.Z.r w v) (eA : q.A.r w v = α * q.K.r w v) (eB : q.B.r w v = β * q.K.r w v) (eX : q.X.r w v = x0 * q.Z.r w v) :
    0 < qn α β x0 n ∧ ∀ s : ℝ, 0 ≤ s → qn α β x0 n ≤ (1 + s) ^ n * qn α β (x0 / (1 + s)) n := by
  unfold frM at hc
  rw [monoS_eq] at hc
  obtain ⟨g1, g2⟩ := monoOK_spec (q.isBox B D D) hB hc hu hv
  have hR : q.A.r w v + q.B.r w v = (α + β) * q.K.r w v := by rw [eA, eB]; ring
  rw [hR, eA, eX] at g1 g2
  have ka := ka_pos hα n
  have dp := dr_pos (mul_pos hα hK) hK hZ n n le_rfl
  have g := fun (s : ℝ) (hs : 0 < s) => qn_gr (K := q.K.r w v) hα β x0 (q.Z.r w v) hs n
  have G1 := g 1 one_pos
  rw [one_pow, one_mul, div_one] at G1
  refine ⟨(mul_pos_iff_of_pos_left dp).1 (by rw [G1]; exact mul_pos ka g1), fun s s0 => ?_⟩
  have Gs := g (1 + s) (by linarith)
  have h := g2 s s0
  rw [pow_zero, one_mul] at h
  refine le_of_mul_le_mul_left ?_ dp
  rw [G1]
  exact (mul_le_mul_of_nonneg_left h ka.le).trans (le_of_eq (by rw [← Gs]; ring))

end Mathri.Special.BetaincReg.F64
