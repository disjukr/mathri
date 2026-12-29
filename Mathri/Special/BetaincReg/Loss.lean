/-
`I_x(a, b)/(1 - I_x(a, b))` for `a ≥ 1` on the regions of the fraction: what `1 - V` loses of the relative accuracy of `V`. For every `x`

    1 - I_x(a, b) ≥ D/(b·x),      D = x^a·(1-x)^b/B(a, b)                                  (`co_low`),

an equality at `a = 1`, and `I_x(a, b) ≤ (64/63)·D·p₅/q₅` at the end `x0` of a region. So `I ≤ κ·(1 - I)` where
`(64/63)·b·x0·p₅ ≤ κ·q₅`, which the kernel checks as in `Mathri.Special.BetaincReg.Boxes`; and `I` increases with `x`.
-/
module

public import Mathri.Special.BetaincReg.Boxes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Numerics Set PE

section
variable {a b x : ℝ}

theorem dn_symm (a b x : ℝ) : dn b a (1 - x) = dn a b x := by
  unfold dn
  rw [sub_sub_cancel, ProbabilityTheory.beta, ProbabilityTheory.beta, mul_comm (Real.Gamma b), add_comm b a, mul_comm ((1 - x) ^ b)]

/-- **The other side from below.** -/
theorem co_low (ha : 1 ≤ a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : dn a b x / (b * x) ≤ 1 - betainc a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have key : 0 ≤ betainc b a (1 - x) - dn b a (1 - x) / (b * (1 - (1 - x))) := by
    have y0 : 0 < 1 - x := by linarith only [h1]
    have y1 : 1 - x < 1 := by linarith only [h0]
    have hd : ∀ t ∈ Ioo 0 (1 - x), HasDerivAt (fun t => betainc b a t - dn b a t / (b * (1 - t)))
        (dn b a t * ((a - 1) * t) / (t * (1 - t)) / (b * (1 - t))) t := fun t ht => by
      have t1 : t < 1 := ht.2.trans y1
      have z0 : 0 < 1 - t := by linarith only [t1]
      have t0 := ht.1
      have d := (inc_der (b := a) hb t0 t1).sub ((dn_der (a := b) (b := a) t0 t1).div (((hasDerivAt_id t).const_sub 1).const_mul b) (by simp only [id]; positivity))
      refine d.congr_deriv ?_
      simp only [id]
      field_simp; ring
    have cont : ContinuousOn (fun t => betainc b a t - dn b a t / (b * (1 - t))) (Icc 0 (1 - x)) :=
      (inc_cont hb y0.le y1).sub ((dn_cont hb y1).div (by fun_prop) fun t ht => by
        have : 0 < 1 - t := by linarith only [ht.2, h0]
        positivity)
    have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - x)) cont
      (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t ht).deriv]
        have z0 : 0 < 1 - t := by linarith only [ht.2, y1]
        have t0 := ht.1
        have := dn_pos hb a0 t0 (by linarith only [z0])
        have a1 : 0 ≤ a - 1 := by linarith only [ha]
        positivity)
    have m := mono (left_mem_Icc.2 y0.le) (right_mem_Icc.2 y0.le) y0.le
    simpa only [betainc_zero, dn_zero hb, zero_div, sub_zero] using m
  have e := betainc_add_betainc a0 hb h0.le h1.le
  rw [dn_symm, sub_sub_cancel] at key
  linarith only [key, e]

theorem inc_mono (ha : 0 < a) (hb : 0 < b) {x0 : ℝ} (h0 : 0 < x) (hx : x ≤ x0) (h1 : x0 < 1) : betainc a b x ≤ betainc a b x0 := by
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x0) (inc_cont (b := b) ha (h0.le.trans hx) h1)
    (fun t ht => by rw [interior_Icc] at ht; exact (inc_der ha ht.1 (ht.2.trans h1)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      have t1 := ht.2.trans h1
      rw [(inc_der ha ht.1 t1).deriv]
      exact div_nonneg (dn_pos ha hb ht.1 t1).le (mul_nonneg ht.1.le (by linarith only [t1])))
  exact mono ⟨h0.le, hx⟩ ⟨h0.le.trans hx, le_rfl⟩ hx
end

/-! `p_n` and `q_n`, scaled. -/

/-- `(p_n, p_(n+1))` or `(q_n, q_(n+1))` from the first two, times the products of `K·Z·(A+(2k-1)K)·(A+(2k+1)K)`. -/
def syP (A B K X Z y0 y1 : PE) : ℕ → PE × PE
  | 0 => (y0, y1)
  | n + 1 =>
    let y := syP A B K X Z y0 y1 n
    let k := fun i : ℤ => add A (mul (c i) K)
    let s1 := k (2 * n + 1)
    let s2 := k (2 * n + 3)
    let m := mul (c (n + 1)) (add B (mul (c (-(n + 1))) K))
    (y.2, add (mul (add (add (mul (mul (c (n + 1)) (mul K Z)) (mul s1 s2)) (mul (mul m X) (mul K s2)))
        (mul (mul (k (n + 1)) s1) (add (add (mul A Z) (mul (c (-1)) (mul (add A B) X)))
          (add (mul K Z) (mul (c (n + 1)) (add (mul (c 2) (mul K Z)) (mul (c (-1)) (mul K X)))))))) y.2)
      (mul (mul (mul (mul (k n) (add (add A B) (mul (c n) K))) (mul m (mul X X))) (mul K (mul s2 (if n = 0 then c 1 else k (2 * n - 1))))) y.1))

section
variable {A B K X Z : PE} {u v a b x : ℝ}

private theorem sy_ok (ha : 0 < a) (hK : 0 < K.r u v) (hZ : 0 < Z.r u v) (eA : A.r u v = a * K.r u v)
    (eB : B.r u v = b * K.r u v) (eX : X.r u v = x * Z.r u v) (n : ℕ) : ∃ o o' : ℝ, 0 < o ∧ 0 < o' ∧
      o' = o * (K.r u v * Z.r u v * (if n = 0 then 1 else (a + (2 * n - 1)) * K.r u v) * ((a + (2 * n + 1)) * K.r u v)) ∧
      ∀ {y0 y1 : PE} {r0 r1 : ℝ}, y0.r u v = r0 → y1.r u v = r1 * (K.r u v * Z.r u v * ((a + 1) * K.r u v)) →
        (syP A B K X Z y0 y1 n).1.r u v = o * rc a b x r0 r1 n ∧ (syP A B K X Z y0 y1 n).2.r u v = o' * rc a b x r0 r1 (n + 1) := by
  induction n with
  | zero =>
    refine ⟨1, _, one_pos, ?_, rfl, fun h0 h1 => ⟨by simp [syP, rc, h0], ?_⟩⟩
    · simp only [ite_true]; push_cast; positivity
    · simp only [syP, rc, h1, ite_true]; push_cast; ring
  | succ n ih =>
    obtain ⟨o, o', o0, o0', e, h⟩ := ih
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have p1 : 0 < a + (2 * (n : ℝ) + 1) := by positivity
    have p2 : 0 < a + (2 * ((n : ℝ) + 1) + 1) := by positivity
    refine ⟨o', _, o0', ?_, rfl, fun {y0 y1 r0 r1} h0 h1 => ⟨(h h0 h1).2, ?_⟩⟩
    · rw [ite_eq_right (Nat.succ_ne_zero n)]; push_cast
      have : 0 < a + (2 * ((n : ℝ) + 1) - 1) := by linarith only [p1]
      positivity
    · obtain ⟨i1, i2⟩ := h h0 h1
      have hs : (if n = 0 then c 1 else add A (mul (c (2 * n - 1)) K)).r u v = if n = 0 then 1 else (a + (2 * n - 1)) * K.r u v := by
        split
        · simp [PE.r]
        · simp only [PE.r, eA]; push_cast; ring
      rw [rc]
      simp only [syP, PE.r, hs, i1, i2, eA, eB, eX, bt, al, ite_eq_right (Nat.succ_ne_zero n)]
      push_cast
      have e1 : a + 2 * ((n : ℝ) + 1) - 1 = a + (2 * n + 1) := by ring
      have e2 : a + 2 * ((n : ℝ) + 1) + 1 = a + (2 * (n + 1) + 1) := by ring
      have e3 : a + (2 * ((n : ℝ) + 1) - 1) = a + (2 * n + 1) := by ring
      rw [e1, e2, e3]
      generalize (if n = 0 then (1 : ℝ) else (a + (2 * n - 1)) * K.r u v) = s0 at *
      generalize rc a b x r0 r1 (n + 1) = Y1
      generalize rc a b x r0 r1 n = Y0
      generalize K.r u v = k at *
      generalize Z.r u v = z at *
      rw [e]
      field_simp
      ring

/-- `64·b·x0·p₅ ≤ 63·κ·q₅` for `κ = κ₄/4`. -/
def lossE (q : BE) (κ4 : ℤ) : PE :=
  let s1 := add q.A q.K
  let P := syP q.A q.B q.K q.X q.Z (c 0) (mul (mul q.K q.Z) s1) 4
  let Q := syP q.A q.B q.K q.X q.Z (c 1)
    (mul q.A (add (add (mul q.A q.Z) (mul (c (-1)) (mul (add q.A q.B) q.X))) (mul q.K q.Z))) 4
  add (mul (c (63 * κ4)) (mul (mul q.K q.Z) Q.2)) (mul (c (-256)) (mul (mul q.B q.X) P.2))

def BE.loss (q : BE) (κ4 : ℤ) : Bool :=
  monoOK 420 32 32 (q.box 420 32) 5 0 && cmpOK 1000 80 80 (q.box 1000 80) 5 6 false &&
    nnP 420 40 32 1600 ((lossE q κ4).p 420 40)

/-- **The loss on a box.** -/
theorem loss_box {q : BE} {κ4 : ℤ} (h : q.loss κ4 = true) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 1 ≤ a) (hb : 0 < b)
    (hK : 0 < q.K.r u v) (hZ : 0 < q.Z.r u v) (hX : 0 < q.X.r u v) (eA : q.A.r u v = a * q.K.r u v)
    (eB : q.B.r u v = b * q.K.r u v) {x0 : ℝ} (e0 : x0 = q.X.r u v / q.Z.r u v) (h1 : x0 < 1) (h0 : 0 < x) (hx : x ≤ x0) :
    betainc a b x ≤ κ4 / 4 * (1 - betainc a b x) := by
  have a0 : 0 < a := by linarith only [ha]
  unfold BE.loss at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hm, hc⟩, hl⟩ := h
  have x00 : 0 < x0 := h0.trans_le hx
  have eX : q.X.r u v = x0 * q.Z.r u v := by rw [e0]; field_simp
  have tl : ∀ t, 0 < t → t ≤ x0 → 0 < qn a b t 5 ∧ |cn a b t 5| ≤ 1 / 2 ^ 6 * qn a b t 5 ^ 2 := fun t t0 tx => by
    have := box_tail (q.isBox 420 32 32) (q.isBox 1000 80 80) (by norm_num) (by norm_num) (by norm_num) hm hc hu hv a0 hK hZ x00 eA eB eX t0 tx
    simpa using this
  have ac := frac_near a0 hb x00 h1 5 (ε := 1 / 2 ^ 6) (fun t ht => by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e]; exact (qn_at0 a0 b 5).ne'
    · exact (tl t e ht.2).1.ne') fun t ht => (tl t ht.1 ht.2.le).2
  have q0 := (tl x0 x00 le_rfl).1
  obtain ⟨o, o', -, o0', -, H⟩ := sy_ok (A := q.A) (B := q.B) (K := q.K) (X := q.X) (Z := q.Z) (b := b) a0 hK hZ eA eB eX 4
  have hp := (H (y0 := c 0) (y1 := mul (mul q.K q.Z) (add q.A q.K)) (r0 := 0) (r1 := 1) (by simp [PE.r])
    (by simp only [PE.r, eA]; ring)).2
  have hq := (H (y0 := c 1) (y1 := mul q.A (add (add (mul q.A q.Z) (mul (c (-1)) (mul (add q.A q.B) q.X))) (mul q.K q.Z)))
    (r0 := 1) (r1 := bt a b x0 0) (by simp [PE.r]) (by
      simp only [PE.r, eA, eB, eX, bt]; push_cast; field_simp; ring)).2
  have hn := nnP_spec ((lossE q κ4).ok 420 40 32) hl (by norm_num) hu hv le_rfl
  simp only [lossE, PE.r, hp, hq, eB, eX] at hn
  change 0 ≤ _ * (_ * (o' * qn a b x0 5)) + _ * (_ * (o' * pn a b x0 5)) at hn
  push_cast at hn
  have hr : 256 * (b * x0) * pn a b x0 5 ≤ 63 * κ4 * qn a b x0 5 := by
    have p : 0 < q.K.r u v * q.Z.r u v * o' := by positivity
    refine le_of_mul_le_mul_left ?_ p
    linarith only [hn]
  have lo := co_low ha hb x00 h1
  have D0 := dn_pos a0 hb x00 h1
  have I0 := betainc_pos a0 hb x00 h1.le
  have up : 63 * betainc a b x0 ≤ 64 * (dn a b x0 * (pn a b x0 5 / qn a b x0 5)) := by
    have := (abs_le.1 ac).2
    linarith only [this]
  have bx : 0 < b * x0 := by positivity
  have k : 256 * (pn a b x0 5 / qn a b x0 5) ≤ 63 * κ4 / (b * x0) := by
    rw [← mul_div_assoc, div_le_div_iff₀ q0 bx]; linarith only [hr]
  have k2 := mul_le_mul_of_nonneg_left k D0.le
  have k3 : dn a b x0 * (63 * κ4 / (b * x0)) = 63 * κ4 * (dn a b x0 / (b * x0)) := by ring
  have κ0 : (0 : ℝ) ≤ κ4 := by
    by_contra hh
    have t0 : 0 < dn a b x0 / (b * x0) := by positivity
    have := mul_neg_of_neg_of_pos (not_le.1 hh) t0
    linarith only [this, up, k2, k3, I0]
  have k4 := mul_le_mul_of_nonneg_left lo κ0
  have main : 4 * betainc a b x0 ≤ κ4 * (1 - betainc a b x0) := by linarith only [up, k2, k3, k4]
  have mo := inc_mono a0 hb h0 hx h1
  have := mul_le_mul_of_nonneg_left (by linarith only [mo] : 1 - betainc a b x0 ≤ 1 - betainc a b x) κ0
  linarith only [main, mo, this]
end

end Mathri.Special.BetaincReg
