/-
`|Ψ| ≤ 2^-34` at `η = 0` for every `I` of a row, from one check (`Base.ok`, `Base.psi0`).
-/
module

public import Mathri.Special.GammaIncInv.UBase
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb Mathri.Real Set

/-- `λ` and `λ'` at `η = 0`, where the piece begins: `V`, `D`; `S`: `1 + N·I`; `P`: `Π_{k<N} (1 + k·I)`;
`U ≈ c/(1 + N·I)^9`, which takes that factor out of the check. -/
structure Base where
  N : ℕ
  t : ℕ
  u : ℕ
  V : LogP
  D : LogP
  S : LogP
  P : LogP
  U : Row
  c : ℕ

def prodR (am ah q1 : ℕ) : ℕ → Row
  | 0 => [1]
  | N + 1 => rprod (prodR am ah q1 N) [q1 + N * am, N * ah]

/-- What the error of a logarithm comes to over `I`. -/
def LogP.over (L : LogP) (I : AI) : ℚ :=
  if I.am = 2 * I.ah then I.q1 / (I.ah * 2 ^ L.s) else (L.e + 4 / 2 ^ L.s) * I.q1 / (I.am - 2 * I.ah)

namespace Base

open Ex in
/-- `I·Ψ·(1 + N·I)^9` for the polynomials, times `2·q₁^10·2^t·den·166320`. -/
def num (un : Bool) (I : AI) (B : Base) (v : Row) (den : ℕ) : Ex :=
  let i := poly [[I.am, I.ah]]
  let s := poly [[I.q1 + B.N * I.am, B.N * I.ah]]
  let l := if un then mul (mul (poly [v]) (poly [v])) (mul (poly [v]) (poly [v])) else poly [v]
  let f := if un then 4 else 1
  let g := if un then 3 else 0
  let s2 := mul s s
  let s4 := mul s2 s2
  let i2 := mul i i
  let c := fun k => cst k
  let main := add (mul (c (2 * I.q1 * 2 ^ B.t)) (add (c den) (mul (c (-1)) l)))
    (mul (c den) (add (mul (add (c (2 * f * I.q1)) (mul (c (2 * (g - f))) i)) (poly [B.V.T])) (add (mul (mul (c 2) i) (add (poly [B.D.T]) (poly [B.P.T])))
      (add (mul (add (c (-(2 * I.q1))) (mul (c (-(2 * B.N - 1))) i)) (poly [B.S.T])) (mul (c (2 * B.N * 2 ^ B.t)) i)))))
  let st := mul i (add (mul (c (-13860)) (mul s4 s4)) (mul i2 (add (mul (c 462) (mul s4 s2)) (mul i2 (add (mul (c (-132)) s4)
    (mul i2 (add (mul (c 99) s2) (mul (c (-140)) i2))))))))
  add (mul (c 166320) (mul (mul s (mul s4 s4)) main)) (mul (mul (c (2 * 2 ^ B.t * den)) i) st)

/-- `(q₁ + N·(am + ah·w))^9`. -/
def s9 (I : AI) (N : ℕ) : Ex :=
  let s := Ex.poly [[I.q1 + N * I.am, N * I.ah]]
  let s2 := Ex.mul s s
  let s4 := Ex.mul s2 s2
  Ex.mul s (Ex.mul s4 s4)

def ok (un : Bool) (I : AI) (B : Base) (P : UP) : Bool :=
  let v := pat (-2) P.Q
  let d := rsc ((if un then 4 else 1) * P.q0) (pat (-2) (pmap rder P.Q))
  let den := if un then 2 ^ (4 * P.k) else 2 ^ P.k
  let n := Ex.mul (Ex.poly [B.U]) (num un I B v den)
  let Sc := B.c * (2 * I.q1 ^ 10 * 2 ^ B.t * den * 166320)
  decide (P.tm = 2 * P.th) && decide (0 < P.th) && decide (0 < P.q0) && decide (0 < I.q1) && decide (0 < I.ah) && decide (2 * I.ah ≤ I.am) &&
  decide (I.am + 2 * I.ah ≤ I.q1) && decide (8 * (I.am + 2 * I.ah) ≤ I.q1 + B.N * (I.am + 2 * I.ah)) &&
  (decide (0 < B.c) && decide ((B.c * I.q1 ^ 9 : Int) ≤ (Ex.mul (Ex.poly [B.U]) (s9 I B.N)).lo)) &&
  (decide (B.V.t = B.t) && decide (B.D.t = B.t) && decide (B.S.t = B.t) && decide (B.P.t = B.t)) &&
  (B.V.ok v (2 ^ P.k) && B.D.ok d (P.th * 2 ^ P.k) && B.S.ok [I.q1 + B.N * I.am, B.N * I.ah] I.q1 && B.P.ok (prodR I.am I.ah I.q1 B.N) (I.q1 ^ B.N)) &&
  decide (4 * B.V.over I + (B.D.e + 4 / 2 ^ B.D.s) + (1 + B.N) * B.S.over I + (B.P.e + 4 / 2 ^ B.P.s) + 13 / 10 ^ 12 + 1 / 2 ^ B.u ≤ 1 / 2 ^ 34) &&
  bif decide (I.am = 2 * I.ah) then decide (B.V.w0 = -2 ∧ B.V.e = 0 ∧ B.S.w0 = -2 ∧ B.S.e = 0) && decide (n.at' (-2) 0 = 0) &&
    decide (2 ^ B.u * n.dz.hi * I.q1 ≤ I.ah * Sc)
  else decide (2 ^ B.u * n.hi * I.q1 ≤ (I.am - 2 * I.ah) * Sc)

theorem rv_prodR (am ah q1 : ℕ) (hq : 0 < q1) (w : ℝ) : ∀ N, rv (prodR am ah q1 N) w = q1 ^ N * prodI ((am + ah * w) / q1) N
  | 0 => by simp [prodR, prodI, rv]
  | N + 1 => by
    have hq' : (q1 : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [prodR, rv_rprod, rv_prodR am ah q1 hq w N, prodI]; simp only [rv]; push_cast; field_simp; ring

theorem over_le {L : LogP} {I : AI} (hq : 0 < I.q1) (ha : 0 < I.ah) (h2 : 2 * I.ah ≤ I.am) (hc : I.am = 2 * I.ah → L.w0 = -2 ∧ L.e = 0) (he : 0 ≤ L.e)
    (h0 : |(L.w0 : ℝ)| ≤ 2) {w x : ℝ} (hw : |w| ≤ 2) (h : |x| ≤ L.e + 1 / 2 ^ L.s * |w - L.w0|) : |x| ≤ L.over I * ((I.am + I.ah * w) / I.q1) := by
  have q0 : (0 : ℝ) < I.q1 := by exact_mod_cast hq
  have a0 : (0 : ℝ) < I.ah := by exact_mod_cast ha
  have h2' : (2 * I.ah : ℝ) ≤ I.am := by exact_mod_cast h2
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  refine h.trans ?_
  unfold LogP.over
  split_ifs with c
  · obtain ⟨e1, e2⟩ := hc c
    rw [e1, e2, c]; push_cast
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith only [w1])]
    refine le_of_eq ?_
    field_simp; ring
  · have c' : (0 : ℝ) < I.am - 2 * I.ah := by
      have : 2 * I.ah < I.am := lt_of_le_of_ne h2 (fun h => c h.symm)
      have : (2 * I.ah : ℝ) < I.am := by exact_mod_cast this
      linarith only [this]
    push_cast
    have he' : (0 : ℝ) ≤ L.e := by exact_mod_cast he
    have k1 : |w - L.w0| ≤ 4 := (abs_sub _ _).trans (by linarith only [hw, h0])
    have k2 : (L.e : ℝ) + 1 / 2 ^ L.s * |w - L.w0| ≤ L.e + 4 / 2 ^ L.s := by
      have := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ L.s)
      rw [show (4 : ℝ) / 2 ^ L.s = 1 / 2 ^ L.s * 4 by ring]
      exact add_le_add le_rfl this
    refine k2.trans ?_
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos c' q0)]
    have k3 : (I.am - 2 * I.ah : ℝ) ≤ I.am + I.ah * w := by have := mul_le_mul_of_nonneg_left w1 a0.le; linarith only [this]
    have k4 := mul_le_mul_of_nonneg_left k3 (by positivity : (0 : ℝ) ≤ (L.e + 4 / 2 ^ L.s) * I.q1)
    linarith only [k4]

theorem LogP_e {L : LogP} {A : Row} {D : ℕ} (h : L.ok A D = true) : 0 ≤ L.e ∧ |(L.w0 : ℝ)| ≤ 2 := by
  have a := (LogP.near h (w := 0) (by norm_num))
  simp only [LogP.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, by exact_mod_cast h.1.1.2⟩
  rcases h.2 with h | h
  · exact h.2.2.ge
  · have := (abs_nonneg _).trans (numLog_ok h); exact_mod_cast this

/-- The polynomial in `num`. -/
theorem ev_num (un : Bool) {I : AI} (B : Base) (r : Row) {den : ℕ} (hq : 0 < I.q1) (hd : 0 < den) (w : ℝ) (hs : (I.q1 + B.N * (I.am + I.ah * w) : ℝ) ≠ 0) :
    (num un I B r den).ev 0 w =
    (-((if un then rv r w ^ 4 else rv r w) / den - 1) + ((if un then 4 else 1) * (1 - (I.am + I.ah * w) / I.q1) + (if un then 3 else 0) * ((I.am + I.ah * w) / I.q1)) *
        (rv B.V.T w / 2 ^ B.t) + (I.am + I.ah * w) / I.q1 * (rv B.D.T w / 2 ^ B.t + rv B.P.T w / 2 ^ B.t) -
      (1 + (B.N - 1 / 2) * ((I.am + I.ah * w) / I.q1)) * (rv B.S.T w / 2 ^ B.t) + B.N * ((I.am + I.ah * w) / I.q1) +
      (I.am + I.ah * w) / I.q1 * pv stL ((I.am + I.ah * w) / I.q1 / (1 + B.N * ((I.am + I.ah * w) / I.q1)))) *
    (1 + B.N * ((I.am + I.ah * w) / I.q1)) ^ 9 * (2 * I.q1 ^ 10 * 2 ^ B.t * den * 166320) := by
  have q0 : (I.q1 : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have d0 : (den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have t0 : (2 : ℝ) ^ B.t ≠ 0 := by positivity
  have e1 : (1 + B.N * ((I.am + I.ah * w) / I.q1) : ℝ) = (I.q1 + B.N * (I.am + I.ah * w)) / I.q1 := by field_simp
  rw [e1]
  have e2 : (I.am + I.ah * w) / I.q1 / ((I.q1 + B.N * (I.am + I.ah * w)) / I.q1) = (I.am + I.ah * w) / (I.q1 + B.N * (I.am + I.ah * w)) := by
    field_simp
  rw [e2]
  have e3 : (I.q1 + B.N * I.am + w * (B.N * I.ah) : ℝ) = I.q1 + B.N * (I.am + I.ah * w) := by ring
  simp only [stL, pv_cons, pv_nil]
  cases un
  · simp only [num, Ex.ev, ev, rv, mul_zero, add_zero, Bool.false_eq_true, ite_false]
    push_cast
    rw [e3, show (I.am + w * I.ah : ℝ) = I.am + I.ah * w by ring]
    generalize (I.q1 + B.N * (I.am + I.ah * w) : ℝ) = s at *
    generalize (I.am + I.ah * w : ℝ) = i at *
    generalize rv r w = x1
    generalize rv B.V.T w = x2
    generalize rv B.D.T w = x3
    generalize rv B.P.T w = x4
    generalize rv B.S.T w = x5
    generalize (2 : ℝ) ^ B.t = K at *
    field_simp; ring
  · simp only [num, Ex.ev, ev, rv, mul_zero, add_zero, ite_true]
    push_cast
    rw [e3, show (I.am + w * I.ah : ℝ) = I.am + I.ah * w by ring]
    generalize (I.q1 + B.N * (I.am + I.ah * w) : ℝ) = s at *
    generalize (I.am + I.ah * w : ℝ) = i at *
    generalize rv r w = x1
    generalize rv B.V.T w = x2
    generalize rv B.D.T w = x3
    generalize rv B.P.T w = x4
    generalize rv B.S.T w = x5
    generalize (2 : ℝ) ^ B.t = K at *
    field_simp; ring

theorem c_le {I : AI} {N c : ℕ} {U : Row} (hq : 0 < I.q1) (h : (c * I.q1 ^ 9 : Int) ≤ (Ex.mul (Ex.poly [U]) (s9 I N)).lo) {w : ℝ} (hw : |w| ≤ 2) :
    (c : ℝ) ≤ rv U w * (1 + N * ((I.am + I.ah * w) / I.q1)) ^ 9 := by
  have q0 : (0 : ℝ) < I.q1 := by exact_mod_cast hq
  have k := Ex.lo_le (w := 0) (by norm_num) hw (Ex.mul (Ex.poly [U]) (s9 I N))
  have h' : (c * I.q1 ^ 9 : ℝ) ≤ (Ex.mul (Ex.poly [U]) (s9 I N)).lo := by exact_mod_cast h
  have e : (Ex.mul (Ex.poly [U]) (s9 I N)).ev 0 w = rv U w * (1 + N * ((I.am + I.ah * w) / I.q1)) ^ 9 * I.q1 ^ 9 := by
    simp only [s9, Ex.ev, ev, rv, mul_zero, add_zero]; push_cast; field_simp; ring
  rw [e] at k
  exact le_of_mul_le_mul_right (h'.trans k) (by positivity)

/-- The bound of the polynomial part. -/
theorem num_le {n : Ex} {I : AI} {u : ℕ} {Sc : ℕ} (hq : 0 < I.q1) (ha : 0 < I.ah) (hS : 0 < Sc)
    (h : (bif decide (I.am = 2 * I.ah) then decide (n.at' (-2) 0 = 0) && decide (2 ^ u * n.dz.hi * I.q1 ≤ I.ah * Sc)
      else decide (2 ^ u * n.hi * I.q1 ≤ (I.am - 2 * I.ah) * Sc)) = true) (h2 : 2 * I.ah ≤ I.am) {w : ℝ} (hw : |w| ≤ 2) :
    |n.ev 0 w| ≤ 1 / 2 ^ u * ((I.am + I.ah * w) / I.q1) * Sc := by
  have q0 : (0 : ℝ) < I.q1 := by exact_mod_cast hq
  have a0 : (0 : ℝ) < I.ah := by exact_mod_cast ha
  have S0 : (0 : ℝ) < Sc := by exact_mod_cast hS
  have u0 : (0 : ℝ) < 2 ^ u := by positivity
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have fin : ∀ M : ℝ, 2 ^ u * M * I.q1 ≤ (I.am + I.ah * w) * Sc → M ≤ 1 / 2 ^ u * ((I.am + I.ah * w) / I.q1) * Sc := fun M h => by
    rw [show 1 / 2 ^ u * ((I.am + I.ah * w) / I.q1) * Sc = (I.am + I.ah * w) * Sc / (2 ^ u * I.q1) by field_simp, le_div_iff₀ (by positivity)]
    linarith only [h]
  apply fin
  cases c : decide (I.am = 2 * I.ah) with
  | true =>
    rw [c, Bool.cond_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c h
    obtain ⟨n0, n1⟩ := h
    have n1' : (2 ^ u * n.dz.hi * I.q1 : ℝ) ≤ I.ah * Sc := by exact_mod_cast n1
    have g := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le (f := n.ev 0) (f' := n.dz.ev 0) (C := n.dz.hi)
      (fun y _ => (n.hasDerivAt_z 0 y).hasDerivWithinAt) (fun y hy => Ex.abs_le (by norm_num) (abs_le.2 hy) _)
      (show (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 by constructor <;> norm_num) (abs_le.1 hw)
    have e0 : n.ev 0 (-2) = 0 := by have := Ex.at'_cast (-2) 0 n; rw [n0] at this; push_cast at this; exact this.symm
    have p : 0 ≤ w + 2 := by linarith only [w1]
    rw [e0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg p] at g
    have k1 := mul_le_mul_of_nonneg_right n1' p
    have k2 := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 2 ^ u * I.q1)
    rw [show (I.am : ℝ) = 2 * I.ah by exact_mod_cast c]
    linarith only [k1, k2]
  | false =>
    rw [c, Bool.cond_false, decide_eq_true_eq] at h
    have h' : (2 ^ u * n.hi * I.q1 : ℝ) ≤ (I.am - 2 * I.ah) * Sc := by
      have : ((2 ^ u * n.hi * I.q1 : ℕ) : ℝ) ≤ (((I.am - 2 * I.ah) * Sc : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul (I.am - 2 * I.ah), Nat.cast_sub h2] at this
      push_cast at this; exact this
    have g := Ex.abs_le (w := 0) (by norm_num) hw n
    have k1 : (I.am - 2 * I.ah : ℝ) ≤ I.am + I.ah * w := by have := mul_le_mul_of_nonneg_left w1 a0.le; linarith only [this]
    have k2 := mul_le_mul_of_nonneg_right k1 S0.le
    have k3 := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 2 ^ u * I.q1)
    linarith only [h', k2, k3]

/-- The sum of the errors. -/
theorem sum_err {i Hp xv xd xs xp xr f g N a b c e r u T : ℝ} (hi : 0 < i) (i1 : i ≤ 1) (hf : |f * (1 - i) + g * i| ≤ 4) (N0 : 0 ≤ N) (hv : |xv| ≤ a * i)
    (hd : |xd| ≤ b) (hs : |xs| ≤ c * i) (hp : |xp| ≤ e) (hr : |xr| ≤ r) (hu : |Hp| ≤ u * i) (hT : 4 * a + b + (1 + N) * c + e + r + u ≤ T) :
    |(Hp + (f * (1 - i) + g * i) * xv + i * (xd + xp) - (1 + (N - 1 / 2) * i) * xs - i * xr) / i| ≤ T := by
  have k1 : |(f * (1 - i) + g * i) * xv| ≤ 4 * (a * i) := by rw [abs_mul]; exact mul_le_mul hf hv (abs_nonneg _) (by norm_num)
  have k2 : |i * xd| ≤ i * b := by rw [abs_mul, abs_of_pos hi]; exact mul_le_mul_of_nonneg_left hd hi.le
  have k3 : |i * xp| ≤ i * e := by rw [abs_mul, abs_of_pos hi]; exact mul_le_mul_of_nonneg_left hp hi.le
  have k4 : |i * xr| ≤ i * r := by rw [abs_mul, abs_of_pos hi]; exact mul_le_mul_of_nonneg_left hr hi.le
  have k5 : |(1 + (N - 1 / 2) * i) * xs| ≤ (1 + N) * (c * i) := by
    rw [abs_mul]
    refine mul_le_mul ?_ hs (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left i1 N0
    have := mul_nonneg N0 hi.le
    rw [abs_le]; constructor <;> linarith only [this, i1, hi, ‹N * i ≤ N * 1›, N0]
  rw [abs_div, abs_of_pos hi, div_le_iff₀ hi]
  have k6 := mul_le_mul_of_nonneg_right hT hi.le
  obtain ⟨a1, a2⟩ := abs_le.1 k1
  obtain ⟨b1, b2⟩ := abs_le.1 k2
  obtain ⟨c1, c2⟩ := abs_le.1 k3
  obtain ⟨d1, d2⟩ := abs_le.1 k4
  obtain ⟨e1, e2⟩ := abs_le.1 k5
  obtain ⟨f1, f2⟩ := abs_le.1 hu
  rw [abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, f1, f2, k6]

end Base

end Mathri.Special.GammaIncInv
