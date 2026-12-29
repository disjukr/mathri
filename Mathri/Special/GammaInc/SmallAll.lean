/-
`P` and `Q` for `a ≤ 1` from the arguments, within 8 ulp, for any range of `a` and `x` with its certificate: `hP`, `hQ` for `x ≤ 1`
(`h_near`), `kQ` for `x ≥ 1` (`k_near`).
-/
module

public import Mathri.Special.GammaInc.SmallQ
public import Mathri.Special.GammaInc.SmallK
public import Mathri.Special.GammaInc.SFC
public import Mathri.Special.GammaInc.SmallPQ
public import Mathri.Special.GammaInc.FCAll
import Mathri.Special.GammaInc.SmallB
import Mathri.Special.GammaInc.SmallArg
import Mathri.Special.GammaInc.Low
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Cheb

set_option exponentiation.threshold 2000

/-- `H` as one polynomial. -/
def hpoly (D : SC) : Poly := padd (pz 2 1 D.g) (D.h.map fun c => [c])

theorem ev_col (t z : ℝ) : ∀ h : Row, ev (h.map fun c => [c]) t z = rv h t
  | [] => rfl
  | c :: h => by
    have := ev_col t z h
    simp only [List.map_cons, ev, rv, this]; ring

theorem hpoly_ev (D : SC) (t x : ℝ) : ev (hpoly D) t (4 * x - 2) / 2 ^ 86 = D.H t x := by
  unfold hpoly SC.H
  rw [ev_padd, ev_pz, ev_col]; push_cast; ring

/-- More of the certificate: `H(a, 0) ≤ 0.6`, `a·H(a, 0) ≤ 0.14`, `C ≥ 0.59 + 0.4·a` at `x = 1`, and `|H| ≤ 0.98`. -/
def SC.ok3 (D : SC) : Bool := decide (0 ≤ rlow (rE (radd [6 * 2 ^ 86] (rsc (-10) D.h))) ∧
  0 ≤ rlow (rE (radd [56 * 2 ^ 86] (rsc (-100) (radd (rsc 2 D.h) (0 :: D.h))))) ∧ 0 ≤ rlow (rE (radd (rsc 100 (pat 2 D.c4)) [-(79 * 2 ^ 86), -(10 * 2 ^ 86)])) ∧
  pmag (pE (hpoly D)) * 100 ≤ 98 * 2 ^ 86)

theorem SC.ok3_spec {D : SC} (K : D.ok3 = true) {t : ℝ} (ht : |t| ≤ 2) : D.H t 0 ≤ 6 / 10 ∧ (2 + t) / 4 * D.H t 0 ≤ 14 / 100 ∧ 59 / 100 + 4 / 10 * ((2 + t) / 4) ≤ D.C4 t 1 := by
  obtain ⟨h1, h2, h3, -⟩ := of_decide_eq_true K
  have P : (0 : ℝ) < 2 ^ 86 := by positivity
  have r1 := le_trans (by exact_mod_cast h1 : (0 : ℝ) ≤ _) (rlow_le ht _)
  have r2 := le_trans (by exact_mod_cast h2 : (0 : ℝ) ≤ _) (rlow_le ht _)
  have r3 := le_trans (by exact_mod_cast h3 : (0 : ℝ) ≤ _) (rlow_le ht _)
  rw [rv_radd, rv_rsc] at r1 r3
  rw [rv_radd, rv_rsc, rv_radd, rv_rsc] at r2
  simp only [rv] at r1 r2 r3
  push_cast at r1 r2 r3
  have e4 : D.C4 t 1 = rv (pat 2 D.c4) t / 2 ^ 86 := by
    unfold SC.C4; rw [rv_pat]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [SC.H0, div_le_iff₀ P]; linarith only [r1]
  · rw [SC.H0, ← mul_div_assoc, div_le_iff₀ P]; linarith only [r2]
  · rw [e4, le_div_iff₀ P]; linarith only [r3]

theorem SC.H_abs {D : SC} (K : D.ok3 = true) {t x : ℝ} (ht : |t| ≤ 2) (hx : |4 * x - 2| ≤ 2) : |D.H t x| ≤ 98 / 100 := by
  obtain ⟨-, -, -, h⟩ := of_decide_eq_true K
  have h' : (pmag (pE (hpoly D)) : ℝ) * 100 ≤ 98 * 2 ^ 86 := by exact_mod_cast h
  have P : (0 : ℝ) < 2 ^ 86 := by positivity
  rw [← hpoly_ev, abs_div, abs_of_pos P, div_le_div_iff₀ P (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (abs_ev_le ht hx _) (by norm_num)).trans h'

/-- What `x ≤ 1` needs of `H`. -/
theorem SC.H_facts {D : SC} (K : D.Ok) (K3 : D.ok3 = true) {a t x : ℝ} (ht : a = (2 + t) / 4) (a0 : 0 < a) (a1 : a ≤ 1) (x0 : 0 < x) (x1 : x ≤ 1) :
    |x ^ a * (1 + a * D.H t x) - igamma a x| ≤ 1 / 2 ^ 57 * (a * x ^ a) ∧ 1 - x * (a / (a + 1)) - 1 / 2 ^ 57 * a ≤ 1 + a * D.H t x ∧ -(2 / 5) ≤ a * D.H t x ∧
      a * D.H t x ≤ 601 / 1000 * a ∧ a * D.H t x ≤ 1401 / 10000 ∧ (a * D.H t x ≤ 0 → x ^ a * |a * D.H t x| ≤ igammac a x + 1 / 2 ^ 57 * a) := by
  have t0 : -2 < t := by linarith only [ht, a0]
  have t2 : t ≤ 2 := by linarith only [ht, a1]
  have hP := SC.P K t0 t2 x0 x1
  have hN := SC.norm K t0 t2
  obtain ⟨h6, h14, -⟩ := SC.ok3_spec K3 (abs_le.2 ⟨t0.le, t2⟩)
  unfold SC.c at hN
  rw [← ht] at hP hN h14
  have X0 : 0 < x ^ a := Real.rpow_pos_of_pos x0 _
  have X1 : x ^ a ≤ 1 := Real.rpow_le_one x0.le x1 a0.le
  have h := abs_le.1 hP
  have n57 : (1 : ℝ) / 2 ^ 57 ≤ 1 / 100000 := by norm_num
  have na := mul_le_mul_of_nonneg_right n57 a0.le
  have l1 := igamma_low a0 a1 x0
  have l2 := igamma_low1 a0 a1 x0 x1
  have G0 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith only [a0])
  have G1 := Gamma_le_one' a0.le a1
  have u1 := P_le_pow a0 x0
  generalize D.H t x = H at *
  generalize D.H t 0 = H0 at *
  generalize Real.Gamma (a + 1) = g at *
  -- `1/Γ(a + 1) ≤ 1 + a·H₀`
  have ig : 1 / g ≤ 1 + a * H0 + 1 / 2 ^ 57 * a := by
    have k := (abs_le.1 hN).1
    have c0 : 1 ≤ (1 + a * H0) + 4 / 3 * (1 / 2 ^ 60) * a / g := by
      by_contra hc
      rw [not_le] at hc
      have m := mul_lt_mul_of_pos_right hc G0
      rw [add_mul, div_mul_cancel₀ _ G0.ne'] at m
      linarith only [m, k, G1]
    have g2 : 7 / 10 ≤ g := by
      by_contra hc
      rw [not_le] at hc
      have m := mul_le_mul_of_nonneg_right (show 1 + a * H0 ≤ 114 / 100 by linarith only [h14]) G0.le
      have n : 4 / 3 * (1 / 2 ^ 60) * a ≤ 1 / 100 := by have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 4 / 3 * (1 / 2 ^ 60)); exact this.trans (by norm_num)
      linarith only [m, k, n, hc]
    have m := mul_le_mul_of_nonneg_right (show 1 + a * H0 ≤ 114 / 100 by linarith only [h14]) G0.le
    rw [div_le_iff₀ G0]
    have p := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ 1 / 2 ^ 57 * a)
    linarith only [k, p, a0]
  have up : 1 + a * H ≤ 1 + a * H0 + 1 / 2 ^ 56 * a := by
    refine le_of_mul_le_mul_left ?_ X0
    have := mul_le_mul_of_nonneg_left ig X0.le
    rw [mul_one_div] at this
    linarith only [h.2, u1, this]
  have n56 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 56 ≤ 1 / 100000) a0.le
  refine ⟨hP, ?_, ?_, ?_, ?_, fun hH => ?_⟩
  · refine le_of_mul_le_mul_left ?_ X0; linarith only [h.1, l1]
  · refine le_of_mul_le_mul_left ?_ X0
    have := mul_le_mul_of_nonneg_left (show 1 / 100000 * a ≤ 1 / 100000 by linarith only [a1]) X0.le
    have nX := mul_le_mul_of_nonneg_right na X0.le
    linarith only [h.1, l2, this, nX, X0]
  · have := mul_le_mul_of_nonneg_left h6 a0.le; linarith only [this, up, n56]
  · linarith only [up, h14, n56, a1]
  · rw [abs_of_nonpos hH]
    have := mul_le_mul_of_nonneg_left X1 (by positivity : 0 ≤ 1 / 2 ^ 57 * a)
    unfold igammac; linarith only [h.1, X1, this]

/-- The two conditions of `qH_near`. `v` bounds `e^(-W)`, `w·a ≤ W`, `Q ≥ q·a + e^(-1)·(1 - e^(-W))`, and `M` is `a·H`. -/
theorem q_budget {a V W Q M η v w k q : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (W0 : 0 ≤ W) (W1 : W ≤ 102 / 100) (hV : V = Real.exp (-W)) (Vv : V ≤ v) (hw : w * a ≤ W) (q0 : 0 ≤ q)
    (hQ : q * a + 3678 / 10000 * (1 - V) ≤ Q) (η0 : 0 ≤ η) (c1 : η * v + 1 / 4 + 101 / 100 * (v * k) ≤ 699 / 100 * q + 12 / 10 * w)
    (c2 : η * v + 1 / 4 ≤ 597 / 100 * q + w) (hM : (0 ≤ M ∧ M ≤ k * a) ∨ V * |M| ≤ Q + 1 / 2 ^ 57 * a) :
    (W ≤ 1 / 200 → (η * V + 23 / 100) * a + 71 / 1000 * W ≤ 699 / 100 * Q) ∧
      (1 / 260 ≤ W → (η * V + 23 / 100) * a + 101 / 100 * (V * |M|) + (19 / 10 + 22 / 10 * W) / 1024 * (1 + a) ≤ 699 / 100 * Q) := by
  obtain ⟨e1, e2⟩ := one_sub_exp_ge W0 (W1.trans (by norm_num))
  rw [← hV] at e1 e2
  have V0 : 0 < V := by rw [hV]; exact Real.exp_pos _
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Vv η0) a0.le
  have c1' := mul_le_mul_of_nonneg_right c1 a0.le
  have c2' := mul_le_mul_of_nonneg_right c2 a0.le
  have qa := mul_nonneg q0 a0.le
  have V1 : 0 ≤ 1 - V := le_trans (by positivity) e1
  have n57 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 57 ≤ 1 / 1000) a0.le
  have Wa := mul_le_mul_of_nonneg_left a1 W0
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := e2 (h.trans (by norm_num)); linarith only [this, hv, c2', hQ, hw, a0, W0, qa]
  · have E : 12 / 10 * W + (19 / 10 + 22 / 10 * W) / 1024 * (1 + a) ≤ 699 / 100 * (3678 / 10000 * (1 - V)) ∧
        W + (19 / 10 + 22 / 10 * W) / 1024 * (1 + a) ≤ 598 / 100 * (3678 / 10000 * (1 - V)) := by
      rcases le_or_gt W (1 / 8) with h8 | h8
      · have := e2 h8; constructor <;> linarith only [this, h, Wa, a1]
      · constructor <;> linarith only [e1, h8, Wa, a1]
    rcases hM with ⟨M0, M1⟩ | hM
    · rw [abs_of_nonneg M0]
      have m1 := mul_le_mul_of_nonneg_left M1 V0.le
      have m2 := mul_le_mul_of_nonneg_right Vv (M0.trans M1)
      linarith only [E.1, m1, m2, hv, c1', hQ, hw, a0, qa]
    · linarith only [E.2, hM, hv, c2', hQ, hw, a0, n57, qa]

/-- The two words of the polynomial for `a ≤ 1`; `one` is the double 1. -/
def smS (T : FProg) (b : Bool) (one a x : Binary64) : Binary64 × Binary64 := T.S b one a x

/-- `m = a·H` as a pair. -/
def hM (b : Bool) (T : FProg) (one z a x : Binary64) : Binary64 × Binary64 :=
  let S := smS T b one a x
  pMul b S.1 S.2 a z

def hP (b : Bool) (K : Ker64) (T : FProg) (one z a x E El : Binary64) : Binary64 :=
  let m := hM b T one z a x
  pH b K E El m.1 m.2

def hQ (b : Bool) (K : Ker64) (T : FProg) (one z a x E El : Binary64) : Binary64 :=
  let m := hM b T one z a x
  if E < d64 4607182418800017408 then qH b K E El m.1 m.2 else comp (pH b K E El m.1 m.2)

/-- `s` and `y` on the range of a certificate. -/
structure SArg (B : Sb) (M f Y e g : ℕ) (s y : Binary64) (t z : ℝ) : Prop where
  ht : |t| ≤ 2
  hz : |z| ≤ 2
  fs : Fin64 s
  fy : Fin64 y
  s1 : |(B.A + B.B * t) / B.E| * 2 ^ 256 ≤ M
  es : |val s - (B.A + B.B * t) / B.E| ≤ (f : ℝ) / 8 / 2 ^ 53
  gs : ∃ k : ℤ, val s * 2 ^ 200 = k
  y1 : |(B.a + B.b * z) / B.D| * 2 ^ 256 ≤ Y
  ey : |val y - (B.a + B.b * z) / B.D| ≤ (e : ℝ) / 2 ^ 256
  gy : ∃ k : ℤ, val y * 2 ^ g = k

/-- **`P` and `Q` for `x ≤ 1`.** `W ≤ w'` is used for `P` only; `v`, `w`, `k`, `q` as in `q_budget`. -/
theorem h_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {D : SC} (KD : D.Ok) (K3 : D.ok3 = true) {T : FProg} {B : Sb} {M f Y e g h l u v2 : ℕ} {one z a x E El : Binary64} {W : ℝ}
    (HC : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) B M f Y e g h l u v2)
    (HA : SArg B M f Y e g (sArg b T.σ T.τ a) (T.y b one x) (4 * val a - 2) (4 * val x - 2)) (fa : Fin64 a) (fz : Fin64 z) (vz : val z = 0) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1)
    (x0 : 0 < val x) (x1 : val x ≤ 1) (HE : ENear E El W) (hW : W = -(val a * Real.log (val x))) (E7 : val E ≤ 745) (v1 : v2 ≤ 9900) (h1 : h ≤ 70000) {G ρ v w k q : ℝ}
    (hG : G ≤ 1 - val x * (val a / (val a + 1)) - 1 / 2 ^ 57 * val a) (hρ : (h : ℝ) / 10000 * val a + 1 / 500 ≤ ρ * G) (ρ0 : 0 ≤ ρ) (ρ7 : ρ + W * (33 / 16384) + 63 / 100 ≤ 6999 / 1000)
    (hQ1 : val E ≤ 1 → val x ^ val a ≤ v ∧ w * val a ≤ W ∧ (601 / 1000 ≤ k ∨ 1401 / 10000 ≤ k * val a) ∧ 0 ≤ q ∧ q ≤ 36787 / 100000 * (59 / 100 + 4 / 10 * val a) ∧
      (h : ℝ) / 10000 * v + 1 / 4 + 101 / 100 * (v * k) ≤ 699 / 100 * q + 12 / 10 * w ∧ (h : ℝ) / 10000 * v + 1 / 4 ≤ 597 / 100 * q + w) :
    Close64 (hP b K T one z a x E El) (igamma (val a) (val x)) 3 ∧ Close64 (hQ b K T one z a x E El) (igammac (val a) (val x)) 3  ∧
      ∀ V, 0 < V → V ≤ 1 → |V - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * val a → val E < 1 → Close64 (hQ b K T one z a x E El) V 3 ∧ |val (hQ b K T one z a x E El) - V| ≤ 8 / 2 ^ 53 * V := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have hc := HC.near HA.ht HA.hz HA.fs HA.fy HA.s1 HA.es HA.gs HA.y1 HA.ey HA.gy
  rw [hpoly_ev] at hc
  simp only at hc
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := SC.H_facts KD K3 (t := 4 * val a - 2) (by ring) ap a1 x0 x1
  have q1 := SC.Q1_ge KD (t := 4 * val a - 2) (by linarith only [ap]) (by linarith only [a1]) (by linarith only [ap] : 0 ≤ 59 / 100 + 4 / 10 * val a)
    (by have := (SC.ok3_spec K3 HA.ht).2.2; rwa [show (2 + (4 * val a - 2)) / 4 = val a by ring] at this)
  rw [show (2 + (4 * val a - 2)) / 4 = val a by ring] at q1
  have H1 := SC.H_abs K3 HA.ht HA.hz
  have q2 := igammac_step ap a1 x0 x1
  have Q0 := igammac_pos ap x0.le
  have Q1 : igammac (val a) (val x) ≤ 1 := by have := igamma_nonneg ap x0.le; unfold igammac; linarith only [this]
  clear HC HA KD K3
  unfold hP hQ hM smS FProg.S
  simp only
  generalize (SL.run (SL.flat (T.os b)) ([sArg b T.σ T.τ a, T.y b one x] ++ T.co.map SL.word)).getD (T.i b) (SL.word 0) = Sh at *
  generalize (SL.run (SL.flat (T.os b)) ([sArg b T.σ T.τ a, T.y b one x] ++ T.co.map SL.word)).getD (T.j b) (SL.word 0) = Sl at *
  generalize D.H (4 * val a - 2) (val x) = H at *
  obtain ⟨f1, f2, -, -, s2, s3⟩ := hc
  have v1' : (v2 : ℝ) ≤ 9900 := by exact_mod_cast v1
  have h1' : (h : ℝ) ≤ 70000 := by exact_mod_cast h1
  have h0' : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have s2' : |val Sl| ≤ 1 / 2 ^ 49 := s2.trans (div_le_div_of_nonneg_right (show (v2 : ℝ) / 10000 ≤ 1 by linarith only [v1']) (by positivity))
  have sH : |val Sh| ≤ 1 := by
    have k := abs_add_le (val Sh + val Sl - H) (H - val Sl)
    have k2 := abs_sub H (val Sl)
    rw [show val Sh + val Sl - H + (H - val Sl) = val Sh by ring] at k
    have n1 : (h : ℝ) / 10000 / 2 ^ 53 ≤ 1 / 10000 := (div_le_div_of_nonneg_right (by linarith only [h1'] : (h : ℝ) / 10000 ≤ 7) (by positivity)).trans (by norm_num)
    have n2 : (1 : ℝ) / 2 ^ 49 ≤ 1 / 10000 := by norm_num
    linarith only [k, k2, s3, s2', H1, n1, n2]
  obtain ⟨m1, m2, m3, m4, m5⟩ := mPair_near b fa fz vz a0 a1 f1 f2 sH s2' s3
  generalize pMul b Sh Sl a z = m at *
  have PQ : 1 - igamma (val a) (val x) = igammac (val a) (val x) := rfl
  have nη : (h : ℝ) / 10000 + 1 / 1000 ≤ 8 := by linarith only [h1']
  have pP := pH_near b hK HE E7 ap a1 x0 x1 hW m1 m2 m3 (m4.trans (mul_le_mul_of_nonneg_right (by norm_num) ap.le)) p3 (p5.trans (by norm_num))
    (by have := mul_le_mul_of_nonneg_left (hG.trans p2) ρ0; linarith only [hρ, this, a1]) ρ7 p1
  rw [PQ] at pP
  have W0 : 0 ≤ W := by
    rw [hW]; have := mul_nonneg ap.le (neg_nonneg.2 (Real.log_nonpos x0.le x1)); linarith only [this]
  obtain ⟨fo, vo⟩ : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
    have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); exact_mod_cast this
  have hi := abs_le.1 HE.hi
  have n53 := mul_le_mul_of_nonneg_right (by norm_num : 101 / 100 * (1 / 2 ^ 53) ≤ (1 : ℝ) / 1000) W0
  have main : ∀ V, 0 < V → V ≤ 1 → |V - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * val a → val E < 1 →
      Close64 (qH b K E El m.1 m.2) V 3 ∧ |val (qH b K E El m.1 m.2) - V| ≤ 8 / 2 ^ 53 * V := by
    intro V hV0 hV1 hV hE
    obtain ⟨c1, c2, c3, c0, c4, c5, c6⟩ := hQ1 hE.le
    have ex : val x ^ val a = Real.exp (-W) := by rw [hW, Real.rpow_def_of_pos x0]; ring_nf
    obtain ⟨b1, b2⟩ := q_budget (M := val a * H) (Q := igammac (val a) (val x)) (V := val x ^ val a) ap a1 W0 (by linarith only [hi.1, hE, n53]) ex c1 c2 c0
      (by have := mul_le_mul_of_nonneg_right c4 ap.le; linarith only [this, q1, q2]) (by positivity : 0 ≤ (h : ℝ) / 10000) c5 c6 (by
      rcases le_total 0 (val a * H) with s | s
      · refine .inl ⟨s, ?_⟩
        rcases c3 with c3 | c3
        · exact p4.trans (mul_le_mul_of_nonneg_right c3 ap.le)
        · exact p5.trans c3
      · exact .inr (p6 s))
    have m1' : |val m.1| ≤ 3 / 4 := by
      have k := abs_add_le (val m.1 + val m.2 - val a * H) (val a * H - val m.2)
      have k2 := abs_sub (val a * H) (val m.2)
      rw [show val m.1 + val m.2 - val a * H + (val a * H - val m.2) = val m.1 by ring] at k
      have aH : |val a * H| ≤ 2 / 5 := abs_le.2 ⟨p3, p5.trans (by norm_num)⟩
      have n1 : ((h : ℝ) / 10000 + 1 / 1000) / 2 ^ 53 * val a ≤ 1 / 100 := (mul_le_mul (div_le_div_of_nonneg_right nη (by positivity)) a1 ap.le (by positivity)).trans (by norm_num)
      have n2 : 9 / 8 / 2 ^ 49 * val a ≤ 1 / 100 := (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by norm_num)
      linarith only [k, k2, m3, m4, aH, n1, n2]
    obtain ⟨V', hV'⟩ : ∃ V', V' = 1 - V := ⟨_, rfl⟩
    obtain rfl : V = 1 - V' := by rw [hV']; ring
    have hv := abs_le.1 hV
    have n60 := mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) * (1 / 2 ^ 60) ≤ 1 / 1000) ap.le
    refine qH_near b hK HE hE.le a0 a1 x0 x1 hW m1 m2 m3 m4 m5 m1' ?_ hV0 hV1 (fun s => ?_) (fun s => ?_) (by linarith only [nη])
    · have k := abs_add_le (val x ^ val a * (1 + val a * H) - igamma (val a) (val x)) (1 - V' - igammac (val a) (val x))
      rw [← PQ, show val x ^ val a * (1 + val a * H) - igamma (val a) (val x) + (1 - V' - (1 - igamma (val a) (val x))) = val x ^ val a * (1 + val a * H) - V' by ring, PQ] at k
      linarith only [k, hV, p1]
    · have := b1 (by linarith only [hi.1, s, n53]); linarith only [this, hv.1, n60]
    · have := b2 (by linarith only [hi.2, s, n53, W0]); linarith only [this, hv.1, n60]
  refine ⟨pP.1, ?_, fun V h0 h1 h2 hE => ?_⟩
  · by_cases hE : E < d64 4607182418800017408
    · rw [ite_eq_left hE]
      rw [lt_iff HE.fE fo, vo] at hE
      exact (main _ Q0 Q1 (by rw [sub_self, abs_zero]; positivity) hE).1
    · rw [ite_eq_right hE]
      rw [lt_iff HE.fE fo, vo, not_lt] at hE
      exact pP.2 (by linarith only [hi.2, hE, n53, W0])
  · rw [ite_eq_left ((lt_iff HE.fE fo).2 (by rw [vo]; exact hE))]
    exact main V h0 h1 h2 hE

def kQ (b : Bool) (K : Ker64) (T : FProg) (one a x ix E El : Binary64) : Binary64 :=
  let S := smS T b one a x
  qK b K E El a x ix S.1 S.2

/-- **`P` and `Q` for `x ≥ 1`**, `p` one of the two polynomials of `C`. -/
theorem k_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {p : Poly} {T : FProg} {B : Sb} {M f Y e g h l u v2 : ℕ} {one a x ix E El : Binary64} {W z ρ : ℝ}
    (HC : SCert p (T.os b) T.co (T.i b) (T.j b) B M f Y e g h l u v2) (HA : SArg B M f Y e g (sArg b T.σ T.τ a) (T.y b one x) (4 * val a - 2) z)
    (fa : Fin64 a) (fx : Fin64 x) (fi : Fin64 ix) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1) (x1 : 1 ≤ val x) (hi : val ix = Model.roundAt fmt (1 / val x))
    (HE : ENear E El W) (hW : W = val x - val a * Real.log (val x)) (E7 : val E ≤ 745) {C0 : ℝ} (hC0 : C0 ≤ ev p (4 * val a - 2) z / 2 ^ 86) (c0 : 1 / 4 ≤ C0)
    (hC1 : ev p (4 * val a - 2) z / 2 ^ 86 ≤ 5 / 4) (v1 : (v2 : ℝ) / 10000 ≤ 5 / 4 * C0) (hρ : (h : ℝ) / 10000 ≤ ρ * C0) (ρ0 : 0 ≤ ρ) (ρ7 : ρ + W * (33 / 16384) + 575 / 1000 ≤ 6999 / 1000)
    (hQ : |val a * (val x ^ (val a - 1) * Real.exp (-val x) * (ev p (4 * val a - 2) z / 2 ^ 86)) - igammac (val a) (val x)| ≤ 1 / 2 ^ 58 * igammac (val a) (val x)) :
    Close64 (kQ b K T one a x ix E El) (igammac (val a) (val x)) 3 ∧ Close64 (comp (kQ b K T one a x ix E El)) (igamma (val a) (val x)) 3  ∧
      ∀ V, 0 < V → |V - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * V → Close64 (kQ b K T one a x ix E El) V 3 ∧ (1 / 2 ^ 900 ≤ V → |val (kQ b K T one a x ix E El) - V| ≤ 81 / 10 / 2 ^ 53 * V) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have hc := HC.near HA.ht HA.hz HA.fs HA.fy HA.s1 HA.es HA.gs HA.y1 HA.ey HA.gy
  simp only at hc
  clear HC HA
  unfold kQ smS FProg.S
  simp only
  generalize (SL.run (SL.flat (T.os b)) ([sArg b T.σ T.τ a, T.y b one x] ++ T.co.map SL.word)).getD (T.i b) (SL.word 0) = Sh at *
  generalize (SL.run (SL.flat (T.os b)) ([sArg b T.σ T.τ a, T.y b one x] ++ T.co.map SL.word)).getD (T.j b) (SL.word 0) = Sl at *
  generalize ev p (4 * val a - 2) z / 2 ^ 86 = C at *
  obtain ⟨f1, f2, -, -, s2, s3⟩ := hc
  have q0 := igammac_pos ap (show 0 ≤ val x by linarith only [x1])
  have q := fun Q (Q0 : 0 < Q) hQ => qK_near b hK HE E7 fa fx fi a0 a1 x1 hi hW f1 f2
    (s2.trans (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith only [v1, hC0]) (by positivity))) s3 (c0.trans hC0) hC1
    (hρ.trans (mul_le_mul_of_nonneg_left hC0 ρ0)) ρ7 (Q := Q) Q0 hQ
  refine ⟨?_, ?_, fun V V0 hV => ?_⟩
  · exact (q _ q0 (hQ.trans (mul_le_mul_of_nonneg_right (by norm_num) q0.le))).1
  · have := (q _ q0 (hQ.trans (mul_le_mul_of_nonneg_right (by norm_num) q0.le))).2.1
    rwa [show 1 - igammac (val a) (val x) = igamma (val a) (val x) by unfold igammac; ring] at this
  · have k := abs_sub_le (val a * (val x ^ (val a - 1) * Real.exp (-val x) * C)) (igammac (val a) (val x)) V
    rw [abs_sub_comm (igammac _ _)] at k
    have m := (abs_le.1 hV).1
    have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 58 * (1 + 1 / 2 ^ 60) + 1 / 2 ^ 60 ≤ 1 / 2 ^ 57) V0.le
    have r := q V V0 (by linarith only [k, hQ, hV, n, mul_le_mul_of_nonneg_left (show igammac (val a) (val x) ≤ (1 + 1 / 2 ^ 60) * V by linarith only [m]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 58)])
    exact ⟨r.1, r.2.2⟩

end Mathri.Special.GammaInc
