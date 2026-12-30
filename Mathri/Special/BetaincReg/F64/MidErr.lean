/-
The rounding errors of `mdF` (`Mathri.Special.BetaincReg.F64.MidFn`): `mdE`, computed by the kernel, bounds them (`mdF_err`).
-/
module

public import Mathri.Special.BetaincReg.F64.MidFn
import Mathri.IR.SL.Sound
import Mathri.F64.FastSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Tab.Mid FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The bounds of `s0`, within `2^-54`, and of `s1`, within `2^-49`. -/
abbrev s0A : SL.AV := avB (2 ^ 256) (2 ^ 202)
abbrev s1A : SL.AV := avB (2 ^ 256) (2 ^ 207)

/-- The conditions of `mdE`. -/
def mdE1 (S E : ℕ) (r : SL.AV × SL.AV × SL.AV) : Bool :=
  r.1.p == 0 && r.2.1.p == 0 && r.2.2.p == 0 && decide (r.1.m ≤ 2 ^ 255) && decide (r.2.1.m ≤ 2 ^ 255) && decide (r.2.2.m * 500 ≤ 2 ^ 256) &&
    decide (r.1.e ≤ 2 ^ 212) && decide (r.2.1.e ≤ 2 ^ 212) && decide (r.2.2.e ≤ 2 ^ 212) &&
      decide (r.1.e * S + (r.2.1.e + r.2.2.e) * 2 ^ 256 + r.2.1.m * 2 ^ 202 + r.2.2.m * 2 ^ 207 + 2 ^ 436 ≤ E * 2 ^ 256)

/-- For `|s2| ≤ S/2^256` the errors are at most `E/2^256`: `mdW` at an ideal of `s2` within `2^-51`, the rest at `s2` itself;
`|s1·mdW| ≤ 1/500`. -/
def mdE (b : Bool) (S E : ℕ) : Bool :=
  ((mdA b s0A (avB S 0)).bind fun r => (mdVA b s0A s1A (avB S (2 ^ 205))).bind fun v => some (r.1, r.2, v)).any (mdE1 S E)

private theorem mdE_some {b : Bool} {S E : ℕ} (h : mdE b S E = true) : ∃ c u v, mdA b s0A (avB S 0) = some (c, u) ∧
    mdVA b s0A s1A (avB S (2 ^ 205)) = some v ∧ mdE1 S E (c, u, v) = true := by
  obtain ⟨r, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨⟨c, u⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨v, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
  obtain rfl := Option.some.inj h6
  exact ⟨c, u, v, h3, h5, h2⟩

variable {b : Bool} {s0 s1 s2 : Binary64} {S0 S1 S2 : ℝ}

private theorem q_good {a q : SL.AV} (h : mdQA a = some q) (g : a.Good 1 s2 S2) : q.Good 1 (mdQ s2) (S2 ^ 4) := by
  obtain ⟨rs, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t, rfl⟩ : ∃ t, rs = q :: t := by
    cases rs with
    | nil => simp at h2
    | cons a t => exact ⟨t, by simp at h2; rw [h2]⟩
  have g : SL.Goods 1 [a] [s2] [S2] := ⟨g, trivial⟩
  have k := SL.absRun_last cfg_ok g h1
  simp only [SL.run, SL.irun, SL.Op.eval, SL.Op.ideal, SL.Arg.get, SL.Arg.ideal] at k
  have e : S2 * S2 * (S2 * S2) = S2 ^ 4 := by ring
  simpa [mdQ, e] using k

private theorem j_good {a0 a2 q : SL.AV} {x : Binary64} {X : ℝ} (g0 : a0.Good 1 s0 S0) (g2 : a2.Good 1 s2 S2) (gq : q.Good 1 x X)
    (l : List (List (List (BitVec 64)))) (v : SL.AV) (h : mdJA b a0 a2 q l = some v) :
    v.Good 1 (mdJF b s0 s2 x l) (hR X (hR S0 (hR S2 wR)) l) :=
  hA_good gq (fun r _ hr => hA0_good g0 (fun r _ hr => hA_good g2 (fun w _ hw => cA_good w _ hw) r hr) r hr) l h

theorem mdA_good {a0 a2 c u : SL.AV} (h : mdA b a0 a2 = some (c, u)) (g0 : a0.Good 1 s0 S0) (g2 : a2.Good 1 s2 S2) :
    c.Good 1 (mdC b s2) (hR S2 wR midC) ∧ u.Good 1 (mdU b s0 s2) (mdJ S0 S2 (mdT.headD [])) := by
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u', hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ : c' = c ∧ u' = u := by simpa using h
  exact ⟨hA_good g2 (fun w _ hw => cA_good w _ hw) midC hc, j_good g0 g2 (q_good hq g2) _ _ hu⟩

theorem mdVA_good {a0 a1 a2 v : SL.AV} (h : mdVA b a0 a1 a2 = some v) (g0 : a0.Good 1 s0 S0) (g1 : a1.Good 1 s1 S1) (g2 : a2.Good 1 s2 S2) :
    v.Good 1 (mdV b s0 s1 s2) (hR S1 (mdJ S0 S2) mdT.tail) := by
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
  exact hA_good g1 (fun l _ hl => j_good g0 g2 (q_good hq g2) l _ hl) _ h

private theorem z_ok : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := zero_good
  refine ⟨this.1, ?_⟩
  have e := this.2.e
  simp only [Nat.cast_zero, zero_mul, sub_zero] at e
  exact abs_nonpos_iff.1 (by nlinarith [SL.S_pos, abs_nonneg (val (d64 0))])

private theorem a_ok : Dw 0 (d64 (midA.getD 0 0).toNat, d64 (midA.getD 1 0).toNat) (wR (midA.getD 0 0) + wR (midA.getD 1 0)) ∧
    |wR (midA.getD 0 0) + wR (midA.getD 1 0)| ≤ 4 := by
  have h0 : ivOK (midA.getD 0 0) = true := by decide +kernel
  have h1 : ivOK (midA.getD 1 0) = true := by decide +kernel
  have b0 : 2 ^ 126 ≤ |iv (midA.getD 0 0)| ∧ |iv (midA.getD 0 0)| ≤ 2 ^ 131 := by decide +kernel
  have b1 : |iv (midA.getD 1 0)| ≤ 2 ^ 76 := by decide +kernel
  have e0 : ((iv (midA.getD 0 0) : ℤ) : ℝ) = 2 ^ 130 * wR (midA.getD 0 0) := ivOK_spec h0
  have e1 : ((iv (midA.getD 1 0) : ℤ) : ℝ) = 2 ^ 130 * wR (midA.getD 1 0) := ivOK_spec h1
  have c0 : (2 : ℝ) ^ 126 ≤ |((iv (midA.getD 0 0) : ℤ) : ℝ)| := by exact_mod_cast b0.1
  have c0' : |((iv (midA.getD 0 0) : ℤ) : ℝ)| ≤ 2 ^ 131 := by exact_mod_cast b0.2
  have c1 : |((iv (midA.getD 1 0) : ℤ) : ℝ)| ≤ 2 ^ 76 := by exact_mod_cast b1
  rw [e0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130)] at c0 c0'
  rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130)] at c1
  have f0 := (of_decodes h0).1
  have f1 := (of_decodes h1).1
  refine ⟨⟨f0, f1, ?_, ?_⟩, ?_⟩
  · change |wR _| ≤ |wR _| / _
    norm_num at c0 c1 ⊢; linarith only [c0, c1]
  · change |wR _ + wR _ - _| ≤ _
    rw [sub_self, abs_zero]; positivity
  · refine (abs_add_le _ _).trans ?_
    norm_num at c0' c1 ⊢; linarith only [c0', c1]

/-- A product of the last steps. -/
private theorem last {v s : Binary64} {V S ev es M : ℝ} (fv : Fin64 v) (fs : Fin64 s) (hv : |val v - V| ≤ ev) (hV : |V| ≤ M)
    (hs : |val s - S| ≤ es) (M1 : M ≤ 1 / 2) (e1 : ev ≤ 1 / 2 ^ 44) (e2 : es ≤ 1 / 2 ^ 44) {R : ℝ} (hS : |S| ≤ R) (hR : R ≤ 3 / 2) :
    Da (ev * R + M * es + 1 / 2 ^ 80) (pMulD b (v, d64 0) s) (S * V) ∧ |S * V| ≤ 1 := by
  obtain ⟨f0, v0⟩ := z_ok
  have es0 := (abs_nonneg _).trans hs
  have ev0 := (abs_nonneg _).trans hv
  have hv' : |val v| ≤ 1 := by
    have := abs_add_le (val v - V) V
    rw [sub_add_cancel] at this; linarith only [this, hv, hV, M1, e1, (by norm_num : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2)]
  have hs1 : |val s| ≤ R + es := by
    have := abs_add_le (val s - S) S
    rw [sub_add_cancel] at this; linarith only [this, hs, hS]
  have hs' : |val s| ≤ 2 := by linarith only [hs1, hR, e2, (by norm_num : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2)]
  have k := pMulD_any b (Dw.single fv f0 v0).1 fs (M := 2) (by norm_num) (by norm_num) (hv'.trans (by norm_num)) hs'
  have p : |val v * val s| ≤ 1 * 2 := by rw [abs_mul]; exact mul_le_mul hv' hs' (abs_nonneg _) (by norm_num)
  have a1 : |(val v - V) * val s| ≤ ev * (R + es) := by rw [abs_mul]; exact mul_le_mul hv hs1 (abs_nonneg _) ev0
  have a2 : |V * (val s - S)| ≤ M * es := by rw [abs_mul]; exact mul_le_mul hV hs (abs_nonneg _) ((abs_nonneg _).trans hV)
  have q : ev * es ≤ 1 / 2 ^ 44 * (1 / 2 ^ 44) := mul_le_mul e1 e2 es0 (by norm_num)
  refine ⟨(k.to (Y := S * V) (F := ev * (R + es) + M * es) ?_).mono ?_, ?_⟩
  · rw [show val v * val s - S * V = (val v - V) * val s + V * (val s - S) by ring]
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  · norm_num at p q ⊢; linarith only [p, q]
  · rw [abs_mul]; exact (mul_le_mul (hS.trans hR) (hV.trans M1) (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem out {a : SL.AV} {x : Binary64} {X : ℝ} (g : a.Good 1 x X) (p : a.p = 0) (m : a.m ≤ 2 ^ 255) (e : a.e ≤ 2 ^ 212) :
    |X| ≤ a.m / 2 ^ 256 ∧ (a.m / 2 ^ 256 : ℝ) ≤ 1 / 2 ∧ |val x - X| ≤ a.e / 2 ^ 256 ∧ (a.e / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 44 := by
  have g1 := g.2.m
  have g2 := g.2.e
  rw [p, pow_zero, mul_one, SL.S_eq] at g1 g2
  have m' : (a.m : ℝ) ≤ 2 ^ 255 := by exact_mod_cast m
  have e' : (a.e : ℝ) ≤ 2 ^ 212 := by exact_mod_cast e
  refine ⟨by rwa [le_div_iff₀ (by positivity)], ?_, by rwa [le_div_iff₀ (by positivity)], ?_⟩
  · rw [div_le_iff₀ (by positivity)]; exact m'.trans (by norm_num)
  · rw [div_le_iff₀ (by positivity)]; exact e'.trans (by norm_num)

private theorem sum8 {p q : Pair} {X Y E E' F M : ℝ} (hp : Da E p X) (hq : Da E' q Y) (h1 : E ≤ F) (h2 : E' ≤ 1 / 2 ^ 43) (hX : |X| ≤ M)
    (hY : |Y| ≤ 1) (hM : M ≤ 6) (hF : F ≤ 1 / 2 ^ 41 := by norm_num) : Da (E + E' + 1 / 2 ^ 97) (pAd2 p q) (X + Y) ∧ |X + Y| ≤ M + 1 := by
  have big : (16 : ℝ) ≤ 2 ^ 899 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 4 ≤ 899))
  have s1 : (1 : ℝ) / 2 ^ 41 ≤ 1 / 4 := by norm_num
  have s2 : (1 : ℝ) / 2 ^ 43 ≤ 1 / 4 := by norm_num
  refine ⟨((Da.add hp hq (by linarith only [h1, hX, hM, hF, s1, big]) (by linarith only [h2, hY, s2, big])).1).mono ?_,
    (abs_add_le _ _).trans (add_le_add hX hY)⟩
  have : 1 / 2 ^ 100 * (|X| + E + (|Y| + E')) ≤ 1 / 2 ^ 100 * 8 :=
    mul_le_mul_of_nonneg_left (by linarith only [h1, hX, hM, hF, s1, h2, hY, s2]) (by positivity)
  norm_num at this ⊢; linarith only [this]

/-- **The rounding errors of the program's polynomial.** -/
theorem mdF_err {S E : ℕ} (h : mdE b S E = true) (hS : (S : ℝ) / 2 ^ 256 ≤ 3 / 2) (g0 : s0A.Good 1 s0 S0) (g1 : s1A.Good 1 s1 S1) (f2 : Fin64 s2)
    (h2 : |val s2| ≤ S / 2 ^ 256) (h3 : |S2| ≤ S / 2 ^ 256) (h4 : |val s2 - S2| ≤ 1 / 2 ^ 51) :
    Da (E / 2 ^ 256) (mdF b s0 s1 s2) (mdM S0 (val s2) + S1 * mdW S0 S1 S2) ∧ |S1 * mdW S0 S1 S2| ≤ 1 / 500 ∧
      |mdM S0 (val s2) + S1 * mdW S0 S1 S2| ≤ 7 := by
  obtain ⟨c, u, v, hA, hA', h⟩ := mdE_some h
  simp only [mdE1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨cp, up⟩, vp⟩, cm⟩, um⟩, vm⟩, ce⟩, ue⟩, ve⟩, tot⟩ := h
  have g2 : (avB S 0).Good 1 s2 (val s2) := avB_good f2 h2 (by simp)
  have g2' : (avB S (2 ^ 205)).Good 1 s2 S2 := avB_good f2 h3 (h4.trans (by norm_num))
  obtain ⟨gc, gu⟩ := mdA_good hA g0 g2
  have gv := mdVA_good hA' g0 g1 g2'
  obtain ⟨c1, c2, c3, c4⟩ := out gc cp cm ce
  obtain ⟨u1, u2, u3, u4⟩ := out gu up um ue
  obtain ⟨v1, v2, v3, v4⟩ := out gv vp (by omega) ve
  have v0 : (v.m / 2 ^ 256 : ℝ) ≤ 1 / 500 := by
    have : (v.m * 500 : ℝ) ≤ 2 ^ 256 := by exact_mod_cast vm
    rw [div_le_iff₀ (by positivity)]; linarith only [this]
  have i0 : |S0| ≤ 1 ∧ |val s0 - S0| ≤ 1 / 2 ^ 54 := by
    have a1 := g0.2.m
    have a2 := g0.2.e
    simp only [avB, pow_zero, mul_one, SL.S_eq] at a1 a2
    push_cast at a1 a2
    norm_num at a1 a2 ⊢
    exact ⟨by linarith only [a1], by linarith only [a2]⟩
  have i1 : |S1| ≤ 1 ∧ |val s1 - S1| ≤ 1 / 2 ^ 49 := by
    have a1 := g1.2.m
    have a2 := g1.2.e
    simp only [avB, pow_zero, mul_one, SL.S_eq] at a1 a2
    push_cast at a1 a2
    norm_num at a1 a2 ⊢
    exact ⟨by linarith only [a1], by linarith only [a2]⟩
  obtain ⟨p1, q1⟩ := last (b := b) gc.1 f2 c3 c1 (es := 0) (by simp) c2 c4 (by norm_num) h2 hS
  obtain ⟨p2, q2⟩ := last (b := b) gu.1 g0.1 u3 u1 i0.2 u2 u4 (by norm_num) i0.1 (by norm_num)
  obtain ⟨p3, q3⟩ := last (b := b) gv.1 g1.1 v3 v1 i1.2 v2 v4 (by norm_num) i1.1 (by norm_num)
  obtain ⟨a0, q0⟩ := a_ok
  have tot' : (c.e * S + (u.e + v.e) * 2 ^ 256 + u.m * 2 ^ 202 + v.m * 2 ^ 207 + 2 ^ 436 : ℝ) ≤ E * 2 ^ 256 := by exact_mod_cast tot
  have sum : (c.e / 2 ^ 256 * (S / 2 ^ 256) + u.e / 2 ^ 256 + v.e / 2 ^ 256 + u.m / 2 ^ 256 * (1 / 2 ^ 54) + v.m / 2 ^ 256 * (1 / 2 ^ 49) + 1 / 2 ^ 76 : ℝ) ≤
      E / 2 ^ 256 := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 512)
    refine le_trans (le_of_eq ?_) (tot'.trans (le_of_eq ?_)) <;> (norm_num; ring)
  have e1 : (0 : ℝ) ≤ c.e / 2 ^ 256 * (S / 2 ^ 256) := by positivity
  have e2 : (0 : ℝ) ≤ u.e / 2 ^ 256 := by positivity
  have e3 : (0 : ℝ) ≤ v.e / 2 ^ 256 := by positivity
  have e4 : (c.e / 2 ^ 256 * (S / 2 ^ 256) : ℝ) ≤ 1 / 2 ^ 44 * (3 / 2) := mul_le_mul c4 hS (by positivity) (by norm_num)
  have e5 : (0 : ℝ) ≤ u.m / 2 ^ 256 := by positivity
  have e6 : (0 : ℝ) ≤ v.m / 2 ^ 256 := by positivity
  generalize (c.e / 2 ^ 256 * (S / 2 ^ 256) : ℝ) = C at *
  generalize (u.e / 2 ^ 256 : ℝ) = U at *
  generalize (v.e / 2 ^ 256 : ℝ) = V at *
  generalize (u.m / 2 ^ 256 : ℝ) = Um at *
  generalize (v.m / 2 ^ 256 : ℝ) = Vm at *
  have c5 : C + c.m / 2 ^ 256 * 0 + 1 / 2 ^ 80 ≤ 1 / 2 ^ 43 := by norm_num at e4 ⊢; linarith only [e4]
  have u5 : U * 1 + Um * (1 / 2 ^ 54) + 1 / 2 ^ 80 ≤ 1 / 2 ^ 43 := by norm_num at u4 ⊢; linarith only [u4, u2]
  have v5 : V * 1 + Vm * (1 / 2 ^ 49) + 1 / 2 ^ 80 ≤ 1 / 2 ^ 43 := by norm_num at v4 ⊢; linarith only [v4, v2]
  obtain ⟨r1, t1⟩ := sum8 (E := 0) (F := 0) (Da.mono a0 (by simp)) p1 (by norm_num) c5 q0 q1 (by norm_num)
  obtain ⟨r2, t2⟩ := sum8 r1 p2 (F := 1 / 2 ^ 42) (by norm_num at c5 ⊢; linarith only [c5]) u5 t1 q2 (by norm_num)
  obtain ⟨r3, t3⟩ := sum8 r2 p3 (F := 1 / 2 ^ 41) (by norm_num at c5 u5 ⊢; linarith only [c5, u5]) v5 t2 q3 (by norm_num)
  refine ⟨Da.mono r3 (le_trans ?_ sum), ?_, t3.trans (by norm_num)⟩
  swap
  · rw [abs_mul]; exact (mul_le_mul i1.1 (v1.trans v0) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  norm_num
  linarith only

end Mathri.Special.BetaincReg.F64
