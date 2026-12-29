/-
A row of the table of the binary32 `riemann_zeta`, and what the kernel checks of it (`cellOK`): its 15
coefficients are binary64 numbers, the integers of a polynomial that `Mathri.Special.RiemannZeta.Check`
compares with the zeta function, and Estrin's scheme loses little on them. Far below 0 the check is `farOK`, by the
functional equation (`Mathri.Special.RiemannZeta.Chain`). `NegRow` (`cell_neg`, `far_ok`) and `cell_pos` are what the
program needs, on the value that the scheme returns.
-/
module

public import Mathri.Special.RiemannZeta.Chain
public import Mathri.Special.RiemannZeta.Check
public import Mathri.Special.RiemannZeta.Estrin
public import Mathri.Special.RiemannZeta.Words

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.Poly Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The certificate of a cell: sizes, the polynomial `V` near `2^(K+Q)·x/((s-1)·ζ(s))`, and bounds. -/
structure Crt where
  Z : Sz
  V : List ℤ
  Q : ℕ
  r : ℕ
  d : ℕ
  B1 : ℕ
  B2 : ℕ

/-- The binary64 numbers of the words. -/
def fls (ws : List ℕ) : List Binary64 := ws.map fun w => ExecFloat.Binary.ofNatBits w

theorem wordsOK_spec {K : ℕ} : ∀ {ws : List ℕ} {P : List ℤ}, wordsOK K ws P = true →
    (∀ c ∈ fls ws, Fin64 c) ∧ (∀ h : ℝ, 2 ^ K * pvF (fls ws) h = ev P h) ∧ 2 ^ K * absF (fls ws) = l1 P
  | [], [], _ => ⟨by simp [fls], by simp [fls, pvF, ev], by simp [fls, absF, l1]⟩
  | [], _ :: _, h => by simp [wordsOK] at h
  | _ :: _, [], h => by simp [wordsOK] at h
  | w :: ws, p :: ps, h => by
    simp only [wordsOK, Bool.and_eq_true] at h
    obtain ⟨f, v⟩ := of_decodes h.1
    obtain ⟨i1, i2, i3⟩ := wordsOK_spec h.2
    have hK : (0 : ℝ) < 2 ^ K := by positivity
    have v' : 2 ^ K * val (ExecFloat.Binary.ofNatBits w : Binary64) = p := by
      rw [v, Rat.mkRat_eq_div]; push_cast; field_simp
    refine ⟨?_, fun x => ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact f
      · exact i1 c hc
    · have := i2 x
      simp only [fls, pvF, List.map_cons, List.foldr_cons, ev] at this ⊢
      rw [mul_add, v', mul_left_comm, this]
    · simp only [fls, absF, List.map_cons, List.foldr_cons, l1, Nat.add_eq] at i3 ⊢
      have h1 : 2 ^ K * |val (ExecFloat.Binary.ofNatBits w : Binary64)| = p.natAbs := by
        rw [Nat.cast_natAbs, Int.cast_abs, ← v', abs_mul, abs_of_pos hK]
      rw [mul_add, i3, h1, Nat.cast_add]

/-- The check of the row `j`, about `c = 2j - 80`. -/
def cellOK (E : EmData) (j : ℕ) (W : List ℕ) (C : Crt) : Bool :=
  force (W.map (wz C.Z.K)) fun P =>
    decide (W.length = 15) && wordsOK C.Z.K W P && decide (C.Z.K ≤ 900) &&
    decide (l1 P + 2 ^ 46 ≤ C.d * 2 ^ 46) &&
    if j < 40 then decide (l1 P ≤ 2 ^ (C.Z.K + 400)) &&
      negOK E 16 C.Z (39 - j) P C.V C.Q C.r C.d C.B1 C.B2 1400 41
    else decide (l1 P ≤ 2 * 2 ^ C.Z.K) &&
      if j = 40 then edgeOK E 16 C.Z 1 P C.r C.B1 C.B2 16 41
      else if j = 41 then edgeOK E 16 C.Z (-1) P C.r C.B1 C.B2 16 41
      else regOK E 16 C.Z (2 * j - 80) P C.r C.B1 16 41

theorem cell_eval {K d : ℕ} {W : List ℕ} {P : List ℤ} (hl : W.length = 15) (hw : wordsOK K W P = true)
    (hK : K ≤ 900) (hd : l1 P + 2 ^ 46 ≤ d * 2 ^ 46) (hA : absF (fls W) ≤ 2 ^ 1000) (m : IR.Mode) (fma : Bool)
    {p : ℕ → Binary64} {h : ℝ} (hh : |h| ≤ 1)
    (hp : ∀ j < 4, Fin64 (p j) ∧ |val (p j)| ≤ 1 ∧ |val (p j) - h ^ 2 ^ j| ≤ 1 / 2 ^ 49) :
    Fin64 (est m fma p 4 (fls W)) ∧ |2 ^ K * val (est m fma p 4 (fls W)) - ev P h| ≤ d := by
  obtain ⟨w1, w2, w3⟩ := wordsOK_spec hw
  obtain ⟨f, e⟩ := est_spec m fma hh 4 (by norm_num) hp (fls W) w1 (by simp [fls, hl]) hA
  refine ⟨f, ?_⟩
  have hK0 : (0 : ℝ) < 2 ^ K := by positivity
  rw [← w2, ← mul_sub, abs_mul, abs_of_pos hK0]
  have h1 := mul_le_mul_of_nonneg_left e hK0.le
  have h2 : (2 : ℝ) ^ K * (4 ^ 4 * (1 / 2 ^ 998)) ≤ 1 / 2 := by
    have : (2 : ℝ) ^ K ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) hK
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  have h3 : (l1 P : ℝ) + 2 ^ 46 ≤ d * 2 ^ 46 := by exact_mod_cast hd
  have h4 : (2 : ℝ) ^ K * (((4 : ℕ) : ℝ) * (1 / 2 ^ 48 * absF (fls W))) = 1 / 2 ^ 46 * l1 P := by
    rw [← w3]; push_cast; ring
  rw [mul_add, h4] at h1
  generalize (2 : ℝ) ^ K * (4 ^ 4 * (1 / 2 ^ 998)) = t at *
  linarith only [h1, h2, h3]

private theorem abs_le_two {K n : ℕ} {P : List ℤ} {W : List ℕ} (hw : wordsOK K W P = true)
    (hP : l1 P ≤ 2 ^ (K + n)) : absF (fls W) ≤ 2 ^ n := by
  have hK0 : (0 : ℝ) < 2 ^ K := by positivity
  have h1 : (l1 P : ℝ) ≤ 2 ^ K * 2 ^ n := by rw [← pow_add]; exact_mod_cast hP
  rw [← (wordsOK_spec hw).2.2] at h1
  exact le_of_mul_le_mul_left h1 hK0

private theorem abs_le_big {K : ℕ} {P : List ℤ} {W : List ℕ} (hw : wordsOK K W P = true) {n : ℕ} (hn : n ≤ 1000)
    (hP : l1 P ≤ 2 ^ (K + n)) : absF (fls W) ≤ 2 ^ 1000 :=
  (abs_le_two hw hP).trans (pow_le_pow_right₀ (by norm_num) hn)

/-- What the program needs of the row `j < 40`, about `c = 2j - 80 < 0`: the value of the scheme times `x` is near
`ζ(c + x)`. -/
def NegRow (j : ℕ) (W : List ℕ) : Prop :=
  ∀ (m : IR.Mode) (fma : Bool) {p : ℕ → Binary64} {x : ℝ}, |x| ≤ 1 →
    (∀ j < 4, Fin64 (p j) ∧ |val (p j)| ≤ 1 ∧ |val (p j) - x ^ 2 ^ j| ≤ 1 / 2 ^ 49) →
    Fin64 (est m fma p 4 (fls W)) ∧ |x * val (est m fma p 4 (fls W)) - zetaR (2 * j - 80 + x)| ≤
      1400 / 2 ^ 41 * |zetaR (2 * j - 80 + x)| ∧ |val (est m fma p 4 (fls W))| ≤ 2 ^ 1000

private theorem neg_big {K : ℕ} {P : List ℤ} {W : List ℕ} (h1 : W.length = 15) (h2 : wordsOK K W P = true)
    (h0 : l1 P ≤ 2 ^ (K + 400)) (m : IR.Mode) (fma : Bool) {p : ℕ → Binary64} {x : ℝ} (hx : |x| ≤ 1)
    (hp : ∀ j < 4, Fin64 (p j) ∧ |val (p j)| ≤ 1 ∧ |val (p j) - x ^ 2 ^ j| ≤ 1 / 2 ^ 49) :
    |val (est m fma p 4 (fls W))| ≤ 2 ^ 1000 := by
  have hb := abs_le_big h2 (by norm_num) h0
  have h400 : absF (fls W) ≤ 2 ^ 400 := abs_le_two h2 h0
  obtain ⟨w1, -, -⟩ := wordsOK_spec h2
  have e2 := (est_spec m fma hx 4 (by norm_num) hp (fls W) w1 (by simp [fls, h1]) hb).2
  have h7 := abs_le_of_sub e2
  have h8 := abs_pvF_le hx (fls W)
  have h9 : (4 : ℝ) ^ 4 * (1 / 2 ^ 998) ≤ 1 := by norm_num
  have h10 : (1 : ℝ) ≤ 2 ^ 400 := one_le_pow₀ (by norm_num)
  have h11 : (2 : ℝ) ^ 402 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h12 : (2 : ℝ) ^ 402 = 4 * 2 ^ 400 := by rw [pow_add 2 2 400]; norm_num
  push_cast at h7
  generalize (2 : ℝ) ^ 400 = t at *
  linarith only [h7, h8, h9, h10, h11, h12, h400]

/-- **A cell about a trivial zero**, by the Euler–Maclaurin formula. -/
theorem cell_neg {E : EmData} (hE : E.Ok 16) {j : ℕ} {W : List ℕ} {C : Crt} (hj : j < 40)
    (h : cellOK E j W C = true) : NegRow j W := by
  intro m fma p x hx hp
  simp only [cellOK, force_eq, Bool.and_eq_true, decide_eq_true_eq, ite_eq_left hj] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h0, h5⟩ := h
  obtain ⟨f, e⟩ := cell_eval h1 h2 h3 h4 (abs_le_big h2 (by norm_num) h0) m fma hx hp
  have := negOK_spec hE h5 hx e
  have ej : -(2 * (((39 - j : ℕ) : ℝ) + 1)) = 2 * j - 80 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [ej] at this
  exact ⟨f, by exact_mod_cast this, neg_big h1 h2 h0 m fma hx hp⟩

/-- The certificate of a cell far below 0: sizes, the polynomial `V` near `2^Q` over the model of `ζ(c + x)/x`, the
coefficients that `supT` takes to the Chebyshev basis, and bounds. -/
structure FCrt where
  K : ℕ
  m : ℕ
  J : ℕ
  V : List ℤ
  Q : ℕ
  d1 : ℕ
  d2 : ℕ
  B1 : ℕ
  B2 : ℕ
  d : ℕ

/-- The check of the row `j` against `χ(s)·ζ(1 - s)`, with the `r`th model of `χ(s)/x` after `G`, that of `n`. -/
def farOK (E : EmData) (DG : ℕ) (A : ℤ) (n r : ℕ) (G : IMod) (j : ℕ) (W : List ℕ) (C : FCrt) : Bool :=
  force (W.map (wz C.K)) fun P =>
    decide (2 ≤ n ∧ n + r + j = 40 ∧ C.K ≤ E.bits ∧ 5 ≤ C.m + 1 ∧ 1 ≤ C.J ∧ C.J ≤ 16) &&
    decide (W.length = 15) && wordsOK C.K W P && decide (C.K ≤ 900) && decide (l1 P + 2 ^ 46 ≤ C.d * 2 ^ 46) &&
    decide (l1 P ≤ 2 ^ (C.K + 400)) &&
    iforce (iterT C.K DG A r n G) fun G => iforce (zW E C.K C.m C.J (n + r)) fun Z => iforce (imulK C.K G Z) fun B =>
      relI ⟨P, C.d⟩ B C.V C.Q C.d1 C.d2 C.B1 C.B2 1400 41

/-- **A cell about a trivial zero**, by the functional equation. -/
theorem far_ok {E : EmData} (hE : E.Ok 16) {DG : ℕ} {A : ℤ} {n r : ℕ} {G : IMod} {j : ℕ} {W : List ℕ} {C : FCrt}
    (hA : |2 ^ C.K * (1 / (4 * Real.pi ^ 2)) - A| ≤ 1) (hG : GOk C.K n G)
    (h : farOK E DG A n r G j W C = true) : NegRow j W := by
  intro m fma p x hx hp
  simp only [farOK, force_eq, iforce_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2, g3, g4, g6, g7⟩, h1⟩, h2⟩, h3⟩, h4⟩, h0⟩, h5⟩ := h
  obtain ⟨f, e⟩ := cell_eval h1 h2 h3 h4 (abs_le_big h2 (by norm_num) h0) m fma hx hp
  refine ⟨f, ?_, neg_big h1 h2 h0 m fma hx hp⟩
  obtain ⟨g, f1, f2⟩ := iterT_ok (D := DG) hA r n G (by omega) hG
  have hZ := zW_ok hE g6 g7 g3 g4 (n := n + r) (by omega)
  have hP : IOk C.K (fun t => if t = x then val (est m fma p 4 (fls W)) else ev (W.map (wz C.K)) t / 2 ^ C.K)
      ⟨W.map (wz C.K), C.d⟩ := fun t _ => by
    by_cases ht : t = x
    · simp only [ht, ite_true]; exact e
    · simp only [ht, ite_false]; rw [mul_div_cancel₀ _ (by positivity), sub_self, abs_zero]; positivity
  have k := relI_ok h5 hP (imulK_ok f1 hZ) hx
  simp only [ite_true] at k
  have e1 : (2 * j - 80 + x : ℝ) = -(2 * ((n + r : ℕ) : ℝ)) + x := by
    have : ((n + r + j : ℕ) : ℝ) = 40 := by exact_mod_cast g2
    push_cast at this ⊢; linarith only [this]
  have e2 := zetaR_chi (n := n + r) (x := x) (by omega) hx
  rw [← f2 x hx] at e2
  rw [e1, e2, mul_assoc, ← mul_sub, abs_mul, abs_mul x]
  rw [Nat.cast_ofNat] at k
  have := mul_le_mul_of_nonneg_left k (abs_nonneg x)
  linarith only [this]

/-- **A cell from `c = 0` on.** -/
theorem cell_pos {E : EmData} (hE : E.Ok 16) {j : ℕ} {W : List ℕ} {C : Crt} (h : cellOK E j W C = true)
    (hj : 40 ≤ j) (m : IR.Mode) (fma : Bool) {p : ℕ → Binary64} {x : ℝ} (hx : |x| ≤ 1)
    (hs : 2 * (j : ℝ) - 80 + x ≠ 1)
    (hp : ∀ j < 4, Fin64 (p j) ∧ |val (p j)| ≤ 1 ∧ |val (p j) - x ^ 2 ^ j| ≤ 1 / 2 ^ 49) :
    Fin64 (est m fma p 4 (fls W)) ∧ |val (est m fma p 4 (fls W)) -
      (zetaR (2 * j - 80 + x) - 1 / (2 * j - 80 + x - 1))| ≤ 1 / 2 ^ 36 ∧ |val (est m fma p 4 (fls W))| ≤ 3 := by
  simp only [cellOK, force_eq, Bool.and_eq_true, decide_eq_true_eq, ite_eq_right (not_lt.2 hj)] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := h
  have hb := abs_le_big h2 (n := 1) (by norm_num) (h5.trans (le_of_eq (by rw [pow_succ]; ring)))
  obtain ⟨w1, w2, w3⟩ := wordsOK_spec h2
  obtain ⟨f, e⟩ := est_spec m fma hx 4 (by norm_num) hp (fls W) w1 (by simp [fls, h1]) hb
  have hK0 : (0 : ℝ) < 2 ^ C.Z.K := by positivity
  have hA : absF (fls W) ≤ 2 := by
    have : (2 : ℝ) ^ C.Z.K * absF (fls W) ≤ 2 ^ C.Z.K * 2 := by rw [w3, mul_comm _ (2 : ℝ)]; exact_mod_cast h5
    exact le_of_mul_le_mul_left this hK0
  have e2 : |val (est m fma p 4 (fls W)) - pvF (fls W) x| ≤ 1 / 2 ^ 44 := by
    refine e.trans ?_
    have : (4 : ℝ) ^ 4 * (1 / 2 ^ 998) ≤ 1 / 2 ^ 46 := by norm_num
    push_cast
    linarith only [hA, this]
  have hpv : pvF (fls W) x = ev (W.map (wz C.Z.K)) x / 2 ^ C.Z.K := by rw [← w2]; field_simp
  have key : |pvF (fls W) x - (zetaR (2 * j - 80 + x) - 1 / (2 * j - 80 + x - 1))| ≤ 16 / 2 ^ 41 := by
    rw [hpv]
    by_cases j0 : j = 40
    · rw [ite_eq_left j0] at h6
      have hc : 2 * (j : ℝ) - 80 = 1 - ((1 : ℤ) : ℝ) := by rw [j0]; norm_num
      rw [hc] at hs ⊢
      exact_mod_cast edgeOK_spec hE h6 hx hs
    · rw [ite_eq_right j0] at h6
      by_cases j1 : j = 41
      · rw [ite_eq_left j1] at h6
        have hc : 2 * (j : ℝ) - 80 = 1 - ((-1 : ℤ) : ℝ) := by rw [j1]; norm_num
        rw [hc] at hs ⊢
        exact_mod_cast edgeOK_spec hE h6 hx hs
      · rw [ite_eq_right j1] at h6
        have hc : 2 * (j : ℝ) - 80 = ((2 * j - 80 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hc]
        exact_mod_cast regOK_spec hE h6 hx
  refine ⟨f, ?_, ?_⟩
  · have := abs_sub_le (val (est m fma p 4 (fls W))) (pvF (fls W) x)
      (zetaR (2 * j - 80 + x) - 1 / (2 * j - 80 + x - 1))
    linarith only [this, e2, key]
  · have h7 := abs_le_of_sub e2
    have h8 := abs_pvF_le hx (fls W)
    linarith only [h7, h8, hA]

end Mathri.Special.RiemannZeta
