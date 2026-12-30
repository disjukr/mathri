/-
`a·(u - log(1 + u))` as a pair, for the exponents of the binary64 `betainc_reg` with both parameters at least 8, where `u = d/a`: for `|u| ≤ 1/16` a
polynomial, `d·u·Σ (-u)^k/(k+2)` with the first four coefficients in pairs (`phS_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.DWMul
public import Mathri.Special.BetaincReg.F64.HornerE
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-! ## The real function -/

/-- `Σ_{k<17} M^k/(k+2)`, the start of `(u - log(1 + u))/u²` at `u = -M`. -/
noncomputable def phP (M : ℝ) : ℝ := hR M (fun k : ℕ => 1 / ((k : ℝ) + 2)) (List.range 17)

private theorem hR_bd {x y : ℝ} (hx : |x| ≤ 1 / 8) (hy : |y| ≤ 1 / 8) {r : ℕ → ℝ} (hr : ∀ k, |r k| ≤ 1 / 2) :
    ∀ l : List ℕ, |hR x r l| ≤ 4 / 7 ∧ |hR y r l| ≤ 4 / 7 ∧ |hR x r l - hR y r l| ≤ |x - y|
  | [] => by simp only [hR, List.foldr_nil, sub_self, abs_zero]; exact ⟨by norm_num, by norm_num, abs_nonneg _⟩
  | k :: l => by
    obtain ⟨h1, h2, h3⟩ := hR_bd hx hy hr l
    simp only [hR, List.foldr_cons] at h1 h2 h3 ⊢
    generalize l.foldr (fun a q => r a + x * q) 0 = p at *
    generalize l.foldr (fun a q => r a + y * q) 0 = q at *
    refine ⟨(T (hr k) (P hx h1)).trans (by norm_num), (T (hr k) (P hy h2)).trans (by norm_num), ?_⟩
    rw [show r k + x * p - (r k + y * q) = x * (p - q) + (x - y) * q by ring]
    refine (T (P hx h3) (P le_rfl h2)).trans ?_
    linarith only [abs_nonneg (x - y)]

theorem phP_lip {x y : ℝ} (hx : |x| ≤ 1 / 8) (hy : |y| ≤ 1 / 8) : |phP x| ≤ 4 / 7 ∧ |phP x - phP y| ≤ |x - y| := by
  have := hR_bd hx hy (r := fun k : ℕ => 1 / ((k : ℝ) + 2)) (fun k => by
    rw [abs_of_nonneg (by positivity)]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) (List.range 17)
  exact ⟨this.1, this.2.2⟩

theorem phi_near {U : ℝ} (h : |U| ≤ 4097 / 65536) : |U - Real.log (1 + U) - U ^ 2 * phP (-U)| ≤ 1 / 2 ^ 71 * U ^ 2 := by
  have s := Real.abs_log_sub_add_sum_range_le (x := -U) (by rw [abs_neg]; linarith only [h]) 19
  have e : ∑ i ∈ Finset.range 19, (-U) ^ (i + 1) / ((i : ℝ) + 1) = -U + U ^ 2 * phP (-U) + (-U) ^ 19 / 19 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, phP, hR, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
    push_cast; ring
  rw [e, sub_neg_eq_add, abs_neg] at s
  have h0 := abs_nonneg U
  have p17 : |U| ^ 17 ≤ (4097 / 65536) ^ 17 := pow_le_pow_left₀ h0 h 17
  have q2 : U ^ 2 = |U| ^ 2 := (sq_abs U).symm
  have t1 : |(-U) ^ 19 / 19| ≤ |U| ^ 2 * ((4097 / 65536) ^ 17 / 19) := by
    rw [abs_div, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 19), show |U| ^ 19 / 19 = |U| ^ 2 * (|U| ^ 17 / 19) by ring]
    gcongr
  have t2 : |U| ^ (19 + 1) / (1 - |U|) ≤ |U| ^ 2 * ((4097 / 65536) ^ 17 * (4097 / 65536) * (17 / 15)) := by
    rw [div_le_iff₀ (by linarith only [h])]
    have a : |U| ^ (19 + 1) = |U| ^ 2 * (|U| ^ 17 * |U|) := by ring
    rw [a, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul p17 h h0 (by positivity)
    refine this.trans ?_
    have c : (0 : ℝ) < (4097 / 65536) ^ 17 * (4097 / 65536) := by positivity
    generalize ((4097 : ℝ) / 65536) ^ 17 * (4097 / 65536) = K at c ⊢
    have := mul_le_mul_of_nonneg_left (show 15 / 16 - 1 / 1000 ≤ 1 - |U| by linarith only [h]) c.le
    linarith only [this, c]
  have f := T (s.trans t2) ((abs_neg _).trans_le t1)
  rw [show -U + U ^ 2 * phP (-U) + (-U) ^ 19 / 19 + Real.log (1 + U) + -((-U) ^ 19 / 19) = -(U - Real.log (1 + U) - U ^ 2 * phP (-U)) by ring, abs_neg,
    ← mul_add, ← q2] at f
  refine f.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg U)

/-! ## The program for small `u` -/

/-- `1/6, …, 1/18`. -/
def phW : List (BitVec 64) := [0x3fc5555555555555, 0x3fc2492492492492, 0x3fc0000000000000, 0x3fbc71c71c71c71c, 0x3fb999999999999a, 0x3fb745d1745d1746,
    0x3fb5555555555555, 0x3fb3b13b13b13b14, 0x3fb2492492492492, 0x3fb1111111111111, 0x3fb0000000000000, 0x3fae1e1e1e1e1e1e, 0x3fac71c71c71c71c]

def phD (k : ℕ) : Binary64 := d64 (phW.getD k 0).toNat

/-- `d·u·Σ (-u)^k/(k+2)`. -/
def phS (b : Bool) (d u : Pair) : Pair :=
  let mu := pNeg u
  let p := pAd2 (pMul b mu (hF b mu.1 phD (List.range 13), d64 0)) (d64 0x3fc999999999999a, d64 0xbc6999999999999a)
  let p := pAd2 (pMul b mu p) (d64 0x3fd0000000000000, d64 0)
  let p := pAd2 (pMul b mu p) (d64 0x3fd5555555555555, d64 0x3c75555555555555)
  let p := pAd2 (pMul b mu p) (d64 0x3fe0000000000000, d64 0)
  pMul b (pMul b d u) p

private def phOK : Bool := (List.range 13).all fun k => ivOK (phW.getD k 0) &&
  decide (|iv (phW.getD k 0) * (k + 6) - 2 ^ 130| ≤ 2 ^ 77)

private theorem ph_ok : phOK = true := by decide +kernel

private def phA (b : Bool) : Option SL.AV := hA b (avB (4097 * 2 ^ 240) (2 ^ 203)) (fun k => cA (phW.getD k 0)) (List.range 13)

private def phAOK (b : Bool) : Bool := (phA b).any fun r => r.p == 0 && decide (r.e ≤ 5 * 2 ^ 199)

private theorem phA_ok : ∀ b, phAOK b = true := by decide +kernel

private theorem phD_ok {k : ℕ} (hk : k ∈ List.range 13) : |val (phD k) - 1 / ((k : ℝ) + 6)| ≤ 1 / 2 ^ 55 := by
  have h := List.all_eq_true.1 ph_ok k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := ivOK_spec h.1
  have h2 : |(iv (phW.getD k 0) : ℝ) * (k + 6) - 2 ^ 130| ≤ 2 ^ 77 := by exact_mod_cast h.2
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  change _ = 2 ^ 130 * val (phD k) at h1
  rw [h1, show 2 ^ 130 * val (phD k) * ((k : ℝ) + 6) - 2 ^ 130 = 2 ^ 130 * ((k + 6) * (val (phD k) - 1 / ((k : ℝ) + 6))) by field_simp, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130), abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 6)] at h2
  have e := abs_nonneg (val (phD k) - 1 / ((k : ℝ) + 6))
  have h3 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ k + 6 by linarith only [k0]) e
  generalize |val (phD k) - 1 / ((k : ℝ) + 6)| = q at e h2 h3 ⊢
  norm_num at h2 ⊢; linarith only [h2, h3]

private theorem hR_near {x ε : ℝ} (hx : |x| ≤ 1 / 8) {r r' : ℕ → ℝ} : ∀ l : List ℕ, (∀ k ∈ l, |r k - r' k| ≤ ε) → 0 ≤ ε →
    |hR x r l - hR x r' l| ≤ 8 / 7 * ε
  | [], _, h => by simp only [hR, List.foldr_nil, sub_self, abs_zero]; linarith only [h]
  | k :: l, h, h0 => by
    have h1 := hR_near hx l (fun j hj => h j (List.mem_cons_of_mem _ hj)) h0
    simp only [hR, List.foldr_cons] at h1 ⊢
    rw [show ∀ p q : ℝ, r k + x * p - (r' k + x * q) = (r k - r' k) + x * (p - q) by intro p q; ring]
    refine (T (h k List.mem_cons_self) (P hx h1)).trans ?_
    linarith only [h0]

/-- The polynomial in doubles. -/
private theorem tail_ok (b : Bool) {z : Binary64} {M : ℝ} (fz : Fin64 z) (hM : |M| ≤ 4097 / 65536) (hz : |val z - M| ≤ 1 / 2 ^ 53) :
    Fin64 (hF b z phD (List.range 13)) ∧ |val (hF b z phD (List.range 13)) - hR M (fun k : ℕ => 1 / ((k : ℝ) + 6)) (List.range 13)| ≤ 3 / 2 ^ 55 := by
  obtain ⟨r, h1, h2⟩ := (Option.any_eq_true _ _).1 (phA_ok b)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  have g1 : (avB (4097 * 2 ^ 240) (2 ^ 203)).Good 1 z M := avB_good fz (hM.trans (by norm_num)) (hz.trans (by norm_num))
  have g := hA_good (b := b) (f := phD) (r := fun k => val (phD k)) g1 (fun k v hv => cA_good _ v hv) (List.range 13) h1
  have e' := g.2.e
  rw [h2.1, pow_zero, mul_one, SL.S_eq] at e'
  have re : (r.e : ℝ) ≤ 5 * 2 ^ 199 := by exact_mod_cast h2.2
  have u : |val (hF b z phD (List.range 13)) - hR M (fun k => val (phD k)) (List.range 13)| ≤ 5 / 4 / 2 ^ 55 := by
    refine le_of_mul_le_mul_right (e'.trans (re.trans (le_of_eq ?_))) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num
  have n := hR_near (x := M) (ε := 1 / 2 ^ 55) (by linarith only [hM]) (List.range 13) (fun k hk => phD_ok hk) (by positivity)
  refine ⟨g.1, ?_⟩
  have := T u n
  rw [sub_add_sub_cancel] at this
  refine this.trans (by norm_num)

variable {b : Bool} {mu p c d u : Pair} {M X C e δ D U : ℝ}

private theorem step (hm : Dw 0 mu M) (hM : |M| ≤ 4097 / 65536) (hp : Da e p X) (hX : |X| ≤ 1) (he : e ≤ 1 / 2 ^ 40) (hc : Da δ c C) (hC : |C| ≤ 1 / 2)
    (hδ : δ ≤ 1 / 2 ^ 100) : Da (4097 / 65536 * e + 1 / 2 ^ 97) (pAd2 (pMul b mu p) c) (C + M * X) := by
  have e0 := hp.E0
  have d0 := hc.E0
  have x0 : |val p.1 + val p.2| ≤ 2 := by
    have := T hp.err hX; rw [sub_add_cancel] at this; linarith only [this, he]
  have g := pMul_any (M := 2) b hm hp.self (by norm_num) (by norm_num) (hM.trans (by norm_num)) x0
  have a1 := P hM x0
  have g' := Da.to (F := 4097 / 65536 * e) g (Y := M * X) (by rw [← mul_sub]; exact P hM hp.err)
  have a2 := P hM hX
  generalize |M * (val p.1 + val p.2)| = q1 at a1 g'
  have g2 : Da (4097 / 65536 * e + 1 / 2 ^ 99) (pMul b mu p) (M * X) := g'.mono (by norm_num at a1 ⊢; linarith only [a1])
  have d1 : δ ≤ 1 := hδ.trans (by norm_num)
  have big : (100 : ℝ) ≤ 2 ^ 899 := by norm_num
  obtain ⟨r, -⟩ := Da.add g2 hc ((show _ ≤ (100 : ℝ) by norm_num [-abs_mul] at a2 he ⊢; linarith only [a2, he, e0]).trans big)
    ((show _ ≤ (100 : ℝ) by linarith only [hC, d1]).trans big)
  rw [add_comm C]
  refine Da.mono r ?_
  norm_num [-abs_mul] at a2 he hδ ⊢; linarith only [a2, he, hδ, hC, e0]

private theorem cst {h l : ℕ} {m n : ℚ} {δ : ℝ} (h1 : decodes h m = true) (h2 : decodes l n = true)
    (h3 : |(n : ℝ)| ≤ |(m : ℝ)| / 2 ^ 50) (h4 : |(m : ℝ) + n - C| ≤ δ) : Da δ (d64 h, d64 l) C := by
  obtain ⟨f1, v1⟩ := of_decodes h1
  obtain ⟨f2, v2⟩ := of_decodes h2
  refine ⟨f1, f2, ?_, ?_⟩
  · show |val (d64 _)| ≤ |val (d64 _)| / 2 ^ 50; rw [v1, v2]; exact h3
  · show |val (d64 _) + val (d64 _) - C| ≤ δ; rw [v1, v2]; exact h4

private theorem c5 : Da (1 / 2 ^ 100) (d64 0x3fc999999999999a, d64 0xbc6999999999999a) (1 / 5) :=
  cst (m := 3602879701896397 / 2 ^ 54) (n := -3602879701896397 / 2 ^ 108) (by decide +kernel) (by decide +kernel)
    (by push_cast; rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)]; norm_num) (by push_cast; rw [abs_le]; constructor <;> norm_num)
private theorem c4 : Da (1 / 2 ^ 100) (d64 0x3fd0000000000000, d64 0) (1 / 4) :=
  cst (m := 1 / 4) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
private theorem c3 : Da (1 / 2 ^ 100) (d64 0x3fd5555555555555, d64 0x3c75555555555555) (1 / 3) :=
  cst (m := 6004799503160661 / 2 ^ 54) (n := 6004799503160661 / 2 ^ 108) (by decide +kernel) (by decide +kernel)
    (by push_cast; rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num) (by push_cast; rw [abs_le]; constructor <;> norm_num)
private theorem c2 : Da (1 / 2 ^ 100) (d64 0x3fe0000000000000, d64 0) (1 / 2) :=
  cst (m := 1 / 2) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

private theorem phP_eq (M : ℝ) : phP M = 1 / 2 + M * (1 / 3 + M * (1 / 4 + M * (1 / 5 + M * hR M (fun k : ℕ => 1 / ((k : ℝ) + 6)) (List.range 13)))) := by
  simp only [phP, hR, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  push_cast; ring

/-- The program on what the pairs hold. -/
private theorem phS_ok (b : Bool) (hd : Dw 0 d D) (hu : Dw 0 u U) (hD : |D| ≤ 2 ^ 600) (hU : |U| ≤ 4097 / 65536) :
    Da (1 / 2 ^ 69 * |D * U| + 1 / 2 ^ 260) (phS b d u) (D * U * phP (-U)) := by
  have hm : Dw 0 (pNeg u) (-U) := Dw.neg hu
  have hM : |-U| ≤ 4097 / 65536 := by rwa [abs_neg]
  have hz : |val (pNeg u).1 - -U| ≤ 1 / 2 ^ 53 := by
    have h1 := hm.err
    rw [zero_div, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    have h3 := hm.sh
    have h4 : |val (pNeg u).1| ≤ |-U| + |val (pNeg u).2| := by
      rw [show val (pNeg u).1 = -U - val (pNeg u).2 by linarith only [h2]]; exact abs_sub _ _
    rw [show val (pNeg u).1 - -U = -val (pNeg u).2 by linarith only [h2], abs_neg]
    norm_num at h3 ⊢; linarith only [h3, h4, hM]
  obtain ⟨ft, et⟩ := tail_ok b hm.fh hM hz
  have ht := Da.to (Dw.single ft d64_zero.1 d64_zero.2).1 et
  rw [zero_div, zero_mul, zero_add] at ht
  have bd := fun l => (hR_bd (x := -U) (y := -U) (by linarith only [hM]) (by linarith only [hM]) (r := fun k : ℕ => 1 / ((k : ℝ) + 6)) (fun k => by
    rw [abs_of_nonneg (by positivity)]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) l).1
  have x5 := bd (List.range 13)
  have p0 := phP_eq (-U)
  generalize hR (-U) (fun k : ℕ => 1 / ((k : ℝ) + 6)) (List.range 13) = X at *
  have s5 := step (b := b) hm hM ht (x5.trans (by norm_num)) (by norm_num) c5 (by norm_num) le_rfl
  have x4 : |1 / 5 + -U * X| ≤ 1 := (T (le_of_eq (abs_of_pos (by norm_num))) (P hM x5)).trans (by norm_num)
  have s4 := step (b := b) hm hM s5 x4 (by norm_num) c4 (by norm_num) le_rfl
  have x3 : |1 / 4 + -U * (1 / 5 + -U * X)| ≤ 1 := (T (le_of_eq (abs_of_pos (by norm_num))) (P hM x4)).trans (by norm_num)
  have s3 := step (b := b) hm hM s4 x3 (by norm_num) c3 (by norm_num) le_rfl
  have x2 : |1 / 3 + -U * (1 / 4 + -U * (1 / 5 + -U * X))| ≤ 1 := (T (le_of_eq (abs_of_pos (by norm_num))) (P hM x3)).trans (by norm_num)
  have s2 := step (b := b) hm hM s3 x2 (by norm_num) c2 (by norm_num) le_rfl
  rw [← p0] at s2
  have key : phS b d u = pMul b (pMul b d u) (pAd2 (pMul b (pNeg u) (pAd2 (pMul b (pNeg u) (pAd2 (pMul b (pNeg u) (pAd2 (pMul b (pNeg u)
      (hF b (pNeg u).1 phD (List.range 13), d64 0)) (d64 0x3fc999999999999a, d64 0xbc6999999999999a))) (d64 0x3fd0000000000000, d64 0)))
      (d64 0x3fd5555555555555, d64 0x3c75555555555555))) (d64 0x3fe0000000000000, d64 0)) := rfl
  rw [key]
  have x1 : |phP (-U)| ≤ 4 / 7 := (phP_lip (x := -U) (y := -U) (by linarith only [hM]) (by linarith only [hM])).1
  generalize pAd2 _ (d64 0x3fe0000000000000, d64 0) = q at s2 ⊢
  generalize phP (-U) = Q at *
  have M1 : (2 : ℝ) ^ 600 ≤ 2 ^ 700 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have dU : |D * U| ≤ 1 / 2 * 2 ^ 600 := (P hD hU).trans (by linarith only [(by positivity : (0 : ℝ) < 2 ^ 600)])
  have g := pMul_wide (M := 2 ^ 600) b hd hu (one_le_pow₀ (by norm_num)) M1 hD (hU.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num))))
    (dU.trans (by norm_num))
  have g0 := g.self
  have ge := g.err
  have se := s2.err
  generalize val (pMul b d u).1 + val (pMul b d u).2 = Y at g0 ge
  have se0 := s2.self
  generalize val q.1 + val q.2 = Z at se0 se
  have e1 : |Z - Q| ≤ 8 / 5 / 2 ^ 70 := se.trans (by norm_num)
  have Z1 : |Z| ≤ 3 / 4 := by have := T e1 x1; rw [sub_add_cancel] at this; refine this.trans (by norm_num)
  have tt : (2 : ℝ) ^ 600 / 2 ^ 870 = 1 / 2 ^ 270 := by norm_num
  have e2 : |Y - D * U| ≤ 1 / 2 ^ 99 * |D * U| + 1 / 2 ^ 270 := by
    rw [tt, show (2 : ℝ) / 2 ^ 100 = 1 / 2 ^ 99 by norm_num] at ge; exact ge
  have w0 := abs_nonneg (D * U)
  have Y1 : |Y| ≤ 2 * |D * U| + 1 / 2 ^ 270 := by
    have := T e2 (le_refl |D * U|); rw [sub_add_cancel] at this; norm_num [-abs_mul] at this ⊢; linarith only [this, w0]
  have big : (1 : ℝ) ≤ 2 ^ 600 := one_le_pow₀ (by norm_num)
  have Y2 : |Y| ≤ 2 * 2 ^ 600 := Y1.trans ((show _ ≤ 2 ^ 600 + (1 : ℝ) by norm_num [-abs_mul] at dU ⊢; linarith only [dU]).trans (by linarith only [big]))
  have YZ := P Y2 Z1
  have g3 := pMul_wide (M := 2 * 2 ^ 600) b g0 se0 (by linarith only [big]) (by norm_num) Y2 (Z1.trans (by linarith only [big])) (YZ.trans (by norm_num))
  have YZ' := P Y1 Z1
  refine Da.mono (Da.to (F := (1 / 2 ^ 99 * |D * U| + 1 / 2 ^ 270) * (3 / 4) + |D * U| * (8 / 5 / 2 ^ 70)) g3 ?_) ?_
  · rw [show Y * Z - D * U * Q = (Y - D * U) * Z + D * U * (Z - Q) by ring]
    exact T (P e2 Z1) (P le_rfl e1)
  · rw [show 2 * (2 : ℝ) ^ 600 / 2 ^ 870 = 1 / 2 ^ 269 by norm_num]
    generalize |Y * Z| = q1 at YZ' ⊢
    generalize |D * U| = q2 at YZ' w0 ⊢
    norm_num at YZ' ⊢; linarith only [YZ', w0]

/-- `phS`, against the function at near values. -/
theorem phS_spec (b : Bool) {D0 U0 A : ℝ} (hd : Dw 0 d D0) (hu : Dw 0 u U0) (hD : |D0| ≤ 2 ^ 600) (hU0 : |U0| ≤ 4097 / 65536) (hU : |U| ≤ 4097 / 65536)
    (A1 : 1 ≤ A) (hA : D = A * U) (eD : |D0 - D| ≤ 1 / 2 ^ 90 * |D| + 1 / 2 ^ 107) (eU : |U0 - U| ≤ 1 / 2 ^ 90 * |U| + 1 / 2 ^ 107)
    (eU' : |D| * |U0 - U| ≤ 1 / 2 ^ 90 * (|D| * |U|) + 1 / 2 ^ 107 * |U| + 1 / 2 ^ 230) :
    Da (1 / 2 ^ 67 * (A * (U - Real.log (1 + U))) + 1 / 2 ^ 102 * |U| + 1 / 2 ^ 200) (phS b d u) (A * (U - Real.log (1 + U))) ∧
      2 / 5 * (A * U ^ 2) ≤ A * (U - Real.log (1 + U)) := by
  have A0 : 0 < A := lt_of_lt_of_le one_pos A1
  have g := phS_ok b hd hu hD hU0
  have n := phi_near hU
  have a1 : |-U| ≤ 1 / 8 := by rw [abs_neg]; linarith only [hU]
  have a0 : |-U0| ≤ 1 / 8 := by rw [abs_neg]; linarith only [hU0]
  obtain ⟨p0, p1⟩ := phP_lip a0 a1
  have pz := (phP_lip a1 (y := 0) (by norm_num)).2
  have p00 : phP 0 = 1 / 2 := by rw [phP_eq]; ring
  rw [show -U0 - -U = -(U0 - U) by ring, abs_neg] at p1
  rw [p00, sub_zero, abs_neg] at pz
  have pl := (abs_le.1 pz).1
  generalize phP (-U0) = Q0 at *
  generalize phP (-U) = Q at *
  generalize U - Real.log (1 + U) = Ψ at *
  have s0 := sq_nonneg U
  have n' := abs_le.1 n
  have q1 : 43 / 100 ≤ Q := by linarith only [pl, hU]
  have q2 := mul_le_mul_of_nonneg_left q1 s0
  have lo : 2 / 5 * U ^ 2 ≤ Ψ := by linarith only [n'.1, q2, s0]
  have lo' := mul_le_mul_of_nonneg_left lo A0.le
  refine ⟨?_, by linarith only [lo']⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = |U0 - U| := ⟨_, rfl⟩
  have aD : |D| = A * |U| := by rw [hA, abs_mul, abs_of_pos A0]
  obtain ⟨W, hW⟩ : ∃ W, W = A * U ^ 2 := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have DU : |D * U| = W := by rw [hA, hW, abs_mul, abs_mul, abs_of_pos A0, mul_assoc, abs_mul_abs_self, sq]
  have aW : |D| * |U| = W := by rw [← abs_mul, DU]
  rw [← hε] at eU eU' p1
  rw [aW] at eU'
  have ε0 : 0 ≤ ε := by rw [hε]; exact abs_nonneg _
  have ε1 : ε ≤ 1 / 7 := by
    rw [hε]; have := T hU0 ((abs_neg U).trans_le hU); rw [← sub_eq_add_neg] at this; exact this.trans (by norm_num)
  have u0 : |U0| ≤ |U| + ε := by have := T hε.ge (le_refl |U|); rw [sub_add_cancel] at this; linarith only [this]
  have k1 := P eD u0
  have k0 := P k1 p0
  have Gε : |D| * ε ≤ 1 / 2 ^ 90 * W + 1 / 2 ^ 107 * |U| + 1 / 2 ^ 230 := eU'
  have k2 : |D * (U0 - U)| ≤ 1 / 2 ^ 90 * W + 1 / 2 ^ 107 * |U| + 1 / 2 ^ 230 := by rw [abs_mul, ← hε]; exact Gε
  have k2' := P k2 p0
  have k3 : |D * U * (Q0 - Q)| ≤ 1 / 2 ^ 90 * W + 1 / 2 ^ 107 * |U| + 1 / 2 ^ 230 := by
    refine (P DU.le p1).trans ?_
    rw [← aW, show |D| * |U| * ε = |U| * (|D| * ε) by ring]
    have h := mul_le_mul_of_nonneg_right (show |U| ≤ 1 by linarith only [hU]) (show 0 ≤ |D| * ε by positivity)
    rw [aW]; linarith only [h, Gε]
  have uu := abs_nonneg U
  have ε2 : ε ≤ 1 / 2 ^ 90 * |U| + 1 / 2 ^ 107 := eU
  -- the error of `d`
  have m1 : (1 / 2 ^ 90 * |D| + 1 / 2 ^ 107) * (|U| + ε) ≤ 1 / 2 ^ 89 * W + 1 / 2 ^ 106 * |U| + 1 / 2 ^ 213 := by
    rw [show (1 / 2 ^ 90 * |D| + 1 / 2 ^ 107) * (|U| + ε) = 1 / 2 ^ 90 * (|D| * |U| + |D| * ε) + 1 / 2 ^ 107 * (|U| + ε) by ring, aW]
    norm_num at Gε ε2 ⊢; linarith only [Gε, ε2, W0, uu]
  have k1' := k1.trans m1
  have k0' := k0.trans (mul_le_mul_of_nonneg_right m1 (by norm_num))
  have near : |D0 * U0 * Q0 - D * U * Q| ≤ 1 / 2 ^ 88 * W + 1 / 2 ^ 103 * |U| + 1 / 2 ^ 212 := by
    rw [show D0 * U0 * Q0 - D * U * Q = (D0 - D) * U0 * Q0 + D * (U0 - U) * Q0 + D * U * (Q0 - Q) by ring]
    refine (T (T k0' k2') k3).trans ?_
    norm_num; linarith only [W0, uu]
  have e0 : |D0 * U0| ≤ 9 / 8 * W + 1 / 2 ^ 40 * |U| + 1 / 2 ^ 212 := by
    have := T (T k1' k2) DU.le
    rw [show (D0 - D) * U0 + D * (U0 - U) + D * U = D0 * U0 by ring] at this
    refine this.trans ?_
    norm_num; linarith only [W0, uu]
  have fin : |D * U * Q - A * Ψ| ≤ 1 / 2 ^ 71 * W := by
    rw [hA, hW, show A * U * U * Q - A * Ψ = -(A * (Ψ - U ^ 2 * Q)) by ring, abs_neg, abs_mul, abs_of_pos A0]
    have := mul_le_mul_of_nonneg_left n A0.le
    linarith only [this]
  have all := T near fin
  rw [sub_add_sub_cancel] at all
  refine Da.mono (Da.to g all) ?_
  have lw : 2 / 5 * W ≤ A * Ψ := by rw [hW]; linarith only [lo']
  generalize A * Ψ = R at lw ⊢
  generalize |D0 * U0| = q at e0 ⊢
  norm_num at e0 ⊢; linarith only [e0, lw, W0, uu]

end Mathri.Special.BetaincReg.F64
