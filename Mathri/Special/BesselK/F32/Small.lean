/-
The binary32 modified Bessel functions `K_n`, `n ≤ 2`, below `1/2`: with `s = x²`, `q = 1/x`, `L ≈ log x - gK` and two
polynomials `a`, `b` of degree 4,

    K₀ = L·a(s) + b(s),   K₁ = q + x·(L·a(s) + b(s)),   K₂ = 2q² + (L·a(s) + b(s))

(`smV`, `smIR`). `smOK` checks the coefficients, and `sm_spec` gives the value within `2^-27` relatively. The logarithms
are the kernels of `log_p20` with FMA and without (`lg`).
-/
module

public import Mathri.Special.BesselK.Small
public import Mathri.Special.BesselI.F32.Rel
public import Mathri.Special.BesselI.F32.Far
public import Mathri.Log.F64.P20.Data
public import Mathri.Log.F64.NoFma.PnData
import Mathri.Log.F64.NoFma.PnKer
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselK.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Poly Mathri.Log Mathri.Special.RiemannZeta Mathri.Special.BesselI
  Mathri.Special.BesselI.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The logarithm -/

/-- The logarithm. -/
def lg (fma : Bool) (x : Binary64) : Binary64 :=
  if fma then lnFast F64.P20.Data.P F64.P20.Data.Q x else lnFastN F64.NoFma.PnData.P F64.NoFma.PnTab.C F64.NoFma.PnData.Q20 x

def lgIR (fma : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  if fma then lnFastIR F64.P20.Data.P F64.P20.Data.Q else lnFastNIR F64.NoFma.PnData.P F64.NoFma.PnTab.C F64.NoFma.PnData.Q20

private theorem lnFastNIR_eval' (P : Log2.LR64Words) (C : List (BitVec 64)) (Q : Log2.LRQ) (pool : Nat → Binary32)
    {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (lnFastNIR P C Q).evalP pool (.cons x ρ) = lnFastN P C Q x := by
  unfold lnFastNIR
  have hc : ∀ {Γ' : List Ty} (c : Prop) [Decidable c] (a b : Exp Γ' .f64) (ρ' : Env Γ'),
      (if c then a else b).evalP pool ρ' = if c then a.evalP pool ρ' else b.evalP pool ρ' := by
    intro Γ' c _ a b ρ'; split_ifs <;> rfl
  simp only [Exp.evalP, Log2.l64TabIR, hc, Env.get, Q.eval]
  rfl

theorem lgIR_eval (fma : Bool) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (lgIR fma).evalM .nearest pool (.cons x ρ) = lg fma x := by
  rw [Exp.evalM_nearest]
  cases fma
  · exact lnFastNIR_eval' _ _ _ _ _ _
  · exact lnFastIR_eval _ _ _ _ _

/-- An ulp is at most `2^-52` of a number that is not tiny. -/
private theorem ulp_rel {v : ℝ} (h0 : 1 / 2 ≤ |v|) : ulp v ≤ 1 / 2 ^ 52 * |v| := by
  have hv : 0 < |v| := by linarith only [h0]
  obtain ⟨E, h1, h2⟩ := exists_mem_Ico_zpow (x := |v|) (y := 2) hv (by norm_num)
  have hE : -1021 ≤ E + 1 := by
    by_contra hc
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : E + 1 ≤ -1)
    norm_num at this
    linarith only [this, h2, h0]
  refine (ulp_le_of_lt (abs_pos.1 hv) hE h2).trans ?_
  rw [show E + 1 - 53 = -52 + E by ring, zpow_add₀ (by norm_num)]
  refine mul_le_mul (by norm_num) h1 (by positivity) (by norm_num)

theorem lg_spec (fma : Bool) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 150 ≤ val x) (h1 : val x ≤ 1 / 2) :
    Fin64 (lg fma x) ∧ |val (lg fma x) - Real.log (val x)| ≤ 1 / 2 ^ 32 * |Real.log (val x)| := by
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x := by
    refine le_trans ?_ h0
    rw [show (1 : ℝ) / 2 ^ 150 = 2 ^ (-150 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hx0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have hl : 1 / 2 ≤ |Real.log (val x)| := by
    have a := Real.log_le_log hx0 h1
    have b := Real.log_two_gt_d9
    rw [one_div, Real.log_inv] at a
    rw [abs_of_neg (by linarith only [a, b])]; norm_num at b ⊢; linarith only [a, b]
  have hu := ulp_rel hl
  have key : Fin64 (lg fma x) ∧ |val (lg fma x) - Real.log (val x) / 1| ≤ 2 ^ ((20 : ℕ) : ℤ) * ulp (Real.log (val x) / 1) := by
    cases fma
    · exact lnFastN_spec F64.NoFma.PnData.inst20 F64.NoFma.PnData.one20 hx hn
    · exact lnFast_spec F64.P20.Data.inst F64.P20.Data.one hx hn
  rw [div_one, zpow_natCast] at key
  refine ⟨key.1, key.2.trans ?_⟩
  norm_num at hu ⊢; linarith only [hu]

/-! ## `a·b + c` -/

/-- `a·b + c`, fused or not. -/
theorem ma_ok (fma : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {M : ℝ}
    (h : |val a * val b| + |val c| ≤ M) (hM : M ≤ 2 ^ 900) : Fin64 (maM .nearest fma a b c) ∧
      |val (maM .nearest fma a b c) - (val a * val b + val c)| ≤ 1 / 2 ^ 51 * M + 1 / 2 ^ 198 := by
  have hb : (2 : ℝ) ^ 901 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e9 : (2 : ℝ) ^ 901 = 2 * 2 ^ 900 := by rw [pow_succ]; ring
  have o1 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have c0 := abs_nonneg (val c)
  have p0 := abs_nonneg (val a * val b)
  cases fma with
  | true =>
    have hz := abs_add_le (val a * val b) (val c)
    have f := fma_fin fa fb fc (by linarith only [hz, h, hM, hb, e9, o1])
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    rw [fma_val f]
    refine (rn_err _).trans ?_
    norm_num [-abs_mul] at hz h ⊢; linarith only [hz, h, c0, p0]
  | false =>
    have f1 := mul_fin fa fb (by linarith only [h, hM, hb, e9, o1, c0])
    have e1 := rn_err (val a * val b)
    rw [← mul_val f1] at e1
    have k1 := abs_le_of_sub e1
    have k2 := abs_add_le (val (a * b)) (val c)
    have t2 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
    have f2 := add_fin f1 fc (by
      have : |val a * val b| / 2 ^ 53 ≤ |val a * val b| / 2 := div_le_div_of_nonneg_left p0 (by norm_num) (by norm_num)
      linarith only [k1, k2, this, t2, h, hM, hb, e9, o1, c0, p0])
    refine ⟨f2, ?_⟩
    change |val (a * b + c) - _| ≤ _
    have e2 := rn_err (val (a * b) + val c)
    rw [← add_val f2] at e2
    have t := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (val a * val b + val c)
    rw [show val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b by ring] at t
    norm_num [-abs_mul] at t e1 e2 k1 k2 h ⊢
    linarith only [t, e1, e2, k1, k2, h, c0, p0]

/-! ## The program -/

/-- The value, `x > 0`: `G` is the word of `gK`, `A`, `B` those of the polynomials. -/
def smV (fma : Bool) (n G : ℕ) (A B : List ℕ) (x : Binary64) : Binary64 :=
  let s := x * x
  let L := lg fma x - ExecFloat.Binary.ofNatBits G
  let a := farP fma A s
  let b := farP fma B s
  let w := maM .nearest fma L a b
  if n = 0 then w
  else
    let q := (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) / x
    if n = 1 then maM .nearest fma x w q else maM .nearest fma (q + q) q w

/-- `smV` as a program, on `[x, …]`. -/
def smIR (fma : Bool) (n G : ℕ) (A B : List ℕ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "w = L*a(s) + b(s), s = x^2, L = log(x) - (log(2) - Euler's constant)") <|
  -- [s, x, …]
  .let_ "s" (.mul64 (v# 0) (v# 0)) <|
  -- [L, s, x, …]
  .let_ "l" (.sub64 (.let_ "xl" (v# 1) (lgIR fma)) (.f64 G)) <|
  -- [a, L, s, x, …]
  .let_ "pa" (.let_ "sa" (v# 1) (farPIR fma A)) <|
  -- [b, a, L, s, x, …]
  .let_ "pb" (.let_ "sb" (v# 2) (farPIR fma B)) <|
  .let_ "w" (maIR fma (v# 2) (v# 1) (v# 0)) <|
  if n = 0 then v# 0
  else
    -- [q, w, b, a, L, s, x, …]
    .let_ "q" (.div64 (.f64 0x3ff0000000000000) (v# 5)) <|
    if n = 1 then maIR fma (v# 6) (v# 1) (v# 0) else maIR fma (.add64 (v# 0) (v# 0)) (v# 0) (v# 1)

theorem smIR_eval (fma : Bool) (n G : ℕ) (A B : List ℕ) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (smIR fma n G A B).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = smV fma n G A B x := by
  unfold smIR smV
  simp only [Exp.evalM, Env.get, lgIR_eval, farPIR_eval, maIR_evalM]
  split_ifs with h0 h1
  · simp only [Exp.evalM, Env.get]; rfl
  · simp only [Exp.evalM, Env.get, maIR_evalM]; rfl
  · simp only [Exp.evalM, Env.get, maIR_evalM]; rfl

/-! ## The check -/

/-- The rational values of the words. -/
def rl (W : List ℕ) : List ℚ := (W.map (wz 120)).map fun p => mkRat p (2 ^ 120)

theorem rl_pv {W : List ℕ} (h : wordsOK 120 W (W.map (wz 120)) = true) (t : ℝ) : pv (rl W) t = pvF (fls W) t := by
  obtain ⟨-, w2, -⟩ := wordsOK_spec h
  have hK : (0 : ℝ) < 2 ^ 120 := by positivity
  refine mul_left_cancel₀ hK.ne' ?_
  rw [w2, rl]
  generalize W.map (wz 120) = P
  induction P with
  | nil => simp [ev]
  | cons p P ih =>
    simp only [List.map_cons, pv_cons, ev]
    rw [mkRat_real, ← ih]; field_simp

/-- The check of the words, `g` the ball of `gK` in units of `2^-280`. -/
def smOK (n G : ℕ) (A B : List ℕ) (g : Mathri.Special.Ball.B) : Bool :=
  wordsOK 120 A (A.map (wz 120)) && wordsOK 120 B (B.map (wz 120)) && wordsOK 120 [G] [wz 120 G] &&
  decide (A.length ≤ 8) && decide (B.length ≤ 8) && decide (l1 (A.map (wz 120)) ≤ 2 ^ 121) &&
  decide (l1 (B.map (wz 120)) ≤ 2 ^ 121) &&
  decide (((wz 120 G * 2 ^ 160 - g.m).natAbs + g.r : ℕ) ≤ 2 ^ 230) &&
  decide (2 ^ 280 * 11 ≤ 100 * (g.m - g.r)) && decide (100 * (g.m + g.r) ≤ 2 ^ 280 * 12) &&
  decide (pabs (padd (rl A) (psmul (-1) (sA' n))) (1 / 4) ≤ 1 / 2 ^ 30) &&
  decide (pabs (padd (if n = 0 then rl B else (n : ℚ) :: rl B) (psmul (-1) (sC n))) (1 / 4) ≤ 1 / 2 ^ 30)

/-- The errors of `w`. -/
private theorem w_err {v L a b l A Bb M : ℝ} (hv : |v - (L * a + b)| ≤ 1 / 2 ^ 51 * M + 1 / 2 ^ 198)
    (hM : M = 3 * |l| + 3) (hL : |L - l| ≤ 1 / 2 ^ 31 * |l|) (ha : |a - A| ≤ 1 / 2 ^ 44) (hb : |b - Bb| ≤ 1 / 2 ^ 44)
    (hA : |A| ≤ 2) (hl : 4 / 5 ≤ |l|) : |v - (l * A + Bb)| ≤ 1 / 2 ^ 29 * |l| := by
  have e : v - (l * A + Bb) = (v - (L * a + b)) + ((L - l) * (a - A) + (L - l) * A + l * (a - A) + (b - Bb)) := by ring
  have h1 : |(L - l) * (a - A)| ≤ 1 / 2 ^ 31 * |l| * (1 / 2 ^ 44) := by
    rw [abs_mul]; exact mul_le_mul hL ha (abs_nonneg _) (by positivity)
  have h2 : |(L - l) * A| ≤ 1 / 2 ^ 31 * |l| * 2 := by
    rw [abs_mul]; exact mul_le_mul hL hA (abs_nonneg _) (by positivity)
  have h3 : |l * (a - A)| ≤ |l| * (1 / 2 ^ 44) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hv ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl))).trans ?_)
  subst hM
  norm_num at h1 h2 h3 hb ⊢
  linarith only [h1, h2, h3, hb, hl]

private theorem poly_ok (fma : Bool) {W : List ℕ} (hW : wordsOK 120 W (W.map (wz 120)) = true) (hl : W.length ≤ 8)
    (h1 : l1 (W.map (wz 120)) ≤ 2 ^ 121) {s : Binary64} {t : ℝ} (fs : Fin64 s) (hs : |val s| ≤ 1) (ht : |t| ≤ 1)
    (e : |val s - t| ≤ 1 / 2 ^ 52) :
    Fin64 (farP fma W s) ∧ |val (farP fma W s) - pvF (fls W) t| ≤ 1 / 2 ^ 44 ∧ |pvF (fls W) t| ≤ 2 := by
  obtain ⟨w1, -, w3⟩ := wordsOK_spec hW
  have hK : (0 : ℝ) < 2 ^ 120 := by positivity
  have hA : absF (fls W) ≤ 2 := by
    refine le_of_mul_le_mul_left ?_ hK
    rw [w3]
    have : (l1 (W.map (wz 120)) : ℝ) ≤ 2 ^ 121 := by exact_mod_cast h1
    exact this.trans (by norm_num)
  obtain ⟨fe, h⟩ := est_spec .nearest fma ht 3 (by norm_num) (pw3_ok fs hs ht e) (fls W) w1 (by simpa [fls] using hl)
    (hA.trans (by norm_num))
  refine ⟨fe, h.trans ?_, (abs_pvF_le ht _).trans hA⟩
  have : (4 : ℝ) ^ 3 * (1 / 2 ^ 998) ≤ 1 / 2 ^ 46 := by norm_num
  push_cast; linarith only [hA, this]

/-- `log x - gK` in binary64. -/
private theorem l_ok (fma : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 150 ≤ val x) (h1 : val x ≤ 1 / 2)
    {G : Binary64} (fG : Fin64 G) (hG : |val G - gK| ≤ 1 / 2 ^ 50) (g0 : 11 / 100 ≤ gK) (g1 : gK ≤ 12 / 100) :
    Fin64 (lg fma x - G) ∧ |val (lg fma x - G) - (Real.log (val x) - gK)| ≤ 1 / 2 ^ 31 * |Real.log (val x) - gK| ∧
      |Real.log (val x) - gK| ≤ 106 := by
  have hx0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  obtain ⟨s1, -, s3, -⟩ := size_ok hx0 h1 g0 g1
  obtain ⟨f, e⟩ := lg_spec fma fx h0 h1
  have hl : |Real.log (val x)| ≤ 105 := by
    have a := Real.log_le_log (by positivity) h0
    rw [one_div, Real.log_inv, Real.log_pow] at a
    have b := Real.log_two_lt_d9
    have c := Real.log_nonpos hx0.le (h1.trans (by norm_num))
    rw [abs_of_nonpos c]; push_cast at a; norm_num at b; linarith only [a, b]
  have k1 := abs_le_of_sub e
  have k2 := abs_le_of_sub hG
  rw [abs_of_pos (by linarith only [g0] : 0 < gK)] at k2
  have k3 : |val (lg fma x) - val G| ≤ |Real.log (val x)| * 2 + 1 := by
    refine (abs_sub _ _).trans ?_
    have := abs_nonneg (Real.log (val x))
    norm_num at k1 k2 ⊢; linarith only [k1, k2, g1, this]
  obtain ⟨f2, v2⟩ := sub_ok f fG (k3.trans (by norm_num; linarith only [hl]))
  have e2 := rn_err (val (lg fma x) - val G)
  rw [← v2] at e2
  refine ⟨f2, ?_, by rw [s3]; linarith only [hl, g1]⟩
  rw [s3] at s1 ⊢
  rw [show val (lg fma x - G) - (Real.log (val x) - gK) = (val (lg fma x - G) - (val (lg fma x) - val G)) +
    ((val (lg fma x) - Real.log (val x)) - (val G - gK)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add e2 (abs_sub _ _)).trans ?_)
  norm_num at e hG k3 ⊢
  linarith only [e, hG, k3, g0, g1, s1]

/-- The last step for `n > 0`, multiplied by `x^n`. -/
private theorem fin_err {X Z v w W A' C' l c K : ℝ} (hv : |Z * v - (c + X ^ 2 * w)| ≤ 1 / 2 ^ 45)
    (hw : |w - W| ≤ 1 / 2 ^ 29 * |l|) (hX : 0 < X) (h1 : X ≤ 1 / 2) (hl : X * |l| ≤ 1) (hl2 : |l| ≤ 106)
    {A Bb : ℝ} (hW : W = l * A + Bb) (hA : |A - A'| ≤ 1 / 2 ^ 30) (hC : |c + X ^ 2 * Bb - C'| ≤ 1 / 2 ^ 30)
    (hK : |Z * K - (X ^ 2 * (l * A') + C')| ≤ 1 / 2 ^ 50 * (|l| + 1)) (h2 : 1 / 2 ≤ Z * K) (hZ : 0 < Z) :
    |v - K| ≤ 1 / 2 ^ 27 * K := by
  have q : X ^ 2 * |l| ≤ 1 / 2 := by
    have := mul_le_mul h1 hl (by positivity) (by norm_num); rw [sq, mul_assoc]; linarith only [this]
  have a1 : |X ^ 2 * (w - W)| ≤ 1 / 2 ^ 30 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg X)]
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg X)
    norm_num at this ⊢; linarith only [this, q]
  have a2 : |X ^ 2 * (l * (A - A'))| ≤ 1 / 2 ^ 31 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg X), ← mul_assoc]
    refine (mul_le_mul q hA (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e : Z * (v - K) = (Z * v - (c + X ^ 2 * w)) + (X ^ 2 * (w - W) + (X ^ 2 * (l * (A - A')) +
      (c + X ^ 2 * Bb - C'))) - (Z * K - (X ^ 2 * (l * A') + C')) := by rw [hW]; ring
  have t : |Z * (v - K)| ≤ 1 / 2 ^ 28 := by
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hv ((abs_add_le _ _).trans
      (add_le_add a1 ((abs_add_le _ _).trans (add_le_add a2 hC)))))) hK).trans ?_)
    norm_num; linarith only [hl2]
  rw [abs_mul, abs_of_pos hZ] at t
  refine le_of_mul_le_mul_left ?_ hZ
  norm_num at t ⊢; linarith only [t, h2]

/-- The quotient. -/
private theorem q_ok {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 150 ≤ val x) (h1 : val x ≤ 1 / 2) :
    Fin64 ((ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) / x) ∧
      |val x * val ((ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) / x) - 1| ≤ 1 / 2 ^ 50 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at v1
  have hx0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have hb : |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) / val x| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_of_pos (by positivity)]
    refine (one_div_le_one_div_of_le (by positivity) h0).trans ?_
    rw [one_div_one_div, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have f := div_fin f1 fx hx0.ne' hb
  have e := rn_err (val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) / val x)
  rw [← div_val fx f, v1, abs_of_pos (by positivity : 0 < 1 / val x)] at e
  refine ⟨f, ?_⟩
  have h := mul_le_mul_of_nonneg_left e hx0.le
  rw [← abs_of_pos hx0, ← abs_mul, abs_of_pos hx0, mul_sub, mul_one_div_cancel hx0.ne', mul_add] at h
  rw [show val x * (1 / val x / 2 ^ 53) = 1 / 2 ^ 53 by field_simp] at h
  norm_num [-abs_mul] at h ⊢; linarith only [h, h1]

private theorem last1 {X q w v : ℝ} (hX : 0 < X) (h1 : X ≤ 1 / 2) (hq : |X * q - 1| ≤ 1 / 2 ^ 50) (hw : X * |w| ≤ 6) :
    |X * w| + |q| ≤ 8 / X ∧ (|v - (X * w + q)| ≤ 1 / 2 ^ 51 * (8 / X) + 1 / 2 ^ 198 →
      |X * v - (1 + X ^ 2 * w)| ≤ 1 / 2 ^ 45) := by
  have p := abs_le_of_sub hq
  rw [abs_mul, abs_of_pos hX, abs_one] at p
  constructor
  · rw [le_div_iff₀ hX, abs_mul, abs_of_pos hX]
    have := mul_le_mul_of_nonneg_right hw hX.le
    norm_num at p; linarith only [this, h1, p]
  · intro hv
    have a := mul_le_mul_of_nonneg_left hv hX.le
    rw [mul_add, show X * (1 / 2 ^ 51 * (8 / X)) = 8 / 2 ^ 51 by field_simp] at a
    rw [show X * v - (1 + X ^ 2 * w) = X * (v - (X * w + q)) + (X * q - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hX]
    norm_num [-abs_mul] at a hq ⊢; linarith only [a, hq, h1]

private theorem last2 {X q d w v : ℝ} (hX : 0 < X) (h1 : X ≤ 1 / 2) (hq : |X * q - 1| ≤ 1 / 2 ^ 50) (hw : X * |w| ≤ 6)
    (hd : |d - (q + q)| ≤ |q + q| / 2 ^ 53 + 1 / 2 ^ 200) :
    |d * q| + |w| ≤ 16 / X ^ 2 ∧ (|v - (d * q + w)| ≤ 1 / 2 ^ 51 * (16 / X ^ 2) + 1 / 2 ^ 198 →
      |X ^ 2 * v - (2 + X ^ 2 * w)| ≤ 1 / 2 ^ 45) := by
  have p := abs_le_of_sub hq
  rw [abs_one] at p
  have e1 : |X * d - 2 * (X * q)| ≤ 1 / 2 ^ 50 := by
    have a := mul_le_mul_of_nonneg_left hd hX.le
    rw [← abs_of_pos hX, ← abs_mul, abs_of_pos hX, show X * (d - (q + q)) = X * d - 2 * (X * q) by ring, mul_add,
      show X * (|q + q| / 2 ^ 53) = |X * q| * (2 / 2 ^ 53) by
        rw [abs_mul, abs_of_pos hX, ← two_mul, abs_mul, abs_two]; ring] at a
    norm_num [-abs_mul] at a p ⊢; linarith only [a, p, h1]
  have p2 := abs_le_of_sub e1
  rw [abs_mul 2, abs_two] at p2
  have p1 : |X * q| ≤ 2 := by norm_num [-abs_mul] at p ⊢; linarith only [p]
  have p3 : |X * d| ≤ 5 := by norm_num [-abs_mul] at p2 ⊢; linarith only [p2, p1]
  have hX2 : 0 < X ^ 2 := by positivity
  constructor
  · rw [le_div_iff₀ hX2, add_mul]
    have a : |d * q| * X ^ 2 ≤ 5 * 2 := by
      rw [show |d * q| * X ^ 2 = |X * d| * |X * q| by
        nth_rewrite 1 [← abs_of_pos hX2]; rw [← abs_mul, ← abs_mul]; congr 1; ring]
      exact mul_le_mul p3 p1 (abs_nonneg _) (by norm_num)
    have b := mul_le_mul_of_nonneg_right hw hX.le
    rw [show |w| * X ^ 2 = X * |w| * X by ring]
    linarith only [a, b, h1]
  · intro hv
    have a := mul_le_mul_of_nonneg_left hv hX2.le
    rw [mul_add, show X ^ 2 * (1 / 2 ^ 51 * (16 / X ^ 2)) = 16 / 2 ^ 51 by field_simp] at a
    have x2 : X ^ 2 ≤ 1 := by have := pow_le_pow_left₀ hX.le h1 2; norm_num at this; linarith only [this]
    have e2 : |(X * d - 2 * (X * q)) * (X * q)| ≤ 1 / 2 ^ 50 * 2 := by
      rw [abs_mul]; exact mul_le_mul e1 p1 (abs_nonneg _) (by positivity)
    have e3 : |(X * q - 1) * (X * q + 1)| ≤ 1 / 2 ^ 50 * 3 := by
      rw [abs_mul]
      refine mul_le_mul hq ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      rw [abs_one]; linarith only [p1]
    rw [show X ^ 2 * v - (2 + X ^ 2 * w) = X ^ 2 * (v - (d * q + w)) + ((X * d - 2 * (X * q)) * (X * q) +
      2 * ((X * q - 1) * (X * q + 1))) by ring]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
    rw [abs_mul (X ^ 2), abs_of_pos hX2, abs_mul 2, abs_two]
    norm_num [-abs_mul] at a e2 e3 ⊢; linarith only [a, e2, e3, x2]

private theorem sub_form {a b : ℝ} (h : |a + ((-1 : ℚ) : ℝ) * b| ≤ ((1 / 2 ^ 30 : ℚ) : ℝ)) : |a - b| ≤ 1 / 2 ^ 30 := by
  push_cast at h
  rwa [neg_one_mul, ← sub_eq_add_neg] at h

private theorem gK_bounds {g : Mathri.Special.Ball.B} (hg : Mathri.Special.Ball.In 280 g gK)
    (g0 : 2 ^ 280 * 11 ≤ 100 * (g.m - g.r)) (g1 : 100 * (g.m + g.r) ≤ 2 ^ 280 * 12) : 11 / 100 ≤ gK ∧ gK ≤ 12 / 100 := by
  constructor
  · have a := (abs_le.1 hg).1
    have b := (Int.cast_le (R := ℝ)).2 g0
    push_cast at b
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 280)
    linarith only [a, b]
  · have a := (abs_le.1 hg).2
    have b := (Int.cast_le (R := ℝ)).2 g1
    push_cast at b
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 280)
    linarith only [a, b]

/-- The size of `K_n` below `1/2`. -/
theorem sm_size {n G : ℕ} {A B : List ℕ} {g : Mathri.Special.Ball.B} (h : smOK n G A B g = true)
    (hg : Mathri.Special.Ball.In 280 g gK) (hn : n ≤ 2) {x : ℝ} (h0 : 1 / 2 ^ 150 ≤ x) (h1 : x ≤ 1 / 2) :
    1 / 2 ≤ kR n x ∧ kR n x ≤ 2 ^ 304 := by
  simp only [smOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, g0⟩, g1⟩, -⟩, -⟩ := h
  obtain ⟨g0', g1'⟩ := gK_bounds hg g0 g1
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h0
  obtain ⟨z1, -, -, z4, z5, z6, z7, z8⟩ := size_ok hx h1 g0' g1'
  have k01 : kR 0 x ≤ kR 1 x := by
    rw [kR_eq_lap, kR_eq_lap, lapK_one hx]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (lapK_nonneg hx 1)) (Real.exp_pos _).le
  have i1 : 1 / x ≤ 2 ^ 150 := (one_div_le_one_div_of_le (by positivity) h0).trans (le_of_eq (one_div_one_div _))
  have i2 : 1 / x ^ 2 ≤ 2 ^ 300 := by
    have := mul_le_mul i1 i1 (by positivity) (by positivity)
    rw [← pow_add] at this
    refine le_trans (le_of_eq ?_) this
    field_simp
  have u1 : kR 1 x ≤ 1 / x := by rw [le_div_iff₀ hx, mul_comm]; exact z6
  have t0 : (2 : ℝ) ^ 150 ≤ 2 ^ 304 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have t1 : (2 : ℝ) ^ 304 = 16 * 2 ^ 300 := by rw [show 304 = 300 + 4 from rfl, pow_add]; norm_num
  interval_cases n
  · exact ⟨by linarith only [z1, z4], (k01.trans (u1.trans i1)).trans t0⟩
  · refine ⟨?_, (u1.trans i1).trans t0⟩
    have k1 : 0 ≤ kR 1 x := (kR_zero_nonneg x).trans k01
    exact z5.trans (mul_le_of_le_one_left k1 (h1.trans (by norm_num)))
  · have x2 : 0 < x ^ 2 := by positivity
    have x3 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le (h1.trans (by norm_num))
    have k2 : 0 ≤ kR 2 x := by
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos x2.le (not_le.1 hc).le; linarith only [this, z7]
    refine ⟨by linarith only [z7, mul_le_of_le_one_left k2 x3], ?_⟩
    have : kR 2 x ≤ 5 / 2 * (1 / x ^ 2) := by rw [mul_one_div, le_div_iff₀ x2, mul_comm]; exact z8
    rw [t1]
    generalize (2 : ℝ) ^ 300 = q at *
    have q0 : 0 < 1 / x ^ 2 := by positivity
    linarith only [this, i2, q0]

/-- **Below `1/2`.** -/
theorem sm_spec {n G : ℕ} {A B : List ℕ} {g : Mathri.Special.Ball.B} (h : smOK n G A B g = true) (hg : Mathri.Special.Ball.In 280 g gK) (hn : n ≤ 2)
    (fma : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 150 ≤ val x) (h1 : val x ≤ 1 / 2) :
    Rl (smV fma n G A B x) (kR n (val x)) (1 / 2 ^ 27) := by
  simp only [smOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hG⟩, lA⟩, lB⟩, nA⟩, nB⟩, eG⟩, g0⟩, g1⟩, pA⟩, pB⟩ := h
  have hx0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  -- the constant
  obtain ⟨g0', g1'⟩ := gK_bounds hg g0 g1
  obtain ⟨wG, wG2, -⟩ := wordsOK_spec hG
  have fG : Fin64 (ExecFloat.Binary.ofNatBits G : Binary64) := wG _ (by simp [fls])
  have vG : |val (ExecFloat.Binary.ofNatBits G : Binary64) - gK| ≤ 1 / 2 ^ 50 := by
    have a := wG2 0
    simp only [fls, pvF, ev, List.map_cons, List.map_nil, List.foldr_cons, zero_mul, add_zero] at a
    have b := (Nat.cast_le (α := ℝ)).2 eG
    rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs] at b
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at b
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 280)
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 280), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 280),
      show (2 : ℝ) ^ 280 * (val (ExecFloat.Binary.ofNatBits G : Binary64) - gK) =
        ((wz 120 G : ℤ) * 2 ^ 160 - g.m) - (2 ^ 280 * gK - g.m) by rw [← a]; ring]
    refine (abs_sub _ _).trans ((add_le_add le_rfl hg).trans (b.trans ?_))
    norm_num
  obtain ⟨z1, z2, -, z4, z5, -, z7, -⟩ := size_ok hx0 h1 g0' g1'
  obtain ⟨fL, eL, l2⟩ := l_ok fma fx h0 h1 fG vG g0' g1'
  -- the square
  have t0 : 0 ≤ val x ^ 2 := sq_nonneg _
  have t1 : val x ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hx0.le h1 2; norm_num at this ⊢; exact this
  have ht : |val x ^ 2| ≤ 1 := by rw [abs_of_nonneg t0]; linarith only [t1]
  obtain ⟨fs, vs⟩ := mul_ok fx fx (by rw [← sq]; exact ht.trans (by norm_num))
  have es : |val (x * x) - val x ^ 2| ≤ 1 / 2 ^ 52 := by
    have := rn_err (val x * val x)
    rw [← vs, ← sq, abs_of_nonneg t0] at this
    norm_num at this ⊢; linarith only [this, t1]
  have hs1 : |val (x * x)| ≤ 1 := by
    have := abs_le_of_sub es; rw [abs_of_nonneg t0] at this; norm_num at this; linarith only [this, t1]
  -- the polynomials
  obtain ⟨fa, ea, ba⟩ := poly_ok fma hA lA nA fs hs1 ht es
  obtain ⟨fb, eb, bb⟩ := poly_ok fma hB lB nB fs hs1 ht es
  have small := small_ok hx0 h1 hn
  have sq4 : |val x ^ 2| ≤ ((1 / 4 : ℚ) : ℝ) := by rw [abs_of_nonneg t0]; push_cast; exact t1
  have dA := (abs_pv_le sq4 _).trans ((Rat.cast_le (K := ℝ)).2 pA)
  have dC := (abs_pv_le sq4 _).trans ((Rat.cast_le (K := ℝ)).2 pB)
  rw [pv_padd, pv_psmul, rl_pv hA] at dA
  rw [pv_padd, pv_psmul] at dC
  set l := Real.log (val x) - gK
  set t := val x ^ 2
  set pa := pvF (fls A) t
  set pb := pvF (fls B) t
  -- `w`
  have M1 : |val (lg fma x - ExecFloat.Binary.ofNatBits G) * val (farP fma A (x * x))| + |val (farP fma B (x * x))| ≤
      3 * |l| + 3 := by
    have a1 := abs_le_of_sub eL
    have a2 := abs_le_of_sub ea
    have a3 := abs_le_of_sub eb
    rw [abs_mul]
    have a4 := mul_le_mul a1 (a2.trans (add_le_add ba le_rfl)) (abs_nonneg _) (by positivity)
    norm_num at a3 a4 ⊢; linarith only [a3, a4, bb, z1]
  obtain ⟨fw, ew⟩ := ma_ok fma fL fa fb M1 (by
    have : (321 : ℝ) ≤ 2 ^ 900 := by norm_num
    linarith only [l2, this])
  have hw := w_err ew rfl eL ea eb ba z1
  set w := maM .nearest fma (lg fma x - ExecFloat.Binary.ofNatBits G) (farP fma A (x * x)) (farP fma B (x * x))
  have dA' : |pa - pv (sA' n) t| ≤ 1 / 2 ^ 30 := sub_form dA
  by_cases n0 : n = 0
  · subst n0
    have e : smV fma 0 G A B x = w := by simp only [smV, ite_true]; rfl
    rw [e]
    refine ⟨fw, ?_⟩
    simp only [ite_true, pow_zero, one_mul] at small dC
    rw [rl_pv hB] at dC
    have dC' : |pb - pv (sC 0) t| ≤ 1 / 2 ^ 30 := sub_form dC
    have a2 : |l * (pa - pv (sA' 0) t)| ≤ |l| * (1 / 2 ^ 30) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left dA' (abs_nonneg _)
    rw [show val w - kR 0 (val x) = (val w - (l * pa + pb)) + (l * (pa - pv (sA' 0) t) + (pb - pv (sC 0) t)) -
      (kR 0 (val x) - (l * pv (sA' 0) t + pv (sC 0) t)) by ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hw ((abs_add_le _ _).trans
      (add_le_add a2 dC')))) small).trans ?_)
    norm_num; linarith only [z1, z4]
  · have hn1 : ((n : ℕ) : ℝ) = 1 ∨ ((n : ℕ) : ℝ) = 2 := by
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> norm_num
    simp only [n0, ite_false] at small dC
    rw [pv_cons, rl_pv hB, Rat.cast_natCast] at dC
    have dC' : |(n : ℝ) + t * pb - pv (sC n) t| ≤ 1 / 2 ^ 30 := sub_form dC
    -- the size of `w`
    have hwb : |val w| ≤ 6 * |l| := by
      have a1 := abs_le_of_sub hw
      have a2 : |l * pa + pb| ≤ |l| * 2 + 2 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ bb)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ba (abs_nonneg _)
      norm_num at a1; linarith only [a1, a2, z1]
    have hxw : val x * |val w| ≤ 6 := by
      have := mul_le_mul_of_nonneg_left hwb hx0.le; linarith only [this, z2]
    obtain ⟨fq, eq⟩ := q_ok fx h0 h1
    set q := (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) / x
    have big : 1 / val x ≤ 2 ^ 150 := by
      refine (one_div_le_one_div_of_le (by positivity) h0).trans (le_of_eq (by rw [one_div_one_div]))
    have fin : ∀ {v : Binary64}, Fin64 v → |val x ^ n * val v - (n + val x ^ 2 * val w)| ≤ 1 / 2 ^ 45 →
        1 / 2 ≤ val x ^ n * kR n (val x) → Rl v (kR n (val x)) (1 / 2 ^ 27) := fun {v} fv ev hk =>
      ⟨fv, fin_err ev hw hx0 h1 z2 l2 rfl dA' dC' small hk (by positivity)⟩
    have x9 : (2 : ℝ) ^ 154 ≤ 2 ^ 900 ∧ (16 : ℝ) * (2 ^ 150) ^ 2 ≤ 2 ^ 900 := by constructor <;> norm_num
    by_cases n1 : n = 1
    · subst n1
      have e : smV fma 1 G A B x = maM .nearest fma x w q := by simp only [smV, one_ne_zero, ite_false, ite_true]; rfl
      rw [e]
      have m1 := (last1 (v := 0) hx0 h1 eq hxw).1
      obtain ⟨fv, ev⟩ := ma_ok fma fx fw fq m1 (by
        rw [show 8 / val x = 8 * (1 / val x) by ring]; refine le_trans ?_ x9.1; norm_num at big ⊢; linarith only [big])
      refine fin fv ?_ (by rw [pow_one]; exact z5)
      rw [pow_one, Nat.cast_one]
      exact (last1 hx0 h1 eq hxw).2 ev
    · have n2 : n = 2 := by omega
      subst n2
      have e : smV fma 2 G A B x = maM .nearest fma (q + q) q w := by
        simp only [smV, two_ne_zero, ite_false, OfNat.ofNat_ne_one]; rfl
      rw [e]
      have q1 : |val q| ≤ 2 ^ 152 := by
        have a := abs_le_of_sub eq
        rw [abs_mul, abs_of_pos hx0, abs_one] at a
        have b : |val q| ≤ 2 / val x := by
          rw [le_div_iff₀ hx0]; norm_num at a ⊢; linarith only [a]
        refine b.trans ?_
        rw [show 2 / val x = 2 * (1 / val x) by ring]; norm_num at big ⊢; linarith only [big]
      have q2 : |val q + val q| ≤ 2 ^ (1023 : ℤ) := by
        refine ((abs_add_le _ _).trans (add_le_add q1 q1)).trans ?_
        rw [← two_mul, ← pow_succ', ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have fd := add_fin fq fq q2
      have ed := rn_err (val q + val q)
      rw [← add_val fd] at ed
      have m1 := (last2 (v := 0) hx0 h1 eq hxw ed).1
      obtain ⟨fv, ev⟩ := ma_ok fma fd fq fw m1 (by
        rw [show 16 / val x ^ 2 = 16 * (1 / val x) ^ 2 by ring]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) big 2) (by norm_num)).trans x9.2)
      refine fin fv ?_ (by linarith only [z7])
      rw [Nat.cast_ofNat]
      exact (last2 hx0 h1 eq hxw ed).2 ev

end Mathri.Special.BesselK.F32
