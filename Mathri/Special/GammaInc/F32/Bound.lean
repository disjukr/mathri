/-
**`gamma_pf` and `gamma_qf` within an ulp** (`fn_spec`): the program of `Mathri.Special.GammaInc.F32.Fn` on each of its paths, and its ends.
-/
module

public import Mathri.Special.GammaInc.F32.Fn
import Mathri.Special.GammaInc.F32.Run
public import Mathri.Special.GammaInc.F32.Kern
import Mathri.Special.GammaInc.F32.Low8
import Mathri.Special.GammaInc.F32.Shift
import Mathri.Special.GammaInc.F32.Small
import Mathri.Special.GammaInc.F32.Big
import Mathri.Special.GammaInc.F32.Far
import Mathri.Special.GammaInc.Low
import Mathri.F32.InTiny
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F64.Bits

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics Data
open Mathri.Special.Beta (Pos32 Zero32 Neg32)

/-- Within an ulp of the function. -/
private def Good (c : Bool) (a x : ℝ) (r : Binary32) : Prop :=
  F32.Fin32 r ∧ |F32.val r - pqR c a x| ≤ 2 ^ (0 : ℤ) * F32.ulp (pqR c a x)

private theorem one64 : Fin64 (cN 1) ∧ val (cN 1) = 1 := by
  obtain ⟨f, v⟩ := cN_spec (n := 1) (by norm_num); exact ⟨f, by rw [v]; norm_num⟩

private theorem zero_spec : F32.Fin32 F32.zero32 ∧ F32.val F32.zero32 = 0 := by
  obtain ⟨f, v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by change F32.val (ExecFloat.Binary.ofNatBits 0) = 0; rw [v]; norm_num⟩

private theorem ulp_min (v : ℝ) : 1 / 2 ^ 149 ≤ F32.ulp v := by
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
  rw [hu, show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) hc

/-- A value from an approximation of `P`. -/
private theorem out_P {c : Bool} {a x e : ℝ} {k : ℕ} {S : Binary64} (h : Rt e k S (igamma a x)) (hk : k ≤ 3) (he : e ≤ 1 / 2 ^ 26)
    (h1 : igamma a x ≤ 1) (h2 : c = true → e * igamma a x ≤ (1 / 2 ^ 26 - 1 / 2 ^ 45) * igammac a x) : Good c a x (rndF (outF c false S)) := by
  cases c
  · exact rt_rnd h he hk h1
  · exact rt_rnd_sub one64 h hk h1 (h2 rfl)

/-- And of `Q`. -/
private theorem out_Q {c : Bool} {a x e : ℝ} {k : ℕ} {S : Binary64} (h : Rt e k S (igammac a x)) (hk : k ≤ 3) (he : e ≤ 1 / 2 ^ 26)
    (h1 : igammac a x ≤ 1) (h2 : c = false → e * igammac a x ≤ (1 / 2 ^ 26 - 1 / 2 ^ 45) * igamma a x) : Good c a x (rndF (outF c true S)) := by
  have e1 : igamma a x = 1 - igammac a x := by unfold igammac; ring
  cases c
  · have h3 := h2 rfl
    rw [e1] at h3
    have := rt_rnd_sub one64 h hk h1 h3
    rw [← e1] at this
    exact this
  · exact rt_rnd h he hk h1

private theorem near0 {v : ℝ} (h0 : 0 ≤ v) (h : v ≤ 1 / 2 ^ 150) :
    (F32.Fin32 F32.zero32 ∧ |F32.val F32.zero32 - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v) ∧
      F32.Fin32 one32 ∧ |F32.val one32 - (1 - v)| ≤ 2 ^ (0 : ℤ) * F32.ulp (1 - v) := by
  have u1 := ulp_min v
  have u2 := ulp_min (1 - v)
  have t : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 149 := by norm_num
  obtain ⟨f0, v0⟩ := zero_spec
  obtain ⟨f1, v1⟩ := F32.one32_spec
  refine ⟨⟨f0, ?_⟩, f1, ?_⟩
  · rw [v0, zero_sub, abs_neg, abs_of_nonneg h0, zpow_zero, one_mul]; linarith only [h, t, u1]
  · unfold one32
    rw [v1, sub_sub_cancel, abs_of_nonneg h0, zpow_zero, one_mul]; linarith only [h, t, u2]

private theorem at_P0 {c : Bool} {a x : ℝ} (h0 : 0 ≤ igamma a x) (h : igamma a x ≤ 1 / 2 ^ 150) : Good c a x (atP0 c) := by
  cases c
  · exact (near0 h0 h).1
  · exact (near0 h0 h).2

private theorem at_P1 {c : Bool} {a x : ℝ} (h0 : 0 ≤ igammac a x) (h : igammac a x ≤ 1 / 2 ^ 150) : Good c a x (atP1 c) := by
  have e1 : 1 - igammac a x = igamma a x := by unfold igammac; ring
  cases c
  · have := (near0 h0 h).2; rw [e1] at this; exact this
  · exact (near0 h0 h).1

/-- `P` and `Q` at `x = a ≥ 8`. -/
private theorem at_mean {A : Binary64} (fA : Fin64 A) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128) :
    igamma (val A) (val A) ≤ 3 / 4 ∧ igammac (val A) (val A) ≤ 3 / 4 := by
  have a0 : 0 < val A := by linarith only [a8]
  have Z : Ab 3 (cN 0) 0 |(0 : ℝ)| := by have := cN_nr (n := 0) (by norm_num) 3; rw [Nat.cast_zero] at this; rwa [abs_zero]
  have S := (sF_near fA a8 aM Z (by rw [abs_zero]; norm_num)).2.1
  have p1 : phi 1 = 0 := by unfold phi; rw [Real.log_one]; ring
  have c1 : cw 1 = 0 := by unfold cw; norm_num
  have T1 := temme_right a8 le_rfl (by norm_num : (1 : ℝ) ≤ 2)
  have T2 := temme_left a8 (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl
  have E0 := ee_pos a0 1
  have E1 : ee (val A) 1 ≤ 1 / 6 := by
    unfold ee
    rw [p1, mul_zero, neg_zero, Real.exp_zero]
    refine one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le ?_)
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le a0.le
    linarith only [this, a8]
  have ef : erfc √(val A * phi 1) = 1 := by rw [p1, mul_zero, Real.sqrt_zero]; unfold erfc; rw [erf_zero]; ring
  have es : |ee (val A) 1 * ss (val A) 1| ≤ 1 / 10 := by
    unfold ss
    rw [c1, abs_mul, abs_of_pos E0]
    exact (mul_le_mul E1 S (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [ef, mul_one] at T1 T2
  have b := abs_le.1 es
  have u1 := igammac_le_one a0 a0.le
  have u2 := igamma_le_one a0 a0.le
  have t1 := (abs_le.1 T1).1
  have t2 := (abs_le.1 T2).1
  norm_num at t1 t2
  constructor <;> linarith only [b.1, b.2, u1, u2, t1, t2]

/-- A doubled value is exact. -/
private theorem dbl_lt {X A : Binary64} (fX : Fin64 X) (fA : Fin64 A) (h : |val X| ≤ 2 ^ 128) :
    Fin64 (X + X) ∧ (X + X < A ↔ 2 * val X < val A) := by
  have f := add_fin fX fX (by
    rw [← two_mul, abs_mul, abs_two]; exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num))
  refine ⟨f, ?_⟩
  obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fX
  rw [lt_iff f fA, add_val f, ← two_mul, roundAt_of_onGrid ⟨m, e + 1, by rw [hv, zpow_add₀ (by norm_num)]; ring, hm, by omega⟩]

/-- The sign of the rounded `x - a`. -/
private theorem sgn {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a0 : 0 < val A) (aM : val A ≤ 2 ^ 128) (xp : 0 < val X)
    (xM : val X ≤ 2 ^ 128) (hd : val X = val A ∨ 1 / 2 ^ 200 ≤ |val X - val A|) : X - A < cN 0 ↔ val X < val A := by
  obtain ⟨f0, v0⟩ := cN_spec (n := 0) (by norm_num)
  have dM : |val X - val A| ≤ 2 ^ 130 := by rw [abs_le]; constructor <;> linarith only [aM, xM, a0, xp]
  have fD := sub_fin fX fA (dM.trans (by norm_num))
  rw [lt_iff fD f0, v0, Nat.cast_zero, sub_val fD]
  have r := rn64 (val X - val A)
  have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 200) := by
    rw [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num, div_mul_div_comm, one_mul, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rcases hd with hd | hd
  · rw [hd, sub_self, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))]; simp
  · have p2 : (0 : ℝ) < 1 / 2 ^ 200 := by positivity
    generalize (1 : ℝ) / 2 ^ 1000 = z1 at *
    generalize (1 : ℝ) / 2 ^ 200 = z2 at *
    generalize Model.roundAt fmt (val X - val A) = y at *
    obtain ⟨r1, r2⟩ := abs_le.1 r
    norm_num at r1 r2 z
    rcases lt_or_ge (val X) (val A) with h | h
    · rw [abs_of_neg (by linarith only [h])] at r1 r2 hd
      exact ⟨fun _ => h, fun _ => by linarith only [r1, r2, hd, z, p2]⟩
    · rw [abs_of_nonneg (by linarith only [h])] at r1 r2 hd
      exact ⟨fun h' => absurd h' (by linarith only [r1, r2, hd, z, p2]), fun h' => absurd h' (not_lt.2 h)⟩

/-- `a ≥ 8`. -/
private theorem big_ok {K : Ker} (hK : KerOK K) (c : Bool) {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a8 : 8 ≤ val A)
    (aM : val A ≤ 2 ^ 128) (x0 : 1 / 2 ^ 150 ≤ val X) (xM : val X ≤ 2 ^ 128) (hd : val X = val A ∨ 1 / 2 ^ 200 ≤ |val X - val A|) :
    Good c (val A) (val X) (kerF K c A X) := by
  have a0 : 0 < val A := by linarith only [a8]
  have xp : 0 < val X := lt_of_lt_of_le (by positivity) x0
  obtain ⟨m1, m2⟩ := at_mean fA a8 aM
  obtain ⟨f15, v15⟩ := v150
  obtain ⟨-, g2, g3⟩ := gOK a8
  have P0 := igamma_nonneg a0 xp.le
  have Q0 := (igammac_pos a0 xp.le).le
  have e1 : igammac (val A) (val X) = 1 - igamma (val A) (val X) := rfl
  have hD := sgn fA fX a0 aM xp xM hd
  have lx : ∀ {E : Binary64}, Nr 16384 E (val A * phi (val X / val A)) → c64 w150 < E → 129 ≤ val A * phi (val X / val A) := fun {E} hE h => by
    rw [lt_iff f15 hE.1, v15] at h
    have h2 := (abs_le.1 hE.2.2).2
    norm_num at h2; linarith only [h, h2]
  have xl : val A * (val X / val A) = val X := by field_simp
  have satur : 129 ≤ val A * phi (val X / val A) → Good c (val A) (val X) (if X - A < cN 0 then atP0 c else atP1 c) := fun h => by
    split_ifs with s <;> rw [hD] at s
    · have := P_far a8 (by positivity) ((div_lt_one a0).2 s) h g3
      rw [xl] at this
      exact at_P0 P0 (this.trans (by norm_num))
    · have hne : val X ≠ val A := fun h' => by
        rw [h', div_self a0.ne'] at h; unfold phi at h; rw [Real.log_one] at h; norm_num at h
      have := Q_far a8 ((one_lt_div a0).2 (lt_of_le_of_ne (not_lt.1 s) hne.symm)) h g3
      rw [xl] at this
      exact at_P1 Q0 (this.trans (by norm_num))
  have PP : ∀ {e : ℝ} {k : ℕ} {S : Binary64}, e ≤ 49 / 10 ^ 10 → k ≤ 3 → val X ≤ val A → Rt e k S (igamma (val A) (val X)) →
      Good c (val A) (val X) (rndF (outF c false S)) := fun {e k S} he hk hxa h => by
    have p := (igamma_mono a0 xp hxa).trans m1
    have q := mul_le_mul_of_nonneg_right he P0
    refine out_P h hk (he.trans (by norm_num)) (p.trans (by norm_num)) fun _ => ?_
    rw [e1]; norm_num at q ⊢; linarith only [p, q]
  have QQ : ∀ {e : ℝ} {k : ℕ} {S : Binary64}, e ≤ 49 / 10 ^ 10 → k ≤ 3 → val A ≤ val X → Rt e k S (igammac (val A) (val X)) →
      Good c (val A) (val X) (rndF (outF c true S)) := fun {e k S} he hk hxa h => by
    have p := (igammac_anti a0 a0 hxa).trans m2
    have q := mul_le_mul_of_nonneg_right he Q0
    refine out_Q h hk (he.trans (by norm_num)) (p.trans (by norm_num)) fun _ => ?_
    rw [show igamma (val A) (val X) = 1 - igammac (val A) (val X) by rw [e1]; ring]; norm_num at q ⊢; linarith only [p, q]
  -- the range of `x`
  obtain ⟨f8, v8⟩ := cN_spec (n := 8) (by norm_num)
  obtain ⟨f4, v4⟩ := cN_spec (n := 4) (by norm_num)
  obtain ⟨f1, v1⟩ := one64
  have n8 : ¬ A < cN 8 := by rw [lt_iff fA f8, v8]; norm_num; exact a8
  have n4 : ¬ A < cN 4 := by rw [lt_iff fA f4, v4]; norm_num; linarith only [a8]
  have n1 : ¬ A < cN 1 := by rw [lt_iff fA f1, v1]; linarith only [a8]
  have x2 := dbl_lt fX fA (by rw [abs_of_pos xp]; exact xM)
  have a2 := dbl_lt fA fX (by rw [abs_of_pos a0]; exact aM)
  have far : (2 * val X ≤ val A ∨ 2 * val A ≤ val X) → Good c (val A) (val X) (farF K c A X (X - A)) := fun h => by
    have hE := fe_near hK fA fX a8 aM x0 xM h
    unfold farF feF dsF
    simp only [ite_eq_right n8, ite_eq_right n4]
    by_cases h15 : c64 w150 < X - A - A * K.lg.run (X / A)
    · rw [ite_eq_left h15]; exact satur (lx (hE.mono (by norm_num) le_rfl) h15)
    · rw [ite_eq_right h15]
      rw [lt_iff f15 hE.1, v15, not_lt] at h15
      by_cases s : X < A
      · rw [ite_eq_left s]
        rw [lt_iff fX fA] at s
        exact PP le_rfl (by norm_num) s.le (farP_ok hK fA fX a8 x0 (h.resolve_right (by linarith only [s, a0])) hE h15)
      · rw [ite_eq_right s]
        rw [lt_iff fX fA, not_lt] at s
        exact QQ le_rfl (by norm_num) s (farQ_ok hK fA fX a8 (h.resolve_left (by linarith only [s, a0])) hE h15)
  have sm : ¬ (if c then isSmall A X else false) = true := by
    unfold isSmall
    rw [ite_eq_right n1]
    cases c <;> simp [lt_iff f4 f4]
  have nr : nearF A X < (if X < A then A else X) ↔ 2 * val X < val A ∨ 2 * val A < val X := by
    unfold nearF
    rw [ite_eq_right n8]
    by_cases s : X < A
    · simp only [ite_eq_left s]
      rw [lt_iff fX fA] at s
      rw [x2.2]; exact ⟨Or.inl, fun h => h.resolve_right (by linarith only [s, a0])⟩
    · simp only [ite_eq_right s]
      rw [lt_iff fX fA, not_lt] at s
      rw [a2.2]; exact ⟨Or.inr, fun h => h.resolve_left (by linarith only [s, a0])⟩
  unfold kerF
  by_cases c0 : nearF A X < (if X < A then A else X)
  · rw [ite_eq_left c0, ite_eq_right sm]
    rw [nr] at c0
    exact far (c0.imp le_of_lt le_of_lt)
  · rw [ite_eq_right c0]
    rw [nr, not_or, not_lt, not_lt] at c0
    obtain ⟨c1, c2⟩ := c0
    have h1 : val A / 2 ≤ val X := by linarith only [c1]
    obtain ⟨hE, -⟩ := e_near fA fX a8 aM h1 c2 hd
    unfold midF
    dsimp only
    by_cases h15 : c64 w150 < eF A (X - A) ((X - A) / (X + A))
    · rw [ite_eq_left h15]; exact satur (lx hE h15)
    · rw [ite_eq_right h15]
      rw [lt_iff f15 hE.1, v15, not_lt] at h15
      by_cases s : X - A < cN 0
      · rw [ite_eq_left s]
        rw [hD] at s
        exact PP (by norm_num) (by norm_num) s.le (tem_ok hK fA fX a8 aM h1 c2 hd false s.le h15)
      · rw [ite_eq_right s]
        rw [hD, not_lt] at s
        exact QQ (by norm_num) (by norm_num) s (tem_ok hK fA fX a8 aM h1 c2 hd true s h15)

/-- Where `E` is large, `a < 8`. -/
private theorem sat_lo {A X E : Binary64} (c : Bool) (a0 : 0 < val A) (a8 : val A < 8) (x0 : 1 / 2 ^ 150 ≤ val X) (fE : Fin64 E)
    (hE : |val E - shE (val A) (val X)| ≤ 12 * (val X + 1000) / 2 ^ 52) (hD : X - A < cN 0 ↔ val X < val A) (h : c64 w150 < E) :
    Good c (val A) (val X) (if X - A < cN 0 then atP0 c else atP1 c) := by
  have xp : 0 < val X := lt_of_lt_of_le (by positivity) x0
  obtain ⟨f15, v15⟩ := v150
  rw [lt_iff f15 fE, v15] at h
  have h2 : 149 ≤ shE (val A) (val X) := by
    have k1 := (abs_le.1 hE).2
    have k2 := shE_x a0 a8 xp
    norm_num at k1
    rcases le_or_gt (val X) 1000 with g | g <;> linarith only [k1, k2, h, g]
  split_ifs with s <;> rw [hD] at s
  · exact at_P0 (igamma_nonneg a0 xp.le) (P_sh a0 a8 x0 s h2)
  · exact at_P1 (igammac_pos a0 xp.le).le (Q_sh a0 a8 (not_lt.1 s) h2)

/-- `a < 8`. -/
private theorem low_ok {K : Ker} (hK : KerOK K) (c : Bool) {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a0' : 1 / 2 ^ 150 ≤ val A)
    (a8 : val A < 8) (x0 : 1 / 2 ^ 150 ≤ val X) (xM : val X ≤ 2 ^ 128) (hd : val X = val A ∨ 1 / 2 ^ 200 ≤ |val X - val A|)
    (hl : A < cN 8) : Good c (val A) (val X) (kerF K c A X) := by
  have a0 : 0 < val A := lt_of_lt_of_le (by positivity) a0'
  have xp : 0 < val X := lt_of_lt_of_le (by positivity) x0
  obtain ⟨f0, v0⟩ := cN_spec (n := 0) (by norm_num)
  obtain ⟨f4, v4⟩ := cN_spec (n := 4) (by norm_num)
  obtain ⟨f1, v1⟩ := one64
  obtain ⟨f15, v15⟩ := v150
  have P0 := igamma_nonneg a0 xp.le
  have P1 := igamma_le_one a0 xp.le
  have Q0 := (igammac_pos a0 xp.le).le
  have Q1 := igammac_le_one a0 xp.le
  have e1 : igammac (val A) (val X) = 1 - igamma (val A) (val X) := rfl
  have l4 : A < cN 4 ↔ val A < 4 := by rw [lt_iff fA f4, v4]; norm_num
  have l1 : A < cN 1 ↔ val A < 1 := by rw [lt_iff fA f1, v1]
  have lX : X < (if A < cN 4 then cN 4 else A) ↔ (val A < 4 ∧ val X < 4 ∨ 4 ≤ val A ∧ val X < val A) := by
    by_cases h : A < cN 4
    · rw [ite_eq_left h, lt_iff fX f4, v4]; rw [l4] at h
      exact ⟨fun h' => Or.inl ⟨h, by exact_mod_cast h'⟩, fun h' => by
        rcases h' with h' | h'
        · exact_mod_cast h'.2
        · exact absurd h (not_lt.2 h'.1)⟩
    · rw [ite_eq_right h, lt_iff fX fA]; rw [l4, not_lt] at h
      exact ⟨fun h' => Or.inr ⟨h, h'⟩, fun h' => by
        rcases h' with h' | h'
        · exact absurd h'.1 (not_lt.2 h)
        · exact h'.2⟩
  have nr : nearF A X < (if X < A then A else X) := by
    unfold nearF
    rw [ite_eq_left hl]
    split_ifs
    · rw [lt_iff f0 fA, v0, Nat.cast_zero]; exact a0
    · rw [lt_iff f0 fX, v0, Nat.cast_zero]; exact xp
  have sm : (if c then isSmall A X else false) = true ↔ c = true ∧ val A < 1 ∧ val X < 4 := by
    unfold isSmall
    cases c
    · simp
    · simp only [ite_true, decide_eq_true_eq, true_and]
      by_cases h : A < cN 1
      · rw [ite_eq_left h, lt_iff fX f4, v4]; rw [l1] at h
        exact ⟨fun h' => ⟨h, by exact_mod_cast h'⟩, fun h' => by exact_mod_cast h'.2⟩
      · rw [ite_eq_right h, lt_iff f4 f4]; rw [l1] at h
        exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h'.1 h⟩
  unfold kerF
  rw [ite_eq_left nr]
  by_cases hs : (if c then isSmall A X else false) = true
  · rw [ite_eq_left hs]
    obtain ⟨rfl, ha, hx⟩ := sm.1 hs
    exact rt_rnd (smallF_ok hK fA fX a0' ha x0 hx.le) le_rfl le_rfl Q1
  rw [ite_eq_right hs]
  rw [sm] at hs
  obtain ⟨fE, hE⟩ := feS_near hK fA fX a0 a8 x0 xM
  unfold farF feF dsF
  simp only [ite_eq_left hl]
  by_cases h15 : c64 w150 < (A + cN 16) * K.lg.run (A + cN 16) - cN 16 + (X - A - A * K.lg.run X)
  · rw [ite_eq_left h15]
    exact sat_lo c a0 a8 x0 fE hE (sgn fA fX a0 (a8.le.trans (by norm_num)) xp xM hd) h15
  rw [ite_eq_right h15]
  rw [lt_iff f15 fE, v15, not_lt] at h15
  obtain ⟨x4, D⟩ := dsS_ok hK fA a0' a8 xp fE hE h15
  by_cases cx : X < (if A < cN 4 then cN 4 else A)
  · rw [ite_eq_left cx]
    rw [lX] at cx
    have hx : val X ≤ 4 ∨ val X ≤ val A := by rcases cx with h | h; exacts [Or.inl h.2.le, Or.inr h.2.le]
    have hs' := serP_ok fA fX a0 a8 x0 hx D
    refine out_P hs' (by norm_num) (by norm_num) P1 fun hc => ?_
    have ha : 1 ≤ val A := by
      by_contra h
      exact hs ⟨hc, not_le.1 h, by rcases cx with h' | h' <;> linarith only [h', not_le.1 h, h'.1, h'.2]⟩
    have q := Q_low8 ha a8.le xp (cx.imp (fun h => h.2.le) fun h => ⟨h.1, h.2.le⟩)
    norm_num at q ⊢; linarith only [q, P1]
  · rw [ite_eq_right cx]
    rw [lX, not_or, not_and, not_and, not_lt, not_lt] at cx
    have hx4 : 4 ≤ val X := by
      rcases lt_or_ge (val A) 4 with h | h
      · exact cx.1 h
      · exact h.trans (cx.2 h)
    have hxa : val A ≤ val X := by
      rcases lt_or_ge (val A) 4 with h | h
      · exact h.le.trans hx4
      · exact cx.2 h
    refine out_Q (cfQ_ok fA fX a0 a8 hx4 hxa x4 D) le_rfl (by norm_num) Q1 fun _ => ?_
    have p := P_low8 a0 a8.le hx4 hxa
    have p' : igammac (val A) (val X) ≤ 4 / 5 := by rw [e1]; linarith only [p]
    norm_num; linarith only [p, p']

/-- Any finite positive arguments. -/
private theorem ker_ok {K : Ker} (hK : KerOK K) (c : Bool) {a x : Binary32} (ha : Pos32 a) (hx : Pos32 x) :
    Good c (F32.val a) (F32.val x) (kerF K c (extF a) (extF x)) := by
  obtain ⟨fA, eA⟩ := ext_spec ha.1
  obtain ⟨fX, eX⟩ := ext_spec hx.1
  have grid : ∀ {y : Binary32}, F32.Fin32 y → ∃ n : ℤ, F32.val y = n * (1 / 2 ^ 149) := fun {y} hy => by
    obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hy
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e + 149)
    refine ⟨m * 2 ^ k, ?_⟩
    rw [hv, show e = (k : ℤ) + (-149 : ℤ) by omega, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; norm_num; ring
  have far : ∀ {y : ℝ} {n : ℤ}, y = n * (1 / 2 ^ 149) → y ≠ 0 → 1 / 2 ^ 149 ≤ |y| := fun {y n} h h0 => by
    have n0 : n ≠ 0 := fun h' => h0 (by rw [h, h']; simp)
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
    rw [h, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 149)]
    exact le_mul_of_one_le_left (by positivity) this
  have hi : ∀ {y : Binary32}, Pos32 y → F32.val y ≤ 2 ^ 128 := fun {y} hy => by
    have := F32.abs_val_lt y hy.1
    rw [abs_of_pos hy.2] at this
    exact_mod_cast this.le
  have lo : ∀ {y : Binary32}, Pos32 y → 1 / 2 ^ 150 ≤ F32.val y := fun {y} hy => by
    obtain ⟨n, hn⟩ := grid hy.1
    have := far hn hy.2.ne'
    rw [abs_of_pos hy.2] at this
    exact le_trans (by norm_num) this
  obtain ⟨f8, v8⟩ := cN_spec (n := 8) (by norm_num)
  have l8 : extF a < cN 8 ↔ val (extF a) < 8 := by rw [lt_iff fA f8, v8]; norm_num
  have hd : val (extF x) = val (extF a) ∨ 1 / 2 ^ 200 ≤ |val (extF x) - val (extF a)| := by
    rw [eA, eX]
    by_cases e : F32.val x = F32.val a
    · exact Or.inl e
    · right
      obtain ⟨n, hn⟩ := grid hx.1
      obtain ⟨m, hm⟩ := grid ha.1
      refine le_trans ?_ (far (n := n - m) (by rw [hn, hm]; push_cast; ring) (sub_ne_zero.2 e))
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [← eA, ← eX]
  by_cases h : extF a < cN 8
  · exact low_ok hK c fA fX (by rw [eA]; exact lo ha) (l8.1 h) (by rw [eX]; exact lo hx) (by rw [eX]; exact hi hx) hd h
  · rw [l8, not_lt] at h
    exact big_ok hK c fA fX h (by rw [eA]; exact hi ha) (by rw [eX]; exact lo hx) (by rw [eX]; exact hi hx) hd

/-! ## The ends -/

private theorem wn (x : Binary32) : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := F32.wordOf_toNat x

private theorem pos_w {x : Binary32} (h : Pos32 x) :
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  obtain ⟨f, h0⟩ := h
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x f
  have h1 := F32.word_fin f
  have h2 := F32.word_nonzero f h0.ne'
  have h3 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := hs2 (by omega)
    linarith only [this, h0]
  omega

private theorem zero_w {x : Binary32} (h : Zero32 x) :
    ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by
  have h1 := F32.word_zero h.1 h.2
  have h2 := F32.bits32_lt x
  omega

private theorem inf_w : ExecFloat.Binary.toNatBits F32.inf32 = 0x7f800000 := by decide

private theorem bad_w {x : Binary32} (h : ExecFloat.Binary.isNaN x = true ∨ Neg32 x) : badW (F32.wordOf x) = true := by
  have h2 := F32.bits32_lt x
  have key : 0x7f800000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x ≠ 0x80000000 := by
    rcases h with h | rfl | ⟨f, h⟩
    · have h1 := F32.nan_ax h
      rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h1
      omega
    · decide
    · obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign x f
      have h1 := F32.word_nonzero f h.ne
      have h3 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        by_contra hc
        have := hs1 (by omega)
        linarith only [this, h]
      omega
  unfold badW
  rw [ite_eq_right (fun h' => key.2 (by rw [← wn, of_decide_eq_true h']; rfl)), decide_eq_true_eq, wn]
  exact key.1

private theorem good_w {x : Binary32} (h : ExecFloat.Binary.toNatBits x ≤ 0x7f800000 ∨
    ExecFloat.Binary.toNatBits x = 0x80000000) : ¬ badW (F32.wordOf x) = true := by
  unfold badW
  split_ifs with c
  · decide
  · rw [decide_eq_true_eq, wn, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
    rcases h with h | h
    · omega
    · exact absurd (decide_eq_true (BitVec.eq_of_toNat_eq (by rw [wn, h]; rfl))) c

private theorem zero_iff (x : Binary32) : zeroW (F32.wordOf x) = true ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
  unfold zeroW
  rw [decide_eq_true_eq, ← F32.ax_toNat]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem inf_iff (x : Binary32) : infW (F32.wordOf x) = true ↔ ExecFloat.Binary.toNatBits x = 0x7f800000 := by
  unfold infW
  rw [decide_eq_true_eq, ← wn]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem isNaN32 : ExecFloat.Binary.isNaN nan32 = true := by decide

private theorem good_iff (a x : Binary32) : goodW (F32.wordOf a) (F32.wordOf x) = true ↔
    (0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7f800000) ∧
      0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  have k : ∀ y : Binary32, (F32.wordOf y - 1#32).toNat < (0x7f7fffff#32).toNat ↔
      0 < ExecFloat.Binary.toNatBits y ∧ ExecFloat.Binary.toNatBits y < 0x7f800000 := fun y => by
    have h2 := F32.bits32_lt y
    rw [BitVec.toNat_sub, wn, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
    omega
  unfold goodW
  by_cases h : (F32.wordOf a - 1#32).toNat < (0x7f7fffff#32).toNat
  · rw [ite_eq_left h, decide_eq_true_eq, k]; exact ⟨fun h' => ⟨(k a).1 h, h'⟩, fun h' => h'.2⟩
  · rw [ite_eq_right h]; rw [k] at h
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h'.1 h⟩

/-- **`P` and `Q` within an ulp**, and their ends. -/
theorem fn_spec {K : Ker} (hK : KerOK K) (name cold : String) (n : Names) (c : Bool) : Spec32 c (fn name cold n K c).run 0 := by
  refine ⟨fun a x ha hx => ?_, fun a x h => ?_, fun a x h => ?_, fun a x h => ?_, fun a x h => ?_⟩ <;> rw [fn_run] <;> unfold fnF
  · rw [ite_eq_left ((good_iff a x).2 ⟨pos_w ha, pos_w hx⟩)]
    exact ker_ok hK c ha hx
  · have h' : badW (F32.wordOf a) = true ∨ badW (F32.wordOf x) = true := by
      rcases h with h | h | h | h
      exacts [Or.inl (bad_w (Or.inl h)), Or.inr (bad_w (Or.inl h)), Or.inl (bad_w (Or.inr h)), Or.inr (bad_w (Or.inr h))]
    rw [ite_eq_right (fun g => by
      obtain ⟨g1, g2⟩ := (good_iff a x).1 g
      rcases h' with h' | h'
      exacts [good_w (Or.inl g1.2.le) h', good_w (Or.inl g2.2.le) h'])]
    unfold coldF
    by_cases k : badW (F32.wordOf a) = true
    · rw [ite_eq_left k]; exact isNaN32
    · rw [ite_eq_right k, ite_eq_left (h'.resolve_left k)]; exact isNaN32
  · have w : (ExecFloat.Binary.toNatBits a = 0 ∨ ExecFloat.Binary.toNatBits a = 0x80000000) ∧
        (ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) ∨
        ExecFloat.Binary.toNatBits a = 0x7f800000 ∧ ExecFloat.Binary.toNatBits x = 0x7f800000 := by
      rcases h with ⟨h, h'⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨zero_w h, zero_w h'⟩, Or.inr ⟨inf_w, inf_w⟩]
    rw [ite_eq_right (by rw [good_iff]; omega)]
    unfold coldF
    rw [ite_eq_right (good_w (by omega)), ite_eq_right (good_w (by omega))]
    rcases w with w | w
    · rw [ite_eq_left ((zero_iff a).2 (by omega)), ite_eq_left ((zero_iff x).2 (by omega))]; exact isNaN32
    · rw [ite_eq_right (by rw [zero_iff]; omega), ite_eq_left ((inf_iff x).2 w.2), ite_eq_left ((inf_iff a).2 w.1)]; exact isNaN32
  · have w : (0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a ≤ 0x7f800000) ∧
        ((ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) ∨
          ExecFloat.Binary.toNatBits a = 0x7f800000 ∧ ExecFloat.Binary.toNatBits x < 0x7f800000) := by
      rcases h with ⟨h | rfl, h'⟩ | ⟨rfl, h'⟩
      · have := pos_w h; exact ⟨by omega, Or.inl (zero_w h')⟩
      · rw [inf_w]; exact ⟨by omega, Or.inl (zero_w h')⟩
      · rw [inf_w]; exact ⟨by omega, Or.inr ⟨rfl, (pos_w h').2⟩⟩
    rw [ite_eq_right (by rw [good_iff]; omega)]
    unfold coldF
    rw [ite_eq_right (good_w (by omega)), ite_eq_right (good_w (by omega)), ite_eq_right (by rw [zero_iff]; omega),
      ite_eq_right (by rw [inf_iff]; omega)]
  · have w : (ExecFloat.Binary.toNatBits a = 0 ∨ ExecFloat.Binary.toNatBits a = 0x80000000) ∧
        (0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x ≤ 0x7f800000) ∨
        (0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7f800000) ∧ ExecFloat.Binary.toNatBits x = 0x7f800000 := by
      rcases h with ⟨h, h' | rfl⟩ | ⟨h, rfl⟩
      · have := pos_w h'; exact Or.inl ⟨zero_w h, by omega⟩
      · rw [inf_w]; exact Or.inl ⟨zero_w h, by omega⟩
      · exact Or.inr ⟨pos_w h, inf_w⟩
    rw [ite_eq_right (by rw [good_iff]; omega)]
    unfold coldF
    rw [ite_eq_right (good_w (by omega)), ite_eq_right (good_w (by omega))]
    rcases w with w | w
    · rw [ite_eq_left ((zero_iff a).2 (by omega)), ite_eq_right (by rw [zero_iff]; omega)]
    · rw [ite_eq_right (by rw [zero_iff]; omega), ite_eq_left ((inf_iff x).2 w.2), ite_eq_right (by rw [inf_iff]; omega)]

end Mathri.Special.GammaInc.F32
