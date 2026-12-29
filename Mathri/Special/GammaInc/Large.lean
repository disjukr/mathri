/-
The ranges of `x/a` for `a ≥ 1`, for any cell of `a` with its certificates: the series (`ser4_near` for the variable `mz 4 5 2`, `x ≤ a/2`;
`ser3_near` for `mz 3 4 4`, `a ≥ 16` and `x ≤ a/4`), the fraction (`fracC_near`, `x ≥ 4a`) and Temme's form (`tem_near`, `temBig_near`).
-/
module

public import Mathri.Special.GammaInc.FCAll
public import Mathri.Special.GammaInc.TemAll
public import Mathri.Special.GammaInc.JChain
import Mathri.Special.GammaInc.TemBud
import Mathri.Special.GammaInc.Top
import Mathri.Special.GammaInc.Coef
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Cheb

set_option exponentiation.threshold 2000

/-- A cell whose polynomials the kernel has checked, with `J` at its ends. -/
structure AC.On (K : AC) : Prop where
  ok : K.Ok
  r : JOn (phi K.cH) K.A K.B K.i K.r (1 / 2 ^ 66)
  l : JOn (phi (1 / K.fH)) K.A K.B K.i K.l (1 / 2 ^ 64)

theorem AC.On.near {K : AC} (H : K.On) {a t : ℝ} (h1 : 1 ≤ a) (ht : |t| ≤ 2) (hu : 1 / a = (K.A + K.B * t) / 2 ^ K.i) : K.In a t ∧ K.JNear a t :=
  have a0 : 0 < a := by linarith only [h1]
  ⟨⟨h1, ht, hu⟩, H.r a t a0 ht hu, H.l a t a0 ht hu⟩

/-- `s = σ/a + τ` in the variable `t` of the cell. -/
structure SAt (σ τ : Binary64) (K : AC) (B : Sb) : Prop where
  fσ : Fin64 σ
  fτ : Fin64 τ
  hs : ∀ t : ℝ, (B.A + B.B * t) / B.E = val σ * ((K.A + K.B * t) / 2 ^ K.i) + val τ
  E0 : 0 < B.E
  h1 : |B.A| + 2 * |B.B| ≤ B.E
  gs : 1 ≤ |val σ| ∧ |val σ| ≤ 64 ∧ 1 ≤ |val τ| ∧ |val τ| ≤ 3

theorem SAt.at {σ τ : Binary64} {K : AC} {B : Sb} (H : SAt σ τ K B) {a t : ℝ} (ht : |t| ≤ 2) (hu : 1 / a = (K.A + K.B * t) / 2 ^ K.i) :
    |val σ / a| ≤ 4 ∧ |val σ / a + val τ| ≤ 1 ∧ (B.A + B.B * t) / B.E = val σ / a + val τ := by
  have e := H.hs t
  rw [← hu, mul_one_div] at e
  have E0 : (0 : ℝ) < B.E := by exact_mod_cast H.E0
  have h1 : |(B.A : ℝ)| + 2 * |(B.B : ℝ)| ≤ B.E := by exact_mod_cast H.h1
  have s1 : |val σ / a + val τ| ≤ 1 := by
    rw [← e, abs_div, abs_of_pos E0, div_le_one E0]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left ht (abs_nonneg (B.B : ℝ))
    linarith only [this, h1]
  refine ⟨?_, s1, e⟩
  have := abs_sub (val σ / a + val τ) (val τ)
  rw [add_sub_cancel_right] at this
  linarith only [this, s1, H.gs.2.2.2]

/-- The series is at least `κ/Γ*`. -/
private theorem AC.On.F_ge_mul {K : AC} (H : K.On) {a x t κ : ℝ} (h1 : 1 ≤ a) (ht : |t| ≤ 2) (hu : 1 / a = (K.A + K.B * t) / 2 ^ K.i) (x0 : 0 < x) (hx : K.fH * x ≤ a)
    (κ1 : 1 ≤ κ) (p : x * dens a x / a * κ ≤ igamma a x) : 3586 / 10000 * κ ≤ K.F t (x / a) / √(2 * Real.pi) := by
  have a0 : 0 < a := by linarith only [h1]
  obtain ⟨hI, hJ⟩ := H.near h1 ht hu
  have hN := (abs_le.1 (H.ok.ser hI hJ x0 hx)).1
  have hk := (abs_le.1 (AC.norm H.ok.P H.ok.F H.ok.C H.ok.S H.ok.E H.ok.R hI hJ)).1
  have hh := (h_low H.ok.P hI).2.1
  have e : x * dens a x / a = ee a (x / a) * Real.exp (-lnG a) := by
    have := dens_eq a0 (div_pos x0 a0)
    rw [mul_div_cancel₀ _ a0.ne'] at this
    rw [this]; field_simp
  rw [e] at p
  have E0 := ee_pos a0 (x / a)
  unfold AC.k at hk
  rw [div_mul_eq_mul_div, mul_div_assoc, show (2 : ℝ) ^ 86 / rv K.h t = 1 / (rv K.h t / 2 ^ 86) by rw [one_div_div], mul_one_div] at hk
  have g : 8999 / 10000 ≤ Real.exp (-lnG a) := by
    have k : 1 - 1 / 2 ^ 62 ≤ Real.exp (-lnG a) / (rv K.h t / 2 ^ 86) := by linarith only [hk]
    rw [le_div_iff₀ (by linarith only [hh])] at k
    linarith only [k, mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 62), (by norm_num : (8999 : ℝ) / 10000 ≤ (1 - 1 / 2 ^ 62) * (9 / 10))]
  have f : 8998 / 10000 * κ ≤ K.F t (x / a) := by
    refine le_of_mul_le_mul_left ?_ E0
    have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g E0.le) (by linarith only [κ1] : 0 ≤ κ)
    have q := mul_le_mul_of_nonneg_left (q.trans p) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 60)
    have n := mul_le_mul_of_nonneg_right (by norm_num : (8998 : ℝ) / 10000 ≤ (1 - 1 / 2 ^ 60) * (8999 / 10000)) (mul_pos E0 (by linarith only [κ1] : 0 < κ)).le
    linarith only [q, n, hN]
  have s : √(2 * Real.pi) ≤ 25068 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [Real.pi_lt_d4, (by norm_num : (2 : ℝ) * 3.1416 ≤ (25068 / 10000) ^ 2)]⟩
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
  have m := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 3586 / 10000 * κ)
  linarith only [m, f, κ1]

/-- The series is at least `1/Γ*`, about 0.9. -/
theorem AC.On.F_ge {K : AC} (H : K.On) {a x t : ℝ} (h1 : 1 ≤ a) (ht : |t| ≤ 2) (hu : 1 / a = (K.A + K.B * t) / 2 ^ K.i) (x0 : 0 < x) (hx : K.fH * x ≤ a) :
    3586 / 10000 ≤ K.F t (x / a) / √(2 * Real.pi) := by
  have := H.F_ge_mul h1 ht hu x0 hx le_rfl (by rw [mul_one]; exact xdens_le_P (by linarith only [h1]) x0)
  rwa [mul_one] at this

/-- `P ≥ (x·p/a)·(1 + x/(a + 1))`. -/
private theorem xdens_le_P2 {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : x * dens a x / a * (1 + x / (a + 1)) ≤ igamma a x := by
  have h := le_zero (s := 1) ha hx (F := fun t => t * dens a t / a * (1 + t / (a + 1)))
    (F' := fun t => (a - t) * dens a t / a * (1 + t / (a + 1)) + t * dens a t / a * (1 / (a + 1)))
    (fun t ht => ((hasDerivAt_xdens ht.1).div_const a).mul (((hasDerivAt_id t).div_const (a + 1)).const_add 1)) (fun t ht => by
      have h1 := (dens_pos ha ht.1).le
      have h2 : dens a t - ((a - t) * dens a t / a * (1 + t / (a + 1)) + t * dens a t / a * (1 / (a + 1))) = t ^ 2 / (a * (a + 1)) * dens a t := by field_simp; ring
      have : 0 ≤ t ^ 2 / (a * (a + 1)) * dens a t := by positivity
      rw [one_mul]; linarith only [h2, this]) (by
      have h2 := ((tendsto_xdens_zero ha).div_const a).mul ((((continuous_id.div_const (a + 1)).const_add 1).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      rw [zero_div, zero_mul] at h2
      refine h2.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
      simp only [id]
      rw [xdens_eq ht])
  linarith only [h]

/-- The series from `x = a/4` on. -/
theorem AC.On.F_ge4 {K : AC} (H : K.On) {a x t : ℝ} (h1 : 1 ≤ a) (ht : |t| ≤ 2) (hu : 1 / a = (K.A + K.B * t) / 2 ^ K.i) (x0 : 0 < x) (hx : K.fH * x ≤ a) (h4 : a / 4 ≤ x) :
    4 / 10 ≤ K.F t (x / a) / √(2 * Real.pi) := by
  have a0 : 0 < a := by linarith only [h1]
  have := H.F_ge_mul (κ := 9 / 8) h1 ht hu x0 hx (by norm_num) (le_trans (mul_le_mul_of_nonneg_left ?_ (by have := (dens_pos a0 x0).le; positivity)) (xdens_le_P2 a0 x0))
  · linarith only [this]
  · have : 1 / 8 ≤ x / (a + 1) := by rw [le_div_iff₀ (by linarith only [a0])]; linarith only [h4, h1]
    linarith only [this]

private theorem r1_le {a : ℝ} (h : 1 ≤ a) : 1 / √a ≤ 1 := by
  rw [div_le_one (Real.sqrt_pos.2 (by linarith only [h]))]; exact Real.one_le_sqrt.2 h

/-- The variable of the series, `4a·y = ...`: the form of `y` for `mz 4 5 2`. -/
structure Q4 (T : FProg) : Prop where
  q0 : T.q0 = SL.word 4610785298501913805
  q1 : T.q1 = SL.word 13826050856027422720
  q2 : T.q2 = SL.word 13819745816549104026
  q3 : T.q3 = SL.word 4602678819172646912

private theorem y4 (b : Bool) {T : FProg} (HQ : Q4 T) {B : Sb} (hB : B.a = 0 ∧ B.b = 1 ∧ B.D = 2) {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (x0 : 0 < val x) {f : ℕ} (h : f = 50 ∧ val x ≤ val a / 2 ∨ f = 38 ∧ val x ≤ val a / 4 ∨ f = 25 ∧ val x ≤ val a / 64) : T.YAt b B (2 ^ 256) f a x (mz 4 5 2 (val x / val a)) := by
  have a0 : 0 < val a := by linarith only [a1]
  have xp := x0
  have x1 : val x ≤ val a / 2 := by rcases h with h | h | h <;> linarith only [h.2, a0]
  have L1 : ((2 : ℕ) : ℝ) * (val x / val a) ≤ 1 := by push_cast; rw [← mul_div_assoc, div_le_one a0]; linarith only [x1]
  have hz := mz_abs (r1 := 4) (r2 := 5) (H := 2) (by norm_num) (by norm_num) (div_pos xp a0).le L1
  have xb : val x ≤ 2 ^ 600 := by linarith only [x1, a2, a0, (by norm_num : (2 : ℝ) ^ 498 ≤ 2 ^ 600)]
  have hzy : mz 4 5 2 (val x / val a) / 2 = (9 / 5 * val x + -1 / 2 * val a) / (-1 / 5 * val x + 1 / 2 * val a) := by
    have d1 : 0 < 5 * val a - 2 * val x := by linarith only [x1, a0]
    have d2 : -1 / 5 * val x + 1 / 2 * val a ≠ 0 := by linarith only [x1, a0] |> ne_of_gt
    unfold mz; push_cast
    have d3 : (5 : ℝ) + (4 - 5) * (2 * (val x / val a)) ≠ 0 := by
      have : (5 : ℝ) + (4 - 5) * (2 * (val x / val a)) = (5 * val a - 2 * val x) / val a := by field_simp; ring
      rw [this]; positivity
    rw [div_div, div_eq_div_iff (mul_ne_zero d3 two_ne_zero) d2]; field_simp; ring
  have c0 : Cf T.q0 (9 / 5) (1 / 4) 1 := by rw [HQ.q0]; exact cf18
  have c1 : Cf T.q1 (-1 / 2) 0 0 := by rw [HQ.q1]; exact cfm05
  have c2 : Cf T.q2 (-1 / 5) (1 / 2) 1 := by rw [HQ.q2]; exact cfm02
  have c3 : Cf T.q3 (1 / 2) 0 0 := by rw [HQ.q3]; exact cf05
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact T.yAt b (κ := 32 / 10) (Y0 := 1) c0 c1 c2 c3 (by norm_num) (by norm_num) fx fa x0 (.inr ⟨rfl, rfl⟩) xb a1 (a2.trans (by norm_num)) (by linarith only [x1, a0])
      (by norm_num [abs_of_pos, abs_of_neg]; linarith only [h, a0]) (by norm_num) hB hzy (by rw [mul_one]; exact hz) le_rfl (by norm_num) (by norm_num)
  · exact T.yAt b (κ := 17 / 10) (Y0 := 1) c0 c1 c2 c3 (by norm_num) (by norm_num) fx fa x0 (.inr ⟨rfl, rfl⟩) xb a1 (a2.trans (by norm_num)) (by linarith only [x1, a0])
      (by norm_num [abs_of_pos, abs_of_neg]; linarith only [h, a0]) (by norm_num) hB hzy (by rw [mul_one]; exact hz) le_rfl (by norm_num) (by norm_num)
  · exact T.yAt b (κ := 1 / 10) (Y0 := 1) c0 c1 c2 c3 (by norm_num) (by norm_num) fx fa x0 (.inr ⟨rfl, rfl⟩) xb a1 (a2.trans (by norm_num)) (by linarith only [x1, a0])
      (by norm_num [abs_of_pos, abs_of_neg]; linarith only [h, a0]) (by norm_num) hB hzy (by rw [mul_one]; exact hz) le_rfl (by norm_num) (by norm_num)

/-- **The series for `x ≤ a/2`**, `a ≤ 16`: certificates for `x ≤ a/64`, `x ≤ a/4` and above. -/
theorem ser4_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {C : AC} (HC : C.On) (hC : C.fH = 2 ∧ C.f1 = 4 ∧ C.f2 = 5) {T : FProg} {B : Sb} (HS : SAt T.σ T.τ C B)
    (hB : B.a = 0 ∧ B.b = 1 ∧ B.D = 2) (HQ : Q4 T) {f0 f1 h0 h1 h2 lo u : ℕ} (hf0 : f0 = 50 ∨ f0 = 38 ∨ f0 = 25) (hf : f1 = 50 ∨ f1 = 38)
    (C0 : FCert C.f (T.os b) T.co (T.i b) (T.j b) B (2 ^ 256) f0 h0 lo u) (C1 : FCert C.f (T.os b) T.co (T.i b) (T.j b) B (2 ^ 256) f1 h1 lo u) {w : ℕ} (hw : w = lo ∨ w = 4000) (C2 : FCertW w C.f (T.os b) T.co (T.i b) (T.j b) B (2 ^ 256) 50 h2 lo u) (l0 : 2500 ≤ lo) (r1 : ℝ) (hr1 : r1 ≤ 1 ∧ (u : ℝ) / 10000 * r1 ≤ 57 / 100)
    (n0 : h0 ≤ 17780) (n1 : h1 ≤ 22780) (n2 : h2 ≤ 23050) {a ia x E El : Binary64} {t : ℝ} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 16) (ar : 1 / √(val a) ≤ r1)
    (ht : |t| ≤ 2) (hu' : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x0 : 0 < val x) (x1 : val x ≤ val a / 2)
    (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 745) :
    Close64 (serAll b K T a ia x E El) (igamma (val a) (val x)) 3 ∧ Close64 (comp (serAll b K T a ia x E El)) (igammac (val a) (val x)) 3 := by
  have a0 : 0 < val a := by linarith only [a1]
  have xp := x0
  obtain ⟨hI, hJ⟩ := HC.near a1 ht hu'
  obtain ⟨s4, s1, hs⟩ := HS.at ht hu'
  have hA : T.At B (val a) t := ⟨HS.fσ, HS.fτ, ht, s4, s1, hs, HS.gs.1, HS.gs.2.1, HS.gs.2.2.1⟩
  have x1' : (C.fH : ℝ) * val x ≤ val a := by rw [hC.1]; push_cast; linarith only [x1]
  have hN := HC.ok.ser hI hJ xp x1'
  have hF := HC.F_ge a1 ht hu' xp x1'
  have W1 := W_le HE hE
  have uu : (u : ℝ) / 10000 * (1 / √(val a)) ≤ 57 / 100 := (mul_le_mul_of_nonneg_left ar (by positivity)).trans hr1.2
  have go : ∀ {g h w : ℕ} {r : ℝ}, FCertW w C.f (T.os b) T.co (T.i b) (T.j b) B (2 ^ 256) g h lo u → (w = lo ∨ w = 4000 ∧ val a / 4 ≤ val x) → (g = 50 ∧ val x ≤ val a / 2 ∨ g = 38 ∧ val x ≤ val a / 4 ∨ g = 25 ∧ val x ≤ val a / 64) →
      (h : ℝ) ≤ r * 3586 → 0 ≤ r → r + val a * phi (val x / val a) * (33 / 16384) + 53 / 100 ≤ 6999 / 1000 →
      Close64 (serAll b K T a ia x E El) (igamma (val a) (val x)) 3 ∧ Close64 (comp (serAll b K T a ia x E El)) (igammac (val a) (val x)) 3 := fun {g h w r} c hw hg hr r0 h7 =>
    serAll_near b hK (C := C) (B := B) (xl := 3586 / 10000) (ρ := r) hA (by rw [hC.1, hC.2.1, hC.2.2]; exact y4 b HQ hB fa fx a1 (a2.trans (by norm_num)) x0 hg)
      c (hw.symm.imp (fun h => by rw [h.1]; norm_num) id) (fun X hX hl => by
        rcases hw with rfl | ⟨rfl, h4⟩
        · exact hl
        · rw [hX]; push_cast; exact le_trans (by norm_num) (HC.F_ge4 a1 ht hu' xp x1' h4))
      fa fi a1 hi xp x1 HE hE l0 uu hN (fun X _ hX => by rw [hX]; exact hF) r0 (by linarith only [hr]) h7
  have m0 : (h0 : ℝ) ≤ 17780 := by exact_mod_cast n0
  have m1 : (h1 : ℝ) ≤ 22780 := by exact_mod_cast n1
  have m2 : (h2 : ℝ) ≤ 23050 := by exact_mod_cast n2
  have l2 : val x / val a ≤ 1 / 2 := by rw [div_le_iff₀ a0]; linarith only [x1]
  have l0' := div_pos xp a0
  have lg : ∀ n : ℕ, 1 / 2 ^ n ≤ val x / val a → -Real.log (val x / val a) ≤ n * (6932 / 10000) := fun n h => by
    have k := Real.log_le_log (by positivity) h
    rw [one_div, Real.log_inv, Real.log_pow] at k
    have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 6932 / 10000 by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [k, this]
  rcases le_total (val x) (val a / 64) with h6 | h6
  · exact go C0 (.inl rfl) (r := 496 / 100) (hf0.imp (fun h => ⟨h, x1⟩) (Or.imp (fun h => ⟨h, by linarith only [h6, a0]⟩) (fun h => ⟨h, h6⟩))) (by linarith only [m0]) (by norm_num) (by linarith only [W1])
  rcases le_total (val x) (val a / 4) with h4 | h4
  · refine go C1 (.inl rfl) (r := 6354 / 1000) (hf.elim (fun h => .inl ⟨h, x1⟩) (fun h => .inr (.inl ⟨h, h4⟩))) (by linarith only [m1]) (by norm_num) ?_
    have k := lg 6 (by rw [le_div_iff₀ a0]; linarith only [h6])
    have p : phi (val x / val a) ≤ 341 / 100 := by
      have l4 : val x / val a ≤ 1 / 4 := by rw [div_le_iff₀ a0]; linarith only [h4]
      unfold phi; push_cast at k; linarith only [k, l4]
    have := mul_le_mul a2 p (phi_nonneg l0') (by norm_num)
    linarith only [this]
  · refine go C2 (hw.imp_right fun h => ⟨h, h4⟩) (r := 643 / 100) (.inl ⟨rfl, x1⟩) (by linarith only [m2]) (by norm_num) ?_
    have k := lg 2 (by rw [le_div_iff₀ a0]; linarith only [h4])
    have p : phi (val x / val a) ≤ 89 / 100 := by unfold phi; push_cast at k; linarith only [k, l2]
    have := mul_le_mul a2 p (phi_nonneg l0') (by norm_num)
    linarith only [this]

/-- The form of `y` for `mz 3 4 4`. -/
structure Q3 (T : FProg) : Prop where
  q0 : T.q0 = SL.word 4610560118520545280
  q1 : T.q1 = SL.word 13821547256400052224
  q2 : T.q2 = SL.word 13821547256400052224
  q3 : T.q3 = SL.word 4598175219545276416

/-- **The series for `x ≤ a/4`, `a ≥ 16`.** -/
theorem ser3_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {C : AC} (HC : C.On) (hC : C.fH = 4 ∧ C.f1 = 3 ∧ C.f2 = 4) {T : FProg} {B : Sb} (HS : SAt T.σ T.τ C B)
    (hB : B.a = 0 ∧ B.b = 1 ∧ B.D = 2) (HQ : Q3 T) {h lo u : ℕ} (C1 : FCert C.f (T.os b) T.co (T.i b) (T.j b) B (2 ^ 256) 44 h lo u) (l0 : 2500 ≤ lo) (hu : u ≤ 5700)
    (n1 : 1000 * h ≤ 4960 * lo) {a ia x E El : Binary64} {t : ℝ} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (a1 : 16 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (ht : |t| ≤ 2) (hu' : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x0 : 1 / 2 ^ 600 ≤ val x) (x1 : val x ≤ val a / 4)
    (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 745) :
    Close64 (serAll b K T a ia x E El) (igamma (val a) (val x)) 3 ∧ Close64 (comp (serAll b K T a ia x E El)) (igammac (val a) (val x)) 3 := by
  have a0 : 0 < val a := by linarith only [a1]
  have a1' : 1 ≤ val a := by linarith only [a1]
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨hI, hJ⟩ := HC.near a1' ht hu'
  obtain ⟨s4, s1, hs⟩ := HS.at ht hu'
  have hN := HC.ok.ser hI hJ xp (by rw [hC.1]; push_cast; linarith only [x1])
  have W1 := W_le HE hE
  have lp : (0 : ℝ) < lo := by exact_mod_cast (by omega : 0 < lo)
  have uu : (u : ℝ) / 10000 * (1 / √(val a)) ≤ 57 / 100 := by
    have h : (u : ℝ) ≤ 5700 := by exact_mod_cast hu
    have := mul_le_mul (show (u : ℝ) / 10000 ≤ 57 / 100 by linarith only [h]) (r1_le a1') (by positivity) (by norm_num)
    linarith only [this]
  have L1 : ((4 : ℕ) : ℝ) * (val x / val a) ≤ 1 := by push_cast; rw [← mul_div_assoc, div_le_one a0]; linarith only [x1]
  have hz := mz_abs (r1 := 3) (r2 := 4) (H := 4) (by norm_num) (by norm_num) (div_pos xp a0).le L1
  have xb : val x ≤ 2 ^ 600 := by linarith only [x1, a2, a0, (by norm_num : (2 : ℝ) ^ 498 ≤ 2 ^ 600)]
  have hzy : mz 3 4 4 (val x / val a) / 2 = (7 / 4 * val x + -1 / 4 * val a) / (-1 / 4 * val x + 1 / 4 * val a) := by
    have d1 : 0 < val a - val x := by linarith only [x1, a0]
    have d2 : -1 / 4 * val x + 1 / 4 * val a ≠ 0 := by linarith only [x1, a0] |> ne_of_gt
    unfold mz; push_cast
    have d3 : (4 : ℝ) + (3 - 4) * (4 * (val x / val a)) ≠ 0 := by
      have : (4 : ℝ) + (3 - 4) * (4 * (val x / val a)) = 4 * (val a - val x) / val a := by field_simp; ring
      rw [this]; positivity
    rw [div_div, div_eq_div_iff (mul_ne_zero d3 two_ne_zero) d2]; field_simp; ring
  have hr' : (1000 : ℝ) * h ≤ 4960 * lo := by exact_mod_cast n1
  refine serAll_near b hK (C := C) (B := B) (xl := (lo : ℝ) / 10000) (ρ := 496 / 100) ⟨HS.fσ, HS.fτ, ht, s4, s1, hs, HS.gs.1, HS.gs.2.1, HS.gs.2.2.1⟩ (f := 44) ?_
      C1 (.inr rfl) (fun _ _ h => h) fa fi a1' hi xp (by linarith only [x1, a0]) HE hE l0 uu hN (fun X hX _ => hX) (by norm_num) (by linarith only [hr']) (by linarith only [W1])
  rw [hC.1, hC.2.1, hC.2.2]
  exact T.yAt b (κ := 24 / 10) (Y0 := 1) (by rw [HQ.q0]; exact cf175) (by rw [HQ.q1]; exact cfm025) (by rw [HQ.q2]; exact cfm025) (by rw [HQ.q3]; exact cf025) (by norm_num) (by norm_num) fx fa xp (.inl x0) xb a1'
    (a2.trans (by norm_num)) (by linarith only [x1, a0]) (by norm_num [abs_of_pos, abs_of_neg]; linarith only [x1, a0]) (by norm_num) hB hzy (by rw [mul_one]; exact hz) le_rfl (by norm_num) (by norm_num)

/-- The form of `y` for the fraction of each cell: the variable `mz c1 c2 4` of `a/x`, the coefficients and the error of `y` in eighths of a unit. -/
def QC (T : FProg) (c1 c2 f : ℕ) : Prop := T.q0 = SL.word 13821547256400052224 ∧ T.q2 = SL.word 4598175219545276416 ∧
  (c1 = 3 ∧ c2 = 2 ∧ f = 38 ∧ T.q1 = SL.word 4612811918334230528 ∧ T.q3 = SL.word 4602678819172646912 ∨ c1 = 1 ∧ c2 = 1 ∧ f = 25 ∧ T.q1 = SL.word 4611686018427387904 ∧ T.q3 = SL.word 0 ∨
    c1 = 9 ∧ c2 = 10 ∧ f = 50 ∧ T.q1 = SL.word 4611235658464650854 ∧ T.q3 = SL.word 13815242216921733530 ∨ c1 = 4 ∧ c2 = 5 ∧ f = 50 ∧ T.q1 = SL.word 4610785298501913805 ∧ T.q3 = SL.word 13819745816549104026)

private theorem yC (b : Bool) {T : FProg} {c1 c2 f : ℕ} (HQ : QC T c1 c2 f) {B : Sb} (hB : B.a = 0 ∧ B.b = 1 ∧ B.D = 2) {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a1 : 1 ≤ val a)
    (a2 : val a ≤ 2 ^ 498) (x1 : 4 * val a ≤ val x) (x2 : val x ≤ 2 ^ 600) : T.YAt b B (2 ^ 256) f a x (mz c1 c2 4 (1 / (val x / val a))) := by
  have a0 : 0 < val a := by linarith only [a1]
  have xp : 0 < val x := by linarith only [x1, a0]
  have x0 : 1 / 2 ^ 600 ≤ val x := le_trans (by norm_num) (by linarith only [x1, a1] : (1 : ℝ) ≤ val x)
  have L1 : ((4 : ℕ) : ℝ) * (1 / (val x / val a)) ≤ 1 := by push_cast; rw [one_div_div, ← mul_div_assoc, div_le_one xp]; exact x1
  have L0 : 0 ≤ 1 / (val x / val a) := by positivity
  have a3 := a2.trans (by norm_num : (2 : ℝ) ^ 498 ≤ 2 ^ 600)
  obtain ⟨h0, h2, ⟨rfl, rfl, rfl, h1, h3⟩ | ⟨rfl, rfl, rfl, h1, h3⟩ | ⟨rfl, rfl, rfl, h1, h3⟩ | ⟨rfl, rfl, rfl, h1, h3⟩⟩ := HQ
  · have hz := mz_abs (r1 := 3) (r2 := 2) (H := 4) (by norm_num) (by norm_num) L0 L1
    refine T.yAt b (κ := 169 / 100) (Y0 := 1) (by rw [h0]; exact cfm025) (by rw [h1]; exact cf25) (by rw [h2]; exact cf025) (by rw [h3]; exact cf05) (by norm_num) (by norm_num) fx fa xp (.inl x0) x2 a1 a3
      (by linarith only [x1, a0]) (by norm_num [abs_of_pos, abs_of_neg]; linarith only [x1, a0]) (by norm_num) hB ?_ (by rw [mul_one]; exact hz) le_rfl (by norm_num) (by norm_num)
    unfold mz; push_cast; rw [one_div_div]
    have d1 : 0 < 1 / 4 * val x + 1 / 2 * val a := by positivity
    have d3 : 0 < (2 : ℝ) + (3 - 2) * (4 * (val a / val x)) := by positivity
    rw [div_div, div_eq_div_iff (mul_ne_zero d3.ne' two_ne_zero) d1.ne']; field_simp; ring
  · have hz := mz_abs (r1 := 1) (r2 := 1) (H := 4) (by norm_num) (by norm_num) L0 L1
    refine T.yAt b (κ := 1 / 100) (Y0 := 1) (by rw [h0]; exact cfm025) (by rw [h1]; exact cf2) (by rw [h2]; exact cf025) (by rw [h3]; exact cf0) (by norm_num) (by norm_num) fx fa xp (.inl x0) x2 a1 a3
      (by linarith only [x1, a0]) (by norm_num [abs_of_pos, abs_of_neg]; linarith only [x1, a0]) (by norm_num) hB ?_ (by rw [mul_one]; exact hz) le_rfl (by norm_num) (by norm_num)
    unfold mz; push_cast; rw [one_div_div]; field_simp; ring
  · have hz := mz_abs (r1 := 9) (r2 := 10) (H := 4) (by norm_num) (by norm_num) L0 L1
    refine T.yAt b (κ := 3235 / 1000) (Y0 := 1) (by rw [h0]; exact cfm025) (by rw [h1]; exact cf19) (by rw [h2]; exact cf025) (by rw [h3]; exact cfm01) (by norm_num) (by norm_num) fx fa xp (.inl x0) x2 a1 a3
      (by linarith only [x1, a0]) (by norm_num [abs_of_pos, abs_of_neg]; linarith only [x1, a0]) (by norm_num) hB ?_ (by rw [mul_one]; exact hz) le_rfl (by norm_num) (by norm_num)
    unfold mz; push_cast; rw [one_div_div]
    have d1 : 1 / 4 * val x + -1 / 10 * val a ≠ 0 := by linarith only [x1, a0] |> ne_of_gt
    have d3 : (10 : ℝ) + (9 - 10) * (4 * (val a / val x)) ≠ 0 := by
      have : (10 : ℝ) + (9 - 10) * (4 * (val a / val x)) = (10 * val x - 4 * val a) / val x := by field_simp; ring
      rw [this]; exact (div_pos (by linarith only [x1, a0]) xp).ne'
    rw [div_div, div_eq_div_iff (mul_ne_zero d3 two_ne_zero) d1]; field_simp; ring
  · have hz := mz_abs (r1 := 4) (r2 := 5) (H := 4) (by norm_num) (by norm_num) L0 L1
    refine T.yAt b (κ := 32 / 10) (Y0 := 1) (by rw [h0]; exact cfm025) (by rw [h1]; exact cf18) (by rw [h2]; exact cf025) (by rw [h3]; exact cfm02) (by norm_num) (by norm_num) fx fa xp (.inl x0) x2 a1 a3
      (by linarith only [x1, a0]) (by norm_num [abs_of_pos, abs_of_neg]; linarith only [x1, a0]) (by norm_num) hB ?_ (by rw [mul_one]; exact hz) le_rfl (by norm_num) (by norm_num)
    unfold mz; push_cast; rw [one_div_div]
    have d1 : 1 / 4 * val x + -1 / 5 * val a ≠ 0 := by linarith only [x1, a0] |> ne_of_gt
    have d3 : (5 : ℝ) + (4 - 5) * (4 * (val a / val x)) ≠ 0 := by
      have : (5 : ℝ) + (4 - 5) * (4 * (val a / val x)) = (5 * val x - 4 * val a) / val x := by field_simp; ring
      rw [this]; exact (div_pos (by linarith only [x1, a0]) xp).ne'
    rw [div_div, div_eq_div_iff (mul_ne_zero d3 two_ne_zero) d1]; field_simp; ring

/-- **The fraction for `x ≥ 4a`.** -/
theorem fracC_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {C : AC} (HC : C.On) (h4 : C.cH = 4) {T : FProg} {B : Sb} (HS : SAt T.σ T.τ C B)
    (hB : B.a = 0 ∧ B.b = 1 ∧ B.D = 2) {f h lo u : ℕ} (HQ : QC T C.c1 C.c2 f) (C1 : FCert C.c (T.os b) T.co (T.i b) (T.j b) B (2 ^ 256) f h lo u) (l0 : 2500 ≤ lo)
    (n1 : 100 * h ≤ 496 * lo) {a ia x ix E El : Binary64} {t : ℝ} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (ht : |t| ≤ 2) (hu' : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (fix : Fin64 ix) (hx : val ix = Model.roundAt fmt (1 / val x))
    (x1 : 4 * val a ≤ val x) (x2 : val x ≤ 2 ^ 600) (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 745) :
    Close64 (fracAll b K T a ia x ix E El) (igammac (val a) (val x)) 3 ∧ Close64 (comp (fracAll b K T a ia x ix E El)) (igamma (val a) (val x)) 3 := by
  obtain ⟨hI, hJ⟩ := HC.near a1 ht hu'
  obtain ⟨s4, s1, hs⟩ := HS.at ht hu'
  have hN := HC.ok.frac hI hJ (x := val x) (by rw [h4]; exact_mod_cast x1)
  have hr' : (100 : ℝ) * h ≤ 496 * lo := by exact_mod_cast n1
  exact fracAll_near b hK (C := C) (B := B) (ρ := 496 / 100) ⟨HS.fσ, HS.fτ, ht, s4, s1, hs, HS.gs.1, HS.gs.2.1, HS.gs.2.2.1⟩ (by rw [h4]; exact yC b HQ hB fa fx a1 a2 x1 x2) C1 fa fi a1 hi fx fix hx x1 HE hE
    l0 hN (by norm_num) (by linarith only [hr']) le_rfl

/-- `P` for `x ≤ a` and `Q` for `x ≥ a` within 8 ulp, each with its complement. -/
def TemOK (v a x : Binary64) (sg : ℝ) : Prop :=
  (val a ≤ val x → sg = 1 → Close64 v (igammac (val a) (val x)) 3 ∧ Close64 (comp v) (igamma (val a) (val x)) 3) ∧
    (val x ≤ val a → sg = -1 → Close64 v (igamma (val a) (val x)) 3 ∧ Close64 (comp v) (igammac (val a) (val x)) 3)

/-- **Temme's form for `a ≤ 16`, `a/2 ≤ x ≤ 4a`.** -/
theorem tem_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {C : AC} (HC : C.On) (hC : C.fH = 2 ∧ C.cH = 4 ∧ C.α = 4 ∧ C.β = 7 ∧ C.N = 30) {T : TemProg} {B : Sb} (HS : SAt T.σ T.τ C B)
    (hB : B.a = 1 ∧ B.b = 28 ∧ B.D = 120) (hk : T.k = SL.word 4606056518893174784) {Yl Ym Yf hl hm hf : ℕ} {A : ℝ} (CL : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yl 25 hl 1606)
    (CM : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Ym (13 + 2) hm 1606) (CF : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yf (6 + 2) hf 1606)
    (hYl : (1 / 3 + 1 / 8 : ℝ) * 2 ^ 256 ≤ Yl) (hYm : (201 / 401 - 1 / 8 : ℝ) * 2 ^ 256 ≤ Ym) (hYf : (475 / 1000 : ℝ) * 2 ^ 256 ≤ Yf) (nl : hl ≤ 6900) (nm : hm ≤ 4000)
    {sg a ia x E El : Binary64} {t : ℝ} (nf : hf ≤ 3203 ∧ A = 2 ∨ hf ≤ 3050 ∧ A = 16 ∨ hf ≤ 4300 ∧ A = 16 ∧ 4 ≤ val a) (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (fs : Fin64 sg) (a1 : 1 ≤ val a) (a2 : val a ≤ A)
    (ht : |t| ≤ 2) (hu' : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a / 2 ≤ val x) (x2 : val x ≤ 4 * val a)
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (hE : val E ≤ 745) :
    TemOK (temAll b K T sg a ia x E El) a x (val sg) := by
  have a0 : 0 < val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1, a0]
  obtain ⟨hI, hJ⟩ := HC.near a1 ht hu'
  obtain ⟨s4, s1, hs⟩ := HS.at ht hu'
  obtain ⟨k1, k2⟩ : Fin64 T.k ∧ val T.k = 7 / 8 := by
    have := of_decodes (w := 4606056518893174784) (q := 7 / 8) (by decide +kernel)
    rw [hk]; exact ⟨this.1, by rw [show val (SL.word 4606056518893174784) = _ from this.2]; push_cast; norm_num⟩
  have hA : T.At C B Yl Ym Yf 2 hl hm hf 1606 (val a) t := ⟨CL, CM, CF, HS.fσ, HS.fτ, ⟨k1, .inl ⟨k2, rfl⟩⟩, ht, s4, s1, hs⟩
  have a16 : val a ≤ 16 := by
    rcases nf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ <;> linarith only [a2, h]
  have nm' : (hm : ℝ) / 10000 ≤ 40 / 100 := by have : (hm : ℝ) ≤ 4000 := by exact_mod_cast nm
                                               linarith only [this]
  have l1 : 1 / 2 ≤ val x / val a := by rw [le_div_iff₀ a0]; linarith only [x1]
  have l2 : val x / val a ≤ 4 := (div_le_iff₀ a0).2 x2
  have D0 : 0 < val x / val a + 1 := by linarith only [l1]
  have w1 : -(1 / 3) ≤ cw (val x / val a) := by unfold cw; rw [le_div_iff₀ D0]; linarith only [l1]
  have w2 : cw (val x / val a) ≤ 3 / 5 := by unfold cw; rw [div_le_iff₀ D0]; linarith only [l2]
  have hz : |wz C.α C.β C.N (val x / val a)| ≤ 2 := by
    rw [hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2]; unfold wz; push_cast; rw [abs_le]; constructor <;> linarith only [w1, w2]
  have hy : (B.a + B.b * wz C.α C.β C.N (val x / val a)) / B.D = cw (val x / val a) - (1 - val T.k) := by
    rw [k2, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2, hB.1, hB.2.1, hB.2.2]; unfold wz; push_cast; ring
  have bd : ∀ {c : ℝ} {Y : ℕ}, |cw (val x / val a) - 1 / 8| ≤ c → c * 2 ^ 256 ≤ Y → |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Y := fun h h' => by
    rw [k2, show (1 : ℝ) - 7 / 8 = 1 / 8 by norm_num]; exact (mul_le_mul_of_nonneg_right h (by positivity)).trans h'
  constructor
  · intro h hs
    have l0 : 1 ≤ val x / val a := (one_le_div a0).2 h
    have w0 : 0 ≤ cw (val x / val a) := by unfold cw; exact div_nonneg (by linarith only [l0]) D0.le
    refine temAll_right b hK hA fa fi fx fs hs a1 (a16.trans (by norm_num)) hi h x2 (by norm_num) (nm.trans (by norm_num)) (by rcases nf with h | h | h <;> exact h.1.trans (by norm_num)) hz hy
      (fun l3 => bd (c := 201 / 401 - 1 / 8) ?_ hYm) (fun _ => bd (c := 475 / 1000) ?_ hYf)
      (fun U hU => ⟨fun l3 => budget_mid a1 a16 l0 l3 (hU.trans (by push_cast; exact le_rfl)) (M := 1606 / 10000) (by norm_num) (by norm_num; linarith only [nm']), fun l3 => ?_⟩) HE hW hE
      (HC.ok.right hI hJ h (by rw [hC.2.1]; push_cast; exact x2))
    · have : cw (val x / val a) ≤ 201 / 401 := by unfold cw; rw [div_le_iff₀ D0]; linarith only [l3]
      rw [abs_le]; constructor <;> linarith only [this, w0]
    · rw [abs_le]; constructor <;> linarith only [w2, w0]
    · rcases nf with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl, a4⟩
      · have n' : (hf : ℝ) ≤ 3203 := by exact_mod_cast n
        exact budget_far a1 a2 l3 l2 (hU.trans (by push_cast; exact le_rfl)) (M := 1606 / 10000) (by norm_num) (by norm_num; linarith only [n'])
      · have n' : (hf : ℝ) ≤ 3050 := by exact_mod_cast n
        exact budget_far a1 a2 l3 l2 (hU.trans (by push_cast; exact le_rfl)) (M := 1606 / 10000) (by norm_num) (by norm_num; linarith only [n'])
      · have n' : (hf : ℝ) ≤ 4300 := by exact_mod_cast n
        exact budget_far4 a4 a2 l3 l2 (hU.trans (by push_cast; exact le_rfl)) (M := 1606 / 10000) (by norm_num) (by norm_num; linarith only [n'])
  · intro h hs
    have w0 : cw (val x / val a) ≤ 0 := by unfold cw; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [(div_le_one a0).2 h]) D0.le
    refine temAll_left b hK hA fa fi fx fs hs a1 (a16.trans (by norm_num)) hi (by linarith only [x1, a0]) h (by norm_num) nl hz hy
      (bd (c := 1 / 3 + 1 / 8) ?_ hYl) HE hW hE (HC.ok.left hI hJ (by rw [hC.1]; push_cast; linarith only [x1]) h)
    rw [abs_le]; constructor <;> linarith only [w1, w0]

/-- **Temme's form for `a ≥ 16`, `a/4 ≤ x ≤ 4a`.** -/
theorem temBig_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {C : AC} (HC : C.On) (hC : C.fH = 4 ∧ C.cH = 4 ∧ C.α = 0 ∧ C.β = 3 ∧ C.N = 10) {T : TemProg} {B : Sb} (HS : SAt T.σ T.τ C B)
    (hB : B.a = 0 ∧ B.b = 3 ∧ B.D = 10) (hk : T.k = SL.word 4607182418800017408) {Yl Ym Yf hl hm hf : ℕ} (CL : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yl 25 hl 1784)
    (CM : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Ym (13 + 4) hm 1784) (CF : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yf (6 + 4) hf 1784)
    (hYl : (3 / 5 : ℝ) * 2 ^ 256 ≤ Yl) (hYm : (201 / 401 : ℝ) * 2 ^ 256 ≤ Ym) (hYf : (3 / 5 : ℝ) * 2 ^ 256 ≤ Yf) (nl : hl ≤ 6900) (nm : hm ≤ 4700)
    (nf : hf ≤ 3390) {sg a ia x E El : Binary64} {t : ℝ} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (fs : Fin64 sg) (a1 : 16 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (ht : |t| ≤ 2) (hu' : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a / 4 ≤ val x) (x2 : val x ≤ 4 * val a)
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (hE : val E ≤ 745) :
    TemOK (temAll b K T sg a ia x E El) a x (val sg) := by
  have a0 : 0 < val a := by linarith only [a1]
  have a1' : 1 ≤ val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1, a0]
  obtain ⟨hI, hJ⟩ := HC.near a1' ht hu'
  obtain ⟨s4, s1, hs⟩ := HS.at ht hu'
  obtain ⟨k1, k2⟩ : Fin64 T.k ∧ val T.k = 1 := by
    have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel)
    rw [hk]; exact ⟨this.1, by rw [show val (SL.word 4607182418800017408) = _ from this.2]; push_cast; norm_num⟩
  have hA : T.At C B Yl Ym Yf 4 hl hm hf 1784 (val a) t := ⟨CL, CM, CF, HS.fσ, HS.fτ, ⟨k1, .inr ⟨k2, rfl⟩⟩, ht, s4, s1, hs⟩
  have nm' : (hm : ℝ) ≤ 4700 := by exact_mod_cast nm
  have nf' : (hf : ℝ) ≤ 3390 := by exact_mod_cast nf
  have W1 := W_le HE hE
  have l1 : 1 / 4 ≤ val x / val a := by rw [le_div_iff₀ a0]; linarith only [x1]
  have l2 : val x / val a ≤ 4 := (div_le_iff₀ a0).2 x2
  have D0 : 0 < val x / val a + 1 := by linarith only [l1]
  have w1 : -(3 / 5) ≤ cw (val x / val a) := by unfold cw; rw [le_div_iff₀ D0]; linarith only [l1]
  have w2 : cw (val x / val a) ≤ 3 / 5 := by unfold cw; rw [div_le_iff₀ D0]; linarith only [l2]
  have hz : |wz C.α C.β C.N (val x / val a)| ≤ 2 := by
    rw [hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2]; unfold wz; push_cast; rw [abs_le]; constructor <;> linarith only [w1, w2]
  have hy : (B.a + B.b * wz C.α C.β C.N (val x / val a)) / B.D = cw (val x / val a) - (1 - val T.k) := by
    rw [k2, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2, hB.1, hB.2.1, hB.2.2]; unfold wz; push_cast; ring
  have bd : ∀ {c : ℝ} {Y : ℕ}, |cw (val x / val a)| ≤ c → c * 2 ^ 256 ≤ Y → |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Y := fun h h' => by
    rw [k2, sub_self, sub_zero]; exact (mul_le_mul_of_nonneg_right h (by positivity)).trans h'
  constructor
  · intro h hs
    have l0 : 1 ≤ val x / val a := (one_le_div a0).2 h
    have w0 : 0 ≤ cw (val x / val a) := by unfold cw; exact div_nonneg (by linarith only [l0]) D0.le
    refine temAll_right b hK hA fa fi fx fs hs a1' a2 hi h x2 (by norm_num) (nm.trans (by norm_num)) (nf.trans (by norm_num)) hz hy
      (fun l3 => bd (c := 201 / 401) ?_ hYm) (fun _ => bd (c := 3 / 5) ?_ hYf)
      (fun U hU => ⟨fun l3 => large_mid a1 l0 l3 W1 (hU.trans (by push_cast; exact le_rfl)) (by linarith only [nm']), fun l3 => large_far a1 l0 l2 W1 (hU.trans (by push_cast; exact le_rfl)) (by linarith only [nf'])⟩) HE hW hE
      (HC.ok.right hI hJ h (by rw [hC.2.1]; push_cast; exact x2))
    · have : cw (val x / val a) ≤ 201 / 401 := by unfold cw; rw [div_le_iff₀ D0]; linarith only [l3]
      rw [abs_le]; constructor <;> linarith only [this, w0]
    · rw [abs_le]; constructor <;> linarith only [w2, w0]
  · intro h hs
    have w0 : cw (val x / val a) ≤ 0 := by unfold cw; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [(div_le_one a0).2 h]) D0.le
    refine temAll_left b hK hA fa fi fx fs hs a1' a2 hi x1 h (by norm_num) nl hz hy
      (bd (c := 3 / 5) ?_ hYl) HE hW hE (HC.ok.left hI hJ (by rw [hC.1]; push_cast; linarith only [x1]) h)
    rw [abs_le]; constructor <;> linarith only [w1, w0]

theorem AC.param {K : AC} (hB : 0 < K.B) {a : ℝ} (h1 : 1 / a ≤ (K.A + K.B * 2) / 2 ^ K.i) (h2 : (K.A - K.B * 2) / 2 ^ K.i ≤ 1 / a) :
    ∃ t : ℝ, |t| ≤ 2 ∧ 1 / a = (K.A + K.B * t) / 2 ^ K.i := by
  have B0 : (0 : ℝ) < K.B := by exact_mod_cast hB
  have P : (0 : ℝ) < 2 ^ K.i := by positivity
  rw [le_div_iff₀ P] at h1
  rw [div_le_iff₀ P] at h2
  refine ⟨(1 / a * 2 ^ K.i - K.A) / K.B, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ B0]; linarith only [h2]
  · rw [div_le_iff₀ B0]; linarith only [h1]
  · field_simp; ring

/-- The series path is right on `R a x`. -/
def SerOK (b : Bool) (K : Ker64) (T : FProg) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ {a ia x E El : Binary64}, Fin64 a → Fin64 ia → Fin64 x → |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400 → 0 < val x → (1 / 2 ^ 600 ≤ val x ∨ val a < 16) → R (val a) (val x) →
    ENear E El (val a * phi (val x / val a)) → val E ≤ 745 →
      Close64 (serAll b K T a ia x E El) (igamma (val a) (val x)) 3 ∧ Close64 (comp (serAll b K T a ia x E El)) (igammac (val a) (val x)) 3

/-- The fraction's path is right on `R a x`. -/
def FracOK (b : Bool) (K : Ker64) (T : FProg) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ {a ia x ix E El : Binary64}, Fin64 a → Fin64 ia → Fin64 x → |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400 → Fin64 ix → val ix = Model.roundAt fmt (1 / val x) → val x ≤ 2 ^ 600 → R (val a) (val x) →
    ENear E El (val a * phi (val x / val a)) → val E ≤ 745 →
      Close64 (fracAll b K T a ia x ix E El) (igammac (val a) (val x)) 3 ∧ Close64 (comp (fracAll b K T a ia x ix E El)) (igamma (val a) (val x)) 3

/-- Temme's path is right on `R a x`. -/
def TemPOK (b : Bool) (K : Ker64) (T : TemProg) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ {sg a ia x E El : Binary64}, Fin64 a → Fin64 ia → Fin64 x → Fin64 sg → |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400 → R (val a) (val x) →
    ENear E El (val a * phi (val x / val a)) → (val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) → val E ≤ 745 → TemOK (temAll b K T sg a ia x E El) a x (val sg)

end Mathri.Special.GammaInc
