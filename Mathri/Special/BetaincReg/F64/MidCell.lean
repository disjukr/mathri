/-
The program's table of `F(n, b, t)` in one cell of `t` and `b`: its rounding errors (`mid_cell`) and its distance from the tables of
`Mathri.Special.BetaincReg.F64.MidOK` (`mid_appr`, `mid_fin`).
-/
module

public import Mathri.Special.BetaincReg.F64.MidArg
public import Mathri.Special.BetaincReg.F64.MidOK
public import Mathri.Special.BetaincReg.F64.MidProgOK
public import Mathri.Special.BetaincReg.F64.MidProg
import Mathri.Special.BetaincReg.F64.Cert.MidW
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {B n : Binary64} {t : Pair} {N T : ℝ}

/-- The program's polynomial at `T`, `B` and `N`, with its rounding errors, in one cell and for `B` in a range `Y`. -/
theorem mid_cell {b : Bool} {l h s e sl lo : ℕ} {κ : ℝ} {Y : Iv} (hL : lBox sl lo 493 ⟨800, 29, 17, ⟨l, h, 1000, 1000⟩, Y, ⟨0, 0, 1, 0⟩⟩ = true) (inY : Y.In (val B))
    (hR : mdE b (s * 2 ^ 256 / 1000) (e * 2 ^ 196) = true) (hs : s ≤ 1100) (hsl : sl ≤ 100) (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) (fn : Fin64 n)
    (N0 : 0 ≤ N) (N1 : N ≤ 4 / 225) (hn : |val n - N| ≤ 9 / 8 / 2 ^ 51 * N + 1 / 2 ^ 60) (ht : Da (1 / 2 ^ 88) t T) (T0 : 1 / 8 ≤ T) (T1 : T ≤ 667 / 1000)
    (h1 : (l : ℝ) / 1000 + 1 / 10000 ≤ T) (h2 : T ≤ h / 1000 - 1 / 10000) (h3 : |4 * T - 101 / 64| ≤ s / 1000 - 1 / 10000)
    (hκ : (e : ℝ) / 128 + sl / 100 * (sg T / 4) ≤ κ * (lo / 1000 - 1 / 500)) (κ0 : 0 ≤ κ) :
    Da (κ / 2 ^ 53 * mdP T (val B) N) (mdPr b B n t) (mdP T (val B) N) ∧ (lo : ℝ) / 1000 - 1 / 500 ≤ mdP T (val B) N ∧ mdP T (val B) N ≤ 8 := by
  obtain ⟨f2, e2⟩ := mdS2_ok ht T0 T1
  have sg3 : sg T / 2 ^ 53 ≤ 1 / 2 ^ 51 := by unfold sg; split_ifs <;> norm_num
  have sg0 : 0 ≤ sg T := by unfold sg; split_ifs <;> norm_num
  have e3 := e2.trans sg3
  have S1 : (s : ℝ) / 1000 - 1 / 2 ^ 200 ≤ ((s * 2 ^ 256 / 1000 : ℕ) : ℝ) / 2 ^ 256 := by
    have : s * 2 ^ 256 < (s * 2 ^ 256 / 1000 + 1) * 1000 := by have := Nat.lt_div_mul_add (a := s * 2 ^ 256) (b := 1000) (by norm_num); omega
    have k : (s : ℝ) * 2 ^ 256 < (((s * 2 ^ 256 / 1000 : ℕ) : ℝ) + 1) * 1000 := by exact_mod_cast this
    rw [le_div_iff₀ (by positivity)]
    norm_num at k ⊢; linarith only [k]
  have S2 : ((s * 2 ^ 256 / 1000 : ℕ) : ℝ) / 2 ^ 256 ≤ 3 / 2 := by
    have : s * 2 ^ 256 / 1000 * 1000 ≤ 1100 * 2 ^ 256 := (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_right _ hs)
    have k : ((s * 2 ^ 256 / 1000 : ℕ) : ℝ) * 1000 ≤ 1100 * 2 ^ 256 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    generalize ((s * 2 ^ 256 / 1000 : ℕ) : ℝ) = q at k ⊢
    norm_num at k ⊢; linarith only [k]
  have b1 : |4 * T - 101 / 64| ≤ ((s * 2 ^ 256 / 1000 : ℕ) : ℝ) / 2 ^ 256 := by refine le_trans ?_ S1; refine h3.trans ?_; norm_num; linarith only
  have b2 : |val (mdS2 t)| ≤ ((s * 2 ^ 256 / 1000 : ℕ) : ℝ) / 2 ^ 256 := by
    have := abs_add_le (val (mdS2 t) - (4 * T - 101 / 64)) (4 * T - 101 / 64)
    rw [sub_add_cancel] at this
    refine le_trans ?_ S1
    norm_num at e3 ⊢; linarith only [this, e3, h3]
  obtain ⟨r1, r2, r3⟩ := mdF_err hR S2 (mdS0_ok fB B0 B1) (mdS1_ok fn N0 N1 hn) f2 b2 b1 e3
  -- the slope
  have inZ : (⟨0, 0, 1, 0⟩ : Iv).In 0 := by simpa using Iv.in_pt 0 (q := 1) one_pos
  have sp : ∀ x ∈ Set.Ico ((l : ℝ) / 1000) (h / 1000), _ := fun x hx =>
    lBox_spec kW hL (by norm_num) inZ (t := x) (B := val B) (Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [hx.1])
        (by push_cast; linarith only [hx.2])) inY
  obtain ⟨x, ex⟩ : ∃ x, x = (val (mdS2 t) + 101 / 64) / 4 := ⟨_, rfl⟩
  have ex' : val (mdS2 t) = 4 * x - 101 / 64 := by rw [ex]; ring
  have dx : |x - T| ≤ sg T / 4 / 2 ^ 53 := by
    rw [ex', show 4 * x - 101 / 64 - (4 * T - 101 / 64) = 4 * (x - T) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at e2
    rw [div_right_comm]; linarith only [e2]
  have dx' : |x - T| ≤ 1 / 2 ^ 53 := dx.trans (by rw [div_right_comm]; norm_num at sg3 ⊢; linarith only [sg3])
  obtain ⟨y1, y2⟩ := abs_le.1 dx'
  have inT : T ∈ Set.Ico ((l : ℝ) / 1000) (h / 1000) := ⟨by linarith only [h1], by linarith only [h2]⟩
  have inx : x ∈ Set.Ico ((l : ℝ) / 1000) (h / 1000) := by norm_num at y1 y2; exact ⟨by linarith only [h1, y1], by linarith only [h2, y2]⟩
  have hD : ∀ x ∈ Set.Ico ((l : ℝ) / 1000) (h / 1000), ∃ f', HasDerivAt (fun t => mdM (2 * val B - 1) (4 * t - 101 / 64)) f' x ∧ |f'| ≤ sl / 100 := fun x hx =>
      (sp x hx).1
  have mv : |mdM (2 * val B - 1) (4 * x - 101 / 64) - mdM (2 * val B - 1) (4 * T - 101 / 64)| ≤ sl / 100 * |x - T| := by
    choose! f' q1 q2 using hD
    exact (convex_Ico _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => mdM (2 * val B - 1) (4 * t - 101 / 64))
      (fun y hy => (q1 y hy).hasDerivWithinAt) (fun y hy => q2 y hy) inT inx
  have low := (sp T inT).2
  rw [ex'] at r1 r3
  have eP : mdP T (val B) N = mdM (2 * val B - 1) (4 * T - 101 / 64) + (112 * N - 1) * mdW (2 * val B - 1) (112 * N - 1) (4 * T - 101 / 64) := rfl
  obtain ⟨w1, w2⟩ := abs_le.1 r2
  have lowP : (lo : ℝ) / 1000 - 1 / 500 ≤ mdP T (val B) N := by rw [eP]; linarith only [low, w1]
  have mv' := mv.trans (mul_le_mul_of_nonneg_left dx (by positivity))
  refine ⟨(r1.to (Y := mdP T (val B) N) (F := sl / 100 * (sg T / 4 / 2 ^ 53)) ?_).mono ?_, lowP, ?_⟩
  · rw [eP]; refine le_trans (le_of_eq ?_) mv'; congr 1; ring
  · have := mul_le_mul_of_nonneg_left lowP κ0
    have k := hκ.trans this
    have k2 := div_le_div_of_nonneg_right k (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    push_cast
    refine le_trans (le_of_eq ?_) (k2.trans (le_of_eq ?_)) <;> ring
  · have sl0 : (sl : ℝ) / 100 * (sg T / 4 / 2 ^ 53) ≤ 1 := by
      have a : sg T / 4 / 2 ^ 53 ≤ 1 / 2 ^ 53 := by rw [div_right_comm]; norm_num at sg3 ⊢; linarith only [sg3]
      have c : (sl : ℝ) / 100 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast hsl
      exact (mul_le_mul c a (by positivity) (by norm_num)).trans (by norm_num)
    obtain ⟨m1, m2⟩ := abs_le.1 mv'
    have := (abs_le.1 r3).2
    rw [eP]; linarith only [this, m1, sl0]

/-- The program's polynomial against a table. -/
theorem mid_appr {P : List (List (List ℤ))} {K T' T'' : ℕ} {l h q g : ℤ} {b0 d0 e0 : ℕ} {B : ℝ} (B0 : 0 < B) (B1 : B ≤ 1) (N0 : 0 ≤ N) (N1 : N ≤ 4 / 225)
    (h0 : nBox P K T' ⟨b0, d0, e0, ⟨l, h, q, g⟩, ⟨1, 0, 2, 1⟩, ⟨0, 1, 1, 56⟩⟩ = true) (h1 : nBox P K T'' ⟨b0, d0, e0, ⟨l, h, q, g⟩, ⟨1, 1, 1, 2⟩, ⟨0, 1, 1, 56⟩⟩ = true)
    (hb : 0 < b0) (hq : 0 < q) (hg : 0 < g) (t1 : (l : ℝ) ≤ T * q) (t2 : T * g < h) : |mR P N B T - mdP T B N| * K ≤ mR P N B T := by
  have inT : (⟨l, h, q, g⟩ : Iv).In T := Iv.in_up hq hg t1 t2
  have inN : (⟨0, 1, 1, 56⟩ : Iv).In N := Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [N0]) (by push_cast; linarith only [N1])
  rcases le_or_gt B (1 / 2) with c | c
  · exact nBox_spec kW h0 hb inT (Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [c]) (by push_cast; linarith only [B0])) inN
  · exact nBox_spec kW h1 hb inT (Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [B1]) (by push_cast; linarith only [c])) inN

/-- From the program's polynomial to a table: the relative errors `κ` and `δ`, in `2^-53`, add up. -/
theorem mid_fin {q : Pair} {P : List (List (List ℤ))} {K : ℕ} {B κ δ δ' : ℝ} (p1 : Da (κ / 2 ^ 53 * mdP T B N) q (mdP T B N)) (p2 : 458 / 1000 ≤ mdP T B N)
    (p3 : mdP T B N ≤ 8) (k0 : 0 ≤ κ) (k1 : κ ≤ 5) (δ0 : 0 ≤ δ') (hK : 1 ≤ δ' / 2 ^ 53 * K) (hδ : δ' ≤ δ) (i1 : δ ≤ 1)
    (h : |mR P N B T - mdP T B N| * K ≤ mR P N B T) :
    45 / 100 ≤ mR P N B T ∧ mR P N B T ≤ 9 ∧ Da ((κ + δ + 1 / 100) / 2 ^ 53 * mR P N B T) q (mR P N B T) := by
  generalize mR P N B T = f at *
  generalize mdP T B N = g at *
  have f0 : 0 ≤ f := (by positivity : (0 : ℝ) ≤ |f - g| * K).trans h
  have d' : |f - g| ≤ δ' / 2 ^ 53 * f := by
    have k1 := mul_le_mul_of_nonneg_left hK (abs_nonneg (f - g))
    have k2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ δ' / 2 ^ 53)
    linarith only [k1, k2]
  have d : |f - g| ≤ δ / 2 ^ 53 * f := d'.trans (by gcongr)
  have d2' : |f - g| ≤ 1 / 2 ^ 53 * f := d.trans (by gcongr)
  obtain ⟨d1, d2⟩ := abs_le.1 d2'
  have f1 : 45 / 100 ≤ f := by norm_num at d1; linarith only [d1, p2, f0]
  have f2 : f ≤ 9 := by norm_num at d2; linarith only [d2, p3]
  refine ⟨f1, f2, (p1.to (Y := f) (F := δ / 2 ^ 53 * f) (by rw [abs_sub_comm]; exact d)).mono ?_⟩
  have g1 : g ≤ (1 + 1 / 2 ^ 53) * f := by linarith only [d1]
  have g2 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ κ / 2 ^ 53)
  have g3 := mul_le_mul_of_nonneg_right k1 f0
  norm_num at g2 ⊢; linarith only [g2, g3, f0]

end Mathri.Special.BetaincReg.F64
