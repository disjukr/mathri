/-
The binary64 Fresnel integrals from `47/8` to `2^53`: within an ulp (`farF_spec`).
-/
module

public import Mathri.Special.Fresnel.F64.Reduce
import Mathri.Special.Fresnel.F64.FarRun
import Mathri.Special.Fresnel.F64.Quo
import Mathri.F64.Exact
import Mathri.F64.EndsZ
import Mathri.F64.Word
import Mathri.F64.Near
import Mathri.F64.Scale
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Fresnel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The inputs -/

/-- The greatest `1/a`. -/
private def rq (κ : Bool) : ℚ := if κ then 1 / 2 ^ 21 else 8 / 47

private theorem cst_ok : ∀ κ : Bool, rq κ * 2 ^ 256 ≤ rmN κ ∧ (rq κ / 2 ^ 53 + 1 / 2 ^ 200) * 2 ^ 256 ≤ (rA κ).e ∧
    rq κ * (1001 / 4000) * 2 ^ 256 ≤ (hA κ).m ∧ rq κ / 2 ^ 26 * 2 ^ 256 ≤ (dA κ).m ∧ rq κ / 2 ^ 78 * 2 ^ 256 ≤ (dA κ).e := by decide +kernel

private theorem good_r {κ : Bool} {r : Binary64} {R : ℝ} (R0 : 0 < R) (hR : R ≤ rq κ) (fr : Fin64 r) (e : |val r - R| ≤ R / 2 ^ 53 + 1 / 2 ^ 200) :
    (rA κ).Good 1 r R := by
  obtain ⟨c1, c2, -⟩ := cst_ok κ
  replace c1 := (Rat.cast_le (K := ℝ)).2 c1
  replace c2 := (Rat.cast_le (K := ℝ)).2 c2
  push_cast at c1 c2
  refine good_of fr ?_ (by rw [Nat.cast_zero]; positivity) ?_ (fun h => absurd h (lt_irrefl _))
  · rw [abs_of_pos R0]; exact (mul_le_mul_of_nonneg_right hR (by positivity)).trans c1
  · refine (mul_le_mul_of_nonneg_right (e.trans ?_) (by positivity)).trans c2
    exact add_le_add (div_le_div_of_nonneg_right hR (by positivity)) le_rfl

private theorem good_h {κ : Bool} {h : Binary64} {R : ℝ} (hR : R ≤ rq κ) (fh : Fin64 h) (h0 : 0 ≤ val h) (h1 : val h ≤ R * (1001 / 4000))
    (g : κ = false → ∃ k : ℤ, val h * 2 ^ 52 = k) : (hA κ).Good 1 h (val h) := by
  obtain ⟨-, -, c, -⟩ := cst_ok κ
  replace c := (Rat.cast_le (K := ℝ)).2 c
  push_cast at c
  refine good_of fh ?_ (by rw [Nat.cast_zero]; positivity) (by rw [sub_self, abs_zero, zero_mul]; exact Nat.cast_nonneg _) (fun k => ?_)
  · rw [abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right hR (by norm_num))) (by positivity)).trans c
  · cases κ
    · exact g rfl
    · exact absurd k (lt_irrefl _)

private theorem good_d {κ : Bool} {d : Binary64} {R D : ℝ} (hR : R ≤ rq κ) (fd : Fin64 d) (e : |val d - D| ≤ R / 2 ^ 78) (m : |D| ≤ R / 2 ^ 26) :
    (dA κ).Good 1 d D := by
  obtain ⟨-, -, -, c1, c2⟩ := cst_ok κ
  replace c1 := (Rat.cast_le (K := ℝ)).2 c1
  replace c2 := (Rat.cast_le (K := ℝ)).2 c2
  push_cast at c1 c2
  refine good_of fd ?_ (by rw [Nat.cast_zero]; positivity) ?_ (fun h => absurd h (lt_irrefl _))
  · exact (mul_le_mul_of_nonneg_right (m.trans (div_le_div_of_nonneg_right hR (by positivity))) (by positivity)).trans c1
  · exact (mul_le_mul_of_nonneg_right (e.trans (div_le_div_of_nonneg_right hR (by positivity))) (by positivity)).trans c2

/-- What the two ranges add to `RedOK`. -/
def Ext (κ : Bool) (q : Binary64 × Binary64 × BitVec 64) (G : ℝ) : Prop :=
  if κ then val q.2.1 = 0 else G = val q.1 ∧ |val q.2.1| ≤ 1 / 2 ^ 12 ∧ ∃ k : ℤ, val q.1 * 2 ^ 48 = k

private theorem good_q {A : SL.AV} {x : Binary64} {X : ℝ} (M E : ℚ) (c : (A.l = 0 ∧ A.p = 0) ∧ M * 2 ^ 256 ≤ A.m ∧ E * 2 ^ 256 ≤ A.e) (fx : Fin64 x)
    (g : 1074 ≤ A.g ∨ val x = 0) (hm : |X| ≤ M) (he : |val x - X| ≤ E) : A.Good 1 x X := by
  obtain ⟨m, l, e, p, g'⟩ := A
  obtain ⟨⟨c0, cp⟩, c1, c2⟩ := c
  obtain rfl : p = 0 := cp
  obtain rfl : l = 0 := c0
  replace c1 := (Rat.cast_le (K := ℝ)).2 c1
  replace c2 := (Rat.cast_le (K := ℝ)).2 c2
  push_cast at c1 c2
  refine good_of fx ((mul_le_mul_of_nonneg_right hm (by positivity)).trans c1) (by rw [Nat.cast_zero]; positivity)
    ((mul_le_mul_of_nonneg_right he (by positivity)).trans c2) fun h => ?_
  rcases g with g | g
  · exact absurd h (not_lt.2 g)
  · exact ⟨0, by rw [g, zero_mul, Int.cast_zero]⟩

private theorem good_f {κ : Bool} {a : ℝ} {q : Binary64 × Binary64 × BitVec 64} {N : ℤ} {G : ℝ} (h : RedOK a q N G) (x : Ext κ q G) :
    (fT κ).Good 1 (q.1 + q.2.1) (G + val q.2.1) ∧ (lT κ).Good 1 q.2.1 (val q.2.1) ∧ (tT κ).Good 1 (q.1 * d64 wTh) (3 / 2 * G) := by
  obtain ⟨f3, v3⟩ := th_word
  obtain ⟨fg, fl, -, -, hG, hg⟩ := h
  have ag : |val q.1| ≤ 1 / 2 + 1 / 2 ^ 53 := by
    have := abs_add_le (val q.1 - G) G
    rw [sub_add_cancel] at this; linarith only [this, hg, hG]
  obtain ⟨f2, v2⟩ := mul_ok fg f3 (by
    rw [v3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; norm_num at ag ⊢; linarith only [ag])
  have a32 : |3 / 2 * G| ≤ 3 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hG]
  cases κ
  · obtain ⟨rfl, hl, k, hk⟩ := x
    have aF : |val q.1 + val q.2.1| ≤ 1 / 2 + 1 / 2 ^ 12 := (abs_add_le _ _).trans (add_le_add hG hl)
    obtain ⟨f1, v1⟩ := add_ok fg fl (aF.trans (by norm_num))
    have e1 := rn_err (val q.1 + val q.2.1)
    rw [← v1] at e1
    have g : OnGrid (val q.1 * val (d64 wTh)) := by
      have hk' : val q.1 = k * 2 ^ (-48 : ℤ) := by rw [← hk, mul_assoc, show (2 : ℝ) ^ 48 * 2 ^ (-48 : ℤ) = 1 by norm_num, mul_one]
      have kb : |k| ≤ 2 ^ 47 := by
        have : |(k : ℝ)| ≤ 2 ^ 47 := by
          rw [← hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
          exact (mul_le_mul_of_nonneg_right hG (by positivity)).trans (by norm_num)
        exact_mod_cast this
      rw [v3, hk', show (k : ℝ) * 2 ^ (-48 : ℤ) * (3 / 2) = ((3 * k : ℤ) : ℝ) * 2 ^ (-49 : ℤ) by push_cast; norm_num; ring]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      rw [abs_mul, show |(3 : ℤ)| = 3 from rfl]; omega
    rw [roundAt_of_onGrid g, v3] at v2
    refine ⟨good_q (1 / 2 + 1 / 2 ^ 12) (1 / 2 ^ 54 + 1 / 2 ^ 64) (by decide +kernel) f1 (.inl le_rfl) (by push_cast; exact aF) ?_,
      good_q (1 / 2 ^ 12) 0 (by decide +kernel) fl (.inl le_rfl) (by push_cast; exact hl) (by rw [sub_self, abs_zero, Rat.cast_zero]),
      good_q (3 / 4) 0 (by decide +kernel) f2 (.inl le_rfl) (by push_cast; exact a32) (by rw [v2, mul_comm (3 / 2 : ℝ), sub_self, abs_zero, Rat.cast_zero])⟩
    push_cast; refine e1.trans ?_
    norm_num at aF ⊢; linarith only [aF]
  · have x0 : val q.2.1 = 0 := x
    obtain ⟨f1, v1⟩ := add_ok fg fl (by rw [x0, add_zero]; exact ag.trans (by norm_num))
    rw [x0, add_zero, roundAt_of_onGrid (onGrid_val fg)] at v1
    have e2 := rn_err (val q.1 * val (d64 wTh))
    rw [← v2, v3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at e2
    have e3 : |val (q.1 * d64 wTh) - 3 / 2 * G| ≤ 3 / 2 ^ 53 := by
      have t := abs_sub_le (val (q.1 * d64 wTh)) (val q.1 * (3 / 2)) (3 / 2 * G)
      rw [show val q.1 * (3 / 2) - 3 / 2 * G = 3 / 2 * (val q.1 - G) by ring, abs_mul (3 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at t
      norm_num at t e2 hg ag ⊢; linarith only [t, e2, hg, ag]
    rw [x0, add_zero]
    exact ⟨good_q (1 / 2) (1 / 2 ^ 53) (by decide +kernel) f1 (.inl le_rfl) (by push_cast; exact hG) (by rw [v1]; push_cast; exact hg),
      good_q 0 0 (by decide +kernel) fl (.inr x0) (by rw [abs_zero, Rat.cast_zero]) (by rw [x0, sub_self, abs_zero, Rat.cast_zero]),
      good_q (3 / 4) (3 / 2 ^ 53) (by decide +kernel) f2 (.inl le_rfl) (by push_cast; exact a32) (by push_cast; exact e3)⟩

/-! ## The value -/

private theorem hh_word : ∀ s : Bool, (Fin64 (ExecFloat.Binary.ofNatBits (wH ^^^ (if s then 0x8000000000000000#64 else 0#64)).toNat : Binary64)) ∧
    val (ExecFloat.Binary.ofNatBits (wH ^^^ (if s then 0x8000000000000000#64 else 0#64)).toNat : Binary64) = (if s then -1 else 1) * (1 / 2) := by
  intro s
  cases s
  · have h := of_decodes (w := (wH ^^^ (if false then 0x8000000000000000#64 else 0#64)).toNat) (q := 1 / 2) (by decide +kernel)
    exact ⟨h.1, h.2.trans (by push_cast; norm_num)⟩
  · have h := of_decodes (w := (wH ^^^ (if true then 0x8000000000000000#64 else 0#64)).toNat) (q := -1 / 2) (by decide +kernel)
    exact ⟨h.1, h.2.trans (by push_cast; norm_num)⟩

/-- The sum of the errors. -/
private theorem last {V W W' z σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h1 : |V - (1 / 2 + σ * W)| ≤ 11 / 10 / 2 ^ 59) (h2 : |W - W'| ≤ 1 / 20 / 2 ^ 55)
    (h3 : |z - (σ * (1 / 2) + W')| ≤ 7 / 8 / 2 ^ 55) (h4 : |W| ≤ 1 / 8) : |σ * z - V| ≤ ulp V / 2 := by
  have hV : (2 : ℝ) ^ (-2 : ℤ) ≤ |V| := by
    refine le_trans ?_ (le_abs_self V)
    rcases hσ with rfl | rfl <;> rw [abs_le] at h1 h4 <;> norm_num at h1 ⊢ <;> linarith only [h1.1, h4.1, h4.2]
  have u := ulp_ge_pow hV
  norm_num at u
  rcases hσ with rfl | rfl <;> rw [abs_le] at h1 h2 h3 ⊢ <;> norm_num at h1 h2 h3 ⊢ <;> constructor <;>
    linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, u]

/-- The errors of the polynomials of the reduced argument. -/
private theorem diff_W (j : ℕ) {A G s c s' c' : ℝ} (hA : |A| ≤ 57 / 1024) (hG : |G| ≤ 1 / 1024) (hs : |s - s'| ≤ 4 / 5 / 2 ^ 55)
    (hc : |c - c'| ≤ 101 / 100 / 2 ^ 57) (s1 : |s| ≤ 1) (c1 : |c| ≤ 1) : |qV j A G s c - qV j A G s' c'| ≤ 1 / 20 / 2 ^ 55 ∧ |qV j A G s c| ≤ 1 / 8 := by
  have p : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun {x y X Y} h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  unfold qV
  split_ifs
  · refine ⟨?_, (abs_add_le _ _).trans ((add_le_add (p hA c1) (p hG s1)).trans (by norm_num))⟩
    rw [show A * c + G * s - (A * c' + G * s') = A * (c - c') + G * (s - s') by ring]
    exact (abs_add_le _ _).trans ((add_le_add (p hA hc) (p hG hs)).trans (by norm_num))
  · refine ⟨?_, (abs_sub _ _).trans ((add_le_add (p hA s1) (p hG c1)).trans (by norm_num))⟩
    rw [show A * s - G * c - (A * s' - G * c') = A * (s - s') - G * (c - c') by ring]
    exact (abs_sub _ _).trans ((add_le_add (p hA hs) (p hG hc)).trans (by norm_num))

private theorem bits_back (v : Binary64) : (ExecFloat.Binary.ofNatBits (bits64 v).toNat : Binary64) = v := by
  rw [sp64_bits, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The far program**, by a reduction. -/
theorem farJ_spec (b c κ : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 47 / 8 ≤ val a) (h1 : val a ≤ 2 ^ 53)
    (hκ : if κ then 2 ^ 21 ≤ val a else val a ≤ 2 ^ 21) {q : Binary64 × Binary64 × BitVec 64} {N : ℤ} {G : ℝ} (red : RedOK (val a) q N G)
    (x : Ext κ q G) {j : BitVec 64} (hj : (j.toNat : ℤ) % 4 = (N + if c then 1 else 0) % 4) :
    Fin64 (farJ b a q.1 q.2.1 j) ∧ |val (farJ b a q.1 q.2.1 j) - fresnel c (val a)| ≤ ulp (fresnel c (val a)) := by
  have a0 : 0 < val a := by linarith only [h0]
  obtain ⟨⟨fr, er⟩, ⟨fh, h2, h3, h4⟩, fd, ed, md⟩ := rec_spec b fa h0 h1
  have R0 : 0 < 1 / val a := one_div_pos.2 a0
  have hR : 1 / val a ≤ rq κ := by
    cases κ
    · have : (rq false : ℝ) = 8 / 47 := by unfold rq; push_cast; norm_num
      rw [this, div_le_div_iff₀ a0 (by norm_num)]; linarith only [h0]
    · have : (rq true : ℝ) = 1 / 2 ^ 21 := by unfold rq; norm_num
      rw [this]; exact one_div_le_one_div_of_le (by positivity) hκ
  obtain ⟨Gf, Gl, Gt⟩ := good_f red x
  have hF : |G + val q.2.1| ≤ 1 / 2 + 1 / 2 ^ 12 := by
    refine (abs_add_le _ _).trans (add_le_add red.hG ?_)
    cases κ
    · exact x.2.1
    · rw [show val q.2.1 = 0 from x, abs_zero]; positivity
  -- the words of the quadrant
  have sg := sign_word j
  have od := odd_word j
  have hj' : ((j.toNat : ℕ) : ℤ) % 4 = (N + if c then 1 else 0) % 4 := hj
  set neg : Bool := decide (j.toNat % 4 = 0 ∨ j.toNat % 4 = 3) with hneg
  set odd : Bool := decide (j.toNat % 2 = 1) with hodd
  have sg' : ((j + 3#64) &&& 2#64) <<< 62 = if neg then 0x8000000000000000#64 else 0#64 := by
    rw [sg, hneg]; simp only [decide_eq_true_eq]
  obtain ⟨fhh, vhh⟩ := hh_word neg
  have qs : qS j.toNat = if neg then -1 else 1 := by unfold qS; rw [hneg]; simp only [decide_eq_true_eq]
  have Ghh : halfAV.Good 1 (ExecFloat.Binary.ofNatBits (wH ^^^ (if neg then 0x8000000000000000#64 else 0#64)).toNat) ((if neg then -1 else 1) * (1 / 2)) := by
    have e : |((if neg then -1 else 1) * (1 / 2) : ℝ)| = 1 / 2 := by cases neg <;> norm_num
    refine good_of fhh (by rw [e]; push_cast; norm_num) (by rw [e]; push_cast; norm_num) (by rw [vhh, sub_self, abs_zero]; norm_num) fun _ => ?_
    refine ⟨if neg then -1 else 1, ?_⟩
    rw [vhh]; cases neg <;> norm_num
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := com_near (b := b) (κ := κ) (odd := odd) (good_r R0 hR fr er)
    (good_h hR fh h2 h3 (fun k => h4 (by rw [k] at hκ; exact hκ))) (good_d hR fd ed md) Gf Gl Gt Ghh
  -- the program
  have prog : farJ b a q.1 q.2.1 j = ExecFloat.Binary.ofNatBits (bits64 (comF b
      (ExecFloat.Binary.ofNatBits (wH ^^^ (if neg then 0x8000000000000000#64 else 0#64)).toNat) (hi26 (d64 wO.toNat / a) * d64 wQ)
      (auxF b (d64 wO.toNat / a) (hi26 (d64 wO.toNat / a) * d64 wQ) (resF b a (hi26 (d64 wO.toNat / a)) * (d64 wO.toNat / a * d64 wQ))).2.1
      (auxF b (d64 wO.toNat / a) (hi26 (d64 wO.toNat / a) * d64 wQ) (resF b a (hi26 (d64 wO.toNat / a)) * (d64 wO.toNat / a * d64 wQ))).2.2
      (auxF b (d64 wO.toNat / a) (hi26 (d64 wO.toNat / a) * d64 wQ) (resF b a (hi26 (d64 wO.toNat / a)) * (d64 wO.toNat / a * d64 wQ))).1
      (if odd then q.1 * d64 wTh else d64 wO.toNat) (if odd then (trigF b (q.1 + q.2.1) q.2.1).2 else -(trigF b (q.1 + q.2.1) q.2.1).1)
      (if odd then (trigF b (q.1 + q.2.1) q.2.1).1 - d64 wO.toNat else q.1 * d64 wTh + (trigF b (q.1 + q.2.1) q.2.1).2)) ^^^
        (if neg then 0x8000000000000000#64 else 0#64)).toNat := by
    unfold farJ
    simp only [sg']
    by_cases o : j.toNat % 2 = 0
    · have o1 : odd = false := decide_eq_false (by omega)
      simp only [od.2 o, ite_true, o1, Bool.false_eq_true, ite_false]
    · have o1 : odd = true := decide_eq_true (by omega)
      have o2 : ¬ (j &&& 1#64) = 0#64 := fun h => o (od.1 h)
      simp only [o2, ite_false, o1, ite_true]
  rw [prog]
  generalize comF b _ _ _ _ _ _ _ _ = v at z1 z2 ⊢
  -- the reals
  have Q := quad c hj' (by rw [red.sq] : val a ^ 2 = N + (G + val q.2.1)) (aux_near h0)
  obtain ⟨t1, t2⟩ := trig_near hF
  set F := G + val q.2.1 with hFd
  have eA : val (hi26 (d64 wO.toNat / a) * d64 wQ) + (1 / val a / 4 - val (hi26 (d64 wO.toNat / a) * d64 wQ) + 1 / val a * evw fFW ((1 / val a) ^ 4)) = PF (val a) := by
    unfold PF; ring
  have eS : 3 / 2 * G + (F * evw tSW (F ^ 2) + val q.2.1 * (3 / 2)) = sT F := by unfold sT; rw [hFd]; ring
  rw [eA] at z3 z4
  rw [eS, show (1 / val a) ^ 3 * evw fGW ((1 / val a) ^ 4) = PG (val a) from rfl] at z3
  rw [show (1 / val a) ^ 3 * evw fGW ((1 / val a) ^ 4) = PG (val a) from rfl] at z5
  obtain ⟨w1, w2⟩ := diff_W j.toNat z4 z5 t1 t2 (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  have hσ : qS j.toNat = 1 ∨ qS j.toNat = -1 := by unfold qS; split_ifs <;> simp
  have e3 : (if odd then PF (val a) * sT F + PG (val a) * (mT F - 1) else PF (val a) * (1 - mT F) + PG (val a) * sT F) =
      qV j.toNat (PF (val a)) (PG (val a)) (sT F) (1 - mT F) := by
    unfold qV
    by_cases o : j.toNat % 2 = 0
    · have o1 : odd = false := decide_eq_false (by omega)
      simp only [o1, Bool.false_eq_true, ite_false, o, ite_true]
    · have o1 : odd = true := decide_eq_true (by omega)
      simp only [o1, ite_true, o, ite_false]; ring
  rw [e3, ← qs] at z3
  have L := last hσ Q w1 z3 w2
  have back := bits_back v
  -- the sign
  have sv : Fin64 (ExecFloat.Binary.ofNatBits (bits64 v ^^^ (if neg then 0x8000000000000000#64 else 0#64)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (bits64 v ^^^ (if neg then 0x8000000000000000#64 else 0#64)).toNat : Binary64) = Model.roundAt fmt (qS j.toNat * z) := by
    cases hn : neg
    · rw [qs, hn]
      simp only [Bool.false_eq_true, ite_false, one_mul, BitVec.xor_zero]
      rw [back]; exact ⟨z2, z1⟩
    · rw [qs, hn]
      simp only [ite_true]
      obtain ⟨g1, g2⟩ := val_xor_sign (bits64 v) (by rw [back]; exact z2)
      rw [back, z1] at g2
      exact ⟨g1, by rw [g2, neg_one_mul]; exact (Model.roundAt_neg fmt z .nearest).symm⟩
  exact ⟨sv.1, by rw [sv.2]; exact faithful L⟩

/-- **From `47/8` to `2^53`.** -/
theorem farF_spec (b c : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 47 / 8 ≤ val a) (h1 : (bits64 a).toNat < w53.toNat) :
    Fin64 (farF b c a) ∧ |val (farF b c a) - fresnel c (val a)| ≤ ulp (fresnel c (val a)) := by
  have hw := h1
  rw [sp64_bits] at hw
  obtain ⟨p1, p2, p3⟩ := pos_word fa (le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by linarith only [h0]))
  have a2 : val a ≤ 2 ^ 53 := by
    have := wordAbs_lt p2 hw
    rw [show wordAbs w53.toNat = 2 ^ 53 by unfold wordAbs; rw [show w53.toNat = 1076 * 2 ^ 52 from rfl]; norm_num] at this
    rw [p3]; exact this.le
  have w21v : wordAbs w21.toNat = 2 ^ 21 := by unfold wordAbs; rw [show w21.toNat = 1044 * 2 ^ 52 from rfl]; norm_num
  have jq : ∀ {n : BitVec 64} {N : ℤ}, (n.toNat : ℤ) % 4 = N % 4 → ((if c then n + 1#64 else n).toNat : ℤ) % 4 = (N + if c then 1 else 0) % 4 := fun {n N} h => by
    cases c
    · simp only [Bool.false_eq_true, ite_false, add_zero]; exact h
    · simp only [ite_true]
      rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
      have := n.isLt
      omega
  by_cases h : (bits64 a).toNat < w21.toNat
  · have a3 : val a < 2 ^ 21 := by
      rw [sp64_bits] at h; rw [p3, ← w21v]; exact wordAbs_lt p2 h
    have a4 : val a ≤ 2 ^ 21 - 1 / 2 ^ 32 := by
      by_cases k : val a < 2 ^ 20
      · exact k.le.trans (by norm_num)
      · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) 20 (by rw [abs_of_pos (by linarith only [h0])]; norm_num; norm_num at k; exact k)
        have e : (2 : ℝ) ^ (20 - 52 : ℤ) = 1 / 2 ^ 32 := by norm_num
        rw [e] at hn
        have n1 : (n : ℝ) < 2 ^ 53 := by
          have : (n : ℝ) = val a * 2 ^ 32 := by rw [hn]; field_simp
          rw [this]; exact (mul_lt_mul_of_pos_right a3 (by positivity)).trans_eq (by norm_num)
        have n2 : n ≤ 2 ^ 53 - 1 := by
          have : n < 2 ^ 53 := by exact_mod_cast n1
          omega
        have n3 : (n : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast n2
        rw [hn, mul_one_div, div_le_iff₀ (by positivity)]
        exact n3.trans (le_of_eq (by norm_num))
    obtain ⟨N, red, r1, r2⟩ := redF_spec b fa h0 a4
    have e : farF b c a = farJ b a (redF b a).1 (redF b a).2.1 (if c then (redF b a).2.2 + 1#64 else (redF b a).2.2) := by
      unfold farF; rw [ite_eq_left h]
    rw [e]
    exact farJ_spec b c false fa h0 a2 a3.le red ⟨rfl, r1, r2⟩ (jq red.n)
  · have h' : w21.toNat ≤ (bits64 a).toNat := not_lt.1 h
    obtain ⟨N, G, red, r1⟩ := redI_spec h' h1
    have va : wordAbs (bits64 a).toNat = val a := by rw [sp64_bits, p3]
    rw [va] at red
    have a3 : 2 ^ 21 ≤ val a := by
      rw [← va, ← w21v]
      rcases eq_or_lt_of_le h' with q | q
      · rw [q]
      · exact (wordAbs_lt (by decide) q).le
    have e : farF b c a = farJ b a (redI (bits64 a)).1 (redI (bits64 a)).2.1 (if c then (redI (bits64 a)).2.2 + 1#64 else (redI (bits64 a)).2.2) := by
      unfold farF; rw [ite_eq_right h]
    rw [e]
    exact farJ_spec b c true fa h0 a2 a3 red r1 (jq red.n)

end Mathri.Special.Fresnel.F64
