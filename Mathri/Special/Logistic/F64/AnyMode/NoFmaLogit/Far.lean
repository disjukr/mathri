/-
The main arm of `Mathri.Special.Logistic.F64.AnyMode.ltF`: `q = x/(1 - x)`, its lack `c`, and
`log q + c`.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogit.Main
import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogit.Parts
import Mathri.Log.F64.AnyMode.NoFma.Sizes
import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.Log.F64.CR.FastData
import Mathri.Log.F64.CR.NoFma.Data
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Ends
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.ModeDiv
import Mathri.F64.ModeOut
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Exprel.F64.AnyMode Mathri.Log
  Mathri.Log.LFN Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **`c` is `log(1 + ρ)`** for the rest `ρ` of the quotient. -/
theorem lack (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 400 ≤ val x) (h1 : val x < 1) :
    Fin64 (ltQn m x) ∧ Fin64 (ltC m x) ∧ 1 / 2 ^ 402 ≤ val (ltQn m x) ∧
      |val (ltC m x)| ≤ 1 / 2 ^ 46 ∧
      |logit (val x) - Real.log (val (ltQn m x)) - val (ltC m x)| ≤ 1 / 2 ^ 68 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  push_cast at v1
  have gx := onGrid_val fx
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have c200 : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
  have four : (4 : ℝ) ≤ 2 ^ 200 :=
    le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have rel : ∀ z : ℝ, 1 / 2 ^ 500 ≤ |z| → |Model.roundAt fmt z m - z| ≤ |z| / 2 ^ 52 := by
    intro z hz
    have := qm_rel m (z := z) (tiny_le hz)
    rwa [one_div_mul_eq_div] at this
  -- `d`
  have gx1 : 1 / 2 ^ 53 ≤ 1 - val x := by
    have := above_m1 (onGrid_neg gx) (by linarith only [h1] : -1 < -val x)
    linarith only [this]
  have x10 : 0 < 1 - val x := lt_of_lt_of_le (by positivity) gx1
  obtain ⟨fd, vd⟩ := subM_spec m f1 fx (by
    rw [v1, abs_of_pos x10]; exact big1 (by linarith only [x0, c200]))
  obtain ⟨d, hd⟩ : ∃ v, v = ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wOne) x m := ⟨_, rfl⟩
  rw [← hd, v1] at vd; rw [← hd] at fd
  have ed1 : |val d - (1 - val x)| ≤ (1 - val x) / 2 ^ 52 := by
    have := rel (1 - val x) (by
      rw [abs_of_pos x10]; exact (tn (by norm_num)).trans gx1)
    rwa [← vd, abs_of_pos x10] at this
  have d1 := abs_le.1 ed1
  have small52 : (1 - val x) / 2 ^ 52 ≤ (1 - val x) / 2 :=
    div_le_div_of_nonneg_left x10.le (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  have dlo : (1 - val x) / 2 ≤ val d := by linarith only [d1.1, small52]
  have dhi : val d ≤ 1 := by
    have := Model.roundAt_mono fmt (show 1 - val x ≤ 1 by linarith only [x0]) m
    rwa [roundAtM_of_onGrid m onGrid_one, ← vd] at this
  have d0 : 0 < val d := by linarith only [dlo, x10]
  have d54 : 1 / 2 ^ 54 ≤ val d := by
    have e : (1 : ℝ) / 2 ^ 54 = (1 / 2 ^ 53) / 2 := by ring
    have := div_le_div_of_nonneg_right gx1 (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [this, e, dlo]
  -- `ed` is the rest `1 - x - d`
  obtain ⟨e, he⟩ : ∃ v, v = ExecFloat.Binary.sub (ExecFloat.Binary.sub
      (ExecFloat.Binary.ofNatBits wOne) d m) x m := ⟨_, rfl⟩
  have E : Fin64 e ∧ |val e - (1 - val x - val d)| ≤ (if val x < 1 / 2 then 1 / 2 ^ 103 else 0) ∧
      |val e| ≤ 1 / 2 ^ 50 := by
    by_cases c : val x < 1 / 2
    · have dhalf : 1 / 2 ≤ val d := by
        have := Model.roundAt_mono fmt (show (2 : ℝ) ^ (-1 : ℤ) ≤ 1 - val x by
          rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [c]) m
        rwa [roundAtM_of_onGrid m (by simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num)),
          ← vd, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at this
      have g1d : OnGrid (1 - val d) := by
        rw [← sterbenz onGrid_one (onGrid_val fd) (by linarith only [dhalf])
          (by linarith only [dhi])]
        exact onGrid_roundAt _
      obtain ⟨f2, v2⟩ := subM_exact m f1 fd (by
        rw [v1, abs_of_nonneg (by linarith only [dhi])]
        exact big1 (by linarith only [d0, c200])) (by rw [v1]; exact g1d)
      rw [v1] at v2
      have z : |1 - val x - val d| ≤ 1 / 2 ^ 52 := by
        rw [abs_sub_comm]
        refine ed1.trans (div_le_div_of_nonneg_right (by linarith only [x0]) (by positivity))
      have z' : (1 : ℝ) / 2 ^ 52 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have eq : val (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wOne) d m) - val x =
          1 - val x - val d := by rw [v2]; ring
      obtain ⟨f3, v3⟩ := subM_spec m f2 fx (by
        rw [eq]; exact big1 (z.trans (z'.trans c200)))
      rw [← he, eq] at v3; rw [← he] at f3
      have err : |val e - (1 - val x - val d)| ≤ 1 / 2 ^ 103 := by
        rw [v3]
        refine (qm_err m _).trans ?_
        have a := mul_le_mul_of_nonneg_left z (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
        have c1 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 52) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 103 := by
          have h1 := tn (a := 200) (b := 1000) (by norm_num)
          have h2 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 52) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 103 := by norm_num
          linarith only [h1, h2]
        linarith only [a, c1]
      refine ⟨f3, by rwa [ite_eq_left c], ?_⟩
      have a := abs_add_le (1 - val x - val d) (val e - (1 - val x - val d))
      rw [add_sub_cancel] at a
      have c1 : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 103 ≤ 1 / 2 ^ 50 := by norm_num
      linarith only [a, z, err, c1]
    · have xh := not_lt.1 c
      have g1x : OnGrid (1 - val x) := by
        rw [← sterbenz onGrid_one gx (by linarith only [xh]) (by linarith only [h1])]
        exact onGrid_roundAt _
      have dex : val d = 1 - val x := by rw [vd, roundAtM_of_onGrid m g1x]
      have e1 : (1 : ℝ) - val d = val x := by rw [dex]; ring
      obtain ⟨f2, v2⟩ := subM_exact m f1 fd (by
        rw [v1, e1, abs_of_pos x0]; exact big1 (by linarith only [h1, c200]))
        (by rw [v1, e1]; exact gx)
      rw [v1, e1] at v2
      have eq : val (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wOne) d m) - val x = 0 := by
        rw [v2, sub_self]
      obtain ⟨f3, v3⟩ := subM_exact m f2 fx (by rw [eq, abs_zero]; exact (two_zpow_pos _).le)
        (by rw [eq]; exact onGrid_zero)
      rw [← he, eq] at v3; rw [← he] at f3
      have z : 1 - val x - val d = 0 := by rw [dex]; ring
      refine ⟨f3, by rw [ite_eq_right c, z, sub_zero, v3, abs_zero], ?_⟩
      rw [v3, abs_zero]; positivity
  obtain ⟨fe, ee, eb⟩ := E
  -- `q`
  have r0 : 0 < val x / val d := div_pos x0 d0
  have rlo : val x ≤ val x / val d := by
    rw [le_div_iff₀ d0]; exact mul_le_of_le_one_right x0.le dhi
  have rhi : val x / val d ≤ 2 ^ 54 := by
    rw [div_le_iff₀ d0]
    have := mul_le_mul_of_nonneg_left d54 (by positivity : (0 : ℝ) ≤ 2 ^ 54)
    have c : (2 : ℝ) ^ 54 * (1 / 2 ^ 54) = 1 := by norm_num
    linarith only [this, c, h1]
  have c54 : (2 : ℝ) ^ 54 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fq, vq⟩ := divM_spec m fx fd d0.ne' (by
    rw [abs_of_pos r0]; exact big1 (rhi.trans c54))
  obtain ⟨q, hq⟩ : ∃ v, v = ExecFloat.Binary.div x d m := ⟨_, rfl⟩
  rw [← hq] at fq vq
  have eq1 : |val q - val x / val d| ≤ val x / val d / 2 ^ 52 := by
    have := rel (val x / val d) (by
      rw [abs_of_pos r0]; exact ((tn (by norm_num)).trans h0).trans rlo)
    rwa [← vq, abs_of_pos r0] at this
  have q1 := abs_le.1 eq1
  have rs : val x / val d / 2 ^ 52 ≤ val x / val d / 2 ^ 2 :=
    div_le_div_of_nonneg_left r0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have qlo : val x / 4 * 3 ≤ val q := by linarith only [q1.1, rs, rlo, r0]
  have q0 : 0 < val q := by linarith only [qlo, x0]
  have qhi : val q ≤ 2 ^ 55 := by
    have : (2 : ℝ) ^ 55 = 2 * 2 ^ 54 := by norm_num
    linarith only [q1.2, rs, rhi, r0, this]
  have qlo2 : 1 / 2 ^ 402 ≤ val q := by
    have e1 : (1 : ℝ) / 2 ^ 400 / 4 = 1 / 2 ^ 402 := by ring
    have := div_le_div_of_nonneg_right h0 (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [this, e1, qlo, x0]
  have qd : |val x - val q * val d| ≤ val x / 2 ^ 52 := by
    have e1 : val x - val q * val d = -((val q - val x / val d) * val d) := by
      rw [sub_mul, div_mul_cancel₀ _ d0.ne']; ring
    rw [e1, abs_neg, abs_mul, abs_of_pos d0]
    refine (mul_le_mul_of_nonneg_right eq1 d0.le).trans (le_of_eq ?_)
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ d0.ne']
  -- `r = x - q*d`
  have qdx : val q * val d ≤ val x * 2 := by
    have := (abs_le.1 qd).1
    have s : val x / 2 ^ 52 ≤ val x := div_le_self x0.le (one_le_pow₀ (by norm_num))
    linarith only [this, s]
  obtain ⟨frf, er⟩ := resid m fx fd fq h0 h1 d54 dhi qlo2 qhi qd
  obtain ⟨r, hr⟩ : ∃ v, v = ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub
      (ExecFloat.Binary.sub x (ExecFloat.Binary.mul (hi q 27) (hi d 27) m) m)
      (ExecFloat.Binary.mul (hi q 27) (ExecFloat.Binary.sub d (hi d 27) m) m) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.sub q (hi q 27) m) (hi d 27) m) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.sub q (hi q 27) m)
        (ExecFloat.Binary.sub d (hi d 27) m) m) m := ⟨_, rfl⟩
  rw [← hr] at frf er
  have xbig : ∀ k : ℕ, val x / 2 ^ k ≤ 1 := fun k =>
    (div_le_self x0.le (one_le_pow₀ (by norm_num))).trans h1.le
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ val x / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by positivity))
    rw [div_div, ← pow_add]
    exact tn (by norm_num)
  have step : ∀ a b : Binary64, Fin64 a → Fin64 b → ∀ k : ℕ, 20 ≤ k → k ≤ 500 →
      |val a - val b| ≤ val x / 2 ^ k →
      Fin64 (ExecFloat.Binary.sub a b m) ∧
        |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤ val x / 2 ^ (k + 51) := by
    intro a b fa fb k hk hk' h
    obtain ⟨f, v⟩ := subM_spec m fa fb (big1 (h.trans ((xbig _).trans c200)))
    refine ⟨f, ?_⟩
    rw [v]
    refine (qm_err m _).trans ?_
    have a1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have e1 : 1 / 2 ^ 52 * (val x / 2 ^ k) = val x / 2 ^ (k + 51) / 2 := by
      rw [pow_add]; ring
    have e2 : (1 : ℝ) / 2 ^ 1000 ≤ val x / 2 ^ (k + 51) / 2 := by
      have e3 : val x / 2 ^ (k + 51) / 2 = val x / 2 ^ (k + 52) := by
        rw [pow_add, pow_add]; ring
      rw [e3]
      refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by positivity))
      rw [div_div, ← pow_add]
      exact tn (by omega)
    linarith only [a1, e1, e2]
  -- `q * ed`, `t = r - q * ed`, `c = t / x`
  have qx : val q * (if val x < 1 / 2 then 1 / 2 ^ 103 else 0) ≤ val x / 2 ^ 100 := by
    split_ifs with c
    · have dh2 : 1 / 2 ≤ val d := by
        have := Model.roundAt_mono fmt (show (2 : ℝ) ^ (-1 : ℤ) ≤ 1 - val x by
          rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [c]) m
        rwa [roundAtM_of_onGrid m (by simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num)),
          ← vd, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at this
      have q4 : val q ≤ val x * 4 := by
        have a := mul_le_mul_of_nonneg_left dh2 q0.le
        linarith only [a, qdx]
      have := mul_le_mul_of_nonneg_right q4 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 103)
      have c2 : (4 : ℝ) / 2 ^ 103 ≤ 1 / 2 ^ 100 := by norm_num
      have := mul_le_mul_of_nonneg_left c2 x0.le
      linarith only [‹val q * (1 / 2 ^ 103) ≤ val x * 4 * (1 / 2 ^ 103)›, this]
    · rw [mul_zero]; positivity
  have qe : |val q * val e - val q * (1 - val x - val d)| ≤ val x / 2 ^ 100 := by
    rw [← mul_sub, abs_mul, abs_of_pos q0]
    exact (mul_le_mul_of_nonneg_left ee q0.le).trans qx
  have qe0 : |val q * (1 - val x - val d)| ≤ val x / 2 ^ 50 := by
    rw [abs_mul, abs_of_pos q0]
    have a : |1 - val x - val d| ≤ val d / 2 ^ 51 := by
      rw [abs_sub_comm]
      refine ed1.trans ?_
      have := div_le_div_of_nonneg_right (show 1 - val x ≤ 2 * val d by linarith only [dlo])
        (by positivity : (0 : ℝ) ≤ 2 ^ 52)
      have e1 : 2 * val d / 2 ^ 52 = val d / 2 ^ 51 := by ring
      linarith only [this, e1]
    refine (mul_le_mul_of_nonneg_left a q0.le).trans ?_
    have := div_le_div_of_nonneg_right qdx (by positivity : (0 : ℝ) ≤ 2 ^ 51)
    have e1 : val q * (val d / 2 ^ 51) = val q * val d / 2 ^ 51 := by ring
    have e2 : val x * 2 / 2 ^ 51 = val x / 2 ^ 50 := by ring
    linarith only [this, e1, e2]
  have qed : |val q * val e| ≤ val x / 2 ^ 49 := by
    have a := abs_add_le (val q * (1 - val x - val d))
      (val q * val e - val q * (1 - val x - val d))
    rw [add_sub_cancel] at a
    have c : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 49 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, qe, qe0, this]
  obtain ⟨f5, v5⟩ := mulM_spec m fq fe (big1 (qed.trans ((xbig _).trans c200)))
  obtain ⟨p5, h5⟩ : ∃ v, v = ExecFloat.Binary.mul q e m := ⟨_, rfl⟩
  rw [← h5] at f5 v5
  have e5 : |val p5 - val q * val e| ≤ val x / 2 ^ 100 := by
    rw [v5]
    refine (qm_err m _).trans ?_
    have a := mul_le_mul_of_nonneg_left qed (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have c : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 49) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 100 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, this, tiny]
  have t5 : |val r - val p5| ≤ val x / 2 ^ 48 := by
    have a := abs_sub (val r) (val p5)
    have b := abs_add_le (val x - val q * val d) (val r - (val x - val q * val d))
    rw [add_sub_cancel] at b
    have d5 := abs_add_le (val q * val e) (val p5 - val q * val e)
    rw [add_sub_cancel] at d5
    have c : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 69 + 1 / 2 ^ 49 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 48 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, b, d5, this, qd, er, qed, e5]
  obtain ⟨ftt, et⟩ := step r p5 frf f5 48 (by norm_num) (by norm_num) t5
  obtain ⟨t, ht⟩ : ∃ v, v = ExecFloat.Binary.sub r p5 m := ⟨_, rfl⟩
  rw [← ht] at ftt et
  obtain ⟨N', hN⟩ : ∃ N', N' = val x - val q * (1 - val x) := ⟨_, rfl⟩
  have Nb : |N'| ≤ val x / 2 ^ 49 := by
    have e1 : N' = (val x - val q * val d) - val q * (1 - val x - val d) := by rw [hN]; ring
    rw [e1]
    have a := abs_sub (val x - val q * val d) (val q * (1 - val x - val d))
    have c : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 49 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, this, qd, qe0]
  have tN : |val t - N'| ≤ val x * (1 / 2 ^ 69 + 1 / 2 ^ 90) := by
    have e1 : val t - N' = (val t - (val r - val p5)) + (val r - (val x - val q * val d)) -
        (val p5 - val q * val e) - (val q * val e - val q * (1 - val x - val d)) := by
      rw [hN]; ring
    rw [e1]
    have a1 := abs_sub ((val t - (val r - val p5)) + (val r - (val x - val q * val d)) -
      (val p5 - val q * val e)) (val q * val e - val q * (1 - val x - val d))
    have a2 := abs_sub ((val t - (val r - val p5)) + (val r - (val x - val q * val d)))
      (val p5 - val q * val e)
    have a3 := abs_add_le (val t - (val r - val p5)) (val r - (val x - val q * val d))
    have c : (1 : ℝ) / 2 ^ 99 + 1 / 2 ^ 69 + 1 / 2 ^ 100 + 1 / 2 ^ 100 ≤
        1 / 2 ^ 69 + 1 / 2 ^ 90 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a1, a2, a3, this, et, er, e5, qe]
  have Nx : |N' / val x| ≤ 1 / 2 ^ 49 := by
    rw [abs_div, abs_of_pos x0, div_le_iff₀ x0, one_div_mul_eq_div]; exact Nb
  have txN : |val t / val x - N' / val x| ≤ 1 / 2 ^ 69 + 1 / 2 ^ 90 := by
    rw [← sub_div, abs_div, abs_of_pos x0, div_le_iff₀ x0, mul_comm]; exact tN
  have tx : |val t / val x| ≤ 1 / 2 ^ 48 := by
    have a := abs_add_le (N' / val x) (val t / val x - N' / val x)
    rw [add_sub_cancel] at a
    have c : (1 : ℝ) / 2 ^ 49 + (1 / 2 ^ 69 + 1 / 2 ^ 90) ≤ 1 / 2 ^ 48 := by norm_num
    linarith only [a, c, Nx, txN]
  have c48 : (1 : ℝ) / 2 ^ 48 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨fc, vc⟩ := divM_spec m ftt fx x0.ne' (big1 (tx.trans (c48.trans c200)))
  obtain ⟨c, hc⟩ : ∃ v, v = ExecFloat.Binary.div t x m := ⟨_, rfl⟩
  rw [← hc] at fc vc
  have ec : |val c - val t / val x| ≤ 1 / 2 ^ 99 := by
    rw [vc]
    refine (qm_err m _).trans ?_
    have a := mul_le_mul_of_nonneg_left tx (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have c1 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 48) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 99 := by norm_num
    have h1' := tn (a := 200) (b := 1000) (by norm_num)
    linarith only [a, c1, h1']
  have cN : |val c - N' / val x| ≤ 1 / 2 ^ 69 + 1 / 2 ^ 90 + 1 / 2 ^ 99 := by
    have a := abs_sub_le (val c) (val t / val x) (N' / val x)
    linarith only [a, ec, txN]
  -- the values of the program
  have eqq : ltQn m x = q := by rw [hq, hd]; rfl
  have eqc : ltC m x = c := by
    rw [hc, ht, h5, he, hr, hq, hd]; rfl
  rw [eqq, eqc]
  refine ⟨fq, fc, qlo2, ?_, ?_⟩
  · have a := abs_add_le (N' / val x) (val c - N' / val x)
    rw [add_sub_cancel] at a
    have c1 : (1 : ℝ) / 2 ^ 49 + (1 / 2 ^ 69 + 1 / 2 ^ 90 + 1 / 2 ^ 99) ≤ 1 / 2 ^ 46 := by
      norm_num
    linarith only [a, c1, Nx, cN]
  exact tail_log x0 h1 q0 hN Nb cN

/-- **The main arm.** -/
theorem main_end {m : Mode} {x : Binary64}
    (fx : Fin64 x) (h0 : 1 / 2 ^ 400 ≤ val x) (h1 : val x < 1) (far : 1 / 2 ^ 14 ≤ |2 * val x - 1|) :
    Fin64 (ltMain m true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N x) ∧
      |val (ltMain m true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N x) -
        logit (val x)| ≤ 4 * ulp (logit (val x)) := by
  obtain ⟨fq, fc, qlo, cb, cl⟩ := lack m fx h0 h1
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have vlo : 1 / 2 ^ 14 ≤ |logit (val x)| := far.trans (logit_u x0 h1)
  unfold ltMain
  obtain ⟨q, hq⟩ : ∃ v, v = ltQn m x := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ v, v = ltC m x := ⟨_, rfl⟩
  rw [← hq] at fq qlo cl ⊢
  rw [← hc] at fc cb cl ⊢
  obtain ⟨v, hv⟩ : ∃ v, v = logit (val x) := ⟨_, rfl⟩
  rw [← hv] at vlo cl ⊢
  have v0 : 0 < |v| := lt_of_lt_of_le (by positivity) vlo
  have lqv : |Real.log (val q) - v| ≤ 1 / 2 ^ 45 := by
    rw [abs_sub_comm]
    have a := abs_add_le (v - Real.log (val q) - val c) (val c)
    rw [show v - Real.log (val q) - val c + val c = v - Real.log (val q) by ring] at a
    have c1 : (1 : ℝ) / 2 ^ 68 + 1 / 2 ^ 46 ≤ 1 / 2 ^ 45 := by norm_num
    linarith only [a, cl, cb, c1]
  have q1 : val q ≠ 1 := by
    intro h
    rw [h, Real.log_one, zero_sub, abs_neg] at lqv
    have : (1 : ℝ) / 2 ^ 45 < 1 / 2 ^ 14 := by norm_num
    linarith only [this, lqv, vlo]
  have qn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val q := by
    refine le_trans ?_ qlo
    rw [show (1 : ℝ) / 2 ^ 402 = 2 ^ (-402 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have F := (lna_front m (e := true) (P := Mathri.Log.F64.CR.FastData.P)
    (N := Mathri.Log.F64.CR.NoFma.Data.N) (L := 1) Mathri.Log.F64.CR.NoFma.Data.all
    (fun _ => rfl) fq qn q1).1
  rw [div_one] at F
  obtain ⟨E, hV⟩ := lna_end m Mathri.Log.F64.CR.FastData.poly
    (by decide +kernel : decodes (lnaW Mathri.Log.F64.CR.FastData.P) (4 * (33 / 8 : ℚ) / 2 ^ 53) = true) F
  have hV := hV (by push_cast; norm_num)
  change LNAEnd (lnaH m true _ _ q) (lnaL m true _ _ q) _ _ _ at E
  change |val (lnaH m true _ _ q) + val (lnaL m true _ _ q) - _| ≤ _ at hV
  obtain ⟨h, hh⟩ : ∃ v, v = lnaH m true Mathri.Log.F64.CR.FastData.P
    Mathri.Log.F64.CR.NoFma.Data.N q := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ v, v = lnaL m true Mathri.Log.F64.CR.FastData.P
    Mathri.Log.F64.CR.NoFma.Data.N q := ⟨_, rfl⟩
  rw [← hh, ← hl] at E hV ⊢
  have fh := E.fh
  have fl := E.fl
  have hlh := E.hlh
  have s45 : (1 : ℝ) / 2 ^ 45 ≤ |v| / 2 ^ 31 := by
    have a := div_le_div_of_nonneg_right vlo (by positivity : (0 : ℝ) ≤ 2 ^ 31)
    rwa [div_div, ← pow_add] at a
  have lq : |Real.log (val q)| ≤ |v| * (101 / 100) := by
    have a := abs_sub_abs_le_abs_sub (Real.log (val q)) v
    have b : |v| / 2 ^ 31 ≤ |v| / 100 :=
      div_le_div_of_nonneg_left v0.le (by norm_num) (le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ 7)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    linarith only [a, b, lqv, s45]
  have e1 : |val h + val l - Real.log (val q)| ≤ |v| * (101 / 100) / 2 ^ 54 := by
    refine hV.trans ?_
    have a := mul_le_mul_of_nonneg_left lq (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 54)
    have b : (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.log (val q)| ≤ 1 / 2 ^ 54 * |Real.log (val q)| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have c1 : 1 / 2 ^ 54 * (|v| * (101 / 100)) = |v| * (101 / 100) / 2 ^ 54 := by ring
    linarith only [a, b, c1]
  have hb : |val h| ≤ |v| * (14 / 10) := by
    have a := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [abs_neg, sub_neg_eq_add] at a
    have b := abs_sub_abs_le_abs_sub (val h + val l) (Real.log (val q))
    have s : |v| * (101 / 100) / 2 ^ 54 ≤ |v| * (1 / 100) := by
      have : (101 : ℝ) / 100 / 2 ^ 54 ≤ 1 / 100 := by norm_num
      have := mul_le_mul_of_nonneg_left this v0.le
      linarith only [this]
    linarith only [a, b, s, e1, lq, hlh]
  have lb : |val l| ≤ |v| * (35 / 100) := by linarith only [hlh, hb]
  have one200 : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
  have vhi : |v| ≤ 2 ^ 100 := by
    have a := E.hH
    have lq' : |Real.log (val q)| ≤ 2 ^ 12 := by
      have b := abs_sub_abs_le_abs_sub (Real.log (val q)) (val h + val l)
      rw [abs_sub_comm] at b
      have d := abs_add_le (val h) (val l)
      have s : (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.log (val q)| ≤ |Real.log (val q)| / 4 := by
        have : (1 : ℝ) / 2 ^ 54 - 1 / 2 ^ 60 ≤ 1 / 4 := by norm_num
        have := mul_le_mul_of_nonneg_right this (abs_nonneg (Real.log (val q)))
        linarith only [this]
      have c1 : (2 : ℝ) ^ 11 * (5 / 4) * (4 / 3) ≤ 2 ^ 12 := by norm_num
      linarith only [a, b, d, s, hV, hlh, c1]
    have b := abs_sub_abs_le_abs_sub v (Real.log (val q))
    rw [abs_sub_comm] at b
    have c1 : (2 : ℝ) ^ 12 + 1 ≤ 2 ^ 100 := by norm_num
    have c2 : (1 : ℝ) / 2 ^ 45 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith only [b, lq', lqv, c1, c2]
  have c46 : (1 : ℝ) / 2 ^ 46 ≤ |v| / 100 := by
    have a := div_le_div_of_nonneg_right vlo (by positivity : (0 : ℝ) ≤ 2 ^ 32)
    rw [div_div, ← pow_add] at a
    have b : |v| / 2 ^ 32 ≤ |v| / 100 :=
      div_le_div_of_nonneg_left v0.le (by norm_num) (le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ 7)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    exact a.trans b
  have lcb : |val l + val c| ≤ |v| * (36 / 100) := by
    have a := abs_add_le (val l) (val c)
    linarith only [a, lb, cb, c46]
  have v200 : |v| * 2 ≤ 2 ^ 200 := by
    have : (2 : ℝ) ^ 100 * 2 ≤ 2 ^ 200 := by norm_num
    linarith only [vhi, this]
  obtain ⟨f1, v1⟩ := addM_spec m fl fc (big1 (lcb.trans (by linarith only [v200, v0])))
  obtain ⟨lc, hlc⟩ : ∃ v, v = ExecFloat.Binary.add l c m := ⟨_, rfl⟩
  rw [← hlc] at f1 v1 ⊢
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ |v| / 2 ^ 60 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right vlo (by positivity))
    rw [div_div, ← pow_add]
    exact tn (by norm_num)
  have e2 : |val lc - (val l + val c)| ≤ |v| * (73 / 100) / 2 ^ 53 := by
    rw [v1]
    refine (qm_err m _).trans ?_
    have a := mul_le_mul_of_nonneg_left lcb (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have c1 : (36 : ℝ) / 100 / 2 ^ 52 + 1 / 2 ^ 60 ≤ 73 / 100 / 2 ^ 53 := by norm_num
    have := mul_le_mul_of_nonneg_left c1 v0.le
    linarith only [a, this, tiny]
  have e3 : |val h + val lc - v| ≤ |v| / 2 ^ 52 := by
    have e : val h + val lc - v = (val h + val l - Real.log (val q)) -
        (v - Real.log (val q) - val c) + (val lc - (val l + val c)) := by ring
    rw [e]
    have a := abs_add_le ((val h + val l - Real.log (val q)) - (v - Real.log (val q) - val c))
      (val lc - (val l + val c))
    have b := abs_sub (val h + val l - Real.log (val q)) (v - Real.log (val q) - val c)
    have s68 : (1 : ℝ) / 2 ^ 68 ≤ |v| / 2 ^ 54 := by
      have a := div_le_div_of_nonneg_right vlo (by positivity : (0 : ℝ) ≤ 2 ^ 54)
      rwa [div_div, ← pow_add] at a
    have c1 : (101 : ℝ) / 100 / 2 ^ 54 + 1 / 2 ^ 54 + 73 / 100 / 2 ^ 53 ≤ 1 / 2 ^ 52 := by norm_num
    have := mul_le_mul_of_nonneg_left c1 v0.le
    linarith only [a, b, s68, this, e1, e2, cl]
  have lcv : |val lc| ≤ |v| := by
    have a := abs_add_le (val l + val c) (val lc - (val l + val c))
    rw [add_sub_cancel] at a
    have s : |v| * (73 / 100) / 2 ^ 53 ≤ |v| * (1 / 100) := by
      have : (73 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 100 := by norm_num
      have := mul_le_mul_of_nonneg_left this v0.le
      linarith only [this]
    linarith only [a, s, e2, lcb]
  obtain ⟨fr, vr⟩ := addM_spec m fh f1 (by
    have a := abs_add_le (val h) (val lc)
    refine big1 ?_
    have c1 : (2 : ℝ) ^ 100 * 3 ≤ 2 ^ 200 := by norm_num
    linarith only [a, hb, lcv, v0, vhi, c1])
  refine ⟨fr, ?_⟩
  rw [vr]
  refine round4 m (tiny_le (le_trans ?_ vlo)) e3
  exact tn (by norm_num)

end Mathri.Special.Logistic.F64.AnyMode
