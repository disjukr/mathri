/-
The last `U` and `C` of Gauss's transformation as pairs. Each pair is within `2^-95` of a number `X` of its own (`Prn 0`, `Pr 32`), and `X`
is within the errors of the plain doubles `e` and `q` (`Mathri.Special.F64.EllEnd`) of the true value (`endU_pr`, `endC_pr`).
-/
module

public import Mathri.Special.F64.EllEnd
import Mathri.Special.F64.DqHead
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {s α β U V d f e C K : ℝ} {n : ℕ}

/-- A pair from its own exact value. -/
theorem f2_own {a c : Binary64} (fa : Fin64 a) (fc : Fin64 c) (a0 : 0 < val a) (h : |val c| ≤ val a / 2) (hi : val a ≤ 16) (lo : 1 / 2 ^ n ≤ val a + val c)
    (hn : n ≤ 900) : Prn 0 n (pF2 a c) (val a + val c) := by
  have h' := abs_le.1 h
  obtain ⟨f1, f2, v, e, -⟩ := ddl_f2s fa fc (by rw [abs_of_pos a0]; linarith only [hi, (by norm_num : (64 : ℝ) ≤ 2 ^ 60)])
    (.inl (by rw [abs_of_pos a0]; linarith only [h, a0]))
  have X0 : val a / 2 ≤ val a + val c := by linarith only [h'.1]
  have r := rerr (val a + val c)
  have ap : |val a + val c| = val a + val c := abs_of_pos (by linarith only [X0, a0])
  rw [← v, ap] at r
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (val a + val c) := by
    have : (1 : ℝ) / 2 ^ 900 ≤ val a + val c := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) lo
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 900))]
  have nm : |val (c - (a + c - a))| ≤ 9 / 8 / 2 ^ 53 * (val a + val c) := by
    rw [show val (c - (a + c - a)) = -(val (a + c) - (val a + val c)) by linarith only [e], abs_neg]
    linarith only [r, t, X0, a0]
  refine ⟨⟨f1, f2, lo, by linarith only [h'.2, hi, a0], nm.trans (by linarith only [X0, a0]), ?_⟩, nm⟩
  rw [show val (pF2 a c).1 + val (pF2 a c).2 = val a + val c from e, sub_self, abs_zero]
  linarith only []

theorem endU_pr (t : GTiny s α β U V d f e) {pU : Pair} {he : Binary64} (α0 : 1 / 2 ^ 28 ≤ α) (α1 : α ≤ 1) (U1 : U ≤ 9 / 8) (hK : K ≤ 2 ^ 30)
    (s0 : 1 / 2 ^ 62 ≤ s) (s1 : s ^ 2 ≤ 1 + 1 / 2 ^ 40) (hU : Prn K 28 pU U) (fe : Fin64 he) (hE : |val he - e| ≤ 54 / 100 / 2 ^ 53 * (α * s ^ 2)) :
    ∃ X, Prn 0 30 (endU pU he) X ∧ |X - (U - e)| ≤ 59 / 100 / 2 ^ 53 * α * s ^ 2 + 1 / 2 ^ 69 := by
  have αp : 0 < α := lt_of_lt_of_le (by positivity) α0
  have s2 : 0 < s ^ 2 := by have : 0 < s := lt_of_lt_of_le (by positivity) s0
                            positivity
  have U0 := hU.pos
  have k0 : 0 < α * s ^ 2 := mul_pos αp s2
  have k1 : α * s ^ 2 ≤ (1 + 1 / 2 ^ 40) * α := by have := mul_le_mul_of_nonneg_left s1 αp.le; linarith only [this]
  have αU : α ≤ (1 + 1 / 2 ^ 39) * U := by linarith only [t.U1, αp]
  have e1 := t.e1
  have e0 := t.e0
  have nm := abs_le.1 hU.nm
  have er := abs_le.1 hU.err
  have hd := abs_le.1 (hU.headT (hK.trans (by norm_num)))
  have hE' := abs_le.1 hE
  have t3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (α * s ^ 2) := by
    have := mul_le_mul α0 (pow_le_pow_left₀ (by positivity) s0 2) (by positivity) αp.le
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 28 * (1 / 2 ^ 62) ^ 2))]
  have b : |val pU.2 - val he| ≤ 367 / 10000 * (α * s ^ 2) + 9 / 8 / 2 ^ 53 * U := by
    rw [abs_le]; constructor <;> linarith only [nm.1, nm.2, hE'.1, hE'.2, e0, e1, k0]
  have αs1 : α * s ^ 2 ≤ 2 := by linarith only [k1, α1, αp, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1)]
  obtain ⟨g, -, r⟩ := op_sub hU.fl fe (by linarith only [b, αs1, U1, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)])
  have r' := abs_le.1 r
  have b' := abs_le.1 b
  have hc : |val (pU.2 - he)| ≤ val pU.1 / 2 := by
    rw [abs_le]; constructor <;> linarith only [r'.1, r'.2, b, b'.1, b'.2, t3, k0, k1, αU, αp, hd.1, U0]
  have ul := hU.lo
  refine ⟨_, f2_own hU.fh g (by linarith only [hd.1, U0]) hc (by linarith only [hd.2, U1, U0]) (n := 30) ?_ (by norm_num), ?_⟩
  · linarith only [hd.1, ul, U0, (abs_le.1 hc).1, (by norm_num : (1 : ℝ) / 2 ^ 30 = 1 / 2 ^ 28 / 4)]
  · have kk : K / 2 ^ 100 * U ≤ 1 / 2 ^ 70 * (9 / 8) := mul_le_mul (by
      rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]) U1 U0.le (by positivity)
    rw [abs_le]
    constructor <;> linarith only [r'.1, r'.2, b, er.1, er.2, hE'.1, hE'.2, t3, k0, kk, U1, (by norm_num : (1 : ℝ) / 2 ^ 53 / 2 ^ 53 ≤ 1 / 2 ^ 80 / 64)]

/-- The last `C`, from `C²` and its correction. -/
def lastC (b : Bool) (C : Pair) (q : Binary64) : Pair := pSqrt b (endC b C q)

theorem lastC_pr (b : Bool) {pC : Pair} {hq : Binary64} {q C' : ℝ} (hK : K ≤ 2 ^ 30) (s1 : s ^ 2 ≤ 1 + 1 / 2 ^ 40)
    (hC : Pr K 124 pC (C ^ 2)) (hCh : |val pC.1 - C ^ 2| ≤ 5 / 2 ^ 53 * C ^ 2) (C2 : C ^ 2 ≤ 4) (fq : Fin64 hq) (hQ : |val hq - q| ≤ 16 / 100 / 2 ^ 53 * s ^ 2) (q0 : 0 ≤ q) (q1 : q ≤ 146 / 100000 * s ^ 2)
    (c0 : 0 ≤ C') (hC' : C' ^ 2 = C ^ 2 * (1 + q)) :
    |val (lastC b pC hq).1 - C'| ≤ 2 / 2 ^ 53 * C' ∧ ∃ X, Pr 32 63 (lastC b pC hq) X ∧ |X - C'| ≤ (95 / 1000 / 2 ^ 53 * s ^ 2 + 1 / 2 ^ 68) * C' := by
  have c2 := hC.pos
  have s0 := sq_nonneg s
  have hd := abs_le.1 hCh
  have ln := abs_le.1 hC.ln
  have er := abs_le.1 hC.err
  have qs : 146 / 100000 * s ^ 2 ≤ 147 / 100000 := by linarith only [s1, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1 / 1000)]
  obtain ⟨g, r⟩ := fmN b hC.fh fq hC.fl (X := C ^ 2) (Y := q) (Z := val pC.2) (ez := 0) hCh hQ (by rw [sub_self, abs_zero])
    (le_of_eq (abs_of_pos c2)) (B := 146 / 100000 * s ^ 2) (by rw [abs_of_nonneg q0]; exact q1) (M := (147 / 100000 * s ^ 2 + 1 / 2 ^ 48) * C ^ 2)
    (by
      have : 0 ≤ C ^ 2 * s ^ 2 := by positivity
      linarith only [this, c2])
    (by
      have : 0 ≤ C ^ 2 * s ^ 2 := by positivity
      linarith only [this, hC.ln])
    (by
      have := mul_le_mul_of_nonneg_left s1 c2.le
      linarith only [this, c2, C2, (by norm_num : (64 : ℝ) ≤ 2 ^ 100), (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1)])
  have cs : 0 ≤ C ^ 2 * s ^ 2 := by positivity
  have cs1 := mul_le_mul_of_nonneg_left s1 c2.le
  have t3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * C ^ 2 := by
    linarith only [hC.lo, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 124))]
  have r' := abs_le.1 r
  have cq : 0 ≤ C ^ 2 * q := mul_nonneg c2.le q0
  have cq1 := mul_le_mul_of_nonneg_left q1 c2.le
  have hc : |val (pFm b pC.1 hq pC.2)| ≤ val pC.1 / 2 := by
    rw [abs_le]; constructor <;> linarith only [r'.1, r'.2, ln.1, ln.2, hd.1, cq, cq1, cs, cs1, t3, c2]
  have p := f2_own (n := 126) hC.fh g (by linarith only [hd.1, c2]) hc (by linarith only [hd.2, C2, c2])
    (by linarith only [hd.1, hC.lo, c2, (abs_le.1 hc).1, (by norm_num : (1 : ℝ) / 2 ^ 126 = 1 / 2 ^ 124 / 4)]) (by norm_num)
  have kk : K / 2 ^ 100 * C ^ 2 ≤ 1 / 2 ^ 70 * C ^ 2 := mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]) c2.le
  have E : |val pC.1 + val (pFm b pC.1 hq pC.2) - C' ^ 2| ≤ (18 / 100 / 2 ^ 53 * s ^ 2 + 1 / 2 ^ 69) * C ^ 2 := by
    rw [hC', abs_le]
    constructor <;> linarith only [r'.1, r'.2, er.1, er.2, kk, cs, cs1, t3, c2]
  have cc : C ^ 2 ≤ C' ^ 2 := by rw [hC']; linarith only [cq]
  have hs := Pr.sqrt b (n := 63) p.toPr le_rfl (by norm_num) (by norm_num)
  have hh := abs_le.1 (Prn.sqrt_head b p (by norm_num) (by norm_num))
  suffices q : |√(val pC.1 + val (pFm b pC.1 hq pC.2)) - C'| ≤ (95 / 1000 / 2 ^ 53 * s ^ 2 + 1 / 2 ^ 68) * C' by
    refine ⟨?_, _, hs.mono (by norm_num) le_rfl, q⟩
    have q' := abs_le.1 q
    have m := mul_nonneg s0 c0
    have m1 := mul_le_mul_of_nonneg_right s1 c0
    change |val (pSqrt b (pF2 pC.1 (pFm b pC.1 hq pC.2))).1 - _| ≤ _
    rw [abs_le]; constructor <;> linarith only [hh.1, hh.2, q'.1, q'.2, m, m1, c0]
  have X0 := p.pos
  set X := val pC.1 + val (pFm b pC.1 hq pC.2)
  have Cp : 0 < C' := by
    rcases c0.eq_or_lt with h | h
    · rw [← h, zero_pow two_ne_zero] at cc; exact absurd c2 (not_lt.2 cc)
    · exact h
  have R0 := Real.sqrt_pos.2 X0
  have RR := Real.mul_self_sqrt X0.le
  have e : (√X - C') * (√X + C') = X - C' ^ 2 := by linear_combination RR
  have k : 0 ≤ 18 / 100 / 2 ^ 53 * s ^ 2 + 1 / 2 ^ 69 := by positivity
  have E1 := E.trans (mul_le_mul_of_nonneg_left cc k)
  have k1 : 18 / 100 / 2 ^ 53 * s ^ 2 + 1 / 2 ^ 69 ≤ 1 / 2 ^ 50 := by linarith only [s1, (by norm_num : (1 : ℝ) / 2 ^ 69 ≤ 1 / 2 ^ 53 / 1000), (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1)]
  have low : (1 - 1 / 2 ^ 40) * C' ≤ √X := by
    refine Real.le_sqrt_of_sq_le ?_
    have a := (abs_le.1 E1).1
    have b := mul_le_mul_of_nonneg_right k1 (sq_nonneg C')
    rw [mul_pow]
    have : (1 - 1 / 2 ^ 40 : ℝ) ^ 2 ≤ 1 - 1 / 2 ^ 50 := by norm_num
    have := mul_le_mul_of_nonneg_right this (sq_nonneg C')
    linarith only [a, b, this]
  have h := congrArg abs e
  rw [abs_mul, abs_of_pos (add_pos R0 Cp)] at h
  have m := mul_le_mul_of_nonneg_left (show (2 - 1 / 2 ^ 40) * C' ≤ √X + C' by linarith only [low]) (abs_nonneg (√X - C'))
  refine le_of_mul_le_mul_right ?_ (show 0 < (2 - 1 / 2 ^ 40) * C' from mul_pos (by norm_num) Cp)
  have c3 : 0 < C' ^ 2 := by positivity
  have c4 : 0 ≤ s ^ 2 * C' ^ 2 := by positivity
  refine (m.trans (h.trans_le E1)).trans ?_
  rw [show (95 / 1000 / 2 ^ 53 * s ^ 2 + 1 / 2 ^ 68) * C' * ((2 - 1 / 2 ^ 40) * C') = (95 / 1000 / 2 ^ 53 * (2 - 1 / 2 ^ 40)) * (s ^ 2 * C' ^ 2) + (1 / 2 ^ 68 * (2 - 1 / 2 ^ 40)) * C' ^ 2 by ring]
  linarith only [c3, c4]

end Mathri.Special.F64
