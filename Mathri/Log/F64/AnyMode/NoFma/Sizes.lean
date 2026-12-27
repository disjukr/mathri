/-
The front of the FMA-free kernel of the binary64 logarithms in any rounding mode: what the end of a
program needs of it (`Mathri.Log.LNAFront`, `lna_front`).
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Log.F64.CR.FastPoly
import Mathri.Log.F64.CR.FastLn
import Mathri.Log2.F64.Red

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log.LFN Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The front -/

/-- What the end of a program of every mode needs of `v`, `s`, `t` and `a`, for a result `Y`. -/
structure LNAFront (v s t a : Binary64) (Y L : ℝ) : Prop where
  fv : Fin64 v
  fs : Fin64 s
  ft : Fin64 t
  fa : Fin64 a
  hv : |val v| ≤ 23 / 4000
  hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)
  hsb : |val s| ≤ 1100
  htb : |val t| ≤ 1
  hts : val s = 0 ∨ |val t| ≤ |val s|
  hM0 : 1 / 2 ^ 60 ≤ |val s + val t|
  hvM : val v * val v ≤ |val s + val t| / 21
  ha : |val a| ≤ |val s + val t| / 2 ^ 20
  hY : |val s + val t + val a + lfG L (val v) - Y| ≤ 6 * |val s + val t| / 2 ^ 70

private theorem lna_eq_of_val {x w : Binary64} (h : val x = val w) (h0 : val w ≠ 0) : x = w := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel w) h (fun h' => h0 (h.symm.trans h'))
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits w]
  change ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel x).bits.toNat = _
  rw [this]; rfl

/-- The head `vh` of `v` and the exact product `vh·C0h`. -/
theorem lna_hi {w c : Binary64} (fw : Fin64 w)
    (w0 : val w = 0 ∨ 1 / 2 ^ 60 ≤ |val w|) {c0h : ℚ} {g : ℕ} (vc : val c = c0h) (hg1 : (c0h * 2 ^ g).den = 1)
    (hg2 : g ≤ 27) (hg3 : (c0h : ℝ) * 2 ^ g ≤ 2 ^ 26) (hc0 : 0 ≤ (c0h : ℝ)) :
    Fin64 (hi w 27) ∧ OnGrid (val w - val (hi w 27)) ∧ |val w - val (hi w 27)| ≤ |val w| / 2 ^ 25 ∧
      |val (hi w 27)| ≤ |val w| ∧ OnGrid (val (hi w 27) * val c) := by
  obtain ⟨fh, ⟨M, e, hM, hMb, he⟩, hlg, hl, hh⟩ := hi_spec fw (w0.imp_right fun h => by
    refine le_trans ?_ h
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num, one_div_mul_eq_div] at hl
  refine ⟨fh, hlg, hl, hh, ?_⟩
  obtain ⟨n, hn⟩ := int_of_den hg1
  rw [vc, hM, hn, show (M : ℝ) * 2 ^ e * (n * 2 ^ (-(g : ℤ))) =
    ((M * n : ℤ) : ℝ) * (2 ^ e * 2 ^ (-(g : ℤ))) by push_cast; ring, ← zpow_add₀ (by norm_num)]
  refine onGrid_of_int _ _ ?_ (by push_cast at he; omega)
  have hn0 : (c0h : ℝ) * 2 ^ g = n := by
    rw [hn, zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hn1 : (n : ℝ) ≤ 2 ^ 26 := by rw [← hn0]; exact hg3
  have hn2 : (0 : ℝ) ≤ n := by rw [← hn0]; exact mul_nonneg hc0 (by positivity)
  have hn3 : |n| ≤ 2 ^ 26 := by
    rw [abs_of_nonneg (by exact_mod_cast hn2)]; exact_mod_cast hn1
  rw [abs_mul]
  calc |M| * |n| ≤ (2 ^ 26 - 1) * 2 ^ 26 :=
        mul_le_mul (by have : |M| < 2 ^ 26 := by simpa using hMb
                       omega) hn3 (abs_nonneg _) (by norm_num)
    _ < 2 ^ 53 := by norm_num

/-- The rest `a` in another base than `e`, in the mode `m` against round-to-nearest, on real numbers. -/
private theorem lna_restR {d v c0h c0l lo lo' p1 p1' p2 p2' n n' a a' : ℝ} (hd : |d| ≤ |v| / 2 ^ 25)
    (h1 : |c0h| ≤ 3 / 2) (hl : |c0l| ≤ 1 / 2 ^ 26)
    (dlo : |lo' - lo| ≤ 1 / 2 ^ 60)
    (e1 : Rnd p1 (d * c0h)) (e1' : RndM p1' (d * c0h)) (e2 : Rnd p2 (v * c0l))
    (e2' : RndM p2' (v * c0l)) (e3 : Rnd n (p2 + lo)) (e3' : RndM n' (p2' + lo')) (e4 : Rnd a (p1 + n))
    (e4' : RndM a' (p1' + n')) :
    |a' - a| ≤ |v| / 2 ^ 73 + |lo' - lo| * (101 / 100) + |lo| / 2 ^ 50 + 1 / 2 ^ 190 := by
  have v0 := abs_nonneg v
  have l0 := abs_nonneg lo
  have x1 : |d * c0h| ≤ 3 / 2 * |v| / 2 ^ 25 := by
    rw [abs_mul]
    have := mul_le_mul hd h1 (abs_nonneg _) (by positivity); linarith only [this]
  have x2 : |v * c0l| ≤ |v| / 2 ^ 26 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hl v0; linarith only [this]
  obtain ⟨d1, b1⟩ := e1.abs_le x1
  obtain ⟨d1', b1'⟩ := e1'.abs_le x1
  obtain ⟨d2, b2⟩ := e2.abs_le x2
  obtain ⟨d2', b2'⟩ := e2'.abs_le x2
  set δ := |lo' - lo| with hδ
  have δ0 : 0 ≤ δ := abs_nonneg _
  have blo' : |lo'| ≤ |lo| + δ := by
    have := abs_sub_abs_le_abs_sub lo' lo; linarith only [this]
  have dp2 : |p2' - p2| ≤ |v| / 2 ^ 26 * (3 / 2 / 2 ^ 52) + 1 / 2 ^ 198 := by
    have := abs_sub_le p2' (v * c0l) p2
    rw [abs_sub_comm (v * c0l)] at this
    linarith only [this, d2, d2']
  have x3 : |p2 + lo| ≤ 1001 / 1000 * |v| / 2 ^ 26 + |lo| + 1 / 2 ^ 199 := by
    have := abs_add_le p2 lo; linarith only [this, b2, v0]
  have x3' : |p2' + lo'| ≤ 1001 / 1000 * |v| / 2 ^ 26 + |lo| + δ + 1 / 2 ^ 198 := by
    have := abs_add_le p2' lo'; linarith only [this, b2', blo', v0]
  obtain ⟨d3, b3⟩ := e3.abs_le x3
  obtain ⟨d3', b3'⟩ := e3'.abs_le x3'
  have dn : |n' - n| ≤ |v| / 2 ^ 26 * (4 / 2 ^ 52) + |lo| * (2 / 2 ^ 52) + δ * (1001 / 1000) +
      1 / 2 ^ 196 := by
    have h := abs_add_le ((n' - (p2' + lo')) - (n - (p2 + lo))) ((p2' - p2) + (lo' - lo))
    rw [show (n' - (p2' + lo')) - (n - (p2 + lo)) + ((p2' - p2) + (lo' - lo)) = n' - n by ring] at h
    have h2 := abs_sub (n' - (p2' + lo')) (n - (p2 + lo))
    have h3 := abs_add_le (p2' - p2) (lo' - lo)
    rw [← hδ] at h3
    linarith only [h, h2, h3, d3, d3', dp2, v0, l0, δ0]
  have dp1 : |p1' - p1| ≤ |v| / 2 ^ 25 * (9 / 4 / 2 ^ 52 + 1 / 2 ^ 80) + 1 / 2 ^ 198 := by
    have := abs_sub_le p1' (d * c0h) p1
    rw [abs_sub_comm (d * c0h)] at this
    linarith only [this, d1, d1', v0]
  have δ1 : δ ≤ 1 / 2 ^ 60 := dlo
  have x4 : |p1 + n| ≤ 21 / 10 * |v| / 2 ^ 25 + 1001 / 1000 * |lo| + 1 / 2 ^ 197 := by
    have := abs_add_le p1 n; linarith only [this, b1, b3, v0, l0]
  have x4' : |p1' + n'| ≤ 21 / 10 * |v| / 2 ^ 25 + 1001 / 1000 * |lo| + 1002 / 1000 * δ + 1 / 2 ^ 196 := by
    have := abs_add_le p1' n'; linarith only [this, b1', b3', v0, l0, δ0]
  obtain ⟨d4, -⟩ := e4.abs_le x4
  obtain ⟨d4', -⟩ := e4'.abs_le x4'
  have h := abs_add_le ((a' - (p1' + n')) - (a - (p1 + n))) ((p1' - p1) + (n' - n))
  rw [show (a' - (p1' + n')) - (a - (p1 + n)) + ((p1' - p1) + (n' - n)) = a' - a by ring] at h
  have h2 := abs_sub (a' - (p1' + n')) (a - (p1 + n))
  have h3 := abs_add_le (p1' - p1) (n' - n)
  linarith only [h, h2, h3, d4, d4', dp1, dn, v0, l0, δ0, δ1]

/-- **The front in the mode `m`**, at `x ≠ 1`. -/
theorem lna_front (m : Mode) {e : Bool} {P : LFWords} {N : LFWordsN} {L : ℝ} (hP : LFAllN P N L)
    (he : e = true → L = 1) {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x ≠ 1) :
    LNAFront (lnaV m P x) (lnaS m P x) (lnaT m e P N x) (lnaA m e P N x) (Real.log (val x) / L) L ∧
      |val (lnaS m P x) + val (lnaT m e P N x) + val (lnaA m e P N x) + lfG L (val (lnaV m P x)) -
        Real.log (val x) / L| ≤ 4 * |val (lnaS m P x) + val (lnaT m e P N x)| / 2 ^ 70 ∧
      |val (lnaA m e P N x)| ≤ |val (lnaS m P x) + val (lnaT m e P N x)| / 2 ^ 21 := by
  obtain ⟨hL2, F⟩ := lfFrontN hP he hx hn h1
  obtain ⟨⟨_, _, _, _, _, _, hI⟩, -⟩ := hP.all
  obtain ⟨hL1, -, -⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  obtain ⟨k, r, h⟩ := lfRed_spec hI hx hn
  obtain ⟨fv, vv, fs, vs, fl, hlo⟩ := lna_vals m hL1 hL2 h
  obtain ⟨-, pre⟩ := lfRedN_spec hL1 hL2 h
  have hv := F.hv
  have hM0 := F.hM0
  have v0 := abs_nonneg (val (lfVN P x))
  have s0' := abs_nonneg (val (lfSN P x))
  have hlo1 : |val (lfLoN P x)| ≤ 101 / 100 * |val (lfSN P x)| / 2 ^ 30 := by
    rcases pre.hs with ⟨s0, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0, abs_zero]; positivity
    · exact l1
  have w0 : val (lfVN P x) = 0 ∨ 1 / 2 ^ 60 ≤ |val (lfVN P x)| := pre.v0
  -- `t`: its value, and its size against `v`
  have key : val (lnaT m e P N x) = val (lfTN e P N x) ∧ Fin64 (lnaT m e P N x) ∧
      |val (lfTN e P N x)| * L ≤ 1001 / 1000 * |val (lfVN P x)| ∧
      39 / 100 * |val (lfVN P x)| ≤ |val (lfTN e P N x)| := by
    cases e
    · obtain ⟨_, _, c0h, c0l, g, hN, hLN⟩ := hP.c0
      unfold lfC0OK at hN
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hN
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨d3, d4⟩, hg1⟩, hg2⟩, hg3⟩, hn'⟩, hcl⟩, hc0⟩, hc1⟩ := hN
      obtain ⟨fc, vc⟩ := of_decodes d3
      have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
      replace hcl := cast hcl; replace hc0 := cast hc0; replace hc1 := cast hc1; replace hg3 := cast hg3
      have hc := lfNear_spec hn' hLN (a := -1) ⟨by push_cast; exact le_rfl, by push_cast; exact le_rfl⟩
      push_cast at hcl hc0 hc1 hc hg3
      rw [← sub_eq_add_neg] at hc
      have hc00 : (0 : ℝ) ≤ c0h := by linarith only [hc0]
      obtain ⟨fh, -, hl, hh, g1⟩ := lna_hi pre.fv w0 vc hg1 hg2 hg3 hc00
      obtain ⟨fh', -, hl', hh', g1'⟩ := lna_hi fv (by rw [vv]; exact w0) vc hg1
        hg2 hg3 hc00
      have eh : val (hi (lnaV m P x) 27) = val (hi (lfVN P x) 27) := by
        by_cases z : val (lfVN P x) = 0
        · rw [z, abs_zero] at hh
          rw [vv, z, abs_zero] at hh'
          rw [abs_nonpos_iff.1 hh, abs_nonpos_iff.1 hh']
        · rw [lna_eq_of_val vv z]
      have bc : |val (d64 N.c0h)| ≤ 3 / 2 := by rw [vc, abs_of_nonneg hc00]; exact hc1
      have b1 : |val (hi (lfVN P x) 27) * val (d64 N.c0h)| ≤ 1 := by
        rw [abs_mul]
        have := mul_le_mul (hh.trans hv) bc (abs_nonneg _) (by norm_num); linarith only [this]
      have vR : val (lfTN false P N x) = val (hi (lfVN P x) 27) * val (d64 N.c0h) := by
        obtain ⟨-, w⟩ := mul_ok fh fc (show |val (hi (lfVN P x) 27) * val (d64 N.c0h)| ≤ 2 ^ 64 from
          b1.trans (by norm_num))
        rw [roundAt_of_onGrid g1] at w
        simp only [lfTN, Bool.false_eq_true, ↓reduceIte]
        exact w
      obtain ⟨ft, vt⟩ := mulM_exact m fh' fc (lna_big (by rw [eh]; exact b1.trans (by norm_num))) g1'
      have cL : (c0h : ℝ) * L ≤ 1 + 1 / 2 ^ 24 := by
        have h2 := (abs_le.1 hc).2
        have h3 := mul_le_mul_of_nonneg_right ((neg_le_abs (c0l : ℝ)).trans hcl) hL0.le
        linarith only [h2, h3, hL2]
      have cL0 : 999 / 1000 ≤ (c0h : ℝ) * L := by
        have h2 := (abs_le.1 hc).1
        have h3 := mul_le_mul_of_nonneg_right ((le_abs_self (c0l : ℝ)).trans hcl) hL0.le
        linarith only [h2, h3, hL2]
      have h6 : 999 / 1000 * |val (lfVN P x)| ≤ |val (hi (lfVN P x) 27)| := by
        have h5 := abs_sub_abs_le_abs_sub (val (lfVN P x)) (val (hi (lfVN P x) 27))
        linarith only [h5, hl, v0]
      refine ⟨by rw [vR]; unfold lnaT; rw [ite_eq_right (by simp), vt, eh],
        by unfold lnaT; rw [ite_eq_right (by simp)]; exact ft, ?_, ?_⟩
      · rw [vR, vc, abs_mul, abs_of_nonneg hc00, mul_assoc]
        have h7 := mul_le_mul hh cL (mul_nonneg hc00 hL0.le) v0
        linarith only [h7, v0]
      · rw [vR, vc, abs_mul, abs_of_nonneg hc00]
        have h7 := mul_le_mul h6 hc0 (by norm_num) (abs_nonneg _)
        linarith only [h7, v0]
    · have hL := he rfl
      have t1 : lfTN true P N x = lfVN P x := by simp only [lfTN, ↓reduceIte]
      have t2 : lnaT m true P N x = lnaV m P x := by simp only [lnaT, ↓reduceIte]
      rw [t1, t2, hL, mul_one]
      exact ⟨vv, fv, by linarith only [v0], by linarith only [v0]⟩
  obtain ⟨tv, ft, tL, tl⟩ := key
  set M := |val (lfSN P x) + val (lfTN e P N x)| with hMd
  have M0 : 0 ≤ M := abs_nonneg _
  -- the sizes against `M`
  have sizes : (val (lfSN P x) = 0 ∨ |val (lfTN e P N x)| ≤ |val (lfSN P x)|) ∧
      |val (lfVN P x)| ≤ 8 * M ∧ |val (lfSN P x)| ≤ 4 * M := by
    have t0 := abs_nonneg (val (lfTN e P N x))
    rcases pre.hs with ⟨s0, -⟩ | ⟨s1, -⟩
    · have eM : M = |val (lfTN e P N x)| := by rw [hMd, s0, zero_add]
      refine ⟨.inl s0, by linarith only [eM, tl, t0], by rw [s0, abs_zero]; positivity⟩
    · have tv' : |val (lfTN e P N x)| * L ≤ 5757 / 1000000 := by linarith only [tL, hv]
      have ts : |val (lfTN e P N x)| ≤ 748 / 1000 * |val (lfSN P x)| := by
        have : |val (lfTN e P N x)| * L ≤ 748 / 1000 * |val (lfSN P x)| * L := by
          linarith only [tv', s1]
        exact le_of_mul_le_mul_right this hL0
      have sM : |val (lfSN P x)| - |val (lfTN e P N x)| ≤ M := by
        have := abs_sub_abs_le_abs_sub (val (lfSN P x)) (-val (lfTN e P N x))
        rwa [abs_neg, sub_neg_eq_add] at this
      refine ⟨.inr (by linarith only [ts, s0']), ?_, by linarith only [sM, ts, s0']⟩
      have vL : |val (lfVN P x)| * L ≤ 8 * M * L := by
        have h1 := mul_le_mul hv hL2 hL0.le (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right sM hL0.le
        linarith only [h1, h2, s1, tv']
      exact le_of_mul_le_mul_right vL hL0
  obtain ⟨hts, vM, sM⟩ := sizes
  -- `a`
  have ha : Fin64 (lnaA m e P N x) ∧ |val (lnaA m e P N x) - val (lfRestN e P N x)| ≤ 3 * M / 2 ^ 70 := by
    cases e
    swap
    · have t1 : lfRestN true P N x = lfLoN P x := by simp only [lfRestN, ↓reduceIte]
      have t2 : lnaA m true P N x = lnaLo m P x := by simp only [lnaA, ↓reduceIte]
      rw [t1, t2]
      exact ⟨fl, hlo.trans (by linarith only [sM, hM0])⟩
    · obtain ⟨_, _, c0h, c0l, g, hN, -⟩ := hP.c0
      unfold lfC0OK at hN
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hN
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨d3, d4⟩, hg1⟩, hg2⟩, hg3⟩, -⟩, hcl⟩, hc0⟩, hc1⟩ := hN
      obtain ⟨fc, vc⟩ := of_decodes d3
      obtain ⟨fcl, vcl⟩ := of_decodes d4
      have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
      replace hcl := cast hcl; replace hc0 := cast hc0; replace hc1 := cast hc1; replace hg3 := cast hg3
      push_cast at hcl hc0 hc1 hg3
      have hc00 : (0 : ℝ) ≤ c0h := by linarith only [hc0]
      have bc : |val (d64 N.c0h)| ≤ 3 / 2 := by rw [vc, abs_of_nonneg hc00]; exact hc1
      have bcl : |val (d64 N.c0l)| ≤ 1 / 2 ^ 26 := by rw [vcl]; exact hcl
      obtain ⟨fh, hlg, hl, hh, -⟩ := lna_hi pre.fv w0 vc hg1 hg2 hg3 hc00
      obtain ⟨fh', hlg', hl', hh', -⟩ := lna_hi fv (by rw [vv]; exact w0) vc hg1
        hg2 hg3 hc00
      have eh : val (hi (lnaV m P x) 27) = val (hi (lfVN P x) 27) := by
        by_cases z : val (lfVN P x) = 0
        · rw [z, abs_zero] at hh
          rw [vv, z, abs_zero] at hh'
          rw [abs_nonpos_iff.1 hh, abs_nonpos_iff.1 hh']
        · rw [lna_eq_of_val vv z]
      set v := val (lfVN P x) with hvd
      set vh := val (hi (lfVN P x) 27) with hvh
      have bd : |v - vh| ≤ 1 := hl.trans (by linarith only [hv])
      -- in round-to-nearest
      obtain ⟨fdR, vdR⟩ := sub_ok pre.fv fh (show |val (lfVN P x) - val (hi (lfVN P x) 27)| ≤ 2 ^ 64 from
        bd.trans (by norm_num))
      rw [← hvd, ← hvh, roundAt_of_onGrid hlg] at vdR
      have q1 : |(v - vh) * val (d64 N.c0h)| ≤ 2 := by
        rw [abs_mul]
        have := mul_le_mul bd bc (abs_nonneg _) (by norm_num); linarith only [this]
      have q2 : |v * val (d64 N.c0l)| ≤ 1 := by
        rw [abs_mul]
        have := mul_le_mul (hv.trans (by norm_num : (23 : ℝ) / 4000 ≤ 1)) bcl (abs_nonneg _) zero_le_one
        linarith only [this]
      have ls : |val (lfLoN P x)| ≤ 1 / 2 ^ 8 := by
        have := pre.hsb
        linarith only [hlo1, this]
      obtain ⟨f1, r1⟩ := lf_mul fdR fc (show
        |val (lfVN P x - hi (lfVN P x) 27) * val (d64 N.c0h)| ≤ 2 ^ 13 by
          rw [vdR]; exact q1.trans (by norm_num))
      rw [vdR] at r1
      obtain ⟨f2, r2⟩ := lf_mul pre.fv fcl (q2.trans (by norm_num))
      rw [← hvd] at r2
      have b2 := (r2.abs_le q2).2
      obtain ⟨f3, r3⟩ := lf_add f2 pre.flo (show
        |val (lfVN P x * d64 N.c0l) + val (lfLoN P x)| ≤ 2 ^ 13 by
          have := abs_add_le (val (lfVN P x * d64 N.c0l)) (val (lfLoN P x))
          linarith only [this, b2, ls])
      have b1 := (r1.abs_le q1).2
      have b3 : |val (lfVN P x * d64 N.c0l + lfLoN P x)| ≤ 2 := by
        have := (r3.abs_le (X := 3 / 2) (by
          have := abs_add_le (val (lfVN P x * d64 N.c0l)) (val (lfLoN P x))
          linarith only [this, b2, ls])).2
        linarith only [this]
      obtain ⟨f4, r4⟩ := lf_add f1 f3 (show
        |val ((lfVN P x - hi (lfVN P x) 27) * d64 N.c0h) +
          val (lfVN P x * d64 N.c0l + lfLoN P x)| ≤ 2 ^ 13 by
          have := abs_add_le (val ((lfVN P x - hi (lfVN P x) 27) * d64 N.c0h))
            (val (lfVN P x * d64 N.c0l + lfLoN P x))
          linarith only [this, b1, b3])
      -- in the mode `m`
      have dlo : |val (lnaLo m P x) - val (lfLoN P x)| ≤ 1 / 2 ^ 60 := by
        have := pre.hsb; linarith only [hlo, this]
      obtain ⟨gd, wd⟩ := subM_exact m fv fh' (lna_big (by rw [vv, eh]; exact bd.trans (by norm_num)))
        hlg'
      rw [vv, eh] at wd
      obtain ⟨g1, s1⟩ := lcr_mul m gd fc (by rw [wd]; exact q1.trans (by norm_num))
      rw [wd] at s1
      obtain ⟨g2, s2⟩ := lcr_mul m fv fcl (by rw [vv]; exact q2.trans (by norm_num))
      rw [vv] at s2
      have c2 := (s2.abs_le q2).2
      have lo' : |val (lnaLo m P x)| ≤ 1 / 2 ^ 7 := by
        have := abs_sub_abs_le_abs_sub (val (lnaLo m P x)) (val (lfLoN P x))
        linarith only [this, dlo, ls]
      obtain ⟨g3, s3⟩ := lcr_add m g2 fl (by
        have := abs_add_le (val (ExecFloat.Binary.mul (lnaV m P x) (d64 N.c0l) m)) (val (lnaLo m P x))
        linarith only [this, c2, lo'])
      have c1 := (s1.abs_le q1).2
      have c3 : |val (ExecFloat.Binary.add (ExecFloat.Binary.mul (lnaV m P x) (d64 N.c0l) m)
          (lnaLo m P x) m)| ≤ 2 := by
        have := (s3.abs_le (X := 3 / 2) (by
          have := abs_add_le (val (ExecFloat.Binary.mul (lnaV m P x) (d64 N.c0l) m)) (val (lnaLo m P x))
          linarith only [this, c2, lo'])).2
        linarith only [this]
      obtain ⟨g4, s4⟩ := lcr_add m g1 g3 (by
        have := abs_add_le (val (ExecFloat.Binary.mul (ExecFloat.Binary.sub (lnaV m P x)
          (hi (lnaV m P x) 27) m) (d64 N.c0h) m)) (val (ExecFloat.Binary.add
            (ExecFloat.Binary.mul (lnaV m P x) (d64 N.c0l) m) (lnaLo m P x) m))
        linarith only [this, c1, c3])
      have eA : lnaA m false P N x = ExecFloat.Binary.add (ExecFloat.Binary.mul
          (ExecFloat.Binary.sub (lnaV m P x) (hi (lnaV m P x) 27) m) (d64 N.c0h) m)
          (ExecFloat.Binary.add (ExecFloat.Binary.mul (lnaV m P x) (d64 N.c0l) m)
            (lnaLo m P x) m) m := by simp only [lnaA, Bool.false_eq_true, ↓reduceIte]
      have eR : lfRestN false P N x = (lfVN P x - hi (lfVN P x) 27) * d64 N.c0h +
          (lfVN P x * d64 N.c0l + lfLoN P x) := by simp only [lfRestN, Bool.false_eq_true, ↓reduceIte]
      rw [eA, eR]
      refine ⟨g4, ?_⟩
      have D := lna_restR (d := v - vh) (v := v) hl (by rw [vc] at bc; exact bc)
        (by rw [vcl] at bcl; exact hcl) dlo (by rw [vc] at r1; exact r1)
        (by rw [vc] at s1; exact s1) (by rw [vcl] at r2; exact r2) (by rw [vcl] at s2; exact s2)
        r3 s3 r4 s4
      have ll : |val (lfLoN P x)| ≤ M / 2 ^ 27 := by linarith only [hlo1, sM, M0]
      linarith only [D, vM, hlo, sM, ll, hM0, M0]
  obtain ⟨fa, da⟩ := ha
  have fa' := F.ha
  have small : |val (lnaA m e P N x)| ≤ |val (lnaS m P x) + val (lnaT m e P N x)| / 2 ^ 21 := by
    rw [vs, tv, ← hMd]
    have := abs_sub_abs_le_abs_sub (val (lnaA m e P N x)) (val (lfRestN e P N x))
    linarith only [this, da, fa', M0]
  have err : |val (lnaS m P x) + val (lnaT m e P N x) + val (lnaA m e P N x) +
      lfG L (val (lnaV m P x)) - Real.log (val x) / L| ≤
        4 * |val (lnaS m P x) + val (lnaT m e P N x)| / 2 ^ 70 := by
    rw [vv, vs, tv, ← hMd]
    have hY := F.hY
    rw [← hMd] at hY
    have E : val (lfSN P x) + val (lfTN e P N x) + val (lnaA m e P N x) + lfG L (val (lfVN P x)) -
        Real.log (val x) / L = (val (lfSN P x) + val (lfTN e P N x) + val (lfRestN e P N x) +
          lfG L (val (lfVN P x)) - Real.log (val x) / L) +
          (val (lnaA m e P N x) - val (lfRestN e P N x)) := by ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    linarith only [hY, da, M0]
  have S0 := abs_nonneg (val (lnaS m P x) + val (lnaT m e P N x))
  refine ⟨⟨fv, fs, ft, fa, by rw [vv]; exact hv, by rw [vs]; exact F.hsg, by rw [vs]; exact F.hsb,
    by rw [tv]; exact F.htb, by rw [vs, tv]; exact hts, by rw [vs, tv]; exact hM0, ?_,
    by linarith only [small, S0], by linarith only [err, S0]⟩, err, small⟩
  rw [vv, vs, tv, ← hMd, ← abs_mul_abs_self]
  have := mul_le_mul vM hv v0 (by positivity)
  linarith only [this, M0]

end Mathri.Log
