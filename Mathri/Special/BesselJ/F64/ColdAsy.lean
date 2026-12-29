/-
The cold path of the binary64 `j0`, `j1`, `y0`, `y1` on the asymptotic form: `coldX` within one ulp of the function next to its zeros.
-/
module

public import Mathri.Special.BesselJ.F64.FarAsy
public import Mathri.Special.BesselJ.F64.ColdZ
public import Mathri.Special.BesselJ.F64.ColdX
public import Mathri.Special.BesselJ.F64.ColdData
public import Mathri.Special.BesselJ.F64.Cert.AsyC
import Mathri.Special.BesselJ.F64.Cert.Near0
import Mathri.Special.BesselJ.F64.Cert.Near1
import Mathri.Special.BesselJ.F64.Cert.PiTop
import Mathri.F64.PiDistHCert
import Mathri.F64.EndsX
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.Poly Mathri.Special.BesselJ Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 3000

/-- The amplitude is `1` but for a little. -/
private theorem amp_ge' {D : FarC} {C A : ℝ} (O : FarCOK D C A) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 8 / 11) : 15 / 16 ≤ amp D.bt t := by
  have tt0 := mul_nonneg t0.le t0.le
  have tt : t * t ≤ (8 / 11) ^ 2 := by rw [pow_two]; exact mul_le_mul t1 t1 t0.le (by norm_num)
  have q := (abs_pvF_le (h := t * t) (by rw [abs_of_nonneg tt0]; exact tt.trans (by norm_num)) (fls D.bt)).trans O.hA
  have m := mul_le_mul tt q (abs_nonneg _) (by norm_num)
  have n := O.hA2
  rw [← abs_of_nonneg tt0, ← abs_mul, abs_of_nonneg tt0] at m
  have := (abs_le.1 (m.trans n)).1
  unfold amp; linarith only [this]

/-- The relative error next to a zero. -/
private theorem rel_near {S E1 E2 A N : ℝ} {T H : ℕ} (hN : 0 < N) (hS : (H : ℝ) ≤ 2 * |S| * N) (hT : T ≤ H) (e1 : E1 ≤ 1 / 2 ^ 69)
    (e2 : E2 * N * 2 ^ 59 ≤ T) (hA : 15 / 16 ≤ A) : E1 * |S| + E2 ≤ 9 / 2 ^ 61 * (A * |S|) := by
  have t : (T : ℝ) ≤ H := by exact_mod_cast hT
  have a1 := mul_le_mul_of_nonneg_right e1 (abs_nonneg S)
  have a2 := mul_le_mul_of_nonneg_right hA (abs_nonneg S)
  have b : E2 * 2 ^ 59 ≤ 2 * |S| := le_of_mul_le_mul_right (by linarith only [e2, t, hS]) hN
  linarith only [a1, a2, b, abs_nonneg S]

/-- **`coldX` on a form**, as `farX_asy`. -/
theorem coldX_asy (b : Bool) {D : FarC} {A : ℝ} (O : FarCOK D √(2 / Real.pi) A) {off n : ℕ} (ho : off < 256) (hn : off + 32 = 64 * n) {x : Binary64}
    (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI off x % 128 = 0) {cs : List (ℕ × ℕ)} (hcs : cs ≠ []) {φ : ℝ}
    (hφ : φ = 32 / val x * hornR cs (32 / val x * (32 / val x))) {T : ℕ} (hN : Near cs T (val x) φ) {G S0 E1 E2 : ℝ} (e1 : E1 ≤ 1 / 2 ^ 69)
    (e2 : E2 * 2 ^ 256 * 2 ^ 59 ≤ T) (hS : S0 = Real.sin (val x + φ + off * Real.pi / 128))
    (h : |G - √(2 / (Real.pi * val x)) * (amp D.bt (32 / val x) * S0)| ≤ √(2 / (Real.pi * val x)) * (E1 * |S0| + E2)) :
    Fin64 (coldX b D cs off x) ∧ |val (coldX b D cs off x) - G| ≤ ulp G := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hcs
  obtain ⟨mX, mY, mF, H, hc, hT, hY, hF, hd⟩ := hN
  have x0 : 0 < val x := by linarith only [hx]
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_le_four
  have hA := amp_ge' O (t := 32 / val x) (by positivity) (by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx])
  refine coldX_spec b O (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_le_one.2 ?_) ho fx hx hk hc hφ hY hF ?_ fun S eS hS7 => ?_
  · rw [le_div_iff₀ Real.pi_pos]; linarith only [hπ']
  · rw [div_le_one Real.pi_pos]; linarith only [hπ]
  · intro K hK
    obtain ⟨m, rfl⟩ : ∃ m, K = 128 * m := ⟨K / 128, by omega⟩
    have := hd (2 * m - n)
    have hn' : (off : ℝ) + 32 = 64 * n := by exact_mod_cast hn
    replace hn' : (off : ℝ) = 64 * n - 32 := by linarith only [hn']
    rw [hn']
    refine this.trans_eq ?_
    congr 2; push_cast; ring
  rw [← hS] at eS
  subst eS
  rw [← div_div, Real.sqrt_div' _ x0.le] at h
  set q := √(2 / Real.pi) / √(val x)
  have q0 : 0 ≤ q := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [mul_assoc]
  refine h.trans ?_
  rw [show 9 / 2 ^ 61 * (q * amp D.bt (32 / val x) * |S|) = q * (9 / 2 ^ 61 * (amp D.bt (32 / val x) * |S|)) by ring]
  exact mul_le_mul_of_nonneg_left (rel_near (by positivity) hS7 hT e1 e2 hA) q0

/-- The phase of `cs` is that of the certificate. -/
theorem phase0 (x : ℝ) : 32 / x * hornR ColdData.c0 (32 / x * (32 / x)) = ph 110 Cert.AsyC.p0 x := by
  have p := (wordsOK_spec ColdData.h0_ok).2.1 (32 / x * (32 / x))
  have q := (wordsOK_spec ColdData.l0_ok).2.1 (32 / x * (32 / x))
  rw [hornR_eq, show 32 / x = 32 * (1 / x) by ring] at *
  show _ = odd Cert.AsyC.p0 (1 / x) / 2 ^ 110
  rw [odd]
  simp only [ColdData.h0Z, ColdData.l0Z, Cert.AsyC.p0, ev] at p q ⊢
  push_cast at p q ⊢
  linear_combination (32 * (1 / x) / 2 ^ 125) * p + (32 * (1 / x) / 2 ^ 183) * q

theorem phase1 (x : ℝ) : 32 / x * hornR ColdData.c1 (32 / x * (32 / x)) = ph 153 Cert.AsyC.p1 x := by
  have p := (wordsOK_spec ColdData.h1_ok).2.1 (32 / x * (32 / x))
  have q := (wordsOK_spec ColdData.l1_ok).2.1 (32 / x * (32 / x))
  rw [hornR_eq, show 32 / x = 32 * (1 / x) by ring] at *
  show _ = odd Cert.AsyC.p1 (1 / x) / 2 ^ 153
  rw [odd]
  simp only [ColdData.h1Z, ColdData.l1Z, Cert.AsyC.p1, ev] at p q ⊢
  push_cast at p q ⊢
  linear_combination (32 * (1 / x) / 2 ^ 127) * p + (32 * (1 / x) / 2 ^ 182) * q

private theorem hornR_le {cs : List (ℕ × ℕ)} {Kh Kl a : ℕ} {Ph Pl : List ℤ} (h : wordsOK Kh (cs.map Prod.fst) Ph = true)
    (l : wordsOK Kl (cs.map Prod.snd) Pl = true) (hh : l1 Ph * 2 ^ Kl * 2 ^ 20 + l1 Pl * 2 ^ Kh * 2 ^ 20 ≤ a * 2 ^ Kh * 2 ^ Kl) {x : ℝ} (hx : 44 ≤ x) :
    |32 / x * hornR cs (32 / x * (32 / x))| ≤ 32 / x * (a / 2 ^ 20) := by
  have x0 : 0 < x := by linarith only [hx]
  have t0 : 0 ≤ 32 / x := by positivity
  have t1 : 32 / x ≤ 1 := by rw [div_le_one x0]; linarith only [hx]
  rw [abs_mul, abs_of_nonneg t0]
  refine mul_le_mul_of_nonneg_left ((hornR_abs (by rw [abs_of_nonneg (mul_nonneg t0 t0)]; exact (mul_le_mul t1 t1 t0 zero_le_one).trans_eq (one_mul 1))).trans ?_) t0
  have e := (wordsOK_spec h).2.2
  have f := (wordsOK_spec l).2.2
  have g : (l1 Ph : ℝ) * 2 ^ Kl * 2 ^ 20 + l1 Pl * 2 ^ Kh * 2 ^ 20 ≤ a * 2 ^ Kh * 2 ^ Kl := by exact_mod_cast hh
  rw [← e, ← f] at g
  have p : (0 : ℝ) < 2 ^ Kh := by positivity
  have q : (0 : ℝ) < 2 ^ Kl := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (mul_pos p q)
  linarith only [g]

theorem phase0_le {x : ℝ} (hx : 44 ≤ x) : |ph 110 Cert.AsyC.p0 x| ≤ 32 / x * ((4102 : ℕ) / 2 ^ 20) := by
  rw [← phase0]; exact hornR_le ColdData.h0_ok ColdData.l0_ok (by decide +kernel) hx
theorem phase1_le {x : ℝ} (hx : 44 ≤ x) : |ph 153 Cert.AsyC.p1 x| ≤ 32 / x * ((12298 : ℕ) / 2 ^ 20) := by
  rw [← phase1]; exact hornR_le ColdData.h1_ok ColdData.l1_ok (by decide +kernel) hx

/-- No binary64 number is near a multiple of `π/4`; `4x` of the last binade is beyond the rows of the library. -/
theorem quarter_dist {x : Binary64} (fx : Fin64 x) (hx : 2 ^ 63 ≤ val x) (k : ℤ) (k0 : k ≠ 0) : 17 / 2 ^ 64 ≤ |4 * val x - k * Real.pi| := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) hx
  have g := onGrid_val fx
  have g4 : OnGrid (4 * val x) := by
    obtain ⟨m, e, h, a, c⟩ := g
    exact ⟨m, e + 2, by rw [h, zpow_add₀ two_ne_zero]; norm_num; ring, a, by omega⟩
  have hM : val x < 2 ^ (1024 : ℤ) := by
    have h := (le_abs_self _).trans_lt ((abs_val_le_max fx).trans_lt max_lt_two_1024)
    rwa [show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast]
  have e : (2 : ℝ) ^ (1026 : ℤ) = 4 * 2 ^ (1024 : ℤ) := by rw [show (1026 : ℤ) = 1024 + 2 by norm_num, zpow_add₀ two_ne_zero, mul_comm]; norm_num
  rcases lt_or_ge (4 * val x) (2 ^ (1025 : ℤ)) with h | h
  · exact Mathri.F64.PiDistHCert.pi_dist g4 (by rw [abs_of_pos (by linarith only [x0])]; exact h) k k0
  · refine Cert.PiTop.dist g4 (by rw [abs_of_pos (by linarith only [x0])]; exact h) ?_ k k0
    rw [abs_of_pos (by linarith only [x0]), show (1025 : ℤ) + 1 = 1026 by norm_num, e]
    linarith only [hM]

/-- Every binary64 number from 44 on is as far from the zeros as the cold path needs. -/
theorem near0 {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) :
    Near ColdData.c0 (bif decide (val x ≤ 2 ^ 10) then 2 ^ 200 else 2 ^ 190) (val x) (ph 110 Cert.AsyC.p0 (val x)) := by
  have g := onGrid_val fx
  have p := phase0_le hx
  rcases le_or_gt (val x) (2 ^ 10) with h | h
  · rw [decide_eq_true h]; exact Cert.Near0.nearA g hx h p
  rw [decide_eq_false (not_le.2 h)]
  rcases le_total (val x) (2 ^ 63) with h' | h'
  · exact Cert.Near0.nearB g (le_trans (by norm_num) h.le) h' p
  · exact near_top Cert.Near0.top (by norm_num) h' p (quarter_dist fx h')

theorem near1 {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) :
    Near ColdData.c1 (bif decide (val x ≤ 2 ^ 10) then 2 ^ 200 else 2 ^ 190) (val x) (ph 153 Cert.AsyC.p1 (val x)) := by
  have g := onGrid_val fx
  have p := phase1_le hx
  rcases le_or_gt (val x) (2 ^ 10) with h | h
  · rw [decide_eq_true h]; exact Cert.Near1.nearA g hx h p
  rw [decide_eq_false (not_le.2 h)]
  rcases le_total (val x) (2 ^ 63) with h' | h'
  · exact Cert.Near1.nearB g (le_trans (by norm_num) h.le) h' p
  · exact near_top Cert.Near1.top (by norm_num) h' p (quarter_dist fx h')

private theorem e2a : ((1 / 2 ^ 115 : ℚ) : ℝ) * 2 ^ 256 * 2 ^ 59 ≤ ((2 ^ 200 : ℕ) : ℝ) := by push_cast; norm_num
private theorem e2c : ((1 / 2 ^ 131 : ℚ) : ℝ) * 2 ^ 256 * 2 ^ 59 ≤ ((2 ^ 190 : ℕ) : ℝ) := by push_cast; norm_num
private theorem e1 : ((1 / 2 ^ 69 : ℚ) : ℝ) ≤ 1 / 2 ^ 69 := by push_cast; exact le_rfl

/-- The certificate of the form from 44 on, and the better one from 1024 on. -/
private theorem form0 {x : ℝ} (hx : 44 ≤ x) : ∃ E2 : ℝ, E2 * 2 ^ 256 * 2 ^ 59 ≤ ((bif decide (x ≤ 2 ^ 10) then 2 ^ 200 else 2 ^ 190 : ℕ) : ℝ) ∧
    |jR 0 x - √(2 / (Real.pi * x)) * (amp far0.bt (32 / x) * Real.cos (x + ph 110 Cert.AsyC.p0 x - (2 * (0 : ℕ) + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (((1 / 2 ^ 69 : ℚ) : ℝ) * |Real.cos (x + ph 110 Cert.AsyC.p0 x - (2 * (0 : ℕ) + 1) * Real.pi / 4)| + E2) ∧
      |yR 0 x - √(2 / (Real.pi * x)) * (amp far0.bt (32 / x) * Real.sin (x + ph 110 Cert.AsyC.p0 x - (2 * (0 : ℕ) + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (((1 / 2 ^ 69 : ℚ) : ℝ) * |Real.sin (x + ph 110 Cert.AsyC.p0 x - (2 * (0 : ℕ) + 1) * Real.pi / 4)| + E2) := by
  have x0 : 0 < x := by linarith only [hx]
  rw [(far0_form x).2]
  rcases le_or_gt x (2 ^ 10) with h | h
  · rw [decide_eq_true h]
    exact ⟨_, e2a, asyD_spec Cert.AsyC.ok0a (by norm_num) x0 ((one_div_le_one_div_of_le (by norm_num) hx).trans (by norm_num))⟩
  · rw [decide_eq_false (not_le.2 h)]
    exact ⟨_, e2c, asyD_spec Cert.AsyC.ok0c (by norm_num) x0 ((one_div_le_one_div_of_le (by norm_num) h.le).trans (by norm_num))⟩

/-- The certificate of the form from 44 on, and the better one from 1024 on. -/
private theorem form1 {x : ℝ} (hx : 44 ≤ x) : ∃ E2 : ℝ, E2 * 2 ^ 256 * 2 ^ 59 ≤ ((bif decide (x ≤ 2 ^ 10) then 2 ^ 200 else 2 ^ 190 : ℕ) : ℝ) ∧
    |jR 1 x - √(2 / (Real.pi * x)) * (amp far1.bt (32 / x) * Real.cos (x + ph 153 Cert.AsyC.p1 x - (2 * (1 : ℕ) + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (((1 / 2 ^ 69 : ℚ) : ℝ) * |Real.cos (x + ph 153 Cert.AsyC.p1 x - (2 * (1 : ℕ) + 1) * Real.pi / 4)| + E2) ∧
      |yR 1 x - √(2 / (Real.pi * x)) * (amp far1.bt (32 / x) * Real.sin (x + ph 153 Cert.AsyC.p1 x - (2 * (1 : ℕ) + 1) * Real.pi / 4))| ≤
        √(2 / (Real.pi * x)) * (((1 / 2 ^ 69 : ℚ) : ℝ) * |Real.sin (x + ph 153 Cert.AsyC.p1 x - (2 * (1 : ℕ) + 1) * Real.pi / 4)| + E2) := by
  have x0 : 0 < x := by linarith only [hx]
  rw [(far1_form x).2]
  rcases le_or_gt x (2 ^ 10) with h | h
  · rw [decide_eq_true h]
    exact ⟨_, e2a, asyD_spec Cert.AsyC.ok1a (by norm_num) x0 ((one_div_le_one_div_of_le (by norm_num) hx).trans (by norm_num))⟩
  · rw [decide_eq_false (not_le.2 h)]
    exact ⟨_, e2c, asyD_spec Cert.AsyC.ok1c (by norm_num) x0 ((one_div_le_one_div_of_le (by norm_num) h.le).trans (by norm_num))⟩

/-- **The cold path of `j0`.** -/
theorem j0_cold (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI 32 x % 128 = 0) :
    Fin64 (coldX b far0 ColdData.c0 32 x) ∧ |val (coldX b far0 ColdData.c0 32 x) - jR 0 (val x)| ≤ ulp (jR 0 (val x)) := by
  obtain ⟨E2, e2, h⟩ := form0 hx
  refine coldX_asy b far0_ok (n := 1) (by norm_num) (by norm_num) fx hx hk (by decide) (phase0 _).symm (near0 fx hx) e1 e2 ?_ h.1
  rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring

/-- **The cold path of `j1`.** -/
theorem j1_cold (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI 224 x % 128 = 0) :
    Fin64 (coldX b far1 ColdData.c1 224 x) ∧ |val (coldX b far1 ColdData.c1 224 x) - jR 1 (val x)| ≤ ulp (jR 1 (val x)) := by
  obtain ⟨E2, e2, h⟩ := form1 hx
  refine coldX_asy b far1_ok (n := 4) (by norm_num) (by norm_num) fx hx hk (by decide) (phase1 _).symm (near1 fx hx) e1 e2 ?_ h.1
  rw [← Real.sin_add_pi_div_two, ← Real.sin_add_two_pi]; congr 1; push_cast; ring

/-- **The cold path of `y0`.** -/
theorem y0_cold (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI 224 x % 128 = 0) :
    Fin64 (coldX b far0 ColdData.c0 224 x) ∧ |val (coldX b far0 ColdData.c0 224 x) - yR 0 (val x)| ≤ ulp (yR 0 (val x)) := by
  obtain ⟨E2, e2, h⟩ := form0 hx
  refine coldX_asy b far0_ok (n := 4) (by norm_num) (by norm_num) fx hx hk (by decide) (phase0 _).symm (near0 fx hx) e1 e2 ?_ h.2
  rw [← Real.sin_add_two_pi]; congr 1; push_cast; ring

/-- **The cold path of `y1`.** -/
theorem y1_cold (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) (hk : farI 160 x % 128 = 0) :
    Fin64 (coldX b far1 ColdData.c1 160 x) ∧ |val (coldX b far1 ColdData.c1 160 x) - yR 1 (val x)| ≤ ulp (yR 1 (val x)) := by
  obtain ⟨E2, e2, h⟩ := form1 hx
  refine coldX_asy b far1_ok (n := 3) (by norm_num) (by norm_num) fx hx hk (by decide) (phase1 _).symm (near1 fx hx) e1 e2 ?_ h.2
  rw [← Real.sin_add_two_pi]; congr 1; push_cast; ring

end Mathri.Special.BesselJ.F64
