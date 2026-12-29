/-
`1/a` of the binary64 Fresnel integrals: `r` next to it, `s` of 26 bits, `fh = s/4` exact and `dr` next to `1/(4a) - fh`
(`rec_spec`), with FMA and without.
-/
module

public import Mathri.Special.Fresnel.F64.Kit
import Mathri.F64.Hi26
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Near
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Fresnel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem hi_form {x : Binary64} (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-60 : ℤ) ≤ val x) :
    ∃ (K L : ℕ) (e : ℤ), 2 ^ 25 ≤ K ∧ K < 2 ^ 26 ∧ L < 2 ^ 27 ∧ val x < 2 ^ (e + 53) ∧ -200 ≤ e ∧ Fin64 (hi26 x) ∧ val (hi26 x) = K * 2 ^ (e + 27) ∧
      val x = K * 2 ^ (e + 27) + L * 2 ^ e := by
  obtain ⟨M, E, vx, m0, m1, -, -, fh, vh⟩ := hi26_spec fx (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
  have p := two_zpow_pos E
  have lt : val x < 2 ^ (E + 53) := by
    rw [vx, zpow_add₀ (by norm_num), mul_comm]
    refine mul_lt_mul_of_pos_left ?_ p
    have : (M : ℝ) < 2 ^ 53 := by exact_mod_cast m1
    exact this.trans_eq (by norm_num)
  have E0 : -60 < E + 53 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h0.trans_lt lt)
  refine ⟨M / 2 ^ 27, M % 2 ^ 27, E, by omega, by omega, Nat.mod_lt _ (by norm_num), lt, by omega, fh, vh, ?_⟩
  have e : ((2 ^ 27 * (M / 2 ^ 27) + M % 2 ^ 27 : ℕ) : ℝ) = M := congrArg _ (Nat.div_add_mod M (2 ^ 27))
  rw [vx, ← e, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (27 : ℤ) = 2 ^ 27 by norm_num]
  generalize M / 2 ^ 27 = q
  generalize M % 2 ^ 27 = m
  push_cast; ring

private theorem one_word : Fin64 (d64 wO.toNat) ∧ val (d64 wO.toNat) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wO.toNat) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at v; exact ⟨f, v⟩

private theorem quarter_word : Fin64 (d64 wQ) ∧ val (d64 wQ) = 1 / 4 := by
  have h := of_decodes (w := wQ) (q := 1 / 4) (by decide +kernel)
  push_cast at h; exact h

/-- A quarter is exact. -/
private theorem quarter {x : Binary64} (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-900 : ℤ) ≤ val x) (h1 : val x ≤ 2 ^ 64) :
    Fin64 (x * d64 wQ) ∧ val (x * d64 wQ) = val x / 4 := by
  obtain ⟨fq, vq⟩ := quarter_word
  have x0 : 0 < val x := (two_zpow_pos _).trans_le h0
  have e : val x * val (d64 wQ) = val x / 2 / 2 := by rw [vq]; ring
  have g1 := onGrid_half (onGrid_val fx) (by rw [abs_of_pos x0]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
  have g2 := onGrid_half g1 (by
    rw [abs_of_pos (by linarith only [x0])]
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-900 : ℤ) / 2 := by
      rw [le_div_iff₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (div_le_div_of_nonneg_right h0 (by norm_num)))
  obtain ⟨f, v⟩ := mul_ok fx fq (by rw [e, abs_of_pos (by linarith only [x0])]; linarith only [x0, h1])
  exact ⟨f, by rw [v, e, roundAt_of_onGrid g2]; ring⟩

/-- `1 - a·s`, rounded once. -/
private theorem res_spec (b : Bool) {a r : Binary64} (fa : Fin64 a) (fr : Fin64 r) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 53)
    (r0 : (2 : ℝ) ^ (-60 : ℤ) ≤ val r) (s0 : 0 ≤ 1 - val a * val (hi26 r) + 1 / 2 ^ 20) (s1 : 1 - val a * val (hi26 r) ≤ 1 / 2 ^ 20) :
    Fin64 (resF b a (hi26 r)) ∧ val (resF b a (hi26 r)) = Model.roundAt fmt (1 - val a * val (hi26 r)) := by
  obtain ⟨fo, vo⟩ := one_word
  obtain ⟨K, L, e, -, k1, -, -, e0, fs, vs, -⟩ := hi_form fr r0
  have bd : |1 - val a * val (hi26 r)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [s0, s1]
  cases b
  · obtain ⟨J, I, g, j0, j1, i1, -, g0, fh, vh, va⟩ := hi_form fa (le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) a1)
    have pe := two_zpow_pos e
    have pg := two_zpow_pos g
    have pe7 := two_zpow_pos (e + 27)
    have pg7 := two_zpow_pos (g + 27)
    have hs0 : 0 ≤ val (hi26 r) := by rw [vs]; positivity
    have hh0 : 0 ≤ val (hi26 a) := by rw [vh]; positivity
    -- the low half
    have dl : val a - val (hi26 a) = I * 2 ^ g := by rw [vh]; linarith only [va]
    have gi : OnGrid (val a - val (hi26 a)) := by
      rw [dl]; exact onGrid_of_int I g (by rw [Nat.abs_cast]; omega) (by omega)
    have dl0 : 0 ≤ val a - val (hi26 a) := by rw [dl]; positivity
    have dl1 : val a - val (hi26 a) ≤ val a / 2 ^ 20 := by
      have h52 : (2 : ℝ) ^ 25 ≤ J := by exact_mod_cast j0
      have i1' : (I : ℝ) ≤ 2 ^ 27 := by exact_mod_cast i1.le
      have : (2 : ℝ) ^ (g + 27) = 2 ^ 27 * 2 ^ g := by rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
      rw [dl, le_div_iff₀ (by positivity), va, this]
      have a := mul_le_mul_of_nonneg_right i1' pg.le
      have b := mul_le_mul_of_nonneg_right h52 pg.le
      have c : 0 ≤ (I : ℝ) * 2 ^ g := by positivity
      norm_num at a b c ⊢; linarith only [a, b, c]
    obtain ⟨f1, v1⟩ := sub_ex fa fh gi (by rw [abs_of_nonneg dl0]; exact (sub_le_self _ hh0).trans (a2.trans (by norm_num)))
    have as2 : val a * val (hi26 r) ≤ 2 := by linarith only [s0]
    have hs : val (hi26 a) * val (hi26 r) ≤ val a * val (hi26 r) := mul_le_mul_of_nonneg_right (by linarith only [dl0]) hs0
    have ls : (val a - val (hi26 a)) * val (hi26 r) ≤ 1 / 2 ^ 19 :=
      (mul_le_mul_of_nonneg_right dl1 hs0).trans (by rw [div_mul_eq_mul_div]; norm_num at as2 ⊢; linarith only [as2])
    have ls0 : 0 ≤ (val a - val (hi26 a)) * val (hi26 r) := mul_nonneg dl0 hs0
    have hp0 : 0 ≤ val (hi26 a) * val (hi26 r) := mul_nonneg hh0 hs0
    have split : val a * val (hi26 r) = val (hi26 a) * val (hi26 r) + (val a - val (hi26 a)) * val (hi26 r) := by ring
    have g1 : OnGrid (val (hi26 a) * val (hi26 r)) := by
      rw [vh, vs, show (J : ℝ) * 2 ^ (g + 27) * (K * 2 ^ (e + 27)) = ((J * K : ℕ) : ℤ) * 2 ^ (g + 27 + (e + 27)) by
        rw [zpow_add₀ (by norm_num) (g + 27)]; push_cast; ring]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.mul_lt_mul'' j1 k1).trans_le (by norm_num)
    have g2 : OnGrid ((val a - val (hi26 a)) * val (hi26 r)) := by
      rw [dl, vs, show (I : ℝ) * 2 ^ g * (K * 2 ^ (e + 27)) = ((I * K : ℕ) : ℤ) * 2 ^ (g + (e + 27)) by
        rw [zpow_add₀ (by norm_num) g]; push_cast; ring]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.mul_lt_mul'' i1 k1).trans_le (by norm_num)
    obtain ⟨f2, v2⟩ := mul_ok fh fs (by rw [abs_of_nonneg hp0]; exact (hs.trans as2).trans (by norm_num))
    rw [roundAt_of_onGrid g1] at v2
    obtain ⟨f3, v3⟩ := mul_ok f1 fs (by rw [v1, abs_of_nonneg ls0]; exact ls.trans (by norm_num))
    rw [v1, roundAt_of_onGrid g2] at v3
    have hp1 : 1 / 2 ≤ val (hi26 a) * val (hi26 r) := by norm_num at s1 ls ⊢; linarith only [s1, ls, split]
    obtain ⟨f4, v4⟩ := sub_ok fo f2
      (by rw [vo, v2, abs_le]; constructor <;> linarith only [hs, as2, hp0])
    rw [vo, v2, sterbenz onGrid_one g1 (by linarith only [hp1]) (by linarith only [hs, as2])] at v4
    have fin : val (d64 wO.toNat - hi26 a * hi26 r) - val ((a - hi26 a) * hi26 r) = 1 - val a * val (hi26 r) := by
      rw [v4, v3]; ring
    obtain ⟨f5, v5⟩ := sub_ok f4 f3 (by rw [fin]; exact bd.trans (by norm_num))
    rw [fin] at v5
    exact ⟨f5, v5⟩
  · have e : val (-a) * val (hi26 r) + val (d64 wO.toNat) = 1 - val a * val (hi26 r) := by rw [val_neg fa, vo]; ring
    have f : Fin64 (ExecFloat.Binary.fma (-a) (hi26 r) (d64 wO.toNat)) := fma_fin (neg_fin fa) fs fo (by
      rw [e]; exact big64 (bd.trans (by norm_num)))
    have v := fma_val f
    rw [e] at v
    exact ⟨f, v⟩

/-- **`1/a`** and its quarter. -/
theorem rec_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 47 / 8 ≤ val a) (h1 : val a ≤ 2 ^ 53) :
    let r := d64 wO.toNat / a
    let h := hi26 r * d64 wQ
    let d := resF b a (hi26 r) * (r * d64 wQ)
    (Fin64 r ∧ |val r - 1 / val a| ≤ 1 / val a / 2 ^ 53 + 1 / 2 ^ 200) ∧
      (Fin64 h ∧ 0 ≤ val h ∧ val h ≤ 1 / val a * (1001 / 4000) ∧ (val a ≤ 2 ^ 21 → ∃ k : ℤ, val h * 2 ^ 52 = k)) ∧
      Fin64 d ∧ |val d - (1 / val a / 4 - val h)| ≤ 1 / val a / 2 ^ 78 ∧ |1 / val a / 4 - val h| ≤ 1 / val a / 2 ^ 26 := by
  intro r h d
  obtain ⟨fo, vo⟩ := one_word
  have a0 : 0 < val a := by linarith only [h0]
  set R := 1 / val a with hR
  have aR : val a * R = 1 := by rw [hR]; field_simp
  have R1 : 1 / 2 ^ 53 ≤ R := by rw [hR]; exact one_div_le_one_div_of_le a0 h1
  have R2 : R ≤ 8 / 47 := by rw [hR, div_le_div_iff₀ a0 (by norm_num)]; linarith only [h0]
  have R0 : 0 < R := lt_of_lt_of_le (by positivity) R1
  obtain ⟨fr, vr⟩ := div_ok fo fa a0.ne' (by rw [vo, ← hR, abs_of_pos R0]; exact R2.trans (by norm_num))
  have er := rn_err (val (d64 wO.toNat) / val a)
  rw [← vr, vo, ← hR, abs_of_pos R0] at er
  obtain ⟨er1, er2⟩ := abs_le.1 er
  have r1 : R * (999 / 1000) ≤ val r := by norm_num at er1 R1 ⊢; linarith only [er1, R1]
  have r2 : val r ≤ R * (1001 / 1000) := by norm_num at er2 R1 ⊢; linarith only [er2, R1]
  have r3 : (2 : ℝ) ^ (-60 : ℤ) ≤ val r := by norm_num at R1 ⊢; linarith only [R1, r1]
  obtain ⟨fs, s1, s2, s3, -, -⟩ := hi26_split fr (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) r3)
    (by refine le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num)); linarith only [r2, R2])
  obtain ⟨K, L, e, -, k1, -, lt, e0, -, vs, -⟩ := hi_form fr r3
  have s4 : R * (998 / 1000) ≤ val (hi26 r) := by norm_num at s3; linarith only [s3, r1, r2]
  have big : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-60 : ℤ) / 2 := by
    rw [le_div_iff₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fh, vh⟩ := quarter fs (big.trans (by norm_num at R1 ⊢; linarith only [R1, s4])) (by norm_num; linarith only [s2, r2, R2])
  obtain ⟨fq, vq⟩ := quarter fr (big.trans (by norm_num at r3 ⊢; linarith only [r3])) (by norm_num; linarith only [r2, R2])
  -- the residual
  have rs : R - val (hi26 r) ≤ R * (1 / 2 ^ 25 + 1 / 2 ^ 51) := by norm_num at er1 R1 s3 ⊢; linarith only [er1, R1, s3, er2]
  have rs' : -(R * (1 / 2 ^ 52)) ≤ R - val (hi26 r) := by norm_num at er2 R1 ⊢; linarith only [er2, R1, s2]
  have ρ1 : 1 - val a * val (hi26 r) ≤ 1 / 2 ^ 25 + 1 / 2 ^ 51 := by
    have := mul_le_mul_of_nonneg_left rs a0.le
    rw [mul_sub, aR, ← mul_assoc, aR, one_mul] at this; exact this
  have ρ2 : -(1 / 2 ^ 52) ≤ 1 - val a * val (hi26 r) := by
    have := mul_le_mul_of_nonneg_left rs' a0.le
    rw [mul_sub, aR, mul_neg, ← mul_assoc, aR, one_mul] at this; exact this
  obtain ⟨fe, ve⟩ := res_spec b fa fr (by linarith only [h0]) h1 r3 (by norm_num at ρ2 ⊢; linarith only [ρ2]) (ρ1.trans (by norm_num))
  have hd : R / 4 - val h = (1 - val a * val (hi26 r)) * (R / 4) := by
    show R / 4 - val (hi26 r * d64 wQ) = _
    rw [vh]; linear_combination (val (hi26 r) / 4) * aR
  set ρ := 1 - val a * val (hi26 r) with hρ
  have aρ : |ρ| ≤ 1 / 2 ^ 25 + 1 / 2 ^ 51 := by rw [abs_le]; exact ⟨by norm_num at ρ2 ⊢; linarith only [ρ2], ρ1⟩
  have ee := rn_err ρ
  rw [← ve] at ee
  refine ⟨⟨fr, er⟩, ⟨fh, by show 0 ≤ val (hi26 r * d64 wQ); rw [vh]; positivity, by show val (hi26 r * d64 wQ) ≤ _; rw [vh]; linarith only [s2, r2], fun a21 => ?_⟩, ?_⟩
  · have R21 : 1 / 2 ^ 21 ≤ R := by rw [hR]; exact one_div_le_one_div_of_le a0 a21
    have : (2 : ℝ) ^ (-22 : ℤ) < 2 ^ (e + 53) := lt_of_le_of_lt (by norm_num at R21 ⊢; linarith only [R21, r1]) lt
    have e1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    refine ⟨K * 2 ^ (e + 77).toNat, ?_⟩
    show val (hi26 r * d64 wQ) * 2 ^ 52 = _
    rw [vh, vs, show (K : ℝ) * 2 ^ (e + 27) / 4 * 2 ^ 52 = K * (2 ^ (e + 27) * 2 ^ (50 : ℤ)) by norm_num; ring, ← zpow_add₀ (by norm_num)]
    push_cast
    rw [← zpow_natCast]
    exact congrArg (fun z : ℤ => (K : ℝ) * (2 : ℝ) ^ z) (by omega)
  · -- the product
    set ε := val (resF b a (hi26 r)) with hε
    have eε : |ε - ρ| ≤ 101 / 100 / 2 ^ 78 := ee.trans (by norm_num at aρ ⊢; linarith only [aρ])
    have erR : |val r - R| ≤ R * (101 / 100 / 2 ^ 53) := er.trans (by norm_num at R1 ⊢; linarith only [R1])
    have aε : |ε| ≤ 1 / 2 ^ 24 := by
      have := abs_add_le (ε - ρ) ρ
      rw [sub_add_cancel] at this; norm_num at this eε aρ ⊢; linarith only [this, eε, aρ]
    have pr : |ε * val (r * d64 wQ) - ρ * (R / 4)| ≤ R * (21 / 10 / 2 ^ 80) := by
      rw [vq, show ε * (val r / 4) - ρ * (R / 4) = (ε - ρ) * (val r / 4) + ρ * ((val r - R) / 4) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_div (val r - R), abs_of_nonneg (by linarith only [r1, R0] : 0 ≤ val r / 4), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have m1 := mul_le_mul eε (by linarith only [r2] : val r / 4 ≤ R * (1001 / 4000)) (by linarith only [r1, R0]) (by positivity)
      have m2 := mul_le_mul aρ (div_le_div_of_nonneg_right erR (by norm_num : (0 : ℝ) ≤ 4)) (by positivity) (by positivity)
      refine (add_le_add m1 m2).trans ?_
      norm_num; linarith only [R0]
    have aρR : |ρ * (R / 4)| ≤ R * (1 / 2 ^ 27 + 1 / 2 ^ 53) := by
      rw [abs_mul, abs_of_pos (by linarith only [R0] : 0 < R / 4)]
      refine (mul_le_mul_of_nonneg_right aρ (by linarith only [R0])).trans (le_of_eq (by ring))
    have ap : |ε * val (r * d64 wQ)| ≤ R * (1 / 2 ^ 27 + 1 / 2 ^ 52) := by
      have := abs_add_le (ε * val (r * d64 wQ) - ρ * (R / 4)) (ρ * (R / 4))
      rw [sub_add_cancel] at this; norm_num at this pr aρR ⊢; linarith only [this, pr, aρR, R0]
    obtain ⟨fd, vd⟩ := mul_ok fe fq (ap.trans (by norm_num; linarith only [R2]))
    have ed := rn_err (ε * val (r * d64 wQ))
    rw [← vd] at ed
    refine ⟨fd, ?_, ?_⟩
    · rw [hd]
      have := abs_sub_le (val d) (ε * val (r * d64 wQ)) (ρ * (R / 4))
      refine this.trans ((add_le_add ed pr).trans ?_)
      norm_num at ap R1 ⊢; linarith only [ap, R1]
    · rw [hd]; refine aρR.trans ?_
      norm_num; linarith only [R0]

end Mathri.Special.Fresnel.F64
