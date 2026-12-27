/-
`Mathri.Exp.NoFmaAlt.tinyDir` encloses `e^x` in every rounding mode (`tinyDir_encl`), for
`2^-56 ≤ |x| < 2^-38`, wherever every binary64 lies farther than `2^-161` from `e^x`.
-/
module

public import Mathri.Exp.F64.AnyMode.NoFma.Tiny
import Mathri.Exp.F64.AnyMode.NoFma.TinyTerms
import Mathri.Exp.F64.AnyMode.NoFma.TinyWords
import Mathri.Exp.F64.IN.TinyErr
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.Ends
import Mathri.F64.EndsX
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.TwoSum
import Mathri.Exp2.F64.IN.Fast

@[expose] public section

namespace Mathri.Exp.NoFmaAlt

open Mathri.IR Mathri.F64 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The enclosure -/

/-- **From `n`, the sum `s` and the facts of `e^x - n`**, the ends enclose strictly. -/
private theorem finish {n s : Binary64} {X S : ℝ} {j : ℕ} {N : ℤ} (fn : Fin64 n) (fs : Fin64 s)
    (n0 : 0 < val n) (hN : val n = N / 2 ^ j) (near : |Real.exp X - val n| < 1 / 2 ^ j)
    (mult : ∀ z : Binary64, Fin64 z → (val n < val z ∨ (val z < val n ∧ val n - 1 / 2 ^ j < val z)) →
      ∃ k : ℤ, val z = k / 2 ^ j)
    (hsign : (0 < S → 0 < val s) ∧ (S < 0 → val s < 0))
    (hS : (0 < Real.exp X - val n → 0 < S) ∧ (Real.exp X - val n < 0 → S < 0))
    (he : 1 / 2 ≤ Real.exp X)
    (hV : ∀ z : Binary64, Fin64 z → 1 / 2 ^ 161 < |val z - Real.exp X|) :
    EnclX (endsSF n (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))).1
      (endsSF n (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))).2 (Real.exp X) := by
  have ne : ∀ z : Binary64, Fin64 z → val z ≠ Real.exp X := by
    intro z hz h
    have := hV z hz
    rw [h, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by positivity))
  have d0 : Real.exp X - val n ≠ 0 := fun h => ne n fn (sub_eq_zero.1 h).symm
  have se : SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) (Real.exp X - val n) := by
    refine signW_bits fs (fun h0 => ?_) (fun hp => ?_) (fun hn => ?_)
    · rcases lt_or_gt_of_ne d0 with h | h
      · exact absurd (hsign.2 (hS.2 h)) (not_lt.2 h0.ge)
      · exact absurd (hsign.1 (hS.1 h)) (not_lt.2 h0.le)
    · rcases lt_or_gt_of_ne d0 with h | h
      · exact absurd (hsign.2 (hS.2 h)) (not_lt.2 hp.le)
      · exact h
    · rcases lt_or_gt_of_ne d0 with h | h
      · exact h
      · exact absurd (hsign.1 (hS.1 h)) (not_lt.2 hn.le)
  rw [endsSF_pos fn n0]
  refine enclX_gap fn n0 se (gap_grid hN near mult) ?_ (fun _ => ne)
  rw [abs_of_pos (Real.exp_pos _)]
  refine le_trans ?_ he
  rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **The enclosure for `x > 0`.** -/
private theorem encl_pos (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 56 ≤ |val x|)
    (h2 : |val x| < 1 / 2 ^ 38)
    (hV : ∀ z : Binary64, Fin64 z → 1 / 2 ^ 161 < |val z - Real.exp (val x)|)
    (hsg : ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    EnclX (tdEnds m x true).1 (tdEnds m x true).2 (Real.exp (val x)) := by
  obtain ⟨ft, vt, hts, fh, fab, fr, h0, h1h, gh, hlo, habs, hnear, hsmall⟩ := terms (m := m) hx h1 h2
  set t := |val x| with htd
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) h1
  have thi : t ≤ 1 / 2 ^ 38 := h2.le
  have X0 : 1 / 2 ^ 112 ≤ t ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h1 2
    rwa [div_pow, one_pow, ← pow_mul] at this
  have X1 : t ^ 2 ≤ 1 / 2 ^ 76 := by
    have := pow_le_pow_left₀ t0.le thi 2
    rwa [div_pow, one_pow, ← pow_mul] at this
  obtain ⟨f1, v1⟩ : Fin64 (ExecFloat.Binary.ofNatBits wOne64 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wOne64 : Binary64) = 1 := wOne64_spec
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast (2 : ℝ) 64]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have le1 : ∀ v : ℝ, |v| ≤ 4 → |v| ≤ 2 ^ (1023 : ℤ) := fun v h =>
    h.trans (le_trans (by norm_num) big)
  have he : 1 / 2 ≤ Real.exp (val x) := by
    have := Real.add_one_le_exp (val x)
    have := (abs_le.1 (show |val x| ≤ 1 / 2 ^ 38 from htd ▸ thi)).1
    linarith
  -- `e^x - 1 - x`
  have w0 : 0 ≤ Real.exp (val x) - 1 - val x := by
    have := Real.add_one_le_exp (val x); linarith only [this]
  have w1 : Real.exp (val x) - 1 - val x ≤ t ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := val x) (by rw [← htd]; exact thi.trans (by norm_num))
    rw [← sq_abs, ← htd] at this
    exact (le_abs_self _).trans this
  have err : ∀ v : ℝ, |Model.roundAt fmt v m - v| ≤ |v| / 2 ^ 52 + 2 * η := fun v => by
    have := roundAtM_err m v
    rwa [show 2 * (u : ℝ) = 1 / 2 ^ 52 by rw [u_val]; norm_num, one_div_mul_eq_div] at this
  have hη : (η : ℝ) ≤ 1 / 2 ^ 1000 := η_le'
  have xpos : val x = t := by
    have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      by_contra h
      have := abs_val_lt_of_word (x := x) (by omega)
      rw [← htd] at this
      have c : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 56 := by
        rw [show (1 : ℝ) / 2 ^ 56 = 2 ^ (-56 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact absurd (lt_of_lt_of_le this c) (not_lt.2 h1)
    rw [htd, abs_of_pos ((sign_word hx h52).1 hsg)]
  -- `k = ⌊t·2^52⌋`
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, (k : ℝ) / 2 ^ 52 ≤ t ∧ t < (k + 1) / 2 ^ 52 := by
    refine ⟨⌊t * 2 ^ 52⌋₊, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    · rw [lt_div_iff₀ (by positivity)]; exact Nat.lt_floor_add_one _
  have kb : k < 2 ^ 20 := by
    have : (k : ℝ) < 2 ^ 20 := by
      have := (div_le_iff₀ (by positivity)).1 (k1.trans thi)
      exact this.trans_lt (by norm_num)
    exact_mod_cast this
  obtain ⟨fc, vc⟩ := addM_spec m f1 ft (le1 _ (by
    rw [v1, vt, abs_of_pos (by linarith only [t0])]; linarith only [thi]))
  rw [v1, vt] at vc
  change Fin64 (tdC m x true) at fc
  change val (tdC m x true) = _ at vc
  have g0 : OnGrid (1 + (k : ℝ) / 2 ^ 52) := by
    have := (pos_of_word k (by omega)).1
    rw [← (pos_of_word k (by omega)).2]; exact onGrid_val this
  have g1 : OnGrid (1 + ((k + 1 : ℕ) : ℝ) / 2 ^ 52) := by
    have := (pos_of_word (k + 1) (by omega)).1
    rw [← (pos_of_word (k + 1) (by omega)).2]; exact onGrid_val this
  have bt := roundAtM_between m (z := 1 + t) g0 g1 (by linarith only [k1])
    (by push_cast; linarith only [k2])
  rw [← vc] at bt
  have clt : val (tdC m x true) < 2 := by
    refine lt_of_le_of_lt bt.2 ?_
    have : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast kb
    have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
    linarith only [this]
  have c1 : 1 ≤ val (tdC m x true) :=
    le_trans (le_add_of_nonneg_right (by positivity)) bt.1
  obtain ⟨n, n52, wn, vn⟩ := pos_word fc c1 clt
  have nk : k ≤ n ∧ n ≤ k + 1 := by
    rw [vn] at bt
    constructor
    · have := (div_le_div_iff_of_pos_right (by positivity)).1
        (show (k : ℝ) / 2 ^ 52 ≤ n / 2 ^ 52 by linarith only [bt.1])
      exact_mod_cast this
    · have := (div_le_div_iff_of_pos_right (by positivity)).1
        (show (n : ℝ) / 2 ^ 52 ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ 52 by linarith only [bt.2])
      exact_mod_cast this
  have gn : OnGrid ((n : ℝ) / 2 ^ 52) := by
    have := onGrid_of_int n (-52) (by rw [Nat.abs_cast]; exact_mod_cast n52.trans (by norm_num))
      (by norm_num)
    simpa [zpow_neg, div_eq_mul_inv] using this
  obtain ⟨fr1, vr1⟩ : Fin64 (tdR m x true) ∧ val (tdR m x true) = n / 2 ^ 52 := by
    have e : val (tdC m x true) - val (ExecFloat.Binary.ofNatBits wOne64 : Binary64) =
        n / 2 ^ 52 := by rw [v1, vn]; ring
    have nn : (n : ℝ) / 2 ^ 52 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast n52.le
    have := subM_exact m fc f1 (le1 _ (by
      rw [e, abs_of_nonneg (by positivity)]; linarith only [nn])) (by rw [e]; exact gn)
    rw [e] at this
    exact this
  have up : tdUp m x true = if n = k + 1 then 1#64 else 0#64 := by
    have h := word_lt_iff ft fr1 hts (by rw [vt]; exact le_trans (by norm_num) h1)
    rw [vt, vr1, abs_of_nonneg (by positivity)] at h
    have iff : t < (n : ℝ) / 2 ^ 52 ↔ n = k + 1 := by
      constructor
      · intro c
        have := (div_lt_div_iff_of_pos_right (by positivity)).1 (k1.trans_lt c)
        have : k < n := by exact_mod_cast this
        omega
      · intro c; rw [c]; push_cast; exact k2
    unfold tdUp
    by_cases c : n = k + 1
    · rw [ite_eq_left (h.2 (iff.2 c)), ite_eq_left c]
    · rw [ite_eq_right (fun d => c (iff.1 (h.1 d))), ite_eq_right c]
  have eg : tdG m x true = BitVec.ofNat 64 (1023 * 2 ^ 52 + k) := by
    unfold tdG
    rw [ite_eq_left rfl, up, wn]
    apply BitVec.eq_of_toNat_eq
    split_ifs with c
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have eg' : (tdG m x true).toNat = 1023 * 2 ^ 52 + k := by
    rw [eg, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have gk : OnGrid ((k : ℝ) / 2 ^ 52) := by
    have := onGrid_of_int k (-52) (by
      rw [Nat.abs_cast]; exact_mod_cast (kb.trans (by norm_num) : k < 2 ^ 53)) (by norm_num)
    simpa [zpow_neg, div_eq_mul_inv] using this
  have k0 : (0 : ℝ) ≤ (k : ℝ) / 2 ^ 52 := by positivity
  obtain ⟨fD, vD⟩ : Fin64 (tdD m x true) ∧ val (tdD m x true) = t - k / 2 ^ 52 := by
    obtain ⟨fg, vg⟩ := pos_of_word k (by omega)
    rw [← eg'] at fg vg
    have e : val (ExecFloat.Binary.ofNatBits (tdG m x true).toNat : Binary64) -
        val (ExecFloat.Binary.ofNatBits wOne64 : Binary64) = k / 2 ^ 52 := by rw [vg, v1]; ring
    obtain ⟨fi, vi⟩ := subM_exact m fg f1 (le1 _ (by
      rw [e, abs_of_nonneg k0]; linarith only [k1, thi])) (by rw [e]; exact gk)
    rw [e] at vi
    have grid : OnGrid (t - (k : ℝ) / 2 ^ 52) := by
      rcases Nat.eq_zero_or_pos k with c | c
      · rw [c]; simp only [Nat.cast_zero, zero_div, sub_zero]; rw [← vt]; exact onGrid_val ft
      · have k3 : (1 : ℝ) / 2 ^ 52 ≤ k / 2 ^ 52 := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast c) (by positivity)
        have k4 : t ≤ 2 * ((k : ℝ) / 2 ^ 52) := by
          have : ((k : ℝ) + 1) / 2 ^ 52 = k / 2 ^ 52 + 1 / 2 ^ 52 := by ring
          linarith only [k2, k3, this]
        rw [← sterbenz (by rw [← vt]; exact onGrid_val ft) gk k4 (by linarith only [k1, k0])]
        exact onGrid_roundAt _
    have := subM_exact m ft fi (le1 _ (by
      rw [vt, vi, abs_of_nonneg (by linarith only [k1])]; linarith only [thi, k0]))
      (by rw [vt, vi]; exact grid)
    rw [vt, vi] at this
    exact this
  have D0 : 0 ≤ t - (k : ℝ) / 2 ^ 52 := by linarith only [k1]
  have D1 : t - (k : ℝ) / 2 ^ 52 < 1 / 2 ^ 52 := by
    have : ((k : ℝ) + 1) / 2 ^ 52 = k / 2 ^ 52 + 1 / 2 ^ 52 := by ring
    linarith only [k2, this]
  obtain ⟨fn, vn'⟩ := pos_of_word (k + 1) (by omega)
  have en : tdN m x true = ExecFloat.Binary.ofNatBits (1023 * 2 ^ 52 + (k + 1)) := by
    unfold tdN
    rw [ite_eq_left rfl, eg]
    congr 1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [← en] at fn vn'
  -- the sum
  obtain ⟨fU, vU⟩ : Fin64 (ExecFloat.Binary.ofNatBits wU52 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wU52 : Binary64) = 1 / 2 ^ 52 := by
    have := of_decodes (w := wU52) (q := 1 / 2 ^ 52) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  obtain ⟨fq, vq⟩ := subM_spec m fD fU (le1 _ (by
    rw [vD, vU, abs_le]; constructor <;> linarith only [D0, D1]))
  rw [vD, vU] at vq
  set q := val (ExecFloat.Binary.sub (tdD m x true) (ExecFloat.Binary.ofNatBits wU52) m) with hqd
  have gu : OnGrid (1 / (2 : ℝ) ^ 52) := by rw [← vU]; exact onGrid_val fU
  have gu2 : OnGrid (-(1 / (2 : ℝ) ^ 53)) := onGrid_neg (onGrid_pow 53 (by norm_num))
  have qa : -(1 / 2 ^ 52) ≤ q ∧ q ≤ 0 := by
    have gu' := onGrid_neg gu
    have := roundAtM_between m (z := t - k / 2 ^ 52 - 1 / 2 ^ 52) gu' onGrid_zero
      (by linarith only [D0]) (by linarith only [D1])
    rwa [← vq] at this
  have qc : (1 / 2 ^ 53 ≤ t - k / 2 ^ 52 ∧ q = t - k / 2 ^ 52 - 1 / 2 ^ 52) ∨
      (t - k / 2 ^ 52 < 1 / 2 ^ 53 ∧ q ≤ -(1 / 2 ^ 53)) := by
    rcases le_or_gt (1 / 2 ^ 53) (t - (k : ℝ) / 2 ^ 52) with c | c
    · left
      refine ⟨c, ?_⟩
      rw [vq, roundAtM_of_onGrid m]
      rw [← sterbenz (u := t - k / 2 ^ 52) (v := 1 / 2 ^ 52) (by rw [← vD]; exact onGrid_val fD) gu
        (by linarith only [D1]) (by linarith only [c])]
      exact onGrid_roundAt _
    · right
      refine ⟨c, ?_⟩
      rw [vq, ← roundAtM_of_onGrid m gu2]
      exact Model.roundAt_mono fmt (by linarith only [c]) m
  have qh : |q + val (tdH m x)| ≤ t ^ 2 / 2 ^ 20 → OnGrid (q + val (tdH m x)) := by
    intro c
    have c' := abs_le.1 c
    have hb : 2 * val (tdH m x) ≥ -q := by linarith only [c'.1, hlo, X0]
    have hb' : val (tdH m x) ≤ 2 * -q := by linarith only [c'.2, hlo, X0]
    have := sterbenz gh (onGrid_neg (show OnGrid q by rw [hqd]; exact onGrid_val fq)) hb' hb
    rw [sub_neg_eq_add, add_comm] at this
    rw [← this]
    exact onGrid_roundAt _
  obtain ⟨f_1, v_1⟩ := addM_spec m fq fh (le1 _ (by
    rw [← hqd]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg h0]
      have := abs_le.2 ⟨qa.1, qa.2.trans (by positivity)⟩
      linarith only [this, h1h, X1])))
  rw [← hqd] at v_1
  obtain ⟨a1, -⟩ : |val (ExecFloat.Binary.add (ExecFloat.Binary.sub (tdD m x true)
      (ExecFloat.Binary.ofNatBits wU52) m) (tdH m x) m)| ≤ 1 ∧ True := by
    refine ⟨?_, trivial⟩
    have e := err (q + val (tdH m x))
    rw [← v_1] at e
    have := abs_le_of_sub e
    have s : |q + val (tdH m x)| ≤ 1 / 4 := (abs_add_le _ _).trans (by
      rw [abs_of_nonneg h0]
      have := abs_le.2 ⟨qa.1, qa.2.trans (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)⟩
      linarith only [this, h1h, X1])
    linarith only [this, s, hη]
  obtain ⟨f_2, v_2⟩ := addM_spec m f_1 fab (le1 _ ((abs_add_le _ _).trans
    (by linarith only [a1, habs, X1])))
  have a2 : |val (ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub (tdD m x true)
      (ExecFloat.Binary.ofNatBits wU52) m) (tdH m x) m) (tdAB m x) m)| ≤ 2 := by
    have e := err (val (ExecFloat.Binary.add (ExecFloat.Binary.sub (tdD m x true)
      (ExecFloat.Binary.ofNatBits wU52) m) (tdH m x) m) + val (tdAB m x))
    rw [← v_2] at e
    have := abs_le_of_sub e
    have s := (abs_add_le _ _).trans (add_le_add a1
      (habs.trans (show t ^ 2 / 2 ^ 24 ≤ 1 / 4 by linarith only [X1])))
    linarith only [this, s, hη]
  have rb : |val (tdRest m x)| ≤ 1 := by
    have := abs_le_of_sub hnear
    linarith only [this, hsmall, X1]
  obtain ⟨f_3, v_3⟩ := addM_spec m f_2 fr (le1 _ ((abs_add_le _ _).trans
    (by linarith only [a2, rb])))
  change Fin64 (tdS m x true) at f_3
  change val (tdS m x true) = _ at v_3
  set R := Real.exp (val x) - 1 - val x - val (tdH m x) - val (tdAB m x) with hRd
  have eS : Real.exp (val x) - val (tdN m x true) =
      (t - k / 2 ^ 52 - 1 / 2 ^ 52) + val (tdH m x) + val (tdAB m x) + R := by
    rw [vn', hRd, xpos]; push_cast; ring
  have far := hV _ fn
  rw [abs_sub_comm, eS] at far
  have S' : 1 / 2 ^ 161 < |q + val (tdH m x) + val (tdAB m x) + R| ∧
      ((0 < Real.exp (val x) - val (tdN m x true) → 0 < q + val (tdH m x) + val (tdAB m x) + R) ∧
        (Real.exp (val x) - val (tdN m x true) < 0 →
          q + val (tdH m x) + val (tdAB m x) + R < 0)) := by
    rcases qc with ⟨-, c⟩ | ⟨c, c'⟩
    · rw [eS, c]; exact ⟨far, id, id⟩
    · have hab := abs_le.1 habs
      have hr := abs_le.1 hsmall
      have neg : q + val (tdH m x) + val (tdAB m x) + R < -(1 / 2 ^ 54) := by
        linarith only [c', h1h, hab.2, hr.2, X1]
      have neg' : Real.exp (val x) - val (tdN m x true) < 0 := by
        rw [eS]; linarith only [c, h1h, hab.2, hr.2, X1]
      refine ⟨?_, fun p => absurd p (not_lt.2 neg'.le), fun _ => ?_⟩
      · rw [abs_of_neg (by linarith only [neg])]
        exact lt_trans (by norm_num : (1 : ℝ) / 2 ^ 161 < 1 / 2 ^ 54) (by linarith only [neg])
      · linarith only [neg]
  have sg := sum_sign m (q := q) (h := val (tdH m x)) (ab := val (tdAB m x)) (R := R)
    (R' := val (tdRest m x)) (X2 := t ^ 2) X1 X0 habs hsmall hnear S'.1 qh v_1 v_2 v_3
  unfold tdEnds
  refine finish (j := 52) (N := 2 ^ 52 + (k + 1)) fn f_3 ?_ ?_ ?_ ?_ sg S'.2 he hV
  · rw [vn']; positivity
  · rw [vn']; push_cast; ring
  · rw [eS, abs_lt]
    have hab := abs_le.1 habs
    have hr := abs_le.1 hsmall
    have pos : 0 ≤ val (tdH m x) + val (tdAB m x) + R := by
      have : val (tdH m x) + val (tdAB m x) + R = Real.exp (val x) - 1 - val x := by rw [hRd]; ring
      rw [this]; exact w0
    have up' : val (tdH m x) + val (tdAB m x) + R ≤ t ^ 2 := by
      have : val (tdH m x) + val (tdAB m x) + R = Real.exp (val x) - 1 - val x := by rw [hRd]; ring
      rw [this]; exact w1
    have pos' : 0 < val (tdH m x) + val (tdAB m x) + R := by
      linarith only [hlo, hab.1, hr.1, X0]
    constructor <;> linarith only [D0, D1, pos', up', X1]
  · intro z hz hc
    have z1 : 1 ≤ val z := by
      have : (1 : ℝ) + 1 / 2 ^ 52 ≤ val (tdN m x true) := by
        rw [vn']; push_cast
        have : (1 : ℝ) / 2 ^ 52 ≤ (k + 1) / 2 ^ 52 :=
          div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) k])
            (by positivity)
        linarith only [this]
      rcases hc with c | ⟨-, c⟩
      · linarith only [c, this]
      · linarith only [c, this]
    exact grid_mult (onGrid_val hz) 52 (.inr ⟨rfl, z1⟩)

/-- **The enclosure for `x < 0`.** -/
private theorem encl_neg (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 56 ≤ |val x|)
    (h2 : |val x| < 1 / 2 ^ 38)
    (hV : ∀ z : Binary64, Fin64 z → 1 / 2 ^ 161 < |val z - Real.exp (val x)|)
    (hsg : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    EnclX (tdEnds m x false).1 (tdEnds m x false).2 (Real.exp (val x)) := by
  obtain ⟨ft, vt, hts, fh, fab, fr, h0, h1h, gh, hlo, habs, hnear, hsmall⟩ := terms (m := m) hx h1 h2
  set t := |val x| with htd
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) h1
  have thi : t ≤ 1 / 2 ^ 38 := h2.le
  have X0 : 1 / 2 ^ 112 ≤ t ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h1 2
    rwa [div_pow, one_pow, ← pow_mul] at this
  have X1 : t ^ 2 ≤ 1 / 2 ^ 76 := by
    have := pow_le_pow_left₀ t0.le thi 2
    rwa [div_pow, one_pow, ← pow_mul] at this
  obtain ⟨f1, v1⟩ : Fin64 (ExecFloat.Binary.ofNatBits wOne64 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wOne64 : Binary64) = 1 := wOne64_spec
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast (2 : ℝ) 64]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have le1 : ∀ v : ℝ, |v| ≤ 4 → |v| ≤ 2 ^ (1023 : ℤ) := fun v h =>
    h.trans (le_trans (by norm_num) big)
  have he : 1 / 2 ≤ Real.exp (val x) := by
    have := Real.add_one_le_exp (val x)
    have := (abs_le.1 (show |val x| ≤ 1 / 2 ^ 38 from htd ▸ thi)).1
    linarith
  -- `e^x - 1 - x`
  have w0 : 0 ≤ Real.exp (val x) - 1 - val x := by
    have := Real.add_one_le_exp (val x); linarith only [this]
  have w1 : Real.exp (val x) - 1 - val x ≤ t ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := val x) (by rw [← htd]; exact thi.trans (by norm_num))
    rw [← sq_abs, ← htd] at this
    exact (le_abs_self _).trans this
  have err : ∀ v : ℝ, |Model.roundAt fmt v m - v| ≤ |v| / 2 ^ 52 + 2 * η := fun v => by
    have := roundAtM_err m v
    rwa [show 2 * (u : ℝ) = 1 / 2 ^ 52 by rw [u_val]; norm_num, one_div_mul_eq_div] at this
  have hη : (η : ℝ) ≤ 1 / 2 ^ 1000 := η_le'
  have xneg : val x = -t := by
    have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      by_contra h
      have := abs_val_lt_of_word (x := x) (by omega)
      rw [← htd] at this
      have c : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 56 := by
        rw [show (1 : ℝ) / 2 ^ 56 = 2 ^ (-56 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact absurd (lt_of_lt_of_le this c) (not_lt.2 h1)
    have := (sign_word hx h52).2 (by omega)
    rw [htd, abs_of_neg this, neg_neg]
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, (k : ℝ) / 2 ^ 53 ≤ t ∧ t < (k + 1) / 2 ^ 53 := by
    refine ⟨⌊t * 2 ^ 53⌋₊, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    · rw [lt_div_iff₀ (by positivity)]; exact Nat.lt_floor_add_one _
  have kb : k < 2 ^ 20 := by
    have : (k : ℝ) < 2 ^ 20 := by
      have := (div_le_iff₀ (by positivity)).1 (k1.trans thi)
      exact this.trans_lt (by norm_num)
    exact_mod_cast this
  obtain ⟨fc, vc⟩ := subM_spec m f1 ft (le1 _ (by
    rw [v1, vt, abs_le]; constructor <;> linarith only [t0, thi]))
  rw [v1, vt] at vc
  change Fin64 (tdC m x false) at fc
  change val (tdC m x false) = _ at vc
  have g0 : OnGrid (1 - ((k + 1 : ℕ) : ℝ) / 2 ^ 53) := by
    have := (low_of_word (k + 1) (by omega)).1
    rw [← (low_of_word (k + 1) (by omega)).2]; exact onGrid_val this
  have g1 : OnGrid (1 - (k : ℝ) / 2 ^ 53) := by
    have := (low_of_word k (by omega)).1
    rw [← (low_of_word k (by omega)).2]; exact onGrid_val this
  have bt := roundAtM_between m (z := 1 - t) g0 g1 (by push_cast; linarith only [k2])
    (by linarith only [k1])
  rw [← vc] at bt
  have c34 : 3 / 4 ≤ val (tdC m x false) := by
    refine le_trans ?_ bt.1
    have : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast kb
    have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    linarith only [this]
  have c1 : val (tdC m x false) ≤ 1 := bt.2.trans (sub_le_self _ (by positivity))
  obtain ⟨n, n51, wn, vn⟩ := low_word fc c34 c1
  have nk : k ≤ n ∧ n ≤ k + 1 := by
    rw [vn] at bt
    constructor
    · have := (div_le_div_iff_of_pos_right (by positivity)).1
        (show (k : ℝ) / 2 ^ 53 ≤ n / 2 ^ 53 by linarith only [bt.2])
      exact_mod_cast this
    · have := (div_le_div_iff_of_pos_right (by positivity)).1
        (show (n : ℝ) / 2 ^ 53 ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ 53 by linarith only [bt.1])
      exact_mod_cast this
  have gn : OnGrid ((n : ℝ) / 2 ^ 53) := by
    have := onGrid_of_int n (-53) (by
      rw [Nat.abs_cast]; exact_mod_cast (lt_of_le_of_lt n51 (by norm_num) : n < 2 ^ 53))
      (by norm_num)
    simpa [zpow_neg, div_eq_mul_inv] using this
  obtain ⟨fr1, vr1⟩ : Fin64 (tdR m x false) ∧ val (tdR m x false) = n / 2 ^ 53 := by
    have e : val (ExecFloat.Binary.ofNatBits wOne64 : Binary64) - val (tdC m x false) =
        n / 2 ^ 53 := by rw [v1, vn]; ring
    have nn : (n : ℝ) / 2 ^ 53 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (le_trans n51 (by norm_num) : n ≤ 2 ^ 53)
    have := subM_exact m f1 fc (le1 _ (by
      rw [e, abs_of_nonneg (by positivity)]; linarith only [nn])) (by rw [e]; exact gn)
    rw [e] at this
    exact this
  have up : tdUp m x false = if n = k + 1 then 1#64 else 0#64 := by
    have h := word_lt_iff ft fr1 hts (by rw [vt]; exact le_trans (by norm_num) h1)
    rw [vt, vr1, abs_of_nonneg (by positivity)] at h
    have iff : t < (n : ℝ) / 2 ^ 53 ↔ n = k + 1 := by
      constructor
      · intro c
        have := (div_lt_div_iff_of_pos_right (by positivity)).1 (k1.trans_lt c)
        have : k < n := by exact_mod_cast this
        omega
      · intro c; rw [c]; push_cast; exact k2
    unfold tdUp
    by_cases c : n = k + 1
    · rw [ite_eq_left (h.2 (iff.2 c)), ite_eq_left c]
    · rw [ite_eq_right (fun d => c (iff.1 (h.1 d))), ite_eq_right c]
  have eg : tdG m x false = BitVec.ofNat 64 (1023 * 2 ^ 52 - k) := by
    unfold tdG
    rw [ite_eq_right Bool.false_ne_true, up, wn]
    apply BitVec.eq_of_toNat_eq
    split_ifs with c
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have eg' : (tdG m x false).toNat = 1023 * 2 ^ 52 - k := by
    rw [eg, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have gk : OnGrid ((k : ℝ) / 2 ^ 53) := by
    have := onGrid_of_int k (-53) (by
      rw [Nat.abs_cast]; exact_mod_cast (kb.trans (by norm_num) : k < 2 ^ 53)) (by norm_num)
    simpa [zpow_neg, div_eq_mul_inv] using this
  have k0 : (0 : ℝ) ≤ (k : ℝ) / 2 ^ 53 := by positivity
  obtain ⟨fn, vn'⟩ := low_of_word k (by omega)
  rw [← eg'] at fn vn'
  obtain ⟨fD, vD⟩ : Fin64 (tdD m x false) ∧ val (tdD m x false) = t - k / 2 ^ 53 := by
    have e : val (ExecFloat.Binary.ofNatBits wOne64 : Binary64) -
        val (ExecFloat.Binary.ofNatBits (tdG m x false).toNat : Binary64) = k / 2 ^ 53 := by
      rw [vn', v1]; ring
    obtain ⟨fi, vi⟩ := subM_exact m f1 fn (le1 _ (by
      rw [e, abs_of_nonneg k0]; linarith only [k1, thi])) (by rw [e]; exact gk)
    rw [e] at vi
    have grid : OnGrid (t - (k : ℝ) / 2 ^ 53) := by
      rcases Nat.eq_zero_or_pos k with c | c
      · rw [c]; simp only [Nat.cast_zero, zero_div, sub_zero]; rw [← vt]; exact onGrid_val ft
      · have k3 : (1 : ℝ) / 2 ^ 53 ≤ k / 2 ^ 53 := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast c) (by positivity)
        have k4 : t ≤ 2 * ((k : ℝ) / 2 ^ 53) := by
          have : ((k : ℝ) + 1) / 2 ^ 53 = k / 2 ^ 53 + 1 / 2 ^ 53 := by ring
          linarith only [k2, k3, this]
        rw [← sterbenz (by rw [← vt]; exact onGrid_val ft) gk k4 (by linarith only [k1, k0])]
        exact onGrid_roundAt _
    have := subM_exact m ft fi (le1 _ (by
      rw [vt, vi, abs_of_nonneg (by linarith only [k1])]; linarith only [thi, k0]))
      (by rw [vt, vi]; exact grid)
    rw [vt, vi] at this
    exact this
  have D0 : 0 ≤ t - (k : ℝ) / 2 ^ 53 := by linarith only [k1]
  have D1 : t - (k : ℝ) / 2 ^ 53 < 1 / 2 ^ 53 := by
    have : ((k : ℝ) + 1) / 2 ^ 53 = k / 2 ^ 53 + 1 / 2 ^ 53 := by ring
    linarith only [k2, this]
  have en : tdN m x false = ExecFloat.Binary.ofNatBits (tdG m x false).toNat := by
    unfold tdN; rw [ite_eq_right Bool.false_ne_true]
  rw [← en] at fn vn'
  set q := -val (tdD m x false) with hqd
  have qv : q = -(t - k / 2 ^ 53) := by rw [hqd, vD]
  have qh : |q + val (tdH m x)| ≤ t ^ 2 / 2 ^ 20 → OnGrid (q + val (tdH m x)) := by
    intro c
    have c' := abs_le.1 c
    have hb : val (tdD m x false) ≤ 2 * val (tdH m x) := by
      rw [hqd] at c'; linarith only [c'.1, hlo, X0]
    have hb' : val (tdH m x) ≤ 2 * val (tdD m x false) := by
      rw [hqd] at c'; linarith only [c'.2, hlo, X0]
    have := sterbenz gh (onGrid_val fD) hb' hb
    rw [show val (tdH m x) - val (tdD m x false) = q + val (tdH m x) by rw [hqd]; ring] at this
    rw [← this]
    exact onGrid_roundAt _
  have Da : |val (tdD m x false)| ≤ 1 / 4 := by
    rw [vD, abs_of_nonneg D0]; linarith only [D1]
  obtain ⟨f_1, v_1⟩ := subM_spec m fh fD (le1 _ ((abs_sub _ _).trans (by
    rw [abs_of_nonneg h0]; linarith only [Da, h1h, X1])))
  rw [show val (tdH m x) - val (tdD m x false) = q + val (tdH m x) by rw [hqd]; ring] at v_1
  have a1 : |val (ExecFloat.Binary.sub (tdH m x) (tdD m x false) m)| ≤ 1 := by
    have e := err (q + val (tdH m x))
    rw [← v_1] at e
    have := abs_le_of_sub e
    have s : |q + val (tdH m x)| ≤ 1 / 2 := (abs_add_le _ _).trans (by
      rw [abs_of_nonneg h0, hqd, abs_neg]; linarith only [Da, h1h, X1])
    linarith only [this, s, hη]
  obtain ⟨f_2, v_2⟩ := addM_spec m f_1 fab (le1 _ ((abs_add_le _ _).trans
    (by linarith only [a1, habs, X1])))
  have a2 : |val (ExecFloat.Binary.add (ExecFloat.Binary.sub (tdH m x) (tdD m x false) m)
      (tdAB m x) m)| ≤ 2 := by
    have e := err (val (ExecFloat.Binary.sub (tdH m x) (tdD m x false) m) + val (tdAB m x))
    rw [← v_2] at e
    have := abs_le_of_sub e
    have s := (abs_add_le _ _).trans (add_le_add a1
      (habs.trans (show t ^ 2 / 2 ^ 24 ≤ 1 / 4 by linarith only [X1])))
    linarith only [this, s, hη]
  have rb : |val (tdRest m x)| ≤ 1 := by
    have := abs_le_of_sub hnear
    linarith only [this, hsmall, X1]
  obtain ⟨f_3, v_3⟩ := addM_spec m f_2 fr (le1 _ ((abs_add_le _ _).trans
    (by linarith only [a2, rb])))
  change Fin64 (tdS m x false) at f_3
  change val (tdS m x false) = _ at v_3
  set R := Real.exp (val x) - 1 - val x - val (tdH m x) - val (tdAB m x) with hRd
  have eS : Real.exp (val x) - val (tdN m x false) =
      q + val (tdH m x) + val (tdAB m x) + R := by
    rw [vn', hRd, xneg, qv]; ring
  have far := hV _ fn
  rw [abs_sub_comm, eS] at far
  have sg := sum_sign m (q := q) (h := val (tdH m x)) (ab := val (tdAB m x)) (R := R)
    (R' := val (tdRest m x)) (X2 := t ^ 2) X1 X0 habs hsmall hnear far qh v_1 v_2 v_3
  unfold tdEnds
  refine finish (j := 53) (N := 2 ^ 53 - k) (S := q + val (tdH m x) + val (tdAB m x) + R)
    fn f_3 ?_ ?_ ?_ ?_ sg (by rw [eS]; exact ⟨id, id⟩) he hV
  · have : (k : ℝ) / 2 ^ 53 < 1 := by linarith only [k1, thi]
    rw [vn']; linarith only [this]
  · rw [vn']; push_cast; ring
  · rw [eS, abs_lt]
    have hab := abs_le.1 habs
    have hr := abs_le.1 hsmall
    have e : val (tdH m x) + val (tdAB m x) + R = Real.exp (val x) - 1 - val x := by rw [hRd]; ring
    have pos' : 0 < val (tdH m x) + val (tdAB m x) + R := by
      linarith only [hlo, hab.1, hr.1, X0]
    have up' : val (tdH m x) + val (tdAB m x) + R ≤ t ^ 2 := by rw [e]; exact w1
    rw [qv]
    constructor <;> linarith only [D0, D1, pos', up', X1]
  · intro z hz hc
    have z1 : 1 / 2 ≤ val z := by
      have : (3 : ℝ) / 4 ≤ val (tdN m x false) := by
        rw [vn']
        have : (k : ℝ) / 2 ^ 53 ≤ 1 / 4 := by linarith only [k1, thi]
        linarith only [this]
      rcases hc with c | ⟨-, c⟩
      · linarith only [c, this]
      · linarith only [c, this]
    exact grid_mult (onGrid_val hz) 53 (.inl ⟨rfl, z1⟩)

/-- **The tiny enclosure**, for `2^-56 ≤ |x| < 2^-38`, in every rounding mode, wherever every
binary64 lies farther than `2^-161` from `e^x`. -/
theorem tinyDir_encl (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 56 ≤ |val x|)
    (h2 : |val x| < 1 / 2 ^ 38)
    (hV : ∀ z : Binary64, Fin64 z → 1 / 2 ^ 161 < |val z - Real.exp (val x)|) :
    EnclX (tinyDir m x).1 (tinyDir m x).2 (Real.exp (val x)) := by
  unfold tinyDir
  rw [show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  split_ifs with hsg
  · exact encl_pos m hx h1 h2 hV hsg
  · exact encl_neg m hx h1 h2 hV hsg

end Mathri.Exp.NoFmaAlt
