/-
**The FMA-free kernel of the arctangent family, in every rounding mode** (`anfK_spec`): as
`Mathri.Atan.amK_spec`, for `anfK`.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Kernel
public import Mathri.Atan.F64.AnyMode.KernelSpec
public import Mathri.Atan.F64.AnyMode.NoFma.KernelErr
import Mathri.Atan.F64.XTab
import Mathri.Atan.F64.CoreW
import Mathri.Atan.F64.CR.XKerR
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.Split
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- A product and a sum, as `maM` without FMA. -/
theorem anf_maM (m : Mode) {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b)
    (hc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C)
    (hs : 4 * (A * B) + C ≤ 2 ^ 63) :
    Fin64 (maM m false a b c) ∧
      |val (maM m false a b c) - (val a * val b + val c)| ≤
        |val a * val b + val c| / 2 ^ 52 + |val a * val b| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (maM m false a b c)| ≤ 2 * (A * B + C) + 1 := by
  obtain ⟨f, e, g⟩ := maM_err m false ha hb hc hA hB hC hs
  refine ⟨f, e.trans (le_of_eq (by ring)), g⟩

/-- A sum near zero relative to one term is exact. -/
theorem anf_onGrid_near {p c : ℝ} (hp : OnGrid p) (hc : OnGrid c) (h : |p + c| ≤ |c| / 2) :
    OnGrid (p + c) := by
  have key : ∀ p c : ℝ, OnGrid p → OnGrid c → 0 ≤ c → |p + c| ≤ c / 2 → OnGrid (p + c) := by
    intro p c hp hc c0 h
    have h' := abs_le.1 h
    have s := sterbenz hc (onGrid_neg hp) (by linarith only [h'.2, c0]) (by linarith only [h'.1, c0])
    rw [sub_neg_eq_add, add_comm] at s
    rw [← s]; exact onGrid_roundAtM .nearest _
  rcases le_total 0 c with c0 | c0
  · rw [abs_of_nonneg c0] at h; exact key p c hp hc c0 h
  · rw [abs_of_nonpos c0] at h
    have := key (-p) (-c) (onGrid_neg hp) (onGrid_neg hc) (neg_nonneg.2 c0)
      (by rwa [← neg_add, abs_neg])
    rw [← neg_add] at this
    simpa using onGrid_neg this

/-- **`anfE` rounds `ab + c` once** where `c` almost cancels `ab`. -/
theorem anfE_spec (m : Mode) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha0 : val a = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (200 : ℤ))
    (hb0 : val b = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (200 : ℤ))
    (hc0 : val c = 0 ∨ 1 / 2 ^ 500 ≤ |val c|) (hc1 : |val c| ≤ 2 ^ 100)
    (h : |val a * val b + val c| ≤ |val c| / 4) :
    Fin64 (anfE m a b c) ∧ val (anfE m a b c) = Model.roundAt fmt (val a * val b + val c) m := by
  have le500 : (2 : ℝ) ^ (200 : ℤ) ≤ 2 ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big : (2 : ℝ) ^ 450 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 450 = 2 ^ (450 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fp, fpe, vpe⟩ := peM_spec m false fa fb ha0 (ha1.trans le500) hb0 (hb1.trans le500)
  change Fin64 (dkPM m a b _) at fpe
  change val (dkPM m a b _) = _ at vpe
  have ep := am_weaken (roundAtM_err m (val a * val b))
  have vp : val (ExecFloat.Binary.mul a b m) = Model.roundAt fmt (val a * val b) m := by
    refine (mulM_spec m fa fb ((pm ha1 hb1).trans ?_)).2
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [← vp] at ep
  unfold anfE
  dsimp only
  generalize ExecFloat.Binary.mul a b m = p at *
  have hab : |val a * val b| ≤ |val c| * (5 / 4) := by
    have := abs_sub_abs_le_abs_sub (val a * val b) (-val c)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith only [this, h, abs_nonneg (val c)]
  have pc : |val p + val c| ≤ |val c| / 2 := by
    rcases hc0 with c0 | c0
    · have z : val a * val b = 0 := abs_nonpos_iff.1 (by
        rwa [c0, abs_zero, zero_mul] at hab)
      rw [c0, add_zero]
      rw [vp, z, roundAtM_of_onGrid m onGrid_zero]; norm_num
    · have t : (1 : ℝ) / 2 ^ 1000 ≤ |val c| / 2 ^ 400 := le_trans (by norm_num)
        (div_le_div_of_nonneg_right c0 (by positivity))
      have e : val p + val c = (val a * val b + val c) + (val p - val a * val b) := by ring
      rw [e]
      have := abs_add_le (val a * val b + val c) (val p - val a * val b)
      linarith only [this, h, ep, hab, t, abs_nonneg (val c)]
  have s0 : |val p + val c| ≤ 2 ^ (1023 : ℤ) :=
    pc.trans (le_trans (by linarith only [hc1, abs_nonneg (val c)] : |val c| / 2 ≤ 2 ^ 450) big)
  obtain ⟨fs, vs⟩ := addM_exact m fp fc s0 (anf_onGrid_near (onGrid_val fp) (onGrid_val fc) pc)
  have e : val (ExecFloat.Binary.add p c m) + val (dkPM m a b p) = val a * val b + val c := by
    rw [vs, vpe]; ring
  have r := addM_spec m fs fpe (by
    rw [e]; exact (h.trans (by linarith only [hc1, abs_nonneg (val c)] :
      |val c| / 4 ≤ 2 ^ 450)).trans big)
  exact ⟨r.1, by rw [r.2, e]⟩

/-- `1 - v` is a binary64 value for a binary64 value `1 ≤ v ≤ 2^17`. -/
private theorem am_onGrid_one_sub {v : ℝ} (hv : OnGrid v) (h1 : 1 ≤ v) (h2 : v ≤ 2 ^ 17) :
    OnGrid (1 - v) := by
  have hv0 : 0 < v := by linarith only [h1]
  obtain ⟨E, hE1, hE2⟩ := exists_binade hv0.ne'
  rw [abs_of_pos hv0] at hE1 hE2
  have hE0 : 0 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_zero] at this
    linarith only [this, hE2, h1]
  have hE17 : E ≤ 17 := by
    by_contra hc
    have : (2 : ℝ) ^ (18 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, hE1, h2]
  obtain ⟨n, hn⟩ := exists_int_of_le hv E (by rwa [abs_of_pos hv0])
  have hm : IsMul (E - 52) (1 - v) := IsMul.sub (IsMul.one (by omega)) ⟨n, hn⟩
  refine onGrid_isMul (by omega) hm (B := v - 1) (by rw [abs_sub_comm, abs_of_nonneg (by
    linarith only [h1])]) ?_
  rw [show E - 52 + 53 = E + 1 by ring]
  linarith only [hE2]

/-- The polynomial in the mode `m`. -/
theorem anfP_spec (m : Mode) {S : Binary64} {z : ℝ} (fS : Fin64 S) (hz : |z| ≤ 1 / 250)
    (eS : |val S - z * z| ≤ |z * z| / 2 ^ 52 + 1 / 2 ^ 1000) :
    Fin64 (anfP m S) ∧ |val (anfP m S) - amPe (z * z)| ≤ 1 / 2 ^ 51 ∧
      |val (anfP m S)| ≤ 35 / 100 := by
  have hI := F64.CR.FastData.inst
  obtain ⟨f3, hc3⟩ := hI.c3
  obtain ⟨f5, hc5⟩ := hI.c5
  obtain ⟨f7, hc7⟩ := hI.c7
  obtain ⟨f9, hc9⟩ := hI.c9
  have c1 : ∀ {c d : ℝ}, |c - d| ≤ 1 / 2 ^ 55 → |d| ≤ 1 / 3 → |c| ≤ 1 := fun h h' => by
    have := abs_sub_abs_le_abs_sub _ _ |>.trans h
    linarith only [this, h']
  have b3 := c1 hc3 (by norm_num); have b5 := c1 hc5 (by norm_num)
  have b7 := c1 hc7 (by norm_num); have b9 := c1 hc9 (by norm_num)
  have bS : |val S| ≤ 1 := by
    have zz : |z * z| ≤ 1 / 250 * (1 / 250) := am_mul hz hz
    have := am_size eS zz
    exact this.trans (by norm_num)
  unfold anfP
  obtain ⟨fS2, eS2, bS2⟩ := am_mulM m fS fS bS bS (by norm_num)
  obtain ⟨f97, e9, b97⟩ := anf_maM m fS f9 f7 bS b9 b7 (by norm_num)
  obtain ⟨f53, e5, b53⟩ := anf_maM m fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fP, eP, -⟩ := anf_maM m fS2 f97 f53 bS2 b97 b53 (by norm_num)
  obtain ⟨h1, h2, -⟩ := anfk_poly hz hc3 hc5 hc7 hc9 eS eS2 e9 e5 eP
  exact ⟨fP, h1, h2⟩

/-- **The Taylor branch.** -/
private theorem anfKT_spec (m : Mode) {qh ql : Binary64} (fqh : Fin64 qh) (fql : Fin64 ql)
    (h0 : 1 / 2 ^ 500 ≤ val qh) (h1 : val qh ≤ 129 / 32768) (hl : |val ql| ≤ val qh / 2 ^ 48) :
    Fin64 (anfKT m qh ql).1 ∧ Fin64 (anfKT m qh ql).2 ∧
      |val (anfKT m qh ql).1 + val (anfKT m qh ql).2 - arctan (val qh + val ql)| ≤
        arctan (val qh + val ql) / 2 ^ 63 ∧
      |val (anfKT m qh ql).2| ≤ arctan (val qh + val ql) / 2 ^ 16 := by
  have hq : 0 < val qh := lt_of_lt_of_le (by positivity) h0
  have bq : |val qh| ≤ 1 := by rw [abs_of_pos hq]; linarith only [h1]
  have bl : |val ql| ≤ 1 := by linarith only [hl, h1, hq]
  have hz : |val qh| ≤ 1 / 250 := by rw [abs_of_pos hq]; linarith only [h1]
  unfold anfKT
  obtain ⟨fS, eS, bS⟩ := am_mulM m fqh fqh bq bq (by norm_num)
  obtain ⟨fT, eT, bT⟩ := am_mulM m fqh fS bq bS (by norm_num)
  obtain ⟨fP, hP, hPb⟩ := anfP_spec m fS hz eS
  have nS := neg_fin fS
  have bnS : |val (-ExecFloat.Binary.mul qh qh m)| ≤ 2 * (1 * 1) + 1 := by
    rw [val_neg fS, abs_neg]; exact bS
  obtain ⟨fv, ev, bv⟩ := anf_maM m nS fql fql bnS bl bl (by norm_num)
  rw [val_neg fS] at ev
  have bP : |val (anfP m (ExecFloat.Binary.mul qh qh m))| ≤ 1 := hPb.trans (by norm_num)
  obtain ⟨fL, eL, -⟩ := anf_maM m fT fP fv bT bP bv (by norm_num)
  have h := anfk_taylor h0 h1 hl eS eT hP hPb ev eL
  have A := (abs_nonneg _).trans h.2
  exact ⟨fqh, fL, h.1.trans (by linarith only [A]), h.2⟩

/-- The table point is short: with `qh = M·2^(E-1075)`, `t = j·2^(E-1029)`. -/
private theorem anf_units {qh t : Binary64} (fqh : Fin64 qh) (hq0 : 129 / 32768 ≤ val qh)
    (hq1 : val qh < 255) (ht : t = d64 (a64TW qh).toNat) (ft : Fin64 t) (_ht0 : 0 < val t) :
    ∃ E M j : ℤ, val qh = M * 2 ^ (E - 1075) ∧ val t = j * 2 ^ (E - 1029) ∧
      |M - j * 2 ^ 46| ≤ 2 ^ 45 ∧ 64 ≤ j ∧ j ≤ 128 ∧ 1014 ≤ E ∧ E ≤ 1031 := by
  obtain ⟨hn, hv⟩ := am_word fqh (le_trans (by norm_num) hq0)
  rw [F64.sp64_bits] at hn hv
  have hs : ExecFloat.Binary.toNatBits qh < 2 ^ 63 := by
    by_contra hc
    have hm : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits qh % 2 ^ 63 := by
      have hw := toNatBits_lt64 qh
      by_contra h
      have := abs_val_lt_of_word (x := qh) (by omega)
      have h2 : (2 : ℝ) ^ (-1022 : ℤ) < 129 / 32768 := by norm_num
      exact absurd ((le_abs_self _).trans_lt (this.trans h2)) (not_lt.2 hq0)
    have w := val_word fqh hm
    rw [ite_eq_right hc] at w
    have := wordAbs_pos (ExecFloat.Binary.toNatBits qh % 2 ^ 63)
    linarith only [w, this, hq0]
  set b := ExecFloat.Binary.toNatBits qh with hbd
  have hT := a64TW_toNat qh hs
  rw [← hbd] at hT
  set T := (a64TW qh).toNat with hTd
  set E := b / 2 ^ 52 with hEd
  have hQ := wordAbs_eq_of (w := b) (E := E) (Or.inl rfl)
  have p0 := two_zpow_pos ((E : ℤ) - 1075)
  -- the exponent
  have e8 : (2 : ℝ) ^ (-9 : ℤ) < 129 / 32768 := by norm_num
  have hM0 : (2 ^ 52 : ℤ) ≤ (b : ℤ) - ((E : ℤ) - 1) * 2 ^ 52 := by omega
  have hM1 : (b : ℤ) - ((E : ℤ) - 1) * 2 ^ 52 < 2 ^ 53 := by omega
  have lo : (2 : ℝ) ^ ((E : ℤ) - 1023) ≤ val qh := by
    rw [hv, hQ, show (E : ℤ) - 1023 = 52 + ((E : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ p0.le
    rw [show (2 : ℝ) ^ (52 : ℤ) = ((2 ^ 52 : ℤ) : ℝ) by norm_num]; exact_mod_cast hM0
  have hi : val qh < (2 : ℝ) ^ ((E : ℤ) - 1022) := by
    rw [hv, hQ, show (E : ℤ) - 1022 = 53 + ((E : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]
    refine mul_lt_mul_of_pos_right ?_ p0
    rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℤ) : ℝ) by norm_num]; exact_mod_cast hM1
  have E1 : 1014 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ ((E : ℤ) - 1022) ≤ 2 ^ (-9 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact absurd (hq0.trans_lt (hi.trans_le this)) (not_lt.2 e8.le)
  have E2 : E ≤ 1030 := by
    by_contra hc
    have : (2 : ℝ) ^ (8 : ℤ) ≤ 2 ^ ((E : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, lo, hq1]
  have hTlt : T < 2 ^ 63 := by omega
  have hTn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    rw [ht, show ExecFloat.Binary.toNatBits (d64 T) = T from toNatBits_ofNatBits_lt T (by omega),
      Nat.mod_eq_of_lt hTlt]
    omega
  have htv : val t = wordAbs T := by
    rw [val_word ft hTn, ht, show ExecFloat.Binary.toNatBits (d64 T) = T from
      toNatBits_ofNatBits_lt T (by omega), Nat.mod_eq_of_lt hTlt]
    simp only [hTlt, ↓reduceIte, one_mul]
  have hTE := wordAbs_eq_of (w := T) (E := E) (by omega)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (T : ℤ) - ((E : ℤ) - 1) * 2 ^ 52 = j * 2 ^ 46 :=
    ⟨((b + 2 ^ 45) / 2 ^ 46 : ℕ) - ((E : ℤ) - 1) * 2 ^ 6, by push_cast [hT]; omega⟩
  refine ⟨E, (b : ℤ) - ((E : ℤ) - 1) * 2 ^ 52, j, ?_, ?_, ?_, by omega, by omega, by omega,
    by omega⟩
  · rw [hv, hQ]
  · rw [htv, hTE, hj, show (E : ℤ) - 1029 = 46 + ((E : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]
    push_cast; ring
  · rw [abs_le]; constructor <;> omega

/-- `t·t`, `(qh - t)·t` and `1 + t·t` are exact. -/
private theorem anf_split (m : Mode) {qh t n : Binary64} (fqh : Fin64 qh) (ft : Fin64 t)
    (fn : Fin64 n) (hq0 : 129 / 32768 ≤ val qh) (hq1 : val qh < 255)
    (ht : t = d64 (a64TW qh).toNat) (ht0 : 0 < val t) (vn : val n = val qh - val t) :
    (Fin64 (ExecFloat.Binary.mul t t m) ∧ val (ExecFloat.Binary.mul t t m) = val t * val t) ∧
      (Fin64 (ExecFloat.Binary.mul n t m) ∧ val (ExecFloat.Binary.mul n t m) = val n * val t) ∧
      (Fin64 (ExecFloat.Binary.add (d64 wOne64) (ExecFloat.Binary.mul t t m) m) ∧
        val (ExecFloat.Binary.add (d64 wOne64) (ExecFloat.Binary.mul t t m) m) =
          1 + val t * val t) := by
  obtain ⟨E, M, j, hM, hj, hMj, j0, j1, E0, E1⟩ := anf_units fqh hq0 hq1 ht ft ht0
  have jj : |j * j| ≤ 2 ^ 53 := by
    rw [abs_of_nonneg (mul_self_nonneg j)]
    exact (mul_le_mul j1 j1 (by omega) (by norm_num)).trans (by norm_num)
  have ev : val t * val t = ((j * j : ℤ) : ℝ) * 2 ^ (2 * E - 2058) := by
    rw [hj, show 2 * E - 2058 = (E - 1029) + (E - 1029) by ring, zpow_add₀ (by norm_num)]
    push_cast; ring
  have tt := mul_intM m ft ft (j * j) (2 * E - 2058) ev jj (by omega) (by omega)
  have nv : val n = ((M - j * 2 ^ 46 : ℤ) : ℝ) * 2 ^ (E - 1075) := by
    rw [vn, hM, hj, show E - 1029 = 46 + (E - 1075) by ring, zpow_add₀ (by norm_num)]
    push_cast; ring
  have nj : |(M - j * 2 ^ 46) * j| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ j by omega)]
    exact (mul_le_mul hMj j1 (by omega) (by norm_num)).trans (by norm_num)
  have nt := mul_intM m fn ft ((M - j * 2 ^ 46) * j) (2 * E - 2104) (by
    rw [nv, hj, show 2 * E - 2104 = (E - 1075) + (E - 1029) by ring, zpow_add₀ (by norm_num)]
    push_cast; ring) nj (by omega) (by omega)
  have ev1 : ((((M - j * 2 ^ 46) * j : ℤ)) : ℝ) * 2 ^ (2 * E - 2104) = val n * val t := by
    rw [nv, hj, show 2 * E - 2104 = (E - 1075) + (E - 1029) by ring, zpow_add₀ (by norm_num)]
    push_cast; ring
  refine ⟨⟨tt.1, tt.2.trans ev.symm⟩, ⟨nt.1, nt.2.trans ev1⟩, ?_⟩
  obtain ⟨f1, v1⟩ := wOne64_spec
  have vtt := tt.2.trans ev.symm
  have jj0 : 0 ≤ j * j := mul_self_nonneg j
  have jj1 : j * j ≤ 2 ^ 14 := (mul_le_mul j1 j1 (by omega) (by norm_num)).trans (by norm_num)
  have goal : ∀ (N k : ℤ), 1 + val t * val t = (N : ℝ) * 2 ^ k → |N| ≤ 2 ^ 53 → -1074 ≤ k →
      k ≤ 970 → Fin64 (ExecFloat.Binary.add (d64 wOne64) (ExecFloat.Binary.mul t t m) m) ∧
        val (ExecFloat.Binary.add (d64 wOne64) (ExecFloat.Binary.mul t t m) m) =
          1 + val t * val t := by
    intro N k h hN k0 k1
    have r := add_intM m f1 tt.1 N k (by rw [v1, vtt]; exact h) hN k0 k1
    exact ⟨r.1, r.2.trans h.symm⟩
  by_cases hE : E ≤ 1029
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = 2058 - 2 * E := ⟨(2058 - 2 * E).toNat, by omega⟩
    have d30 : d ≤ 30 := by omega
    have p30 : (2 : ℤ) ^ d ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) d30
    have p0 : (0 : ℤ) ≤ 2 ^ d := by positivity
    refine goal (2 ^ d + j * j) (2 * E - 2058) ?_ ?_ (by omega) (by omega)
    · rw [ev, show 2 * E - 2058 = -(d : ℤ) by omega, zpow_neg, zpow_natCast]
      push_cast; field_simp
    · rw [abs_of_nonneg (add_nonneg p0 jj0)]; exact (add_le_add p30 jj1).trans (by norm_num)
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = 2 * E - 2058 := ⟨(2 * E - 2058).toNat, by omega⟩
    have d4 : d ≤ 4 := by omega
    have p4 : (2 : ℤ) ^ d ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) d4
    have p0 : (0 : ℤ) ≤ 2 ^ d := by positivity
    refine goal (1 + j * j * 2 ^ d) 0 ?_ ?_ (by omega) (by omega)
    · rw [ev, show 2 * E - 2058 = (d : ℤ) by omega, zpow_natCast, zpow_zero]
      push_cast; ring
    · rw [abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg jj0 p0))]
      have := mul_le_mul jj1 p4 p0 (by norm_num)
      exact (add_le_add le_rfl this).trans (by norm_num)

/-- **The table branch.** -/
private theorem anfKB_spec (m : Mode) {qh ql t th tl : Binary64} (fqh : Fin64 qh) (fql : Fin64 ql)
    (ft : Fin64 t) (fth : Fin64 th) (ftl : Fin64 tl) (hq0 : 129 / 32768 ≤ val qh)
    (hq1 : val qh < 255) (hl : |val ql| ≤ val qh / 2 ^ 48) (hQt : |val qh - val t| ≤ val qh / 2 ^ 7)
    (hg : OnGrid (val qh - val t)) (ht0 : 1 / 256 < val t) (ht1 : val t ≤ 256)
    (htw : t = d64 (a64TW qh).toNat)
    (hTab : |val th + val tl - arctan (val t)| ≤ arctan (val t) / 2 ^ 100)
    (hTl : |val tl| ≤ val th / 2 ^ 52) :
    Fin64 (anfKB m qh ql t th tl).1 ∧ Fin64 (anfKB m qh ql t th tl).2 ∧
      |val (anfKB m qh ql t th tl).1 + val (anfKB m qh ql t th tl).2 - arctan (val qh + val ql)| ≤
        arctan (val qh + val ql) / 2 ^ 63 ∧
      |val (anfKB m qh ql t th tl).2| ≤ arctan (val qh + val ql) / 2 ^ 16 := by
  have hq : 0 < val qh := by linarith only [hq0]
  have htp : 0 < val t := by linarith only [ht0]
  obtain ⟨f1, v1⟩ := wOne64_spec
  have b1 : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  have bq : |val qh| ≤ 255 := by rw [abs_of_pos hq]; exact hq1.le
  have bt : |val t| ≤ 256 := by rw [abs_of_pos htp]; exact ht1
  have bql : |val ql| ≤ 1 := by linarith only [hl, hq1]
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold anfKB
  dsimp only
  -- `n`, exact
  obtain ⟨fn, vn⟩ := subM_exact m fqh ft
    (((abs_sub _ _).trans (add_le_add bq bt)).trans (le_trans (by norm_num) big)) hg
  have bn : |val (ExecFloat.Binary.sub qh t m)| ≤ 2 := by
    rw [vn]; exact hQt.trans (by linarith only [hq1])
  have ngrid := onGrid_val fn
  have nlow : val (ExecFloat.Binary.sub qh t m) = 0 ∨
      1 / 2 ^ 70 ≤ |val (ExecFloat.Binary.sub qh t m)| := by
    obtain ⟨E, M, j, hM, hj, -, -, -, E0, -⟩ := anf_units fqh hq0 hq1 htw ft htp
    have e : val (ExecFloat.Binary.sub qh t m) = ((M - j * 2 ^ 46 : ℤ) : ℝ) * 2 ^ (E - 1075) := by
      rw [vn, hM, hj, show E - 1029 = 46 + (E - 1075) by ring, zpow_add₀ (by norm_num)]
      push_cast; ring
    rcases eq_or_ne (M - j * 2 ^ 46) 0 with h0 | h0
    · left; rw [e, h0, Int.cast_zero, zero_mul]
    · right
      have k : (1 : ℝ) ≤ |((M - j * 2 ^ 46 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      have p : (1 : ℝ) / 2 ^ 70 ≤ 2 ^ (E - 1075) := by
        rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [e, abs_mul, abs_of_pos (two_zpow_pos _)]
      exact p.trans (le_mul_of_one_le_left (two_zpow_pos _).le k)
  obtain ⟨⟨ftt, vtt⟩, ⟨fnt, vnt⟩, ⟨f1t, v1t⟩⟩ :=
    anf_split m fqh ft fn hq0 hq1 htw htp vn
  generalize ExecFloat.Binary.sub qh t m = n at *
  generalize ExecFloat.Binary.mul t t m = tt at *
  generalize ExecFloat.Binary.mul n t m = nt at *
  generalize ExecFloat.Binary.add (d64 wOne64) tt m = t1 at *
  -- `dh`
  have qt0 : 0 ≤ val qh * val t := (mul_pos hq htp).le
  have qt1 : val qh * val t + 1 ≤ 2 ^ 17 := by
    have := mul_le_mul hq1.le ht1 htp.le (by norm_num)
    linarith only [this]
  have qtl : 1 / 2 ^ 16 ≤ val qh * val t := by
    have := mul_le_mul hq0 ht0.le (by norm_num) hq.le
    exact le_trans (by norm_num) this
  have s1 : val t1 + val nt = val qh * val t + 1 := by rw [v1t, vnt, vn]; ring
  obtain ⟨fdh, vdh⟩ := addM_spec m f1t fnt (by
    rw [s1, abs_of_nonneg (by linarith only [qt0])]
    exact qt1.trans (le_trans (by norm_num) big))
  rw [s1] at vdh
  have edh := am_weaken (roundAtM_err m (val qh * val t + 1))
  rw [← vdh] at edh
  have g17 : OnGrid ((2 : ℝ) ^ 17) := by
    simpa using onGrid_of_int 1 17 (by norm_num) (by norm_num)
  have dhB := roundAtM_between m onGrid_one g17 (z := val qh * val t + 1)
    (by linarith only [qt0]) qt1
  rw [← vdh] at dhB
  generalize ExecFloat.Binary.add t1 nt m = dh at *
  have bdh : |val dh| ≤ 2 ^ 17 := by
    rw [abs_of_nonneg (by linarith only [dhB.1])]; exact dhB.2
  -- `dh - 1`, exact
  have gdm : OnGrid (val dh - val (d64 wOne64)) := by
    rw [v1]
    have := onGrid_neg (am_onGrid_one_sub (onGrid_val fdh) dhB.1 dhB.2)
    rwa [neg_sub] at this
  obtain ⟨fdm, vdm⟩ := subM_exact m fdh f1
    (((abs_sub _ _).trans (add_le_add bdh b1)).trans (le_trans (by norm_num) big)) gdm
  rw [v1] at vdm
  generalize ExecFloat.Binary.sub dh (d64 wOne64) m = dhm at *
  -- `tt - dhm`, exact
  have dm : |val dhm - val qh * val t| ≤ val qh * val t / 2 ^ 30 := by
    have e : val dhm - val qh * val t = val dh - (val qh * val t + 1) := by rw [vdm]; ring
    rw [e]
    refine edh.trans ?_
    rw [abs_of_nonneg (by linarith only [qt0])]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 := by norm_num
    linarith only [qtl, this]
  have tq : |val t * val t - val qh * val t| ≤ val qh * val t / 2 ^ 7 := by
    rw [← sub_mul, abs_mul, abs_of_pos htp, abs_sub_comm]
    have := mul_le_mul_of_nonneg_right hQt htp.le
    linarith only [this]
  have dm' := abs_le.1 dm
  have tq' := abs_le.1 tq
  have stb := sterbenz (onGrid_val ftt) (onGrid_val fdm)
    (by rw [vtt]; linarith only [dm'.1, tq'.2, qt0])
    (by rw [vtt]; linarith only [dm'.2, tq'.1, qt0])
  have gs : OnGrid (val tt - val dhm) := by rw [← stb]; exact onGrid_roundAtM .nearest _
  have btt : |val tt| ≤ 2 ^ 17 := by
    rw [vtt, abs_of_nonneg (mul_self_nonneg _)]
    exact (mul_le_mul ht1 ht1 htp.le (by norm_num)).trans (by norm_num)
  have bdm : |val dhm| ≤ 2 ^ 18 := by
    rw [vdm]; exact ((abs_sub _ _).trans (add_le_add bdh (abs_one (α := ℝ)).le)).trans (by norm_num)
  obtain ⟨fsb, vsb⟩ := subM_exact m ftt fdm
    (((abs_sub _ _).trans (add_le_add btt bdm)).trans (le_trans (by norm_num) big)) gs
  generalize ExecFloat.Binary.sub tt dhm m = sb at *
  -- `c`
  have s2 : val sb + val nt = val qh * val t + (1 - val dh) := by
    rw [vsb, vtt, vnt, vn, vdm]; ring
  have s2b : |val qh * val t + (1 - val dh)| ≤ 1 := by
    rw [show val qh * val t + (1 - val dh) = -(val dh - (val qh * val t + 1)) by ring, abs_neg]
    refine edh.trans ?_
    rw [abs_of_nonneg (by linarith only [qt0])]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 := by norm_num
    linarith only [qt1, this]
  obtain ⟨fc, vc⟩ := addM_spec m fsb fnt (by
    rw [s2]; exact s2b.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [s2] at vc
  have ec := am_weaken (roundAtM_err m (val qh * val t + (1 - val dh)))
  rw [← vc] at ec
  have bc : |val (ExecFloat.Binary.add sb nt m)| ≤ 2 := by
    have := am_size ec s2b
    exact this.trans (by norm_num)
  generalize ExecFloat.Binary.add sb nt m = c at *
  obtain ⟨fdl, edl, bdl⟩ := anf_maM m fql ft fc bql bt bc (by norm_num)
  generalize maM m false ql t c = dl at *
  -- `R` and `zh`
  have dh0 : val dh ≠ 0 := by have := dhB.1; positivity
  have b1dh : |val (d64 wOne64) / val dh| ≤ 1 := by
    rw [v1, abs_of_nonneg (by have := dhB.1; positivity), div_le_one (by linarith only [dhB.1])]
    exact dhB.1
  obtain ⟨fR, eR⟩ := divM_err m f1 fdh dh0 (b1dh.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have eR' := am_weaken eR
  have bR : |val (ExecFloat.Binary.div (d64 wOne64) dh m)| ≤ 2 := by
    have := am_size eR' b1dh
    exact this.trans (by norm_num)
  rw [v1] at eR'
  generalize ExecFloat.Binary.div (d64 wOne64) dh m = R at *
  obtain ⟨fz, ez, bz⟩ := am_mulM m fn fR bn bR (by norm_num)
  rw [vn] at ez
  -- `zh·dh` near `n`, and `zh` not tiny
  have zfacts : |val (-ExecFloat.Binary.mul n R m) * val dh + val n| ≤ |val n| / 4 ∧
      (val (-ExecFloat.Binary.mul n R m) = 0 ∨
        (2 : ℝ) ^ (-484 : ℤ) ≤ |val (-ExecFloat.Binary.mul n R m)|) := by
    rw [val_neg fz]
    have vz := (mulM_spec m fn fR ((pm bn bR).trans (le_trans (by norm_num) big))).2
    rcases nlow with n0 | n1
    · rw [vz, n0, zero_mul, roundAtM_of_onGrid m onGrid_zero]
      exact ⟨by simp, .inl neg_zero⟩
    have dhp : 0 < val dh := by linarith only [dhB.1]
    have Rdh : |val R * val dh - 1| ≤ 1 / 2 ^ 30 := by
      have a1 : |1 / val dh| = 1 / val dh := abs_of_pos (by positivity)
      rw [a1] at eR'
      have e : val R * val dh - 1 = (val R - 1 / val dh) * val dh := by field_simp
      rw [e, abs_mul, abs_of_pos dhp]
      refine (mul_le_mul_of_nonneg_right eR' dhp.le).trans ?_
      have e2 : (1 / val dh / 2 ^ 52 + 1 / 2 ^ 1000) * val dh = 1 / 2 ^ 52 + val dh / 2 ^ 1000 := by
        field_simp
      have : val dh / 2 ^ 1000 ≤ 2 ^ 17 / 2 ^ 1000 :=
        div_le_div_of_nonneg_right (le_trans (le_abs_self _) bdh) (by positivity)
      have k : (2 : ℝ) ^ 17 / 2 ^ 1000 ≤ 1 / 2 ^ 40 := by norm_num
      linarith only [e2, this, k]
    generalize val (ExecFloat.Binary.mul n R m) = z at *
    rw [← vn] at ez
    have np : 0 < |val n| := lt_of_lt_of_le (by positivity) n1
    have Rb : |val R| ≤ 2 := bR
    have z1 : |z - val n * val R| ≤ |val n| / 2 ^ 50 := by
      refine ez.trans ?_
      have : |val n * val R| ≤ |val n| * 2 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left Rb (abs_nonneg _)
      have k : (1 : ℝ) / 2 ^ 1000 ≤ |val n| / 2 ^ 60 :=
        le_trans (by norm_num) (div_le_div_of_nonneg_right n1 (by positivity))
      linarith only [this, k, np]
    have zd : |z * val dh - val n| ≤ |val n| / 2 ^ 20 := by
      have e : z * val dh - val n = (z - val n * val R) * val dh + val n * (val R * val dh - 1) := by
        ring
      rw [e]
      have t := abs_add_le ((z - val n * val R) * val dh) (val n * (val R * val dh - 1))
      have t1 := am_mul z1 bdh
      have t2 := am_mul (le_refl |val n|) Rdh
      linarith only [t, t1, t2, np]
    refine ⟨?_, .inr ?_⟩
    · rw [show -z * val dh + val n = -(z * val dh - val n) by ring, abs_neg]
      exact zd.trans (by linarith only [np])
    · have l := abs_sub_abs_le_abs_sub (val n) (z * val dh)
      rw [abs_sub_comm, abs_mul] at l
      have u : |z| * |val dh| ≤ |z| * 2 ^ 17 := mul_le_mul_of_nonneg_left bdh (abs_nonneg _)
      rw [abs_neg]
      refine le_trans (b := 1 / 2 ^ 100) (by norm_num) ?_
      have k : (1 : ℝ) / 2 ^ 100 * 2 ^ 17 ≤ |val n| / 2 :=
        le_trans (by norm_num) (div_le_div_of_nonneg_right n1 (by norm_num))
      linarith only [l, u, zd, k, np]
  have nz := neg_fin fz
  have bnz : |val (-ExecFloat.Binary.mul n R m)| ≤ 2 * (2 * 2) + 1 := by
    rw [val_neg fz, abs_neg]; exact bz
  obtain ⟨fr1, vr1⟩ := anfE_spec m nz fdh fn zfacts.2
    (bnz.trans (by norm_num)) (.inr (le_trans (by norm_num) (dhB.1.trans (le_abs_self _))))
    (bdh.trans (by norm_num)) (by
      rcases nlow with h | h
      · exact .inl h
      · exact .inr (le_trans (by norm_num) h))
    (bn.trans (by norm_num)) zfacts.1
  generalize ExecFloat.Binary.mul n R m = zh at *
  have e1 := am_weaken (roundAtM_err m (val (-zh) * val dh + val n))
  rw [← vr1, val_neg fz, vn] at e1
  have br1 : |val (anfE m (-zh) dh n)| ≤ 10 := by
    have := abs_sub_abs_le_abs_sub (val (anfE m (-zh) dh n)) (val (-zh) * val dh + val n)
    have r := am_weaken (roundAtM_err m (val (-zh) * val dh + val n))
    rw [← vr1] at r
    have h4 : |val (-zh) * val dh + val n| ≤ 1 := zfacts.1.trans (by linarith only [bn])
    have s := am_size r h4
    exact s.trans (by norm_num)
  generalize anfE m (-zh) dh n = r1 at *
  -- the residual
  obtain ⟨fr1', e1', br1'⟩ := am_addM m fr1 fql br1 bql (by norm_num)
  generalize ExecFloat.Binary.add r1 ql m = r1' at *
  obtain ⟨fres, eres, bres⟩ := anf_maM m nz fdl fr1' bnz bdl br1' (by norm_num)
  rw [val_neg fz] at eres
  generalize maM m false (-zh) dl r1' = res at *
  obtain ⟨hz, hHz, hzz⟩ := anfk_red hq0 hq1 hQt ht0 ht1 hl edh ec edl eR' ez e1 e1' eres
  obtain ⟨th0, -, zhth, zh127, -, -⟩ := Mathri.Atan.kx_pre hq0 hQt hTab hTl hz
  have bzh : |val zh| ≤ 1 := zh127.trans (by norm_num)
  have zh250 : |val zh| ≤ 1 / 250 := by
    have h := (Mathri.Atan.kx_Hb (by linarith only [hq0]) hQt).2
    have := abs_sub_abs_le_abs_sub (val zh) ((val qh - val t) / (1 + val qh * val t))
    refine le_trans (b := 51 / 100 / 2 ^ 7 * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200) ?_ (by norm_num)
    linarith only [this, hz, h]
  -- `S`, `T`, `P`
  obtain ⟨fS, eS, bS⟩ := am_mulM m fz fz bzh bzh (by norm_num)
  obtain ⟨fT, eT, bT⟩ := am_mulM m fz fS bzh bS (by norm_num)
  obtain ⟨fP, hP, hPb⟩ := anfP_spec m fS zh250 eS
  -- Fast2Sum
  have tha : |val th| ≤ 2 := by
    have h1 := abs_le.1 hTab
    have h2 := abs_le.1 hTl
    have At : arctan (val t) ≤ 8 / 5 := by
      have := arctan_lt_pi_div_two (val t); linarith only [this, pi_lt_d2]
    have At0 : 0 ≤ arctan (val t) := arctan_nonneg.2 htp.le
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, At, At0]
  have thp : 0 < val th := lt_of_lt_of_le (by positivity) th0
  obtain ⟨fs, es0, bs⟩ := am_addM m fth fz tha bzh (by norm_num)
  have vs := (addM_spec m fth fz (((abs_add_le _ _).trans (add_le_add tha bzh)).trans
    (le_trans (by norm_num) big))).2
  have gts : OnGrid (val th - val (ExecFloat.Binary.add th zh m)) := by
    rw [vs]
    refine f2s_first_onGrid m (onGrid_val fth) (onGrid_val fz) ?_ ?_
    · rw [abs_of_pos thp]; linarith only [zhth, thp]
    · rw [abs_of_pos thp]; exact le_trans (by norm_num) th0
  generalize ExecFloat.Binary.add th zh m = s at *
  obtain ⟨fes, ves⟩ := subM_exact m fth fs
    (((abs_sub _ _).trans (add_le_add tha bs)).trans (le_trans (by norm_num) big)) gts
  have bes : |val (ExecFloat.Binary.sub th s m)| ≤ 10 := by
    rw [ves]; exact ((abs_sub _ _).trans (add_le_add tha bs)).trans (by norm_num)
  generalize ExecFloat.Binary.sub th s m = es at *
  obtain ⟨fe, ee, be⟩ := am_addM m fes fz bes bzh (by norm_num)
  have btl : |val tl| ≤ 1 := by
    have := (abs_le.1 tha).2
    exact hTl.trans (by linarith only [this])
  have bres' : |val res| ≤ 2 ^ 30 := bres.trans (by norm_num)
  obtain ⟨fr, er, br⟩ := anf_maM m fR fres ftl bR bres' btl (by norm_num)
  generalize maM m false R res tl = r at *
  have bP : |val (anfP m (ExecFloat.Binary.mul zh zh m))| ≤ 1 := hPb.trans (by norm_num)
  obtain ⟨fr2, er2, br2⟩ := anf_maM m fT fP fr bT bP br (by norm_num)
  obtain ⟨fL, eL, -⟩ := am_addM m fr2 fe br2 be (by norm_num)
  have h := anfk_tail hq0 hQt ht0 hl hTab hTl hz hHz hzz eS eT hP hPb er er2 es0 ves ee eL
  exact ⟨fs, fL, h.1, h.2⟩

/-- **The kernel** `anfK`: `h + l` within `2^-63` of `arctan (qh + ql)`, in every rounding mode. -/
theorem anfK_spec (m : Mode) {qh ql : Binary64} (fqh : Fin64 qh) (fql : Fin64 ql)
    (h0 : 1 / 2 ^ 500 ≤ val qh) (h1 : val qh < 255) (hl : |val ql| ≤ val qh / 2 ^ 48) :
    Fin64 (anfK m qh ql).1 ∧ Fin64 (anfK m qh ql).2 ∧
      |val (anfK m qh ql).1 + val (anfK m qh ql).2 - arctan (val qh + val ql)| ≤
        arctan (val qh + val ql) / 2 ^ 63 ∧
      |val (anfK m qh ql).2| ≤ arctan (val qh + val ql) / 2 ^ 16 := by
  obtain ⟨hn, hv⟩ := am_word fqh h0
  have wTay : wordAbs wTay2 = 129 / 32768 := by unfold wordAbs wTay2; norm_num
  unfold anfK
  by_cases hb : (bits64 qh).toNat < wTay2
  · rw [ite_eq_left hb]
    refine anfKT_spec m fqh fql h0 ?_ hl
    rw [hv, ← wTay]; exact (wordAbs_lt hn hb).le
  · rw [ite_eq_right hb]
    have hq0 : 129 / 32768 ≤ val qh := by
      rw [hv, ← wTay]; exact sp64_le (by unfold wTay2; norm_num) (not_lt.1 hb)
    have hb1 : (bits64 qh).toNat < wX255 := by
      by_contra hc
      have := sp64_le (a := wX255) (by unfold wX255; norm_num) (not_lt.1 hc)
      rw [wordAbs_wX255, ← hv] at this
      linarith only [this, h1]
    obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, -, -⟩ :=
      a64TWX_spec fqh (le_trans (by norm_num) hq0) hb hb1
    obtain ⟨fTh, fTl, -, hTl, hTab⟩ := a64X_tab hk
    have eH : a64Tab F64.XData.Th ((a64TW qh - BitVec.ofNat 64 wT02) >>> 46) =
        d64 (F64.XData.Th.getD k 0).toNat := hidx _ a64X_lenH
    have eL : a64Tab F64.XData.Tl ((a64TW qh - BitVec.ofNat 64 wT02) >>> 46) =
        d64 (F64.XData.Tl.getD k 0).toNat := hidx _ a64X_lenL
    dsimp only
    rw [eH, eL]
    rw [← htv] at hQt hg ht0 ht1 hTab
    exact anfKB_spec m fqh fql ft fTh fTl hq0 h1 hl hQt hg ht0 ht1 rfl hTab hTl

end Mathri.Atan
