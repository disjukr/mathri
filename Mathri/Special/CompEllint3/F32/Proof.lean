/-
`comp_ellint_3f` is within one ulp (`pi3F_spec`): the kernel of `Mathri.Special.CompEllint3.F32.Cel` at the arguments that
`Mathri.Special.CompEllint3.F32.Fn` gives it (`args`), as the integral of `Mathri.Special.Real.CelPi`.
-/
module

public import Mathri.Special.CompEllint3.F32.Fn
public import Mathri.Special.CompEllint3.Spec
public import Mathri.Special.CompEllint3.F32.Cel
import Mathri.Special.Real.CelPi
import Mathri.Real.PiBounds
import Mathri.Special.F32.RndClose26
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F32.Dual
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.CompEllint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

abbrev one : Binary64 := d64 0x3ff0000000000000

private theorem one_v : Fin64 one ∧ val one = 1 := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by exact_mod_cast e⟩

private theorem one0 : Ap 0 0 one 1 := Ap.exact one_v.1 one_v.2 zero_le_one (.inr (by norm_num)) (by norm_num)

private theorem zero0 : Ap 0 0 (d64 0) 0 := by
  obtain ⟨f, e⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact Ap.exact f (by exact_mod_cast e) le_rfl (.inl rfl) (by norm_num)

private theorem pi_ap : Ap 1 1 (d64 0x3ff921fb54442d18) (Real.pi / 2) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312) (by decide +kernel)
  have a := piLo_lt
  have b := lt_piHi
  have a3 := Real.pi_gt_three
  unfold piLo at a
  unfold piHi at b
  refine ⟨f, by positivity, .inr (by norm_num; linarith only [a3]), by norm_num at b ⊢; linarith only [b], ?_⟩
  rw [e, abs_le]
  norm_num at a b ⊢
  constructor <;> linarith only [a, b]

private theorem join {w T V : ℝ} (t1 : T ≤ V) (t2 : V ≤ (1 + 1 / 2 ^ 43) * T) (h : |w - T| ≤ 98318 / 2 ^ 52 * T) :
    |w - V| ≤ 3 / 10 ^ 11 * V := by
  have ce := abs_le.1 h
  rw [abs_le]
  norm_num at ce t2 ⊢
  constructor <;> linarith only [ce.1, ce.2, t1, t2]

/-- **The value of the kernel** at `P² = U/D`, `b² = 1 - m`, times `F`. -/
theorem kern {q Q M : ℕ} {u d e m1 α : Binary64} {U D E m Al : ℝ} (hu : Ap 1 129 u U) (hd : Ap 0 128 d D) (he : Ap 0 M e E) (hm : Ap 1 24 m1 (1 - m))
    (mlo : 1 / 2 ^ 24 ≤ 1 - m) (hα : Ap 0 0 α Al) (m0 : 0 ≤ m) (U0 : 0 < U) (D0 : 0 < D) (l : 1 / 2 ^ 26 ≤ U / D) (h : U / D ≤ (2 ^ q) ^ 2) (hq : 13 ≤ q) (hQ : q + 6 ≤ Q) (hQ' : Q ≤ 80)
    (hM : M + 128 + 8 * Q + 264 ≤ 1000) :
    let V := E / D * cJ 1 (√(1 - m)) (√(U / D)) Al (√(U / D))⁻¹
    let y := cel (e * (one / d)) (ExecFloat.Binary.sqrt m1) (ExecFloat.Binary.sqrt (u * d) * (one / d)) (ExecFloat.Binary.sqrt (u * d) / u) α
    0 ≤ V ∧ Fin64 y ∧ |val y - V| ≤ 3 / 10 ^ 11 * V ∧ ∀ x, Opp x e → Opp (cel (x * (one / d)) (ExecFloat.Binary.sqrt m1)
      (ExecFloat.Binary.sqrt (u * d) * (one / d)) (ExecFloat.Binary.sqrt (u * d) / u) α) y := by
  intro V y
  have k0 : (0 : ℝ) ≤ 2 ^ 20 := by norm_num
  have q1 := one0.div hd D0 le_rfl le_rfl k0 k0 (by norm_num)
  have ud := (hu.mul hd (by norm_num) le_rfl (by norm_num) k0 (by norm_num)).mono (n' := 2 * 129) (k' := 3) (by norm_num) (by norm_num)
  have s := ud.sqrt (by norm_num) (by norm_num)
  have P := s.mul q1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r := s.div hu U0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : √(U * D) * (1 / D) = √(U / D) := by
    rw [show U / D = U * D * (1 / D) ^ 2 by field_simp, Real.sqrt_mul (show 0 ≤ U * D by positivity), Real.sqrt_sq (by positivity)]
  have e2 : √(U * D) / U = (√(U / D))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div, show D / U = U * D * (1 / U) ^ 2 by field_simp, Real.sqrt_mul (show 0 ≤ U * D by positivity), Real.sqrt_sq (by positivity), mul_one_div]
  rw [e1] at P; rw [e2] at r
  have l1 : 1 / 2 ^ 13 ≤ √(U / D) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) l)
  have l2 : √(U / D) ≤ 2 ^ q := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  have R0 : 0 < √(U / D) := lt_of_lt_of_le (by positivity) l1
  have w1 : (2 : ℝ) ^ 13 ≤ 2 ^ Q := pow_le_pow_right₀ (by norm_num) (by omega)
  have w2 : (2 : ℝ) ^ q ≤ 2 ^ Q := pow_le_pow_right₀ (by norm_num) (by omega)
  have P' := (P.range (l := Q) ((one_div_le_one_div_of_le (by positivity) w1).trans l1) (l2.trans w2)).mono (show _ ≤ (8 : ℝ) by norm_num) le_rfl
  have r' := (r.range (l := Q) (by rw [← one_div]; exact one_div_le_one_div_of_le R0 (l2.trans w2))
    (by rw [← one_div]; refine (one_div_le_one_div_of_le (by positivity) l1).trans ?_; rwa [one_div_one_div])).mono (show _ ≤ (8 : ℝ) by norm_num) le_rfl
  have b := (hm.mono (n' := 2 * 12) le_rfl (by norm_num)).sqrt (by norm_num) (by norm_num)
  have B0 : 1 / 2 ^ 12 ≤ √(1 - m) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) mlo)
  have B1 : √(1 - m) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [m0])
  have f := he.mul q1 le_rfl (by norm_num) k0 (by norm_num) (by omega)
  rw [mul_one_div] at f
  have c := cel_spec (f.mono (show _ ≤ (4 : ℝ) by norm_num) (show _ ≤ M + 128 by omega)) (b.mono (show _ ≤ (5 : ℝ) by norm_num) le_rfl) P' r' hα pi_ap B0 B1 l1 l2 hq hQ hM hQ'
  have ok : (s0 (√(1 - m)) (√(U / D)) Al).Ok (2 ^ 12) :=
    ⟨lt_of_lt_of_le (by positivity) B0, B1, by
      show (1 : ℝ) ≤ 2 ^ 12 * √(1 - m)
      have := mul_le_mul_of_nonneg_left B0 (by positivity : (0 : ℝ) ≤ 2 ^ 12)
      norm_num at this ⊢; linarith only [this], R0, hα.nn, (inv_pos.2 R0).le⟩
  obtain ⟨g, j⟩ := cs_gap ok
  obtain ⟨z0, z1, z2⟩ := CS.Z_near g
  rw [j] at z1 z2
  have F0 : 0 ≤ E / D := div_nonneg he.nn D0.le
  have hV : V = E / D * (s0 (√(1 - m)) (√(U / D)) Al).J := rfl
  generalize (s0 (√(1 - m)) (√(U / D)) Al).J = J at z1 z2 hV
  generalize (CS.next^[6] (s0 (√(1 - m)) (√(U / D)) Al)).Z = Z at z0 z1 z2 c
  have t1 := mul_le_mul_of_nonneg_left z1 F0
  have t2 := mul_le_mul_of_nonneg_left z2 F0
  have t0 := mul_nonneg F0 z0
  rw [← hV] at t1 t2
  rw [mul_left_comm] at t2
  exact ⟨t0.trans t1, c.1.fin, join t1 t2 c.1.err, fun x hx => c.2 _ (hx.mul he q1 k0 (by norm_num) (by omega))⟩

/-! ## The words of `n` -/

/-- `n = 1`. -/
theorem word_one {n : Binary32} (hn : F32.Fin32 n) : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits n) = 0x3f800000#32 ↔ F32.val n = 1 := by
  have l := F32.bits32_lt n
  have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits n) = 0x3f800000#32 ↔ ExecFloat.Binary.toNatBits n = 0x3f800000 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l]; rfl
  rw [e]
  constructor
  · intro h
    have := (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
    rw [← h, ExecFloat.Binary.ofNatBits_toNatBits] at this
    exact_mod_cast this
  · intro h
    have a := (ax_one hn).2.1 (by rw [h, abs_one])
    have b := (F32.val_word_sign n hn).2.1
    by_contra c
    have := b (by omega)
    rw [h] at this; norm_num at this

/-- Above and below 1. -/
theorem near_one {n : Binary32} (hn : F32.Fin32 n) : (F32.val n < 1 → 1 / 2 ^ 25 ≤ 1 - F32.val n) ∧ (1 < F32.val n → 1 + 1 / 2 ^ 23 ≤ F32.val n) := by
  constructor <;> intro h
  · rcases le_total (F32.val n) 0 with h0 | h0
    · refine le_trans (by norm_num) (show (1 : ℝ) ≤ _ by linarith only [h0])
    · have a : |F32.val n| < 1 := by rwa [abs_of_nonneg h0]
      have := (mm_of hn a.le).2 a
      have k := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 h.le)
      norm_num at this ⊢
      linarith only [this, k]
  · have a := lt_ax.1 ((ax_one hn).2.2 (h.trans_le (le_abs_self _)))
    rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at a
    obtain ⟨-, b, c⟩ := F32.word_cmp32 hn (c := 0x3f800001) (by norm_num)
    have e : F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by norm_num [F32.wordAbs32]
    rw [e, abs_of_pos (by linarith only [h])] at b c
    rcases (show 0x3f800001 ≤ _ from a).lt_or_eq with t | t
    · exact (c t).le
    · exact (b t.symm).ge

theorem ext_lt {n : Binary32} (hn : F32.Fin32 n) : extF n < one ↔ F32.val n < 1 := by
  rw [lt_iff (ext_spec hn).1 one_v.1, one_v.2, (ext_spec hn).2]

private theorem sq_lo {k : Binary32} (hk : F32.Fin32 k) : F32.val k ^ 2 = 0 ∨ 1 / 2 ^ 298 ≤ F32.val k ^ 2 := by
  by_cases h : F32.val k = 0
  · left; rw [h]; norm_num
  · right
    have := F32.min_le_abs_val hk h
    rw [← sq_abs]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) this 2)
    norm_num

private theorem sub_ok {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {V : ℝ} {n : ℕ} (e : val a - val b = V) (l : 1 / 2 ^ n ≤ V) (h : V ≤ 2 ^ n) (hn : n ≤ 1000) :
    Ap 1 n (a - b) V := by
  have V0 : 0 ≤ V := le_trans (by positivity) l
  have f := sub_fin fa fb (by
    rw [e, abs_of_nonneg V0]
    refine h.trans ((pow_le_pow_right₀ (by norm_num) hn).trans ?_)
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact Ap.rn f (by rw [sub_val f, e]) V0 (.inr l) h hn

/-- **Before the rounding.** -/
theorem mainD_spec {k n : Binary32} (hk : F32.Fin32 k) (hn : F32.Fin32 n) (h1 : |F32.val k| < 1) (hd : F32.val n ≠ 1) :
    Fin64 (mainD (extF k * extF k) (extF n)) ∧ |val (mainD (extF k * extF k) (extF n)) - incP (F32.val n) (F32.val k ^ 2) (Real.pi / 2)| ≤
      3 / 10 ^ 11 * |incP (F32.val n) (F32.val k ^ 2) (Real.pi / 2)| := by
  obtain ⟨hm, low⟩ := mm_of hk h1.le
  have low := low h1
  obtain ⟨fv, ev⟩ := ext_spec hn
  have m0 := sq_nonneg (F32.val k)
  have ml := sq_lo hk
  have bn : |F32.val n| ≤ 2 ^ 128 := by
    have := (F32.abs_val_lt n hn).le; rwa [show (128 : ℤ) = ((128 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
  have bn' := abs_le.1 bn
  have hm1 : Ap 1 24 (one - extF k * extF k) (1 - F32.val k ^ 2) := hm.hm.range low (by norm_num; linarith only [m0])
  have em := hm.em
  have fm := hm.fm
  have lt := ext_lt hn
  unfold mainD
  simp only [lt]
  generalize F32.val k ^ 2 = m at *
  generalize extF k * extF k = mf at *
  rcases lt_or_gt_of_ne hd with c | c
  · have lo := (near_one hn).1 c
    simp only [c, ite_true]
    have hu : Ap 1 129 (one - extF n) (1 - F32.val n) := sub_ok one_v.1 fv (by rw [ev, one_v.2]) (le_trans (by norm_num) lo)
      (by norm_num at bn' ⊢; linarith only [bn'.1]) (by norm_num)
    obtain ⟨V0, f, e, -⟩ := kern (q := 65) (Q := 71) hu (one0.mono le_rfl (by norm_num)) one0 hm1 low one0 m0 (lt_of_lt_of_le (by positivity) lo) one_pos
      (by rw [div_one]; exact le_trans (by norm_num) lo) (by rw [div_one]; norm_num at bn' ⊢; linarith only [bn'.1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [compPi_lt (by linarith only [low, show (0 : ℝ) < 1 / 2 ^ 24 by positivity]) c]
    simp only [div_one, one_mul] at V0 e
    exact ⟨f, by rw [abs_of_nonneg V0]; exact e⟩
  · have lo := (near_one hn).2 c
    have n0 : 0 < F32.val n := by linarith only [c]
    simp only [c.not_gt, ite_false]
    have m1 : m ≤ 1 := by linarith only [low, show (0 : ℝ) < 1 / 2 ^ 24 by positivity]
    have hu : Ap 1 129 (extF n - mf) (F32.val n - m) := sub_ok fv fm (by rw [ev, em])
      (le_trans (by norm_num) (show 1 / 2 ^ 23 ≤ _ by linarith only [lo, m1])) (by norm_num at bn' ⊢; linarith only [bn'.2, m0]) (by norm_num)
    have hv : Ap 0 128 (extF n) (F32.val n) := Ap.exact fv ev n0.le (.inr (le_trans (by norm_num) c.le)) bn'.2
    have hm0 : Ap 0 298 mf m := Ap.exact fm em m0 ml (m1.trans (one_le_pow₀ (by norm_num)))
    obtain ⟨V0, f, e, o⟩ := kern (q := 13) (Q := 19) hu hv hm0 hm1 low zero0 m0 (by linarith only [lo, m1, show (0 : ℝ) < 1 / 2 ^ 23 by positivity]) n0
      (by rw [le_div_iff₀ n0]; norm_num at lo ⊢; linarith only [lo, m1]) (by rw [div_le_iff₀ n0]; norm_num; linarith only [m0, n0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨f', e'⟩ := o (-mf) ⟨neg_fin fm, val_neg fm⟩
    rw [compPi_gt m0 (by linarith only [low, show (0 : ℝ) < 1 / 2 ^ 24 by positivity]) c, show 1 - m / F32.val n = (F32.val n - m) / F32.val n by field_simp]
    refine ⟨f', ?_⟩
    rw [e', abs_neg, abs_of_nonneg V0, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
    exact e

/-- **`|k| < 1`, finite `n ≠ 1`.** -/
theorem mainF_spec {k n : Binary32} (hk : F32.Fin32 k) (hn : F32.Fin32 n) (h1 : |F32.val k| < 1) (hd : F32.val n ≠ 1) :
    Pow.Close32 (mainF k n) (incP (F32.val n) (F32.val k ^ 2) (Real.pi / 2)) 0 := by
  obtain ⟨f, e⟩ := mainD_spec hk hn h1 hd
  refine rnd_close26 f (e.trans ((mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))))

end Mathri.Special.CompEllint3.F32
