/-
The words of the FMA-free `atan2` of every rounding mode (`Mathri.Atan2.F64.AnyMode.NoFma.Fn`) and its
quotient: `q + ql` is `n/d` within `2^-71` (`nf_quot`).
-/
module

public import Mathri.Atan2.F64.AnyMode.NoFma.Fn
import all Mathri.Atan2.F64.AnyMode.Spec
import Mathri.F64.ModeDiv
import Mathri.F64.Hi26
import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section
namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (atan2R)
open _root_.Real

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Words -/

theorem nf_expm (w : BitVec 64) (h : w.toNat < 2 ^ 63) :
    (nfExp w).toNat = w.toNat / 2 ^ 52 * 2 ^ 52 := by
  have key : ∀ a : ℕ, a < 2 ^ 63 → a &&& (2047 * 2 ^ 52) = a / 2 ^ 52 * 2 ^ 52 := by
    intro a ha
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
      Nat.testBit_div_two_pow, show (2047 : ℕ) = 2 ^ 11 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    by_cases h52 : 52 ≤ i
    · simp only [h52, decide_true, Bool.true_and]
      rw [show i - 52 + 52 = i by omega]
      by_cases h63 : i - 52 < 11
      · simp [h63]
      · have : a.testBit i = false :=
          Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [this]
    · simp [h52]
  unfold nfExp
  rw [BitVec.toNat_and,
    show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 by decide]
  exact key _ h

theorem nf_sigw (w : BitVec 64) :
    (nfSigW w).toNat = 1023 * 2 ^ 52 + w.toNat % 2 ^ 52 := by
  unfold nfSigW
  rw [BitVec.toNat_or, BitVec.toNat_and,
    show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 by decide,
    show (0x3ff0000000000000#64).toNat = 2 ^ 52 * 1023 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity)), Nat.mul_comm]

/-- The value of a normal word with exponent `k`. -/
theorem nf_normal {n k f : ℕ} (hn : n = k * 2 ^ 52 + f) (hf : f < 2 ^ 52) (k0 : 1 ≤ k)
    (k1 : k ≤ 2046) :
    Fin64 (d64 n) ∧ val (d64 n) = (2 ^ 52 + (f : ℝ)) * 2 ^ ((k : ℤ) - 1075) := by
  have h1 : n < 0x7ff0000000000000 := by omega
  obtain ⟨fn, vn⟩ := ao_word h1
  refine ⟨fn, ?_⟩
  have e1 : n / 2 ^ 52 = k := by omega
  have e2 : n % 2 ^ 52 = f := by omega
  rw [vn]
  unfold wordVal wordAbs
  rw [ite_eq_right (by omega), e1, e2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]

/-- A normal word is its significand times a power of two. -/
theorem nf_split {a : ℕ} (h0 : 2 ^ 52 ≤ a) :
    wordVal a = (2 ^ 52 + ((a % 2 ^ 52 : ℕ) : ℝ)) * 2 ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  unfold wordVal wordAbs
  rw [ite_eq_right (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]

/-- The significand of a normal word, over `2^k`. -/
theorem nf_sig {w : BitVec 64} (h0 : 2 ^ 52 ≤ w.toNat) {k : ℕ} (hk : k ≤ 1022)
    {s : BitVec 64} (hs : s.toNat = k * 2 ^ 52) :
    Fin64 (d64 (nfSigW w - s).toNat) ∧
      val (d64 (nfSigW w - s).toNat) =
        wordVal w.toNat * 2 ^ ((1023 : ℤ) - (w.toNat / 2 ^ 52 : ℕ) - k) ∧
      1 ≤ val (d64 (nfSigW w - s).toNat) * 2 ^ k ∧
      val (d64 (nfSigW w - s).toNat) * 2 ^ k < 2 := by
  have hf : w.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  have e : (nfSigW w - s).toNat = (1023 - k) * 2 ^ 52 + w.toNat % 2 ^ 52 := by
    have a := nf_sigw w
    rw [BitVec.toNat_sub, hs, a]
    omega
  obtain ⟨f, v⟩ := nf_normal e hf (by omega) (by omega)
  have v' : val (d64 (nfSigW w - s).toNat) =
      wordVal w.toNat * 2 ^ ((1023 : ℤ) - (w.toNat / 2 ^ 52 : ℕ) - k) := by
    rw [v, nf_split h0, mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 2
    push_cast [show k ≤ 1023 by omega]
    ring
  have m : val (d64 (nfSigW w - s).toNat) * 2 ^ k =
      (2 ^ 52 + ((w.toNat % 2 ^ 52 : ℕ) : ℝ)) / 2 ^ 52 := by
    rw [v, mul_assoc, ← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num),
      show ((1023 - k : ℕ) : ℤ) - 1075 + k = -((52 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      div_eq_mul_inv]
  have lt : ((w.toNat % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by exact_mod_cast hf
  have nn : (0 : ℝ) ≤ ((w.toNat % 2 ^ 52 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨f, v', ?_, ?_⟩
  · rw [m, le_div_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_right nn
  · rw [m, div_lt_iff₀ (by positivity)]
    linarith only [lt]

/-! ## The quotient -/

/-- The product of two high halves is a binary64. -/
private theorem nf_hh {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (a0 : 1 / 2 ^ 400 ≤ val a) (a1 : val a ≤ 4) (b0 : 1 / 2 ^ 400 ≤ val b) (b1 : val b ≤ 4) :
    OnGrid (val (hi26 a) * val (hi26 b)) := by
  have low : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 400 := by norm_num
  have key : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 400 ≤ val x → val x ≤ 4 →
      ∃ (K : ℕ) (E : ℤ), val (hi26 x) = (K : ℝ) * 2 ^ E ∧ K < 2 ^ 26 ∧ -500 ≤ E ∧ E ≤ 10 := by
    intro x fx x0 x1
    obtain ⟨M, E, v, m0, m1, -, -, -, vh⟩ := hi26_spec fx (low.trans x0)
    have E0 : -500 ≤ E + 27 := by
      by_contra c
      have h1 : (2 : ℝ) ^ E ≤ 2 ^ (-528 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (M : ℝ) ≤ 2 ^ 53 := by exact_mod_cast m1.le
      have h3 := mul_le_mul h2 h1 (two_zpow_pos E).le (by positivity)
      rw [← v] at h3
      have h4 : (2 : ℝ) ^ 53 * 2 ^ (-528 : ℤ) < 1 / 2 ^ 400 := by norm_num
      exact absurd (x0.trans h3) (not_le.2 h4)
    have E1 : E + 27 ≤ 10 := by
      by_contra c
      have h1 : (2 : ℝ) ^ (-16 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast m0
      have h3 := mul_le_mul h2 h1 (two_zpow_pos _).le (Nat.cast_nonneg M)
      rw [← v] at h3
      have h4 : (4 : ℝ) < 2 ^ 52 * 2 ^ (-16 : ℤ) := by norm_num
      exact absurd (h3.trans x1) (not_le.2 h4)
    exact ⟨M / 2 ^ 27, E + 27, vh, by omega, E0, E1⟩
  obtain ⟨K, E, v, k, e0, -⟩ := key fa a0 a1
  obtain ⟨L, F, w, l, f0, -⟩ := key fb b0 b1
  have hKL : K * L < 2 ^ 53 :=
    lt_of_lt_of_le (Nat.mul_lt_mul'' k l) (by norm_num)
  have := onGrid_of_int ((K * L : ℕ) : ℤ) (E + F)
    (by rw [Nat.abs_cast]; exact_mod_cast hKL) (by omega)
  rw [v, w]
  rw [Int.cast_natCast, Nat.cast_mul, zpow_add₀ (by norm_num)] at this
  rwa [mul_mul_mul_comm]

theorem nf_one : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem nf_bigz : (2 : ℝ) ^ 600 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **The quotient without FMA**: `q + ql` is `n/d` within `2^-71`, relatively. -/
theorem nf_quot (m : Mode) {n d : Binary64} (fn : Fin64 n) (fd : Fin64 d)
    (n0 : 1 / 2 ^ 300 ≤ val n) (n1 : val n ≤ 2) (d0 : 1 ≤ val d) (d1 : val d ≤ 2) :
    Fin64 (nfQ m n d).1 ∧ Fin64 (nfQ m n d).2 ∧
      |val (nfQ m n d).1 + val (nfQ m n d).2 - val n / val d| ≤ val n / val d / 2 ^ 71 ∧
      |val (nfQ m n d).2| ≤ val n / val d / 2 ^ 49 ∧
      |val (nfQ m n d).1 - val n / val d| ≤ val n / val d / 2 ^ 50 := by
  have np : 0 < val n := lt_of_lt_of_le (by positivity) n0
  have dp : 0 < val d := lt_of_lt_of_le one_pos d0
  have big := nf_bigz
  have big1 : (1000 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) big
  have u53 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have eta : 2 * η ≤ 1 / 2 ^ 1073 := by unfold η; norm_num
  obtain ⟨f1, v1⟩ := nf_one
  have hinv : |1 / val d| ≤ 1 := by
    rw [abs_of_pos (one_div_pos.2 dp), div_le_one₀ dp]; exact d0
  have hinv0 : 1 / 2 ≤ 1 / val d := one_div_le_one_div_of_le dp d1
  have invp : 0 < 1 / val d := one_div_pos.2 dp
  obtain ⟨fri, eri⟩ := divM_relErr m f1 fd dp.ne' (by
    rw [v1, abs_of_pos invp]; refine le_trans ?_ hinv0
    rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num]; norm_num)
    (by rw [v1]; exact hinv.trans (le_trans (by norm_num) big1))
  rw [v1, u53, abs_of_pos invp] at eri
  unfold nfQ
  dsimp only
  generalize ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) d m = ri
    at fri eri ⊢
  generalize hQ : val n / val d = Q
  have Qp : 0 < Q := by rw [← hQ]; exact div_pos np dp
  have nQ : val n = Q * val d := by rw [← hQ]; exact (div_mul_cancel₀ _ dp.ne').symm
  have Qlo : 1 / 2 ^ 301 ≤ Q := by
    have h1 := mul_le_mul_of_nonneg_left d1 Qp.le
    have h2 : (1 : ℝ) / 2 ^ 301 = 1 / 2 ^ 300 / 2 := by norm_num
    linarith only [h1, h2, nQ, n0]
  have Q2 : Q ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left d0 Qp.le
    linarith only [h1, nQ, n1]
  have eri' : |val ri * val d - 1| ≤ 1 / 2 ^ 52 := by
    have h := mul_le_mul_of_nonneg_right eri dp.le
    have e1 : |val ri - 1 / val d| * val d = |val ri * val d - 1| := by
      rw [← abs_of_pos dp, ← abs_mul, abs_of_pos dp, sub_mul, div_mul_cancel₀ _ dp.ne']
    have e2 : 1 / 2 ^ 52 * (1 / val d) * val d = 1 / 2 ^ 52 := by
      rw [mul_assoc, div_mul_cancel₀ _ dp.ne', mul_one]
    rwa [e1, e2] at h
  have bri : |val ri| ≤ 2 := by
    have h := abs_sub_abs_le_abs_sub (val ri) (1 / val d)
    have h2 : 1 / 2 ^ 52 * (1 / val d) ≤ 1 / val d :=
      mul_le_of_le_one_left invp.le (by norm_num)
    rw [abs_of_pos invp] at h hinv
    linarith only [h, h2, eri, hinv]
  have bN : |val n| ≤ 2 := by rw [abs_of_pos np]; exact n1
  have bnri : |val n * val ri| ≤ 4 := by
    rw [abs_mul]; exact (mul_le_mul bN bri (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fq, vq⟩ := mulM_spec m fn fri (bnri.trans (le_trans (by norm_num) big1))
  have eq0 : |val (ExecFloat.Binary.mul n ri m) - val n * val ri| ≤
      1 / 2 ^ 52 * |val n * val ri| + 1 / 2 ^ 1073 := by
    have := roundAtM_err m (val n * val ri)
    rw [← vq, u53] at this
    linarith only [this, eta]
  generalize ExecFloat.Binary.mul n ri m = q at fq eq0 ⊢
  have nri : |val n * val ri - Q| ≤ Q / 2 ^ 52 := by
    have e : val n * val ri - Q = Q * (val ri * val d - 1) := by rw [nQ]; ring
    rw [e, abs_mul, abs_of_pos Qp]
    exact (mul_le_mul_of_nonneg_left eri' Qp.le).trans (le_of_eq (by ring))
  have tiny : (1 : ℝ) / 2 ^ 1073 ≤ Q / 2 ^ 150 := by
    have : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 301 / 2 ^ 150 := by norm_num
    exact this.trans (by gcongr)
  have eqQ : |val q - Q| ≤ Q / 2 ^ 50 := by
    have h1 := abs_sub_le (val q) (val n * val ri) Q
    have h2 : |val n * val ri| ≤ 2 * Q := by
      have := abs_sub_abs_le_abs_sub (val n * val ri) Q
      rw [abs_of_pos Qp] at this
      linarith only [this, nri, Qp]
    linarith only [h1, h2, eq0, nri, tiny, Qp]
  have q0 : Q / 2 ≤ val q := by
    have := (abs_le.1 eqQ).1; linarith only [this, Qp]
  have qa : val q ≤ 3 := by
    have := (abs_le.1 eqQ).2; linarith only [this, Qp, Q2]
  have q400 : 1 / 2 ^ 400 ≤ val q := by
    have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 301 / 2 := by norm_num
    linarith only [this, q0, Qlo]
  have d400 : 1 / 2 ^ 400 ≤ val d := le_trans (by norm_num) d0
  have eqh : ∀ x : Binary64, nfHi x = hi26 x := fun _ => rfl
  simp only [eqh]
  have low : ∀ {x : Binary64}, 1 / 2 ^ 400 ≤ val x → (2 : ℝ) ^ (-460 : ℤ) ≤ val x := fun h =>
    le_trans (by norm_num) h
  have top : (4 : ℝ) ≤ 2 ^ (510 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fqh, qh0, qh1, qlo, qg, -⟩ := hi26_split fq (low q400) (qa.trans (le_trans (by norm_num) top))
  obtain ⟨fdh, dh0, dh1, dlo, dg, -⟩ := hi26_split fd (low d400) (d1.trans (le_trans (by norm_num) top))
  have hhg := nf_hh fq fd q400 (qa.trans (by norm_num)) d400 (d1.trans (by norm_num))
  generalize hi26 q = qh at fqh qh0 qh1 qlo qg hhg ⊢
  generalize hi26 d = dh at fdh dh0 dh1 dlo dg hhg ⊢
  have bqh : |val qh| ≤ 3 := by rw [abs_of_nonneg qh0]; exact qh1.trans qa
  have bdh : |val dh| ≤ 2 := by rw [abs_of_nonneg dh0]; exact dh1.trans d1
  have bqd : |val qh * val dh| ≤ 6 := by
    rw [abs_mul]; exact (mul_le_mul bqh bdh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fa, va⟩ := mulM_exact m fqh fdh (bqd.trans (le_trans (by norm_num) big1)) hhg
  obtain ⟨fe, ve⟩ := subM_exact m fd fdh (by
    rw [abs_of_nonneg (by linarith only [dh1])]; exact le_trans (by linarith only [dh0, d1]) big1) dg
  obtain ⟨fg, vg⟩ := subM_exact m fq fqh (by
    rw [abs_of_nonneg (by linarith only [qh1])]; exact le_trans (by linarith only [qh0, qa]) big1) qg
  generalize ExecFloat.Binary.mul qh dh m = a at fa va ⊢
  generalize ExecFloat.Binary.sub d dh m = e at fe ve ⊢
  generalize ExecFloat.Binary.sub q qh m = g at fg vg ⊢
  have nQ2 : Q * val d ≤ 4 := (mul_le_mul Q2 d1 dp.le (by norm_num)).trans (by norm_num)
  have P0 : 0 < Q * val d := mul_pos Qp dp
  have be : |val e| ≤ val d / 2 ^ 25 := by
    rw [ve, abs_of_nonneg (by linarith only [dh1])]; exact dlo
  have bg : |val g| ≤ val q / 2 ^ 25 := by
    rw [vg, abs_of_nonneg (by linarith only [qh1])]; exact qlo
  have qQ : val q ≤ 2 * Q := by
    have := (abs_le.1 eqQ).2; linarith only [this, Qp]
  have bqe : |val qh * val e| ≤ Q * val d / 2 ^ 23 := by
    rw [abs_mul, abs_of_nonneg qh0]
    refine (mul_le_mul (qh1.trans qQ) be (abs_nonneg _) (by linarith only [Qp])).trans ?_
    have : 2 * Q * (val d / 2 ^ 25) = Q * val d / 2 ^ 24 := by ring
    linarith only [this, P0]
  have bgd : |val g * val d| ≤ Q * val d / 2 ^ 23 := by
    rw [abs_mul, abs_of_pos dp]
    refine (mul_le_mul_of_nonneg_right bg dp.le).trans ?_
    have h := mul_le_mul_of_nonneg_right qQ dp.le
    have e1 : val q / 2 ^ 25 * val d = val q * val d / 2 ^ 25 := by ring
    have e2 : 2 * Q * val d = 2 * (Q * val d) := by ring
    linarith only [h, e1, e2, P0]
  -- the remainder
  have br1 : |val n - val a| ≤ Q * val d / 2 ^ 22 := by
    have e1 : val n - val a = (Q - val q) * val d + val q * val e + val g * val dh := by
      rw [va, ve, vg, nQ]; ring
    have h1 : |(Q - val q) * val d| ≤ Q * val d / 2 ^ 50 := by
      rw [abs_mul, abs_of_pos dp, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right eqQ dp.le).trans (le_of_eq (by ring))
    have h2 : |val q * val e| ≤ Q * val d / 2 ^ 24 := by
      rw [abs_mul, abs_of_nonneg (by linarith only [q0, Qp])]
      refine (mul_le_mul qQ be (abs_nonneg _) (by linarith only [Qp])).trans (le_of_eq (by ring))
    have h3 : |val g * val dh| ≤ Q * val d / 2 ^ 24 := by
      rw [abs_mul, abs_of_nonneg dh0]
      refine (mul_le_mul (bg.trans (by gcongr : val q / 2 ^ 25 ≤ 2 * Q / 2 ^ 25)) dh1 dh0
        (by positivity)).trans (le_of_eq (by ring))
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [h1, h2, h3, P0]
  have tiny2 : (1 : ℝ) / 2 ^ 1073 ≤ Q * val d / 2 ^ 150 := by
    refine tiny.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_right Qp.le d0
  have step : ∀ {z : Binary64} {x : ℝ}, val z = Model.roundAt fmt x m →
      |val z - x| ≤ 1 / 2 ^ 52 * |x| + 1 / 2 ^ 1073 := by
    intro z x h
    have := roundAtM_err m x
    rw [← h, u53] at this
    linarith only [this, eta]
  have big4 : ∀ {x : ℝ}, x ≤ 100 → x ≤ 2 ^ (1023 : ℤ) := fun h =>
    h.trans (le_trans (by norm_num) big1)
  obtain ⟨fr1, vr1⟩ := subM_spec m fn fa (big4 (by linarith only [br1, nQ2, P0]))
  have er1 := step vr1
  generalize ExecFloat.Binary.sub n a m = r1 at fr1 er1 ⊢
  have bqe1 : |val qh * val e| ≤ 1 := by linarith only [bqe, nQ2, P0]
  obtain ⟨fw, vw⟩ := mulM_spec m fqh fe (big4 (by linarith only [bqe1]))
  have ew := step vw
  generalize ExecFloat.Binary.mul qh e m = w at fw ew ⊢
  have br1' : |val r1| ≤ Q * val d / 2 ^ 21 := by
    have := abs_sub_abs_le_abs_sub (val r1) (val n - val a)
    linarith only [this, er1, br1, tiny2, P0]
  have bw : |val w| ≤ Q * val d / 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub (val w) (val qh * val e)
    linarith only [this, ew, bqe, tiny2, P0]
  have br2 : |val r1 - val w| ≤ Q * val d / 2 ^ 23 := by
    have e1 : val r1 - val w = val g * val d + (val n - val q * val d)
        + (val r1 - (val n - val a)) - (val w - val qh * val e) := by rw [va, ve, vg]; ring
    have h1 : |val g * val d| ≤ Q * val d / 2 ^ 24 + Q * val d / 2 ^ 70 := by
      rw [abs_mul, abs_of_pos dp]
      refine (mul_le_mul_of_nonneg_right bg dp.le).trans ?_
      have c := (abs_le.1 eqQ).2
      have h := mul_le_mul_of_nonneg_right (show val q ≤ Q + Q / 2 ^ 50 by linarith only [c]) dp.le
      have e2 : val q / 2 ^ 25 * val d = val q * val d / 2 ^ 25 := by ring
      have e3 : (Q + Q / 2 ^ 50) * val d = Q * val d + Q * val d / 2 ^ 50 := by ring
      linarith only [h, e2, e3, P0]
    have h2 : |val n - val q * val d| ≤ Q * val d / 2 ^ 50 := by
      have e2 : val n - val q * val d = (Q - val q) * val d := by rw [nQ]; ring
      rw [e2, abs_mul, abs_of_pos dp, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right eqQ dp.le).trans (le_of_eq (by ring))
    have h3 : |val r1 - (val n - val a)| ≤ Q * val d / 2 ^ 72 + 1 / 2 ^ 1073 := by
      linarith only [er1, br1, P0]
    have h4 : |val w - val qh * val e| ≤ Q * val d / 2 ^ 72 + 1 / 2 ^ 1073 := by
      linarith only [ew, bqe, P0]
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    linarith only [h1, h2, h3, h4, tiny2, P0]
  obtain ⟨fr2, vr2⟩ := subM_spec m fr1 fw (big4 (by linarith only [br2, nQ2, P0]))
  have er2 := step vr2
  generalize ExecFloat.Binary.sub r1 w m = r2 at fr2 er2 ⊢
  have bgd1 : |val g * val d| ≤ 1 := by linarith only [bgd, nQ2, P0]
  obtain ⟨fx, vx⟩ := mulM_spec m fg fd (big4 (by linarith only [bgd1]))
  have ex := step vx
  generalize ExecFloat.Binary.mul g d m = x at fx ex ⊢
  have br2' : |val r2| ≤ Q * val d / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub (val r2) (val r1 - val w)
    linarith only [this, er2, br2, tiny2, P0]
  have bx : |val x| ≤ Q * val d / 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub (val x) (val g * val d)
    linarith only [this, ex, bgd, tiny2, P0]
  have br3 : |val r2 - val x| ≤ Q * val d / 2 ^ 18 := by
    refine (abs_sub _ _).trans ?_; linarith only [br2', bx, P0]
  obtain ⟨fr, vr⟩ := subM_spec m fr2 fx (big4 (by linarith only [br3, nQ2, P0]))
  have er := step vr
  generalize ExecFloat.Binary.sub r2 x m = r at fr er ⊢
  have hR : val n - val q * val d = val n - val a - val qh * val e - val g * val d := by
    rw [va, ve, vg]; ring
  have bR : |val n - val q * val d| ≤ Q * val d / 2 ^ 50 := by
    have e1 : val n - val q * val d = (Q - val q) * val d := by rw [nQ]; ring
    rw [e1, abs_mul, abs_of_pos dp, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right eqQ dp.le).trans (le_of_eq (by ring))
  have brR : |val r - (val n - val q * val d)| ≤ Q * val d / 2 ^ 72 := by
    have e1 : val r - (val n - val q * val d) =
        (val r - (val r2 - val x)) + (val r2 - (val r1 - val w)) + (val r1 - (val n - val a))
          - (val w - val qh * val e) - (val x - val g * val d) := by rw [hR]; ring
    have h2 : |val r2 - (val r1 - val w)| ≤ Q * val d / 2 ^ 75 + 1 / 2 ^ 1073 := by
      linarith only [er2, br2, P0]
    have h3 : |val r1 - (val n - val a)| ≤ Q * val d / 2 ^ 74 + 1 / 2 ^ 1073 := by
      linarith only [er1, br1, P0]
    have h4 : |val w - val qh * val e| ≤ Q * val d / 2 ^ 75 + 1 / 2 ^ 1073 := by
      linarith only [ew, bqe]
    have h5 : |val x - val g * val d| ≤ Q * val d / 2 ^ 75 + 1 / 2 ^ 1073 := by
      linarith only [ex, bgd]
    -- `r` itself is small, so its own rounding is too
    have h6 : |val r - (val r2 - val x)| ≤ Q * val d / 2 ^ 100 + 1 / 2 ^ 1073 := by
      have s : |val r2 - val x| ≤ Q * val d / 2 ^ 48 := by
        have e2 : val r2 - val x = (val n - val q * val d) + (val r2 - (val r1 - val w))
            + (val r1 - (val n - val a)) - (val w - val qh * val e)
            - (val x - val g * val d) := by rw [hR]; ring
        rw [e2]
        refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
          ((add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
            le_rfl) le_rfl).trans ?_))
        linarith only [bR, h2, h3, h4, h5, tiny2, P0]
      linarith only [er, s]
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
      ((add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
        le_rfl) le_rfl).trans ?_))
    linarith only [h6, h2, h3, h4, h5, tiny2, P0]
  have brr : |val r| ≤ Q * val d / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub (val r) (val n - val q * val d)
    linarith only [this, brR, bR, P0]
  have brri : |val r * val ri| ≤ 1 := by
    rw [abs_mul]
    refine (mul_le_mul brr bri (abs_nonneg _) (by positivity)).trans ?_
    linarith only [nQ2, P0]
  obtain ⟨fl, vl⟩ := mulM_spec m fr fri (big4 (by linarith only [brri]))
  have el := step vl
  generalize ExecFloat.Binary.mul r ri m = l at fl el ⊢
  -- `R/d = Q - q`
  have key : |val r * val ri - (Q - val q)| ≤ Q / 2 ^ 71 - Q / 2 ^ 90 := by
    have e1 : val r * val ri - (Q - val q) = (val r - (val n - val q * val d)) * val ri
        + (Q - val q) * (val ri * val d - 1) := by rw [nQ]; ring
    have h1 : |(val r - (val n - val q * val d)) * val ri| ≤ Q / 2 ^ 72 * (1 + 1 / 2 ^ 40) := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right brR (abs_nonneg _)).trans ?_
      have h : val d * |val ri| ≤ 1 + 1 / 2 ^ 52 := by
        have := abs_sub_abs_le_abs_sub (val ri * val d) 1
        rw [abs_one, abs_mul, abs_of_pos dp] at this
        linarith only [this, eri']
      have h2 := mul_le_mul_of_nonneg_left h Qp.le
      have e2 : Q * val d / 2 ^ 72 * |val ri| = Q * (val d * |val ri|) / 2 ^ 72 := by ring
      rw [e2]
      linarith only [h2, Qp]
    have h2 : |(Q - val q) * (val ri * val d - 1)| ≤ Q / 2 ^ 102 := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul eqQ eri' (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h2, Qp]
  have brv : |val r * val ri| ≤ Q / 2 ^ 49 - Q / 2 ^ 60 := by
    have := abs_sub_abs_le_abs_sub (val r * val ri) (Q - val q)
    have h : |Q - val q| ≤ Q / 2 ^ 50 := by rw [abs_sub_comm]; exact eqQ
    linarith only [this, key, h, Qp]
  refine ⟨fq, fl, ?_, ?_, eqQ⟩
  · have h := abs_sub_le (val l) (val r * val ri) (Q - val q)
    have e1 : val q + val l - Q = val l - (Q - val q) := by ring
    rw [e1]
    linarith only [h, el, key, brv, tiny, Qp]
  · have h := abs_sub_abs_le_abs_sub (val l) (val r * val ri)
    linarith only [h, el, brv, tiny, Qp]

end Mathri.Atan2.F64.AnyMode
