/-
The arguments of the rows of `K_v`, `x ≤ 2` and `a < 4`: the row `k` and `α = 2a - k` (`row_ok`), the integer `n` and `μ = a - n`
(`mu_ok`), `y = x²/4` and `y^n`, and `log(x/2)`; `emF` as `-Φ(μ, x/2)` (`emP_ok`).
-/
module

public import Mathri.Special.BesselV.F32.EmSpec
public import Mathri.Special.BesselV.F32.PreSpec
public import Mathri.Special.BesselV.SmallK
import Mathri.Special.BesselV.F32.CellAt
import Mathri.Special.BesselV.F32.LnSpec
import Mathri.Special.BesselN.F32.OscTst
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What a binary32 `a ≥ 0` below 4 has. -/
def Gr (a : ℝ) : Prop := (a = 0 ∨ 1 / 2 ^ 149 ≤ a ∧ a < 1 / 2 ^ 20) ∨ ∃ m : ℤ, a = m / 2 ^ 43

theorem bt_zero {t : Binary64} (ft : Fin64 t) : bt t <<< 1 = 0#64 ↔ val t = 0 := by
  have hl := toNatBits_lt64 t
  have e : bt t <<< 1 = 0#64 ↔ ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact ⟨fun h => (zero_of_magword h).2, fun h => word_zero ft h⟩

private theorem kh : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem kq : Fin64 (f64w 0x3fd0000000000000) ∧ val (f64w 0x3fd0000000000000) = 1 / 4 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem km : Fin64 (f64w 0x3370000000000000) ∧ val (f64w 0x3370000000000000) = 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3370000000000000) (q := 1 / 2 ^ 200) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

private theorem gr {m : ℤ} (h : |m| < 2 ^ 53) {e : ℕ} (he : e ≤ 60) : OnGrid ((m : ℝ) / 2 ^ e) :=
  ⟨m, -e, by rw [zpow_neg, zpow_natCast, div_eq_mul_inv], h, by omega⟩

variable {a x : Binary64}

/-! ## The row -/

theorem row_ok6 (fa : Fin64 a) (a0 : 0 ≤ val a) (a4 : val a < 6) (hg : Gr (val a)) : ∃ k < 12, ixW (ktF a) = BitVec.ofNat 32 k ∧
    0 ≤ 2 * val a - k ∧ 2 * val a - k ≤ 1 ∧ Fin64 (frF (ktF a)) ∧ |val (frF (ktF a))| ≤ 1 / 2 ∧
      |val (frF (ktF a)) - (1 * (2 * val a - k) - 1 / 2 - 0)| ≤ 1 / 2 ^ 52 := by
  obtain ⟨f2, v2⟩ : Fin64 (a + a) ∧ val (a + a) = 2 * val a := by
    obtain ⟨f, v⟩ := add_ok fa fa (by rw [← two_mul, abs_of_nonneg (by linarith only [a0])]; exact le_trans (by linarith only [a4]) (p2_le (by norm_num : 4 ≤ 64)))
    exact ⟨f, by rw [v, ← two_mul, roundAt_of_onGrid (onGrid_two_mul (onGrid_val fa))]⟩
  obtain ⟨f, v⟩ := sub_ok f2 kh.1 (by rw [v2, kh.2]; exact (abs_le.2 ⟨by linarith only [a0], by linarith only [a4]⟩ : _ ≤ (12 : ℝ)).trans (le_trans (by norm_num) (p2_le (by norm_num : 4 ≤ 64))))
  rw [v2, kh.2] at v
  change Fin64 (ktF a) at f
  change val (ktF a) = _ at v
  have g1 : OnGrid (-1 / 2) := ⟨-1, -1, by norm_num, by norm_num, by norm_num⟩
  have l0 : -1 / 2 ≤ val (ktF a) := by rw [v]; exact rn_ge g1 (by linarith only [a0])
  rcases hg with hg | ⟨m, hm⟩
  · have s : val a < 1 / 2 ^ 20 := hg.elim (fun h => by rw [h]; positivity) fun h => h.2
    have e := roundAt_err (2 * val a - 1 / 2)
    rw [← v, u_eq] at e
    have ab : |2 * val a - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith only [a0], by linarith only [s]⟩
    have e2 : |val (ktF a) - (2 * val a - 1 / 2)| ≤ 1 / 2 ^ 52 := e.trans (by have := η_le; norm_num at this ab ⊢; linarith only [ab, this])
    obtain ⟨k, hk, w, f', v', b⟩ := fr_ok (K := 12) (by norm_num) f l0 (by push_cast; linarith only [(abs_le.1 e2).2, s])
    have : k = 0 := by
      rw [v'] at b
      have : (k : ℝ) < 1 := by linarith only [(abs_le.1 b).1, (abs_le.1 e2).2, s]
      have : k < 1 := by exact_mod_cast this
      omega
    subst this
    refine ⟨0, hk, w, by simpa using a0, by norm_num at s ⊢; linarith only [s], f', b, ?_⟩
    rw [v']; push_cast
    rw [show val (ktF a) - 0 - (1 * (2 * val a - 0) - 1 / 2 - 0) = val (ktF a) - (2 * val a - 1 / 2) by ring]; exact e2
  · have mb : 0 ≤ m ∧ m < 2 ^ 46 := by
      rw [hm] at a0 a4
      constructor
      · exact_mod_cast (div_nonneg_iff.1 a0).elim (fun h => h.1) fun h => absurd h.2 (by norm_num)
      · rw [div_lt_iff₀ (by positivity)] at a4
        have : (m : ℝ) < 2 ^ 46 := a4.trans_le (by norm_num)
        exact_mod_cast this
    have g : OnGrid (2 * val a - 1 / 2) := by
      have := gr (m := m - 2 ^ 41) (by rw [abs_lt]; constructor <;> omega) (e := 42) (by norm_num)
      rw [hm]; convert this using 1; push_cast; field_simp; ring
    rw [roundAt_of_onGrid g] at v
    obtain ⟨k, hk, w, f', v', b⟩ := fr_ok (K := 12) (by norm_num) f l0 (by push_cast; linarith only [v, a4])
    rw [v', v] at b
    refine ⟨k, hk, w, by linarith only [(abs_le.1 b).1], by linarith only [(abs_le.1 b).2], f', by rw [v', v]; exact b, ?_⟩
    rw [v', v, show 2 * val a - 1 / 2 - k - (1 * (2 * val a - k) - 1 / 2 - 0) = 0 by ring, abs_zero]; positivity

theorem row_ok (fa : Fin64 a) (a0 : 0 ≤ val a) (a4 : val a < 4) (hg : Gr (val a)) : ∃ k < 8, ixW (ktF a) = BitVec.ofNat 32 k ∧
    0 ≤ 2 * val a - k ∧ 2 * val a - k ≤ 1 ∧ Fin64 (frF (ktF a)) ∧ |val (frF (ktF a))| ≤ 1 / 2 ∧
      |val (frF (ktF a)) - (1 * (2 * val a - k) - 1 / 2 - 0)| ≤ 1 / 2 ^ 41 := by
  obtain ⟨k, hk, w, k0, k1, f, b, e⟩ := row_ok6 fa a0 (by linarith only [a4]) hg
  have h : k < 8 ∨ k = 8 := by
    have : (k : ℝ) < 9 := by linarith only [k0, a4]
    have : k < 9 := by exact_mod_cast this
    omega
  rcases h with h | rfl
  · exact ⟨k, h, w, k0, k1, f, b, e.trans (by norm_num)⟩
  · push_cast at k0; exact absurd k0 (by linarith only [a4])

/-! ## `n` and `μ` -/

private theorem nW_dec : ∀ k < 12, (BitVec.ofNat 32 k + 1#32) >>> 1 = BitVec.ofNat 32 ((k + 1) / 2) ∧ (BitVec.ofNat 32 ((k + 1) / 2)).toNat = (k + 1) / 2 := by
  decide

theorem mu_ok6 (fa : Fin64 a) (a0 : 0 ≤ val a) (hg : Gr (val a)) {k : ℕ} (hk : k < 12) (hw : ixW (ktF a) = BitVec.ofNat 32 k)
    (k0 : 0 ≤ 2 * val a - k) (k1 : 2 * val a - k ≤ 1) : nW a = BitVec.ofNat 32 ((k + 1) / 2) ∧ Fin64 (muF a) ∧
      |val a - ((k + 1) / 2 : ℕ)| ≤ 1 / 2 ∧ 1 / 2 ^ 200 ≤ |val (muF a)| ∧ |val (muF a)| ≤ 1 / 2 ∧
      (val (muF a) = val a - ((k + 1) / 2 : ℕ) ∨ val a - ((k + 1) / 2 : ℕ) = 0 ∧ val (muF a) = 1 / 2 ^ 200) := by
  obtain ⟨n1, n2⟩ := nW_dec k hk
  have hn : nW a = BitVec.ofNat 32 ((k + 1) / 2) := by rw [nW, hw, n1]
  obtain ⟨fn, vn⟩ := nF_spec (nW a)
  rw [hn, n2, ← hn] at vn
  set n := (k + 1) / 2 with n_def
  have hb : |val a - (n : ℕ)| ≤ 1 / 2 := by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have : n = j := by omega
      rw [this]; push_cast at k0 k1; exact abs_le.2 ⟨by linarith only [k0], by linarith only [k1]⟩
    · have : n = j + 1 := by omega
      rw [this]; push_cast at k0 k1 ⊢; exact abs_le.2 ⟨by linarith only [k0], by linarith only [k1]⟩
  have key : OnGrid (val a - n) ∧ (val a - n = 0 ∨ 1 / 2 ^ 149 ≤ |val a - n|) := by
    rcases hg with hg | ⟨m, hm⟩
    · have s : val a < 1 / 2 ^ 20 := hg.elim (fun h => by rw [h]; positivity) fun h => h.2
      have : n = 0 := by
        have : (k : ℝ) < 1 := by norm_num at s; linarith only [k0, s]
        have : k < 1 := by exact_mod_cast this
        omega
      rw [this, Nat.cast_zero, sub_zero, abs_of_nonneg a0]
      exact ⟨onGrid_val fa, hg.imp id fun h => h.1⟩
    · have e : val a - n = ((m - n * 2 ^ 43 : ℤ) : ℝ) / 2 ^ 43 := by rw [hm]; push_cast; field_simp; norm_num; ring
      have mb : |m - n * 2 ^ 43| < 2 ^ 53 := by
        rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 43), div_le_iff₀ (by positivity)] at hb
        have : |((m - n * 2 ^ 43 : ℤ) : ℝ)| < 2 ^ 53 := hb.trans_lt (by norm_num)
        rw [← Int.cast_abs] at this
        exact_mod_cast this
      rw [e]
      refine ⟨gr mb (by norm_num), ?_⟩
      by_cases z : m - n * 2 ^ 43 = 0
      · left; rw [z]; simp
      · right
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 43), ← Int.cast_abs]
        have : (1 : ℝ) ≤ (|m - n * 2 ^ 43| : ℤ) := by exact_mod_cast Int.one_le_abs z
        exact (i2_le (by norm_num : 43 ≤ 149)).trans (div_le_div_of_nonneg_right this (by positivity))
  obtain ⟨f, v⟩ := sub_ok fa fn (by rw [vn]; exact hb.trans (le_trans (by norm_num) (p2_le (by norm_num : 0 ≤ 64))))
  rw [vn, roundAt_of_onGrid key.1] at v
  refine ⟨hn, ?_⟩
  unfold muF
  by_cases z : bt (a - nF (nW a)) <<< 1 = 0#64
  · rw [ite_eq_left z]
    have z' := (bt_zero f).1 z
    rw [v] at z'
    refine ⟨km.1, hb, ?_, ?_, .inr ⟨z', km.2⟩⟩ <;> rw [km.2, abs_of_pos (by positivity)]
    exact (i2_le (by norm_num : 1 ≤ 200)).trans (by norm_num)
  · rw [ite_eq_right z]
    have z' : val a - n ≠ 0 := fun h => z ((bt_zero f).2 (v.trans h))
    rw [v]
    exact ⟨f, hb, (i2_le (by norm_num : 149 ≤ 200)).trans (key.2.resolve_left z'), hb, .inl rfl⟩

theorem mu_ok (fa : Fin64 a) (a0 : 0 ≤ val a) (hg : Gr (val a)) {k : ℕ} (hk : k < 8) (hw : ixW (ktF a) = BitVec.ofNat 32 k)
    (k0 : 0 ≤ 2 * val a - k) (k1 : 2 * val a - k ≤ 1) : nW a = BitVec.ofNat 32 ((k + 1) / 2) ∧ Fin64 (muF a) ∧
      |val a - ((k + 1) / 2 : ℕ)| ≤ 1 / 2 ∧ 1 / 2 ^ 200 ≤ |val (muF a)| ∧ |val (muF a)| ≤ 1 / 2 ∧
      (val (muF a) = val a - ((k + 1) / 2 : ℕ) ∨ val a - ((k + 1) / 2 : ℕ) = 0 ∧ val (muF a) = 1 / 2 ^ 200) :=
  mu_ok6 fa a0 hg (by omega) hw k0 k1

/-! ## `log(x/2)` and `Φ` -/

theorem sl_ok (fma : Bool) (fx : Fin64 x) (x0 : 1 / 2 ^ 149 ≤ val x) (x2 : val x ≤ 2) : Fin64 (slF fma x) ∧
    Real.log (val x / 2) ≤ 0 ∧ -104 ≤ Real.log (val x / 2) ∧ |val (slF fma x) - Real.log (val x / 2)| ≤ 106 / 2 ^ 53 := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have g : OnGrid (val x / 2) := onGrid_half (onGrid_val fx) (by
    rw [abs_of_pos xp, show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]
    exact (i2_le (by norm_num)).trans x0)
  obtain ⟨f, v⟩ : Fin64 (x * f64w 0x3fe0000000000000) ∧ val (x * f64w 0x3fe0000000000000) = val x / 2 := by
    have f := mul_fin fx kh.1 (big64 (by rw [kh.2, abs_of_pos (by positivity)]; exact le_trans (by linarith only [x2]) (p2_le (by norm_num : 1 ≤ 64))))
    exact ⟨f, by rw [mul_val f, kh.2, mul_one_div, roundAt_of_onGrid g]⟩
  have t0 : 1 / 2 ^ 150 ≤ val x / 2 := by
    rw [show (1 : ℝ) / 2 ^ 150 = 1 / 2 ^ 149 / 2 by rw [div_div, ← pow_succ]]; linarith only [x0]
  obtain ⟨fl, el⟩ := lnV_ok fma f (by
    rw [v, show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]
    exact (i2_le (by norm_num)).trans t0)
  rw [v] at el
  have L0 : Real.log (val x / 2) ≤ 0 := Real.log_nonpos (by linarith only [xp]) (by linarith only [x2])
  have L1 : -104 ≤ Real.log (val x / 2) := by
    refine le_trans ?_ (Real.log_le_log (by positivity) t0)
    rw [one_div, Real.log_inv, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith only [this]
  refine ⟨fl, L0, L1, el.trans ?_⟩
  rw [abs_of_nonpos L0]; linarith only [L1]

/-- `Phe` for the replaced `μ`. -/
private theorem phe_zero {L : ℝ} (L0 : L ≤ 0) (L1 : -105 ≤ L) : |Phe (2 * (1 / 2 ^ 200)) L - -L| ≤ 1 / 2 ^ 100 := by
  have e : (2 : ℝ) * (1 / 2 ^ 200) = 1 / 2 ^ 199 := by rw [show (2 : ℝ) ^ 200 = 2 * 2 ^ 199 by rw [← pow_succ']]; field_simp
  have i : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 99 * (1 / 2 ^ 100) := by rw [div_mul_div_comm, one_mul, ← pow_add]
  rw [e]
  have m0 : (0 : ℝ) < 1 / 2 ^ 199 := by positivity
  have j : (1 : ℝ) / 2 ^ 99 ≤ 1 / 2 ^ 20 := i2_le (by norm_num)
  have j2 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 20 := i2_le (by norm_num)
  generalize (1 : ℝ) / 2 ^ 199 = m at *
  have hw : |m * L| ≤ 1 := by rw [abs_mul, abs_of_pos m0, abs_of_nonpos L0]; linarith only [mul_le_mul j2 (by linarith only [L1] : -L ≤ 105) (by linarith only [L0]) (by positivity)]
  have h := Real.abs_exp_sub_one_sub_id_le hw
  rw [Phe, show (1 - Real.exp (m * L)) / m - -L = -((Real.exp (m * L) - 1 - m * L) / m) by field_simp; ring, abs_neg, abs_div, abs_of_pos m0,
    div_le_iff₀ m0]
  refine h.trans ?_
  have L2 : L ^ 2 ≤ 105 ^ 2 := by rw [← neg_sq L]; exact pow_le_pow_left₀ (by linarith only [L0]) (by linarith only [L1]) 2
  have p100 : (0 : ℝ) < 1 / 2 ^ 100 := by positivity
  have a1 := mul_le_mul_of_nonneg_left L2 (mul_pos m0 m0).le
  have a2 := mul_le_mul_of_nonneg_right i m0.le
  have a3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right j p100.le) m0.le
  linarith only [a1, a2, a3, mul_pos p100 m0]

theorem emP_ok (fma : Bool) {mu l : Binary64} (fm : Fin64 mu) (fl : Fin64 l) {t μ : ℝ} (t0 : 0 < t) (h0 : 1 / 2 ^ 200 ≤ |val mu|) (h1 : |val mu| ≤ 1 / 2)
    (hμ : val mu = μ ∨ μ = 0 ∧ val mu = 1 / 2 ^ 200) (L0 : Real.log t ≤ 0) (L1 : -104 ≤ Real.log t) (hl : |val l - Real.log t| ≤ 106 / 2 ^ 53) :
    Fin64 (emF fma mu l) ∧ |val (emF fma mu l) + phi μ t| ≤ 1 / 2 ^ 37 * phi μ t + 1 / 2 ^ 42 := by
  obtain ⟨f, e⟩ := em_ok fma fm fl h0 h1 L0 (by linarith only [L1]) (hl.trans (by norm_num))
  refine ⟨f, ?_⟩
  have key : |Phe (2 * val mu) (Real.log t) - phi μ t| ≤ 1 / 2 ^ 100 := by
    rcases hμ with h | ⟨h, h'⟩
    · have z : μ ≠ 0 := by rw [← h]; exact abs_pos.1 (lt_of_lt_of_le (by positivity) h0)
      rw [h, phi, ite_eq_right z, Phe, Real.rpow_def_of_pos t0, mul_comm (Real.log t), sub_self, abs_zero]; positivity
    · rw [h', phi, ite_eq_left h]; exact phe_zero L0 (by linarith only [L1])
  have t1 := abs_add_le (val (emF fma mu l) + Phe (2 * val mu) (Real.log t)) (-(Phe (2 * val mu) (Real.log t) - phi μ t))
  rw [abs_neg, show val (emF fma mu l) + Phe (2 * val mu) (Real.log t) + -(Phe (2 * val mu) (Real.log t) - phi μ t) = val (emF fma mu l) + phi μ t by ring] at t1
  have i : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  linarith only [t1, e, key, (abs_le.1 key).2, i]

/-! ## `y` and `y^n` -/

theorem sy_ok (fx : Fin64 x) (x0 : 1 / 2 ^ 149 ≤ val x) (x2 : val x ≤ 2) : Fin64 (syF x) ∧ Rl (val (syF x)) (val x ^ 2 / 4) (203 / 100) ∧
    1 / 2 ^ 300 ≤ val x ^ 2 / 4 ∧ val x ^ 2 / 4 ≤ 1 := by
  have q0 : 1 / 2 ^ 298 ≤ val x * val x := by
    refine le_trans (le_of_eq ?_) (mul_le_mul x0 x0 (by positivity) (le_trans (by positivity) x0))
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have q1 : val x * val x ≤ 4 := by linarith only [mul_le_mul x2 x2 xp.le (by norm_num)]
  have y0 : 1 / 2 ^ 300 ≤ val x * val x * (1 / 4) := by
    rw [show (1 : ℝ) / 2 ^ 300 = 1 / 2 ^ 298 * (1 / 4) by rw [show 300 = 298 + 2 by rfl, pow_add]; norm_num]; linarith only [q0]
  obtain ⟨f1, e1⟩ := rl_mul fx fx (Rl.refl _) (Rl.refl _) (by norm_num) (by norm_num) (by norm_num)
    (mid_of (m := 298) (n := 2) q0 (by linarith only [q1]) (by norm_num) (by norm_num))
  obtain ⟨f2, e2⟩ := rl_mul f1 kq.1 e1 (by rw [kq.2]; exact Rl.refl _) (by norm_num) (by norm_num) (by norm_num)
    (mid_of (m := 300) (n := 0) y0 (by linarith only [q1]) (by norm_num) (by norm_num))
  rw [show val x * val x * (1 / 4) = val x ^ 2 / 4 by ring] at e2 y0
  exact ⟨f2, e2.mono (by norm_num), y0, by rw [sq]; linarith only [q1]⟩

end Mathri.Special.BesselV.F32
