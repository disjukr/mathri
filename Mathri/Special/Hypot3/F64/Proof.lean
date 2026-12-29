/-
**`hypot3` in binary64 is within one ulp** (`hypF_spec`), with FMA and without, on every input.
-/
module

public import Mathri.Special.Hypot3.F64.Fn
import Mathri.Special.Cathetus.F64.Proof
import Mathri.Special.F64.RootScale
import Mathri.F64.FastSum
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.DekkerS

@[expose] public section

namespace Mathri.Special.Hypot3.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Hypot (IsInf64)
open Mathri.Hypot.F64 (wAbs)
open Mathri.Special.Cathetus.F64 (kW kiW bW wAbs_val w300lo w300hi scale_choice clamp_spec)
open Mathri.Special.RootFaithful
open Mathri.Special.Hypot3

set_option exponentiation.threshold 2000

/-- A rounding error, with the absolute term below `x / 2^200`. -/
private theorem rnd_err {z x : ℝ} (hx : (2 : ℝ) ^ (-860 : ℤ) ≤ x) :
    ∃ d, Model.roundAt fmt z = z + d ∧ |d| ≤ |z| / 2 ^ 53 + x / 2 ^ 200 := by
  refine ⟨Model.roundAt fmt z - z, by ring, ?_⟩
  refine (round_err z).trans (add_le_add ?_ ?_)
  · rw [u, zpow_neg, ← div_eq_inv_mul]; norm_num
  · have : η ≤ 2 ^ (-860 : ℤ) / 2 ^ 200 := by norm_num [η]
    exact this.trans (by gcongr)

private theorem big_le {v : ℝ} (h : |v| ≤ 2 ^ (900 : ℤ)) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- **A square and its error**: `p = RN(z²)` and `d` with `p + d` within `z²/2^105 + S/2^200` of
`z²`. -/
private theorem sq_spec (nf : Bool) {z : Binary64} (fz : Fin64 z) (z0 : 0 ≤ val z)
    (z1 : val z ≤ 2 ^ (400 : ℤ)) (zl : nf = true → val z = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ val z)
    {S : ℝ} (hS : (2 : ℝ) ^ (-860 : ℤ) ≤ S) :
    Fin64 (z * z) ∧ Fin64 (sqErr nf z (z * z)) ∧ val (z * z) = Model.roundAt fmt (val z ^ 2) ∧
      |val (sqErr nf z (z * z)) - (val z ^ 2 - val (z * z))| ≤ val z ^ 2 / 2 ^ 105 + S / 2 ^ 199 := by
  have p8 : (val z) ^ 2 ≤ 2 ^ (800 : ℤ) := by
    have := pow_le_pow_left₀ z0 z1 2
    refine this.trans (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_mul]; rfl
  have B : (2 : ℝ) ^ (800 : ℤ) ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have S0 : 0 < S := (two_zpow_pos _).trans_le hS
  have pos : (0 : ℝ) ≤ val z ^ 2 / 2 ^ 105 + S / 2 ^ 199 := by positivity
  have fzz : Fin64 (z * z) := mul_fin fz fz (big_le (by
    rw [← sq, abs_of_nonneg (sq_nonneg _)]; exact p8.trans B))
  have vzz : val (z * z) = Model.roundAt fmt (val z ^ 2) := by rw [mul_val fzz, sq]
  cases nf with
  | false =>
    have fn : Fin64 (-(z * z)) := neg_fin fzz
    have vn : val (-(z * z)) = -val (z * z) := val_neg fzz
    have pl : |val (z * z) - val z ^ 2| ≤ val z ^ 2 / 2 ^ 53 + η := by
      have := round_err (val z ^ 2)
      rw [← vzz, abs_of_nonneg (sq_nonneg (val z)), u, zpow_neg, ← div_eq_inv_mul] at this
      simpa using this
    have small : |val z * val z + val (-(z * z))| ≤ 2 ^ (900 : ℤ) := by
      rw [vn, ← sq, ← sub_eq_add_neg, abs_sub_comm]
      refine pl.trans ?_
      have h2 : η ≤ 2 ^ (800 : ℤ) := by norm_num [η]
      have h3 : (2 : ℝ) ^ (800 : ℤ) * 2 ≤ 2 ^ (900 : ℤ) := by
        rw [← zpow_add_one₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h4 : val z ^ 2 / 2 ^ 53 ≤ val z ^ 2 := div_le_self (sq_nonneg _) (by norm_num)
      linarith only [h2, h3, h4, p8]
    have fd : Fin64 (ExecFloat.Binary.fma z z (-(z * z))) := fma_fin fz fz fn (big_le small)
    have vd := fma_val fd
    rw [vn, ← sq, ← sub_eq_add_neg] at vd
    refine ⟨fzz, fd, vzz, ?_⟩
    change |val (ExecFloat.Binary.fma z z (-(z * z))) - (val z ^ 2 - val (z * z))| ≤ _
    obtain ⟨d, ed, hd⟩ := rnd_err (z := val z ^ 2 - val (z * z)) hS
    rw [ed] at vd
    rw [vd, show val z ^ 2 - val (z * z) + d - (val z ^ 2 - val (z * z)) = d by ring]
    refine hd.trans ?_
    rw [abs_sub_comm]
    have h1 : η / 2 ^ 53 ≤ S / 2 ^ 200 := by
      have : η / 2 ^ 53 ≤ 2 ^ (-860 : ℤ) / 2 ^ 200 := by norm_num [η]
      exact this.trans (by gcongr)
    have h2 : S / 2 ^ 199 = S / 2 ^ 200 + S / 2 ^ 200 := by ring
    have h3 := sq_nonneg (val z)
    linarith only [pl, h1, h2, h3]
  | true =>
    rcases zl rfl with h | h
    · obtain ⟨fh, vh⟩ := dkH_of_zero fz h
      have T : |(0 : ℝ)| ≤ 2 ^ (900 : ℤ) := by rw [abs_zero]; exact (two_zpow_pos _).le
      have z0' : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
      have mz : ∀ {a b : Binary64}, Fin64 a → Fin64 b → val a * val b = 0 → Fin64 (a * b) ∧ val (a * b) = 0 :=
        fun fa fb e => by
          have f := mul_fin fa fb (big_le (e ▸ T))
          exact ⟨f, by rw [mul_val f, e, z0']⟩
      have az : ∀ {a b : Binary64}, Fin64 a → Fin64 b → val a = 0 → val b = 0 →
          Fin64 (a + b) ∧ val (a + b) = 0 := fun fa fb ea eb => by
        have f := add_fin fa fb (big_le (by rw [ea, eb, add_zero]; exact T))
        exact ⟨f, by rw [add_val f, ea, eb, add_zero, z0']⟩
      have sz : ∀ {a b : Binary64}, Fin64 a → Fin64 b → val a = 0 → val b = 0 →
          Fin64 (a - b) ∧ val (a - b) = 0 := fun fa fb ea eb => by
        have f := sub_fin fa fb (big_le (by rw [ea, eb, sub_zero]; exact T))
        exact ⟨f, by rw [sub_val f, ea, eb, sub_zero, z0']⟩
      have vp : val (z * z) = 0 := by rw [vzz, h, zero_pow two_ne_zero, z0']
      have a1 := mz fh fh (by rw [vh, mul_zero])
      have a2 := sz a1.1 fzz a1.2 vp
      have a3 := az fh fh vh vh
      have a4 := sz fz fh h vh
      have a5 := mz a3.1 a4.1 (by rw [a4.2, mul_zero])
      have a6 := az a2.1 a5.1 a2.2 a5.2
      have a7 := mz a4.1 a4.1 (by rw [a4.2, mul_zero])
      have a8 := az a6.1 a7.1 a6.2 a7.2
      refine ⟨fzz, a8.1, vzz, ?_⟩
      change |val (dkE z) - (val z ^ 2 - val (z * z))| ≤ _
      rw [show val (dkE z) = 0 from a8.2, h, vp, zero_pow two_ne_zero, sub_zero, sub_zero, abs_zero]
      rw [h, zero_pow two_ne_zero] at pos
      exact pos
    · obtain ⟨-, fd, -, vd⟩ := dk_spec fz h (z1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      refine ⟨fzz, fd, vzz, ?_⟩
      change |val (dkE z) - (val z ^ 2 - val (z * z))| ≤ _
      rw [vd, sub_self, abs_zero]; exact pos

/-- The errors of the radicand: the squares `pa`, their errors `da`, the two sums' exact errors
`E1`, `E2`, and the four roundings `d1 … d4`. -/
private theorem err_sum {a2 b2 c2 P Q R dA dB dC E1 E2 d1 d2 d3 d4 S : ℝ} (ha : 0 ≤ a2) (hb : 0 ≤ b2)
    (hc : 0 ≤ c2) (hS : S = a2 + b2 + c2)
    (hP : |a2 - P| ≤ a2 / 2 ^ 53 + S / 2 ^ 200) (hQ : |b2 - Q| ≤ b2 / 2 ^ 53 + S / 2 ^ 200)
    (hR : |c2 - R| ≤ c2 / 2 ^ 53 + S / 2 ^ 200)
    (hA : |dA - (a2 - P)| ≤ a2 / 2 ^ 105 + S / 2 ^ 199)
    (hB : |dB - (b2 - Q)| ≤ b2 / 2 ^ 105 + S / 2 ^ 199)
    (hC : |dC - (c2 - R)| ≤ c2 / 2 ^ 105 + S / 2 ^ 199)
    (h1 : |E1| ≤ |P + Q| / 2 ^ 53 + S / 2 ^ 200) (h2 : |E2| ≤ |P + Q - E1 + R| / 2 ^ 53 + S / 2 ^ 200)
    (e1 : |d1| ≤ |E1 + E2| / 2 ^ 53 + S / 2 ^ 200) (e2 : |d2| ≤ |dA + dB| / 2 ^ 53 + S / 2 ^ 200)
    (e3 : |d3| ≤ |E1 + E2 + d1 + (dA + dB + d2)| / 2 ^ 53 + S / 2 ^ 200)
    (e4 : |d4| ≤ |E1 + E2 + d1 + (dA + dB + d2) + d3 + dC| / 2 ^ 53 + S / 2 ^ 200) :
    |(P + Q + R - E1 - E2 + (E1 + E2 + d1 + (dA + dB + d2) + d3 + dC + d4)) - S| ≤ S / 2 ^ 102 := by
  have S0 : 0 ≤ S := by rw [hS]; linarith only [ha, hb, hc]
  have aS : a2 ≤ S := by linarith only [hS, hb, hc]
  have bS : b2 ≤ S := by linarith only [hS, ha, hc]
  have cS : c2 ≤ S := by linarith only [hS, ha, hb]
  have PQ : |P + Q| ≤ (a2 + b2) + (a2 + b2) / 2 ^ 53 + S / 2 ^ 199 := by
    have x := abs_le.1 hP
    have y := abs_le.1 hQ
    rw [abs_le]
    constructor <;> linarith only [x.1, x.2, y.1, y.2, ha, hb, S0]
  have E1b : |E1| ≤ (a2 + b2) / 2 ^ 53 + S / 2 ^ 104 := by linarith only [h1, PQ, aS, bS, S0]
  have PQR : |P + Q - E1 + R| ≤ S + S / 2 ^ 50 := by
    have x := abs_le.1 hP
    have y := abs_le.1 hQ
    have z := abs_le.1 hR
    have w := abs_le.1 E1b
    rw [abs_le]
    constructor <;> linarith only [x.1, x.2, y.1, y.2, z.1, z.2, w.1, w.2, hS, ha, hb, hc, S0]
  have E2b : |E2| ≤ S / 2 ^ 53 + S / 2 ^ 102 := by linarith only [h2, PQR, S0]
  have E12 : |E1 + E2| ≤ (a2 + b2) / 2 ^ 53 + S / 2 ^ 53 + S / 2 ^ 101 := by
    have := abs_add_le E1 E2
    linarith only [this, E1b, E2b, S0]
  have eA : |dA| ≤ a2 / 2 ^ 53 + S / 2 ^ 103 := by
    have := abs_add_le (dA - (a2 - P)) (a2 - P)
    rw [sub_add_cancel] at this
    linarith only [this, hA, hP, aS, S0]
  have eB : |dB| ≤ b2 / 2 ^ 53 + S / 2 ^ 103 := by
    have := abs_add_le (dB - (b2 - Q)) (b2 - Q)
    rw [sub_add_cancel] at this
    linarith only [this, hB, hQ, bS, S0]
  have eC : |dC| ≤ c2 / 2 ^ 53 + S / 2 ^ 103 := by
    have := abs_add_le (dC - (c2 - R)) (c2 - R)
    rw [sub_add_cancel] at this
    linarith only [this, hC, hR, cS, S0]
  have dAB : |dA + dB| ≤ (a2 + b2) / 2 ^ 53 + S / 2 ^ 102 := by
    have := abs_add_le dA dB
    linarith only [this, eA, eB, S0]
  have d1b : |d1| ≤ S / 2 ^ 104 := by
    have : (a2 + b2) / 2 ^ 53 ≤ S / 2 ^ 53 := by linarith only [hS, hc]
    linarith only [e1, E12, this, S0]
  have d2b : |d2| ≤ S / 2 ^ 105 := by
    have : (a2 + b2) / 2 ^ 53 ≤ S / 2 ^ 53 := by linarith only [hS, hc]
    have x : |dA + dB| ≤ S / 2 ^ 53 + S / 2 ^ 102 := dAB.trans (by linarith only [this])
    linarith only [e2, x, S0]
  have mid : |E1 + E2 + d1 + (dA + dB + d2)| ≤ (a2 + b2) / 2 ^ 52 + S / 2 ^ 53 + S / 2 ^ 99 := by
    have x := abs_add_le (E1 + E2 + d1) (dA + dB + d2)
    have y := abs_add_le (E1 + E2) d1
    have z := abs_add_le (dA + dB) d2
    linarith only [x, y, z, E12, dAB, d1b, d2b, S0]
  have d3b : |d3| ≤ 3 * S / 2 ^ 106 + S / 2 ^ 150 := by
    have : (a2 + b2) / 2 ^ 52 ≤ S / 2 ^ 52 := by linarith only [hS, hc]
    have x : |E1 + E2 + d1 + (dA + dB + d2)| ≤ S / 2 ^ 52 + S / 2 ^ 53 + S / 2 ^ 99 :=
      mid.trans (by linarith only [this])
    linarith only [e3, x, S0]
  have last : |E1 + E2 + d1 + (dA + dB + d2) + d3 + dC| ≤ S / 2 ^ 51 := by
    have x := abs_add_le (E1 + E2 + d1 + (dA + dB + d2) + d3) dC
    have y := abs_add_le (E1 + E2 + d1 + (dA + dB + d2)) d3
    linarith only [x, y, mid, d3b, eC, hS, ha, hb, hc, S0]
  have d4b : |d4| ≤ S / 2 ^ 104 + S / 2 ^ 150 := by linarith only [e4, last, S0]
  have e : (P + Q + R - E1 - E2 + (E1 + E2 + d1 + (dA + dB + d2) + d3 + dC + d4)) - S =
      (dA - (a2 - P)) + (dB - (b2 - Q)) + (dC - (c2 - R)) + d1 + d2 + d3 + d4 := by rw [hS]; ring
  rw [e]
  have t1 := abs_add_le ((dA - (a2 - P)) + (dB - (b2 - Q)) + (dC - (c2 - R)) + d1 + d2 + d3) d4
  have t2 := abs_add_le ((dA - (a2 - P)) + (dB - (b2 - Q)) + (dC - (c2 - R)) + d1 + d2) d3
  have t3 := abs_add_le ((dA - (a2 - P)) + (dB - (b2 - Q)) + (dC - (c2 - R)) + d1) d2
  have t4 := abs_add_le ((dA - (a2 - P)) + (dB - (b2 - Q)) + (dC - (c2 - R))) d1
  have t5 := abs_add_le ((dA - (a2 - P)) + (dB - (b2 - Q))) (dC - (c2 - R))
  have t6 := abs_add_le (dA - (a2 - P)) (dB - (b2 - Q))
  linarith only [t1, t2, t3, t4, t5, t6, hA, hB, hC, d1b, d2b, d3b, d4b, hS, S0]

/-- What `near` keeps of `b`. -/
private theorem near_spec (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : (2 : ℝ) ^ (-400 : ℤ) ≤ val a) (ta : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (hb0 : 0 ≤ val b) (hba : val b ≤ val a) :
    Fin64 (near nf a b) ∧ 0 ≤ val (near nf a b) ∧ val (near nf a b) ≤ val a ∧
      (nf = true → val (near nf a b) = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ val (near nf a b)) ∧
      |val (near nf a b) ^ 2 - val b ^ 2| ≤ val a ^ 2 / 2 ^ 118 := by
  have A0 : 0 < val a := (two_zpow_pos _).trans_le ha0
  have p0 : (0 : ℝ) ≤ val a ^ 2 / 2 ^ 118 := by positivity
  cases nf with
  | false =>
    change Fin64 b ∧ 0 ≤ val b ∧ val b ≤ val a ∧ (false = true → _) ∧ |val b ^ 2 - val b ^ 2| ≤ _
    refine ⟨fb, hb0, hba, fun h => (Bool.false_ne_true h).elim, ?_⟩
    rw [sub_self, abs_zero]; exact p0
  | true =>
    have wa : (word a).toNat = ExecFloat.Binary.toNatBits a := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a)]
    have wb : (word b).toNat = ExecFloat.Binary.toNatBits b := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 b)]
    have va := val_eq_wordVal fa ta
    have z := zero64_spec
    have t : (word b + 0x3c0000000000000#64).toNat =
        (ExecFloat.Binary.toNatBits b + 60 * 2 ^ 52) % 2 ^ 64 := by
      rw [BitVec.toNat_add, wb]; rfl
    have hb64 := toNatBits_lt64 b
    have e : near true a b = ExecFloat.Binary.ofNatBits
        (if (ExecFloat.Binary.toNatBits b + 60 * 2 ^ 52) % 2 ^ 64 < ExecFloat.Binary.toNatBits a then 0
          else ExecFloat.Binary.toNatBits b) := by
      unfold near bW
      simp only [↓reduceIte, decide_eq_true_eq, t, wa]
      split_ifs
      · rfl
      · rw [wb]
    rw [e]
    split_ifs with c
    · have z' : val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := z.2
      refine ⟨z.1, z'.ge, z'.le.trans A0.le, fun _ => .inl z', ?_⟩
      rw [z', zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
      -- a clamped `b` is far below `a`
      have small : val b ≤ val a / 2 ^ 59 := by
        rcases eq_or_lt_of_le hb0 with h | h
        · rw [← h]; positivity
        have tb : ExecFloat.Binary.toNatBits b < 2 ^ 63 := by
          by_contra k
          exact absurd ((val_word_sign b fb).2.1 (not_lt.1 k)) (not_le.2 h)
        have vb := val_eq_wordVal fb tb
        rw [va, vb]; exact wordVal_gap (by omega)
      have := pow_le_pow_left₀ hb0 small 2
      exact this.trans_eq (by ring)
    · rw [ExecFloat.Binary.ofNatBits_toNatBits]
      refine ⟨fb, hb0, hba, fun _ => ?_, by rw [sub_self, abs_zero]; exact p0⟩
      rcases eq_or_lt_of_le hb0 with h | h
      · exact .inl h.symm
      right
      have tb : ExecFloat.Binary.toNatBits b < 2 ^ 63 := by
        by_contra k
        exact absurd ((val_word_sign b fb).2.1 (not_lt.1 k)) (not_le.2 h)
      have vb := val_eq_wordVal fb tb
      have big : 623 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a := by
        by_contra k
        have := wordVal_lt (not_le.1 k)
        rw [wordVal_pow (by norm_num), ← va] at this
        exact absurd ha0 (not_le.2 (by simpa using this))
      have low := wordVal_close (a := ExecFloat.Binary.toNatBits a) (b := ExecFloat.Binary.toNatBits b)
        (by omega) (by omega)
      rw [← va, ← vb] at low
      have e : (2 : ℝ) ^ (-400 : ℤ) = 2 ^ (-462 : ℤ) * 2 ^ 62 := by
        rw [show (-400 : ℤ) = -462 + 62 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      have := le_of_mul_le_mul_right ((e ▸ ha0).trans low) (by positivity)
      exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans this

set_option maxRecDepth 8000 in
/-- **The core**, for `0 ≤ b, c ≤ a` with `a` in `[2^-400, 2^400]`. -/
private theorem core_spec (nf : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha0 : (2 : ℝ) ^ (-400 : ℤ) ≤ val a) (ha1 : val a ≤ 2 ^ (400 : ℤ))
    (ta : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (hb0 : 0 ≤ val b) (hba : val b ≤ val a) (hc0 : 0 ≤ val c) (hca : val c ≤ val a) :
    ∃ v, Fin64 (coreW nf a b c) ∧ val (coreW nf a b c) = Model.roundAt fmt v ∧
      |v - (val a ^ 2 + val b ^ 2 + val c ^ 2)| ≤ (val a ^ 2 + val b ^ 2 + val c ^ 2) / 2 ^ 101 := by
  obtain ⟨fb1, b10, b1a, b1l, b1e⟩ := near_spec nf fa fb ha0 ta hb0 hba
  obtain ⟨fc1, c10, c1a, c1l, c1e⟩ := near_spec nf fa fc ha0 ta hc0 hca
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = near nf a b := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = near nf a c := ⟨_, rfl⟩
  rw [← hb1] at fb1 b10 b1a b1l b1e
  rw [← hc1] at fc1 c10 c1a c1l c1e
  obtain ⟨S, hS⟩ : ∃ S, S = val a ^ 2 + val b1 ^ 2 + val c1 ^ 2 := ⟨_, rfl⟩
  have A0 : 0 < val a := (two_zpow_pos _).trans_le ha0
  have a800 : (2 : ℝ) ^ (-800 : ℤ) ≤ val a ^ 2 := by
    have := pow_le_pow_left₀ (two_zpow_pos _).le ha0 2
    refine le_trans (le_of_eq ?_) this
    rw [← zpow_natCast, ← zpow_mul]; rfl
  have S800 : (2 : ℝ) ^ (-800 : ℤ) ≤ S := by
    rw [hS]; linarith only [a800, sq_nonneg (val b1), sq_nonneg (val c1)]
  have S860 : (2 : ℝ) ^ (-860 : ℤ) ≤ S := (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans S800
  have S0 : 0 < S := (two_zpow_pos _).trans_le S860
  have al : nf = true → val a = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ val a := fun _ =>
    .inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ha0)
  obtain ⟨fP, fdA, vP, hA⟩ := sq_spec nf fa A0.le ha1 al S860
  obtain ⟨fQ, fdB, vQ, hB⟩ := sq_spec nf fb1 b10 (b1a.trans ha1) b1l S860
  obtain ⟨fR, fdC, vR, hC⟩ := sq_spec nf fc1 c10 (c1a.trans ha1) c1l S860
  have a8 : val a ^ 2 ≤ 2 ^ (800 : ℤ) := by
    have := pow_le_pow_left₀ A0.le ha1 2
    refine this.trans (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_mul]; rfl
  have S802 : S ≤ 4 * 2 ^ (800 : ℤ) := by
    have x := pow_le_pow_left₀ b10 b1a 2
    have y := pow_le_pow_left₀ c10 c1a 2
    rw [hS]; linarith only [x, y, a8, two_zpow_pos (800 : ℤ)]
  have fin : ∀ z : ℝ, |z| ≤ 32 * S → |z| ≤ 2 ^ (1023 : ℤ) := fun z h => by
    have e : (128 : ℝ) * 2 ^ (800 : ℤ) = 2 ^ (807 : ℤ) := by
      rw [show (807 : ℤ) = 800 + 7 by norm_num, zpow_add₀ (by norm_num), mul_comm]; norm_num
    have : (2 : ℝ) ^ (807 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h, S802, e, this]
  have sq_le : ∀ {z : Binary64}, val (z * z) = Model.roundAt fmt (val z ^ 2) →
      |val z ^ 2 - val (z * z)| ≤ val z ^ 2 / 2 ^ 53 + S / 2 ^ 200 := fun {z} h => by
    have := round_err (val z ^ 2)
    rw [← h, abs_of_nonneg (sq_nonneg (val z)), u, zpow_neg, ← div_eq_inv_mul, abs_sub_comm] at this
    refine this.trans (add_le_add (by norm_num) ?_)
    have : η ≤ 2 ^ (-860 : ℤ) / 2 ^ 200 := by norm_num [η]
    exact this.trans (by gcongr)
  have hP := sq_le (z := a) vP
  have hQ := sq_le (z := b1) vQ
  have hR := sq_le (z := c1) vR
  have P0 : 0 ≤ val (a * a) := vP ▸ roundAt_nonneg (sq_nonneg _)
  have Q0 : 0 ≤ val (b1 * b1) := vQ ▸ roundAt_nonneg (sq_nonneg _)
  have R0 : 0 ≤ val (c1 * c1) := vR ▸ roundAt_nonneg (sq_nonneg _)
  have QP : val (b1 * b1) ≤ val (a * a) := by
    rw [vP, vQ]; exact Model.roundAt_mono fmt (pow_le_pow_left₀ b10 b1a 2)
  have RP : val (c1 * c1) ≤ val (a * a) := by
    rw [vP, vR]; exact Model.roundAt_mono fmt (pow_le_pow_left₀ c10 c1a 2)
  obtain ⟨A, hAd⟩ : ∃ A, A = a * a := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = b1 * b1 := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = c1 * c1 := ⟨_, rfl⟩
  obtain ⟨DA, hDA⟩ : ∃ D, D = sqErr nf a A := ⟨_, rfl⟩
  obtain ⟨DB, hDB⟩ : ∃ D, D = sqErr nf b1 B := ⟨_, rfl⟩
  obtain ⟨DC, hDC⟩ : ∃ D, D = sqErr nf c1 C := ⟨_, rfl⟩
  have eW : coreW nf a b c = ((A + B) + C) +
      ((((B - ((A + B) - A)) + (C - (((A + B) + C) - (A + B)))) + (DA + DB)) + DC) := by
    rw [hDA, hDB, hDC, hAd, hBd, hCd, hb1, hc1]; rfl
  rw [← hAd] at fP fdA hA hP P0 QP RP
  rw [← hBd] at fQ fdB hB hQ Q0 QP
  rw [← hCd] at fR fdC hC hR R0 RP
  rw [← hDA] at fdA hA
  rw [← hDB] at fdB hB
  rw [← hDC] at fdC hC
  have PS : val A ≤ 2 * S := by
    have := abs_le.1 hP
    linarith only [this.1, hS, sq_nonneg (val b1), sq_nonneg (val c1), sq_nonneg (val a), S0]
  have e2 : (16 : ℝ) * 2 ^ (800 : ℤ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (1000 : ℤ) = 800 + 200 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have P1000 : val A ≤ 2 ^ (1000 : ℤ) := by linarith only [PS, S802, e2]
  -- the two sums and their exact errors
  have f1 : Fin64 (A + B) := add_fin fP fQ (fin _ (by
    rw [abs_of_nonneg (by linarith only [P0, Q0])]; linarith only [PS, QP, S0]))
  have v1 := add_val f1
  have r1b : val (A + B) ≤ 4 * S := by
    have g : OnGrid (2 * val A) := by
      have h := onGrid_val fP
      obtain ⟨n, e, hn, hn', he⟩ := h
      exact ⟨n, e + 1, by rw [hn, zpow_add_one₀ (by norm_num)]; ring, hn', by omega⟩
    have : val (A + B) ≤ 2 * val A := by
      rw [v1, ← roundAt_of_onGrid g]
      exact Model.roundAt_mono fmt (by linarith only [QP])
    linarith only [this, PS]
  have r10 : 0 ≤ val (A + B) := v1 ▸ roundAt_nonneg (by linarith only [P0, Q0])
  have Pr1 : val A ≤ val (A + B) := by
    rw [v1]
    conv_lhs => rw [← roundAt_of_onGrid (onGrid_val fP)]
    exact Model.roundAt_mono fmt (by linarith only [Q0])
  obtain ⟨fe1, ve1⟩ := f2s fP fQ f1 v1 Q0 (.inl QP) P1000 (QP.trans P1000)
  have f2 : Fin64 (A + B + C) := add_fin f1 fR (fin _ (by
    rw [abs_of_nonneg (by linarith only [r10, R0])]; linarith only [r1b, RP, PS, S0]))
  have v2 := add_val f2
  have r1000 : val (A + B) ≤ 2 ^ (1000 : ℤ) := by linarith only [r1b, S802, e2, two_zpow_pos (800 : ℤ)]
  obtain ⟨fe2, ve2⟩ := f2s f1 fR f2 v2 R0 (.inl (RP.trans Pr1)) r1000 (RP.trans P1000)
  obtain ⟨E1, hE1⟩ : ∃ E, E = val (B - ((A + B) - A)) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E, E = val (C - (((A + B) + C) - (A + B))) := ⟨_, rfl⟩
  rw [← hE1] at ve1
  rw [← hE2] at ve2
  have er1 : val (A + B) = val A + val B - E1 := by linarith only [ve1]
  have er : val (A + B + C) = val A + val B + val C - E1 - E2 := by linarith only [ve2, er1]
  have hE1b : |E1| ≤ |val A + val B| / 2 ^ 53 + S / 2 ^ 200 := by
    obtain ⟨d, ed, hd⟩ := rnd_err (z := val A + val B) S860
    rw [← v1, er1] at ed
    rwa [show E1 = -d by linarith only [ed], abs_neg]
  have hE2b : |E2| ≤ |val A + val B - E1 + val C| / 2 ^ 53 + S / 2 ^ 200 := by
    obtain ⟨d, ed, hd⟩ := rnd_err (z := val (A + B) + val C) S860
    rw [← v2, er, er1] at ed
    rw [er1] at hd
    rwa [show E2 = -d by linarith only [ed], abs_neg]
  -- the rounded sums of the errors
  have Sh : S / 2 ^ 50 ≤ S := div_le_self S0.le (by norm_num)
  have errb : ∀ {p s2 D : ℝ}, |D - (s2 - p)| ≤ s2 / 2 ^ 105 + S / 2 ^ 199 →
      |s2 - p| ≤ s2 / 2 ^ 53 + S / 2 ^ 200 → 0 ≤ s2 → s2 ≤ S → |D| ≤ S := by
    intro p s2 D h1 h2 h3 h4
    have := abs_add_le (D - (s2 - p)) (s2 - p)
    rw [sub_add_cancel] at this
    linarith only [this, h1, h2, h3, h4, S0]
  have aS : val a ^ 2 ≤ S := by rw [hS]; linarith only [sq_nonneg (val b1), sq_nonneg (val c1)]
  have bS : val b1 ^ 2 ≤ S := by rw [hS]; linarith only [sq_nonneg (val a), sq_nonneg (val c1)]
  have cS : val c1 ^ 2 ≤ S := by rw [hS]; linarith only [sq_nonneg (val b1), sq_nonneg (val a)]
  have mA : |val DA| ≤ S := errb hA hP (sq_nonneg _) aS
  have mB : |val DB| ≤ S := errb hB hQ (sq_nonneg _) bS
  have mC : |val DC| ≤ S := errb hC hR (sq_nonneg _) cS
  have mE1 : |E1| ≤ S := by
    have : |val A + val B| ≤ 4 * S := by
      rw [abs_of_nonneg (by linarith only [P0, Q0])]; linarith only [QP, PS]
    linarith only [hE1b, this, S0]
  have mE2 : |E2| ≤ S := by
    have : |val A + val B - E1 + val C| ≤ 8 * S := by
      rw [← er1, abs_of_nonneg (by linarith only [r10, R0])]; linarith only [r1b, RP, PS, S0]
    linarith only [hE2b, this, S0]
  have rnd : ∀ z : ℝ, |z| ≤ 6 * S → ∃ d, Model.roundAt fmt z = z + d ∧
      |d| ≤ |z| / 2 ^ 53 + S / 2 ^ 200 ∧ |z + d| ≤ 7 * S := fun z hz => by
    obtain ⟨d, ed, hd⟩ := rnd_err (z := z) S860
    refine ⟨d, ed, hd, ?_⟩
    have := abs_add_le z d
    linarith only [this, hd, hz, S0]
  have g3 : Fin64 ((B - ((A + B) - A)) + (C - (((A + B) + C) - (A + B)))) := add_fin fe1 fe2 (fin _ (by
    rw [← hE1, ← hE2]
    have := abs_add_le E1 E2
    linarith only [this, mE1, mE2, S0]))
  have w3 := add_val g3
  rw [← hE1, ← hE2] at w3
  obtain ⟨d1, q1, hd1, b1'⟩ := rnd (E1 + E2) (by
    have := abs_add_le E1 E2; linarith only [this, mE1, mE2, S0])
  have g4 : Fin64 (DA + DB) := add_fin fdA fdB (fin _ (by
    have := abs_add_le (val DA) (val DB); linarith only [this, mA, mB, S0]))
  have w4 := add_val g4
  obtain ⟨d2, q2, hd2, b2'⟩ := rnd (val DA + val DB) (by
    have := abs_add_le (val DA) (val DB); linarith only [this, mA, mB, S0])
  rw [q1] at w3
  rw [q2] at w4
  have m12 : |E1 + E2 + d1| ≤ 3 * S ∧ |val DA + val DB + d2| ≤ 3 * S := by
    constructor
    · have x := abs_add_le E1 E2
      have y := abs_add_le (E1 + E2) d1
      linarith only [x, y, hd1, mE1, mE2, S0]
    · have x := abs_add_le (val DA) (val DB)
      have y := abs_add_le (val DA + val DB) d2
      linarith only [x, y, hd2, mA, mB, S0]
  have s34 : |E1 + E2 + d1 + (val DA + val DB + d2)| ≤ 6 * S := by
    have := abs_add_le (E1 + E2 + d1) (val DA + val DB + d2)
    linarith only [this, m12.1, m12.2]
  have g5 := add_fin g3 g4 (fin _ (by rw [w3, w4]; linarith only [s34, S0]))
  have w5 := add_val g5
  rw [w3, w4] at w5
  obtain ⟨d3, q3, hd3, -⟩ := rnd _ s34
  rw [q3] at w5
  have m5 : |E1 + E2 + d1 + (val DA + val DB + d2) + d3 + val DC| ≤ 8 * S := by
    have x := abs_add_le (E1 + E2 + d1 + (val DA + val DB + d2) + d3) (val DC)
    have y := abs_add_le (E1 + E2 + d1 + (val DA + val DB + d2)) d3
    linarith only [x, y, hd3, s34, mC, S0]
  have g6 := add_fin g5 fdC (fin _ (by rw [w5]; exact m5.trans (by linarith only [S0])))
  have w6 := add_val g6
  rw [w5] at w6
  obtain ⟨d4, q4, hd4⟩ := rnd_err (z := E1 + E2 + d1 + (val DA + val DB + d2) + d3 + val DC) S860
  rw [q4] at w6
  have fw : Fin64 (coreW nf a b c) := by
    rw [eW]
    refine add_fin f2 g6 (fin _ (by
      rw [w6, er]
      have e : val A + val B + val C - E1 - E2 = val (A + B + C) := er.symm
      rw [e]
      have x := abs_add_le (val (A + B + C))
        (E1 + E2 + d1 + (val DA + val DB + d2) + d3 + val DC + d4)
      have y := abs_add_le (E1 + E2 + d1 + (val DA + val DB + d2) + d3 + val DC) d4
      have z : |val (A + B + C)| ≤ 8 * S := by
        rw [er]
        have h1 := abs_le.1 mE1
        have h2 := abs_le.1 mE2
        rw [abs_le]
        constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, PS, QP, RP, P0, Q0, R0, S0]
      linarith only [x, y, z, m5, hd4, S0]))
  have vw : val (coreW nf a b c) = Model.roundAt fmt (val A + val B + val C - E1 - E2 +
      (E1 + E2 + d1 + (val DA + val DB + d2) + d3 + val DC + d4)) := by
    rw [eW] at fw ⊢
    rw [add_val fw, w6, er]
  refine ⟨_, fw, vw, ?_⟩
  have main := err_sum (a2 := val a ^ 2) (b2 := val b1 ^ 2) (c2 := val c1 ^ 2) (S := S)
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hS hP hQ hR hA hB hC hE1b hE2b hd1 hd2 hd3 hd4
  have b1e' := abs_le.1 b1e
  have c1e' := abs_le.1 c1e
  have T0 := sq_nonneg (val a)
  have St : val a ^ 2 + val b ^ 2 + val c ^ 2 - val a ^ 2 / 2 ^ 117 ≤ S ∧
      S ≤ val a ^ 2 + val b ^ 2 + val c ^ 2 + val a ^ 2 / 2 ^ 117 := by
    constructor <;> linarith only [hS, b1e'.1, b1e'.2, c1e'.1, c1e'.2]
  have m := abs_le.1 main
  have y := sq_nonneg (val b)
  have w := sq_nonneg (val c)
  rw [abs_le]
  constructor <;> linarith only [m.1, m.2, St.1, St.2, T0, y, w]

/-- **The scaled path**: finite `0 ≤ b, c ≤ a ≠ 0`, as words of magnitudes. -/
private theorem scaled_spec (nf : Bool) {x y z : Binary64} (hx : Fin64 x) (hy : Fin64 y) (hz : Fin64 z)
    (hyx : (wAbs y).toNat ≤ (wAbs x).toNat) (hzx : (wAbs z).toNat ≤ (wAbs x).toNat)
    (h0x : 0 < (wAbs x).toNat) :
    let r := scaledF nf (wAbs x) (wAbs y) (wAbs z)
    let h := norm3 (val x) (val y) (val z)
    (Fin64 r ∧ |val r - h| ≤ ulp h) ∨
      (r = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧ (Model.posMaxFinite fmt).toReal < h + ulp h) := by
  intro r h
  obtain ⟨eA, fa, va⟩ := wAbs_val hx
  obtain ⟨eB, fb, vb⟩ := wAbs_val hy
  obtain ⟨eC, fc, vc⟩ := wAbs_val hz
  obtain ⟨A, hA⟩ : ∃ A, A = |val x| := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = |val y| := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = |val z| := ⟨_, rfl⟩
  have BA : B ≤ A := by rw [hA, hB, eA, eB]; exact wordVal_le hyx
  have CA : C ≤ A := by rw [hA, hC, eA, eC]; exact wordVal_le hzx
  have B0 : 0 ≤ B := hB ▸ abs_nonneg _
  have C0 : 0 ≤ C := hC ▸ abs_nonneg _
  have A0 : 0 < A := by
    have : wordVal 0 < wordVal (wAbs x).toNat := wordVal_lt h0x
    have z0 : wordVal 0 = 0 := by unfold wordVal; norm_num
    rw [z0, ← eA, ← hA] at this; exact this
  have gA : OnGrid A := hA ▸ va ▸ onGrid_val fa
  have xf : (wAbs x).toNat < 0x7ff0000000000000 := (Mathri.Hypot.F64.fin_iff_wAbs x).1 hx
  obtain ⟨m, hm, fK, vK, fKi, vKi, A400, A400', Abig⟩ := scale_choice (wAbs x) h0x xf
  rw [← eA, ← hA] at A400 A400'
  have pm := two_zpow_pos m
  have mono : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun h => zpow_le_zpow_right₀ (by norm_num) h
  obtain ⟨B', fbq, vbq, gB', B'0, B'B, hB'⟩ :=
    clamp_spec (x := x) (y := y) hy xf hm Abig hB.symm hA.symm eA eB
  obtain ⟨C', fcq, vcq, gC', C'0, C'C, hC'⟩ :=
    clamp_spec (x := x) (y := z) hz xf hm Abig hC.symm hA.symm eA eC
  have gA' : OnGrid (A * 2 ^ m) := by
    rcases hm with rfl | rfl | rfl
    · exact onGrid_scale_up gA (by norm_num)
    · rwa [zpow_zero, mul_one]
    refine onGrid_scale_down gA (k := 300) ?_ (by norm_num)
    rw [abs_of_pos A0, hA, eA]; exact Abig rfl
  have B'A : B' * 2 ^ m ≤ A * 2 ^ m := mul_le_mul_of_nonneg_right (B'B.trans BA) pm.le
  have C'A : C' * 2 ^ m ≤ A * 2 ^ m := mul_le_mul_of_nonneg_right (C'C.trans CA) pm.le
  have B'0m : 0 ≤ B' * 2 ^ m := mul_nonneg B'0 pm.le
  have C'0m : 0 ≤ C' * 2 ^ m := mul_nonneg C'0 pm.le
  have A1000 : A * 2 ^ m ≤ 2 ^ (1000 : ℤ) := A400'.trans (mono (by norm_num))
  have va' : val (ExecFloat.Binary.ofNatBits (wAbs x).toNat : Binary64) = A := hA ▸ va
  obtain ⟨fas, vas⟩ := scale_exact fa fK vK (va' ▸ gA') (by
    rw [va', abs_of_nonneg (B'0m.trans B'A)]; exact A1000)
  obtain ⟨fbs, vbs⟩ := scale_exact fbq fK vK (vbq ▸ gB') (by
    rw [vbq, abs_of_nonneg B'0m]; exact B'A.trans A1000)
  obtain ⟨fcs, vcs⟩ := scale_exact fcq fK vK (vcq ▸ gC') (by
    rw [vcq, abs_of_nonneg C'0m]; exact C'A.trans A1000)
  rw [va'] at vas
  rw [vbq] at vbs
  rw [vcq] at vcs
  have ta : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (wAbs x).toNat *
      ExecFloat.Binary.ofNatBits (kW (wAbs x)).toNat : Binary64) < 2 ^ 63 := by
    by_contra c
    have := (val_word_sign _ fas).2.1 (not_lt.1 c)
    rw [vas] at this
    exact absurd this (not_le.2 (mul_pos A0 pm))
  obtain ⟨v, fw, vw, hv⟩ := core_spec nf fas fbs fcs (vas ▸ A400) (vas ▸ A400') ta
    (vbs ▸ B'0m) (by rw [vas, vbs]; exact B'A) (vcs ▸ C'0m) (by rw [vas, vcs]; exact C'A)
  rw [vas, vbs, vcs] at hv
  -- the true radicand, scaled
  have eS : val x ^ 2 + val y ^ 2 + val z ^ 2 = A ^ 2 + B ^ 2 + C ^ 2 := by
    rw [hA, hB, hC, sq_abs, sq_abs, sq_abs]
  have S0 : 0 < A ^ 2 + B ^ 2 + C ^ 2 := by
    have := pow_pos A0 2
    linarith only [this, sq_nonneg B, sq_nonneg C]
  have eh : h = Real.sqrt (A ^ 2 + B ^ 2 + C ^ 2) := by
    change norm3 _ _ _ = _
    rw [norm3, eS]
  have h0 : 0 < h := eh ▸ Real.sqrt_pos.2 S0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (A * 2 ^ m) ^ 2 + (B * 2 ^ m) ^ 2 + (C * 2 ^ m) ^ 2 := ⟨_, rfl⟩
  have eY : Y = (A ^ 2 + B ^ 2 + C ^ 2) * (2 ^ m) ^ 2 := by rw [hY]; ring
  have Y0 : 0 < Y := eY ▸ mul_pos S0 (pow_pos pm 2)
  have sY : Real.sqrt Y = h * 2 ^ m := by
    rw [eY, Real.sqrt_mul S0.le, Real.sqrt_sq pm.le, eh]
  have Ad := pow_pos (mul_pos A0 pm) 2
  have clampb : ∀ D D' : ℝ, 0 ≤ D → (D' = D ∨ D' = 0 ∧ D ≤ A / 2 ^ 59) →
      0 ≤ (D * 2 ^ m) ^ 2 - (D' * 2 ^ m) ^ 2 ∧
        (D * 2 ^ m) ^ 2 - (D' * 2 ^ m) ^ 2 ≤ (A * 2 ^ m) ^ 2 / 2 ^ 118 := by
    intro D D' D0 h
    rcases h with rfl | ⟨e, small⟩
    · rw [sub_self]; exact ⟨le_rfl, by positivity⟩
    rw [e, zero_mul, zero_pow two_ne_zero, sub_zero]
    refine ⟨sq_nonneg _, ?_⟩
    have := pow_le_pow_left₀ (mul_nonneg D0 pm.le) (mul_le_mul_of_nonneg_right small pm.le) 2
    exact this.trans_eq (by ring)
  have kb := clampb B B' B0 hB'
  have kc := clampb C C' C0 hC'
  have AY : (A * 2 ^ m) ^ 2 ≤ Y := by
    rw [hY]; linarith only [sq_nonneg (B * 2 ^ m), sq_nonneg (C * 2 ^ m)]
  have hvS : |v - Y| ≤ Y / 2 ^ 100 := by
    have b := abs_le.1 hv
    rw [abs_le, hY]
    constructor <;> linarith only [b.1, b.2, kb.1, kb.2, kc.1, kc.2, Ad,
      sq_nonneg (B' * 2 ^ m), sq_nonneg (C' * 2 ^ m), sq_nonneg (B * 2 ^ m), sq_nonneg (C * 2 ^ m)]
  have Y902 : (2 : ℝ) ^ (-902 : ℤ) ≤ Y := by
    have := pow_le_pow_left₀ (two_zpow_pos _).le A400 2
    refine le_trans ?_ (this.trans AY)
    rw [← zpow_natCast, ← zpow_mul]; exact mono (by norm_num)
  obtain ⟨fr, vsq, -, hz1⟩ := faithful_sqrt fw vw hvS Y902
  have hZ0 : ∃ Z, Z = coreF nf (ExecFloat.Binary.ofNatBits (wAbs x).toNat *
      ExecFloat.Binary.ofNatBits (kW (wAbs x)).toNat)
    (ExecFloat.Binary.ofNatBits (bW (wAbs x) (wAbs y)).toNat *
      ExecFloat.Binary.ofNatBits (kW (wAbs x)).toNat)
    (ExecFloat.Binary.ofNatBits (bW (wAbs x) (wAbs z)).toNat *
      ExecFloat.Binary.ofNatBits (kW (wAbs x)).toNat) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ := hZ0
  have fZ : Fin64 Z := hZ ▸ fr
  have hzY : |val Z - h * 2 ^ m| ≤ ulp (h * 2 ^ m) := by rw [← sY, hZ]; exact hz1
  have powle : ∀ e : ℤ, -511 ≤ e → e ≤ 1000 → (2 : ℝ) ^ e ≤ h * 2 ^ m → (2 : ℝ) ^ e ≤ val Z := by
    intro e he he' hle
    rw [hZ]
    exact pow_le_sqrt vw hvS vsq he he' (sY ▸ hle) Y0
  have hm470 : (2 : ℝ) ^ (-451 : ℤ) ≤ h * 2 ^ m := by
    rw [← sY]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ Y902)
    rw [← zpow_natCast, ← zpow_mul]; exact mono (by norm_num)
  have Z470 : (2 : ℝ) ^ (-470 : ℤ) ≤ val Z :=
    powle _ (by norm_num) (by norm_num) ((mono (by norm_num)).trans hm470)
  have res : r = Z * ExecFloat.Binary.ofNatBits (kiW (wAbs x)).toNat := by rw [hZ]; rfl
  rw [res]
  rcases scale_back fZ fKi vKi h0 Z470 (by omega) (by omega) ((mono (by norm_num)).trans hm470) hzY (by
    intro hp
    rcases hm with rfl | rfl | rfl
    · exact powle _ (by norm_num) (by norm_num) hp
    · exact (mono (by norm_num)).trans Z470
    · exact (mono (by norm_num)).trans Z470) with ⟨f, -, e⟩ | ⟨e, -, big⟩
  · exact .inl ⟨f, e⟩
  · exact .inr ⟨e, big⟩

/-- **The function of the three words, finite**: `a` the largest, `b` and `c` the others. -/
private theorem sorted_spec (nf : Bool) {x y z : Binary64} (hx : Fin64 x) (hy : Fin64 y) (hz : Fin64 z)
    (hyx : (wAbs y).toNat ≤ (wAbs x).toNat) (hzx : (wAbs z).toNat ≤ (wAbs x).toNat) :
    let r := if decide ((wAbs x - 0x2d30000000000000#64).toNat < (0x2580000000000000#64).toNat) then
        coreF nf (ExecFloat.Binary.ofNatBits (wAbs x).toNat) (ExecFloat.Binary.ofNatBits (wAbs y).toNat)
          (ExecFloat.Binary.ofNatBits (wAbs z).toNat)
      else edgeF nf (wAbs x) (wAbs y) (wAbs z)
    let h := norm3 (val x) (val y) (val z)
    (Fin64 r ∧ |val r - h| ≤ ulp h) ∨
      (r = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧ (Model.posMaxFinite fmt).toReal < h + ulp h) := by
  intro r h
  have xf : (wAbs x).toNat < 0x7ff0000000000000 := (Mathri.Hypot.F64.fin_iff_wAbs x).1 hx
  have test : (wAbs x - 0x2d30000000000000#64).toNat < (0x2580000000000000#64).toNat ↔
      0x2d30000000000000 ≤ (wAbs x).toNat ∧ (wAbs x).toNat < 0x52b0000000000000 := by
    rw [BitVec.toNat_sub, show (0x2d30000000000000#64).toNat = 0x2d30000000000000 from rfl,
      show (0x2580000000000000#64).toNat = 0x2580000000000000 from rfl]
    omega
  by_cases hr : 0x2d30000000000000 ≤ (wAbs x).toNat ∧ (wAbs x).toNat < 0x52b0000000000000
  · have e : r = coreF nf (ExecFloat.Binary.ofNatBits (wAbs x).toNat)
        (ExecFloat.Binary.ofNatBits (wAbs y).toNat) (ExecFloat.Binary.ofNatBits (wAbs z).toNat) := by
      change (if _ then _ else _) = _
      rw [ite_eq_left (decide_eq_true (test.2 hr))]
    obtain ⟨eA, fa, va⟩ := wAbs_val hx
    obtain ⟨eB, fb, vb⟩ := wAbs_val hy
    obtain ⟨eC, fc, vc⟩ := wAbs_val hz
    have mono : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun h => zpow_le_zpow_right₀ (by norm_num) h
    have lo : (2 : ℝ) ^ (-300 : ℤ) ≤ |val x| := by rw [eA, ← w300lo]; exact wordVal_le hr.1
    have hi : |val x| ≤ 2 ^ (300 : ℤ) := by rw [eA, ← w300hi]; exact wordVal_le hr.2.le
    have ta : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (wAbs x).toNat : Binary64) < 2 ^ 63 := by
      rw [toNatBits_ofNatBits64 _ (wAbs x).isLt]; omega
    obtain ⟨v, fw, vw, hv⟩ := core_spec nf fa fb fc (va ▸ (mono (by norm_num)).trans lo)
      (va ▸ hi.trans (mono (by norm_num))) ta (vb ▸ abs_nonneg _)
      (by rw [va, vb, eA, eB]; exact wordVal_le hyx) (vc ▸ abs_nonneg _)
      (by rw [va, vc, eA, eC]; exact wordVal_le hzx)
    rw [va, vb, vc, sq_abs, sq_abs, sq_abs] at hv
    have x600 : (2 : ℝ) ^ (-600 : ℤ) ≤ val x ^ 2 := by
      have := pow_le_pow_left₀ (two_zpow_pos _).le lo 2
      rw [sq_abs] at this
      refine le_trans (le_of_eq ?_) this
      rw [← zpow_natCast, ← zpow_mul]; rfl
    have N : (2 : ℝ) ^ (-902 : ℤ) ≤ val x ^ 2 + val y ^ 2 + val z ^ 2 := by
      have := mono (show (-902 : ℤ) ≤ -600 by norm_num)
      linarith only [this, x600, sq_nonneg (val y), sq_nonneg (val z)]
    have N0 := (two_zpow_pos (-902 : ℤ)).trans_le N
    have hv' : |v - (val x ^ 2 + val y ^ 2 + val z ^ 2)| ≤ (val x ^ 2 + val y ^ 2 + val z ^ 2) / 2 ^ 100 :=
      hv.trans (by linarith only [N0])
    obtain ⟨f, -, -, b⟩ := faithful_sqrt fw vw hv' N
    rw [e]; exact .inl ⟨f, b⟩
  · have e : r = edgeF nf (wAbs x) (wAbs y) (wAbs z) := by
      change (if _ then _ else _) = _
      rw [ite_eq_right (fun c => hr (test.1 (of_decide_eq_true c)))]
    have w7 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
    by_cases h0 : (wAbs x).toNat = 0
    · have zw : ∀ w : Binary64, Fin64 w → (wAbs w).toNat = 0 → val w = 0 := fun w hw c => by
        have := (wAbs_val hw).1
        rw [c] at this
        have z0 : wordVal 0 = 0 := by unfold wordVal; norm_num
        exact abs_eq_zero.1 (this.trans z0)
      have hx0 := zw x hx h0
      have hy0 := zw y hy (by omega)
      have hz0 : val z = 0 := zw z hz (by omega)
      have w0 : wAbs x = 0#64 := BitVec.eq_of_toNat_eq h0
      have e0 : edgeF nf (wAbs x) (wAbs y) (wAbs z) = ExecFloat.Binary.ofNatBits (0#64).toNat := by
        unfold edgeF
        simp only [decide_eq_true_eq, w7]
        rw [ite_eq_left xf, ite_eq_left w0]
      have z := zero64_spec
      have z' : val (ExecFloat.Binary.ofNatBits (0#64).toNat : Binary64) = 0 := z.2
      have hh : h = 0 := by
        change norm3 _ _ _ = _
        rw [norm3, hx0, hy0, hz0]; norm_num
      rw [e, e0, z', hh, sub_self, abs_zero]
      obtain ⟨c, -, huc, -, -⟩ := ulp_spec (0 : ℝ)
      exact .inl ⟨z.1, by rw [huc]; exact (two_zpow_pos c).le⟩
    · have w0 : wAbs x ≠ 0#64 := fun c => h0 (by rw [c]; rfl)
      have e1 : edgeF nf (wAbs x) (wAbs y) (wAbs z) = scaledF nf (wAbs x) (wAbs y) (wAbs z) := by
        unfold edgeF
        simp only [decide_eq_true_eq, w7]
        rw [ite_eq_left xf, ite_eq_right w0]
      rw [e, e1]; exact scaled_spec nf hx hy hz hyx hzx (Nat.pos_of_ne_zero h0)

private theorem norm3_perm (a b c : ℝ) :
    norm3 b a c = norm3 a b c ∧ norm3 c a b = norm3 a b c ∧ norm3 c b a = norm3 a b c ∧
      norm3 a c b = norm3 a b c ∧ norm3 b c a = norm3 a b c := by
  unfold norm3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ring

/-- **The finite inputs**: the selects sort the words. -/
private theorem fin_spec (nf : Bool) {x y z : Binary64} (hx : Fin64 x) (hy : Fin64 y) (hz : Fin64 z) :
    let h := norm3 (val x) (val y) (val z)
    (Fin64 (hypF nf x y z) ∧ |val (hypF nf x y z) - h| ≤ ulp h) ∨
      (hypF nf x y z = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
        (Model.posMaxFinite fmt).toReal < h + ulp h) := by
  intro h
  obtain ⟨p1, p2, p3, p4, p5⟩ := norm3_perm (val x) (val y) (val z)
  unfold hypF hypW maxB minB
  simp only [decide_eq_true_eq]
  by_cases hxy : (wAbs x).toNat < (wAbs y).toNat
  · simp only [ite_eq_left hxy]
    by_cases h2 : (wAbs y).toNat < (wAbs z).toNat
    · simp only [ite_eq_left h2]
      have := sorted_spec nf hz hx hy (by omega) (by omega)
      simp only [decide_eq_true_eq] at this
      rw [p2] at this; exact this
    · simp only [ite_eq_right h2]
      have := sorted_spec nf hy hx hz (by omega) (by omega)
      simp only [decide_eq_true_eq] at this
      rw [p1] at this; exact this
  · simp only [ite_eq_right hxy]
    by_cases h2 : (wAbs x).toNat < (wAbs z).toNat
    · simp only [ite_eq_left h2]
      have := sorted_spec nf hz hy hx (by omega) (by omega)
      simp only [decide_eq_true_eq] at this
      rw [p3] at this; exact this
    · simp only [ite_eq_right h2]
      have := sorted_spec nf hx hy hz (by omega) (by omega)
      simp only [decide_eq_true_eq] at this
      exact this

set_option maxRecDepth 8000 in
/-- **`hypot3` in binary64**, with FMA and without: within one ulp. -/
theorem hypF_spec (nf : Bool) : Spec64 (hypF nf) 0 := by
  have w7 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  have max_eq : Mathri.F64.max64 = (Model.posMaxFinite fmt).toReal := by
    rw [Mathri.F64.max64_def, posMax_eq]; norm_num
  have fin := Mathri.Hypot.F64.fin_iff_wAbs
  have infw : ∀ x : Binary64, IsInf64 x → (wAbs x).toNat = 0x7ff0000000000000 := by
    rintro x (rfl | rfl) <;> decide
  have winf : ∀ x : Binary64, (wAbs x).toNat = 0x7ff0000000000000 → IsInf64 x := by
    intro x h
    rw [show (wAbs x).toNat = _ from word64_abs_toNat x] at h
    have hw := toNatBits_lt64 x
    have : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by omega
    rcases this with h1 | h1
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl
  have nanw : ∀ x : Binary64, ExecFloat.Binary.isNaN x = true → 0x7ff0000000000000 < (wAbs x).toNat := by
    intro x h
    have hf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) h
      exact Bool.false_ne_true (this.symm.trans hf)
    rw [fin] at hf
    refine lt_of_le_of_ne (not_lt.1 hf) (fun e => ?_)
    rcases winf x e.symm with rfl | rfl <;> exact absurd h (by decide)
  -- the largest word, when one input is not finite
  have special : ∀ x y z : Binary64, ¬ (Fin64 x ∧ Fin64 y ∧ Fin64 z) →
      ((IsInf64 x ∨ IsInf64 y ∨ IsInf64 z) → hypF nf x y z = inf64) ∧
      (¬ (IsInf64 x ∨ IsInf64 y ∨ IsInf64 z) → ExecFloat.Binary.isNaN (hypF nf x y z) = true) := by
    intro x y z hn
    have big : 0x7ff0000000000000 ≤ (wAbs x).toNat ∨ 0x7ff0000000000000 ≤ (wAbs y).toNat ∨
        0x7ff0000000000000 ≤ (wAbs z).toNat := by
      rw [fin, fin, fin] at hn; omega
    have lt63 : ∀ w : Binary64, (wAbs w).toNat < 2 ^ 63 := fun w => by
      rw [show (wAbs w).toNat = _ from word64_abs_toNat w]; exact Nat.mod_lt _ (by norm_num)
    have hx := lt63 x
    have hy := lt63 y
    have hz := lt63 z
    obtain ⟨wa, wb, wc, e, ha, perm⟩ : ∃ wa wb wc : BitVec 64, hypF nf x y z = edgeF nf wa wb wc ∧
        0x7ff0000000000000 ≤ wa.toNat ∧
        ((wa = wAbs x ∨ wb = wAbs x ∨ wc = wAbs x) ∧ (wa = wAbs y ∨ wb = wAbs y ∨ wc = wAbs y) ∧
          (wa = wAbs z ∨ wb = wAbs z ∨ wc = wAbs z) ∧ (wa = wAbs x ∨ wa = wAbs y ∨ wa = wAbs z) ∧
          (wb = wAbs x ∨ wb = wAbs y ∨ wb = wAbs z) ∧ (wc = wAbs x ∨ wc = wAbs y ∨ wc = wAbs z)) := by
      have out : ∀ a : BitVec 64, a.toNat < 2 ^ 63 → 0x7ff0000000000000 ≤ a.toNat →
          ¬ (a - 0x2d30000000000000#64).toNat < (0x2580000000000000#64).toNat := by
        intro a h1 h2
        rw [BitVec.toNat_sub, show (0x2d30000000000000#64).toNat = 0x2d30000000000000 from rfl,
          show (0x2580000000000000#64).toNat = 0x2580000000000000 from rfl]
        omega
      unfold hypF hypW maxB minB
      simp only [decide_eq_true_eq]
      by_cases hxy : (wAbs x).toNat < (wAbs y).toNat
      · simp only [ite_eq_left hxy]
        by_cases h2 : (wAbs y).toNat < (wAbs z).toNat
        · simp only [ite_eq_left h2]
          have ha : 0x7ff0000000000000 ≤ (wAbs z).toNat := by omega
          rw [ite_eq_right (out _ hz ha)]
          exact ⟨_, _, _, rfl, ha, by simp⟩
        · simp only [ite_eq_right h2]
          have ha : 0x7ff0000000000000 ≤ (wAbs y).toNat := by omega
          rw [ite_eq_right (out _ hy ha)]
          exact ⟨_, _, _, rfl, ha, by simp⟩
      · simp only [ite_eq_right hxy]
        by_cases h2 : (wAbs x).toNat < (wAbs z).toNat
        · simp only [ite_eq_left h2]
          have ha : 0x7ff0000000000000 ≤ (wAbs z).toNat := by omega
          rw [ite_eq_right (out _ hz ha)]
          exact ⟨_, _, _, rfl, ha, by simp⟩
        · simp only [ite_eq_right h2]
          have ha : 0x7ff0000000000000 ≤ (wAbs x).toNat := by omega
          rw [ite_eq_right (out _ hx ha)]
          exact ⟨_, _, _, rfl, ha, by simp⟩
    obtain ⟨px, py, pz, qa, qb, qc⟩ := perm
    have isinf : ∀ w : BitVec 64, (w = wAbs x ∨ w = wAbs y ∨ w = wAbs z) →
        w = 0x7ff0000000000000#64 → IsInf64 x ∨ IsInf64 y ∨ IsInf64 z := by
      intro w h c
      have t := congrArg BitVec.toNat c
      rw [w7] at t
      rcases h with rfl | rfl | rfl
      exacts [.inl (winf _ t), .inr (.inl (winf _ t)), .inr (.inr (winf _ t))]
    rw [e]
    unfold edgeF
    simp only [decide_eq_true_eq, w7]
    rw [ite_eq_right (not_lt.2 ha)]
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · split_ifs with c1 c2 c3
      any_goals rfl
      have : ∀ w : BitVec 64, w.toNat = 0x7ff0000000000000 → (wa = w ∨ wb = w ∨ wc = w) → False := by
        intro w t h
        have : w = 0x7ff0000000000000#64 := BitVec.eq_of_toNat_eq t
        rcases h with h | h | h
        exacts [c1 (h.trans this), c2 (h.trans this), c3 (h.trans this)]
      rcases hi with h | h | h
      exacts [(this _ (infw x h) px).elim, (this _ (infw y h) py).elim, (this _ (infw z h) pz).elim]
    · rw [ite_eq_right (fun c => hi (isinf _ qa c)), ite_eq_right (fun c => hi (isinf _ qb c)),
        ite_eq_right (fun c => hi (isinf _ qc c))]
      decide
  have nfi : ∀ x : Binary64, IsInf64 x → ¬ Fin64 x := by
    rintro x (rfl | rfl) <;> decide
  have nfn : ∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ¬ Fin64 x := by
    intro x h hf
    have := nanw x h
    have := (fin x).1 hf
    omega
  refine ⟨fun x y z hx hy hz => ?_, fun x y z h => ?_, fun x y z hn hi => ?_,
    fun x y z hx hy hz x0 y0 z0 => ?_⟩
  · have := fin_spec nf hx hy hz
    dsimp only at this
    rw [zpow_zero, one_mul, max_eq]
    exact this
  · refine (special x y z ?_).1 h
    rintro ⟨fx, fy, fz⟩
    rcases h with h | h | h
    exacts [nfi x h fx, nfi y h fy, nfi z h fz]
  · refine (special x y z ?_).2 hi
    rintro ⟨fx, fy, fz⟩
    rcases hn with h | h | h
    exacts [nfn x h fx, nfn y h fy, nfn z h fz]
  · have zw : ∀ w : Binary64, Fin64 w → val w = 0 → wAbs w = 0#64 := fun w hw c => by
      have := (wAbs_val hw).1
      rw [c, abs_zero] at this
      have w0 : wordVal 0 = 0 := by unfold wordVal; norm_num
      refine BitVec.eq_of_toNat_eq ?_
      rcases Nat.eq_zero_or_pos (wAbs w).toNat with h | h
      · exact h
      · have := wordVal_lt h
        rw [w0] at this
        linarith only [this, ‹0 = wordVal (wAbs w).toNat›]
    unfold hypF
    rw [zw x hx x0, zw y hy y0, zw z hz z0]
    cases nf <;> decide +kernel

end Mathri.Special.Hypot3.F64
