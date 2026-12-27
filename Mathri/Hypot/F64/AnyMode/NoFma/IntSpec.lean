/-
`rootF` (`Mathri.Hypot.F64.AnyMode.NoFma.IntFn`) encloses the square root (`rootF_enclX`), and so do the
ends of a far smaller operand (`far_enclX`): the facts are about natural numbers and the words of the
result.
-/
module

public import Mathri.Hypot.F64.AnyMode.NoFma.IntFn
public import Mathri.F64.Directed
public import Mathri.F64.Interval
import Mathri.F64.EndsX
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.NoFma

open Mathri.F64 FloatLib.Floats

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

/-! ## Words -/

/-- The value of the word `(e-1)·2^52 + q`: `q` units of the exponent `e`. -/
theorem wordVal_eq {e q : ℕ} (he : 1 ≤ e) (hq : q ≤ 2 ^ 53) (h : 2 ^ 52 ≤ q ∨ e = 1) :
    wordVal ((e - 1) * 2 ^ 52 + q) = (q : ℝ) * 2 ^ ((e : ℤ) - 1075) := by
  unfold wordVal wordAbs
  split_ifs with hs
  · obtain rfl : e = 1 := by omega
    norm_num
  rcases Nat.lt_or_ge q (2 ^ 53) with hlt | hge
  · have h52 : 2 ^ 52 ≤ q := by
      rcases h with h | h
      · exact h
      · subst h; omega
    have a : ((e - 1) * 2 ^ 52 + q) % 2 ^ 52 = q - 2 ^ 52 := by omega
    have b : ((e - 1) * 2 ^ 52 + q) / 2 ^ 52 = e := by omega
    rw [a, b, show 2 ^ 52 + (q - 2 ^ 52) = q by omega]
  · have a : ((e - 1) * 2 ^ 52 + q) % 2 ^ 52 = 0 := by omega
    have b : ((e - 1) * 2 ^ 52 + q) / 2 ^ 52 = e + 1 := by omega
    obtain rfl : q = 2 ^ 53 := by omega
    rw [a, b, add_zero, show ((e + 1 : ℕ) : ℤ) - 1075 = ((e : ℤ) - 1075) + 1 by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_one]
    push_cast
    ring

/-- **The enclosure by a word and the next one**: `v` is the value of the word `c`, or strictly
between it and that of the next. -/
theorem enclX_word {c i : ℕ} (hc : c < 0x7ff0000000000000) (hi : i ≤ 1) {v : ℝ}
    (h0 : i = 0 → v = wordVal c)
    (h1 : i = 1 → 0 < c ∧ wordVal c < v ∧ (c + 1 < 0x7ff0000000000000 → v < wordVal (c + 1))) :
    EnclX (ExecFloat.Binary.ofNatBits c) (ExecFloat.Binary.ofNatBits (c + i)) v := by
  have fc : Fin64 (ExecFloat.Binary.ofNatBits c : Binary64) := fin_of_word hc
  have bc := bits_lt64 c (by omega)
  have vc : val (ExecFloat.Binary.ofNatBits c : Binary64) = wordVal c := by
    rw [val_eq_wordVal fc (by rw [bc]; omega), bc]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [add_zero, h0 rfl, ← vc]; exact enclX_self fc
  obtain ⟨c0, lt, up⟩ := h1 rfl
  have vp : 0 < val (ExecFloat.Binary.ofNatBits c : Binary64) := by
    have z : wordVal 0 = 0 := by unfold wordVal; norm_num
    rw [vc, ← z]; exact wordVal_lt c0
  obtain ⟨n1, n2⟩ := next_spec fc vp
  rw [bc] at n1 n2
  have hiv : (ExecFloat.Binary.ofNatBits (c + 1) : Binary64) = pinf ∨
      (Fin64 (ExecFloat.Binary.ofNatBits (c + 1) : Binary64) ∧
        v < val (ExecFloat.Binary.ofNatBits (c + 1) : Binary64)) := by
    rcases Nat.lt_or_ge (c + 1) 0x7ff0000000000000 with hl | hl
    · have fn : Fin64 (ExecFloat.Binary.ofNatBits (c + 1) : Binary64) := fin_of_word hl
      have bn := bits_lt64 (c + 1) (by omega)
      refine .inr ⟨fn, ?_⟩
      rw [val_eq_wordVal fn (by rw [bn]; omega), bn]
      exact up hl
    · have : c + 1 = 0x7ff0000000000000 := by omega
      exact .inl (by rw [this]; rfl)
  have lo_lt : val (ExecFloat.Binary.ofNatBits c : Binary64) < v := by rw [vc]; exact lt
  have key : ∀ z : Binary64, Fin64 z → val (ExecFloat.Binary.ofNatBits c : Binary64) < val z →
      GtR (ExecFloat.Binary.ofNatBits (c + 1)) (val z) → False := by
    intro z fz hz g
    obtain ⟨fn, le⟩ := n2 z fz hz
    rcases g with g | ⟨-, g⟩
    · exact pinf_not_fin (g ▸ fn)
    · exact absurd g (not_lt.2 le)
  refine ⟨⟨.inr ⟨fc, lo_lt.le⟩, hiv.imp_right fun h => ⟨h.1, h.2.le⟩, fun z fz hl hg => ?_⟩,
    fun _ z fz e => ?_, fun _ _ e => absurd e vp.ne', fun hv _ _ => ?_⟩
  · rcases hl with hl | ⟨-, hl⟩
    · exact absurd (hl ▸ fc) ninf_not_fin
    · exact key z fz hl hg
  · refine key z fz (e ▸ lo_lt) ?_
    rw [e]; exact hiv
  · exact absurd hv (not_lt.2 (vp.trans lo_lt).le)

/-! ## The digit loop -/

private theorem pair_toNat (hi lo : BitVec 64) {k : ℕ} (hk : k < 64) :
    (pairW hi lo k).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / 4 ^ k % 4 := by
  have e4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have and3 : ∀ x : BitVec 64, (x &&& 3#64).toNat = x.toNat % 4 := fun x => by
    rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold pairW
  rw [and3, e4]
  split_ifs with h
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (2 * k) = hi.toNat / 2 ^ (2 * k - 64) := by
      rw [show 2 ^ (2 * k) = 2 ^ 64 * 2 ^ (2 * k - 64) by rw [← pow_add]; congr 1; omega,
        ← Nat.div_div_eq_div_mul]
      congr 1
      have := lo.isLt
      omega
    rw [this]
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (2 * k) =
        hi.toNat * 2 ^ (64 - 2 * k) + lo.toNat / 2 ^ (2 * k) := by
      rw [show hi.toNat * 2 ^ 64 = 2 ^ (2 * k) * (hi.toNat * 2 ^ (64 - 2 * k)) by
        rw [mul_left_comm, ← pow_add]; congr 2; omega, Nat.mul_add_div (by positivity)]
    rw [this, show 2 ^ (64 - 2 * k) = 4 * 2 ^ (62 - 2 * k) by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega]
    rw [mul_left_comm, Nat.mul_add_mod]

private theorem shl_toNat {x : BitVec 64} {s : ℕ} (h : x.toNat * 2 ^ s < 2 ^ 64) :
    (x <<< s).toNat = x.toNat * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

private theorem or_low {x y : BitVec 64} {s : ℕ} (hx : x.toNat % 2 ^ s = 0) (hy : y.toNat < 2 ^ s) :
    (x ||| y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_or]
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hx
  rw [ha, Nat.two_pow_add_eq_or_of_lt hy]

private theorem sqrtLoop_spec (hi lo : BitVec 64) (S : ℕ) (hS : hi.toNat * 2 ^ 64 + lo.toNat = S) :
    ∀ k ≤ 53, ∀ q r : BitVec 64, q.toNat * q.toNat + r.toNat = S / 4 ^ k →
      r.toNat ≤ 2 * q.toNat → q.toNat < 2 ^ (53 - k) →
      (sqrtLoop hi lo k q r).1.toNat * (sqrtLoop hi lo k q r).1.toNat +
          (sqrtLoop hi lo k q r).2.toNat = S ∧
        (sqrtLoop hi lo k q r).2.toNat ≤ 2 * (sqrtLoop hi lo k q r).1.toNat ∧
        (sqrtLoop hi lo k q r).1.toNat < 2 ^ 53 := by
  intro k
  induction k with
  | zero =>
    intro _ q r h1 h2 h3
    rw [pow_zero, Nat.div_one] at h1
    exact ⟨h1, h2, h3⟩
  | succ k ih =>
    intro hk q r h1 h2 h3
    have hq : q.toNat < 2 ^ 52 := h3.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hp := pair_toNat hi lo (k := k) (by omega)
    rw [hS] at hp
    have hp4 : (pairW hi lo k).toNat < 4 := by rw [hp]; exact Nat.mod_lt _ (by norm_num)
    have hr2 : (r <<< 2).toNat = r.toNat * 4 := shl_toNat (by omega)
    have hq2 : (q <<< 2).toNat = q.toNat * 4 := shl_toNat (by omega)
    have hq1 : (q <<< 1).toNat = q.toNat * 2 := shl_toNat (by omega)
    have r4 : (r <<< 2 ||| pairW hi lo k).toNat = r.toNat * 4 + (pairW hi lo k).toNat := by
      rw [or_low (s := 2) (by rw [hr2]; omega) (by omega), hr2]
    have t : (q <<< 2 ||| 1#64).toNat = q.toNat * 4 + 1 := by
      rw [or_low (s := 2) (by rw [hq2]; omega) (by decide), hq2]; rfl
    have q1 : (q <<< 1 ||| 1#64).toNat = q.toNat * 2 + 1 := by
      rw [or_low (s := 1) (by rw [hq1]; omega) (by decide), hq1]; rfl
    have next : S / 4 ^ k = 4 * (S / 4 ^ (k + 1)) + (pairW hi lo k).toNat := by
      rw [hp, pow_succ, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod _ 4).symm
    have pw : 2 ^ (53 - k) = 2 * 2 ^ (53 - (k + 1)) := by
      rw [← pow_succ']; congr 1; omega
    simp only [sqrtLoop]
    by_cases c : (r <<< 2 ||| pairW hi lo k).toNat < (q <<< 2 ||| 1#64).toNat
    · rw [ite_eq_left c, ite_eq_left c]
      refine ih (by omega) _ _ ?_ ?_ ?_
      · rw [hq1, r4, next, ← h1]; ring
      · rw [hq1, r4]; rw [r4, t] at c; omega
      · rw [hq1, pw]; omega
    · rw [ite_eq_right c, ite_eq_right c]
      rw [r4, t] at c
      have sub : ((r <<< 2 ||| pairW hi lo k) - (q <<< 2 ||| 1#64)).toNat =
          r.toNat * 4 + (pairW hi lo k).toNat - (q.toNat * 4 + 1) := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [r4, t]; omega)), r4, t]
      refine ih (by omega) _ _ ?_ ?_ ?_
      · rw [q1, sub, next, ← h1]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
        rw [show ∀ a b p : ℕ, 4 * (a * a + b) + p = 4 * a * a + (b * 4 + p) from fun _ _ _ => by ring,
          hd, Nat.add_sub_cancel_left]
        ring
      · rw [q1, sub]; omega
      · rw [q1, pw]; omega

/-! ## The words of the root -/

/-- `(B / 2^s)` in two words, and what the shift drops. -/
private theorem shift_words {bl bh : BitVec 64} {B d : ℕ} (hd : d ≤ 28) (blT : bl.toNat = B % 2 ^ 64)
    (bhT : bh.toNat = B / 2 ^ 64) :
    (bh >>> (2 * d)).toNat * 2 ^ 64 + (bl >>> (2 * d) ||| bh <<< (63 - 2 * d) <<< 1).toNat =
        B / 2 ^ (2 * d) ∧
      (bl &&& (1#64 <<< (2 * d) - 1#64)).toNat = B % 2 ^ (2 * d) := by
  have pd : 2 ^ (2 * d) * 2 ^ (64 - 2 * d) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have pos : 0 < 2 ^ (2 * d) := by positivity
  refine ⟨?_, ?_⟩
  · have split : B / 2 ^ (2 * d) =
        B % 2 ^ 64 / 2 ^ (2 * d) + B / 2 ^ 64 * 2 ^ (64 - 2 * d) := by
      conv_lhs => rw [← Nat.mod_add_div B (2 ^ 64)]
      conv_lhs => rw [show 2 ^ 64 * (B / 2 ^ 64) = 2 ^ (2 * d) * (B / 2 ^ 64 * 2 ^ (64 - 2 * d)) by rw [← pd]; ring]
      rw [Nat.add_mul_div_left _ _ pos]
    have low : B % 2 ^ 64 / 2 ^ (2 * d) < 2 ^ (64 - 2 * d) := by
      apply Nat.div_lt_of_lt_mul
      rw [pd]; exact Nat.mod_lt _ (by positivity)
    have thT : (bh >>> (2 * d)).toNat = B / 2 ^ 64 / 2 ^ (2 * d) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bhT]
    have up : (bh <<< (63 - 2 * d) <<< 1).toNat =
        B / 2 ^ 64 % 2 ^ (2 * d) * 2 ^ (64 - 2 * d) := by
      rw [← BitVec.shiftLeft_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bhT,
        show 63 - 2 * d + 1 = 64 - 2 * d by omega]
      generalize B / 2 ^ 64 = H
      rw [← pd, Nat.mul_mod_mul_right]
    have e : (bl >>> (2 * d)).toNat = B % 2 ^ 64 / 2 ^ (2 * d) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, blT]
    rw [thT, BitVec.or_comm, or_low (s := 64 - 2 * d) (by rw [up]; exact Nat.mul_mod_left _ _)
      (by rw [e]; exact low), up, e, split]
    have h := Nat.div_add_mod (B / 2 ^ 64) (2 ^ (2 * d))
    have e' : B / 2 ^ 64 * 2 ^ (64 - 2 * d) =
        B / 2 ^ 64 / 2 ^ (2 * d) * 2 ^ 64 + B / 2 ^ 64 % 2 ^ (2 * d) * 2 ^ (64 - 2 * d) := by
      conv_lhs => rw [← h]
      rw [add_mul, mul_right_comm, pd, mul_comm (2 ^ 64)]
    rw [e']; ac_rfl
  · have m : (1#64 <<< (2 * d) - 1#64).toNat = 2 ^ (2 * d) - 1 := by
      have h1 : (1#64 <<< (2 * d)).toNat = 2 ^ (2 * d) := by
        rw [shl_toNat (by
          show 1 * 2 ^ (2 * d) < 2 ^ 64
          rw [one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))]
        exact one_mul _
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h1]; exact Nat.one_le_two_pow)), h1]
      rfl
    rw [BitVec.toNat_and, m, Nat.and_two_pow_sub_one_eq_mod, blT,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

/-- The sum of two 128-bit numbers. -/
private theorem sum_words (al ah tl th : BitVec 64)
    (h : ah.toNat * 2 ^ 64 + al.toNat + (th.toNat * 2 ^ 64 + tl.toNat) < 2 ^ 128) :
    (ah + th + (if (al + tl).toNat < al.toNat then 1#64 else 0#64)).toNat * 2 ^ 64 +
        (al + tl).toNat = ah.toNat * 2 ^ 64 + al.toNat + (th.toNat * 2 ^ 64 + tl.toNat) := by
  have a1 := al.isLt
  have a2 := tl.isLt
  have loT : (al + tl).toNat = (al.toNat + tl.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have cT : (if (al + tl).toNat < al.toNat then 1#64 else 0#64).toNat =
      (al.toNat + tl.toNat) / 2 ^ 64 := by
    split_ifs with c
    · show 1 = _; omega
    · show 0 = _; omega
  rw [BitVec.toNat_add, BitVec.toNat_add, cT, Nat.mod_add_mod, loT]
  omega

/-- The 128-bit `hi:lo` divided by four. -/
private theorem quarter_words (hi lo : BitVec 64) :
    (hi >>> 2).toNat * 2 ^ 64 + (lo >>> 2 ||| hi <<< 62).toNat =
      (hi.toNat * 2 ^ 64 + lo.toNat) / 4 := by
  have l2 : (lo >>> 2).toNat = lo.toNat / 4 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (hi >>> 2).toNat = hi.toNat / 4 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h62 : (hi <<< 62).toNat = hi.toNat % 4 * 2 ^ 62 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show 2 ^ 64 = 4 * 2 ^ 62 from by norm_num, Nat.mul_mod_mul_right]
  have := lo.isLt
  rw [BitVec.or_comm, or_low (s := 62) (by rw [h62]; exact Nat.mul_mod_left _ _)
    (by rw [l2]; omega), h62, l2, h2]
  omega

/-- The sum is at least `2^106` when its high word is above `2^42 - 1`. -/
private theorem big_iff {hi lo : BitVec 64} {S : ℕ} (h : hi.toNat * 2 ^ 64 + lo.toNat = S) :
    (0x3ffffffffff#64).toNat < hi.toNat ↔ 2 ^ 106 ≤ S := by
  have := lo.isLt
  rw [show (0x3ffffffffff#64).toNat = 2 ^ 42 - 1 from rfl]
  omega

/-- The sticky word is zero when nothing was dropped. -/
private theorem sticky_zero {lost lo : BitVec 64} {M S : ℕ} {c : Prop} [Decidable c]
    (h1 : lost.toNat = M) (h2 : lo.toNat % 4 = S % 4) :
    lost ||| (if c then lo &&& 3#64 else 0#64) = 0#64 ↔ M = 0 ∧ (c → S % 4 = 0) := by
  have z : ∀ a : BitVec 64, a = 0#64 ↔ a.toNat = 0 := fun a => by
    rw [← BitVec.toNat_inj]; rfl
  have a3 : (lo &&& 3#64).toNat = S % 4 := by
    rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact h2
  rw [BitVec.or_eq_zero_iff]
  refine and_congr (by rw [z, h1]) ?_
  split_ifs with h
  · rw [z, a3]; exact ⟨fun k _ => k, fun k => k h⟩
  · exact ⟨fun _ k => absurd k h, fun _ => rfl⟩

/-- The word of the root at the exponent `e`. -/
private theorem root_word {q : BitVec 64} {e : ℕ} (he1 : 1 ≤ e) (he2 : e ≤ 2047)
    (hq : q.toNat < 2 ^ 53) :
    ((BitVec.ofNat 64 e - 1#64) <<< 52 + q).toNat = (e - 1) * 2 ^ 52 + q.toNat := by
  have h1 : (BitVec.ofNat 64 e).toNat = e := by rw [BitVec.toNat_ofNat]; omega
  have a : (BitVec.ofNat 64 e - 1#64).toNat = e - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h1]; exact he1)), h1]; rfl
  have b : ((BitVec.ofNat 64 e - 1#64) <<< 52).toNat = (e - 1) * 2 ^ 52 := by
    rw [shl_toNat (by rw [a]; omega), a]
  rw [BitVec.toNat_add, b, Nat.mod_eq_of_lt (by omega)]

/-- The two ends from the word `c` of the root. -/
private theorem ends_words {c i : BitVec 64} {n : ℕ} {x : Prop} [Decidable x] (hc : c.toNat = n)
    (hi : i = if x then 0#64 else 1#64) :
    ((ExecFloat.Binary.ofNatBits (if (0x7fefffffffffffff#64).toNat < c.toNat then
          0x7fefffffffffffff#64 else c).toNat : Binary64),
      (ExecFloat.Binary.ofNatBits ((if (0x7fefffffffffffff#64).toNat < c.toNat then
          0x7fefffffffffffff#64 else c) +
        (if (0x7fefffffffffffff#64).toNat < c.toNat then 1#64 else i)).toNat : Binary64)) =
      (ExecFloat.Binary.ofNatBits (min n 0x7fefffffffffffff),
        ExecFloat.Binary.ofNatBits (min n 0x7fefffffffffffff +
          if 0x7fefffffffffffff < n then 1 else if x then 0 else 1)) := by
  have mx : (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff := rfl
  simp only [mx, hc]
  by_cases o : 0x7fefffffffffffff < n
  · simp only [o, ite_true, Nat.min_eq_right o.le]
    rfl
  · have o' := not_lt.1 o
    simp only [o, ite_false, Nat.min_eq_left o']
    refine Prod.ext (by rw [hc]) (congrArg ExecFloat.Binary.ofNatBits ?_)
    rw [BitVec.toNat_add, hc, hi]
    split_ifs
    · show (_ + 0) % 2 ^ 64 = _; omega
    · show (_ + 1) % 2 ^ 64 = _; omega

/-- The value of the scaled sum, with what was dropped as its fraction. -/
private theorem scaled_value {ma mb d ea S0 : ℕ} (hS0 : S0 = ma * ma + mb * mb / 2 ^ (2 * d))
    (c : Prop) [Decidable c] :
    ((ma : ℝ) ^ 2 + ((mb : ℝ) / 2 ^ d) ^ 2) *
        2 ^ (2 * ((ea : ℤ) - (if c then ea + 1 else ea : ℕ))) =
      ((if c then S0 / 4 else S0 : ℕ) : ℝ) +
        (if c then (((S0 % 4 : ℕ) : ℝ) +
            ((mb * mb % 2 ^ (2 * d) : ℕ) : ℝ) / 2 ^ (2 * d)) / 4
          else ((mb * mb % 2 ^ (2 * d) : ℕ) : ℝ) / 2 ^ (2 * d)) := by
  have val0 : (ma : ℝ) ^ 2 + ((mb : ℝ) / 2 ^ d) ^ 2 =
      S0 + ((mb * mb % 2 ^ (2 * d) : ℕ) : ℝ) / 2 ^ (2 * d) := by
    have h := Nat.div_add_mod (mb * mb) (2 ^ (2 * d))
    have h' : (2 : ℝ) ^ (2 * d) * ((mb * mb / 2 ^ (2 * d) : ℕ) : ℝ) +
        ((mb * mb % 2 ^ (2 * d) : ℕ) : ℝ) = (mb : ℝ) * mb := by exact_mod_cast h
    have p : (2 : ℝ) ^ (2 * d) ≠ 0 := by positivity
    rw [div_pow, ← pow_mul, mul_comm d 2, sq (mb : ℝ), ← h', hS0, Nat.cast_add, Nat.cast_mul]
    field_simp
    ring
  rw [val0]
  split_ifs with h
  · rw [show (2 : ℤ) * ((ea : ℤ) - (ea + 1 : ℕ)) = -2 by push_cast; ring]
    have h1 := Nat.div_add_mod S0 4
    have h' : (4 : ℝ) * ((S0 / 4 : ℕ) : ℝ) + ((S0 % 4 : ℕ) : ℝ) = (S0 : ℝ) := by exact_mod_cast h1
    rw [← h', show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
    ring
  · rw [sub_self, mul_zero, zpow_zero, mul_one]

/-! ## The root -/

/-- **The words of `rootF`**: the root `q` of `S`, at the exponent `e`. -/
private theorem rootF_nat {ma mb d ea : ℕ} (hma : ma < 2 ^ 53) (hmb : mb < 2 ^ 53) (hd : d ≤ 28)
    (hea : 1 ≤ ea) (hea' : ea ≤ 2046) (hba : mb ≤ ma * 2 ^ d) :
    ∃ (q e : ℕ) (x : Prop) (_ : Decidable x) (f : ℝ),
      1 ≤ e ∧ e ≤ 2047 ∧ q < 2 ^ 53 ∧ (2 ^ 52 ≤ ma → 2 ^ 52 ≤ q ∧ (e = ea ∨ e = ea + 1)) ∧
      (ma < 2 ^ 52 → e = ea) ∧ 0 ≤ f ∧ f < 1 ∧
      (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 + f ∧
      (∃ S : ℕ, q * q ≤ S ∧ S ≤ q * q + 2 * q ∧ (x ↔ q * q = S ∧ f = 0) ∧
        ((ma : ℝ) ^ 2 + ((mb : ℝ) / 2 ^ d) ^ 2) * 2 ^ (2 * ((ea : ℤ) - e)) = S + f) ∧
      rootF (BitVec.ofNat 64 ma) (BitVec.ofNat 64 mb) (BitVec.ofNat 64 (2 * d))
          (BitVec.ofNat 64 ea) =
        (ExecFloat.Binary.ofNatBits (min ((e - 1) * 2 ^ 52 + q) 0x7fefffffffffffff),
          ExecFloat.Binary.ofNatBits (min ((e - 1) * 2 ^ 52 + q) 0x7fefffffffffffff +
            if 0x7fefffffffffffff < (e - 1) * 2 ^ 52 + q then 1 else if x then 0 else 1)) := by
  have hmaT : (BitVec.ofNat 64 ma).toNat = ma := by rw [BitVec.toNat_ofNat]; omega
  have hmbT : (BitVec.ofNat 64 mb).toNat = mb := by rw [BitVec.toNat_ofNat]; omega
  have hsT : (BitVec.ofNat 64 (2 * d)).toNat = 2 * d := by rw [BitVec.toNat_ofNat]; omega
  have ha2 : ma * ma < 2 ^ 106 := by
    have := Nat.mul_lt_mul'' hma hma; rwa [← pow_add] at this
  have hb2 : mb * mb < 2 ^ 106 := by
    have := Nat.mul_lt_mul'' hmb hmb; rwa [← pow_add] at this
  have e63 : (63#64 - BitVec.ofNat 64 (2 * d)).toNat % 64 = 63 - 2 * d := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hsT]; exact (by omega : 2 * d ≤ 63))), hsT]
    show (63 - 2 * d) % 64 = 63 - 2 * d
    omega
  have esm : 2 * d % 64 = 2 * d := by omega
  unfold rootF
  dsimp only
  simp only [hmaT, hmbT, hsT, e63, esm]
  generalize hbl : BitVec.ofNat 64 ma * BitVec.ofNat 64 ma = al
  have alT : al.toNat = ma * ma % 2 ^ 64 := by rw [← hbl, BitVec.toNat_mul, hmaT]
  clear hbl
  generalize hbl : BitVec.ofNat 64 mb * BitVec.ofNat 64 mb = bl
  have blT : bl.toNat = mb * mb % 2 ^ 64 := by rw [← hbl, BitVec.toNat_mul, hmbT]
  clear hbl
  have bhT : (BitVec.ofNat 64 (mb * mb / 2 ^ 64)).toNat = mb * mb / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have ahT : (BitVec.ofNat 64 (ma * ma / 2 ^ 64)).toNat = ma * ma / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  generalize BitVec.ofNat 64 (mb * mb / 2 ^ 64) = bh at bhT ⊢
  generalize BitVec.ofNat 64 (ma * ma / 2 ^ 64) = ah at ahT ⊢
  obtain ⟨Yw, lostT⟩ := shift_words hd blT bhT
  generalize bl >>> (2 * d) ||| bh <<< (63 - 2 * d) <<< 1 = tl at Yw ⊢
  generalize bh >>> (2 * d) = th at Yw ⊢
  generalize bl &&& (1#64 <<< (2 * d) - 1#64) = lost at lostT ⊢
  clear blT bhT
  set S0 := ma * ma + mb * mb / 2 ^ (2 * d) with hS0
  have Ylt : mb * mb / 2 ^ (2 * d) < 2 ^ 106 := (Nat.div_le_self _ _).trans_lt hb2
  have S0lt : S0 < 2 ^ 107 := by omega
  have A : ah.toNat * 2 ^ 64 + al.toNat = ma * ma := by rw [ahT, alT]; exact Nat.div_add_mod' _ _
  have S0w := sum_words al ah tl th (by rw [A, Yw]; exact S0lt.trans (by norm_num))
  rw [A, Yw, ← hS0] at S0w
  clear A alT ahT Yw
  generalize ah + th + (if (al + tl).toNat < al.toNat then 1#64 else 0#64) = hi at S0w ⊢
  generalize al + tl = lo at S0w ⊢
  simp only [big_iff S0w]
  have st0 := sticky_zero (lost := lost) (lo := lo) (S := S0) (c := 2 ^ 106 ≤ S0) lostT
    (by clear hS0; omega)
  generalize lost ||| (if 2 ^ 106 ≤ S0 then lo &&& 3#64 else 0#64) = st at st0 ⊢
  clear lostT
  have Sw : (if 2 ^ 106 ≤ S0 then hi >>> 2 else hi).toNat * 2 ^ 64 +
      (if 2 ^ 106 ≤ S0 then lo >>> 2 ||| hi <<< 62 else lo).toNat =
        if 2 ^ 106 ≤ S0 then S0 / 4 else S0 := by
    split_ifs with c
    · rw [quarter_words, S0w]
    · exact S0w
  generalize (if 2 ^ 106 ≤ S0 then hi >>> 2 else hi) = hi' at Sw ⊢
  generalize (if 2 ^ 106 ≤ S0 then lo >>> 2 ||| hi <<< 62 else lo) = lo' at Sw ⊢
  have eT : (BitVec.ofNat 64 ea + (if 2 ^ 106 ≤ S0 then 1#64 else 0#64)) =
      BitVec.ofNat 64 (if 2 ^ 106 ≤ S0 then ea + 1 else ea) := by
    split_ifs
    · rw [BitVec.ofNat_add]
    · rw [BitVec.add_zero]
  rw [eT]
  have val := scaled_value (ea := ea) hS0 (2 ^ 106 ≤ S0)
  generalize hS : (if 2 ^ 106 ≤ S0 then S0 / 4 else S0) = S at Sw val
  generalize he : (if 2 ^ 106 ≤ S0 then ea + 1 else ea) = e at val ⊢
  have he1 : 1 ≤ e := by rw [← he]; split_ifs <;> omega
  have he2 : e ≤ 2047 := by rw [← he]; split_ifs <;> omega
  have Slt : S < 2 ^ 106 := by
    rw [← hS]; clear val; split_ifs with c <;> omega
  obtain ⟨L1, L2, L3⟩ := sqrtLoop_spec hi' lo' S Sw 53 le_rfl 0#64 0#64
    (by
      rw [show (4 : ℕ) ^ 53 = 2 ^ 106 by norm_num, Nat.div_eq_of_lt Slt]; rfl)
    (by simp) (by simp)
  generalize sqrtLoop hi' lo' 53 0#64 0#64 = qr at L1 L2 L3 ⊢
  have cT := root_word he1 he2 L3
  set f0 : ℝ := ((mb * mb % 2 ^ (2 * d) : ℕ) : ℝ) / 2 ^ (2 * d) with hf0
  have f00 : 0 ≤ f0 := by positivity
  have f01 : f0 < 1 := by
    rw [hf0, div_lt_one (by positivity)]
    exact_mod_cast Nat.mod_lt _ (show 0 < 2 ^ (2 * d) by positivity)
  have f0z : f0 = 0 ↔ mb * mb % 2 ^ (2 * d) = 0 := by
    rw [hf0, div_eq_zero_iff, or_iff_left (by positivity), Nat.cast_eq_zero]
  set f : ℝ := if 2 ^ 106 ≤ S0 then (((S0 % 4 : ℕ) : ℝ) + f0) / 4 else f0 with hf
  have m4 : ((S0 % 4 : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt S0 (by norm_num : 0 < 4))
  have m40 : (0 : ℝ) ≤ ((S0 % 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have f_0 : 0 ≤ f := by
    rw [hf]; split_ifs
    · exact div_nonneg (add_nonneg m40 f00) (by norm_num)
    · exact f00
  have f_1 : f < 1 := by
    rw [hf]; split_ifs
    · rw [div_lt_one (by norm_num)]; linarith only [m4, f01]
    · exact f01
  have fz : f = 0 ↔ st = 0#64 := by
    rw [st0, hf]
    split_ifs with c
    · rw [div_eq_zero_iff, or_iff_left (by norm_num), add_eq_zero_iff_of_nonneg m40 f00,
        Nat.cast_eq_zero, f0z, and_comm]
      exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h c⟩
    · rw [f0z]; exact ⟨fun h => ⟨h, fun h' => absurd h' c⟩, fun h => h.1⟩
  have xiff : (qr.2 ||| st = 0#64) ↔ qr.1.toNat * qr.1.toNat = S ∧ f = 0 := by
    rw [BitVec.or_eq_zero_iff, fz]
    refine and_congr ?_ Iff.rfl
    rw [← BitVec.toNat_inj]
    show qr.2.toNat = 0 ↔ _
    clear val Sw cT hS
    omega
  refine ⟨qr.1.toNat, e, qr.2 ||| st = 0#64, inferInstance, f, he1, he2, L3, fun h52 => ?_,
    fun h52 => ?_, f_0, f_1, le_add_of_nonneg_right f_0,
    ⟨S, by clear val cT; omega, by clear val cT; omega, xiff, val⟩, ?_⟩
  · have a : 2 ^ 104 ≤ ma * ma := by
      have := Nat.mul_le_mul h52 h52; rwa [← pow_add] at this
    have S104 : 2 ^ 104 ≤ S := by
      rw [← hS]
      split_ifs with c
      · exact (Nat.le_div_iff_mul_le (by norm_num)).2 (le_trans (by norm_num) c)
      · exact a.trans (by rw [hS0]; exact Nat.le_add_right _ _)
    refine ⟨?_, by rw [← he]; split_ifs <;> simp⟩
    by_contra hc
    have h1 : qr.1.toNat + 1 ≤ 2 ^ 52 := Nat.lt_of_not_le hc
    have h2 := Nat.mul_le_mul h1 h1
    rw [← pow_add] at h2
    have h3 : (qr.1.toNat + 1) * (qr.1.toNat + 1) = qr.1.toNat * qr.1.toNat + 2 * qr.1.toNat + 1 := by
      ring
    clear val cT xiff
    generalize qr.1.toNat * qr.1.toNat = Q at h3 L1
    omega
  · have c : ¬ 2 ^ 106 ≤ S0 := by
      have h1 : mb * mb / 2 ^ (2 * d) ≤ ma * ma := by
        apply Nat.div_le_of_le_mul
        have := Nat.mul_le_mul hba hba
        rw [show 2 ^ (2 * d) = 2 ^ d * 2 ^ d by rw [← pow_add, two_mul]]
        refine this.trans_eq (by ring)
      have h2 := Nat.mul_lt_mul'' h52 h52
      rw [← pow_add] at h2
      clear val cT xiff hS he
      omega
    rw [← he, ite_eq_right c]
  · have := ends_words (x := qr.2 ||| st = 0#64) cT rfl
    exact this

/-- **`rootF` encloses** `√(a² + b²)`, `a = ma·2^(ea-1075)` and `b = mb·2^(ea-1075-d)`. -/
theorem rootF_enclX {ma mb d ea : ℕ} (hma : ma < 2 ^ 53) (hmb : mb < 2 ^ 53) (hd : d ≤ 28)
    (hea : 1 ≤ ea) (hea' : ea ≤ 2046) (hba : mb ≤ ma * 2 ^ d) (hn : 2 ^ 52 ≤ ma ∨ ea = 1) :
    EnclX (rootF (BitVec.ofNat 64 ma) (BitVec.ofNat 64 mb) (BitVec.ofNat 64 (2 * d))
        (BitVec.ofNat 64 ea)).1
      (rootF (BitVec.ofNat 64 ma) (BitVec.ofNat 64 mb) (BitVec.ofNat 64 (2 * d))
        (BitVec.ofNat 64 ea)).2
      (Real.sqrt (((ma : ℝ) * 2 ^ ((ea : ℤ) - 1075)) ^ 2 +
        ((mb : ℝ) / 2 ^ d * 2 ^ ((ea : ℤ) - 1075)) ^ 2)) := by
  obtain ⟨q, e, x, dx, f, he1, he2, hq, h52, hsub, f0, f1, -, ⟨S, s1, s2, xiff, val⟩, eq⟩ :=
    rootF_nat hma hmb hd hea hea' hba
  rw [eq]
  set U : ℝ := 2 ^ ((e : ℤ) - 1075) with hU
  have U0 : 0 < U := two_zpow_pos _
  set v := Real.sqrt (((ma : ℝ) * 2 ^ ((ea : ℤ) - 1075)) ^ 2 +
    ((mb : ℝ) / 2 ^ d * 2 ^ ((ea : ℤ) - 1075)) ^ 2) with hv
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have v2 : v ^ 2 = ((S : ℝ) + f) * U ^ 2 := by
    rw [hv, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), ← val, hU]
    have p : (2 : ℝ) ^ ((ea : ℤ) - 1075) =
        2 ^ ((ea : ℤ) - e) * 2 ^ ((e : ℤ) - 1075) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    have p2 : (2 : ℝ) ^ (2 * ((ea : ℤ) - e)) = (2 ^ ((ea : ℤ) - e)) ^ 2 := by
      rw [mul_comm, zpow_mul]; norm_cast
    rw [p, p2]; ring
  have hq' : 2 ^ 52 ≤ q ∨ e = 1 := by
    rcases hn with h | h
    · exact .inl (h52 h).1
    · rcases Nat.lt_or_ge ma (2 ^ 52) with h' | h'
      · exact .inr (by rw [hsub h', h])
      · exact .inl (h52 h').1
  have wq : wordVal ((e - 1) * 2 ^ 52 + q) = (q : ℝ) * U := wordVal_eq he1 hq.le hq'
  have wq1 : wordVal ((e - 1) * 2 ^ 52 + q + 1) = ((q : ℝ) + 1) * U := by
    rw [add_assoc, wordVal_eq he1 (by omega) (hq'.imp_left fun h => by omega), Nat.cast_add_one]
  have qU : 0 ≤ (q : ℝ) * U := mul_nonneg (Nat.cast_nonneg _) U0.le
  have s1' : (q : ℝ) ^ 2 ≤ S := by rw [sq]; exact_mod_cast s1
  have lo : (q : ℝ) * U ≤ v := by
    refine le_of_pow_le_pow_left₀ two_ne_zero v0 ?_
    rw [v2, mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith only [s1', f0]) (sq_nonneg _)
  have hi : v < ((q : ℝ) + 1) * U := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by positivity) U0.le) ?_
    rw [v2, mul_pow]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos U0 2)
    have s2' : (S : ℝ) ≤ (q : ℝ) ^ 2 + 2 * q := by rw [sq]; exact_mod_cast s2
    linarith only [s2', f1]
  have ex : x → v = (q : ℝ) * U := fun h => by
    obtain ⟨a, b⟩ := xiff.1 h
    have e2 : v ^ 2 = ((q : ℝ) * U) ^ 2 := by
      rw [v2, b, add_zero, mul_pow, ← a, Nat.cast_mul, ← sq]
    exact (sq_eq_sq₀ v0 qU).1 e2
  have nex : ¬ x → (q : ℝ) * U < v := fun h => by
    refine lt_of_pow_lt_pow_left₀ 2 v0 ?_
    rw [v2, mul_pow]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos U0 2)
    rcases lt_or_eq_of_le s1 with c | c
    · have : (q : ℝ) ^ 2 + 1 ≤ S := by rw [sq]; exact_mod_cast Nat.succ_le_of_lt c
      linarith only [this, f0]
    · have : f ≠ 0 := fun hf => h (xiff.2 ⟨c, hf⟩)
      have : 0 < f := lt_of_le_of_ne f0 (Ne.symm this)
      linarith only [this, s1']
  split_ifs with o hx
  · rw [Nat.min_eq_right o.le]
    refine enclX_word (c := 0x7fefffffffffffff) (i := 1) (by norm_num) le_rfl
      (fun h => absurd h one_ne_zero) fun _ => ⟨by norm_num, ?_, fun h => absurd h (by norm_num)⟩
    refine lt_of_lt_of_le ?_ lo
    rw [← wq]; exact wordVal_lt o
  · rw [Nat.min_eq_left (not_lt.1 o), add_zero]
    have h := enclX_word (c := (e - 1) * 2 ^ 52 + q) (i := 0) (v := v) (by omega) (by omega)
      (fun _ => by rw [wq]; exact ex hx) (fun h => absurd h zero_ne_one)
    rwa [add_zero] at h
  · rw [Nat.min_eq_left (not_lt.1 o)]
    refine enclX_word (c := (e - 1) * 2 ^ 52 + q) (i := 1) (by omega) le_rfl
      (fun h => absurd h one_ne_zero) fun _ => ?_
    refine ⟨?_, by rw [wq]; exact nex hx, fun _ => by rw [wq1]; exact hi⟩
    by_contra c0
    have c1 : q = 0 := by omega
    have c2 : e = 1 := by omega
    have ma0 : ma < 2 ^ 52 := by
      by_contra h
      have := (h52 (not_lt.1 h)).1
      omega
    have eea : ea = 1 := by rw [← hsub ma0, c2]
    have S0 : S = 0 := by rw [c1] at s2; omega
    have f00 : f ≠ 0 := fun hf => hx (xiff.2 ⟨by rw [c1, S0], hf⟩)
    rw [S0, c2, eea, Nat.cast_zero, zero_add, sub_self, mul_zero, zpow_zero, mul_one] at val
    have ma00 : ma = 0 := by
      by_contra h
      have h1 : (1 : ℝ) ≤ ma := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      have h2 := one_le_pow₀ (n := 2) h1
      have h3 := sq_nonneg ((mb : ℝ) / 2 ^ d)
      linarith only [val, h2, h3, f1]
    have mb0 : mb = 0 := by rw [ma00, zero_mul] at hba; omega
    rw [ma00, mb0] at val
    simp at val
    exact f00 val.symm

/-! ## A far smaller operand -/

/-- **A far smaller `b`**: `√(a² + b²)` is `a` for `b = 0`, else strictly between `a` and the next
binary64. -/
theorem far_enclX {wa wb : ℕ} (ha : wa < 0x7ff0000000000000) (h : wb + 28 * 2 ^ 52 ≤ wa) :
    EnclX (ExecFloat.Binary.ofNatBits wa)
      (ExecFloat.Binary.ofNatBits (wa + if wb = 0 then 0 else 1))
      (Real.sqrt (wordVal wa ^ 2 + wordVal wb ^ 2)) := by
  have z : wordVal 0 = 0 := by unfold wordVal; norm_num
  have nn : ∀ n, 0 ≤ wordVal n := fun n => by rw [← z]; exact wordVal_le (Nat.zero_le n)
  set A := wordVal wa with hA
  set B := wordVal wb with hB
  set e := wa / 2 ^ 52 with he
  set q := 2 ^ 52 + wa % 2 ^ 52 with hq
  have e28 : 28 ≤ e := by omega
  have ew : wa = (e - 1) * 2 ^ 52 + q := by omega
  have A0 : 0 < A := by rw [hA, ← z]; exact wordVal_lt (by omega)
  set U : ℝ := 2 ^ ((e : ℤ) - 1075) with hU
  have U0 : 0 < U := two_zpow_pos _
  have Aq : A = q * U := by
    rw [hA, ew]; exact wordVal_eq (by omega) (by omega) (.inl (by omega))
  have q52 : (2 : ℝ) ^ 52 ≤ q := by exact_mod_cast (show 2 ^ 52 ≤ q by omega)
  have q53 : (q : ℝ) ≤ 2 ^ 53 := by exact_mod_cast (show q ≤ 2 ^ 53 by omega)
  have Bn : B ≤ 2 ^ 25 * U := by
    have h1 : wb ≤ (e - 28) * 2 ^ 52 + 2 ^ 52 := by omega
    have h2 : B ≤ wordVal ((e - 27 - 1) * 2 ^ 52 + 2 ^ 52) := by
      rw [hB]; exact wordVal_le (by omega)
    rw [wordVal_eq (by omega) (by norm_num) (.inl le_rfl)] at h2
    refine h2.trans_eq ?_
    rw [hU, show ((e - 27 : ℕ) : ℤ) - 1075 = ((e : ℤ) - 1075) - 27 by omega, zpow_sub₀ (by norm_num)]
    push_cast
    norm_num
    ring
  split_ifs with b0
  · rw [add_zero]
    have B0 : B = 0 := by rw [hB, b0, z]
    exact enclX_word ha (Nat.zero_le 1) (fun _ => by
      rw [B0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq A0.le, hA])
      (fun h => absurd h zero_ne_one)
  refine enclX_word ha le_rfl (fun h => absurd h one_ne_zero) fun _ => ⟨by omega, ?_, fun _ => ?_⟩
  · have B0 : 0 < B := by rw [hB, ← z]; exact wordVal_lt (Nat.pos_of_ne_zero b0)
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [← hA]; exact lt_add_of_pos_right _ (pow_pos B0 2)
  · have e1 : wordVal (wa + 1) = A + U := by
      rw [ew, add_assoc, wordVal_eq (by omega) (by omega) (.inl (by omega)), Nat.cast_add_one, Aq]
      ring
    rw [e1, Real.sqrt_lt' (add_pos A0 U0)]
    have h1 := pow_le_pow_left₀ (nn wb) Bn 2
    rw [← hB] at h1
    have h2 : 2 ^ 52 * U ≤ A := by rw [Aq]; exact mul_le_mul_of_nonneg_right q52 U0.le
    have h3 := mul_le_mul_of_nonneg_right h2 U0.le
    have U2 := mul_pos U0 U0
    rw [show (2 ^ 25 * U) ^ 2 = 2 ^ 50 * (U * U) by ring] at h1
    rw [show (A + U) ^ 2 = A ^ 2 + 2 * (A * U) + U * U by ring]
    linarith only [h1, h3, U2]

end Mathri.Hypot.F64.AnyMode.NoFma
