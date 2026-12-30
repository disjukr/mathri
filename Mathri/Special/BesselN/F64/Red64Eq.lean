/-
The Payne–Hanek reduction with 64-bit words computes what the one of `sin` without FMA does (`phRIR_eval`): the words of the window are those of
its six halves, and both products are the same number below `2^192`.
-/
module

public import Mathri.Special.BesselN.F64.Red64
public import Mathri.Sin.F64.NoFma.PHR
import Mathri.Sin.F64.PH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.Sin Mathri.F64 Mathri.NoFma FloatLib.Floats

/-- The three words of the window, from `sft = 2046 - e`. -/
def win64 (sft : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let q : BitVec 32 := (sft >>> 5).setWidth 32
  let r := sft &&& 0x1f#64
  let b0 := d1PB.getD (q.toNat % 64) 0
  let b1 := d1PB.getD ((q + 1#32).toNat % 64) 0
  let b2 := d1PB.getD ((q + 2#32).toNat % 64) 0
  let b3 := d1PB.getD ((q + 3#32).toNat % 64) 0
  let b4 := d1PB.getD ((q + 4#32).toNat % 64) 0
  let b5 := d1PB.getD ((q + 5#32).toNat % 64) 0
  let b6 := d1PB.getD ((q + 6#32).toNat % 64) 0
  let s := (32#64 - r).toNat % 64
  let r := r.toNat % 64
  (((b1 <<< 32 ||| b0) >>> r) ||| ((b2 <<< 32) <<< s), ((b3 <<< 32 ||| b2) >>> r) ||| ((b4 <<< 32) <<< s),
    ((b5 <<< 32 ||| b4) >>> r) ||| ((b6 <<< 32) <<< s))

/-- `m·W mod 2^192`. -/
def prod64 (m W0 W1 W2 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let l1 := m * W1
  let P1 := l1 + BitVec.ofNat 64 (m.toNat * W0.toNat / 2 ^ 64)
  (m * W0, P1, m * W2 + BitVec.ofNat 64 (m.toNat * W1.toNat / 2 ^ 64) + if decide (P1.toNat < l1.toNat) = true then 1#64 else 0#64)

/-- `d1PHI` with 64-bit words. -/
def phI64 (ax : BitVec 64) : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let W := win64 (2046#64 - (ax >>> 52))
  let P := prod64 ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) W.1 W.2.1 W.2.2
  d1Chunks P.1 P.2.1 P.2.2

private def winOK (s : ℕ) : Bool :=
  let w := d1Win (BitVec.ofNat 64 s)
  let W := win64 (BitVec.ofNat 64 s)
  decide (w.1.toNat < 2 ^ 32) && decide (w.2.1.toNat < 2 ^ 32) && decide (w.2.2.1.toNat < 2 ^ 32) && decide (w.2.2.2.1.toNat < 2 ^ 32) &&
    decide (w.2.2.2.2.1.toNat < 2 ^ 32) && decide (w.2.2.2.2.2.toNat < 2 ^ 32) && decide (W.1.toNat = w.1.toNat + w.2.1.toNat * 2 ^ 32) &&
    decide (W.2.1.toNat = w.2.2.1.toNat + w.2.2.2.1.toNat * 2 ^ 32) && decide (W.2.2.toNat = w.2.2.2.2.1.toNat + w.2.2.2.2.2.toNat * 2 ^ 32)

set_option maxRecDepth 100000 in
private theorem win_all : (List.range 1050).all winOK = true := by decide +kernel

private theorem prod_nat (A B C : ℕ) (hA : A < 2 ^ 128) :
    (A % 2 ^ 64 + (B % 2 ^ 64 + A / 2 ^ 64 % 2 ^ 64) % 2 ^ 64 * 2 ^ 64 + ((C % 2 ^ 64 + B / 2 ^ 64 % 2 ^ 64) % 2 ^ 64 +
      if (B % 2 ^ 64 + A / 2 ^ 64 % 2 ^ 64) % 2 ^ 64 < B % 2 ^ 64 then 1 else 0) % 2 ^ 64 * 2 ^ 128) % 2 ^ 192 =
      (A + B * 2 ^ 64 + C * 2 ^ 128) % 2 ^ 192 := by
  split <;> omega

private theorem prod64_nat (m a b c : BitVec 64) :
    ((prod64 m a b c).1.toNat + (prod64 m a b c).2.1.toNat * 2 ^ 64 + (prod64 m a b c).2.2.toNat * 2 ^ 128) % 2 ^ 192 =
      (m.toNat * a.toNat + m.toNat * b.toNat * 2 ^ 64 + m.toNat * c.toNat * 2 ^ 128) % 2 ^ 192 := by
  have h : m.toNat * a.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' m.isLt a.isLt
  rw [← prod_nat (m.toNat * a.toNat) (m.toNat * b.toNat) (m.toNat * c.toNat) (by omega)]
  have e : ∀ p : Prop, [Decidable p] → (if p then 1#64 else 0#64).toNat = if p then 1 else 0 := fun p _ => by split <;> rfl
  simp only [prod64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, e, decide_eq_true_eq]

private theorem sig_lt (ax : BitVec 64) : ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat < 2 ^ 53 := by
  have e : (0x10000000000000#64).toNat = 2 ^ 52 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e]
  omega

private theorem sft_nat {ax : BitVec 64} (h2 : ax.toNat / 2 ^ 52 ≤ 2046) : (2046#64 - (ax >>> 52)).toNat = 2046 - ax.toNat / 2 ^ 52 := by
  have e : (2046#64).toNat = 2046 := rfl
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]
  omega

/-- The words of a number below `2^192`. -/
private theorem words_eq {a b c a' b' c' : BitVec 64} (h : (a.toNat + b.toNat * 2 ^ 64 + c.toNat * 2 ^ 128) % 2 ^ 192 =
    (a'.toNat + b'.toNat * 2 ^ 64 + c'.toNat * 2 ^ 128) % 2 ^ 192) : a = a' ∧ b = b' ∧ c = c' := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := a'.isLt; have := b'.isLt; have := c'.isLt
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩ <;> omega

private theorem sum_nat (m a b c d e f : ℕ) : m * (a + b * 2 ^ 32) + m * (c + d * 2 ^ 32) * 2 ^ 64 + m * (e + f * 2 ^ 32) * 2 ^ 128 =
    m * (a + b * 2 ^ 32 + c * 2 ^ 64 + d * 2 ^ 96 + e * 2 ^ 128 + f * 2 ^ 160) := by ring

private theorem prod_eq {m W0 W1 W2 w0 w1 w2 w3 w4 w5 : BitVec 64} (hm : m.toNat < 2 ^ 53) (h0 : w0.toNat < 2 ^ 32) (h1 : w1.toNat < 2 ^ 32)
    (h2 : w2.toNat < 2 ^ 32) (h3 : w3.toNat < 2 ^ 32) (h4 : w4.toNat < 2 ^ 32) (h5 : w5.toNat < 2 ^ 32) (e0 : W0.toNat = w0.toNat + w1.toNat * 2 ^ 32)
    (e1 : W1.toNat = w2.toNat + w3.toNat * 2 ^ 32) (e2 : W2.toNat = w4.toNat + w5.toNat * 2 ^ 32) :
    prod64 m W0 W1 W2 = d1Prod m w0 w1 w2 w3 w4 w5 := by
  have p := d1Prod_spec m _ _ _ _ _ _ hm h0 h1 h2 h3 h4 h5
  have q := prod64_nat m W0 W1 W2
  rw [e0, e1, e2, sum_nat, ← p] at q
  obtain ⟨k0, k1, k2⟩ := words_eq q
  exact Prod.ext k0 (Prod.ext k1 k2)

theorem phI64_eq {ax : BitVec 64} (h1 : 997 ≤ ax.toNat / 2 ^ 52) (h2 : ax.toNat / 2 ^ 52 ≤ 2046) : phI64 ax = d1PHI ax := by
  have hs := sft_nat h2
  have w := List.all_eq_true.1 win_all _ (List.mem_range.2 (show 2046 - ax.toNat / 2 ^ 52 < 1050 by omega))
  rw [← hs, winOK, BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
  have hm := sig_lt ax
  unfold phI64 d1PHI
  generalize 2046#64 - (ax >>> 52) = s at w ⊢
  generalize (ax &&& 0xfffffffffffff#64) + 0x10000000000000#64 = m at hm ⊢
  generalize d1Win s = v at w ⊢
  generalize win64 s = W at w ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at w ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, e0⟩, e1⟩, e2⟩ := w
  rw [prod_eq hm a0 a1 a2 a3 a4 a5 e0 e1 e2]

set_option maxRecDepth 1000000 in
/-- **The program computes the reduction of `sin` without FMA**, for `|x| ≥ 2^-26`. -/
theorem phRIR_eval {Γ : List Ty} {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (ρ : Env Γ) :
    (phRIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) ρ) =
      ((nfPHR x).1, (nfPHR x).2.1, (nfPHR x).2.2, ()) := by
  obtain ⟨h1, h2, -⟩ := nf_word hx hlo
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat / 2 ^ 52 = ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  unfold nfPHR
  rw [← phI64_eq (by rw [e]; exact h1) (by rw [e]; exact h2)]
  simp only [phRIR, Exp.evalP, Env.pushT, Env.get]
  rfl

end Mathri.Special.BesselN.F64
