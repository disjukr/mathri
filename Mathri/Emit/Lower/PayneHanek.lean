/-
The Payne–Hanek reduction of the binary64 trigonometric functions on 64-bit words (`phRule`).

The programs (`Mathri.Sin.d1PHRIR`, `Mathri.Sin.nfPHRIR`) compute `P = m*W mod 2^192` in products of
32-bit halves, as the vectors must: a window `W` of six 32-bit limbs out of seven, two carry chains and
their columns. In scalar code three words of `W` out of four, and the high halves of two 64-bit products,
take a third of the instructions. The rule finds the bindings that compute `P` (`phOld`), and puts after
them the bindings that compute it on words (`phNew`), which the rest of the program reads in their place;
the printer drops the old ones, since nothing reads them.

`Tele` is a list of bindings, each in the context of those before it.
-/
module

public import Mathri.Emit.Lower.Rules
public import Mathri.Sin.F64.PH

@[expose] public section

namespace Mathri.Emit.Lower

open Mathri.IR FloatLib.Floats

/-! ## Bindings -/

/-- Bindings that extend the context `Γ` to `Δ`. -/
inductive Tele : List Ty → List Ty → Type where
  | nil {Γ : List Ty} : Tele Γ Γ
  | cons {Γ Δ : List Ty} {s : Ty} (nm : String) (e : Exp Γ s) (T : Tele (s :: Γ) Δ) : Tele Γ Δ
  | note {Γ Δ : List Ty} (n : Note) (T : Tele Γ Δ) : Tele Γ Δ

namespace Tele

/-- `e` under the bindings. -/
def wrap {t : Ty} : {Γ Δ : List Ty} → Tele Γ Δ → Exp Δ t → Exp Γ t
  | _, _, .nil, e => e
  | _, _, .cons nm a T, e => .let_ nm a (T.wrap e)
  | _, _, .note n T, e => .note n (T.wrap e)

/-- The values of the bindings. -/
def env (m : Mode) (pool : Nat → Binary32) : {Γ Δ : List Ty} → Tele Γ Δ → Env Γ → Env Δ
  | _, _, .nil, ρ => ρ
  | _, _, .cons _ a T, ρ => T.env m pool (.cons (a.evalM m pool ρ) ρ)
  | _, _, .note _ T, ρ => T.env m pool ρ

/-- Whether no binding fails. -/
def ok : {Γ Δ : List Ty} → Tele Γ Δ → Bool
  | _, _, .nil => true
  | _, _, .cons _ a T => !a.hasFail && T.ok
  | _, _, .note _ T => T.ok

theorem wrap_evalM {t : Ty} (m : Mode) (pool : Nat → Binary32) : {Γ Δ : List Ty} → (T : Tele Γ Δ) →
    (e : Exp Δ t) → (ρ : Env Γ) → (T.wrap e).evalM m pool ρ = e.evalM m pool (T.env m pool ρ)
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ _ T, e, _ => T.wrap_evalM m pool e _
  | _, _, .note _ T, e, ρ => T.wrap_evalM m pool e ρ

theorem wrap_failsP {t : Ty} (pool : Nat → Binary32) : {Γ Δ : List Ty} → (T : Tele Γ Δ) → T.ok = true →
    (e : Exp Δ t) → (ρ : Env Γ) → (T.wrap e).failsP pool ρ = e.failsP pool (T.env .nearest pool ρ)
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ a T, h, e, ρ => by
    simp only [ok, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [wrap, env, Exp.failsP, Exp.failsP_of_hasFail _ _ h.1, Bool.false_or,
      T.wrap_failsP pool h.2, Exp.evalM_nearest]
  | _, _, .note _ T, h, e, ρ => T.wrap_failsP pool h e ρ

/-- What stands under the bindings `T` in `e`, if `e` begins with them; the names and the remarks do not
count. -/
def take {t : Ty} : {Γ Δ : List Ty} → Tele Γ Δ → Exp Γ t → Option (Exp Δ t)
  | _, _, .nil, e => some e
  | _, _, .cons nm a T, .note _ e => (Tele.cons nm a T).take e
  | _, _, @Tele.cons _ _ s _ a T, @Exp.let_ _ s' _ _ a' b =>
    if h : s' = s then by
      subst h
      exact match same? a' a with
        | some _ => T.take b
        | none => none
    else none
  | _, _, _, _ => none
termination_by structural _ _ _ e => e

theorem take_same {t : Ty} {Γ : List Ty} (e : Exp Γ t) : ∀ {Δ : List Ty} (T : Tele Γ Δ) {r : Exp Δ t},
    T.take e = some r → (T.wrap r).Same e := by
  induction e with
  | note n e ih =>
    intro Δ T r h
    cases T with
    | nil => cases h; exact .refl _
    | note => simp [take] at h
    | cons nm a T =>
      have := ih (Tele.cons nm a T) h
      exact ⟨fun m p ρ => (this.1 m p ρ).trans rfl, fun p ρ => (this.2 p ρ).trans rfl⟩
  | @let_ _ s' _ nm' a' b _ ih =>
    intro Δ T r h
    cases T with
    | nil => cases h; exact .refl _
    | note => simp [take] at h
    | @cons _ _ s nm a T =>
      simp only [take] at h
      split at h
      · rename_i hs
        subst hs
        simp only at h
        split at h
        · rename_i hq _
          have hb := ih T h
          cases hq.down
          exact ⟨fun m p ρ => by simp only [wrap, Exp.evalM, hb.1],
            fun p ρ => by simp only [wrap, Exp.failsP, hb.2]⟩
        · cases h
      · cases h
  | _ =>
    intro Δ T r h
    cases T with
    | nil => cases h; exact .refl _
    | cons => simp [take] at h
    | note => simp [take] at h

end Tele

/-! ## The product -/

/-- The limbs of `B`, two in a word: the word `i` holds the limbs `i` and `i + 1`. -/
def phB : List (BitVec 64) :=
  (List.range 64).map fun i => Sin.d1PB.getD i 0 ||| Sin.d1PB.getD ((i + 1) % 64) 0 <<< 32

private theorem phB_spec : ∀ i < 64, (phB.getD i 0).toNat =
    (Sin.d1PB.getD i 0).toNat + 2 ^ 32 * (Sin.d1PB.getD ((i + 1) % 64) 0).toNat := by decide +kernel

private theorem d1PB_lt : ∀ i < 64, (Sin.d1PB.getD i 0).toNat < 2 ^ 32 := by decide +kernel

/-- The context of `phOld`. -/
abbrev PhCtx (Γ : List Ty) : List Ty := .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 ::
    .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 ::
    .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 ::
    .u64 :: .u64 :: .u64 :: .u64 :: .u32 :: .u64 :: .u64 :: Γ

/-- The variables `m`, `r` and `q` there. -/
def phM {Γ : List Ty} : Var (PhCtx Γ) .u64 := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))
@[inherit_doc phM] def phR {Γ : List Ty} : Var (PhCtx Γ) .u64 := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))))))))))))
@[inherit_doc phM] def phQ {Γ : List Ty} : Var (PhCtx Γ) .u32 := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))))))))))))

/-- The bindings of the programs, from the exponent to the product, in the context `[ax, …]`. -/
def phOld {Γ : List Ty} : Tele (.u64 :: Γ) (PhCtx Γ) :=
  .cons "sft" (.isub (.word (0x7fe#64)) (.shr (v# 0) 52)) <|
  .cons "q" (.trunc (.shr (v# 0) 5)) <|
  .cons "r" (.and (v# 1) (.word (0x1f#64))) <|
  .cons "b0" (.table "" Sin.d1PB (v# 1)) <|
  .cons "b1" (.table "" Sin.d1PB (.iadd (v# 2) (.word (1#32)))) <|
  .cons "b2" (.table "" Sin.d1PB (.iadd (v# 3) (.word (2#32)))) <|
  .cons "b3" (.table "" Sin.d1PB (.iadd (v# 4) (.word (3#32)))) <|
  .cons "b4" (.table "" Sin.d1PB (.iadd (v# 5) (.word (4#32)))) <|
  .cons "b5" (.table "" Sin.d1PB (.iadd (v# 6) (.word (5#32)))) <|
  .cons "b6" (.table "" Sin.d1PB (.iadd (v# 7) (.word (6#32)))) <|
  .cons "w0" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 7)) (.word (0xffffffff#64))) <|
  .cons "w1" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 8)) (.word (0xffffffff#64))) <|
  .cons "w2" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 9)) (.word (0xffffffff#64))) <|
  .cons "w3" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 10)) (.word (0xffffffff#64))) <|
  .cons "w4" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 11)) (.word (0xffffffff#64))) <|
  .cons "w5" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 12)) (.word (0xffffffff#64))) <|
  .cons "m" (.iadd (.and (v# 16) (.word (0xfffffffffffff#64))) (.word (0x10000000000000#64))) <|
  .cons "mh" (.shr (v# 0) 32) <|
  .cons "ml" (.and (v# 1) (.word (0xffffffff#64))) <|
  .cons "t0" (.imul (v# 0) (v# 8)) <|
  .cons "t1" (.iadd (.imul (v# 1) (v# 8)) (.shr (v# 0) 32)) <|
  .cons "t2" (.iadd (.imul (v# 2) (v# 8)) (.shr (v# 0) 32)) <|
  .cons "t3" (.iadd (.imul (v# 3) (v# 8)) (.shr (v# 0) 32)) <|
  .cons "t4" (.iadd (.imul (v# 4) (v# 8)) (.shr (v# 0) 32)) <|
  .cons "t5" (.iadd (.imul (v# 5) (v# 8)) (.shr (v# 0) 32)) <|
  .cons "u0" (.imul (v# 7) (v# 14)) <|
  .cons "u1" (.iadd (.imul (v# 8) (v# 14)) (.shr (v# 0) 32)) <|
  .cons "u2" (.iadd (.imul (v# 9) (v# 14)) (.shr (v# 0) 32)) <|
  .cons "u3" (.iadd (.imul (v# 10) (v# 14)) (.shr (v# 0) 32)) <|
  .cons "u4" (.iadd (.imul (v# 11) (v# 14)) (.shr (v# 0) 32)) <|
  .cons "c1" (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64)))) <|
  .cons "c2" (.iadd (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64)))) (.shr (v# 0) 32)) <|
  .cons "c3" (.iadd (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64)))) (.shr (v# 0) 32)) <|
  .cons "c4" (.iadd (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64)))) (.shr (v# 0) 32)) <|
  .cons "c5" (.iadd (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64)))) (.shr (v# 0) 32)) <|
  .cons "P0" (.iadd (.and (v# 15) (.word (0xffffffff#64))) (.shl (.and (v# 4) (.word (0xffffffff#64))) 32)) <|
  .cons "P1" (.iadd (.and (v# 4) (.word (0xffffffff#64))) (.shl (.and (v# 3) (.word (0xffffffff#64))) 32)) <|
  .cons "P2" (.iadd (.and (v# 3) (.word (0xffffffff#64))) (.shl (v# 2) 32)) .nil

/-- `P` on words, from the program's `m`, `r` and `q`: the last three bindings. -/
def phNew {Γ : List Ty} : Tele (PhCtx Γ) (.u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 ::
    .u64 :: .u64 :: .u64 :: PhCtx Γ) :=
  .note (.rem "The 128 bits of B from its limb q = sft >> 5 on, and the 128 after them.") <|
  .cons "B0" (.table "" phB (.var phQ)) <|
  .cons "B1" (.table "" phB (.iadd (.var phQ.succ) (.word 2#32))) <|
  .cons "B2" (.table "" phB (.iadd (.var phQ.succ.succ) (.word 4#32))) <|
  .cons "B3" (.table "" phB (.iadd (.var phQ.succ.succ.succ) (.word 6#32))) <|
  .note (.rem "The words of W: B shifted right by r = sft & 31.") <|
  .cons "W0" (.iadd (.shrv (v# 3) (.var phR.succ.succ.succ.succ))
    (.shlv (.shl (v# 2) 1) (.xor (.var phR.succ.succ.succ.succ) (.word 63#64)))) <|
  .cons "W1" (.iadd (.shrv (v# 3) (.var phR.succ.succ.succ.succ.succ))
    (.shlv (.shl (v# 2) 1) (.xor (.var phR.succ.succ.succ.succ.succ) (.word 63#64)))) <|
  .cons "W2" (.iadd (.shrv (v# 3) (.var phR.succ.succ.succ.succ.succ.succ))
    (.shlv (.shl (v# 2) 1) (.xor (.var phR.succ.succ.succ.succ.succ.succ) (.word 63#64)))) <|
  .note (.rem "\nF = m*W mod 2^192, m the 53-bit significand, as the words F0, F1 and F2.") <|
  .cons "L1" (.imul (.var phM.succ.succ.succ.succ.succ.succ.succ) (v# 1)) <|
  .cons "F0" (.imul (.var phM.succ.succ.succ.succ.succ.succ.succ.succ) (v# 3)) <|
  .cons "F1" (.iadd (v# 1) (.umulhi (.var phM.succ.succ.succ.succ.succ.succ.succ.succ.succ) (v# 4))) <|
  .cons "F2" (.iadd (.iadd (.imul (.var phM.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) (v# 3))
      (.umulhi (.var phM.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) (v# 4)))
    (.ite (.ult (v# 0) (v# 2)) (.word 1#64) (.word 0#64))) .nil

/-- The program's variables in the context of `phNew`: the last three are its `P`. -/
def phRen {Γ : List Ty} : Ren (.u64 :: .u64 :: .u64 :: Γ)
    (.u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) :=
  Ren.ext (Ren.ext (Ren.ext fun v => v.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ))

/-- The reduction on 32-bit halves (`phOld`), as the programs have it, on words (`phNew`). -/
def phRule : Rule := fun _ Γ _ e =>
  match Γ, e with
  | .bv 64 :: Γ, .let_ nm a b =>
    match (phOld (Γ := Γ)).take (.let_ nm a b) with
    | some r => phOld.wrap (phNew.wrap (r.rename phRen))
    | none => .let_ nm a b
  | _, e => e

/-! ## The proof -/

private theorem lo32 (a : BitVec 64) : (a &&& 0xffffffff#64).toNat = a.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- A limb of `W`, from two limbs of `B`. -/
private theorem limb (x y : BitVec 64) (r : ℕ) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (((y <<< 32 ||| x) >>> r) &&& 0xffffffff#64).toNat = (x.toNat + 2 ^ 32 * y.toNat) / 2 ^ r % 2 ^ 32 := by
  have h : (y <<< 32 ||| x).toNat = x.toNat + 2 ^ 32 * y.toNat := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]
  rw [lo32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]

/-- A word of `W`, from two words of `B` (the limbs `a, b` and `c, d`): its two limbs. -/
private theorem word (x y : BitVec 64) (a b c d r : ℕ) (hr : r < 32) (hx : x.toNat = a + 2 ^ 32 * b)
    (hy : y.toNat = c + 2 ^ 32 * d) (ha : a < 2 ^ 32) (_hb : b < 2 ^ 32) (_hc : c < 2 ^ 32) (_hd : d < 2 ^ 32) :
    (x >>> r + y <<< 1 <<< (63 - r)).toNat =
      (a + 2 ^ 32 * b) / 2 ^ r % 2 ^ 32 + 2 ^ 32 * ((b + 2 ^ 32 * c) / 2 ^ r % 2 ^ 32) := by
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hx, hy]
  interval_cases r <;> norm_num only <;> omega

/-- Words of one value are the same. -/
private theorem words_unique {a b c a' b' c' : BitVec 64}
    (h : (a.toNat + b.toNat * 2 ^ 64 + c.toNat * 2 ^ 128) % 2 ^ 192 =
      (a'.toNat + b'.toNat * 2 ^ 64 + c'.toNat * 2 ^ 128) % 2 ^ 192) : a = a' ∧ b = b' ∧ c = c' := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := a'.isLt; have := b'.isLt; have := c'.isLt
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

/-- The product on words. -/
private theorem prod64 (m W0 W1 W2 : BitVec 64) :
    let L1 := m * W1
    let P1 := L1 + BitVec.ofNat 64 (m.toNat * W0.toNat / 2 ^ 64)
    let P2 := m * W2 + BitVec.ofNat 64 (m.toNat * W1.toNat / 2 ^ 64) +
      (if P1.toNat < L1.toNat then 1#64 else 0#64)
    ((m * W0).toNat + P1.toNat * 2 ^ 64 + P2.toNat * 2 ^ 128) % 2 ^ 192 =
      m.toNat * (W0.toNat + W1.toNat * 2 ^ 64 + W2.toNat * 2 ^ 128) % 2 ^ 192 := by
  intro L1 P1 P2
  have hb : ∀ W : BitVec 64, m.toNat * W.toNat / 2 ^ 64 < 2 ^ 64 := fun W => by
    have := Nat.mul_lt_mul'' m.isLt W.isLt; omega
  have b0 := hb W0; have b1 := hb W1
  have hL : L1.toNat = m.toNat * W1.toNat % 2 ^ 64 := BitVec.toNat_mul ..
  have hP1 : P1.toNat = (L1.toNat + m.toNat * W0.toNat / 2 ^ 64) % 2 ^ 64 := by
    show (L1 + _).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b0]
  have hP2 : P2.toNat = (m.toNat * W2.toNat % 2 ^ 64 + m.toNat * W1.toNat / 2 ^ 64 +
      (if P1.toNat < L1.toNat then 1 else 0)) % 2 ^ 64 := by
    show (_ + _ + _ : BitVec 64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b1]
    split <;> simp [Nat.add_mod]
  rw [hP2, BitVec.toNat_mul,
    show m.toNat * (W0.toNat + W1.toNat * 2 ^ 64 + W2.toNat * 2 ^ 128) =
      m.toNat * W0.toNat + m.toNat * W1.toNat * 2 ^ 64 + m.toNat * W2.toNat * 2 ^ 128 by ring]
  generalize m.toNat * W0.toNat = X0 at *
  generalize m.toNat * W1.toNat = X1 at *
  generalize m.toNat * W2.toNat = X2 at *
  have := L1.isLt
  split <;> omega

private theorem idx (q : BitVec 32) (k : ℕ) :
    ((q + BitVec.ofNat 32 k).toNat % 64 + 1) % 64 = (q + BitVec.ofNat 32 (k + 1)).toNat % 64 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **Both ways give one `P`**: the words of `phNew` are those of `phOld`. -/
private theorem ph_words (ax : BitVec 64) :
    let sft := 0x7fe#64 - ax >>> 52
    let q : BitVec 32 := (sft >>> 5).setWidth 32
    let r := sft &&& 0x1f#64
    let m := (ax &&& 0xfffffffffffff#64) + 0x10000000000000#64
    let w := Sin.d1Win sft
    let B (k : ℕ) := phB.getD ((q + BitVec.ofNat 32 k).toNat % 64) 0
    let W (k : ℕ) := B k >>> (r.toNat % 64) + B (k + 2) <<< 1 <<< ((r ^^^ 63#64).toNat % 64)
    let P1 := m * W 2 + BitVec.ofNat 64 (m.toNat * (W 0).toNat / 2 ^ 64)
    Sin.d1Prod m w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 =
      (m * W 0, P1, m * W 4 + BitVec.ofNat 64 (m.toNat * (W 2).toNat / 2 ^ 64) +
        (if P1.toNat < (m * W 2).toNat then 1#64 else 0#64)) := by
  intro sft q r m w B W P1
  let b (k : ℕ) := Sin.d1PB.getD ((q + BitVec.ofNat 32 k).toNat % 64) 0
  have hr : r.toNat < 32 := by
    show (sft &&& 0x1f#64).toNat < 32
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have hx : (r ^^^ 63#64).toNat = 63 - r.toNat := by
    rw [BitVec.toNat_xor]; show r.toNat ^^^ 63 = _
    generalize r.toNat = n at hr ⊢
    interval_cases n <;> rfl
  have hb : ∀ k, (b k).toNat < 2 ^ 32 := fun k => d1PB_lt _ (Nat.mod_lt _ (by norm_num))
  have hB : ∀ k < 63, (B k).toNat = (b k).toNat + 2 ^ 32 * (b (k + 1)).toNat := fun k hk => by
    show (phB.getD _ 0).toNat = _
    rw [phB_spec _ (Nat.mod_lt _ (by norm_num)), idx q k]
  have hW : ∀ k < 60, (W k).toNat = ((b k).toNat + 2 ^ 32 * (b (k + 1)).toNat) / 2 ^ r.toNat % 2 ^ 32 +
      2 ^ 32 * (((b (k + 1)).toNat + 2 ^ 32 * (b (k + 2)).toNat) / 2 ^ r.toNat % 2 ^ 32) := fun k hk => by
    show (B k >>> (r.toNat % 64) + B (k + 2) <<< 1 <<< ((r ^^^ 63#64).toNat % 64)).toNat = _
    rw [hx, Nat.mod_eq_of_lt (by omega : r.toNat < 64), Nat.mod_eq_of_lt (by omega : 63 - r.toNat < 64)]
    exact word _ _ _ _ _ _ _ hr (hB k (by omega)) (hB (k + 2) (by omega)) (hb _) (hb _) (hb _) (hb _)
  have hq0 : q = q + BitVec.ofNat 32 0 := by simp
  have hl : ∀ k, (((b (k + 1) <<< 32 ||| b k) >>> (r.toNat % 64)) &&& 0xffffffff#64).toNat =
      ((b k).toNat + 2 ^ 32 * (b (k + 1)).toNat) / 2 ^ r.toNat % 2 ^ 32 := fun k => by
    rw [limb _ _ _ (hb _) (hb _), Nat.mod_eq_of_lt (by omega : r.toNat < 64)]
  have hw : w = (((b 1 <<< 32 ||| b 0) >>> (r.toNat % 64)) &&& 0xffffffff#64,
      ((b 2 <<< 32 ||| b 1) >>> (r.toNat % 64)) &&& 0xffffffff#64,
      ((b 3 <<< 32 ||| b 2) >>> (r.toNat % 64)) &&& 0xffffffff#64,
      ((b 4 <<< 32 ||| b 3) >>> (r.toNat % 64)) &&& 0xffffffff#64,
      ((b 5 <<< 32 ||| b 4) >>> (r.toNat % 64)) &&& 0xffffffff#64,
      ((b 6 <<< 32 ||| b 5) >>> (r.toNat % 64)) &&& 0xffffffff#64) := by
    have h0 : b 0 = Sin.d1PB.getD (q.toNat % 64) 0 := by
      show Sin.d1PB.getD ((q + BitVec.ofNat 32 0).toNat % 64) 0 = _
      rw [← hq0]
    rw [h0]; rfl
  have hm : m.toNat < 2 ^ 53 := by
    show ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat < _
    have h : (ax &&& 0xfffffffffffff#64).toNat ≤ 0xfffffffffffff := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    rw [BitVec.toNat_add]; exact lt_of_le_of_lt (Nat.mod_le _ _) (by
      show _ + 0x10000000000000 < _; omega)
  have lt32 : ∀ k, (((b (k + 1) <<< 32 ||| b k) >>> (r.toNat % 64)) &&& 0xffffffff#64).toNat < 2 ^ 32 :=
    fun k => by rw [hl]; exact Nat.mod_lt _ (by norm_num)
  have key := Sin.d1Prod_spec m _ _ _ _ _ _ hm (lt32 0) (lt32 1) (lt32 2) (lt32 3) (lt32 4) (lt32 5)
  have new := prod64 m (W 0) (W 2) (W 4)
  simp only at new
  rw [hW 0 (by norm_num), hW 2 (by norm_num), hW 4 (by norm_num)] at new
  rw [hl, hl, hl, hl, hl, hl] at key
  rw [hw]
  obtain ⟨e0, e1, e2⟩ := words_unique (key.trans ((congrArg (m.toNat * · % 2 ^ 192) (by ring)).trans new.symm))
  rw [← hW 0 (by norm_num)] at e1 e2
  rw [← hW 2 (by norm_num)] at e2
  exact Prod.ext e0 (Prod.ext e1 e2)

attribute [local irreducible] Sin.d1PB phB

private theorem d1PB_length : Sin.d1PB.length = 64 := by decide +kernel
private theorem phB_length : phB.length = 64 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem ph_agree {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ρ : Env (.u64 :: Γ)) :
    Ren.Agree phRen (phOld.env m pool ρ) (phNew.env m pool (phOld.env m pool ρ)) := by
  cases ρ with | cons ax ρ =>
  have h := ph_words ax
  simp only [Sin.d1Win, Sin.d1Prod, Prod.mk.injEq, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h
  obtain ⟨h0, h1, h2⟩ := h
  intro t v
  simp only [phOld, phNew, Tele.env, Exp.evalM, Env.get, d1PB_length, phB_length, phM, phR, phQ,
    decide_eq_true_eq]
  match v with
  | .zero => simp only [phRen, Ren.ext, Env.get]; exact h2.symm
  | .succ .zero => simp only [phRen, Ren.ext, Env.get]; exact h1.symm
  | .succ (.succ .zero) => simp only [phRen, Ren.ext, Env.get]; exact h0.symm
  | .succ (.succ (.succ v)) => simp only [phRen, Ren.ext, Env.get]

private theorem phOld_ok {Γ : List Ty} : (phOld (Γ := Γ)).ok = true := rfl
private theorem phNew_ok {Γ : List Ty} : (phNew (Γ := Γ)).ok = true := rfl

theorem phRule_good : Good phRule := by
  intro cold Γ t e
  unfold phRule
  split
  · split
    · rename_i r hr
      refine Exp.Same.trans ⟨fun m pool ρ => ?_, fun pool ρ => ?_⟩ (Tele.take_same _ _ hr)
      · rw [Tele.wrap_evalM, Tele.wrap_evalM, Tele.wrap_evalM]
        exact r.rename_evalM m pool _ _ _ (ph_agree m pool ρ)
      · rw [Tele.wrap_failsP _ _ phOld_ok, Tele.wrap_failsP _ _ phNew_ok, Tele.wrap_failsP _ _ phOld_ok]
        exact r.rename_failsP pool _ _ _ (ph_agree .nearest pool ρ)
    · exact .refl _
  · exact .refl _

end Mathri.Emit.Lower
