/-
The entries of a table's row. A program reads them as `T[r + k]` with `r = i * 2^s` and `k < 2^s`, and an
index is taken modulo the table's length. Masking the sum hides from a compiler that the entries of a row
lie side by side: it computes the index of each. `rowHook` masks the start of the row instead,
`T[(r & (len - 2^s)) + k]`, the same entry, whose index is in the table without another mask; the printers
write `(T + (r & (len - 2^s)))[k]`.
-/
module

public import Mathri.Emit.Lower.Env

@[expose] public section

namespace Mathri.Emit.Lower

open Mathri.IR FloatLib.Floats

variable {Γ : List Ty}

/-- The number of trailing zeros of `x`, at most `n`. -/
def tz : (n x : Nat) → Nat
  | 0, _ => 0
  | n + 1, x => if x % 2 = 0 then tz n (x / 2) + 1 else 0

theorem tz_dvd : ∀ n x : Nat, 2 ^ tz n x ∣ x
  | 0, x => by simp [tz]
  | n + 1, x => by
    unfold tz
    split
    · rename_i h
      obtain ⟨y, hy⟩ := tz_dvd n (x / 2)
      exact ⟨y, by rw [Nat.pow_succ, Nat.mul_right_comm, ← hy]; omega⟩
    · simp

/-- How many low bits of a word are known to be zero. -/
def lowZ {t : Ty} (D : Defs Γ) : Exp Γ t → Nat
  | .var i => match D.look i with
    | some (.shl _ s) => s
    | _ => 0
  | @Exp.word _ n w => tz n w.toNat
  | .shl a k => lowZ D a + k
  | .zext a | .trunc a | .note _ a => lowZ D a
  | .and a b => Nat.max (lowZ D a) (lowZ D b)
  | .iadd a b => Nat.min (lowZ D a) (lowZ D b)
  | .imul a b => lowZ D a + lowZ D b
  | _ => 0

/-- What `lowZ` says of a value: a word is a multiple of `2^k`. -/
def Mult (k : Nat) : {t : Ty} → t.denote → Prop
  | .bv _, x => 2 ^ k ∣ BitVec.toNat x
  | _, _ => True

private theorem dvd_mod {k n x : Nat} (h : 2 ^ k ∣ x) : 2 ^ k ∣ x % 2 ^ n := by
  by_cases hk : k ≤ n
  · exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hk)).2 h
  · rw [Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (by omega)).trans h)]; exact Nat.dvd_zero _

private theorem mult_zero {t : Ty} (x : t.denote) : Mult 0 x := by
  cases t <;> simp [Mult]

theorem lowZ_spec {D : Defs Γ} {m : Mode} {pool : Nat → Binary32} {ρ : Env Γ} (h : D.Ok m pool ρ) {t : Ty}
    (e : Exp Γ t) : Mult (lowZ D e) (e.evalM m pool ρ) := by
  induction e with
  | var i =>
    unfold lowZ
    split
    · rename_i hl
      have := (h.look _ _ hl).1
      simp only [Exp.evalM] at this ⊢
      rw [← this]
      simp only [Mult, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact dvd_mod (Nat.dvd_mul_left _ _)
    · exact mult_zero _
  | word w => exact tz_dvd _ _
  | shl a k ih =>
    simp only [Mult, lowZ, Exp.evalM, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at ih ⊢
    exact dvd_mod (by rw [Nat.pow_add]; exact Nat.mul_dvd_mul_right (ih h) _)
  | zext a ih =>
    simp only [Mult, lowZ, Exp.evalM, BitVec.toNat_setWidth] at ih ⊢
    exact dvd_mod (ih h)
  | trunc a ih =>
    simp only [Mult, lowZ, Exp.evalM, BitVec.toNat_setWidth] at ih ⊢
    exact dvd_mod (ih h)
  | note _ a ih => exact ih h
  | and a b iha ihb =>
    simp only [Mult, lowZ, Exp.evalM, BitVec.toNat_and] at iha ihb ⊢
    have key : ∀ {k : Nat} {x y : Nat}, 2 ^ k ∣ x → 2 ^ k ∣ x &&& y := fun {k x y} hx =>
      Nat.dvd_of_mod_eq_zero (by rw [Nat.and_mod_two_pow, Nat.mod_eq_zero_of_dvd hx, Nat.zero_and])
    rcases Nat.le_total (lowZ D a) (lowZ D b) with hk | hk
    · rw [show Nat.max (lowZ D a) (lowZ D b) = lowZ D b from Nat.max_eq_right hk, Nat.and_comm]; exact key (ihb h)
    · rw [show Nat.max (lowZ D a) (lowZ D b) = lowZ D a from Nat.max_eq_left hk]; exact key (iha h)
  | iadd a b iha ihb =>
    simp only [Mult, lowZ, Exp.evalM, BitVec.toNat_add] at iha ihb ⊢
    exact dvd_mod (Nat.dvd_add ((Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)).trans (iha h))
      ((Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)).trans (ihb h)))
  | imul a b iha ihb =>
    simp only [Mult, lowZ, Exp.evalM, BitVec.toNat_mul] at iha ihb ⊢
    exact dvd_mod (by rw [Nat.pow_add]; exact Nat.mul_dvd_mul (iha h) (ihb h))
  | _ => exact mult_zero _

/-- `r` and `k` in `r + k`, `k` a constant; a variable is itself and 0. -/
def addOf {n : Nat} : Exp Γ (.bv n) → Option (Exp Γ (.bv n) × BitVec n)
  | .iadd r b => match b with
    | .word k => some (r, k)
    | _ => none
  | .var i => some (.var i, 0#n)
  | _ => none

/-- `e` is `r + k`, and fails as `r` does. -/
def IsAdd {n : Nat} (e r : Exp Γ (.bv n)) (k : BitVec n) : Prop :=
  (∀ (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ), e.evalM m pool ρ = r.evalM m pool ρ + k) ∧
    ∀ (pool : Nat → Binary32) (ρ : Env Γ), e.failsP pool ρ = r.failsP pool ρ

theorem addOf_spec {n : Nat} {e r : Exp Γ (.bv n)} {k : BitVec n} (h : addOf e = some (r, k)) : IsAdd e r k := by
  unfold addOf at h
  split at h
  · split at h <;> cases h
    exact ⟨fun _ _ _ => rfl, fun _ _ => by simp [Exp.failsP]⟩
  · cases h
    exact ⟨fun _ _ _ => (BitVec.add_zero _).symm, fun _ _ => rfl⟩
  · cases h

/-- `addOf` of an index, through the low word of a 64-bit one. -/
def sumOf {n : Nat} : Exp Γ (.bv n) → Option (Exp Γ (.bv n) × BitVec n)
  | .trunc a => (addOf a).map fun q => (.trunc q.1, q.2.setWidth 32)
  | e => addOf e

theorem sumOf_spec {n : Nat} {i r : Exp Γ (.bv n)} {k : BitVec n} (h : sumOf i = some (r, k)) : IsAdd i r k := by
  unfold sumOf at h
  split at h
  · obtain ⟨⟨r', k'⟩, hq, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    have := addOf_spec hq
    exact ⟨fun m pool ρ => by simp only [Exp.evalM, this.1]; exact BitVec.setWidth_add _ _ (by omega),
      fun pool ρ => by simp only [Exp.failsP, this.2]⟩
  · exact addOf_spec h

/-- `r`, `m` and `k` in `(r & m) + k` or `r & m`, `m` and `k` constants. -/
def startOf {n : Nat} (i : Exp Γ (.bv n)) : Option (Exp Γ (.bv n) × Nat × Nat) :=
  match addOf i with
  | some (q, k) => (go q).map fun x => (x.1, x.2, k.toNat)
  | none => (go i).map fun x => (x.1, x.2, 0)
where
  go : Exp Γ (.bv n) → Option (Exp Γ (.bv n) × Nat)
    | .and r w => match w with
      | .word m => some (r, m.toNat)
      | _ => none
    | _ => none

/-- The index `i` of an entry of a table of `len` words, the start of its row masked and not the sum,
if the low bits of the start are known to be zero. An index known to be in the table stays, but with
`all`. -/
def rowIx (all : Bool) (D : Defs Γ) (len : Nat) (i : Exp Γ .u32) : Exp Γ .u32 :=
  match sumOf i with
  | none => i
  | some (r, k) =>
    let l := Nat.log2 len
    let s := Nat.min (lowZ D r) l
    if (all || len ≤ maxE i D.max) && 0 < s && k.toNat < 2 ^ s && len == 2 ^ l && l ≤ 32 then
      let q := Exp.and r (.word (BitVec.ofNat 32 (2 ^ l - 2 ^ s)))
      if k = 0#32 then q else .iadd q (.word k)
    else if k = 0#32 then r else i

/-- The mask of a row's start. -/
private theorem and_row {l s x : Nat} (hs : s ≤ l) (hx : 2 ^ s ∣ x) : x &&& (2 ^ l - 2 ^ s) = x % 2 ^ l := by
  obtain ⟨q, rfl⟩ := hx
  have hl : 2 ^ l = 2 ^ s * 2 ^ (l - s) := by rw [← Nat.pow_add]; congr 1; omega
  have e : 2 ^ l - 2 ^ s = (2 ^ (l - s) - 1) <<< s := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, hl, Nat.one_mul, Nat.mul_comm]
  rw [e, Nat.mul_comm (2 ^ s) q, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, hl, Nat.mul_comm (2 ^ s), Nat.mul_mod_mul_right]

private theorem row_mod {l s : Nat} {x k : BitVec 32} (hs : s ≤ l) (hl : l ≤ 32) (hx : 2 ^ s ∣ x.toNat) :
    ((x &&& BitVec.ofNat 32 (2 ^ l - 2 ^ s)) + k).toNat % 2 ^ l = (x + k).toNat % 2 ^ l := by
  have h1 : 2 ^ l - 2 ^ s < 2 ^ 32 := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) hl
    have := Nat.two_pow_pos s
    omega
  have hd : 2 ^ l ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, and_row hs hx,
    Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]

theorem rowIx_eval {all : Bool} {D : Defs Γ} {len : Nat} (i : Exp Γ .u32) {m : Mode} {pool : Nat → Binary32}
    {ρ : Env Γ} (h : D.Ok m pool ρ) :
    ((rowIx all D len i).evalM m pool ρ : BitVec 32).toNat % len = (i.evalM m pool ρ : BitVec 32).toNat % len := by
  unfold rowIx
  split
  · rfl
  · rename_i r k hi
    have he := (sumOf_spec hi).1 m pool ρ
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hx : 2 ^ Nat.min (lowZ D r) (Nat.log2 len) ∣ (r.evalM m pool ρ : BitVec 32).toNat :=
        (Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)).trans (lowZ_spec h r)
      have hm := row_mod (k := k) (Nat.min_le_right (lowZ D r) (Nat.log2 len)) hc.2 hx
      rw [← hc.1.2] at hm
      split
      · rename_i hk
        subst hk
        rw [he, ← hm, BitVec.add_zero, ← hc.1.2]
        rfl
      · rw [he, ← hm, ← hc.1.2]
        rfl
    · split
      · rename_i hk
        rw [he, hk, BitVec.add_zero]
      · rfl

theorem rowIx_fails {all : Bool} {D : Defs Γ} {len : Nat} (i : Exp Γ .u32) (pool : Nat → Binary32) (ρ : Env Γ) :
    (rowIx all D len i).failsP pool ρ = i.failsP pool ρ := by
  unfold rowIx
  split
  · rfl
  · rename_i r k hi
    have he := (sumOf_spec hi).2 pool ρ
    dsimp only
    split
    · split <;> simp [Exp.failsP, he]
    · split
      · exact he.symm
      · rfl

/-- Rows read by their starts; of a word whose low `s` bits are zero, `x = (x >> s) << s` is kept. -/
def rowHook (all : Bool) : Hook where
  node := fun D e => match e with
    | .table nm ws i => .table nm ws (rowIx all D ws.length i)
    | e => e
  keep := fun {_ s} D e => match s with
    | .bv _ => if lowZ D e = 0 then none else some (.shl (.shr (.var .zero) (lowZ D e)) (lowZ D e))
    | _ => none

theorem rowHook_sound (all : Bool) : (rowHook all).Sound where
  eval := fun D e m pool ρ h => by
    unfold rowHook; dsimp only; split
    · simp only [Exp.evalM, rowIx_eval _ h]
    · rfl
  fails := fun D e pool ρ _ => by
    unfold rowHook; dsimp only; split
    · simp only [Exp.failsP, rowIx_fails]
    · rfl
  keep := fun {_ _} D e d m pool ρ h hd => by
    unfold rowHook at hd; dsimp only at hd
    split at hd
    · split at hd
      · cases hd
      · cases hd
        refine ⟨BitVec.eq_of_toNat_eq ?_, rfl⟩
        have hx := lowZ_spec h (by assumption)
        simp only [Exp.evalM, Env.get, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
          Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel hx]
        exact Nat.mod_eq_of_lt (BitVec.isLt _)
    · cases hd

/-- A program with the entries of its tables' rows read from the start of the row (`all`: those too whose
index is known to be in the table), for the printers. -/
def rows {t : Ty} (all : Bool) (e : Exp Γ t) : Exp Γ t := walk (rowHook all) .empty e

theorem rows_same {t : Ty} (all : Bool) (e : Exp Γ t) : (rows all e).Same e := walk_same (rowHook_sound all) e

end Mathri.Emit.Lower
