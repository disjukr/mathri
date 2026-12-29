/-
Gadgets for the word programs (`Mathri.IR.Lin`) of the special functions' accurate paths: the leading bit of 8
limbs (`gLg256`) and the right shift by a variable amount (`gShrVar`).

`Mathri.Lgamma.F64.CR.LinBits` has the same ones, on top of what its own accurate path needs.
-/
module

public import Mathri.IR.LinLong

@[expose] public section

namespace Mathri.Special.Lin

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The leading bit -/

/-- One step of the binary search for the leading bit: when `⌊w/2^k⌋ ≠ 0` go to it and count
`k`. -/
def gLog2Go (zr : ℕ) : List ℕ → ℕ → ℕ → Gen ℕ
  | [], _, r => pure r
  | k :: ks, w, r => do
      let t ⇐ Gen.emit (.shr w k)
      let nz ⇐ Gen.emit (.ltu zr t)
      let w' ⇐ Gen.emit (.sel nz t w)
      let ck ⇐ Gen.emit (.const (ow k))
      let z ⇐ Gen.emit (.sel nz ck zr)
      let r' ⇐ Gen.emit (.add r z)
      gLog2Go zr ks w' r'

/-- The leading bit of the word `w < 2^32` (`0` for `0`). -/
def gLog2 (zr w : ℕ) : Gen ℕ := gLog2Go zr [16, 8, 4, 2, 1] w zr

theorem log2_shift {n k : ℕ} (h : n / 2 ^ k ≠ 0) : Nat.log2 n = k + Nat.log2 (n / 2 ^ k) := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have h1 : 2 ^ k ≤ n := by
    by_contra hc; exact h (Nat.div_eq_of_lt (by omega))
  have hk : k ≤ Nat.log2 n := (Nat.le_log2 hn).2 h1
  have h2 : Nat.log2 (n / 2 ^ k) = Nat.log2 n - k := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base_pow]
  omega

private theorem gLog2Go_spec (ρ₀ : Env Γ₀) {zr : ℕ} : ∀ (ks : List ℕ) (w r W R : ℕ),
    (∀ k ∈ ks, k < 64) → W < 2 ^ (ks.sum + 1) → W < 2 ^ 32 → R + ks.sum < 2 ^ 32 →
    (∀ k ∈ ks.head?, k + 1 = ks.sum - k + 1 + 1 ∨ True) →
    ks = [16, 8, 4, 2, 1].drop (5 - ks.length) → ks.length ≤ 5 →
    Spec ρ₀ (gLog2Go zr ks w r)
      (fun vs => Has vs zr (ow 0) ∧ Has vs w (ow W) ∧ Has vs r (ow R))
      (fun o vs => Has vs o (ow (R + Nat.log2 W)))
  | [], w, r, W, R, _, hW, _, _, _, _, _ => by
      have h0 : Nat.log2 W = 0 := by
        have : W < 2 := by simpa using hW
        interval_cases W <;> decide
      unfold gLog2Go
      exact Spec.pure fun vs h => by rw [h0, Nat.add_zero]; exact h.2.2
  | k :: ks, w, r, W, R, hk, hW, hW32, hR, _, hs, hl => by
      have hk64 : k < 64 := hk k (by simp)
      have hsum : (k :: ks).sum = k + ks.sum := List.sum_cons
      have hks : ks = [16, 8, 4, 2, 1].drop (5 - ks.length) ∧ ks.length ≤ 5 ∧ k = ks.sum + 1 := by
        have hl' : ks.length ≤ 4 := by simp only [List.length_cons] at hl; omega
        rw [List.length_cons] at hs
        interval_cases h : ks.length <;> simp [List.drop] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;>
          simp
      obtain ⟨hks1, hks2, hks3⟩ := hks
      set t := W / 2 ^ k with ht
      set W' := if t = 0 then W else t with hW'
      have hW'lt : W' < 2 ^ (ks.sum + 1) := by
        rw [← hks3]
        rw [hW']; split_ifs with h
        · rcases Nat.lt_or_ge W (2 ^ k) with h' | h'
          · exact h'
          · exact absurd h (Nat.div_pos h' (by positivity)).ne'
        · rw [ht, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
          rw [hsum] at hW
          exact lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hW'32 : W' < 2 ^ 32 := by
        rw [hW']; split_ifs
        · exact hW32
        · exact lt_of_le_of_lt (Nat.div_le_self _ _) hW32
      have hlog : (if t = 0 then 0 else k) + Nat.log2 W' = Nat.log2 W := by
        rw [hW']; split_ifs with h
        · rw [Nat.zero_add]
        · rw [ht] at h ⊢; exact (log2_shift h).symm
      have hRb : (if t = 0 then 0 else k) ≤ k := by split_ifs <;> omega
      unfold gLog2Go
      refine Spec.start fun vs0 ⟨hz, hw, hr⟩ => ?_
      refine Spec.emit_step (w := ow t)
        (fun vs hv => by rw [sem_shr (hw.mono hv), ow_shr (by omega)]) fun a vs1 e1 ha => ?_
      have htlt : t < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      refine Spec.emit_step (w := ow (if 0 < t then 1 else 0))
        (fun vs hv => by
          rw [sem_ltu (hz.mono (by ext_tac)) (ha.mono hv), ow_ltu (by norm_num) htlt])
        fun nz vs2 e2 hnz => ?_
      have hsel : ∀ (x y : BitVec 64),
          (if 0 < (ow (if 0 < t then 1 else 0)).toNat then x else y) = if t = 0 then y else x := by
        intro x y
        rcases Nat.eq_zero_or_pos t with h | h
        · simp [h]
        · simp [h, h.ne']
      refine Spec.emit_step (w := ow W')
        (fun vs hv => by
          rw [sem_sel (hnz.mono hv) (ha.mono (by ext_tac)) (hw.mono (by ext_tac)), hsel, hW']
          split_ifs <;> rfl) fun w' vs3 e3 hw' => ?_
      refine Spec.emit_step (w := ow k) (fun _ _ => rfl) fun ck vs4 e4 hck => ?_
      refine Spec.emit_step (w := ow (if t = 0 then 0 else k))
        (fun vs hv => by
          rw [sem_sel (hnz.mono (by ext_tac)) (hck.mono hv) (hz.mono (by ext_tac)), hsel]
          split_ifs <;> rfl) fun z vs5 e5 hz5 => ?_
      refine Spec.emit_step (w := ow (R + if t = 0 then 0 else k))
        (fun vs hv => by rw [sem_add (hr.mono (by ext_tac)) (hz5.mono hv), ow_add])
        fun r' vs6 e6 hr' => ?_
      refine Spec.last (gLog2Go_spec ρ₀ ks w' r' W' (R + if t = 0 then 0 else k)
          (fun j hj => hk j (List.mem_cons_of_mem _ hj)) hW'lt hW'32 (by rw [hsum] at hR; omega)
          (fun _ _ => Or.inr trivial) hks1 hks2)
        (fun vs hv => ⟨hz.mono (by ext_tac), hw'.mono (by ext_tac), hr'.mono hv⟩)
        fun o vs _ h => by rwa [Nat.add_assoc, hlog] at h

theorem gLog2_spec (ρ₀ : Env Γ₀) {zr w W : ℕ} (hW : W < 2 ^ 32) :
    Spec ρ₀ (gLog2 zr w) (fun vs => Has vs zr (ow 0) ∧ Has vs w (ow W))
      (fun o vs => Has vs o (ow (Nat.log2 W))) := by
  refine (gLog2Go_spec ρ₀ (zr := zr) [16, 8, 4, 2, 1] w zr W 0 (by decide) (by simpa using hW) hW
    (by decide) (fun _ _ => Or.inr trivial) rfl (by simp)).conseq (fun _ h => ⟨h.1, h.2, h.1⟩)
    fun o vs h => by rwa [Nat.zero_add] at h

/-- The highest nonzero limb of `l` (limbs from index `k` on) and `32` times its index. -/
def gTop (zr : ℕ) : List ℕ → ℕ → ℕ → ℕ → Gen (ℕ × ℕ)
  | [], _, w, i => pure (w, i)
  | x :: l, k, w, i => do
      let nz ⇐ Gen.emit (.ltu zr x)
      let w' ⇐ Gen.emit (.sel nz x w)
      let ck ⇐ Gen.emit (.const (ow (32 * k)))
      let i' ⇐ Gen.emit (.sel nz ck i)
      gTop zr l (k + 1) w' i'

/-- The leading bit of the 8 limbs `a`. -/
def gLg256 (zr : ℕ) (a : List ℕ) : Gen ℕ := do
  let p ⇐ .noted "floor(log2 a) of the 8 limbs a: its top limb, then a binary search."
    (gTop zr a 0 zr zr)
  let l ⇐ gLog2 zr p.1
  Gen.emit (.add p.2 l)

private theorem log2_top {a w k : ℕ} (hw : w ≠ 0) (hlt : a < 2 ^ (32 * k)) :
    Nat.log2 (a + 2 ^ (32 * k) * w) = 32 * k + Nat.log2 w := by
  have h : (a + 2 ^ (32 * k) * w) / 2 ^ (32 * k) = w := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [log2_shift (k := 32 * k) (by rw [h]; exact hw), h]

/-- Invariant of `gTop`: `(w, i)` is the top limb of `a < 2^(32k)`. -/
private def TopI (a k w i : ℕ) : Prop :=
  w < 2 ^ 32 ∧ i < 2 ^ 32 ∧ a < 2 ^ (32 * k) ∧ Nat.log2 a = i + Nat.log2 w

private theorem topI_step {a k w i x : ℕ} (h : TopI a k w i) (hx : x < 2 ^ 32) (hk : k < 8) :
    TopI (a + 2 ^ (32 * k) * x) (k + 1) (if x = 0 then w else x) (if x = 0 then i else 32 * k) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by split_ifs <;> assumption, by split_ifs <;> omega, ?_, ?_⟩
  · have : 2 ^ (32 * k) * x ≤ 2 ^ (32 * k) * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ, Nat.pow_add]; omega
  · split_ifs with h0
    · simp [h0, h4]
    · rw [log2_top h0 h3]

private theorem gTop_spec (ρ₀ : Env Γ₀) {zr : ℕ} : ∀ (l : List ℕ) (k w i a W I : ℕ),
    k + l.length ≤ 8 → TopI a k W I →
    Spec ρ₀ (gTop zr l k w i)
      (fun vs => Has vs zr (ow 0) ∧ Limbs vs l ∧ Has vs w (ow W) ∧ Has vs i (ow I))
      (fun o vs => ∃ W' I', Has vs o.1 (ow W') ∧ Has vs o.2 (ow I') ∧ W' < 2 ^ 32 ∧ I' < 2 ^ 32 ∧
        Nat.log2 (a + 2 ^ (32 * k) * lval vs l) = I' + Nat.log2 W')
  | [], k, w, i, a, W, I, _, h => by
      unfold gTop
      exact Spec.pure fun vs hv => ⟨W, I, hv.2.2.1, hv.2.2.2, h.1, h.2.1, by
        simp only [lval, Nat.mul_zero, Nat.add_zero]; exact h.2.2.2⟩
  | x :: l, k, w, i, a, W, I, hk, h => by
      unfold gTop
      refine Spec.start fun vs0 ⟨hz, hl, hw, hi⟩ => ?_
      obtain ⟨⟨hxb, hx⟩, hl'⟩ := Limbs.cons.1 hl
      set X := wv vs0 x with hXd
      replace hx : X < 2 ^ 32 := hx
      have hX : Has vs0 x (ow X) := ⟨hxb, BitVec.eq_of_toNat_eq (by rw [ow_toNat (by omega)])⟩
      have hstep := topI_step h hx (by simp only [List.length_cons] at hk; omega)
      refine Spec.emit_step (w := ow (if 0 < X then 1 else 0))
        (fun vs hv => by
          rw [sem_ltu (hz.mono hv) (hX.mono hv), ow_ltu (by norm_num) (by omega)])
        fun nz vs1 e1 hnz => ?_
      have hsel : ∀ (u v : BitVec 64),
          (if 0 < (ow (if 0 < X then 1 else 0)).toNat then u else v) = if X = 0 then v else u := by
        intro u v
        rcases Nat.eq_zero_or_pos X with h | h
        · simp [h]
        · simp [h, h.ne']
      refine Spec.emit_step (w := ow (if X = 0 then W else X))
        (fun vs hv => by
          rw [sem_sel (hnz.mono hv) (hX.mono (by ext_tac)) (hw.mono (by ext_tac)), hsel]
          split_ifs <;> rfl) fun w' vs2 e2 hw' => ?_
      refine Spec.emit_step (w := ow (32 * k)) (fun _ _ => rfl) fun ck vs3 e3 hck => ?_
      refine Spec.emit_step (w := ow (if X = 0 then I else 32 * k))
        (fun vs hv => by
          rw [sem_sel (hnz.mono (by ext_tac)) (hck.mono hv) (hi.mono (by ext_tac)), hsel]
          split_ifs <;> rfl) fun i' vs4 e4 hi' => ?_
      refine Spec.last (gTop_spec ρ₀ l (k + 1) w' i' _ _ _
          (by simp only [List.length_cons] at hk; omega) hstep)
        (fun vs hv => ⟨hz.mono (by ext_tac), Limbs.mono hl' (by ext_tac), hw'.mono (by ext_tac),
          hi'.mono hv⟩)
        fun o vs hv ⟨W', I', h1, h2, h3, h4, h5⟩ => ⟨W', I', h1, h2, h3, h4, ?_⟩
      rw [← h5]
      have e : wv vs x = X := by
        have := (hX.mono (show Ext vs0 vs by ext_tac)).2
        simp only [wv]; rw [this, ow_toNat (by omega)]
      have e' : lval vs (x :: l) = X + 2 ^ 32 * lval vs l := by
        rw [lval_cons]; exact congrArg (· + _) e
      rw [e', Nat.mul_succ, Nat.pow_add]; congr 1; ring

theorem gLg256_spec (ρ₀ : Env Γ₀) {zr : ℕ} {a : List ℕ} {A : ℕ} :
    Spec ρ₀ (gLg256 zr a) (fun vs => Has vs zr (ow 0) ∧ LV vs a 8 A)
      (fun o vs => Has vs o (ow (Nat.log2 A))) := by
  unfold gLg256
  refine Spec.start fun vs0 ⟨hz, ha⟩ => ?_
  refine Spec.gen_step (gTop_spec ρ₀ (zr := zr) a 0 zr zr 0 0 0 (by rw [ha.2.1])
      (by refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩))
    (fun vs hv => ⟨hz.mono hv, Limbs.mono ha.1 hv, hz.mono hv, hz.mono hv⟩)
    fun p vs1 e1 ⟨W, I, h1, h2, h3, h4, h5⟩ => ?_
  rw [lval_mono ha.1 e1, ha.2.2, Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add] at h5
  refine Spec.gen_step (gLog2_spec ρ₀ (zr := zr) (w := p.1) h3)
    (fun vs hv => ⟨hz.mono (by ext_tac), h1.mono hv⟩) fun l vs2 e2 hl => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial) (i := .add p.2 l)
      (w := ow (Nat.log2 A)))
    (fun vs hv => ⟨by rw [sem_add (h2.mono (by ext_tac)) (hl.mono hv), ow_add, h5], trivial⟩)
    fun o vs _ h => h.1

/-! ## A variable right shift -/

/-- `⌊X/2^s⌋` in `n` limbs, for the word `s ≤ 256`. -/
def gShrVar (c : ℕ × ℕ × ℕ) (X : List ℕ) (s n : ℕ) : Gen (List ℕ) := do
  let k ⇐ .noted "Shift right by the variable s: the high part of X * 2^(256 - s)."
    (Gen.emit (.const (ow 256)))
  let t ⇐ Gen.emit (.sub k s)
  let p ⇐ gPow2 c t 9
  let Y ⇐ mulLimbs c.1 X p
  return (Y.drop 8).take n

theorem gShrVar_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {X : List ℕ} {s S nx V n : ℕ} (hS : S ≤ 256)
    (hnx : nx ≤ 100) (hn : n ≤ nx + 1) (hV : V / 2 ^ S < 2 ^ (32 * n)) :
    Spec ρ₀ (gShrVar c X s n) (fun vs => Cst vs c ∧ LV vs X nx V ∧ Has vs s (ow S))
      (fun o vs => LV vs o n (V / 2 ^ S)) := by
  unfold gShrVar
  refine Spec.start fun vs0 ⟨hc, hX, hs⟩ => ?_
  refine Spec.emit_step (w := ow 256) (fun _ _ => rfl) fun k vs1 e1 hk => ?_
  refine Spec.emit_step (w := ow (256 - S))
    (fun vs hv => by
      rw [sem_sub (hk.mono hv) (hs.mono (by ext_tac)), ow_sub hS (by norm_num)])
    fun t vs2 e2 ht => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := t) (S := 256 - S) (by omega) 9 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), ht.mono hv⟩) fun p vs3 e3 hp => ?_
  have hp' : LV vs3 p 9 (2 ^ (256 - S)) :=
    hp.eq (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := c.1) X p (by rw [hX.2.1, hp'.2.1]; omega))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), Limbs.mono hX.1 (by ext_tac), Limbs.mono hp'.1 hv⟩)
    fun Y vs4 e4 ⟨y1, y2, y3⟩ => ?_
  have hY : LV vs4 Y (nx + 9) (V * 2 ^ (256 - S)) :=
    ⟨y1, by rw [y2, hX.2.1, hp'.2.1], by
      rw [y3, lval_mono hX.1 (by ext_tac : Ext vs0 vs4), lval_mono hp'.1 e4, hX.2.2, hp'.2.2]⟩
  have hD := LV.takeMod (LV.dropDiv hY 8) n (by omega)
  refine Spec.ret fun vs hv => (hD.mono hv).eq ?_
  have e : V * 2 ^ (256 - S) / 2 ^ (32 * 8) = V / 2 ^ S := by
    rw [show (2 : ℕ) ^ (32 * 8) = 2 ^ S * 2 ^ (256 - S) by
      rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_div_mul_right _ _ (by positivity)
  rw [e, Nat.mod_eq_of_lt hV]

end Mathri.Special.Lin
