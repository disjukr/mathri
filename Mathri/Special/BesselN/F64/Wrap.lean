/-
The binary64 `jn` and `yn` (`jnFn`, `ynFn`) keep their promises where their regions do (`Parts`): the choice of the region, the orders 0
and 1 (`Mathri.Special.BesselJ.F64`), the sign, and the ends.
-/
module

public import Mathri.Special.BesselN.F64.Fn
public import Mathri.Special.BesselN.F64.Spec
public import Mathri.Special.BesselN.F64.Border
public import Mathri.Special.BesselN.F64.Run
public import Mathri.Log2.F64.Data
import Mathri.Special.BesselN.F64.TurnSpec
import Mathri.Special.BesselN.F64.SmallOk
import Mathri.Special.BesselN.F32.Spec
import Mathri.Special.BesselJ.F64.P0.Inst
import Mathri.Special.BesselJ.F64.IRKit
import Mathri.Special.BesselJ.F32.FarSpec
import Mathri.Log2.F64.Inst
import Mathri.F64.Sign
import Mathri.F64.SignBit
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.Sin.F64.PHR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
open Border (Ph)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- What `jn` and `yn` need of the program of a region, `z`: its value is that of `J_n`, or `Y_n`, at `x`. -/
def Ok (z : Binary64) (y : Bool) (n : ℕ) (x : ℝ) : Prop := F64.CondClose z ((if y then yR else jR) n x) |x * deriv ((if y then yR else jR) n) x| 0

/-- The parts of the proof that are elsewhere: the regions of `regK`, and the values of `oscE` and `expoE`. -/
structure Parts (b y : Bool) : Prop where
  reg : ∀ {n : ℕ} {m x : Binary64}, 2 ≤ n → n ≤ 2 ^ 31 → Fin64 m → val m = n → Fin64 x → 0 < val x →
    ∃ s3 h e f, (kerP 2 4 regK).evalP rw32 (.cons x (.cons m .nil)) = tupD 4 [s3, h, e, f] ∧
      (¬ s3 < h → 524 ^ 3 < (val x ^ 2 - n ^ 2) ^ 3 ∧ n ^ 4 * 1736 < (val x ^ 2 - n ^ 2) ^ 3) ∧
      (s3 < h → n ≤ 15 → val x ≤ 55 / 2) ∧
      (16 ≤ n → s3 < h → (val x ^ 2 - n ^ 2) ^ 3 < n ^ 4 * ((if n = 16 then 2201 else 1737 : ℚ) : ℝ)) ∧
      (16 ≤ n → s3 < h → e < f → val x < n → Ph n (val x) < n ^ 6 * (1023 / 2)) ∧
      (16 ≤ n → s3 < h → ¬ e < f → val x < n ∧ n ^ 6 * 510 < Ph n (val x))
  osc : ∀ {n : ℕ} {m x : Binary64}, 2 ≤ n → n ≤ 2 ^ 31 → Fin64 m → val m = n → Fin64 x → 0 < val x → 524 ^ 3 < (val x ^ 2 - n ^ 2) ^ 3 →
    n ^ 4 * 1736 < (val x ^ 2 - n ^ 2) ^ 3 → ∀ {Γ : List Ty} {en ex : Exp Γ .f64} {em : Exp Γ .u32} {ρ : Env Γ},
    en.evalP rw32 ρ = m → ex.evalP rw32 ρ = x → em.evalP rw32 ρ = BitVec.ofNat 32 n → Ok ((oscE b y en ex em).evalP rw32 ρ) y n (val x)
  expo : ∀ {n : ℕ} {m x : Binary64}, 16 ≤ n → n ≤ 2 ^ 31 → Fin64 m → val m = n → Fin64 x → 0 < val x → val x < n → n ^ 6 * 510 < Ph n (val x) →
    ∀ {Γ : List Ty} {en ex : Exp Γ .f64} {ρ : Env Γ}, en.evalP rw32 ρ = m → ex.evalP rw32 ρ = x → Ok ((expoE b y Log2.F64.Data.W en ex).evalP rw32 ρ) y n (val x)

/-! ## The regions -/

private theorem lt_ev {Γ : List Ty} {t : Ty} (a c : Exp Γ .f64) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.lt64 a c) p q).evalP rw32 ρ = if (a.evalP rw32 ρ : Binary64) < c.evalP rw32 ρ then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_eq]

private theorem ult_ev {Γ : List Ty} {t : Ty} (a c : Exp Γ .u32) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.ult a c) p q).evalP rw32 ρ = if (a.evalP rw32 ρ : BitVec 32).toNat < (c.evalP rw32 ρ : BitVec 32).toNat then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_eq]

private theorem eq_ev {Γ : List Ty} {t : Ty} (a c : Exp Γ .u32) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.eq a c) p q).evalP rw32 ρ = if a.evalP rw32 ρ = c.evalP rw32 ρ then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_eq]

private theorem n16 : (16#32).toNat = 16 := rfl
private theorem n2e : (2#32).toNat = 2 := rfl

/-- The choice of `midE`, for any programs `S`, `T`, `E` and `O` of the regions. -/
private theorem pick {Γ : List Ty} {ρ : Env Γ} {N : BitVec 32} {a : Binary64} (K : Exp [.f64, .f64] (.tup (f64s 4))) (n1 : String) (n2 n3 : List String) (i : Inline) (m1 m2 m3 m4 : Note)
    (S T E O : Exp ((f64s 4).reverseAux (.f64 :: .f64 :: .u32 :: Γ)) .f64) {s3 h e f : Binary64}
    (ev : K.evalP rw32 (.cons (t := .f64) a (.cons (t := .f64) (cvt64F (N.setWidth 64)) .nil)) = tupD 4 [s3, h, e, f]) (Q : Binary64 → Prop) :
    let ρ' := Env.pushT (ts := f64s 4) (tupD 4 [s3, h, e, f]) (.cons (t := .f64) (cvt64F (N.setWidth 64)) (.cons (t := .f64) a (.cons (t := .u32) N ρ)))
    (s3 < h → N.toNat < 16 → Q (S.evalP rw32 ρ')) → (s3 < h → ¬ N.toNat < 16 → e < f → Q (T.evalP rw32 ρ')) →
    (s3 < h → ¬ N.toNat < 16 → ¬ e < f → Q (E.evalP rw32 ρ')) → (¬ s3 < h → Q (O.evalP rw32 ρ')) →
    Q ((Exp.let_ "nd" (.cvt64 (.zext (v# 1))) <| .unpack (ts := f64s 4) (names := n3) (.call (ps := f64s 2) (params := n2) n1 i K (.tcons (v# 0) (.tcons (v# 1) .tnil))) <|
      .ite (.lt64 (v# 3) (v# 2)) (.ite (.ult (v# 6) (.word 16#32)) (.note m1 S) (.ite (.lt64 (v# 1) (v# 0)) (.note m2 T) (.note m3 E))) (.note m4 O)).evalP rw32
        (.cons (t := .f64) a (.cons (t := .u32) N ρ))) := by
  intro ρ' h1 h2 h3 h4
  rw [let_ev]
  refine (?_ : Q (Exp.evalP (t := .f64) rw32 _ (Env.pushT (ts := f64s 4) (K.evalP rw32 (.cons (t := .f64) a (.cons (t := .f64) (cvt64F (N.setWidth 64)) .nil))) _)))
  rw [ev, lt_ev]
  show Q (if s3 < h then _ else _)
  split_ifs with q1
  · rw [ult_ev]
    show Q (if N.toNat < (16#32).toNat then _ else _)
    rw [n16]
    split_ifs with q2
    · exact h1 q1 q2
    · rw [lt_ev]
      show Q (if e < f then _ else _)
      split_ifs with q3
      · exact h2 q1 q2 q3
      · exact h3 q1 q2 q3
  · exact h4 q1

private theorem call1 {Γ : List Ty} (e : Exp [.f64] .f64) (n nm : String) (ex : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64]) (params := ["x"]) n .dontCare e (.tcons ex .tnil)).evalP rw32 ρ = Fn1D.run ⟨nm, e⟩ (ex.evalP rw32 ρ) := rfl

private theorem ordJ (b : Bool) {Γ : List Ty} (ρ : Env Γ) (ex : Exp Γ .f64) :
    (ordE b false Log2.F64.Data.W 0 ex).evalP rw32 ρ = (jFn b 0 P0.Inst.dJ0 "").run (ex.evalP rw32 ρ) ∧
      (ordE b false Log2.F64.Data.W 1 ex).evalP rw32 ρ = (jFn b 1 P0.Inst.dJ1 "").run (ex.evalP rw32 ρ) :=
  ⟨call1 (jFn b 0 P0.Inst.dJ0 "").body _ "" ex ρ, call1 (jFn b 1 P0.Inst.dJ1 "").body _ "" ex ρ⟩

private theorem ordY (b : Bool) {Γ : List Ty} (ρ : Env Γ) (ex : Exp Γ .f64) :
    (ordE b true Log2.F64.Data.W 0 ex).evalP rw32 ρ = (yFn b Log2.F64.Data.W 0 P0.Inst.dY0 "").run (ex.evalP rw32 ρ) ∧
      (ordE b true Log2.F64.Data.W 1 ex).evalP rw32 ρ = (yFn b Log2.F64.Data.W 1 P0.Inst.dY1 "").run (ex.evalP rw32 ρ) :=
  ⟨call1 (yFn b Log2.F64.Data.W 0 P0.Inst.dY0 "").body _ "" ex ρ, call1 (yFn b Log2.F64.Data.W 1 P0.Inst.dY1 "").body _ "" ex ρ⟩

section
attribute [local irreducible] smallE turnE expoE oscE regK kerP midE ordE allE cvt64F jFn yFn P0.Inst.dJ0 P0.Inst.dJ1 P0.Inst.dY0 P0.Inst.dY1

private theorem mid_ok {b y : Bool} (P : Parts b y) {Γ : List Ty} {ρ : Env Γ} {N : BitVec 32} (n2 : 2 ≤ N.toNat) (nt : N.toNat ≤ 2 ^ 31) {a : Binary64} (fa : Fin64 a)
    (a0 : 0 < val a) : Ok ((midE b y Log2.F64.Data.W).evalP rw32 (.cons a (.cons (t := .u32) N ρ))) y N.toNat (val a) := by
  obtain ⟨n, hn⟩ : ∃ n, N.toNat = n := ⟨_, rfl⟩
  have eN : N = BitVec.ofNat 32 n := by rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ew : (N.setWidth 64).toNat = n := by rw [BitVec.toNat_setWidth, hn]; omega
  obtain ⟨fm, vm⟩ := Mathri.Sin.cvt_nat (a := N.setWidth 64) (by omega)
  rw [ew] at vm
  rw [hn] at n2 nt ⊢
  obtain ⟨s3, h, e, f, ev, r1, r2, r3, r4, r5⟩ := P.reg n2 nt fm vm fa a0
  unfold midE
  refine pick (kerP 2 4 regK) _ _ _ _ _ _ _ _ _ _ _ _ ev (fun z => Ok z y n (val a)) (fun q1 q2 => ?_) (fun q1 q2 q3 => ?_) (fun q1 q2 q3 => ?_) (fun q1 => ?_)
  · exact small_ok b y Log2.F64.Inst.inst n2 (by omega) fa a0 (r2 q1 (by omega)) rfl eN
  · exact turn_ok b y (by omega) nt fm vm fa a0 (r4 (by omega) q1 q3) (r3 (by omega) q1) rfl rfl
  · exact P.expo (by omega) nt fm vm fa a0 (r5 (by omega) q1 q3).1 (r5 (by omega) q1 q3).2 rfl rfl
  · exact P.osc n2 nt fm vm fa a0 (r1 q1).1 (r1 q1).2 rfl rfl eN

/-! ## The orders 0 and 1 -/

private theorem of_close {z : Binary64} {F D : ℝ} (h : Close64 z F 0) (D0 : 0 ≤ D) : F64.CondClose z F D 0 := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .of_ulp a b D0
  · have k : (0 : ℝ) ≤ 2 ^ (0 : ℤ) * (2 ^ (-53 : ℤ) * D) := by positivity
    rw [max64_def] at b
    unfold infOf64 at a
    unfold F64.CondClose
    rw [mul_add]
    split_ifs at a with c
    · refine .inr (.inr ⟨a, ?_⟩)
      rw [abs_of_neg c] at b
      linarith only [b, k]
    · refine .inr (.inl ⟨a, ?_⟩)
      rw [abs_of_nonneg (not_lt.1 c)] at b
      linarith only [b, k]

private theorem ord_ok (b y : Bool) {Γ : List Ty} {ρ : Env Γ} {ex : Exp Γ .f64} {a : Binary64} (hx : ex.evalP rw32 ρ = a) (fa : Fin64 a) (a0 : 0 < val a) :
    Ok ((ordE b y Log2.F64.Data.W 0 ex).evalP rw32 ρ) y 0 (val a) ∧ Ok ((ordE b y Log2.F64.Data.W 1 ex).evalP rw32 ρ) y 1 (val a) := by
  subst hx
  cases y with
  | false =>
    rw [(ordJ b ρ ex).1, (ordJ b ρ ex).2]
    have h0 := (P0.Inst.j0_sound b "").1 _ fa
    have h1 := (P0.Inst.j1_sound b "").1 _ fa
    exact ⟨.of_ulp h0.1 h0.2 (abs_nonneg _), .of_ulp h1.1 h1.2 (abs_nonneg _)⟩
  | true =>
    rw [(ordY b ρ ex).1, (ordY b ρ ex).2]
    exact ⟨of_close ((P0.Inst.y0_sound b "").1 _ fa a0) (abs_nonneg _), of_close ((P0.Inst.y1_sound b "").1 _ fa a0) (abs_nonneg _)⟩

/-- **Every order `N ≤ 2^31`.** -/
theorem all_ok {b y : Bool} (P : Parts b y) {Γ : List Ty} {ρ : Env Γ} {N : BitVec 32} (nt : N.toNat ≤ 2 ^ 31) {a : Binary64} (fa : Fin64 a) (a0 : 0 < val a) :
    Ok ((allE b y Log2.F64.Data.W).evalP rw32 (.cons a (.cons (t := .u32) N ρ))) y N.toNat (val a) := by
  unfold allE
  rw [ult_ev]
  show Ok (if N.toNat < (2#32).toNat then _ else _) y N.toNat (val a)
  rw [n2e]
  split_ifs with h
  · rw [eq_ev]
    show Ok (if N = 0#32 then _ else _) y N.toNat (val a)
    split_ifs with h0
    · rw [show N.toNat = 0 by rw [h0]; rfl]; exact (ord_ok b y (ρ := .cons (t := .f64) a (.cons (t := .u32) N ρ)) (ex := v# 0) rfl fa a0).1
    · have : N.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
      rw [show N.toNat = 1 by omega]; exact (ord_ok b y (ρ := .cons (t := .f64) a (.cons (t := .u32) N ρ)) (ex := v# 0) rfl fa a0).2
  · exact mid_ok P (by omega) nt fa a0

end

/-! ## The sign -/

private def top : BitVec 64 := 0x8000000000000000#64

private theorem and_top (w : BitVec 64) : w &&& top = if w.msb = true then top else 0#64 := by
  rw [top, show (0x8000000000000000#64) = BitVec.twoPow 64 63 from rfl, BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]

private theorem sx_nat (k : BitVec 32) : (k.signExtend 64).toNat = k.toNat + if k.msb then 2 ^ 64 - 2 ^ 32 else 0 := by
  have := k.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem sx_shl (k : BitVec 32) : k.signExtend 64 <<< 63 = if k.toNat % 2 = 1 then top else 0#64 := by
  have := k.isLt
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, sx_nat]
  split_ifs <;> simp only [top, BitVec.toNat_ofNat] <;> omega

private theorem int_msb (k : BitVec 32) : k.msb = decide (k.toInt < 0) := by
  have := k.isLt
  rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, decide_eq_decide]; split_ifs <;> omega

private theorem sx_msb (k : BitVec 32) : (k.signExtend 64).msb = decide (k.toInt < 0) := by
  have := k.isLt
  rw [← int_msb, BitVec.msb_eq_decide, sx_nat, BitVec.msb_eq_decide]
  simp only [decide_eq_true_eq, decide_eq_decide]; split_ifs <;> omega

/-- The sign word. -/
private theorem sgw (X : BitVec 64) (k : BitVec 32) : X &&& (k.signExtend 64 <<< 63) = if X.msb = true ∧ k.toNat % 2 = 1 then top else 0#64 := by
  rw [sx_shl]
  by_cases h : k.toNat % 2 = 1
  · rw [ite_eq_left h, and_top]; simp only [h, and_true]
  · rw [ite_eq_right h, BitVec.and_zero, ite_eq_right (fun q => h q.2)]

private theorem par (k : BitVec 32) : (-1 : ℝ) ^ k.toInt.natAbs = if k.toNat % 2 = 1 then -1 else 1 := by
  have hk := k.isLt
  have e : k.toInt.natAbs % 2 = k.toNat % 2 := by rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
  split_ifs with h
  · exact (Nat.odd_iff.2 (e.trans h)).neg_one_pow
  · exact (Nat.even_iff.2 (by omega)).neg_one_pow

/-- The word `w`, of a sign, changes the sign or nothing. -/
private theorem flip {v : Binary64} {F D : ℝ} (h : F64.CondClose v F D 0) (c : Prop) [Decidable c] :
    F64.CondClose (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) ^^^ if c then top else 0#64).toNat) ((if c then -1 else 1) * F) D 0 := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc, neg_one_mul]
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have := BesselJ.F32.sign_ok a top (k := 1) (by decide)
      rw [show top &&& 0x8000000000000000#64 = top from rfl] at this
      refine .inl ⟨this.1, ?_⟩
      rw [this.2, zpow_one, ulp_neg, show (-1 : ℝ) * val v - -F = -(val v - F) by ring, abs_neg]; exact b
    · refine .inr (.inr ⟨by rw [a]; decide +kernel, ?_⟩)
      rw [neg_neg, ulp_neg]; exact b
    · refine .inr (.inl ⟨by rw [a]; decide +kernel, ?_⟩)
      rw [ulp_neg]; exact b
  · rw [ite_eq_right hc, ite_eq_right hc, one_mul, BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 v), ExecFloat.Binary.ofNatBits_toNatBits]
    exact h

/-! ## The programs -/

private theorem abs_ev {Γ : List Ty} (k : BitVec 32) (ρ : Env Γ) : (absE (Γ := Γ)).evalP rw32 (.cons (t := .u32) k ρ) = F32.absN k := by
  unfold absE; rw [ult_ev]; rfl

private theorem low (n : BitVec 32) : (n.signExtend 64).setWidth 32 = n := by
  ext i hi
  have : i < 64 := by omega
  simp [BitVec.getElem_signExtend, hi, this]

private theorem absN_le (k : BitVec 32) : (F32.absN k).toNat ≤ 2 ^ 31 := by
  have := k.isLt
  rw [F32.absN_nat, BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega

/-- The word of `x`. -/
private abbrev wd (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

private theorem wd_nat (x : Binary64) : (wd x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

private theorem mag (x : Binary64) : (wd x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [toNat_and_mag64, wd_nat]

private theorem ultx {Γ : List Ty} {t : Ty} (a c : Exp Γ .u64) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.expect (.ult a c) true) p q).evalP rw32 ρ = if (a.evalP rw32 ρ : BitVec 64).toNat < (c.evalP rw32 ρ : BitVec 64).toNat then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_eq]

private theorem run2 (name : String) (e : Exp [.u64, .f64] .f64) (x : Binary64) (n : BitVec 64) :
    Fn2ND.run ⟨name, e⟩ x n = e.evalP rw32 (.cons (t := .u64) n (.cons (t := .f64) x .nil)) := rfl

/-- The form of `jnFn` and `ynFn`, for any `V` and `C`; `A` is the argument and `X` the word whose sign is xored with that of `n`. -/
private theorem run_ev (U : Exp [.u64, .f64] .u64) (A : Exp [.u32, .u32, .u64, .u64, .f64] .f64) (V : Exp [.f64, .u32, .u32, .u64, .u64, .f64] .f64) (C : Exp [.u64, .f64] .f64)
    (X : Exp [.f64, .f64, .u32, .u32, .u64, .u64, .f64] .u64) (c n1 n2 n3 n4 n5 : String) (i : Inline) (ps : List String) (m : Note) (x : Binary64) (k : BitVec 32)
    {u sx : BitVec 64} {a : Binary64} (hu : U.evalP rw32 (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil)) = u)
    (hA : ∀ N K, A.evalP rw32 (.cons (t := .u32) N (.cons (t := .u32) K (.cons (t := .u64) u (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil))))) = a)
    (hX : ∀ v N K, X.evalP rw32 (.cons (t := .f64) v (.cons (t := .f64) a (.cons (t := .u32) N (.cons (t := .u32) K (.cons (t := .u64) u (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil))))))) = sx) :
    ∃ ρ : Env [.u32, .u64, .u64, .f64], (Exp.let_ n1 U <| .ite (.expect (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64)) true)
        (.let_ n2 (.trunc (v# 1)) <| .let_ n3 absE <| .let_ n4 A <| .let_ n5 V <| .note m <| .ofBits64 (.xor (.bits64 (v# 0)) (.and X (.shl (v# 5) 63))))
        (.call (ps := [.f64, .u64]) (params := ps) c i C (.tcons (v# 2) (.tcons (v# 1) .tnil)))).evalP rw32 (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil)) =
      if (u - 1#64).toNat < (0x7fefffffffffffff#64).toNat then
        ExecFloat.Binary.ofNatBits (wd (V.evalP rw32 (.cons (t := .f64) a (.cons (t := .u32) (F32.absN k) ρ))) ^^^ (sx &&& (k.signExtend 64 <<< 63))).toNat
      else C.evalP rw32 (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil)) := by
  refine ⟨.cons (t := .u32) ((k.signExtend 64).setWidth 32) (.cons (t := .u64) u (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil))), ?_⟩
  have e1 := (abs_ev ((k.signExtend 64).setWidth 32) (.cons (t := .u64) u (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil)))).trans (congrArg F32.absN (low k))
  rw [let_ev, hu, ultx, let_ev, let_ev, let_ev, let_ev, note_ev, ← e1, hA]
  refine congrArg₂ (fun p q : Binary64 => if (u - 1#64).toNat < (0x7fefffffffffffff#64).toNat then p else q) ?_ rfl
  refine congrArg (fun w : BitVec 64 => (ExecFloat.Binary.ofNatBits (wd _ ^^^ (w &&& (k.signExtend 64 <<< 63))).toNat : Binary64)) (hX _ _ _)

private theorem jn_run (b : Bool) (name : String) (x : Binary64) (k : BitVec 32) : ∃ ρ : Env [.u32, .u64, .u64, .f64],
    (jnFn b Log2.F64.Data.W name).run x (k.signExtend 64) = if ((wd x &&& 0x7fffffffffffffff#64) - 1#64).toNat < (0x7fefffffffffffff#64).toNat then
      ExecFloat.Binary.ofNatBits (wd ((allE b false Log2.F64.Data.W).evalP rw32 (.cons (t := .f64) (ExecFloat.Binary.ofNatBits (wd x &&& 0x7fffffffffffffff#64).toNat)
        (.cons (t := .u32) (F32.absN k) ρ))) ^^^ ((wd x ^^^ k.signExtend 64) &&& (k.signExtend 64 <<< 63))).toNat
    else coldJ.evalP rw32 (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil)) := by
  unfold jnFn
  rw [run2]
  exact run_ev (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.ofBits64 (v# 2)) (allE b false Log2.F64.Data.W) coldJ (.xor (.bits64 (v# 6)) (v# 5)) _ _ _ _ _ _ _ _ _ x k rfl
    (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem yn_run (b : Bool) (name : String) (x : Binary64) (k : BitVec 32) : ∃ ρ : Env [.u32, .u64, .u64, .f64],
    (ynFn b Log2.F64.Data.W name).run x (k.signExtend 64) = if (wd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat then
      ExecFloat.Binary.ofNatBits (wd ((allE b true Log2.F64.Data.W).evalP rw32 (.cons (t := .f64) x (.cons (t := .u32) (F32.absN k) ρ))) ^^^
        (k.signExtend 64 &&& (k.signExtend 64 <<< 63))).toNat
    else coldY.evalP rw32 (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil)) := by
  unfold ynFn
  rw [run2]
  exact run_ev (.bits64 (v# 1)) (v# 4) (allE b true Log2.F64.Data.W) coldY (v# 5) _ _ _ _ _ _ _ _ _ x k rfl (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem c1 : (1#64).toNat = 1 := rfl
private theorem c2 : (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff := rfl
private theorem c3 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl

theorem jn_near {b : Bool} (P : Parts b false) (name : String) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) (k : BitVec 32) :
    F64.CondClose ((jnFn b Log2.F64.Data.W name).run x (k.signExtend 64)) (jZ k.toInt (val x)) |val x * deriv (jZ k.toInt) (val x)| 0 := by
  obtain ⟨ρ, e⟩ := jn_run b name x k
  have hw := toNatBits_lt64 x
  have hf := word_fin hx
  have hz := word_nonzero hx h0
  rw [e, ite_eq_left (by rw [BitVec.toNat_sub, mag, c1, c2]; omega), mag, ← abs_eq_word, sgw]
  have X0 : 0 < |val x| := abs_pos.2 h0
  have h := all_ok P (ρ := ρ) (absN_le k) (abs_fin hx) (by rw [val_abs hx]; exact X0)
  rw [F32.absN_nat, val_abs hx] at h
  have c := flip h ((wd x ^^^ k.signExtend 64).msb = true ∧ k.toNat % 2 = 1)
  simp only [Bool.false_eq_true, ite_false] at c
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have m : (wd x).msb = decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) := by rw [BitVec.msb_eq_decide, wd_nat]
  have e1 : (if (wd x ^^^ k.signExtend 64).msb = true ∧ k.toNat % 2 = 1 then -1 else 1 : ℝ) * jR k.toInt.natAbs |val x| = jZ k.toInt (val x) := by
    have g : (if (wd x ^^^ k.signExtend 64).msb = true ∧ k.toNat % 2 = 1 then -1 else 1 : ℝ) =
        (if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then (-1) ^ k.toInt.natAbs else 1) * sg k.toInt := by
      rw [BitVec.msb_xor, m, sx_msb, sg, par]
      by_cases a : k.toInt < 0 <;> by_cases b : k.toNat % 2 = 1 <;> by_cases d : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x <;> simp only [a, b, d] <;> norm_num
    rw [g, mul_assoc]
    by_cases hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
    · rw [ite_eq_left hs, show val x = -|val x| by rw [abs_of_nonpos (s2 hs), neg_neg], jZ_neg, abs_neg, abs_abs, jZ]
    · rw [ite_eq_right hs, one_mul, abs_of_nonneg (s1 (by omega)), jZ]
  have e2 : abs (|val x| * deriv (jR k.toInt.natAbs) |val x|) = |val x * deriv (jZ k.toInt) (val x)| := by
    have t : abs (|val x| * deriv (jZ k.toInt) |val x|) = |val x * deriv (jZ k.toInt) (val x)| := by
      rcases abs_choice (val x) with c | c
      · rw [c]
      · rw [c, deriv_jZ_neg]
    rw [← t, deriv_jZ _ X0, deriv_jR _ X0.ne', dN_jR _ X0, abs_mul, abs_sg, one_mul]
  rw [e1, e2] at c
  exact c

theorem yn_near {b : Bool} (P : Parts b true) (name : String) {x : Binary64} (hx : Fin64 x) (hp : 0 < val x) (k : BitVec 32) :
    F64.CondClose ((ynFn b Log2.F64.Data.W name).run x (k.signExtend 64)) (yZ k.toInt (val x)) |val x * deriv (yZ k.toInt) (val x)| 0 := by
  obtain ⟨ρ, e⟩ := yn_run b name x k
  have hw := toNatBits_lt64 x
  have hf := word_fin hx
  have hz := word_nonzero hx hp.ne'
  obtain ⟨-, s2, -, -⟩ := val_word_sign x hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; linarith only [s2 (by omega), hp]
  rw [e, ite_eq_left (by rw [BitVec.toNat_sub, wd_nat, c1, c2]; omega), sgw]
  have h := all_ok P (ρ := ρ) (absN_le k) hx hp
  rw [F32.absN_nat] at h
  have c := flip h ((k.signExtend 64).msb = true ∧ k.toNat % 2 = 1)
  simp only [ite_true] at c
  have g : (if (k.signExtend 64).msb = true ∧ k.toNat % 2 = 1 then -1 else 1 : ℝ) = sg k.toInt := by
    rw [sx_msb, sg, par]
    by_cases a : k.toInt < 0 <;> by_cases b : k.toNat % 2 = 1 <;> simp only [a, b] <;> norm_num
  rw [g, deriv_yR _ hp, ← dN_yR _ hp] at c
  rw [deriv_yZ _ hp, abs_mul, abs_sg, one_mul, yZ]
  exact c

/-! ## The ends -/

private theorem cj (k : BitVec 32) (x : Binary64) : coldJ.evalP rw32 (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil)) =
    ExecFloat.Binary.ofNatBits (if (0x7ff0000000000000#64).toNat < (wd x &&& 0x7fffffffffffffff#64).toNat then 0x7ff8000000000000#64
      else if (wd x &&& 0x7fffffffffffffff#64) ||| k.setWidth 64 = 0#64 then 0x3ff0000000000000#64
      else (wd x ^^^ k.signExtend 64) &&& (k.signExtend 64 <<< 63)).toNat := by
  refine (show _ = ExecFloat.Binary.ofNatBits (if decide _ = true then _ else if decide ((wd x &&& 0x7fffffffffffffff#64) ||| ((k.signExtend 64).setWidth 32).setWidth 64 = 0#64) = true then _ else _ : BitVec 64).toNat from rfl).trans ?_
  rw [low]; simp only [decide_eq_true_eq]; rfl

private theorem cy (k : BitVec 32) (x : Binary64) : coldY.evalP rw32 (.cons (t := .u64) (k.signExtend 64) (.cons (t := .f64) x .nil)) =
    if wd x &&& 0x7fffffffffffffff#64 = 0#64 then ExecFloat.Binary.ofNatBits ((k.signExtend 64 &&& (k.signExtend 64 <<< 63)) ^^^ 0xfff0000000000000#64).toNat
    else if wd x = 0x7ff0000000000000#64 then ExecFloat.Binary.ofNatBits 0 else ExecFloat.Binary.ofNatBits 0x7ff8000000000000 := by
  refine (show _ = (if decide _ = true then _ else if decide _ = true then _ else _) from rfl).trans ?_
  simp only [decide_eq_true_eq]; rfl

private theorem sg_zero (X : BitVec 64) (k : BitVec 32) {b : Bool} (hb : X.msb = b) :
    (ExecFloat.Binary.ofNatBits ((X ^^^ k.signExtend 64) &&& (k.signExtend 64 <<< 63)).toNat : Binary64) = zeroS k b := by
  rw [sgw, BitVec.msb_xor, sx_msb, hb, zeroS]
  by_cases a : k.toInt < 0 <;> by_cases b : k.toNat % 2 = 1 <;> cases ‹Bool› <;> simp [a, b, top] <;> rfl

theorem jn_ends (b : Bool) (name : String) : JnEnds64 (jnFn b Log2.F64.Data.W name).run := by
  have go : ∀ (x : Binary64) (k : BitVec 32), ¬ ((wd x &&& 0x7fffffffffffffff#64) - 1#64).toNat < (0x7fefffffffffffff#64).toNat →
      (jnFn b Log2.F64.Data.W name).run x (k.signExtend 64) = _ := fun x k h => by
    obtain ⟨_, e⟩ := jn_run b name x k
    exact (e.trans (ite_eq_right h)).trans (cj k x)
  have inf : ∀ (x : Binary64) (k : BitVec 32) {s : Bool}, ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 → (wd x).msb = s →
      (jnFn b Log2.F64.Data.W name).run x (k.signExtend 64) = zeroS k s := by
    intro x k s h hs
    rw [go x k (by rw [BitVec.toNat_sub, mag, h, c1, c2]; norm_num), mag, h, c3, ite_eq_right (lt_irrefl _), ite_eq_right (fun e => ?_), sg_zero _ _ hs]
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_or, mag, h] at this
    exact absurd (Nat.left_le_or.trans this.le) (by decide)
  have zero : ∀ (x : Binary64) (k : BitVec 32) {s : Bool}, ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 → (wd x).msb = s →
      (jnFn b Log2.F64.Data.W name).run x (k.signExtend 64) = if k = 0#32 then one64 else zeroS k s := by
    intro x k s h hs
    have e : wd x &&& 0x7fffffffffffffff#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [mag, h]; rfl)
    rw [go x k (by rw [e]; decide), e, ite_eq_right (by decide), BitVec.zero_or]
    by_cases h0 : k = 0#32
    · rw [ite_eq_left h0, h0, ite_eq_left (by decide)]; rfl
    · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (BitVec.eq_of_toNat_eq ?_))]
      · exact sg_zero _ _ hs
      · have t := congrArg BitVec.toNat h
        have := k.isLt
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at t; exact t
  refine ⟨fun x n hx => ?_, fun n => ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · have h := sp64_nan_word hx
    rw [go x n (by rw [BitVec.toNat_sub, mag, c1, c2]; omega), mag, c3, ite_eq_left (by omega)]
    decide +kernel
  · exact inf _ _ (by decide +kernel) (by decide +kernel)
  · exact inf _ _ (by decide +kernel) (by decide +kernel)
  · exact zero _ _ (by decide +kernel) (by decide +kernel)
  · exact zero _ _ (by decide +kernel) (by decide +kernel)

theorem yn_ends (b : Bool) (name : String) : YnEnds64 (ynFn b Log2.F64.Data.W name).run := by
  have go : ∀ (x : Binary64) (k : BitVec 32), ¬ (wd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat →
      (ynFn b Log2.F64.Data.W name).run x (k.signExtend 64) = _ := fun x k h => by
    obtain ⟨_, e⟩ := yn_run b name x k
    exact (e.trans (ite_eq_right h)).trans (cy k x)
  have nan : ∀ (x : Binary64) (k : BitVec 32), ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 → 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x →
      ExecFloat.Binary.isNaN ((ynFn b Log2.F64.Data.W name).run x (k.signExtend 64)) = true := by
    intro x k h0 h
    have hw := toNatBits_lt64 x
    rw [go x k (by rw [BitVec.toNat_sub, wd_nat, c1, c2]; omega), ite_eq_right (fun e => h0 (by rw [← mag, e]; rfl)),
      ite_eq_right (fun e => by have := congrArg BitVec.toNat e; rw [wd_nat, c3] at this; omega)]
    decide +kernel
  refine ⟨fun x n hx => ?_, fun n => ⟨?_, ?_⟩, fun x n hx h0 => ?_, fun x n hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    exact nan x n (by omega) (by omega)
  · rw [go _ _ (by decide +kernel), ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]; rfl
  · exact nan _ _ (by decide +kernel) (by decide +kernel)
  · have h := word_zero hx h0
    have hw := toNatBits_lt64 x
    have e : wd x &&& 0x7fffffffffffffff#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [mag, h]; rfl)
    rw [go x n (by rw [BitVec.toNat_sub, wd_nat, c1, c2]; omega), ite_eq_left e, sgw, sx_msb]
    by_cases a : n.toInt < 0 <;> by_cases b : n.toNat % 2 = 1 <;> simp [a, b, top] <;> rfl
  · have hw := toNatBits_lt64 x
    obtain ⟨s1, -, -, s4⟩ := val_word_sign x hx
    have hsg : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [s1 (by omega), h0]
    have := word_nonzero hx h0.ne
    exact nan x n this (by omega)

/-- **The promise of `jn`**, where the regions keep theirs. -/
theorem jn_spec {b : Bool} (P : Parts b false) (name : String) : JnSpec64 (jnFn b Log2.F64.Data.W name).run 0 := ⟨fun _ n hx h0 => jn_near P name hx h0 n, jn_ends b name⟩

/-- **The promise of `yn`**. -/
theorem yn_spec {b : Bool} (P : Parts b true) (name : String) : YnSpec64 (ynFn b Log2.F64.Data.W name).run 0 := ⟨fun _ n hx h0 => yn_near P name hx h0 n, yn_ends b name⟩

end Mathri.Special.BesselN.F64
