/-
The interval version of a binary64 function that is `c·x` for a tiny `x`, `c` irrational
(`Mathri.IR.Exp.tinyIn`): in front of the slow path, a rounding test on `c` in two parts, `c1` of 26 bits,

    m = x / 2^k, 1 ≤ |m| < 2          mh = m with its low 27 bits cleared
    h = c1·mh                          exact
    l = c1·(m - mh) + c2·m

`h + l` is within `2^-70` of `c·m`, and the ends of `v / 2^k`, for `v` near `c·x`, are those of
`Mathri.F64.endsDD`. The exponent `k` goes back on the words (`Mathri.F64.endsOK_shift`), so the block takes every
normal `x` from `2^-1020` up. No product needs an FMA, and the block is right in every rounding mode
(`tinyIn_evalM`, `tinyIn_ends`).
-/
module

public import Mathri.F64.Hi26
public import Mathri.F64.ModeEnds
public import Mathri.F64.WordShift
public import Mathri.IR.ModeIn
public import Mathri.IR.Rename
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.IR.LinMode
import Mathri.IR.RenameMode

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^-1020`, the least `|x|` of the block. -/
def wTinyL : BitVec 64 := 0x0030000000000000#64

/-- `2^-62`, the relative width of the test. -/
def wTinyE : ℕ := 0x3c10000000000000

/-! ## The values -/

/-- `x / 2^k`, `1 ≤ |·| < 2`. -/
def tinyM (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) -
    expoW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat

/-- Its high 26 bits. -/
noncomputable def tinyMh (x : Binary64) : Binary64 := hi26 (tinyM x)

noncomputable def tinyH (m : Mode) (c1 : ℕ) (x : Binary64) : Binary64 := mul64M m (ExecFloat.Binary.ofNatBits c1) (tinyMh x)

noncomputable def tinyLo (m : Mode) (c1 c2 : ℕ) (x : Binary64) : Binary64 :=
  add64M m (mul64M m (ExecFloat.Binary.ofNatBits c1) (sub64M m (tinyM x) (tinyMh x)))
    (mul64M m (ExecFloat.Binary.ofNatBits c2) (tinyM x))

/-- `h·2^-62`. -/
noncomputable def tinyW (m : Mode) (c1 : ℕ) (x : Binary64) : Binary64 :=
  mul64M m (tinyH m c1 x) (ExecFloat.Binary.ofNatBits wTinyE)

/-- `2^-1020 ≤ |x|`, and `|x|`'s word is below `S`. -/
def TinyAt (S : BitVec 64) (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wTinyL).toNat < (S - wTinyL).toNat

instance (S : BitVec 64) (x : Binary64) : Decidable (TinyAt S x) := by unfold TinyAt; infer_instance

/-- The block gives the ends. -/
def TinyTakes (m : Mode) (c1 c2 : ℕ) (S : BitVec 64) (x : Binary64) : Prop :=
  TinyAt S x ∧ endsOKDD m (tinyW m c1 x) (tinyH m c1 x) (tinyLo m c1 c2 x)

/-- The ends. -/
noncomputable def tinyEnds (m : Mode) (c1 c2 : ℕ) (x : Binary64) : Binary64 × Binary64 :=
  let lb := lbDD m (tinyW m c1 x) (tinyH m c1 x) (tinyLo m c1 c2 x)
  endsSF (addW lb (expoW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))))
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (errDD m lb (tinyH m c1 x) (tinyLo m c1 c2 x))))

/-! ## The program -/

/-- The block in front of `b`, on the variable `x`. -/
def tinyInIR {Γ : List Ty} (c1 c2 : ℕ) (S : BitVec 64) (x : Var Γ .f64) (b : Exp Γ (.tup [.f64, .f64])) :
    Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "A tiny x: the result is c*x, for a c = c1 + c2 of which c1 has 26 bits. With the") <|
  .note (.rem "exponent of x taken off, m = x/2^k, h + l is c*m, h and the first product of l exact.") <|
  .let_ "ux" (.bits64 (.var x)) <|
  .unpack (names := ["ok", "c", "e"])
    (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word wTinyL)) (.word (S - wTinyL))) true)
      (.let_ "k" (.isub (.and (v# 0) (.word 0x7ff0000000000000#64)) (.word 0x3ff0000000000000#64)) <|
      .let_ "m" (.ofBits64 (.isub (v# 1) (v# 0))) <|
      .let_ "mh" (hi26IR (v# 0)) <|
      .let_ "h" (.mul64 (.f64 c1) (v# 0)) <|
      -- [h, mh, m, k, ux, …]
      .let_ "l" (.add64 (.mul64 (.f64 c1) (.sub64 (v# 2) (v# 1))) (.mul64 (.f64 c2) (v# 2))) <|
      .note (.rem "Rounding test: lb and ub are h + l moved down and up by w, more than its error. Where they") <|
      .note (.rem "are equal and d, what lb lacks of h + l, exceeds w, the sign of d tells on which side of") <|
      .note (.rem "lb the result lies. The exponent goes back on the word of lb.") <|
      .let_ "w" (.mul64 (v# 1) (.f64 wTinyE)) <|
      -- [w, l, h, mh, m, k, ux, …]
      .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0))) <|
      .let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1))) <|
      .let_ "d" (.add64 (.sub64 (v# 4) (v# 1)) (v# 3)) <|
      -- [d, ub, lb, w, l, h, mh, m, k, ux, …]
      .tcons (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
          (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
            (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64))) (.word 1#64) (.word 0#64))
        (.tcons (.ofBits64 (.iadd (.bits64 (v# 2)) (v# 8))) (.tcons (.bits64 (v# 0)) .tnil)))
      (.tcons (.word 0#64) (.tcons (.f64 0) (.tcons (.word 0#64) .tnil))))
    -- [e, c, ok, ux, …]
    (.ite (.expect (.ult (.word 0#64) (v# 2)) true) endsSIR (b.rename fun v => .succ (.succ (.succ (.succ v)))))

end Mathri.F64

namespace Mathri.IR

open FloatLib.Floats Mathri.F64

/-- The block in front of `b`, if `b` is a pair of binary64s. -/
def Exp.tinyArm (c1 c2 : ℕ) (S : BitVec 64) {Γ : List Ty} (x : Var Γ .f64) : {t : Ty} → Exp Γ t → Exp Γ t
  | .tup [.f64, .f64], b => tinyInIR c1 c2 S x b
  | _, b => b

/-- `e` with the block in front of its slow path, which is the second arm of the first choice of `e`; `x` is
the parameter. -/
def Exp.tinyIn (c1 c2 : ℕ) (S : BitVec 64) : {Γ : List Ty} → {t : Ty} → Var Γ .f64 → Exp Γ t → Exp Γ t
  | _, _, x, .let_ nm e b => .let_ nm e (Exp.tinyIn c1 c2 S x.succ b)
  | _, _, x, .note n e => .note n (Exp.tinyIn c1 c2 S x e)
  | _, _, x, .ite c a b => .ite c a (b.tinyArm c1 c2 S x)
  | _, _, _, e => e

def Fn1DI.tinyIn (f : Fn1DI) (c1 c2 : ℕ) (S : BitVec 64) (name : String := f.name) : Fn1DI :=
  ⟨name, f.body.tinyIn c1 c2 S .zero⟩

end Mathri.IR

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem endsSIR_free {Γ : List Ty} : (endsSIR (Γ := Γ)).noRnd = true := rfl

/-- The block's test. -/
private theorem test_iff (w a b d : BitVec 64) :
    (0#64).toNat < (if w.toNat < (if a = b then d else 0#64).toNat then 1#64 else 0#64).toNat ↔
      a = b ∧ w.toNat < d.toNat := by
  by_cases h2 : a = b <;> by_cases h3 : w.toNat < d.toNat <;> simp [h2, h3]

theorem tinyInIR_evalM (m : Mode) {Γ : List Ty} (c1 c2 : ℕ) (S : BitVec 64) (x : Var Γ .f64)
    (b : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ) :
    TinyTakes m c1 c2 S (ρ.get x) ∧
        (tinyInIR c1 c2 S x b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
          ((tinyEnds m c1 c2 (ρ.get x)).1, (tinyEnds m c1 c2 (ρ.get x)).2, ()) ∨
      (tinyInIR c1 c2 S x b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ := by
  have hr : ∀ (σ : Env (.u64 :: .f64 :: .u64 :: .u64 :: Γ)),
      (∀ {s : Ty} (v : Var Γ s), σ.get (.succ (.succ (.succ (.succ v)))) = ρ.get v) →
      (b.rename fun v => .succ (.succ (.succ (.succ v)))).evalM m (fun w => ExecFloat.Binary.ofNatBits w) σ =
          b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ :=
    fun σ h => b.rename_evalM m _ _ ρ σ h
  by_cases ht : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ρ.get x)) &&& 0x7fffffffffffffff#64) - wTinyL).toNat < (S - wTinyL).toNat
  · by_cases h : endsOKDD m (tinyW m c1 (ρ.get x)) (tinyH m c1 (ρ.get x)) (tinyLo m c1 c2 (ρ.get x))
    · refine .inl ⟨⟨ht, h⟩, ?_⟩
      simp only [tinyInIR, hi26IR, Exp.evalM, Env.get]
      rw [ite_eq_left (decide_eq_true ht)]
      refine (ite_eq_left ?_).trans ((Exp.evalM_of_noRnd m _ _ endsSIR_free _).trans (endsSIR_eval ..))
      refine decide_eq_true ?_
      simp only [decide_eq_true_eq]
      exact (test_iff _ _ _ _).2 ⟨h.1, h.2⟩
    · refine .inr ?_
      simp only [tinyInIR, hi26IR, Exp.evalM, Env.get]
      rw [ite_eq_left (decide_eq_true ht)]
      refine (ite_eq_right fun hc => h ?_).trans (hr _ fun _ => rfl)
      have := of_decide_eq_true hc
      simp only [decide_eq_true_eq] at this
      obtain ⟨a, b⟩ := (test_iff _ _ _ _).1 this
      exact ⟨a, b⟩
  · refine .inr ?_
    simp only [tinyInIR, hi26IR, Exp.evalM, Env.get]
    rw [ite_eq_right (fun hc => ht (of_decide_eq_true hc))]
    exact (ite_eq_right (show ¬(decide ((0#64).toNat < (0#64).toNat) = true) by decide)).trans (hr _ fun _ => rfl)

/-- **The program with the block** returns what it did, or the block's ends where it takes `x`. -/
theorem tinyIn_evalM (m : Mode) (c1 c2 : ℕ) (S : BitVec 64) (X : Binary64) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ (x : Var Γ .f64) (ρ : Env Γ), ρ.get x = X →
      (e.tinyIn c1 c2 S x).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
          e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ ∨
        TinyTakes m c1 c2 S X ∧ HEq ((e.tinyIn c1 c2 S x).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (((tinyEnds m c1 c2 X).1, (tinyEnds m c1 c2 X).2, ()) : Ty.denoteL [.f64, .f64]) := by
  induction e with
  | let_ nm e b _ ihb =>
    intro x ρ h
    simp only [Exp.tinyIn, Exp.evalM]
    exact ihb x.succ _ h
  | note n e ih =>
    intro x ρ h
    simp only [Exp.tinyIn, Exp.evalM]
    exact ih x ρ h
  | @ite Γ t c a b _ _ _ =>
    intro x ρ h
    have key : ∀ a b : Exp Γ (.tup [.f64, .f64]), _ := fun a b => tinyInIR_evalM m c1 c2 S x b ρ
    rcases t with _ | _ | _ | _ | ts
    iterate 4 exact .inl rfl
    rcases ts with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, ts⟩⟩⟩
    · exact .inl rfl
    · cases s1 <;> exact .inl rfl
    swap
    · cases s1 <;> cases s2 <;> exact .inl rfl
    cases s1
    case f64 =>
      cases s2
      case f64 =>
        simp only [Exp.tinyIn, Exp.tinyArm, Exp.evalM]
        split
        · exact .inl rfl
        · rcases key a b with ⟨h1, h2⟩ | h2
          · rw [h] at h1 h2
            exact .inr ⟨h1, heq_of_eq h2⟩
          · exact .inl h2
      all_goals exact .inl rfl
    all_goals exact .inl rfl
  | _ => intro x ρ _; exact .inl rfl

theorem tinyIn_runM (m : Mode) (f : Fn1DI) (c1 c2 : ℕ) (S : BitVec 64) (name : String) (x : Binary64) :
    (f.tinyIn c1 c2 S name).runM m x = f.runM m x ∨
      TinyTakes m c1 c2 S x ∧ (f.tinyIn c1 c2 S name).runM m x = tinyEnds m c1 c2 x := by
  rcases tinyIn_evalM m c1 c2 S x f.body .zero (.cons x .nil) rfl with h | ⟨h1, h2⟩
  · exact .inl (congrArg (fun r : Ty.denoteL [.f64, .f64] => ((r.1, r.2.1) : Binary64 × Binary64)) h)
  · exact .inr ⟨h1, congrArg (fun r : Ty.denoteL [.f64, .f64] => ((r.1, r.2.1) : Binary64 × Binary64))
      (eq_of_heq h2)⟩

/-! ## What the ends are -/

/-- `m = x/2^k`. -/
private theorem tinyM_spec {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    ∃ k : ℤ, k = ((ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1023 ∧
      expoW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) = BitVec.ofInt 64 (k * 2 ^ 52) ∧
      Fin64 (tinyM x) ∧ val x = val (tinyM x) * 2 ^ k ∧ 1 ≤ |val (tinyM x)| ∧ |val (tinyM x)| < 2 := by
  have hw := toNatBits_lt64 x
  have hf := (fin_iff_word64 x).1 fx
  have ha := (word_cmp fx h0).2.1 rfl
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  rw [← ha] at b1 b2
  have he := expoW_eq (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 =
    ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 by omega] at he
  generalize hE : ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 = E at *
  have e : tinyM x = addW x (BitVec.ofInt 64 (-((E : ℤ) - 1023) * 2 ^ 52)) := by
    unfold tinyM addW
    rw [he, BitVec.sub_eq_add_neg, neg_mul, BitVec.ofInt_neg]
  have hk := two_zpow_pos (-((E : ℤ) - 1023))
  have p1 := mul_le_mul_of_nonneg_right b1 hk.le
  have p2 := mul_lt_mul_of_pos_right b2 hk
  rw [← zpow_add₀ (by norm_num), show (E : ℤ) - 1023 + -((E : ℤ) - 1023) = 0 by ring, zpow_zero] at p1
  rw [← zpow_add₀ (by norm_num), show (E : ℤ) - 1022 + -((E : ℤ) - 1023) = 1 by ring, zpow_one] at p2
  have q1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have q2 : (2 : ℝ) < 2 ^ (1024 : ℤ) :=
    (by norm_num : (2 : ℝ) < 2 ^ (2 : ℤ)).trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f, v⟩ := shift_word fx (k := -((E : ℤ) - 1023))
    ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans b1) (q1.trans p1) (p2.trans q2)
  have av : |val x * 2 ^ (-((E : ℤ) - 1023))| = |val x| * 2 ^ (-((E : ℤ) - 1023)) := by
    rw [abs_mul, abs_of_pos hk]
  refine ⟨_, rfl, he, e ▸ f, ?_, ?_, ?_⟩
  · rw [e, v, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  · rw [e, v, av]; exact p1
  · rw [e, v, av]; exact p2

set_option maxRecDepth 8000 in
/-- The two parts of a number of `[1, 2)`, of either sign. -/
private theorem split {y : Binary64} (fy : Fin64 y) (h1 : 1 ≤ |val y|) (h2 : |val y| < 2) :
    ∃ K R : ℤ, |K| < 2 ^ 26 ∧ |R| < 2 ^ 27 ∧ Fin64 (hi26 y) ∧ val (hi26 y) = K * 2 ^ (-25 : ℤ) ∧
      val y - val (hi26 y) = R * 2 ^ (-52 : ℤ) := by
  have hw := toNatBits_lt64 y
  have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := y) (by omega)
    have q : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [this, q, h1]
  have ha := (word_cmp fy h0).2.1 rfl
  have hv := val_word fy h0
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits y % 2 ^ 63)
  rw [← ha] at b1 b2
  have hE : ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 = 1023 := by
    generalize ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 = E at *
    have a1 : ((E : ℕ) : ℤ) - 1023 < 1 := by
      refine (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ?_
      rw [zpow_one]; exact b1.trans_lt h2
    have a2 : 0 < ((E : ℕ) : ℤ) - 1022 := by
      refine (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ?_
      rw [zpow_zero]; exact h1.trans_lt b2
    omega
  have eh : hi26 y = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits y / 2 ^ 27 * 2 ^ 27) := by
    unfold hi26
    rw [and_half26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have tb := toNatBits_ofNatBits_lt (ExecFloat.Binary.toNatBits y / 2 ^ 27 * 2 ^ 27) (by omega)
  have fh : Fin64 (hi26 y) := by rw [eh]; exact (fin_iff_word64 _).2 (by rw [tb]; omega)
  have hv' := val_word fh (by rw [eh, tb]; omega)
  rw [eh, tb, ← eh] at hv'
  unfold wordAbs at hv hv'
  rw [hE] at hv
  rw [show ExecFloat.Binary.toNatBits y / 2 ^ 27 * 2 ^ 27 % 2 ^ 63 / 2 ^ 52 = 1023 by omega,
    show ExecFloat.Binary.toNatBits y / 2 ^ 27 * 2 ^ 27 % 2 ^ 63 % 2 ^ 52 =
      ExecFloat.Binary.toNatBits y % 2 ^ 52 / 2 ^ 27 * 2 ^ 27 by omega] at hv'
  rw [show ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 52 = ExecFloat.Binary.toNatBits y % 2 ^ 52 / 2 ^ 27 * 2 ^ 27 +
      ExecFloat.Binary.toNatBits y % 2 ^ 27 by omega] at hv
  obtain ⟨n, hn, nl⟩ : ∃ n, n = ExecFloat.Binary.toNatBits y % 2 ^ 52 / 2 ^ 27 ∧ n < 2 ^ 25 := ⟨_, rfl, by omega⟩
  obtain ⟨r, hr, rl⟩ : ∃ r, r = ExecFloat.Binary.toNatBits y % 2 ^ 27 ∧ r < 2 ^ 27 := ⟨_, rfl, by omega⟩
  rw [← hn, ← hr] at hv
  rw [← hn] at hv'
  by_cases hs : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · rw [ite_eq_left hs] at hv
    rw [ite_eq_left (by omega)] at hv'
    refine ⟨2 ^ 25 + n, r, by rw [abs_lt]; omega, by rw [abs_lt]; omega, fh, ?_, ?_⟩
    · rw [hv']; push_cast; norm_num; ring
    · rw [hv, hv']; push_cast; norm_num; ring
  · rw [ite_eq_right hs] at hv
    rw [ite_eq_right (by omega)] at hv'
    refine ⟨-(2 ^ 25 + n), -r, by rw [abs_lt]; omega, by rw [abs_lt]; omega, fh, ?_, ?_⟩
    · rw [hv']; push_cast; norm_num; ring
    · rw [hv, hv']; push_cast; norm_num; ring

/-- The constants of a block: `c1 = n/2^s` of 26 bits, `c1 + c2` within `2^-76` of `c`. -/
structure TinyC (c1 c2 : ℕ) (c : ℝ) : Prop where
  head : ∃ n s : ℕ, n < 2 ^ 26 ∧ s ≤ 30 ∧ Fin64 (ExecFloat.Binary.ofNatBits c1 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits c1 : Binary64) = n * 2 ^ (-(s : ℤ))
  lo : 1 / 2 ≤ val (ExecFloat.Binary.ofNatBits c1 : Binary64)
  hi : val (ExecFloat.Binary.ofNatBits c1 : Binary64) ≤ 4
  f2 : Fin64 (ExecFloat.Binary.ofNatBits c2 : Binary64)
  small : |val (ExecFloat.Binary.ofNatBits c2 : Binary64)| ≤ 1 / 2 ^ 24
  near : |val (ExecFloat.Binary.ofNatBits c1 : Binary64) + val (ExecFloat.Binary.ofNatBits c2 : Binary64) - c| ≤
    1 / 2 ^ 76

/-- `h + l` near `c·m`. -/
private theorem hl_spec (m : Mode) {c1 c2 : ℕ} {c : ℝ} (hc : TinyC c1 c2 c) {x : Binary64} (fm : Fin64 (tinyM x))
    (m1 : 1 ≤ |val (tinyM x)|) (m2 : |val (tinyM x)| < 2) :
    Fin64 (tinyH m c1 x) ∧ Fin64 (tinyLo m c1 c2 x) ∧ |val (tinyLo m c1 c2 x)| ≤ 1 / 2 ^ 21 ∧
      |val (tinyH m c1 x) + val (tinyLo m c1 c2 x) - c * val (tinyM x)| ≤ 1 / 2 ^ 71 := by
  obtain ⟨K, R, hK, hR, fh, vh, vd⟩ := split fm m1 m2
  obtain ⟨⟨n, s, hn, hs, f1, v1⟩, lo, hi, f2, sm, nr⟩ := hc
  unfold tinyLo tinyH tinyMh
  set M := tinyM x
  set C1 : Binary64 := ExecFloat.Binary.ofNatBits c1
  set C2 : Binary64 := ExecFloat.Binary.ofNatBits c2
  have big : (16 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have aR : |(R : ℝ)| < 2 ^ 27 := by exact_mod_cast hR
  have ad : |val M - val (hi26 M)| ≤ 1 / 2 ^ 25 := by
    rw [vd, abs_mul, abs_of_pos (two_zpow_pos _)]
    norm_num at aR ⊢; linarith only [aR]
  have ah : |val (hi26 M)| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val (hi26 M)) (val M)
    rw [abs_sub_comm] at this
    norm_num at ad this ⊢; linarith only [this, ad, m2]
  have a1 : |val C1| ≤ 4 := by rw [abs_of_nonneg (by linarith only [lo])]; exact hi
  have anK : |(n : ℤ) * K| < 2 ^ 52 := by
    rw [abs_mul, Nat.abs_cast]
    calc (n : ℤ) * |K| ≤ 2 ^ 26 * |K| := mul_le_mul_of_nonneg_right (by omega) (abs_nonneg K)
      _ < 2 ^ 26 * 2 ^ 26 := by omega
      _ = _ := by norm_num
  have anR : |(n : ℤ) * R| ≤ 2 ^ 53 := by
    rw [abs_mul, Nat.abs_cast]
    calc (n : ℤ) * |R| ≤ 2 ^ 26 * |R| := mul_le_mul_of_nonneg_right (by omega) (abs_nonneg R)
      _ ≤ 2 ^ 26 * 2 ^ 27 := by omega
      _ = _ := by norm_num
  -- the exact ones
  obtain ⟨fH, vH⟩ := mulM_exact m f1 fh (by
      rw [abs_mul]; refine le_trans (mul_le_mul a1 ah (abs_nonneg _) (by norm_num)) (le_trans (by norm_num) big)) (by
      have := onGrid_of_int_le ((n : ℤ) * K) (-(s : ℤ) + -25) (by omega) (by omega)
      rwa [zpow_add₀ (by norm_num), Int.cast_mul, Int.cast_natCast,
        show (n : ℝ) * K * (2 ^ (-(s : ℤ)) * 2 ^ (-25 : ℤ)) = n * 2 ^ (-(s : ℤ)) * (K * 2 ^ (-25 : ℤ)) by ring,
        ← v1, ← vh] at this)
  obtain ⟨fD, vD⟩ := subM_exact m fm fh (by
      refine ad.trans (le_trans ?_ big); norm_num) (by
      rw [vd]; exact onGrid_of_int_le R (-52) (by omega) (by norm_num))
  have aD : |val (ExecFloat.Binary.sub M (hi26 M) m)| ≤ 1 / 2 ^ 25 := by rw [vD]; exact ad
  have aP : |val C1 * val (ExecFloat.Binary.sub M (hi26 M) m)| ≤ 1 / 2 ^ 23 := by
    rw [abs_mul]; refine le_trans (mul_le_mul a1 aD (abs_nonneg _) (by norm_num)) (by norm_num)
  obtain ⟨fP, vP⟩ := mulM_exact m f1 fD (aP.trans (le_trans (by norm_num) big)) (by
      have := onGrid_of_int_le ((n : ℤ) * R) (-(s : ℤ) + -52) anR (by omega)
      rwa [zpow_add₀ (by norm_num), Int.cast_mul, Int.cast_natCast,
        show (n : ℝ) * R * (2 ^ (-(s : ℤ)) * 2 ^ (-52 : ℤ)) = n * 2 ^ (-(s : ℤ)) * (R * 2 ^ (-52 : ℤ)) by ring,
        ← v1, ← vd, ← vD] at this)
  -- the rounded ones
  have aQ : |val C2 * val M| ≤ 1 / 2 ^ 23 := by
    rw [abs_mul]; refine le_trans (mul_le_mul sm m2.le (abs_nonneg _) (by norm_num)) (by norm_num)
  obtain ⟨fQ, eQ⟩ := mulM_err m f2 fm (aQ.trans (le_trans (by norm_num) big))
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 90 := by
    have : 2 * η ≤ 2 ^ (-90 : ℤ) := by
      rw [show η = 2 ^ (-1075 : ℤ) from rfl, show (2 : ℝ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
        rw [show (-1074 : ℤ) = 1 + -1075 from rfl, zpow_add₀ (by norm_num), zpow_one]]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * η := ⟨_, rfl⟩
  rw [← ht] at hη
  rw [hu, ← ht] at eQ
  set Q := ExecFloat.Binary.mul C2 M m
  set P := ExecFloat.Binary.mul C1 (ExecFloat.Binary.sub M (hi26 M) m) m
  have aQ' : |val Q| ≤ 1 / 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub (val Q) (val C2 * val M)
    norm_num at this eQ aQ hη ⊢; linarith only [this, eQ, aQ, hη]
  have aS : |val P + val Q| ≤ 3 / 2 ^ 23 := by
    have := abs_add_le (val P) (val Q)
    rw [vP] at this ⊢
    norm_num at this aP aQ' ⊢; linarith only [this, aP, aQ']
  obtain ⟨fL, eL⟩ := addM_err m fP fQ (aS.trans (le_trans (by norm_num) big))
  rw [hu, ← ht] at eL
  change _ ∧ Fin64 (ExecFloat.Binary.add P Q m) ∧ |val (ExecFloat.Binary.add P Q m)| ≤ _ ∧
    |val (ExecFloat.Binary.mul C1 (hi26 M) m) + val (ExecFloat.Binary.add P Q m) - c * val M| ≤ _
  refine ⟨fH, fL, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.add P Q m)) (val P + val Q)
    norm_num at this eL aS hη ⊢; linarith only [this, eL, aS, hη]
  · have e : val (ExecFloat.Binary.mul C1 (hi26 M) m) + val (ExecFloat.Binary.add P Q m) - c * val M =
        (val (ExecFloat.Binary.add P Q m) - (val P + val Q)) + (val Q - val C2 * val M) +
          (val C1 + val C2 - c) * val M := by
      rw [vH, vP, vD]; ring
    rw [e]
    have t1 := abs_add_le (val (ExecFloat.Binary.add P Q m) - (val P + val Q) + (val Q - val C2 * val M))
      ((val C1 + val C2 - c) * val M)
    have t2 := abs_add_le (val (ExecFloat.Binary.add P Q m) - (val P + val Q)) (val Q - val C2 * val M)
    have t3 : |(val C1 + val C2 - c) * val M| ≤ 1 / 2 ^ 75 := by
      rw [abs_mul]; exact (mul_le_mul nr m2.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
    norm_num at t1 t2 t3 eL eQ aS aQ hη ⊢
    linarith only [t1, t2, t3, eL, eQ, aS, aQ, hη]

/-- **The ends of the block** enclose any `v` within `(15/16)·2^-65·|x|` of `c·x`, in every mode. -/
theorem tinyIn_ends (m : Mode) {c1 c2 : ℕ} {S : BitVec 64} {c v : ℝ} (hc : TinyC c1 c2 c)
    (hL : 0x0030000000000000 ≤ S.toNat) (hS : S.toNat ≤ 0x3ff0000000000000) {x : Binary64} (h : TinyTakes m c1 c2 S x)
    (hv : |val x| < wordAbs S.toNat → |v - c * val x| ≤ |val x| * (15 / 16 / 2 ^ 65)) :
    Fin64 x ∧ val x ≠ 0 ∧ |val x| < wordAbs S.toNat ∧ EnclX (tinyEnds m c1 c2 x).1 (tinyEnds m c1 c2 x).2 v := by
  obtain ⟨ht, hok⟩ := h
  have hr : 0x0030000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < S.toNat := by
    have a := word64_abs_toNat x
    unfold TinyAt wTinyL at ht
    rw [BitVec.toNat_sub, BitVec.toNat_sub, a] at ht
    have := toNatBits_lt64 x
    have e : (0x0030000000000000#64).toNat = 0x0030000000000000 := rfl
    rw [e] at ht
    omega
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨k, hk, he, fm, vx, m1, m2⟩ := tinyM_spec fx (by omega)
  have xS := (word_cmp fx (c := S.toNat) (by omega)).1 hr.2
  have h2k := two_zpow_pos k
  have x0 : val x ≠ 0 := by
    rw [vx]; refine mul_ne_zero (fun e => ?_) h2k.ne'
    rw [e, abs_zero] at m1; norm_num at m1
  refine ⟨fx, x0, xS, ?_⟩
  obtain ⟨fH, fL, aL, near⟩ := hl_spec m hc fm m1 m2
  -- `v / 2^k`
  set V := v / 2 ^ k with hV
  have ev : v = V * 2 ^ k := by rw [hV, div_mul_cancel₀ _ h2k.ne']
  have nV : |V - c * val (tinyM x)| ≤ |val (tinyM x)| * (15 / 16 / 2 ^ 65) := by
    have := hv xS
    rw [vx, ev, show V * 2 ^ k - c * (val (tinyM x) * 2 ^ k) = (V - c * val (tinyM x)) * 2 ^ k by ring, abs_mul,
      abs_mul, abs_of_pos h2k, mul_right_comm] at this
    exact le_of_mul_le_mul_right this h2k
  have hcl : 49 / 100 ≤ c ∧ c ≤ 41 / 10 := by
    have a := abs_le.1 hc.near
    have b := abs_le.1 hc.small
    have d := hc.lo
    have f := hc.hi
    norm_num at a b d
    constructor
    · linarith only [a.2, b.1, d]
    · linarith only [a.1, b.2, f]
  have acM : 49 / 100 * |val (tinyM x)| ≤ |c * val (tinyM x)| ∧ |c * val (tinyM x)| ≤ 82 / 10 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hcl.1] : 0 ≤ c)]
    exact ⟨mul_le_mul_of_nonneg_right hcl.1 (abs_nonneg _),
      (mul_le_mul hcl.2 m2.le (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩
  have t1 := abs_sub_abs_le_abs_sub (c * val (tinyM x)) V
  rw [abs_sub_comm] at t1
  have t2 := abs_sub_abs_le_abs_sub V (c * val (tinyM x))
  have V1 : 48 / 100 * |val (tinyM x)| ≤ |V| := by
    norm_num at nV; linarith only [t1, nV, acM.1, m1]
  have V2 : |V| ≤ 9 := by
    norm_num at nV; linarith only [t2, nV, acM.2, m2]
  have hE := of_decodes (w := wTinyE) (q := 1 / 2 ^ 62) (by decide +kernel)
  have H : NearDD (ExecFloat.Binary.ofNatBits wTinyE) (tinyH m c1 x) (tinyLo m c1 c2 x) V (1 / 2 ^ 62)
      (1 / 2 ^ 62 / 2) := by
    refine ⟨fH, fL, hE.1, by rw [hE.2]; norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · have := abs_sub_le (val (tinyH m c1 x) + val (tinyLo m c1 c2 x)) (c * val (tinyM x)) V
      rw [abs_sub_comm (c * val (tinyM x)) V] at this
      norm_num at this near nV ⊢
      linarith only [this, near, nV, V1, m1]
    · norm_num at aL ⊢; linarith only [aL, V1, m1]
    · refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-900 : ℤ) ≤ -2)) ?_
      norm_num; linarith only [V1, m1]
    · refine V2.trans (le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (4 : ℤ) ≤ 900)))
      norm_num
  have ok := endsDD_ok H hok
  have := endsOK_shift ok (by linarith only [V1, m1]) (by linarith only [V2]) (k := k) (by omega) (by omega)
  rw [← he, ← ev] at this
  exact enclX_ends this

end Mathri.F64
