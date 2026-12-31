/-
`Mathri.Special.Ndtr.shellF` with FMA, for `expx2`, `expmx2` and `npdf` (`_p0`): the square by one FMA
(`sqF`, the same values as `Mathri.Special.Ndtr.sqDD`) and the kernel of `exp` on FMAs
(`Mathri.Exp.efKer64F`), corrected by `Yl` as `ddKer` is (`ddKerF`). `shellC fm`, `shellCIR fm` and
`sqC fm` choose between the two, and `main_expC` and `sqC_spec` hold for both.
-/
module

public import Mathri.Special.Ndtr.F64.Square
public import Mathri.Exp.F64.KernelF
public import Mathri.F64.ProdE
import all Mathri.Special.Ndtr.F64.ExpDD
import all Mathri.Exp.F64.KernelF
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.Expx2

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp Mathri.Special.Ndtr FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The square -/

/-- `a² = p + e` by one FMA. -/
def sqF (a : Binary64) : Binary64 × Binary64 := (a * a, ExecFloat.Binary.fma a a (-(a * a)))

def sqFIR : PairIR := fun {_} =>
  .let_ "" (.mul64 (v# 0) (v# 0))
    (.tcons (v# 0) (.tcons (.fma64 (v# 1) (v# 1) (.neg64 (v# 0))) .tnil))

theorem sqFIR_Eval : PairIR.Eval sqFIR sqF := by
  intro pool Γ a ρ
  simp only [sqFIR, Exp.evalP, Env.get]
  rfl

def sqC (fm : Bool) (a : Binary64) : Binary64 × Binary64 := if fm then sqF a else sqDD a

def sqCIR (fm : Bool) : PairIR := fun {_} => if fm then sqFIR else sqDDIR

theorem sqCIR_Eval (fm : Bool) : PairIR.Eval (sqCIR fm) (sqC fm) := by
  cases fm
  · exact sqDDIR_Eval
  · exact sqFIR_Eval

/-- `Mathri.Special.Ndtr.sqDD_spec`, for either square. -/
theorem sqC_spec (fm : Bool) {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 28 ≤ val a)
    (h2 : val a ≤ 64) :
    Fin64 (sqC fm a).1 ∧ Fin64 (sqC fm a).2 ∧ val (sqC fm a).1 + val (sqC fm a).2 = val a ^ 2 ∧
      |val (sqC fm a).2| ≤ 1 / 2 ^ 53 * val a ^ 2 + 1 / 2 ^ 1000 := by
  have h := sqDD_spec fa h1 h2
  cases fm
  · exact h
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  have hlo : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a| := by
    rw [abs_of_pos ha0]; exact le_trans (by norm_num) h1
  have hhi : |val a| ≤ 2 ^ (500 : ℤ) := by
    rw [abs_of_pos ha0]; exact h2.trans (by norm_num)
  have hs : val a * val a ≤ 4096 := by
    have := mul_le_mul h2 h2 ha0.le (by norm_num); linarith only [this]
  obtain ⟨-, f2, v⟩ := @prodE_spec ⟨true⟩ a a fa fa hlo hhi hlo hhi
    (by rw [abs_of_nonneg (mul_self_nonneg _)]; exact hs.trans (by norm_num))
  have e : @prodE ⟨true⟩ a a (a * a) = (sqF a).2 := rfl
  rw [e] at f2 v
  obtain ⟨f1, -, v1, b⟩ := h
  have ev : val (sqF a).2 = val (sqDD a).2 := by
    have : val (sqDD a).1 = val (a * a) := rfl
    rw [v]; linarith only [v1, this, pow_two (val a)]
  exact ⟨f1, f2, by show val (a * a) + val (sqF a).2 = _; rw [ev]; exact v1,
    by show |val (sqF a).2| ≤ _; rw [ev]; exact b⟩

/-! ## The kernel -/

/-- The kernel of `e^(Yh + Yl)` on `exp`'s kernel with FMAs. -/
def ddKerF (Y : Binary64 → Binary64 × Binary64) : Ker64 := fun a =>
  corr (efKer64F Mathri.Exp.F64.Inst.E (Y a).1) (Y a).2

def ddKerFIR (YI : PairIR) : Ker64IR := fun {_} =>
  .unpack YI
  -- [yl, yh, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (.let_ "" (v# 1) (efKer64FIR Mathri.Exp.F64.Inst.E))
  -- [sb, fl, th, yl, yh, a, …]
  (.tcons (v# 2) (.tcons (.add64 (v# 1) (.mul64 (v# 2) (v# 3))) (.tcons (v# 0) .tnil))))

theorem ddKerFIR_Eval {YI : PairIR} {Y : Binary64 → Binary64 × Binary64} (h : PairIR.Eval YI Y) :
    Ker64IR.Eval (ddKerFIR YI) (ddKerF Y) := by
  intro pool Γ a ρ
  unfold PairIR.Eval at h
  have hk := efKer64FIR_Eval Mathri.Exp.F64.Inst.E
  unfold Ker64IR.Eval at hk
  simp only [ddKerFIR, Exp.evalP, h, hk, Env.pushT, List.reverseAux, Env.get]
  rfl

/-- `efKer64F_spec` with the slack of its reduction kept in the range of `ie`. -/
private theorem ker_slackF {x : Binary64} (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x)
    (hhi : val x < 1024 * Real.log 2) :
    ∃ ie : ℤ, val x / Real.log 2 - 1 + 1 / 15000 ≤ ie ∧ ie ≤ val x / Real.log 2 + 1 / 8000 ∧
      ((efKer64F Mathri.Exp.F64.Inst.E x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (efKer64F Mathri.Exp.F64.Inst.E x).1 ∧ Fin64 (efKer64F Mathri.Exp.F64.Inst.E x).2.1 ∧
      |val (efKer64F Mathri.Exp.F64.Inst.E x).1 + val (efKer64F Mathri.Exp.F64.Inst.E x).2.1 -
          (2 : ℝ) ^ (val x / Real.log 2 - ie)| ≤ 44 / 2 ^ 69 * (2 : ℝ) ^ (val x / Real.log 2 - ie) ∧
      |val (efKer64F Mathri.Exp.F64.Inst.E x).2.1| ≤ (2 : ℝ) ^ (val x / Real.log 2 - ie) / 2 ^ 12 := by
  have hI := Mathri.Exp.F64.Inst.inst
  obtain ⟨ie, a1, a2, hsc, fth, ffl, herr, hfl⟩ := efKer64F_spec hI hx hlo hhi
  obtain ⟨k, hk1, hk2, -, -, -, hkY, hmod⟩ := ef64F_red hI.red hx hlo hhi
  obtain ⟨ie', i0, i1, hi0, hi1, hk, -, -, hsc'⟩ :=
    e64_bits _ (toNatBits_lt64 (ExecFloat.Binary.fma x (d64 Mathri.Exp.F64.Inst.E.wInv) (d64 wSH52)))
      k hk1 hk2 hmod
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  have hkr : (k : ℝ) = 4096 * ie' + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  obtain ⟨hk3, hk4⟩ := abs_le.1 hkY
  have b1 : val x / Real.log 2 - 1 + 1 / 15000 ≤ ie' := by linarith only [hk3, hkr, hi0r, hi1r]
  have b2 : (ie' : ℝ) ≤ val x / Real.log 2 + 1 / 8000 := by linarith only [hk4, hkr, hi0p, hi1p]
  -- both `ie` and `ie'` give the word of `sb`, and both are near `x / log 2`
  have e : ie = ie' := by
    have hw : BitVec.ofInt 64 (ie * 2 ^ 52) = BitVec.ofInt 64 (ie' * 2 ^ 52) := hsc.symm.trans hsc'
    have h := congrArg BitVec.toNat hw
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at h
    have d : -2 < ie - ie' ∧ ie - ie' < 2 := by
      have c1 : (ie : ℝ) - ie' < 2 := by linarith only [a2, b1]
      have c2 : -2 < (ie : ℝ) - ie' := by linarith only [a1, b2]
      exact ⟨by exact_mod_cast c2, by exact_mod_cast c1⟩
    omega
  rw [← e] at b1 b2
  exact ⟨ie, b1, b2, hsc, fth, ffl, herr, hfl⟩

/-- **The kernel** on an exponent `Yh + Yl` within `2^-60` of `Z`. -/
theorem ddKerF_spec {Y : Binary64 → Binary64 × Binary64} {a : Binary64} {Z : ℝ}
    (fh : Fin64 (Y a).1) (fl : Fin64 (Y a).2) (hlo : -1075 * Real.log 2 < val (Y a).1)
    (hhi : val (Y a).1 < 1024 * Real.log 2) (hl : |val (Y a).2| ≤ 3 / 2 ^ 44)
    (hZ : |val (Y a).1 + val (Y a).2 - Z| ≤ 1 / 2 ^ 60) :
    KerOK' (13 / 2 ^ 58) (Z / Real.log 2) (ddKerF Y a) := by
  obtain ⟨ie, h1, h2, h3, f1, f2, h4, h5⟩ := ker_slackF fh hlo hhi
  exact corr_spec h1 h2 h3 f1 f2 h4 h5 fl hl hZ

def kerC (fm : Bool) (Y : Binary64 → Binary64 × Binary64) : Ker64 :=
  if fm then ddKerF Y else ddKer En Y

/-- `Mathri.Special.Ndtr.main_exp`, for either kernel. -/
theorem main_expC (fm : Bool) {Y : Binary64 → Binary64 × Binary64} {sub : BitVec 64} {a : Binary64}
    {Z : ℝ} (fh : Fin64 (Y a).1) (fl : Fin64 (Y a).2) (hl : |val (Y a).2| ≤ 3 / 2 ^ 44)
    (hZ : |val (Y a).1 + val (Y a).2 - Z| ≤ 1 / 2 ^ 60)
    (hlo : -1075 * Real.log 2 + 1 / 2 ^ 10 ≤ Z) (hhi : Z ≤ (1024 - 1 / 2 ^ 45) * Real.log 2)
    (hh : val (Y a).1 < 1024 * Real.log 2)
    (hsub : ExecFloat.Binary.toNatBits a < sub.toNat ↔ -1022 * Real.log 2 ≤ Z) :
    Fin64 (Exp2.e64MainG sub (kerC fm Y) a) ∧
      |val (Exp2.e64MainG sub (kerC fm Y) a) - Real.exp Z| ≤ ulp (Real.exp Z) := by
  cases fm
  · exact main_exp fh fl hl hZ hlo hhi hh hsub
  have hL := Mathri.Real.log2_pos
  have h1 : -1075 * Real.log 2 < val (Y a).1 := by
    have a1 := (abs_le.1 hZ).1
    have a2 := (abs_le.1 hl).2
    linarith only [a1, a2, hlo]
  have hK := ddKerF_spec (Z := Z) fh fl h1 hh hl hZ
  have h := main_spec (sub := sub) (ker := ddKerF Y) (X := Z / Real.log 2) (by norm_num)
    (by norm_num) hK (by rw [lt_div_iff₀ hL]; linarith only [hlo])
    (by rw [div_le_iff₀ hL]; exact hhi) (hsub.trans (by rw [le_div_iff₀ hL]))
  rwa [← Mathri.Real.exp_eq_two_rpow] at h

/-! ## The shell -/

/-- `Mathri.Special.Ndtr.shellF` with the kernel of `fm`. -/
def shellC (fm : Bool) (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64)
    (Y : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if ax.toNat < hi.toNat then
    if ax.toNat < lo.toNat then f64w c0 else e64MainG sub (kerC fm Y) (f64w ax.toNat)
  else if ax.toNat < (0x7ff0000000000001#64).toNat then f64w ci.toNat
  else f64w (0x7ff8000000000000#64).toNat

def shellFIR (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64) (YI : PairIR) : Exp [.f64] .f64 :=
  -- ax: [ax, x]
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word hi))
    (.ite (.ult (v# 0) (.word lo)) (.f64 c0)
      -- [y, sb, fl, th, a, ax, x]
      (.let_ "y" (.ofBits64 (v# 0))
        (.unpack (ddKerFIR YI)
          (.let_ "" (.add64 (v# 2) (v# 1))
            (.ite (.ult (v# 5) (.word sub))
              (scaleIR (v# 0) (v# 1))
              (.mul64 (.ofBits64 (.iadd (.iadd (.bits64 (v# 0)) (.shl (.shr (v# 1) 12) 52))
                (.word 0x0400000000000000#64))) (.f64 wM64)))))))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      (.ofBits64 (.word ci)) (.ofBits64 (.word 0x7ff8000000000000#64))))

def shellCIR (fm : Bool) (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64) (YI : PairIR) :
    Exp [.f64] .f64 :=
  if fm then shellFIR lo hi sub c0 ci YI else shellIR lo hi sub c0 ci YI

/-- **The program is the model.** -/
theorem shellCIR_run (fm : Bool) (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64) {YI : PairIR}
    {Y : Binary64 → Binary64 × Binary64} (h : PairIR.Eval YI Y) (name : String) (x : Binary64) :
    (⟨name, shellCIR fm lo hi sub c0 ci YI⟩ : Fn1D).run x = shellC fm lo hi sub c0 ci Y x := by
  cases fm
  · exact shellIR_run lo hi sub c0 ci h name x
  have hk := ddKerFIR_Eval h
  unfold Ker64IR.Eval at hk
  unfold Fn1D.run shellCIR shellFIR shellC kerC e64MainG scaleF
  simp only [↓reduceIte, Exp.evalP, scaleIR, hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]
  rw [show (ExecFloat.Binary.toNatBits (f64w (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64).toNat)) = _ from word_f64w (BitVec.isLt _), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- The two shells differ on the main path only. -/
theorem shellC_eq (fm : Bool) (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64)
    (Y : Binary64 → Binary64 × Binary64) (x : Binary64)
    (h : ¬(lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat)) :
    shellC fm lo hi sub c0 ci Y x = shellF lo hi sub c0 ci Y x := by
  unfold shellC shellF
  dsimp only
  rw [ax_toNat]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat
  · have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat := by omega
    simp only [ite_eq_left h1, ite_eq_left h2]
  · simp only [ite_eq_right h1]

/-- NaN and the infinities. -/
theorem shellC_special (fm : Bool) (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64)
    (Y : Binary64 → Binary64 × Binary64) (hhi : hi.toNat ≤ 0x7ff0000000000000) :
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (shellC fm lo hi sub c0 ci Y x) = true) ∧
    shellC fm lo hi sub c0 ci Y inf64 = f64w ci.toNat ∧
    shellC fm lo hi sub c0 ci Y ninf64 = f64w ci.toNat := by
  obtain ⟨s1, s2, s3⟩ := shellF_special lo hi sub c0 ci Y hhi
  have i1 : ExecFloat.Binary.toNatBits inf64 % 2 ^ 63 = 0x7ff0000000000000 := by decide
  have i2 : ExecFloat.Binary.toNatBits ninf64 % 2 ^ 63 = 0x7ff0000000000000 := by decide
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := sp64_nan_word hx
    rw [shellC_eq _ _ _ _ _ _ _ _ (by omega)]; exact s1 x hx
  · rw [shellC_eq _ _ _ _ _ _ _ _ (by rw [i1]; omega)]; exact s2
  · rw [shellC_eq _ _ _ _ _ _ _ _ (by rw [i2]; omega)]; exact s3

/-- The three cases of a finite input. -/
theorem shellC_fin (fm : Bool) (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64)
    (Y : Binary64 → Binary64 × Binary64) {x : Binary64} (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat ∧ shellC fm lo hi sub c0 ci Y x = f64w c0) ∨
    (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat ∧
      shellC fm lo hi sub c0 ci Y x =
        e64MainG sub (kerC fm Y) (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63))) ∨
    (hi.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      shellC fm lo hi sub c0 ci Y x = f64w ci.toNat) := by
  rcases shellF_fin lo hi sub c0 ci Y hx with ⟨h, he⟩ | ⟨h, h', -⟩ | ⟨h, he⟩
  · by_cases hl : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
    · omega
    exact .inl ⟨h, (shellC_eq _ _ _ _ _ _ _ _ (by omega)).trans he⟩
  · refine .inr (.inl ⟨h, h', ?_⟩)
    unfold shellC
    dsimp only
    rw [ax_toNat, ite_eq_left h', ite_eq_right (by omega)]
  · by_cases hl : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat
    · omega
    exact .inr (.inr ⟨h, (shellC_eq _ _ _ _ _ _ _ _ (by omega)).trans he⟩)

end Mathri.Special.Expx2
