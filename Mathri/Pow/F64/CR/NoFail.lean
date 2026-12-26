/-
**No run of the correctly rounded binary64 `pow` with `y` an integer from `-180` to `13113`, or
`|y| > 2^53`, fails** (`powCR_noFail`, `Mathri.Pow.PowNFy`): where the accurate path returns `paUnd`,
`x^y` lies within `2^-248·x^y` of a midpoint (`paAcc_und`), so it is that midpoint, by the axiom
`Mathri.TMD.pow_tmd`, for `-3 ≤ y ≤ 4` by `zpow_far54`, or for `|y| > 2^53`, where `y` is an integer, by
the axiom `Mathri.TMD.pown_tmd` (`pow_big_mid`); and the exact path takes every midpoint
(`px_mid`). The core consults the accurate path only on its domain (`pcCore_nf`), and the shell
calls the core only on finite `x > 0`, `y ≠ 0` (`powGF_nf`). For any other `y` nothing excludes a
run that fails.
-/
module

public import Mathri.Pow.F64.CR.Spec
public import Mathri.Pow.F64.CR.Und
public import Mathri.Pow.F64.CR.Mid
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.ZpowFar
import Mathri.Pow.F64.BigN

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow)

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-- What the core needs of the accurate path for no run with `y` in `PowNFy` to fail: it does not
fail on its domain there. -/
def PcAcNF (acF : BitVec 64 → Binary64 → Bool) : Prop :=
  ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y → PowNFy (val y) →
    953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 →
    ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086 →
    |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100 → acF ax y = false

set_option maxRecDepth 100000 in
/-- **The steps from `th`, `tl` on do not fail** where the accurate path does not: they reach it only
for `|X| ≤ 1100`. -/
theorem pcBody_nf {E : E64Words} {th tl : Binary64} {X : ℝ} {acF : Bool} (fth : Fin64 th)
    (hcr : |X - val th| ≤ 1 / 2 ^ 40 * |val th| + 1 / 2 ^ 90)
    (hAc : |X| ≤ 1100 → acF = false) : pcBodyFails nf E acF th tl = false := by
  obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, -, -⟩ := pcConst_spec
  unfold pcBodyFails
  by_cases c1 : val th < 1025
  · rw [ite_eq_left ((lt_dec fth fa).2 (by rw [va]; exact c1))]
    by_cases c2 : -1076 < val th
    · rw [ite_eq_left ((lt_dec fb fth).2 (by rw [vb]; exact c2))]
      have hF : acF = false := by
        refine hAc ?_
        have h3 : |val th| ≤ 1076 := abs_le.2 ⟨by linarith only [c2], by linarith only [c1]⟩
        obtain ⟨h4, h5⟩ := abs_le.1 hcr
        rw [abs_le]; constructor <;> linarith only [c1, c2, h3, h4, h5]
      simp only [hF, ite_self]
    · rw [ite_eq_right fun h => c2 (by have := (lt_dec fb fth).1 h; rwa [vb] at this)]
  · rw [ite_eq_right fun h => c1 (by have := (lt_dec fth fa).1 h; rwa [va] at this)]

set_option maxRecDepth 100000 in
/-- **The core does not fail** on `|y| < 2^64` where the accurate path does not. -/
private theorem pcCore_nf {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {acF : BitVec 64 → Binary64 → Bool} (hAc : PcAcNF acF) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hyN : PowNFy (val y))
    (hyw : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x43f0000000000000) :
    pcCoreFails nf L E acF ax y = false := by
  unfold pcCoreFails
  by_cases ht : pcTiny y = true
  · rw [ite_eq_left ht]
  rw [ite_eq_right ht]
  have hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 :=
    not_lt.1 fun h => ht ((pcTiny_iff y).2 h)
  have hbe2 := be_le_1086 hyw
  have hy : |val y| ≤ 2 ^ 64 := by
    have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hyw
    have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rw [h2] at h1; exact h1.le
  obtain ⟨fth, hcr⟩ := pd_crude hL hx hpos fy hy
  exact pcBody_nf fth (hcr.trans (by
    linarith only [abs_nonneg (val (pdTh nf L ax y))]))
    (hAc ax y hx hpos fy hyN hbe1 hbe2)

/-- **The whole core does not fail** on finite `x > 0` and finite `y` in `PowNFy`. -/
theorem pcMag_nf {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {acF : BitVec 64 → Binary64 → Bool} (hAc : PcAcNF acF) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hyN : PowNFy (val y)) :
    pcMagFails nf L E acF ax y = false := by
  unfold pcMagFails
  by_cases hs : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat
  · rw [ite_eq_left (decide_eq_true hs)]
    exact pcCore_nf hL E hAc hx hpos fy hyN (by rw [ax_toNatD] at hs; exact hs)
  · rw [ite_eq_right (by simp only [hs, decide_false, Bool.false_eq_true, not_false_eq_true])]

/-- A midpoint lies between `2^-1075` and `2^1024`. -/
private theorem mid_range {m : ℝ} (hm : IsMid64 m) :
    (2 : ℝ) ^ (-1075 : ℤ) ≤ m ∧ m ≤ (2 : ℝ) ^ (1024 : ℤ) := by
  obtain ⟨P, eb, hP, heb, -, rfl⟩ := hm
  constructor
  · calc (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ ((eb : ℤ) - 1075) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
      _ ≤ (2 * P + 1 : ℕ) * (2 : ℝ) ^ ((eb : ℤ) - 1075) :=
          le_mul_of_one_le_left (zpow_pos two_pos _).le (by exact_mod_cast (by omega : 1 ≤ 2 * P + 1))
  · calc (2 * P + 1 : ℕ) * (2 : ℝ) ^ ((eb : ℤ) - 1075) ≤ 2 ^ (54 : ℤ) * (2 : ℝ) ^ (970 : ℤ) :=
          mul_le_mul (by
            have : 2 * P + 1 ≤ 2 ^ 54 := by omega
            exact_mod_cast this) (zpow_le_zpow_right₀ one_le_two (by omega))
            (zpow_pos two_pos _).le (zpow_pos two_pos _).le
      _ = 2 ^ (1024 : ℤ) := (zpow_add₀ two_ne_zero 54 970).symm

/-- `1` is no midpoint. -/
private theorem one_not_mid : ¬ IsMid64 1 := by
  rintro ⟨P, eb, hP, -, hn, h⟩
  have hc : ∀ z : ℤ, (2 : ℝ) ^ (z - 1075) * 2 ^ (1075 - z) = 1 := fun z => by
    rw [← zpow_add₀ two_ne_zero]; simp
  rcases le_or_gt 1075 eb with he | he
  · have h1 : (1 : ℝ) ≤ 2 ^ ((eb : ℤ) - 1075) := one_le_zpow₀ one_le_two (by omega)
    have h2 : (2 : ℝ) ≤ (2 * P + 1 : ℕ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * P + 1)
    linarith only [mul_le_mul h2 h1 zero_le_one (by positivity), h]
  · have h1 : ((2 * P + 1 : ℕ) : ℝ) = (2 ^ (1075 - eb) : ℕ) := by
      have h2 := congrArg (· * (2 : ℝ) ^ (1075 - (eb : ℤ))) h
      simp only [one_mul, mul_assoc, hc, mul_one] at h2
      rw [← h2, show (1075 : ℤ) - eb = ((1075 - eb : ℕ) : ℤ) by omega, zpow_natCast]
      push_cast; rfl
    have h3 : 2 * P + 1 = 2 ^ (1075 - eb) := by exact_mod_cast h1
    have h4 : 2 ∣ 2 ^ (1075 - eb) := dvd_pow_self 2 (by omega)
    omega

/-- No midpoint lies within `2^-248` of `1`. -/
private theorem one_far_mid {m : ℝ} (hm : IsMid64 m) : ¬ |1 - m| < 1 / 2 ^ 248 := by
  intro h
  obtain ⟨P, eb, hP, he, hn', rfl⟩ := hm
  have hQ : |((2 * P + 1 : ℕ) : ℤ)| < 2 ^ 54 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (by omega : 2 * P + 1 < 2 ^ 54)
  have h2 := zpow_far54 (x := 1) ⟨1, 0, by norm_num, by norm_num, by norm_num⟩ one_pos (n := 1)
    (by norm_num) (by norm_num) hQ (f := (eb : ℤ) - 1075) (by rw [one_zpow, Int.cast_natCast]; exact h)
  rw [one_zpow, Int.cast_natCast] at h2
  exact one_not_mid ⟨P, eb, hP, he, hn', h2⟩

/-- **No midpoint lies within `2^-248·x^n` of `x^n`** for a 64-bit `n` with `|n| > 2^53`: by the axiom
`Mathri.TMD.pown_tmd` where `x ≠ 1` and `x^n` is in its range, which holds near a midpoint. -/
theorem pow_big_mid {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n : ℤ}
    (hn : 2 ^ 53 < |n|) (hn1 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63) {m : ℝ} (hm : IsMid64 m) :
    ¬ |val x ^ n - m| < val x ^ n / 2 ^ 248 := by
  intro h
  by_cases h1 : val x = 1
  · rw [h1, one_zpow] at h; exact one_far_mid hm h
  · obtain ⟨r1, r2⟩ := pow_near_range hpos (mid_range hm).1 (mid_range hm).2 h
    exact absurd h (not_lt.2 (Mathri.TMD.pown_tmd x hx hpos h1 _ hn hn1 hn2 r1 r2 m hm))

set_option maxRecDepth 100000 in
/-- A midpoint within `2^-248·x^y` of `x^y` is `x^y`, for `y` in `PowNFy`: by `zpow_far54` for
`-3 ≤ y ≤ 4`, by the axioms otherwise. -/
theorem pow_nf_mid {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {y : ℝ} (hy : OnGrid y)
    (hyN : PowNFy y)
    (hyL : |y * Real.logb 2 (val x)| ≤ 1100) {m : ℝ} (hm : IsMid64 m)
    (hnear : |val x ^ y - m| < val x ^ y / 2 ^ 248) : val x ^ y = m := by
  rcases hyN with ⟨n, rfl, h1, h2⟩ | hbig
  swap
  · obtain ⟨n, rfl⟩ := big_int hy hbig
    rw [Real.rpow_intCast] at hnear ⊢
    by_cases h1 : val x = 1
    · rw [h1, one_zpow] at hnear
      exact absurd hnear (one_far_mid hm)
    · have hb := big_lt (onGrid_val hx) hpos h1 hyL
      rw [← Int.cast_abs] at hb hbig
      have hb' : |n| < 2 ^ 63 := by exact_mod_cast hb
      obtain ⟨b1, b2⟩ := abs_lt.1 hb'
      exact absurd hnear (pow_big_mid hx hpos (by exact_mod_cast hbig) b1.le b2 hm)
  rw [Real.rpow_intCast] at hnear ⊢
  by_cases hs : -3 ≤ n ∧ n ≤ 4
  · obtain ⟨P, eb, hP, -, -, rfl⟩ := hm
    have hQ : |((2 * P + 1 : ℕ) : ℤ)| < 2 ^ 54 := by
      rw [abs_of_nonneg (by positivity)]
      have : 2 * P + 1 < 2 ^ 54 := by omega
      exact_mod_cast this
    have e : (((2 * P + 1 : ℕ) : ℤ) : ℝ) = ((2 * P + 1 : ℕ) : ℝ) := by push_cast; rfl
    have h := zpow_far54 (onGrid_val hx) hpos hs.1 hs.2 hQ (f := (eb : ℤ) - 1075)
      (by rw [e]; exact hnear)
    rw [h, e]
  · exact Mathri.TMD.pow_tmd x hx hpos n (by omega) hyL m hm hnear

/-- **The accurate path does not fail** on its domain for `y` in `PowNFy`, for an exact path that
takes every midpoint. -/
theorem pcAc_nf (pool : ℕ → Binary32) {W : Mathri.Log2.L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : Mathri.Log2.L64AccData}
    (hDL : Mathri.Log2.L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ex : Mathri.IR.Exp [.f64, .u64] .u64}
    (hEx : ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y → val y ≠ 0 →
      IsMid64 (val (ofW64 ax) ^ val y) → pcExFails pool ex ax y = false) :
    PcAcNF (pcAcFails pool (paAccIR D [.u64, .u64, .u64]) ex) := by
  intro ax y hx hpos fy hyN hbe1 hbe2 hyL
  have hA := pcAccF_eq pool hI hDL hD hRn hLin hx hpos fy hbe1 hbe2 hyL
  unfold pcAcFails pcAccFails
  rw [hA]
  by_cases hu : paAcc D (Mathri.Log2.l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y) = paUnd
  · have e : ow (paAcc D (Mathri.Log2.l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y)) = wUnd := by
      rw [hu]; rfl
    rw [ite_eq_left (decide_eq_true e)]
    obtain ⟨m, hm, hnear⟩ := paAcc_und hI hDL hD hRn hx hpos fy hbe1 hbe2 hyL hu
    have heq := pow_nf_mid hx hpos (onGrid_val fy) hyN hyL hm hnear
    have hy0 : val y ≠ 0 := fun h => by
      have := word_zero fy h
      have := toNatBits_lt64 y
      omega
    exact hEx ax y hx hpos fy hy0 (heq ▸ hm)
  · have hlt := (paAcc_spec hI hDL hD hRn hx hpos fy hbe1 hbe2 hyL hu).1
    have e : ¬ decide (ow (paAcc D (Mathri.Log2.l64AccW (ofW64 ax))
        (ExecFloat.Binary.toNatBits y)) = wUnd) = true :=
      fun h => hu ((ow_und hlt).1 (of_decide_eq_true h))
    rw [ite_eq_right e]

/-- `pcAc_nf` for any accurate path of `PaRef`. -/
theorem pcAc_nf_ref (pool : ℕ → Binary32) {W : Mathri.Log2.L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : Mathri.Log2.L64AccData}
    (hDL : Mathri.Log2.L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ex : Mathri.IR.Exp [.f64, .u64] .u64}
    (hEx : ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y → val y ≠ 0 →
      IsMid64 (val (ofW64 ax) ^ val y) → pcExFails pool ex ax y = false)
    {acc : Mathri.IR.Exp [.u64, .u64, .u64] .u64} (href : PaRef pool D acc) :
    PcAcNF (pcAcFails pool acc ex) := by
  intro ax y hx hpos fy hyN hbe1 hbe2 hyL
  rcases href ax y hx hpos fy with h | ⟨hne, -⟩
  · have e : pcAcFails pool acc ex ax y =
        pcAcFails pool (paAccIR D [.u64, .u64, .u64]) ex ax y := by
      unfold pcAcFails pcAccFails; rw [h]
    rw [e]
    exact pcAc_nf pool hI hDL hD hRn hLin hEx ax y hx hpos fy hyN hbe1 hbe2 hyL
  · unfold pcAcFails pcAccFails
    rw [ite_eq_right (by simpa using hne)]

/-- **The exact path takes every midpoint**, as the program runs it. -/
theorem pxIR_nf (pool : ℕ → Binary32) (ax : BitVec 64) (y : Binary64) (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy0 : val y ≠ 0)
    (hm : IsMid64 (val (ofW64 ax) ^ val y)) : pcExFails pool pxIR ax y = false := by
  unfold pcExFails
  rw [pxIR_fails, px_mid hx hpos fy hy0 hm]; rfl

set_option maxRecDepth 100000 in
/-- **The shell does not fail** where the core does not on finite `x > 0` and finite `y`. -/
theorem powGF_nf {magF : BitVec 64 → Binary64 → Bool} {x y : Binary64}
    (h : Fin64 y → ∀ ax, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → magF ax y = false) :
    powGF magF x y = false := by
  have key : ¬ ExecFloat.Binary.toNatBits y % 9223372036854775808 < 1 →
      ¬ 9218868437227405312 < ExecFloat.Binary.toNatBits x % 9223372036854775808 →
      ¬ ExecFloat.Binary.toNatBits x % 9223372036854775808 < 1 →
      ¬ word64 x &&& 9223372036854775807#64 = 9218868437227405312#64 →
      ExecFloat.Binary.toNatBits y % 9223372036854775808 < 9218868437227405312 →
      magF (word64 x &&& 0x7fffffffffffffff#64) y = false := by
    intro h1 h3 h5 h6 h7
    have hax : (word64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      ax_toNatD x
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
      have : ¬ (word64 x &&& 0x7fffffffffffffff#64).toNat = 0x7ff0000000000000 :=
        fun e => h6 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega
    have hw : ExecFloat.Binary.toNatBits (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [toNatBits_ofW64, hax]
    have hfx : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) :=
      fin_of_magword (by rw [hw, Nat.mod_mod]; exact hlt)
    obtain ⟨hs1, -, hs3, -⟩ := val_word_sign _ hfx
    refine h (fin_of_magword h7) _ hfx (lt_of_le_of_ne (hs1 (by rw [hw]; omega)) (Ne.symm (hs3 ?_)))
    rw [hw]; omega
  unfold powGF
  simp only [ax_toNatD, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  split_ifs <;> try rfl
  all_goals
    simp only [decide_eq_true_eq] at *
    exact key ‹_› ‹_› ‹_› ‹_› ‹_›

/-- **No run of the program with `y` in `PowNFy` fails**, by the axioms `Mathri.TMD.pow_tmd` and
`Mathri.TMD.pown_tmd`:
`pow`'s shell around the core's call with an accurate path `acc` of `PaRef` and the exact path
`pxIR`. -/
theorem powCR_noFail {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {DL : Mathri.Log2.L64AccData} (hDL : Mathri.Log2.L64AccOK L DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (name : String)
    {acc : Mathri.IR.Exp [.u64, .u64, .u64] .u64}
    (href : PaRef (fun w => ExecFloat.Binary.ofNatBits w) D acc)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (x y : Binary64) (hyN : PowNFy (val y)) :
    (powIR (fun ax y => pcCallIR nf name acc pxIR L E ax y)).failsP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = false := by
  rw [powIR_fails (pcCallIR_fok name hacc _ L E)]
  exact powGF_nf fun fy ax hx hpos => pcMag_nf hI E
    (pcAc_nf_ref _ hI hDL hD hRn hLin
      (fun ax y hx hpos fy hy0 hm => pxIR_nf _ ax y hx hpos fy hy0 hm)
      href)
    hx hpos fy hyN

end Mathri.Pow
