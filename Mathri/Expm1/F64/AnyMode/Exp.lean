/-
The exp path of `b^x - 1` in any rounding mode `m`, for any kernel of `b^x = 2^ie·(th + fl)`
(`expm1`, `exp2m1` and `exp10m1`). With `mm = 2^-ie`,

    s + l ≈ th - mm + fl = (b^x - 1)·2^-ie
    s = a + b;  e = b - (s - a);  l = e + fl      (a, b) = (th, -mm) for x > 0, (-mm, th) for x < 0
    w = fma(th, 1.125·2^-61, aa·2^-100)           aa = max(th, mm)

`s + l` is within `31·th/2^66 + aa/2^101` of the value and `w` covers that and the roundings of the
test (`expArm_spec`), so that both endings of `Mathri.Expm1.F64.AnyMode.Ends` apply.
-/
module

public import Mathri.Expm1.F64.AnyMode.Ends
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR

set_option exponentiation.threshold 2000

/-- `1.125·2^-61`: the width of the test, relative to `th`. -/
def wWid : Nat := 0x3c22000000000000
/-- `2^-100`: its floor, relative to `max(th, 2^-ie)`. -/
def wFlr : Nat := 0x39b0000000000000
/-- The words of the negative numbers lie above it. -/
def wSignM : BitVec 64 := 0x7fffffffffffffff#64

/-- `K = ie·2^52` from the word of the shift. -/
def armK (sb : BitVec 64) : BitVec 64 := (sb >>> 12) <<< 52

/-- The arguments of the two-sum, `a` the larger in magnitude, and `aa = |a|`. -/
def armA (x th : Binary64) (mm : Binary64) : Binary64 :=
  if wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat then -mm else th
def armB (x th : Binary64) (mm : Binary64) : Binary64 :=
  if wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat then th else -mm
def armAA (x th : Binary64) (mm : Binary64) : Binary64 :=
  if wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat then mm else th

/-- The exp path from the kernel's `(th, fl, sb)`: `(s, l, w, 2^ie)`. -/
noncomputable def expArm (m : Mode) (x th fl : Binary64) (sb : BitVec 64) :
    Binary64 × Binary64 × Binary64 × Binary64 :=
  let mm := powW (-(armK sb))
  let a := armA x th mm
  let b := armB x th mm
  let s := ExecFloat.Binary.add a b m
  let e := ExecFloat.Binary.sub b (ExecFloat.Binary.sub s a m) m
  let l := ExecFloat.Binary.add e fl m
  let w := ExecFloat.Binary.fma th (d64 wWid)
    (ExecFloat.Binary.mul (armAA x th mm) (d64 wFlr) m) m
  (s, l, w, powW (armK sb))

/-- What the endings need of the arm's `(s, l, w, two)` for the value `v`. -/
structure ArmOK (p : Binary64 × Binary64 × Binary64 × Binary64) (V δ : ℝ) (ie : ℤ) : Prop where
  fs : Fin64 p.1
  fl : Fin64 p.2.1
  fw : Fin64 p.2.2.1
  ft : Fin64 p.2.2.2
  vt : val p.2.2.2 = 2 ^ ie
  ie_ge : -100 ≤ ie
  ie_le : ie ≤ 1021
  s_ge : 1 / 2 ^ 20 ≤ |val p.1|
  s_le : |val p.1| ≤ 2 ^ 80
  l_le : |val p.2.1| ≤ |val p.1| / 4
  w_le : |val p.2.2.1| ≤ 2 ^ 80
  V_ge : 1 / 2 ^ 12 ≤ |V|
  V_le : |V| ≤ 3 ∨ (ie ≤ 0 ∧ |V| ≤ 2 ^ 80)
  err : |val p.1 + val p.2.1 - V| ≤ δ
  fix_err : δ ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |V|
  zw_err : δ + (|val p.2.1| + val p.2.2.1) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val p.2.2.1

private theorem arm_real {th mm aa T2 V : ℝ} {P : Prop} [Decidable P] {fl : ℝ}
    (h1 : 1 ≤ th) (h2 : th ≤ 2) (hfl : |fl| ≤ th / 2 ^ 12)
    (hT : |th + fl - T2| ≤ 27 * th / 2 ^ 66) (hV : V = T2 - mm) (hmm : 0 < mm)
    (haa : aa = if P then mm else th)
    (hn : P → 2 ≤ mm ∧ T2 ≤ 63 / 64 * mm) (hp : ¬ P → mm ≤ 1 ∧ 65 / 64 * mm ≤ T2) :
    1 ≤ aa ∧ th ≤ aa ∧ mm ≤ aa ∧ |th - mm| ≤ aa ∧ aa / 70 ≤ |th - mm| ∧ aa / 70 ≤ |V| ∧
      |V| ≤ 2 * aa ∧ (¬ P → |V| ≤ 3) := by
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  obtain ⟨f1, f2⟩ := abs_le.1 hfl
  by_cases hP : P
  · rw [ite_eq_left hP] at haa
    obtain ⟨m2, mT⟩ := hn hP
    have e : |th - mm| = mm - th := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith only [h2, m2])
    have hTl : th + fl - 27 * th / 2 ^ 66 ≤ T2 := by linarith only [t2]
    have hV0 : V ≤ 0 := by linarith only [hV, mT, hmm]
    rw [haa, abs_of_nonpos hV0, e]
    have q : th ≤ 65 / 66 * mm := by linarith only [hTl, mT, f1, h1, h2]
    refine ⟨by linarith only [m2], by linarith only [h2, m2], le_rfl, by linarith only [h1],
      by linarith only [q, hmm], ?_, ?_, fun h => absurd hP h⟩
    · linarith only [hV, mT, hmm]
    · have : 0 ≤ T2 := by linarith only [hTl, h1, f1, h2]
      linarith only [hV, this, hmm]
  · rw [ite_eq_right hP] at haa
    obtain ⟨m1, mT⟩ := hp hP
    have hTu : T2 ≤ th + fl + 27 * th / 2 ^ 66 := by linarith only [t1]
    have hTth : T2 ≤ th * (1 + 1 / 2 ^ 11) := by linarith only [hTu, f2, h1]
    have hV0 : 0 ≤ V := by linarith only [hV, mT, hmm]
    have hVT : T2 / 66 ≤ V := by linarith only [hV, mT, hmm]
    have hTl : th * (1 - 1 / 2 ^ 11) ≤ T2 := by linarith only [t2, f1, h1]
    have hmth : mm ≤ th := by linarith only [m1, h1]
    have e : |th - mm| = th - mm := abs_of_nonneg (by linarith only [hmth])
    rw [haa, abs_of_nonneg hV0, e]
    have q : mm ≤ 67 / 68 * th := by linarith only [mT, hTth, h1]
    refine ⟨h1, le_rfl, hmth, by linarith only [hmm], by linarith only [q, h1], ?_, ?_, fun _ => ?_⟩
    · linarith only [hVT, hTl, h1]
    · linarith only [hV, hTth, hmm, h1]
    · linarith only [hV, hTth, h2, hmm]

set_option maxHeartbeats 1000000 in
/-- **The exp path** for a value `T = b^x` with `2^-60 ≤ T`, away from `1` on the side of `x`'s
sign, of which the kernel gives `th + fl ≈ T·2^-ie`. -/
theorem expArm_spec (m : Mode) {x th fl : Binary64} {sb : BitVec 64} {ie : ℤ} {T : ℝ}
    (hie1 : -1022 ≤ ie) (hie2 : ie ≤ 1021) (hsc : armK sb = BitVec.ofInt 64 (ie * 2 ^ 52))
    (fth : Fin64 th) (ffl : Fin64 fl) (h1 : 1 ≤ val th) (h2 : val th ≤ 2)
    (hfl : |val fl| ≤ val th / 2 ^ 12)
    (hT : |val th + val fl - T * 2 ^ (-ie)| ≤ 27 * val th / 2 ^ 66) (hT0 : 1 / 2 ^ 60 ≤ T)
    (hn : wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat → T ≤ 63 / 64)
    (hp : ¬ wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat → 65 / 64 ≤ T) :
    ∃ δ, ArmOK (expArm m x th fl sb) ((T - 1) * 2 ^ (-ie)) δ ie := by
  set P := wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat with hP
  have eA : ∀ y : Binary64, armA x th y = if P then -y else th := fun _ => rfl
  have eB : ∀ y : Binary64, armB x th y = if P then th else -y := fun _ => rfl
  have eAA : ∀ y : Binary64, armAA x th y = if P then y else th := fun _ => rfl
  have hz := two_zpow_pos (-ie)
  set T2 := T * 2 ^ (-ie) with hT2
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  obtain ⟨f1, f2⟩ := abs_le.1 hfl
  have hT2u : T2 ≤ 201 / 100 := by linarith only [t1, f2, h2, h1]
  have hT2l : 99 / 100 ≤ T2 := by linarith only [t2, f1, h1, h2]
  -- the exponent
  have hie3 : -61 ≤ ie := by
    have h : (2 : ℝ) ^ (-ie) < 2 ^ (62 : ℤ) := by
      have := mul_le_mul_of_nonneg_right hT0 hz.le
      rw [← hT2] at this
      norm_num at this ⊢; linarith only [this, hT2u]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
    omega
  have hneg : P → ie ≤ -1 := fun hx => by
    by_contra h
    have hm1 : (2 : ℝ) ^ (-ie) ≤ 1 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -ie ≤ 0 by omega)
      simpa using this
    have := mul_le_mul (hn hx) hm1 hz.le (by norm_num)
    rw [← hT2] at this
    linarith only [this, hT2l]
  have hpos : ¬ P → 0 ≤ ie := fun hx => by
    by_contra h
    have hm2 : (2 : ℝ) ≤ 2 ^ (-ie) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ -ie by omega)
      simpa using this
    have := mul_le_mul (hp hx) hm2 (by norm_num) (le_trans (by norm_num) hT0)
    rw [← hT2] at this
    linarith only [this, hT2u]
  -- `2^-ie` and `2^ie`
  have hsc' : -(armK sb) = BitVec.ofInt 64 (-ie * 2 ^ 52) := by
    rw [hsc, neg_mul, BitVec.ofInt_neg]
  obtain ⟨fm, vm⟩ := powW_spec hsc' (by omega) (by omega)
  obtain ⟨ft, vt⟩ := powW_spec hsc (by omega) (by omega)
  set mm := powW (-(armK sb)) with hmmd
  have hmm : 0 < val mm := by rw [vm]; exact hz
  have faa : Fin64 (armAA x th mm) := by rw [eAA]; split_ifs; exacts [fm, fth]
  have vaa : val (armAA x th mm) = if P then val mm else val th := by
    rw [eAA]; split_ifs <;> rfl
  have hV : (T - 1) * 2 ^ (-ie) = T2 - val mm := by rw [hT2, vm]; ring
  obtain ⟨aa1, thaa, mmaa, dle, dge, vge, vle, v3⟩ := arm_real (P := P) (aa := val (armAA x th mm))
    h1 h2 hfl hT hV hmm vaa
    (fun hx => by
      have hm2 : (2 : ℝ) ≤ val mm := by
        rw [vm]
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show (1 : ℤ) ≤ -ie by have := hneg hx; omega)
        simpa using this
      refine ⟨hm2, ?_⟩
      rw [hT2, vm]
      exact mul_le_mul_of_nonneg_right (hn hx) hz.le)
    (fun hx => by
      refine ⟨?_, ?_⟩
      · rw [vm]
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show -ie ≤ 0 by have := hpos hx; omega)
        simpa using this
      · rw [hT2, vm]
        exact mul_le_mul_of_nonneg_right (hp hx) hz.le)
  set aa := val (armAA x th mm) with haad
  have haa2 : aa ≤ 2 ^ 62 := by
    rw [vaa]; split_ifs
    · rw [vm, show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · exact h2.trans (by norm_num)
  set V := (T - 1) * 2 ^ (-ie) with hVd
  -- the two-sum
  have fnm : Fin64 (-mm) := neg_fin fm
  have vnm : val (-mm) = -val mm := val_neg fm
  have fa : Fin64 (armA x th mm) := by rw [eA]; split_ifs; exacts [fnm, fth]
  have fb : Fin64 (armB x th mm) := by rw [eB]; split_ifs; exacts [fth, fnm]
  have hab : val (armA x th mm) + val (armB x th mm) = val th - val mm := by
    rw [eA, eB]; split_ifs <;> rw [vnm] <;> ring
  have ha : |val (armA x th mm)| = aa := by
    rw [vaa, eA]; split_ifs
    · rw [vnm, abs_neg, abs_of_pos hmm]
    · exact abs_of_pos (by linarith only [h1])
  have hba : |val (armB x th mm)| ≤ aa := by
    rw [eB]; split_ifs
    · rw [abs_of_pos (by linarith only [h1])]; exact thaa
    · rw [vnm, abs_neg, abs_of_pos hmm]; exact mmaa
  set a := armA x th mm with had
  set b := armB x th mm with hbd
  have big : (2 : ℝ) ^ 70 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h62 : (2 : ℝ) ^ 62 * 16 ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) big
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    have : η ≤ 1 / 2 ^ 1001 := by
      unfold η
      rw [show (1 : ℝ) / 2 ^ 1001 = 2 ^ (-1001 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 * (1 / 2 ^ 1001) by ring]
    linarith only [this]
  have hη' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by
    refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have rnd : ∀ {d z : ℝ}, |d - z| ≤ 2 * u * |z| + 2 * η → |d - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 200 := by
    intro d z h
    rw [h2u, show (1 : ℝ) / 2 ^ 52 * |z| = |z| / 2 ^ 52 by ring] at h
    exact h.trans (add_le_add le_rfl (hη.trans hη'))
  have hz' : |val a + val b| ≤ aa := by rw [hab]; exact dle
  obtain ⟨fs, es0⟩ := addM_err m fa fb (hz'.trans (by linarith only [haa2, h62, aa1]))
  have es := rnd es0
  have vs := (addM_spec m fa fb (hz'.trans (by linarith only [haa2, h62, aa1]))).2
  set s := ExecFloat.Binary.add a b m with hsd
  have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1000 : ℤ) ≤ 0 by norm_num)
    simpa using this
  have gsa : OnGrid (val s - val a) := by
    have := onGrid_neg (f2s_first_onGrid m (onGrid_val fa) (onGrid_val fb) (ha ▸ hba)
      (ha ▸ h1000.trans aa1))
    rw [neg_sub] at this; rwa [vs]
  have hsz : |val s - (val a + val b)| ≤ aa / 2 ^ 52 + 1 / 2 ^ 200 :=
    es.trans (add_le_add (div_le_div_of_nonneg_right hz' (by positivity)) le_rfl)
  have h200 : (1 : ℝ) / 2 ^ 200 ≤ aa / 2 ^ 200 := div_le_div_of_nonneg_right aa1 (by positivity)
  have hsa : |val s - val a| ≤ 3 * aa := by
    have e : val s - val a = (val s - (val a + val b)) + val b := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [hsz, hba, h200, aa1]
  obtain ⟨fd, vd⟩ := subM_exact m fs fa (hsa.trans (by linarith only [haa2, h62, aa1])) gsa
  set d := ExecFloat.Binary.sub s a m with hdd
  have hbd' : val b - val d = val a + val b - val s := by rw [vd]; ring
  have hbda : |val b - val d| ≤ aa / 2 ^ 52 + 1 / 2 ^ 200 := by
    rw [hbd', abs_sub_comm]; exact hsz
  have hbdb : |val b - val d| ≤ aa := by linarith only [hbda, h200, aa1]
  obtain ⟨fe, ee0⟩ := subM_err m fb fd (hbdb.trans (by linarith only [haa2, h62, aa1]))
  have ee := rnd ee0
  set e := ExecFloat.Binary.sub b d m with hed
  have hee : |val e - (val a + val b - val s)| ≤ aa / 2 ^ 102 := by
    rw [← hbd']
    refine ee.trans ?_
    linarith only [div_le_div_of_nonneg_right hbda (by positivity : (0 : ℝ) ≤ 2 ^ 52), h200, aa1]
  have hea : |val e| ≤ aa / 2 ^ 51 := by
    have := abs_le_of_sub hee
    rw [← hbd'] at this
    linarith only [this, hbda, h200, aa1]
  have hefl : |val e + val fl| ≤ aa / 2 ^ 51 + val th / 2 ^ 12 :=
    (abs_add_le _ _).trans (add_le_add hea hfl)
  have hefl' : |val e + val fl| ≤ aa / 2 ^ 11 := by
    linarith only [hefl, div_le_div_of_nonneg_right thaa (by positivity : (0 : ℝ) ≤ 2 ^ 12), aa1]
  obtain ⟨fl', el0⟩ := addM_err m fe ffl (hefl'.trans (by linarith only [haa2, h62, aa1]))
  have el := rnd el0
  set l := ExecFloat.Binary.add e fl m with hld
  have hel : |val l - (val e + val fl)| ≤ val th / 2 ^ 64 + aa / 2 ^ 102 := by
    refine el.trans ?_
    linarith only [div_le_div_of_nonneg_right hefl (by positivity : (0 : ℝ) ≤ 2 ^ 52), h200, aa1]
  have hla : |val l| ≤ val th / 2 ^ 12 + val th / 2 ^ 64 + aa / 2 ^ 50 := by
    have := abs_le_of_sub hel
    linarith only [this, hefl, aa1]
  have hlaa : |val l| ≤ aa / 2 ^ 10 := by
    linarith only [hla, div_le_div_of_nonneg_right thaa (by positivity : (0 : ℝ) ≤ 2 ^ 12),
      div_le_div_of_nonneg_right thaa (by positivity : (0 : ℝ) ≤ 2 ^ 64), aa1]
  -- the width
  obtain ⟨fF, vF⟩ : Fin64 (d64 wFlr) ∧ val (d64 wFlr) = 1 / 2 ^ 100 := by
    obtain ⟨f, v⟩ := of_decodes (w := wFlr) (q := 1 / 2 ^ 100) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fW, vW⟩ : Fin64 (d64 wWid) ∧ val (d64 wWid) = 9 / 2 ^ 64 := by
    obtain ⟨f, v⟩ := of_decodes (w := wWid) (q := 9 / 2 ^ 64) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have gc : OnGrid (val (armAA x th mm) * val (d64 wFlr)) := by
    rw [vF, ← haad, vaa]
    split_ifs
    · rw [vm, show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      have := onGrid_of_int 1 (-ie + -100) (by norm_num) (by omega)
      simpa using this
    · obtain ⟨M, E, hME, hM, hE⟩ := onGrid_val fth
      have hE' : -974 ≤ E := by
        by_contra h
        have : val th ≤ 2 ^ 53 * 2 ^ (-975 : ℤ) := by
          rw [hME]
          have hMr : (M : ℝ) ≤ 2 ^ 53 := by
            have := (abs_lt.1 hM).2.le
            exact_mod_cast this
          exact mul_le_mul hMr (zpow_le_zpow_right₀ (by norm_num) (by omega))
            (two_zpow_pos E).le (by positivity)
        have e2 : (2 : ℝ) ^ 53 * 2 ^ (-975 : ℤ) < 1 := by
          rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
          exact zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
        linarith only [this, e2, h1]
      refine ⟨M, E - 100, ?_, hM, by omega⟩
      rw [hME, zpow_sub₀ (by norm_num)]; norm_num; ring
  have hc : |val (armAA x th mm) * val (d64 wFlr)| = aa / 2 ^ 100 := by
    rw [vF, ← haad, abs_of_nonneg (mul_nonneg (by linarith only [aa1]) (by positivity))]; ring
  obtain ⟨fc, vc⟩ := mulM_exact m faa fF
    (by rw [hc]; linarith only [haa2, h62, aa1]) gc
  set c := ExecFloat.Binary.mul (armAA x th mm) (d64 wFlr) m with hcd
  have vc' : val c = aa / 2 ^ 100 := by rw [vc, vF, ← haad]; ring
  have hwz : |val th * val (d64 wWid) + val c| = val th * (9 / 2 ^ 64) + aa / 2 ^ 100 := by
    rw [vW, vc', abs_of_nonneg]
    exact add_nonneg (mul_nonneg (by linarith only [h1]) (by positivity))
      (div_nonneg (by linarith only [aa1]) (by positivity))
  obtain ⟨fw, vw⟩ := fmaM_val m fth fW fc
    (by rw [hwz]; linarith only [haa2, h62, aa1, h2])
  have ew := rnd (by
    have := roundAtM_err m (val th * val (d64 wWid) + val c)
    rwa [← vw] at this)
  rw [hwz] at ew
  set w := ExecFloat.Binary.fma th (d64 wWid) c m with hwd
  rw [vW, vc'] at ew
  have hw1 : val th * (9 / 2 ^ 64) * (1 - 1 / 2 ^ 51) + aa / 2 ^ 100 * (1 - 1 / 2 ^ 51) -
      1 / 2 ^ 200 ≤ val w := by
    have := (abs_le.1 ew).1
    linarith only [this, h1, aa1]
  have hw2 : val w ≤ val th / 2 ^ 59 + aa / 2 ^ 99 := by
    have := (abs_le.1 ew).2
    linarith only [this, h1, aa1]
  have hw0 : 0 ≤ val w := by linarith only [hw1, h1, aa1, h200]
  have hsabs : aa / 140 ≤ |val s| := by
    have h3 := abs_sub_abs_le_abs_sub (val a + val b) (val s)
    rw [abs_sub_comm (val a + val b)] at h3
    have h4 : aa / 70 ≤ |val a + val b| := by rw [hab]; exact dge
    linarith only [h3, h4, hsz, h200, aa1]
  have hsle : |val s| ≤ 2 * aa := by
    have := abs_le_of_sub hsz
    linarith only [this, hz', h200, aa1]
  refine ⟨31 * val th / 2 ^ 66 + aa / 2 ^ 101, ?_⟩
  have herr : |val s + val l - V| ≤ 31 * val th / 2 ^ 66 + aa / 2 ^ 101 := by
    have e' : val s + val l - V = (val l - (val e + val fl)) +
        (val e - (val a + val b - val s)) + (val th + val fl - T2) := by
      rw [hab, hV]; ring
    rw [e']
    refine (abs_add_le _ _).trans ?_
    have h3 := abs_add_le (val l - (val e + val fl)) (val e - (val a + val b - val s))
    linarith only [h3, hel, hee, hT, h1, aa1]
  have key : expArm m x th fl sb = (s, l, w, powW (armK sb)) := rfl
  rw [key]
  refine ⟨fs, fl', fw, ft, vt, by omega, hie2, ?_, ?_, ?_, ?_, ?_, ?_, herr, ?_, ?_⟩
  · dsimp only; linarith only [hsabs, aa1]
  · dsimp only; linarith only [hsle, haa2]
  · dsimp only; linarith only [hlaa, hsabs, aa1]
  · dsimp only
    rw [abs_of_nonneg hw0]
    linarith only [hw2, haa2, h2]
  · linarith only [vge, aa1]
  · by_cases hx : P
    · exact Or.inr ⟨by have := hneg hx; omega, by linarith only [vle, haa2]⟩
    · exact Or.inl (v3 hx)
  · have : val th ≤ aa := thaa
    linarith only [this, vge, aa1, h1]
  · dsimp only
    have h3 := div_le_div_of_nonneg_right hla (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have h4 := div_le_div_of_nonneg_right hw2 (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    rw [add_div]
    linarith only [h3, h4, hw1, h1, aa1, hη', h200]

/-! ## The endings -/

theorem armFix_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {p : Binary64 × Binary64 × Binary64 × Binary64} {V δ v : ℝ} {ie : ℤ} (H : ArmOK p V δ ie)
    (hv : v = V * 2 ^ ie) :
    Fin64 (ExecFloat.Binary.mul (fixDD m p.1 p.2.1) p.2.2.2 m) ∧
      |val (ExecFloat.Binary.mul (fixDD m p.1 p.2.1) p.2.2.2 m) - v| ≤ ulp v :=
  fix_scaled hm H.fs H.fl H.ft H.vt H.ie_ge H.ie_le H.s_ge H.s_le H.l_le H.V_ge H.V_le
    (H.err.trans H.fix_err) hv

theorem armZw_spec (m : Mode) {p : Binary64 × Binary64 × Binary64 × Binary64} {V δ v : ℝ}
    {ie : ℤ} (H : ArmOK p V δ ie) (hv : v = V * 2 ^ ie) :
    zwF m p.1 p.2.1 p.2.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m) = altNaN64 ∨
      IsRound m v (zwF m p.1 p.2.1 p.2.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)) := by
  have h4 : |val p.2.1| ≤ 2 ^ 80 := by
    have h1 := H.l_le.trans (div_le_div_of_nonneg_right H.s_le (by norm_num : (0 : ℝ) ≤ 4))
    have h2 : (2 : ℝ) ^ 80 / 4 ≤ 2 ^ 80 := by norm_num
    exact h1.trans h2
  exact zw_scaled m H.fs H.fl H.fw H.ft H.vt H.ie_ge H.ie_le H.s_le h4 H.w_le H.err H.zw_err
    H.V_ge H.V_le hv

/-! ## The program -/

/-- The variables of the arm, above `[sb, fl, th, x]` and `Γ`: `[w, l, e, s, aa, b, a, neg, nm,
mm, two, K, …]`. -/
abbrev ArmCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .bool :: .f64 :: .f64 :: .f64 :: .u64 ::
    .u64 :: .f64 :: .f64 :: .f64 :: Γ

/-- The values of `ArmCtx`. -/
noncomputable def armEnv (m : Mode) (x th fl : Binary64) (sb : BitVec 64) {Γ : List Ty}
    (ρ : Env Γ) : Env (ArmCtx Γ) :=
  let mm := powW (-(armK sb))
  let a := armA x th mm
  let b := armB x th mm
  let s := ExecFloat.Binary.add a b m
  let e := ExecFloat.Binary.sub b (ExecFloat.Binary.sub s a m) m
  .cons (expArm m x th fl sb).2.2.1 (.cons (expArm m x th fl sb).2.1 (.cons e (.cons s
    (.cons (armAA x th mm) (.cons b (.cons a
    (.cons (decide (wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat))
    (.cons (-mm) (.cons mm (.cons (powW (armK sb)) (.cons (armK sb)
    (.cons sb (.cons fl (.cons th (.cons x ρ)))))))))))))))

/-- The arm on `[sb, fl, th, x]`, then `k`. -/
def armIR {Γ : List Ty} (k : Exp (ArmCtx Γ) .f64) :
    Exp (.u64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "two = 2^ie and mm = 2^-ie from the bits of the shift; th + fl - mm is the result \
      divided by two.") <|
    .let_ "K" (.shl (.shr (v# 0) 12) 52)
  (.let_ "two" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (v# 0)))
  (.let_ "mm" (.ofBits64 (.isub (.word 0x3ff0000000000000#64) (v# 1)))
  (.let_ "nm" (.neg64 (v# 0))
  (.note (.rem "s + e = th - mm exactly but for the rounding of e, the larger magnitude first.") <|
    .let_ "neg" (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 7)))
  (.let_ "a" (.ite (v# 0) (v# 1) (v# 7))
  (.let_ "b" (.ite (v# 1) (v# 8) (v# 2))
  (.let_ "aa" (.ite (v# 2) (v# 4) (v# 9))
  (.let_ "s" (.add64 (v# 2) (v# 1))
  (.let_ "e" (.sub64 (v# 2) (.sub64 (v# 0) (v# 3)))
  (.let_ "l" (.add64 (v# 0) (v# 11))
  (.note (.rem "w is above the error of s + l.") <|
    .let_ "w" (.fma64 (v# 13) (.f64 wWid) (.mul64 (v# 3) (.f64 wFlr))) k)))))))))))

theorem armIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x th fl : Binary64)
    (sb : BitVec 64) (ρ : Env Γ) (k : Exp (ArmCtx Γ) .f64) :
    (armIR k).evalM m pool (.cons sb (.cons fl (.cons th (.cons x ρ)))) =
      k.evalM m pool (armEnv m x th fl sb ρ) := by
  have e : powW (-(armK sb)) =
      ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 - armK sb).toNat := by
    rw [powW, wOneM, ← sub_eq_add_neg]
  unfold armEnv expArm
  rw [e]
  simp only [armIR, Exp.evalM, Env.get, armA, armB, armAA, armK, powW, wOneM, wSignM,
    decide_eq_true_eq]
  rfl

/-- The faithful ending of the arm: `fixDD(s, l)·two`. -/
def armFixIR {Γ : List Ty} : Exp (ArmCtx Γ) .f64 :=
  .let_ "sh" (v# 3) (.let_ "tl" (v# 2) (.mul64 fixDDIR (v# 12)))

/-- The correctly rounding ending of the arm: the test, then `lb·two`. -/
def armZwIR {Γ : List Ty} : Exp (ArmCtx Γ) .f64 :=
  .let_ "sh" (v# 3) (.let_ "tl" (v# 2) (.let_ "wd" (v# 2) (zwIR (.mul64 (v# 1) (v# 15)))))

theorem armFixIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x th fl : Binary64)
    (sb : BitVec 64) (ρ : Env Γ) :
    armFixIR.evalM m pool (armEnv m x th fl sb ρ) =
      ExecFloat.Binary.mul (fixDD m (expArm m x th fl sb).1 (expArm m x th fl sb).2.1)
        (expArm m x th fl sb).2.2.2 m := rfl

theorem armZwIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x th fl : Binary64)
    (sb : BitVec 64) (ρ : Env Γ) :
    armZwIR.evalM m pool (armEnv m x th fl sb ρ) =
      zwF m (expArm m x th fl sb).1 (expArm m x th fl sb).2.1 (expArm m x th fl sb).2.2.1
        (fun y => ExecFloat.Binary.mul y (expArm m x th fl sb).2.2.2 m) := by
  simp only [armZwIR, zwIR, Exp.evalM, Env.get, zwF, armEnv, decide_eq_true_eq]
  rfl

end Mathri.Expm1
