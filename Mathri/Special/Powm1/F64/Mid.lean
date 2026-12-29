/-
The main path of the binary64 `powm1`: for `|th| ≤ 64`, `mid` gives `2^X + D`, `D = ±1`, within an ulp, for
`X` within `2^-57` of `th + tl` and, for `D = -1`, `|X| ≥ 1/9` (`mid_spec`). exp2's kernel is within `55·2^-69`
of `2^(th + tl - ie)`; the sum with `D·2^-ie` is exact as a pair, and cancels by a factor 14 at most.
-/
module

public import Mathri.Special.Powm1.F64.Fn
import Mathri.Expm1.F64.ExpWord
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow
open Mathri.Exp2 (E64Words E64Inst e64T)

set_option exponentiation.threshold 2000

/-- `2^X ≤ 14·|2^X - 1|` off `|X| < 1/9`. -/
private theorem cancel_le {X : ℝ} (h : 1 / 9 ≤ |X|) : (2 : ℝ) ^ X ≤ 14 * |(2 : ℝ) ^ X - 1| := by
  have l0 := Real.log_two_gt_d9
  have key : ∀ z : ℝ, 1 / 9 ≤ z → 14 / 13 ≤ (2 : ℝ) ^ z := fun z hz => by
    rw [Mathri.Real.two_rpow_eq]
    have := Real.add_one_le_exp (z * Real.log 2)
    nlinarith only [this, l0, hz]
  have p0 := Mathri.Real.two_rpow_pos X
  rcases le_or_gt 0 X with c | c
  · rw [abs_of_nonneg c] at h
    have k := key X h
    have := le_abs_self ((2 : ℝ) ^ X - 1); linarith only [this, k]
  · rw [abs_of_neg c] at h
    have k := key (-X) h
    have m : (2 : ℝ) ^ (-X) * 2 ^ X = 1 := by rw [← Mathri.Real.two_rpow_add]; simp
    have k2 := mul_le_mul_of_nonneg_right k p0.le
    rw [m] at k2
    have := neg_abs_le ((2 : ℝ) ^ X - 1); linarith only [this, k2]

/-- The kernel's error and the exponent's, together. -/
private theorem comp {A S T Xt X : ℝ} {ie : ℤ} (hS : S = 2 ^ (Xt - ie)) (hT : T = 2 ^ (X - ie))
    (hA : |A - S| ≤ 55 / 2 ^ 69 * S) (hd : |Xt - X| ≤ 2400 / 2 ^ 69) : |A - T| ≤ 1720 / 2 ^ 69 * T := by
  have hT0 : 0 < T := by rw [hT]; exact Mathri.Real.two_rpow_pos _
  set q := (2 : ℝ) ^ (Xt - X) with hq
  have hST : S = T * q := by rw [hS, hT, hq, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have l1 := Real.log_two_lt_d9
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdl : |(Xt - X) * Real.log 2| ≤ 1664 / 2 ^ 69 := by
    rw [abs_mul, abs_of_pos l0]
    have := mul_le_mul hd l1.le l0.le (by norm_num); linarith only [this]
  have h := two_rpow_small (a := Xt - X) (hd.trans (by norm_num))
  have hsq : ((Xt - X) * Real.log 2) ^ 2 ≤ 1 / 2 ^ 100 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hdl.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 50)) 2).trans (by norm_num)
  have hq1 : |q - 1| ≤ 1664 / 2 ^ 69 + 1 / 2 ^ 100 := by
    have := abs_add_le (q - (1 + (Xt - X) * Real.log 2)) ((Xt - X) * Real.log 2)
    rw [show q - (1 + (Xt - X) * Real.log 2) + (Xt - X) * Real.log 2 = q - 1 by ring] at this
    linarith only [this, h, hsq, hdl]
  have h1 := abs_add_le (A - S) (T * (q - 1))
  rw [show A - S + T * (q - 1) = A - T by rw [hST]; ring, abs_mul T, abs_of_pos hT0] at h1
  have h2 := mul_le_mul_of_nonneg_left hq1 hT0.le
  have h3 : S ≤ T * (1 + 1 / 2 ^ 50) := by
    rw [hST]; refine mul_le_mul_of_nonneg_left ?_ hT0.le
    have := (abs_le.1 hq1).2; linarith only [this]
  linarith only [h1, h2, h3, hA, hT0]

/-- `2^ie` from its word. -/
private theorem pw_word {ie : ℤ} (h1 : -100 ≤ ie) (h2 : ie ≤ 100) :
    Fin64 (ofW64 (0x3ff0000000000000#64 + BitVec.ofInt 64 (ie * 2 ^ 52))) ∧
      val (ofW64 (0x3ff0000000000000#64 + BitVec.ofInt 64 (ie * 2 ^ 52))) = 2 ^ ie := by
  have h := Mathri.Expm1.mWord_spec (ie := -ie) (by omega) (by omega)
  rw [neg_neg, neg_mul, BitVec.ofInt_neg, BitVec.sub_eq_add_neg, neg_neg] at h
  exact h

set_option maxRecDepth 100000 in
/-- **The main path.** -/
theorem mid_spec {nf : Bool} {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {D th tl : Binary64}
    {X : ℝ} (fD : Fin64 D) (hD : val D = 1 ∨ val D = -1) (fth : Fin64 th) (ftl : Fin64 tl) (hth : |val th| ≤ 64)
    (htl : |val tl| ≤ 1 / 2 ^ 40) (hX : |val th + val tl - X| ≤ 2400 / 2 ^ 69)
    (hc : val D = -1 → 1 / 9 ≤ |X|) :
    Close64 (mid nf E D th tl) ((2 : ℝ) ^ X + val D) 0 := by
  obtain ⟨t1, t2⟩ := abs_le.1 hth
  obtain ⟨ie, h1, h2, hsc, fk, ffl, hK, hF⟩ := pdKer_spec (nf := nf) hE fth (by linarith only [t1])
    (by linarith only [t2]) ftl htl
  have hA := comp rfl rfl hK hX
  obtain ⟨x1, x2⟩ := abs_le.1 hX
  obtain ⟨l1, l2⟩ := abs_le.1 htl
  obtain ⟨hT1, hT2, hXT⟩ := e64T (X := X) (ie := ie) (by linarith only [x1, l2, h1]) (by linarith only [x2, l1, h2])
  obtain ⟨-, hS2, -⟩ := e64T (X := val th + val tl) (ie := ie) (by linarith only [l2, h1]) (by linarith only [l1, h2])
  have i1 : -66 ≤ ie := by
    have : (-66 : ℝ) ≤ ie := by linarith only [h1, t1]
    exact_mod_cast this
  have i2 : ie ≤ 65 := by
    have : (ie : ℝ) ≤ 65 := by linarith only [h2, t2]
    exact_mod_cast this
  have cT : (2 : ℝ) ^ X ≤ 14 * |(2 : ℝ) ^ X + val D| := by
    rcases hD with d | d
    · rw [d, abs_of_pos (by have := Mathri.Real.two_rpow_pos X; linarith only [this])]
      have := Mathri.Real.two_rpow_pos X; linarith only [this]
    · rw [d, ← sub_eq_add_neg]; exact cancel_le (hc d)
  obtain ⟨fm, vm⟩ := Mathri.Expm1.mWord_spec (ie := ie) (by omega) (by omega)
  obtain ⟨fw, vw⟩ := pw_word (ie := ie) (by omega) (by omega)
  have p0 := two_zpow_pos ie
  have q0 := two_zpow_pos (-ie)
  have pq : (2 : ℝ) ^ (-ie) * 2 ^ ie = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have qb : (2 : ℝ) ^ (-ie) ≤ 2 ^ 66 := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  have pb : (1 : ℝ) / 2 ^ 66 ≤ 2 ^ ie := by
    rw [show (1 : ℝ) / 2 ^ 66 = 2 ^ (-66 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) i1
  have pu : (2 : ℝ) ^ ie ≤ 2 ^ 65 := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  unfold mid
  dsimp only
  rw [hsc]
  change |val (pdFl nf E th tl)| ≤ _ at hF
  change Fin64 (pdFl nf E th tl) at ffl
  change Close64 (((t2s _ (D * ofW64 _)).1 + ((t2s _ (D * ofW64 _)).2 + pdFl nf E th tl)) * _) _ _
  change Fin64 (ofW64 (0x3ff0000000000000#64 - BitVec.ofInt 64 (ie * 2 ^ 52))) at fm
  change val (ofW64 (0x3ff0000000000000#64 - BitVec.ofInt 64 (ie * 2 ^ 52))) = _ at vm
  generalize ofW64 (0x3ff0000000000000#64 - BitVec.ofInt 64 (ie * 2 ^ 52)) = m at *
  generalize ofW64 (0x3ff0000000000000#64 + BitVec.ofInt 64 (ie * 2 ^ 52)) = w at *
  generalize pdFl nf E th tl = F at *
  generalize (pdEK nf E th).1 = k at *
  generalize (2 : ℝ) ^ (X - ie) = T at *
  generalize (2 : ℝ) ^ (val th + val tl - ie) = S0 at *
  generalize (2 : ℝ) ^ (-ie) = Q at *
  have aD : |val D * Q| = Q := by rcases hD with d | d <;> rw [d, abs_mul, abs_of_pos q0] <;> norm_num
  have fo : Fin64 (D * m) := mul_fin fD fm (by
    rw [vm, aD]
    refine qb.trans ?_
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have vo : val (D * m) = val D * Q := by
    rw [mul_val fo, vm]
    rcases hD with d | d
    · rw [d, one_mul, ← vm, roundAt_of_onGrid (onGrid_val fm)]
    · rw [d, neg_one_mul, ← vm, ← val_neg fm, roundAt_of_onGrid (onGrid_val (neg_fin fm))]
  have b900 : (4 : ℝ) + 2 ^ 66 ≤ 2 ^ 900 := by norm_num
  have F1 : |val F| ≤ 1 / 2 ^ 10 := hF.trans (by linarith only [hS2])
  obtain ⟨a1, a2⟩ := abs_le.1 hA
  obtain ⟨f1, f2⟩ := abs_le.1 F1
  have ka : |val k| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [a1, a2, f1, f2, hT1, hT2]
  obtain ⟨fs, fe, vs, vse⟩ := t2s_spec fk fo (ka.trans (by linarith only [b900, show (0 : ℝ) ≤ 2 ^ 66 by positivity]))
    (by rw [vo, aD]; linarith only [b900, qb])
  rw [vo] at vs vse
  -- the low word
  set s := (t2s k (D * m)).1
  set e := (t2s k (D * m)).2
  have es := rn_err (val k + val D * Q)
  rw [← vs] at es
  have kq := abs_add_le (val k) (val D * Q)
  rw [aD] at kq
  have ea : |val e| ≤ (4 + Q) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show val e = -(val s - (val k + val D * Q)) by linarith only [vse], abs_neg]
    linarith only [es, kq, ka]
  have el0 := abs_add_le (val e) (val F)
  have big : (2 : ℝ) ^ 70 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fl : Fin64 (e + F) := add_fin fe ffl (by
    refine le_trans ?_ big; linarith only [el0, ea, F1, qb, show (2 : ℝ) ^ 66 ≤ 2 ^ 69 by norm_num])
  have el := rn_err (val e + val F)
  rw [← add_val fl] at el
  -- the sum
  have hT0 : 0 < T := by linarith only [hT1]
  have eY : (2 : ℝ) ^ X + val D = (T + val D * Q) * 2 ^ ie := by
    rw [hXT, add_mul, mul_assoc, pq, mul_one]
  have Yb : T ≤ 14 * |T + val D * Q| := by
    rw [eY, hXT, abs_mul, abs_of_pos p0, ← mul_assoc] at cT
    exact le_of_mul_le_mul_right cT p0
  have Qb : Q ≤ 15 * |T + val D * Q| := by
    have := abs_sub_abs_le_abs_sub (val D * Q) (-T)
    rw [abs_neg, aD, abs_of_pos hT0, show val D * Q - -T = T + val D * Q by ring] at this
    linarith only [this, Yb]
  have tot : |val s + val (e + F) - (T + val D * Q)| ≤ 1 / 2 ^ 54 * |T + val D * Q| := by
    have k1 := abs_add_le (val k + val F - T) (val (e + F) - (val e + val F))
    rw [show val k + val F - T + (val (e + F) - (val e + val F)) = val s + val (e + F) - (T + val D * Q) by
      linarith only [vse]] at k1
    linarith only [k1, hA, el, el0, ea, hF, hS2, Yb, Qb, hT1, F1]
  rw [eY]
  set Y := T + val D * Q
  have hY : 1 / 28 ≤ |Y| := by linarith only [Yb, hT1]
  have Yu : |Y| ≤ 2 + 2 ^ 66 := by
    have := abs_add_le T (val D * Q)
    rw [aD, abs_of_pos hT0] at this; linarith only [this, hT2, qb]
  set z := val s + val (e + F)
  have zl : 1 / 32 ≤ |z| := by
    have := abs_sub_abs_le_abs_sub Y z
    rw [abs_sub_comm] at this; linarith only [this, tot, hY]
  have zu : |z| ≤ 2 ^ 67 := by
    have := abs_sub_abs_le_abs_sub z Y
    linarith only [this, tot, Yu, show (2 : ℝ) ^ 67 = 2 * 2 ^ 66 by norm_num, show (64 : ℝ) ≤ 2 ^ 66 by norm_num]
  have fz : Fin64 (s + (e + F)) := add_fin fs fl (zu.trans (le_trans (by norm_num) big))
  have rz := rn_err z
  have vz : val (s + (e + F)) = Model.roundAt fmt z := add_val fz
  have m22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 80 := by
    rw [show (1 : ℝ) / 2 ^ 80 = 2 ^ (-80 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have rs := roundAt_mul_two_zpow (v := z) ie (m22.trans (by linarith only [zl])) (by
    rw [abs_mul, abs_of_pos p0]
    refine m22.trans (le_trans ?_ (mul_le_mul zl pb (by positivity) (abs_nonneg _))); norm_num)
  have fr : Fin64 ((s + (e + F)) * w) := mul_fin fz fw (by
    rw [vz, vw, abs_mul, abs_of_pos p0]
    have a : |Model.roundAt fmt z| ≤ 2 ^ 68 := by
      have := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
      linarith only [this, rz, zu, show (2 : ℝ) ^ 68 = 2 * 2 ^ 67 by norm_num, show (1 : ℝ) ≤ 2 ^ 67 by norm_num]
    refine (mul_le_mul a pu p0.le (by positivity)).trans ?_
    rw [← pow_add, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine .inl ⟨fr, ?_⟩
  rw [zpow_zero, one_mul, mul_val fr, vz, vw, ← rs, roundAt_of_onGrid (onGrid_roundAt _)]
  refine faithful ?_
  have hu := ulp_ge (Y * 2 ^ ie)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [← sub_mul, abs_mul, abs_of_pos p0]
  rw [abs_mul, abs_of_pos p0] at hu
  have := mul_le_mul_of_nonneg_right tot p0.le
  linarith only [this, hu]

end Mathri.Special.Powm1.F64
