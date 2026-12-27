/-
The FMA-free `cosh` program of every mode (`Mathri.Sinh.chNfFn`) is faithful in round-down, round-up and
round-toward-zero on finite `|x| < 690` (`chNf_spec`). `exp`'s kernel of the mode gives each of
`e^a`, `e^-a` within `53·2^-60`; both are positive, so their sum keeps that bound, and the roundings of
the four additions and two products add under `3·2^-60`: `Mathri.F64.fixDD` takes `63·2^-60`.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.Fn
public import Mathri.Exp.F64.AnyMode.Kernel
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem p1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 999 := by
  rw [show (1 : ℝ) / 2 ^ 999 = 2 ^ (-999 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big1000' : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
  zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A positive value away from the subnormals is that of its word. -/
private theorem pos_word {a : Binary64} (fa : Fin64 a) (ha : 1 / 2 ^ 999 ≤ val a) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits a ∧ val a = wordAbs (ExecFloat.Binary.toNatBits a) := by
  have h0 : 0 < val a := lt_of_lt_of_le (by positivity) ha
  have h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign a fa).2.1 (by omega)
    linarith only [this, h0]
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a % 2 ^ 63 := by
    by_contra h
    have := (word_cmp fa (c := 2 ^ 52) le_rfl).1 (by omega)
    rw [abs_of_pos h0, show wordAbs (2 ^ 52) = 1 / 2 ^ 1022 by unfold wordAbs; norm_num] at this
    have : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 2 ^ 999 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [this, ha, ‹val a < 1 / 2 ^ 1022›]
  refine ⟨hm ▸ h52, ?_⟩
  rw [val_word fa h52, ite_eq_left h63, hm, one_mul]

/-- The words of positive values order as they do. -/
private theorem lt_cases {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 1 / 2 ^ 999 ≤ val a)
    (hb : 1 / 2 ^ 999 ≤ val b) :
    (chNfLt a b = true ∧ val a ≤ val b) ∨ (chNfLt a b = false ∧ val b ≤ val a) := by
  obtain ⟨wa, va⟩ := pos_word fa ha
  obtain ⟨wb, vb⟩ := pos_word fb hb
  have e : chNfLt a b = decide (ExecFloat.Binary.toNatBits a < ExecFloat.Binary.toNatBits b) := by
    unfold chNfLt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a),
      Nat.mod_eq_of_lt (toNatBits_lt64 b)]
  rw [e, va, vb]
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) with h | h | h
  · exact .inl ⟨decide_eq_true h, (wordAbs_lt wa h).le⟩
  · exact .inr ⟨decide_eq_false (by omega), by rw [h]⟩
  · exact .inr ⟨decide_eq_false (by omega), (wordAbs_lt wb h).le⟩

/-- A kernel value `t·(1 + q) ≈ E` has `t` near `E`. -/
private theorem t_near {t q E : ℝ} (_hE : 0 < E) (ht : 0 < t) (hq : |q| ≤ 1 / 499)
    (h : |t * q + t - E| ≤ 53 / 2 ^ 60 * E) : 997 / 1000 * E ≤ t ∧ t ≤ 1003 / 1000 * E := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have a := mul_le_mul_of_nonneg_left q1 ht.le
  have b := mul_le_mul_of_nonneg_left q2 ht.le
  constructor <;> linarith only [h1, h2, a, b, _hE]

/-- **The end of the program**, from two kernel values ordered. -/
private theorem chNfEnd_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {hi lo A : Binary64} (fh : Fin64 hi) (fl : Fin64 lo) (fA : Fin64 A) {V : ℝ}
    (hV : 2 ≤ V) (hVb : V ≤ 2 ^ 997) (hhl : val lo ≤ val hi) (hlo : 1 / 2 ^ 999 ≤ val lo)
    (hS1 : 99 / 100 * V ≤ val hi + val lo) (hS2 : val hi + val lo ≤ 101 / 100 * V)
    (hA : |val A| ≤ V / 400)
    (hE : |val hi + val lo + val A - V| ≤ 57 / 2 ^ 60 * V) :
    Fin64 (chNfEnd m hi lo A) ∧ |val (chNfEnd m hi lo A) - V / 2| ≤ ulp (V / 2) := by
  have hbb : (2 : ℝ) ^ 997 * 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add, ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    unfold η; norm_num
  have hη' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hl0 : 0 < val lo := lt_of_lt_of_le (by positivity) hlo
  have hh0 : 0 < val hi := lt_of_lt_of_le hl0 hhl
  set S := val hi + val lo with hSd
  have hS0 : 0 < S := by positivity
  have aS : |S| = S := abs_of_pos hS0
  obtain ⟨fs, es⟩ := addM_err m fh fl (by rw [← hSd, aS]; linarith only [hS2, hVb, hbb, hV])
  have vs := (addM_spec m fh fl (by rw [← hSd, aS]; linarith only [hS2, hVb, hbb, hV])).2
  rw [← hSd, aS, u_val] at es
  set s := ExecFloat.Binary.add hi lo m with hsd
  have es' : |val s - S| ≤ S / 2 ^ 52 + 1 / 2 ^ 1000 := by
    refine es.trans ?_; linarith only [hη]
  obtain ⟨es1, es2⟩ := abs_le.1 es'
  have s1 : 98 / 100 * V ≤ val s := by linarith only [es1, hS1, hS2, hV, hη']
  have s2 : val s ≤ 102 / 100 * V := by linarith only [es2, hS1, hS2, hV, hη']
  have hs0 : 0 < val s := by linarith only [s1, hV]
  -- `s - hi` is exact
  have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val hi| := by
    rw [abs_of_pos hh0]
    exact p1000.trans (hlo.trans hhl)
  have g := onGrid_neg (f2s_first_onGrid m (onGrid_val fh) (onGrid_val fl)
    (by rw [abs_of_pos hl0, abs_of_pos hh0]; exact hhl) h1000)
  rw [neg_sub, ← hSd, ← vs] at g
  have hd : |val s - val hi| ≤ 2 * V := by
    rw [abs_le]; constructor <;> linarith only [s1, s2, hh0, hS2, hl0, hV, hSd]
  obtain ⟨fd, vd⟩ := subM_exact m fs fh (by linarith only [hd, hVb, hbb, hV]) g
  set d := ExecFloat.Binary.sub s hi m with hdd
  -- `e`
  have ed : val lo - val d = S - val s := by rw [vd, hSd]; ring
  have aed : |val lo - val d| ≤ S / 2 ^ 52 + 1 / 2 ^ 1000 := by rw [ed, abs_sub_comm]; exact es'
  have aed1 : |val lo - val d| ≤ V := by
    refine aed.trans ?_; linarith only [hS2, hV, hη']
  obtain ⟨fe, ee⟩ := subM_err m fl fd (by linarith only [aed1, hVb, hbb, hV])
  rw [u_val] at ee
  set e := ExecFloat.Binary.sub lo d m with hed
  have ee' : |val e - (val lo - val d)| ≤ V / 2 ^ 100 := by
    refine ee.trans ?_
    have a := mul_le_mul_of_nonneg_left aed (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [a, hη, hη', hS2, hV]
  have ae : |val e| ≤ V / 2 ^ 51 := by
    have := abs_le_of_sub ee'
    linarith only [this, aed, hS2, hV, hη']
  -- `l`
  have asum : |val e + val A| ≤ V / 399 := by
    refine (abs_add_le _ _).trans ?_; linarith only [ae, hA, hV]
  obtain ⟨flv, el⟩ := addM_err m fe fA (by linarith only [asum, hVb, hbb, hV])
  rw [u_val] at el
  set l := ExecFloat.Binary.add e A m with hld
  have el' : |val l - (val e + val A)| ≤ V / 2 ^ 60 := by
    refine el.trans ?_
    have a := mul_le_mul_of_nonneg_left asum (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [a, hη, hη', hV]
  have al : |val l| ≤ V / 398 := by
    have := abs_le_of_sub el'
    linarith only [this, asum, hV]
  -- the correction
  have err : |val s + val l - V| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |V| := by
    rw [abs_of_pos (show (0 : ℝ) < V by linarith only [hV])]
    have e1 : val s + val l - V =
        (val l - (val e + val A)) + (val e - (val lo - val d)) + (S + val A - V) := by
      rw [ed]; ring
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [el', ee', hE, hV]
  have h1001 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 := by
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1002 : (2 : ℝ) ^ 997 * 8 = 2 ^ (1000 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add, ← zpow_natCast]; rfl
  obtain ⟨fr, er⟩ := fixDD_faithful hm fs flv
    (by rw [abs_of_pos hs0]; exact h1001.trans (by linarith only [s1, hV]))
    (by rw [abs_of_pos hs0, ← h1002]; linarith only [s2, hVb, hV])
    (by rw [abs_of_pos hs0]; linarith only [al, s1, hV])
    (v := V) (by
      rw [abs_of_pos (show (0 : ℝ) < V by linarith only [hV])]
      exact h1001.trans (by linarith only [hV]))
    err
  set r := fixDD m s l with hrd
  -- the half
  have hu : ulp V ≤ V / 2 ^ 50 := by
    have hV0 : (0 : ℝ) < V := by linarith only [hV]
    have l1 := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) hV0
    have l2 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) V
    push_cast at l1 l2
    set L := Int.log 2 V with hL
    have hL0 : 0 ≤ L := by
      by_contra h
      have : (2 : ℝ) ^ (L + 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_zero] at this
      linarith only [this, l2, hV]
    have h := ulp_le_of_lt (v := V) (E := L + 1) hV0.ne' (by omega) (by rwa [abs_of_pos hV0])
    refine h.trans ?_
    rw [show L + 1 - 53 = L + (-52) by ring, zpow_add₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_right l1 (show (0 : ℝ) ≤ 2 ^ (-52 : ℤ) by positivity)
    refine this.trans ?_
    rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
    linarith only [hV0]
  have hr1 : 19 / 10 ≤ val r := by
    have := (abs_le.1 er).1; linarith only [this, hu, hV]
  have hr2 : val r ≤ 2 ^ 997 * 4 := by
    have := (abs_le.1 er).2
    linarith only [this, hu, hVb, hV]
  have hr0 : 0 < val r := by linarith only [hr1]
  obtain ⟨fH, vH⟩ : Fin64 (d64 wNfHalf) ∧ val (d64 wNfHalf) = 1 / 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := wNfHalf) (q := 1 / 2) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have eh : val r * val (d64 wNfHalf) = val r / 2 := by rw [vH]; ring
  obtain ⟨fy, vy⟩ := mulM_exact m fr fH
    (by rw [eh, abs_of_pos (by positivity)]; linarith only [hr2, hbb, hr0, hVb, hV])
    (by
      rw [eh]
      refine onGrid_half (onGrid_val fr) ?_
      rw [abs_of_pos hr0]
      have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 := by
        rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [this, hr1])
  rw [eh] at vy
  set y := ExecFloat.Binary.mul r (d64 wNfHalf) m with hyd
  have hulp : ulp (V / 2) = ulp V / 2 := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
      rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := ulp_mul_two_zpow (v := V) (-1)
      (by rw [abs_of_pos (by linarith only [hV])]; linarith only [h1, hV])
      (by
        rw [zpow_neg_one, abs_of_pos (mul_pos (by linarith only [hV]) (by norm_num))]
        linarith only [h1, hV])
    rw [zpow_neg_one, ← div_eq_mul_inv, ← div_eq_mul_inv] at this
    exact this
  have ey : |val y - V / 2| ≤ ulp (V / 2) := by
    rw [hulp, vy, show val r / 2 - V / 2 = (val r - V) / 2 by ring, abs_div, abs_two]
    linarith only [er]
  have hend : chNfEnd m hi lo A = chNfClamp y := rfl
  rw [hend]
  -- the clamp at `1`
  obtain ⟨f1, v1⟩ : Fin64 (d64 wNfOne) ∧ val (d64 wNfOne) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := wNfOne) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have h999' : (1 : ℝ) / 2 ^ 999 ≤ 9 / 10 := by
    have : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 1 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (by norm_num)
  have vy9 : 9 / 10 ≤ val y := by rw [vy]; linarith only [hr1]
  unfold chNfClamp
  rcases lt_cases fy f1 (h999'.trans vy9) (by rw [v1]; linarith only [h999']) with ⟨h, hle⟩ | ⟨h, -⟩
  · rw [h, Bool.cond_true]
    refine ⟨f1, le_trans ?_ ey⟩
    rw [v1] at hle ⊢
    have := neg_le_abs (val y - V / 2)
    rw [abs_of_nonpos (show (1 : ℝ) - V / 2 ≤ 0 by linarith only [hV])]
    linarith only [hle, this]
  · rw [h, Bool.cond_false]
    exact ⟨fy, ey⟩

/-- **The program is faithful** in round-down, round-up and round-toward-zero, on finite
`|x| < 690`. -/
theorem chNf_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 690) :
    Fin64 (chNfMain T m (chNfAbs x)) ∧
      |val (chNfMain T m (chNfAbs x)) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) := by
  have habs : chNfAbs x = ExecFloat.Binary.abs x := by
    unfold chNfAbs
    rw [word64_abs_toNat, ← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [habs]
  set a := ExecFloat.Binary.abs x with had
  have fa : Fin64 a := abs_fin hx
  have va : val a = |val x| := val_abs hx
  have vn : val (-a) = -|val x| := by rw [val_neg fa, va]
  obtain ⟨f1, g1, t1l, t1u, q1, -, h1⟩ := Mathri.Exp.expTQ_spec htab true m fa
    (by rw [va, abs_abs]; exact hxa)
  obtain ⟨f2, g2, t2l, t2u, q2, -, h2⟩ := Mathri.Exp.expTQ_spec htab true m (neg_fin fa)
    (by rw [vn, abs_neg, abs_abs]; exact hxa)
  rw [va] at h1
  rw [vn] at h2
  set u := Mathri.Exp.expTQ true T m a with hud
  set v := Mathri.Exp.expTQ true T m (-a) with hvd
  have hmain : chNfMain T m a = chNfEnd m (bif chNfLt u.1 v.1 then v.1 else u.1)
      (bif chNfLt u.1 v.1 then u.1 else v.1)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul u.1 u.2 m) (ExecFloat.Binary.mul v.1 v.2 m) m) :=
    rfl
  rw [hmain]
  set E1 := Real.exp |val x| with hE1
  set E2 := Real.exp (-|val x|) with hE2
  have p1 : 0 < E1 := Real.exp_pos _
  have p2 : 0 < E2 := Real.exp_pos _
  have h12 : E1 * E2 = 1 := by rw [hE1, hE2, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e11 : 1 ≤ E1 := Real.one_le_exp (abs_nonneg _)
  have e21 : E2 ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))
  have hsum : 2 ≤ E1 + E2 := by
    have : 0 ≤ (E1 - 1) * (1 - E2) := mul_nonneg (by linarith only [e11]) (by linarith only [e21])
    linarith only [this, h12]
  have h995 : E1 ≤ 2 ^ 996 := by
    have h : |val x| ≤ (996 : ℕ) * Real.log 2 := by
      have := Real.log_two_gt_d9
      push_cast; linarith only [hxa, this]
    refine (Real.exp_le_exp.2 h).trans_eq ?_
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hcosh : Real.cosh (val x) = (E1 + E2) / 2 := by
    rw [← Real.cosh_abs, Real.cosh_eq]
  have t10 : 0 < val u.1 := lt_of_lt_of_le (two_zpow_pos _) t1l
  have t20 : 0 < val v.1 := lt_of_lt_of_le (two_zpow_pos _) t2l
  obtain ⟨n1, m1⟩ := t_near p1 t10 q1 h1
  obtain ⟨n2, m2⟩ := t_near p2 t20 q2 h2
  -- away from the subnormals
  have hE2l : (1 : ℝ) / 2 ^ 996 ≤ E2 := by
    have : 1 ≤ E2 * 2 ^ 996 := by
      have := mul_le_mul_of_nonneg_right h995 p2.le
      linarith only [this, h12]
    rw [div_le_iff₀ (by positivity)]; exact this
  have h96 : (1 : ℝ) / 2 ^ 999 ≤ 997 / 1000 * (1 / 2 ^ 996) := by norm_num
  have l2 : 1 / 2 ^ 999 ≤ val v.1 := by linarith only [h96, hE2l, n2]
  have l1 : 1 / 2 ^ 999 ≤ val u.1 := by
    have : (1 : ℝ) / 2 ^ 999 ≤ 997 / 1000 := by
      have : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 1 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact this.trans (by norm_num)
    linarith only [this, n1, e11]
  -- the products
  have big : (2 : ℝ) ^ 998 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h98 : (2 : ℝ) ^ 996 * 4 = 2 ^ 998 := by norm_num
  have prod : ∀ {t q : Binary64}, Fin64 t → Fin64 q → 0 < val t → val t ≤ 2 ^ 997 →
      |val q| ≤ 1 / 499 → Fin64 (ExecFloat.Binary.mul t q m) ∧
        |val (ExecFloat.Binary.mul t q m) - val t * val q| ≤ val t / 2 ^ 60 + 1 / 2 ^ 1000 ∧
        |val (ExecFloat.Binary.mul t q m)| ≤ val t / 498 + 1 / 2 ^ 1000 := by
    intro t q ft fq h0 hb hq
    have ap : |val t * val q| ≤ val t / 499 := by
      rw [abs_mul, abs_of_pos h0]
      exact (mul_le_mul_of_nonneg_left hq h0.le).trans_eq (by ring)
    obtain ⟨f, e⟩ := mulM_err m ft fq (ap.trans (le_trans (by linarith only [h0]) (le_trans hb
      (le_trans (by norm_num) big))))
    rw [u_val] at e
    have hη : 2 * η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
    have a := mul_le_mul_of_nonneg_left ap (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    have e' : |val (ExecFloat.Binary.mul t q m) - val t * val q| ≤ val t / 2 ^ 60 + 1 / 2 ^ 1000 := by
      linarith only [e, a, hη, h0]
    refine ⟨f, e', ?_⟩
    have := abs_le_of_sub e'
    linarith only [this, ap, h0]
  have ub1 : val u.1 ≤ 2 ^ 997 := by
    have : (2 : ℝ) ^ 996 * 2 = 2 ^ 997 := by norm_num
    linarith only [m1, h995, this, p1]
  have ub2 : val v.1 ≤ 2 ^ 997 := by
    have : (1 : ℝ) * 2 ≤ 2 ^ 997 := by
      rw [one_mul]; exact le_self_pow₀ (by norm_num) (by norm_num)
    linarith only [m2, e21, this]
  obtain ⟨fa1, ea1, aa1⟩ := prod f1 g1 t10 ub1 q1
  obtain ⟨fa2, ea2, aa2⟩ := prod f2 g2 t20 ub2 q2
  set a1 := ExecFloat.Binary.mul u.1 u.2 m with ha1d
  set a2 := ExecFloat.Binary.mul v.1 v.2 m with ha2d
  set V := E1 + E2 with hVd
  set S := val u.1 + val v.1 with hSd
  have hS1 : 997 / 1000 * V ≤ S := by linarith only [n1, n2, hVd, hSd]
  have hS2 : S ≤ 1003 / 1000 * V := by linarith only [m1, m2, hVd, hSd]
  have hη' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have aasum : |val a1 + val a2| ≤ V / 450 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [aa1, aa2, hS2, hSd, hη', hsum]
  have hVb : V ≤ 2 ^ 997 := by
    have : (2 : ℝ) ^ 996 * 2 = 2 ^ 997 := by norm_num
    have h1 : (1 : ℝ) ≤ 2 ^ 996 := one_le_pow₀ (by norm_num)
    linarith only [h995, e21, this, h1]
  obtain ⟨fA, eA⟩ := addM_err m fa1 fa2 (aasum.trans (le_trans (by linarith only [hsum])
    (le_trans hVb (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 997 ≤ 998)) big))))
  rw [u_val] at eA
  set A := ExecFloat.Binary.add a1 a2 m with hAd
  have eA' : |val A - (val a1 + val a2)| ≤ V / 2 ^ 60 := by
    refine eA.trans ?_
    have a := mul_le_mul_of_nonneg_left aasum (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    have hη : 2 * η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
    linarith only [a, hη, hη', hsum]
  have aA : |val A| ≤ V / 400 := by
    have := abs_le_of_sub eA'
    linarith only [this, aasum, hsum]
  have hE : |S + val A - V| ≤ 57 / 2 ^ 60 * V := by
    have e1 : S + val A - V = (val u.1 * val u.2 + val u.1 - E1) +
        (val v.1 * val v.2 + val v.1 - E2) + (val a1 - val u.1 * val u.2) +
        (val a2 - val v.1 * val v.2) + (val A - (val a1 + val a2)) := by
      rw [hSd, hVd]; ring
    rw [e1]
    have s1 := abs_add_le (val u.1 * val u.2 + val u.1 - E1 + (val v.1 * val v.2 + val v.1 - E2) +
      (val a1 - val u.1 * val u.2) + (val a2 - val v.1 * val v.2)) (val A - (val a1 + val a2))
    have s2 := abs_add_le (val u.1 * val u.2 + val u.1 - E1 + (val v.1 * val v.2 + val v.1 - E2) +
      (val a1 - val u.1 * val u.2)) (val a2 - val v.1 * val v.2)
    have s3 := abs_add_le (val u.1 * val u.2 + val u.1 - E1 + (val v.1 * val v.2 + val v.1 - E2))
      (val a1 - val u.1 * val u.2)
    have s4 := abs_add_le (val u.1 * val u.2 + val u.1 - E1) (val v.1 * val v.2 + val v.1 - E2)
    linarith only [s1, s2, s3, s4, h1, h2, ea1, ea2, eA', hS2, hSd, hVd, hη', hsum]
  have key : ∀ hi lo : Binary64, Fin64 hi → Fin64 lo → val lo ≤ val hi → 1 / 2 ^ 999 ≤ val lo →
      val hi + val lo = S →
      Fin64 (chNfEnd m hi lo A) ∧
        |val (chNfEnd m hi lo A) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) := by
    intro hi lo fh fl hle hlo hs
    rw [hcosh]
    exact chNfEnd_spec hm fh fl fA hsum hVb hle hlo (by rw [hs]; linarith only [hS1, hsum])
      (by rw [hs]; linarith only [hS2, hsum]) aA (by rw [hs]; exact hE)
  rcases lt_cases f1 f2 l1 l2 with ⟨h, hle⟩ | ⟨h, hle⟩
  · rw [h, Bool.cond_true, Bool.cond_true]
    exact key _ _ f2 f1 hle l1 (by rw [hSd, add_comm])
  · rw [h, Bool.cond_false, Bool.cond_false]
    exact key _ _ f1 f2 hle l2 rfl

end Mathri.Sinh
