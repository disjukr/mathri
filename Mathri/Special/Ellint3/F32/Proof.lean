/-
`ellint_3f` where `Π` is a real number (`Dom`): `pi3F_res`, on every branch.
-/
module

public import Mathri.Special.Ellint3.F32.Words
public import Mathri.Special.Ellint3.F32.Good
import Mathri.Special.CompEllint3.F32.Proof
import Mathri.F32.Bits
import Mathri.F64.Err
import Mathri.F32.Class
import Mathri.F64.Exact
import Mathri.F64.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 Mathri.Sin.Row FloatLib.Floats _root_.Real

theorem wd_one {n : Binary32} (hn : F32.Fin32 n) : wd n = 0x3f800000#32 ↔ F32.val n = 1 := CompEllint3.F32.word_one hn

/-- What a branch returns: a rounded `Good` value, or `φ` itself. -/
def Res (ν m X : ℝ) (r : Binary32) : Prop :=
  (∃ y, r = rndF y ∧ Fin64 y ∧ (1 - ν * sin X ^ 2 ≠ 0 → Good ν m X y)) ∨ (F32.Fin32 r ∧ F32.val r = X ∧ |X - incP ν m X| ≤ 1 / 2 ^ 24 * |incP ν m X|)

/-- `φ` itself. -/
theorem Res.pure' {ν m X : ℝ} {r : Binary32} (h : F32.Fin32 r ∧ F32.val r = X ∧ |X - incP ν m X| ≤ 1 / 2 ^ 24 * |incP ν m X|) :
    F32.CondClose r (incP ν m X) 0 0 := by
  obtain ⟨f, e, h⟩ := h
  refine .of_ulp f ?_ le_rfl
  have := F32.ulp_ge (incP ν m X)
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this
  rw [zpow_zero, one_mul, e]; exact h.trans this

theorem Res.pure {ν m X : ℝ} {r : Binary32} (h : Res ν m X r) (hw : 1 - ν * sin X ^ 2 ≠ 0) (hn : Near ν X) : F32.CondClose r (incP ν m X) 0 0 := by
  rcases h with ⟨y, rfl, -, g⟩ | ⟨f, e, h⟩
  · exact (g hw).pure hn
  · exact Res.pure' ⟨f, e, h⟩

/-- Never a NaN, at a pole neither. -/
theorem Res.num {ν m X : ℝ} {r : Binary32} (h : Res ν m X r) : ExecFloat.Binary.isNaN r = false := by
  rcases h with ⟨y, rfl, fy, -⟩ | ⟨f, -⟩
  · have c : F32.CondClose (rndF y) (val y) 0 0 := rnd_cond fy le_rfl (by rw [sub_self, abs_zero]; positivity)
    rcases c with c | c | c
    · exact F32.not_nan_of_fin c.1
    · rw [c.1]; decide +kernel
    · rw [c.1]; decide +kernel
  · exact F32.not_nan_of_fin f

variable {sinD cosD : Binary64 → Binary64} {p q : ℤ} {k n x : Binary32}

private theorem reg_res (b : Bool) (hs : Sin.SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) (hk : F32.Fin32 k) (hn : F32.Fin32 n)
    (hx : F32.Fin32 x) (hd : Dom (F32.val k) (F32.val n) (F32.val x)) (h : 1 / 2 ^ 26 ≤ |F32.val x|) :
    Res (F32.val n) (F32.val k ^ 2) (F32.val x) (regF b sinD cosD k n x) := by
  have sc := sc_of_p9 hs hc hp hq hx h
  obtain ⟨k1, d⟩ := hd
  have d' := d
  rw [← pi_w hx] at d
  unfold regF
  by_cases c1 : ax k = 0x3f800000#32
  · rw [ite_eq_left c1]
    have e1 := (k_one hk).1 c1
    by_cases c2 : wd n = 0x3f800000#32
    · rw [ite_eq_left c2]
      have e2 := (wd_one hn).1 c2
      have hX := (ax_pi hx).1 (d.resolve_right fun t => t.2 e2)
      have e3 : F32.val k ^ 2 = 1 := by rw [← sq_abs, e1, one_pow]
      have g := on_good sc (by linarith only [hX]) ((cos_low hX).trans (le_abs_self _))
      rw [e2, e3]
      exact .inl ⟨_, rfl, g.fin, fun _ => g⟩
    · rw [ite_eq_right c2]
      exact .inl (mainF_good b hk hn hx k1 (fun t => c2 ((wd_one hn).2 t.1)) d sc)
  · rw [ite_eq_right c1]
    exact .inl (mainF_good b hk hn hx k1 (fun t => c1 ((k_one hk).2 t.2)) d sc)

/-- The test of `tinF`. -/
private theorem test (hn : F32.Fin32 n) (hx : F32.Fin32 x) (h : |F32.val x| ≤ 1 / 2 ^ 12) :
    (d64 0x3e50000000000000 < ExecFloat.Binary.abs (extF n) * (extF x * extF x) → 1 / 2 ^ 27 ≤ |F32.val n| * F32.val x ^ 2) ∧
    (¬d64 0x3e50000000000000 < ExecFloat.Binary.abs (extF n) * (extF x * extF x) → |F32.val n| * F32.val x ^ 2 ≤ 101 / 100 / 2 ^ 26) := by
  obtain ⟨fn, en⟩ := ext_spec hn
  obtain ⟨fX, eX⟩ := ext_spec hx
  obtain ⟨fc, ec⟩ := of_decodes (w := 0x3e50000000000000) (q := 1 / 2 ^ 26) (by decide +kernel)
  have fa : Fin64 (ExecFloat.Binary.abs (extF n)) := abs_fin fn
  have ea := val_abs fn
  have hν := (F32.abs_val_lt n hn).le
  rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) by norm_num, zpow_natCast] at hν
  rw [en] at ea
  rw [← eX] at h ⊢
  obtain ⟨f2, e2, -⟩ := rn_mul fX fX h h (by norm_num)
  have f3 : Fin64 (ExecFloat.Binary.abs (extF n) * (extF x * extF x)) := by
    refine mul_fin fa f2 ?_
    have a := abs_le_of_sub e2
    have b := pm h h
    have t := η_le
    rw [ea, abs_mul, abs_abs]
    have : |val (extF x * extF x)| ≤ 1 := by rw [u_eq] at a; norm_num at a b t ⊢; linarith only [a, b, t]
    refine (mul_le_mul hν this (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast, mul_one]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e3 := weaken_η (roundAt_err (val (ExecFloat.Binary.abs (extF n)) * val (extF x * extF x)))
  rw [← mul_val f3, ea] at e3
  have e2 := weaken_η e2
  have s := mul_self_nonneg (val (extF x))
  rw [abs_of_nonneg s, ← sq] at e2
  have e4 := mul_le_mul_of_nonneg_left e2 (abs_nonneg (F32.val n))
  rw [← abs_of_nonneg (abs_nonneg (F32.val n)), ← abs_mul, abs_of_nonneg (abs_nonneg (F32.val n))] at e4
  push_cast at ec
  rw [lt_iff fc f3, ec]
  have p : 0 ≤ |F32.val n| * val (extF x) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  generalize val (ExecFloat.Binary.abs (extF n) * (extF x * extF x)) = P at *
  generalize val (extF x * extF x) = Q at *
  generalize val (extF x) = X at *
  generalize |F32.val n| = N at *
  clear ea fa f3 f2 fX fn fc
  have b1 := abs_le.1 e4
  have t0 := mul_le_mul_of_nonneg_right hν (show (0 : ℝ) ≤ 1 / 2 ^ 200 by positivity)
  have b2 := abs_le.1 e3
  have t1 := abs_nonneg (N * Q)
  have t2 : |N * Q| ≤ 2 * (N * X ^ 2) + 1 / 2 ^ 70 := by
    rw [abs_le]; norm_num at t0 b1 ⊢; constructor <;> linarith only [b1.1, b1.2, t0, p]
  constructor
  · intro c; norm_num at c b1 b2 t0 t2 ⊢; linarith only [c, b1.1, b1.2, b2.1, b2.2, t0, t2]
  · intro c; norm_num at c b1 b2 t0 t2 ⊢; linarith only [c, b1.1, b1.2, b2.1, b2.2, t0, t2]

private theorem tin_res (b : Bool) (hs : Sin.SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) (hk : F32.Fin32 k) (hn : F32.Fin32 n)
    (hx : F32.Fin32 x) (hd : Dom (F32.val k) (F32.val n) (F32.val x)) (h0 : F32.val x ≠ 0) (c1 : ax x < 0x39800000#32) :
    Res (F32.val n) (F32.val k ^ 2) (F32.val x) (tinF b sinD cosD k n x) := by
  have k1 := hd.1
  have hm := (mm_of hk k1).1
  unfold tinF
  have h1 := ((ax_tiny hx).1 c1).le
  obtain ⟨t1, t2⟩ := test hn hx h1
  by_cases c2 : d64 0x3e50000000000000 < ExecFloat.Binary.abs (extF n) * (extF x * extF x)
  · rw [ite_eq_left c2]
    by_cases c3 : ax x < 0x32800000#32
    · rw [ite_eq_left c3]
      have h2 := ((ax_26 hx).1 c3).le
      have t := t1 c2
      have hν := (F32.abs_val_lt n hn).le
      rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) by norm_num, zpow_natCast] at hν
      rw [← sq_abs (F32.val x)] at t
      have h3 : 1 / 2 ^ 78 ≤ |F32.val x| := by
        by_contra c
        have a := pow_le_pow_left₀ (abs_nonneg _) (not_le.1 c).le 2
        have b := mul_le_mul hν a (sq_nonneg _) (by positivity)
        norm_num at t b; linarith only [t, b]
      have h4 : 2 ^ 25 ≤ |F32.val n| := by
        have a := pow_le_pow_left₀ (abs_nonneg _) h2 2
        have b := mul_le_mul_of_nonneg_left a (abs_nonneg (F32.val n))
        norm_num at t b ⊢; linarith only [t, b]
      exact .inl ⟨_, rfl, tn_good hk hn hx k1 h3 h2 h4⟩
    · rw [ite_eq_right c3]
      exact reg_res b hs hc hp hq hk hn hx hd ((ax_26 hx).2 c3)
  · rw [ite_eq_right c2]
    exact .inr ⟨hx, rfl, id_err hm.m0 (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) k1) h0 h1 (t2 c2)⟩

/-- `farF` in `Dom`. -/
theorem farF_res (b : Bool) (hs : Sin.SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) (hk : F32.Fin32 k) (hn : F32.Fin32 n)
    (hx : F32.Fin32 x) (hd : Dom (F32.val k) (F32.val n) (F32.val x)) (h0 : F32.val x ≠ 0) :
    Res (F32.val n) (F32.val k ^ 2) (F32.val x) (farF b sinD cosD k n x) := by
  unfold farF
  rw [ite_eq_right (k_le hk hd.1), ite_eq_right (fin_w hn).1, ite_eq_right (fin_w hx).1, ite_eq_right (mt (ax_zero hx).1 h0), ite_eq_right (fin_w hn).2]
  by_cases c1 : ax x < 0x39800000#32
  · rw [ite_eq_left c1]; exact tin_res b hs hc hp hq hk hn hx hd h0 c1
  have r := reg_res b hs hc hp hq hk hn hx hd (le_trans (by norm_num) (not_lt.1 fun t => c1 ((ax_tiny hx).2 t)))
  rw [ite_eq_right c1]
  by_cases c : ax x < 0x3fc90fdb#32
  · rwa [ite_eq_left c]
  · obtain ⟨a, d⟩ := hd.2.resolve_left (mt (pi_w hx).2 c)
    rwa [ite_eq_right c, ite_eq_right (fin_w hx).2, ite_eq_right fun t => a.ne ((k_one hk).1 t),
      ite_eq_right fun t => d ((wd_one hn).1 t)]

/-- **`ellint_3f` where `Π` is a real number.** -/
theorem pi3F_res (b : Bool) (hs : Sin.SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) (hk : F32.Fin32 k) (hn : F32.Fin32 n)
    (hx : F32.Fin32 x) (hd : Dom (F32.val k) (F32.val n) (F32.val x)) (h0 : F32.val x ≠ 0) :
    Res (F32.val n) (F32.val k ^ 2) (F32.val x) (pi3F b sinD cosD k n x) := by
  have r := farF_res b hs hc hp hq hk hn hx hd h0
  unfold pi3F
  by_cases c : hotW b k n x < 0x80000000#32
  · rw [ite_eq_left c]
    obtain ⟨a1, a2, a3, -⟩ := (hot_iff b k n x).1 c
    by_cases c1 : wd n = 0x3f800000#32
    · rwa [ite_eq_left c1]
    · rw [ite_eq_right c1]
      have n1 : F32.val n ≠ 1 := fun t => c1 ((wd_one hn).2 t)
      have k1 : |F32.val k| < 1 := lt_of_le_of_ne hd.1 fun t => absurd ((k_one hk).2 t) (BitVec.ne_of_lt a1)
      have g := fun {s c} => mainF_good (s := s) (c := c) b hk hn hx hd.1 (fun t => n1 t.1) (.inr ⟨k1, n1⟩)
      cases b
      · refine .inl (g (sc_of_p9 hs hc hp hq hx ?_))
        exact le_trans (by norm_num) (not_lt.1 fun t => absurd ((ax_tiny hx).2 t) (BitVec.not_lt.2 a2))
      · refine .inl (g (row_SC ?_))
        rw [ite_eq_left rfl] at a3
        show (ax x - 0x39800000#32).toNat < (0x49800000#32 - 0x39800000#32).toNat
        have l := (ax x).isLt
        rw [BitVec.lt_def] at a3
        rw [BitVec.le_def] at a2
        rw [BitVec.toNat_sub, show (0x49800000#32 - 0x39800000#32).toNat = 0x10000000 from rfl]
        rw [show (0x49800000#32).toNat = 0x49800000 from rfl] at a3
        rw [show (0x39800000#32).toNat = 0x39800000 from rfl] at a2 ⊢
        omega
  · rwa [ite_eq_right c]

end Mathri.Special.Ellint3.F32
